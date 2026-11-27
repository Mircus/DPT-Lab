import Lean

/-! Semantic axiom audit. Unlike a text scan, this inspects the axioms that each
    kernel-checked declaration actually depends on (`Lean.collectAxioms`), so a
    keyword inside a comment is irrelevant and a real `sorry`, `native_decide`
    or custom `axiom` cannot hide behind formatting.

    Policy (per module of origin):
    * every audited module may use `propext` and `Quot.sound`;
    * `Classical.choice` is allowed only in modules with a `Classical` name
      component (e.g. a future `DPT.Classical.Foo`); the current baseline is
      constructive and contains no such module;
    * any other axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, or a
      user-declared `axiom`) is a failure. -/
namespace DPTValidation
open Lean Elab Command

def baseAllowed : List Name := [``propext, ``Quot.sound]

def allowedFor (mod : Name) : List Name :=
  if mod.components.contains `Classical then ``Classical.choice :: baseAllowed
  else baseAllowed

/-- Module a constant comes from; constants of the current file get `main`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

/-- Code-generator artefacts (`_cstage*`, `_elambda*`, `_spec*`) are compiler IR, not
    kernel-checked declarations; they legitimately mention `lcProof`. They are
    skipped as audit roots only: if a kernel-checked declaration depended on one,
    the offending axiom would still appear in that declaration's own set. -/
def isCompilerArtefact (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s.startsWith "_cstage" || s.startsWith "_elambda" || s.startsWith "_spec"

/-- Audit every constant whose module satisfies `inScope`. Throws on violation;
    `required` lists declarations that must exist (guards against silent renames). -/
def audit (inScope : Name → Bool) (required : List Name := []) : CommandElabM Unit := do
  let env ← getEnv
  for r in required do
    unless env.contains r do throwError "axiom audit: required declaration {r} is missing"
  let mut count := 0
  let mut violations : Array String := #[]
  for (n, _) in env.constants.toList do
    let mod := moduleOf env n
    unless inScope mod do continue
    if isCompilerArtefact n then continue
    count := count + 1
    let axs ← collectAxioms n
    let allowed := allowedFor mod
    for ax in axs do
      unless allowed.contains ax do
        violations := violations.push s!"{n} (module {mod}) depends on {ax}"
  if count == 0 then throwError "axiom audit: no declarations in scope"
  for r in required do
    logInfo m!"{r}: {(← collectAxioms r).toList}"
  if violations.isEmpty then
    logInfo m!"axiom audit passed: {count} declarations checked"
  else
    throwError "axiom audit FAILED:\n{String.intercalate "\n" violations.toList}"

end DPTValidation
