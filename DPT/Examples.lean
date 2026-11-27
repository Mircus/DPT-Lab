import DPT.Core
import DPT.Policy
import DPT.Expansion

namespace DPT

def a : Formula := .atom 0
def b : Formula := .atom 1
def ctx : List Formula := [.impl a b, a]

def mpProof : Derivation ctx b :=
  .impE (A := a) (.hyp (by simp [ctx])) (.hyp (by simp [ctx]))

def good : Certificate ctx b := ⟨mpProof, 3⟩
def underclaim : Certificate ctx b := ⟨mpProof, 2⟩

example : mpProof.cost = 3 := rfl
example : good.accept 3 = true := by decide
example : good.accept 2 = false := by decide
example : underclaim.accept 100 = false := by decide
example : Feasible ctx b 3 := good.accept_sound 3 (by decide)
example : (linearPolicy 10).score mpProof.cost = 7 := rfl
example : Attains (linearPolicy 10) ctx b 3 7 := ⟨mpProof, by decide, by decide⟩
example : (duplicate 10).size = 2047 := by decide
example : ((Tree.node .hole .hole).plug (duplicate 3)).size = 31 := by decide

-- Evaluation smoke tests (visible with lake env lean DPT/Examples.lean).
#eval mpProof.cost
#eval good.accept 2
#eval good.accept 3
#eval (linearPolicy 10).score mpProof.cost
#eval (List.range 11).map (fun n => (n, (duplicate n).size))

end DPT
