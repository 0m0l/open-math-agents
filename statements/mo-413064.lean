import Mathlib

/-!
# Submodules of direct sums of Verma modules for the Virasoro algebra

Source: https://mathoverflow.net/questions/413064
Credit: @qadmium
The precise yes/no question concerns all submodules of the direct sum. Use complex parameters and the Virasoro conventions of arXiv:0905.0108, §2, (2.1) and (2.9). Singular vectors include highest weight generators. The finite product carries the diagonal action.
-/

namespace OMA.S_mo_413064

noncomputable section

abbrev Words := FreeAlgebra ℂ ℤ

def X (n : ℤ) : Words := FreeAlgebra.ι ℂ n

def commutation (c : ℂ) (a b : Words) : Prop :=
  ∃ m n : ℤ, a = X m * X n - X n * X m ∧
    b = ((m : ℂ) - n) • X (m + n) +
      (if m + n = 0 then (c * ((m : ℂ) ^ 3 - m) / 12) • (1 : Words) else 0)

abbrev U (c : ℂ) := RingQuot (commutation c)

def L (c : ℂ) (n : ℤ) : U c :=
  RingQuot.mkAlgHom ℂ (commutation c) (X n)

def highestWeightRelations (c h : ℂ) : Submodule (U c) (U c) :=
  Submodule.span (U c) (insert (L c 0 - algebraMap ℂ (U c) h) (L c '' Set.Ioi 0))

abbrev Verma (c h : ℂ) := U c ⧸ highestWeightRelations c h

def Singular {c h₁ h₂ : ℂ} (v : Verma c h₁ × Verma c h₂) : Prop :=
  v ≠ 0 ∧ (∃ w : ℂ, L c 0 • v = algebraMap ℂ (U c) w • v) ∧
    ∀ n : ℤ, 0 < n → L c n • v = 0

theorem main :
    ∀ (c h₁ h₂ : ℂ) (N : Submodule (U c) (Verma c h₁ × Verma c h₂)),
      Submodule.span (U c) {v | v ∈ N ∧ Singular v} = N := by
  sorry

end

end OMA.S_mo_413064
