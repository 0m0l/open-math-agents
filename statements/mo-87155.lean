import Mathlib

/-!
# Failure of continuity with supports under quasi-compactness alone, MO 87155

Use degree zero, and take ALL proper closed subschemes of Y. In our example
Y is Spec ℚ, so this directed family has the single member ∅, and all
transition maps are affine. X is affine too, but not Noetherian.

Attach countably many isolated rational points to the affine line in such
a way that they converge to its origin y. The ring below realizes this
description: a polynomial and a sequence eventually equal to its value at
zero. The origin has height one, as shown by enumerating its generalizations.

Let v be the coordinate on the line extended by zero on the isolated points.
For the closed immersion i of V(v), use the étale sheaf i_* (ℤ/2). Its
sections are locally constant functions on V(v). We spell out local
constancy in the basis of principal opens of Spec R. The supported sections
are exactly those vanishing away from y. After passage to Spec R_y, closed
immersion base change gives the same description on the primes containing
v and contained in y, which here form the singleton y. We obtain different
groups even in degree zero. The full directed colimit in this example is
the global supported group itself. No conclusion about failure under the
usual additional finiteness hypotheses on complements is intended.
-/

namespace OMA.S_mo_87155

open Polynomial Filter

def ringOfPairs : Subring (ℚ[X] × (ℕ → ℚ)) where
  carrier := {r | ∀ᶠ n in atTop, r.2 n = r.1.eval 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n h k
    change a.2 n + b.2 n = (a.1 + b.1).eval 0
    rw [h, k, eval_add]
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with n h k
    change a.2 n * b.2 n = (a.1 * b.1).eval 0
    rw [h, k, eval_mul]
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with n h
    change -(a.2 n) = (-a.1).eval 0
    rw [h, eval_neg]

abbrev R := ↥ringOfPairs

def axis : R →+* ℚ[X] where
  toFun r := r.val.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def origin : R →+* ℚ := (evalRingHom 0).comp axis

noncomputable def y : PrimeSpectrum R := ⟨RingHom.ker origin, RingHom.ker_isPrime _⟩

noncomputable def v : R := ⟨(X, 0), by simp [ringOfPairs]⟩

abbrev ClosedPart := {p : PrimeSpectrum R // v ∈ p.asIdeal}

abbrev LocalPart := {p : ClosedPart // p.val ≤ y}

def Sections (S : Type) (inc : S → PrimeSpectrum R) :=
  {f : S → ZMod 2 //
    (∀ p, ∃ r : R, r ∉ (inc p).asIdeal ∧ ∀ q, r ∉ (inc q).asIdeal → f q = f p) ∧
    (∀ p, inc p ≠ y → f p = 0)}

theorem main :
    y.asIdeal.IsMaximal ∧
    (∃! p : PrimeSpectrum R, p < y) ∧
    (∀ p : ClosedPart, p.val ≤ y → p.val = y) ∧
    Subsingleton (Sections ClosedPart (fun p => p.val)) ∧
    Nontrivial (Sections LocalPart (fun p => p.val.val)) := by
  sorry

end OMA.S_mo_87155
