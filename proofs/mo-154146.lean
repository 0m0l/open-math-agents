import OMAStatements.S_mo_154146
import Mathlib

namespace OMA.P_mo_154146
open OMA.S_mo_154146 Matrix

theorem inv_cancel (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (v : Vector) :
    M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), one_mulVec]

theorem zero_of_fix (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : (1 - M).det ≠ 0) (v : Vector)
    (h : v = M *ᵥ v) : v = 0 := by
  have h1 : (1 - M) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, ← h, sub_self]
  have := inv_cancel (1 - M) hM v
  rw [h1, mulVec_zero] at this
  exact this.symm

theorem T_fst (q : ℝ) (hq : q ≠ 0) (A : Coefficients) (hA : ∀ x ≠ 0, (A x).det ≠ 0) (k : ℤ) :
    ∀ p : NonzeroReal × Vector, ((step q hq A hA ^ k) p).1 = (dilation q hq ^ k) p.1 := by
  induction k using Int.induction_on with
  | zero => intro p; simp
  | succ i ih =>
    intro p
    rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl
  | pred i ih =>
    intro p
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

theorem graph (q : ℝ) (hq : q ≠ 0) (A : Coefficients) (hA : ∀ x ≠ 0, (A x).det ≠ 0)
    (u : ℝ → Vector) (hu : Solutions q A u) (k : ℤ) :
    ∀ y : NonzeroReal, (step q hq A hA ^ k) (y, u y) = ((dilation q hq ^ k) y, u ((dilation q hq ^ k) y)) := by
  induction k using Int.induction_on with
  | zero => intro y; simp
  | succ i ih =>
    intro y
    rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have e : step q hq A hA (y, u y) = (dilation q hq y, u (dilation q hq y)) := by
      show (dilation q hq y, A y *ᵥ u y) = _
      rw [show ((dilation q hq y : NonzeroReal) : ℝ) = q * y from rfl, hu y]
    rw [e, ih]
  | pred i ih =>
    intro y
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have e : (step q hq A hA)⁻¹ (y, u y) = ((dilation q hq)⁻¹ y, u ((dilation q hq)⁻¹ y)) := by
      set x := (dilation q hq).symm y with hx
      show (x, (A x)⁻¹ *ᵥ u y) = (x, u x)
      have hy : (y : ℝ) = q * x := by
        show (y : ℝ) = q * (q⁻¹ * y)
        field_simp
      rw [hy, hu x, inv_cancel _ (hA x x.property)]
    rw [e, ih]

end OMA.P_mo_154146

open OMA.P_mo_154146 OMA.S_mo_154146 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  intro q A _ _ _ _ hdet1 hA
  refine ⟨?_, ?_⟩
  · rintro rfl u
    constructor
    · intro hu
      have h0 := hu 0
      simp only [mul_zero] at h0
      have hu0 := zero_of_fix (A 0) hdet1 (u 0) h0
      funext x
      by_cases hx : x = 0
      · subst hx; exact hu0
      · have h1 := hu x
        simp only [zero_mul, hu0] at h1
        have := inv_cancel (A x) (hA x hx) (u x)
        rw [← h1, mulVec_zero] at this
        exact this.symm
    · rintro rfl x
      simp
  · intro hq
    intro d T
    let s : Setoid NonzeroReal :=
      { r := fun x y => ∃ k : ℤ, (d ^ k) y = x
        iseqv := ⟨fun x => ⟨0, by simp⟩,
          fun {x y} ⟨k, hk⟩ => ⟨-k, by rw [← hk, ← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel, zpow_zero]; rfl⟩,
          fun {x y z} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by rw [_root_.zpow_add, Equiv.Perm.mul_apply, hl, hk]⟩⟩ }
    have hrep : ∀ x : NonzeroReal, ∃ k : ℤ, (d ^ k) (Quotient.mk s x).out = x := by
      intro x
      exact Setoid.symm (Quotient.mk_out (s := s) x)
    have hrd : ∀ x : NonzeroReal, (Quotient.mk s (d x)).out = (Quotient.mk s x).out := by
      intro x
      rw [Quotient.sound (show s.r (d x) x from ⟨1, by rw [zpow_one]⟩)]
    refine ⟨fun x => (Quotient.mk s x).out, hrep, hrd, ?_⟩
    intro u
    constructor
    · intro hu
      have h0 := hu 0
      simp only [mul_zero] at h0
      refine ⟨zero_of_fix (A 0) hdet1 (u 0) h0, fun y => u y, ?_⟩
      intro x k hk
      have := graph q hq A hA u hu k (Quotient.mk s x).out
      show u x = ((T ^ k) ((Quotient.mk s x).out, u (Quotient.mk s x).out)).2
      rw [this, hk]
    · rintro ⟨hu0, b, hb⟩ x
      by_cases hx : x = 0
      · subst hx; simp [hu0]
      · set y : NonzeroReal := ⟨x, hx⟩ with hy
        obtain ⟨k, hk⟩ := hrep y
        have h1 := hb y k hk
        have h2 := hb (d y) (1 + k) (by
          show (d ^ (1 + k)) (Quotient.mk s (d y)).out = d y
          rw [hrd, _root_.zpow_one_add, Equiv.Perm.mul_apply, hk])
        simp only at h1 h2
        rw [hrd, _root_.zpow_one_add, Equiv.Perm.mul_apply] at h2
        have hfst := T_fst q hq A hA k ((Quotient.mk s y).out, b (Quotient.mk s y).out)
        have e : ((T ((T ^ k) ((Quotient.mk s y).out, b (Quotient.mk s y).out))).2) =
            A ((T ^ k) ((Quotient.mk s y).out, b (Quotient.mk s y).out)).1 *ᵥ
              ((T ^ k) ((Quotient.mk s y).out, b (Quotient.mk s y).out)).2 := rfl
        rw [e, hfst, hk, ← h1] at h2
        exact h2
