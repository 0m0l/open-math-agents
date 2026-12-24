import OMAStatements.S_mo_260661
import Mathlib
-- Credit: @pankajarm

namespace OMA.W260
open OMA.S_mo_260661

noncomputable section

theorem degpow (x : K) (hx : x ≠ 0) (n : ℕ) :
    RatFunc.intDegree (x ^ n) = (n : ℤ) * RatFunc.intDegree x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem tne : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero

theorem exr (k : ℕ) : ∃ r : L, r ^ (2 ^ k) = algebraMap K L RatFunc.X :=
  IsAlgClosed.exists_pow_nat_eq _ (by positivity)

def r (k : ℕ) : L := Classical.choose (exr k)

theorem r_spec (k : ℕ) : r k ^ (2 ^ k) = algebraMap K L RatFunc.X :=
  Classical.choose_spec (exr k)

theorem r_ne (k : ℕ) : r k ≠ 0 := by
  intro h
  have := r_spec k
  rw [h, zero_pow (by positivity)] at this
  exact tne ((map_eq_zero_iff _ (algebraMap K L).injective).1 this.symm)

theorem r_fixed (k : ℕ) (σ : L ≃ₐ[K] L) : σ (r k) = r k := by
  have h : (σ (r k) - r k) ^ (2 ^ k) = 0 := by
    rw [sub_pow_char_pow, ← map_pow, r_spec, AlgEquiv.commutes, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (by positivity) |>.1 h)

def elt (k : ℕ) : fixedUnits :=
  ⟨Units.mk0 (r k) (r_ne k), fun σ => r_fixed k σ⟩

theorem key (j k : ℕ) (hjk : j < k) :
    (QuotientGroup.mk (elt j) : fixedUnits ⧸ restriction.range) ≠ QuotientGroup.mk (elt k) := by
  intro h
  rw [QuotientGroup.eq] at h
  obtain ⟨u, hu⟩ := h
  have hv : algebraMap K L (u : K) = (r j)⁻¹ * r k := by
    have := congrArg (fun z : fixedUnits => ((z : Lˣ) : L)) hu
    simpa [restriction, elt] using this
  have hpow : algebraMap K L ((u : K) ^ (2 ^ k) * RatFunc.X ^ (2 ^ (k - j))) =
      algebraMap K L RatFunc.X := by
    have e1 : r j ^ (2 ^ k) = (algebraMap K L RatFunc.X) ^ (2 ^ (k - j)) := by
      rw [← r_spec j, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hjk.le]
    rw [map_mul, map_pow, map_pow, hv, mul_pow, inv_pow, e1, r_spec k]
    have : (algebraMap K L RatFunc.X) ^ (2 ^ (k - j)) ≠ 0 :=
      pow_ne_zero _ (by rw [← r_spec 0]; exact pow_ne_zero _ (r_ne 0))
    field_simp
  have hK := (algebraMap K L).injective hpow
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have hd := congrArg RatFunc.intDegree hK
  rw [RatFunc.intDegree_mul (pow_ne_zero _ hu0) (pow_ne_zero _ tne), degpow _ hu0,
    degpow _ tne, RatFunc.intDegree_X] at hd
  have e2 : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e3 : (2 : ℤ) ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast at hd
  rw [e2, e3] at hd
  have : 2 * ((2 : ℤ) ^ (k - 1) * RatFunc.intDegree (u : K) + 2 ^ (k - j - 1)) = 1 := by
    linarith
  omega

theorem inj : Function.Injective
    (fun k => (QuotientGroup.mk (elt k) : fixedUnits ⧸ restriction.range)) := by
  intro j k h
  rcases lt_trichotomy j k with hl | he | hg
  · exact absurd h (key j k hl)
  · exact he
  · exact absurd h.symm (key k j hg)

end

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_260661.main :=
  Infinite.of_injective _ OMA.W260.inj
