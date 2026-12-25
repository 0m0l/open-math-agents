import OMAStatements.S_mo_486678
import Mathlib

namespace OMA.P_mo_486678

open OMA.S_mo_486678

private lemma binom_quot (n : ℕ) (x z : ℂ) :
    z * (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * x ^ (i + 1) * z ^ i) =
    (x * z + 1) ^ n - 1 := by
  have hb : (x * z + 1) ^ n = ∑ k ∈ Finset.range (n + 1), (x * z) ^ k * 1 ^ (n - k) * (n.choose k : ℂ) :=
    add_pow (x * z) 1 n
  rw [hb, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, pow_succ z i]
  ring

private lemma choose_mul_succ (n i : ℕ) :
    (n.choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) = (n : ℂ) * ((n - 1).choose i : ℂ) := by
  cases n with
  | zero => simp
  | succ m =>
    have hnat : (m + 1).choose (i + 1) * (i + 1) = (m + 1) * m.choose i := by
      have := Nat.add_one_mul_choose_eq m i
      linarith
    exact_mod_cast hnat

private lemma tdpDx_closed (n : ℕ) (x z : ℂ) :
    tdpDx n x z = (n : ℂ) * (x * z + 1) ^ (n - 1) := by
  cases n with
  | zero => simp [tdpDx]
  | succ m =>
    unfold tdpDx
    simp only [Nat.add_sub_cancel]
    have hb : (x * z + 1) ^ m = ∑ i ∈ Finset.range (m + 1), (x * z) ^ i * 1 ^ (m - i) * (m.choose i : ℂ) :=
      add_pow (x * z) 1 m
    rw [hb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc := choose_mul_succ (m + 1) i
    simp only [Nat.add_sub_cancel] at hc
    rw [hc, mul_pow, one_pow, mul_one]
    ring

private lemma tdpDy_closed (a : ℕ) (y z : ℂ) :
    tdpDy a y z = -(a : ℂ) * (y * z + 1) ^ (a - 1) := by
  have h := tdpDx_closed a y z
  unfold tdpDy
  unfold tdpDx at h
  rw [h]; ring

end OMA.P_mo_486678

open OMA.P_mo_486678 OMA.S_mo_486678 in
theorem OMA.solution : type_of% @OMA.S_mo_486678.main := by
  refine ⟨?_, ?_, fun n a x y z => ⟨tdpDx_closed n x z, tdpDy_closed a y z⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a x y z
    unfold tdpPoly
    rw [mul_sub, binom_quot n x z, binom_quot a y z]
    ring
  · intro n a x y z
    constructor
    · unfold tdpPoly tdpDx
      have hx : HasDerivAt (fun t : ℂ =>
          ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * t ^ (i + 1) * z ^ i)
          (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) * x ^ i * z ^ i) x := by
        have h := HasDerivAt.fun_sum (u := Finset.range n) (x := x) fun i _ =>
          (((hasDerivAt_pow (i + 1) x).const_mul (n.choose (i + 1) : ℂ)).mul_const (z ^ i))
        refine h.congr_deriv ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      exact hx.sub_const _
    · unfold tdpPoly tdpDy
      have hy : HasDerivAt (fun t : ℂ =>
          ∑ j ∈ Finset.range a, (a.choose (j + 1) : ℂ) * t ^ (j + 1) * z ^ j)
          (∑ j ∈ Finset.range a, (a.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) * y ^ j * z ^ j) y := by
        have h := HasDerivAt.fun_sum (u := Finset.range a) (x := y) fun j _ =>
          (((hasDerivAt_pow (j + 1) y).const_mul (a.choose (j + 1) : ℂ)).mul_const (z ^ j))
        refine h.congr_deriv ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      exact ((hasDerivAt_const y _).sub hy).congr_deriv (by rw [zero_sub])
  · intro n a hn ha x y z ⟨hp, hdx, hdy⟩
    rw [tdpDx_closed] at hdx
    rw [tdpDy_closed] at hdy
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    by_cases hz : z = 0
    · subst hz
      simp only [mul_zero, zero_add, one_pow, mul_one] at hdx
      exact hn0 hdx
    · have hu_pow : (x * z + 1) ^ (n - 1) = 0 := (mul_eq_zero.mp hdx).resolve_left hn0
      have hv_pow : (y * z + 1) ^ (a - 1) = 0 :=
        (mul_eq_zero.mp hdy).resolve_left (neg_ne_zero.mpr ha0)
      have hun : (x * z + 1) ^ n = 0 := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, hu_pow, zero_mul]
      have hva : (y * z + 1) ^ a = 0 := by
        rw [show a = (a - 1) + 1 by omega, pow_succ, hv_pow, zero_mul]
      have hmul : z * tdpPoly n a x y z = (x * z + 1) ^ n - (y * z + 1) ^ a := by
        unfold tdpPoly; rw [mul_sub, binom_quot n x z, binom_quot a y z]; ring
      rw [hp, mul_one, hun, hva, sub_zero] at hmul
      exact hz hmul
  · intro n a x y
    unfold tdpPoly
    cases n with
    | zero =>
      cases a with
      | zero => simp
      | succ b =>
        rw [Finset.sum_range_succ']
        simp [Finset.sum_eq_zero]
    | succ m =>
      cases a with
      | zero =>
        rw [Finset.sum_range_succ']
        simp [Finset.sum_eq_zero]
      | succ b =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp [Finset.sum_eq_zero]
  · intro n a
    constructor
    · rintro ⟨x, y, hxy⟩
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have hd1 : (Nat.gcd n a : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_left n a
      have hd2 : (Nat.gcd n a : ℤ) ∣ (a : ℤ) := by exact_mod_cast Nat.gcd_dvd_right n a
      have hd : (Nat.gcd n a : ℤ) ∣ 1 := by
        rw [← hxy]
        exact dvd_sub (dvd_mul_of_dvd_left hd1 x) (dvd_mul_of_dvd_left hd2 y)
      exact_mod_cast Nat.eq_one_of_dvd_one (by exact_mod_cast hd)
    · intro hcop
      have h := Nat.gcd_eq_gcd_ab n a
      rw [hcop.gcd_eq_one] at h
      exact ⟨Nat.gcdA n a, -(Nat.gcdB n a), by push_cast at h; linarith⟩
  · intro n a z0 hz0
    let e : {p : ℂ × ℂ // tdpPoly n a p.1 p.2 z0 = 1} ≃ {q : ℂ × ℂ // q.1 ^ n - q.2 ^ a = z0} :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ =>
          ⟨(x * z0 + 1, y * z0 + 1), by
            have hb : z0 * tdpPoly n a x y z0 = (x * z0 + 1) ^ n - (y * z0 + 1) ^ a := by
              unfold tdpPoly; rw [mul_sub, binom_quot n x z0, binom_quot a y z0]; ring
            rw [h, mul_one] at hb; exact hb.symm⟩
        invFun := fun ⟨⟨u, v⟩, h⟩ =>
          ⟨((u - 1) / z0, (v - 1) / z0), by
            have hb : z0 * tdpPoly n a ((u - 1) / z0) ((v - 1) / z0) z0 =
                (((u - 1) / z0) * z0 + 1) ^ n - (((v - 1) / z0) * z0 + 1) ^ a := by
              unfold tdpPoly; rw [mul_sub, binom_quot n _ z0, binom_quot a _ z0]; ring
            simp only [div_mul_cancel₀ _ hz0, sub_add_cancel] at hb
            rw [h] at hb
            exact mul_left_cancel₀ hz0 (by rw [mul_one]; exact hb)⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ => by
          apply Subtype.ext; ext <;> simp [hz0]
        right_inv := fun ⟨⟨u, v⟩, _⟩ => by
          apply Subtype.ext; ext <;> simp [div_mul_cancel₀ _ hz0] }
    exact ⟨e, fun _ => rfl⟩
  · intro x y z
    unfold tdpPoly
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    ring
