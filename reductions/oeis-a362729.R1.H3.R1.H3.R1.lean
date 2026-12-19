import OMAReductions.R_oeis_a362729_R1_H3_R1
import Mathlib

namespace OMA.SisterSeed

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM

  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'

  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      push_cast at h2
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this

  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega

  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring

  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)

  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'

theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _

  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this

end OMA.SisterSeed


namespace OMA.SisterRank1

open Finset
open scoped Nat

theorem cq (N a b : ℕ) (h : N = a + b) :
    (N.choose a : ℚ) = (N ! : ℚ) / ((a ! : ℚ) * (b ! : ℚ)) := by
  subst h; exact Nat.cast_add_choose ℚ

theorem f1 (N x : ℕ) (h : N = x + 1) : (N ! : ℚ) = ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [Nat.factorial_succ]; push_cast; ring

theorem f2 (N x : ℕ) (h : N = x + 2) :
    (N ! : ℚ) = ((x : ℚ) + 2) * ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [show x + 2 = x + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

theorem f0 (N x : ℕ) (h : N = x) : (N ! : ℚ) = (x ! : ℚ) := by subst h; rfl

theorem Gt_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Gt_zero (n : ℕ) : Classical.choose Gt_ex n 0 = 0 := (Classical.choose_spec Gt_ex n).1

theorem Gt_succ (n k : ℕ) : Classical.choose Gt_ex n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) := (Classical.choose_spec Gt_ex n).2 k

theorem wz_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
          ((n + 1 + k).choose k : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Gt_ex) n (k + 1) - (Classical.choose Gt_ex) n k := by
  rcases k with _ | j
  · simp [Gt_zero, Gt_succ]; ring
  · simp only [Gt_zero, Gt_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 2) (j + 1) (t + 2) (by omega), cq (n + 2 + (j + 1)) (j + 1) (n + 2) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq n (j + 1) t (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq (n + 1) j (t + 2) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f2 (n + 2) n rfl, f1 (n + 1) n rfl, f1 (j + 1) j rfl, f2 (t + 2) t rfl, f1 (t + 1) t rfl,
        f2 (n + 2 + (j + 1)) (n + j + 1) (by omega), f1 (n + 1 + (j + 1)) (n + j + 1) (by omega),
        f1 (n + (j + 1) + 1) (n + j + 1) (by omega), f0 (n + (j + 1)) (n + j + 1) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      rw [cq (j + 2) (j + 1) 1 (by omega), cq (j + 2 + (j + 1)) (j + 1) (j + 2) (by omega),
        cq (j + 1) (j + 1) 0 (by omega), cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),
        cq (j + (j + 1) + 1) (j + 1) (j + 1) (by omega), cq (j + 1) j 1 (by omega),
        cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 2) j rfl, f1 (j + 1) j rfl,
        f2 (j + 2 + (j + 1)) (j + j + 1) (by omega), f1 (j + 1 + (j + 1)) (j + j + 1) (by omega),
        f1 (j + (j + 1) + 1) (j + j + 1) (by omega)]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j + 1) ! : ℚ) ≠ 0 := by positivity
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
      push_cast
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1)]
      simp only [Nat.choose_self]
      rw [cq (n + 2 + (n + 1 + 1)) (n + 1 + 1) (n + 2) (by omega),
        cq (n + (n + 1) + 1) (n + 1) (n + 1) (by omega)]
      rw [f2 (n + 2 + (n + 1 + 1)) (n + (n + 1) + 1) (by omega), f1 (n + 2) (n + 1) rfl]
      have h1 : ((n + 1) ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + (n + 1) + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
      simp

theorem Ht_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Ht_zero (n : ℕ) : Classical.choose Ht_ex n 0 = 0 := (Classical.choose_spec Ht_ex n).1

theorem Ht_succ (n k : ℕ) : Classical.choose Ht_ex n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) := (Classical.choose_spec Ht_ex n).2 k

theorem h_term (n k : ℕ) :
    5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
      - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Ht_ex) n (k + 1) - (Classical.choose Ht_ex) n k := by
  rcases k with _ | j
  · simp [Ht_zero, Ht_succ]; ring
  · simp only [Ht_zero, Ht_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega), cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega), f1 (n + j + 1) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem bb_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ), fun _ => rfl⟩

theorem bb_def : ∀ (n : ℕ), Classical.choose bb_ex n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  Classical.choose_spec bb_ex

theorem cc_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ), fun _ => rfl⟩

theorem cc_def : ∀ (n : ℕ), Classical.choose cc_ex n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  Classical.choose_spec cc_ex

theorem sum_ext (n N : ℕ) (hN : n + 1 ≤ N) (f : ℕ → ℚ) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ range N, f k = ∑ k ∈ range (n + 1), f k := by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    exact hf k (by omega)

theorem bb_q (n N : ℕ) (hN : n + 1 ≤ N) :
    (((Classical.choose bb_ex) n : ℤ) : ℚ) = ∑ k ∈ range N, (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) := by
  rw [sum_ext n N hN]
  · simp only [bb_def]; push_cast; rfl
  · intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp

theorem apery_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) =
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) + ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n := by
  have hq : ((n : ℚ) + 2) ^ 2 * (((Classical.choose bb_ex) (n + 2) : ℤ) : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 3),
        (((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
        - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
            ((n + 1 + k).choose k : ℚ)
        - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => wz_term n k), sum_range_sub]
      simp [Gt_zero, Gt_succ]
    rw [bb_q (n + 2) (n + 3) (by omega), bb_q (n + 1) (n + 3) (by omega), bb_q n (n + 3) (by omega),
      ← hs, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) - ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n : ℤ)
      : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

theorem cc_succ (n : ℕ) :
    (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) = ∑ k ∈ range (n + 2),
      ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) := by
  simp only [cc_def]; push_cast
  apply sum_congr rfl
  intro k _
  rw [show n + 1 + k - 1 = n + k by omega]

theorem five_c (n : ℕ) : 5 * (Classical.choose cc_ex) (n + 1) = (Classical.choose bb_ex) (n + 1) + 2 * (Classical.choose bb_ex) n := by
  have hq : 5 * (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) - (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ) - 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 2),
        (5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
        - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
        - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => h_term n k), sum_range_sub]
      simp [Ht_zero, Ht_succ]
    rw [cc_succ, bb_q (n + 1) (n + 2) (by omega), bb_q n (n + 2) (by omega), ← hs, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((5 * (Classical.choose cc_ex) (n + 1) - (Classical.choose bb_ex) (n + 1) - 2 * (Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

end OMA.SisterRank1


namespace OMA.SisterKappa

open Finset OMA.SisterSeed

theorem cinv (n d k : ℕ) (h : d ∣ n) (hk : Nat.Coprime k n) :
    ZMod.castHom h (ZMod d) (((k : ℕ) : ZMod n)⁻¹) = ((k : ℕ) : ZMod d)⁻¹ := by
  have hu : ((k : ℕ) : ZMod n) * ((k : ℕ) : ZMod n)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨ZMod.unitOfCoprime k hk, ZMod.coe_unitOfCoprime k hk⟩
  have := congrArg (ZMod.castHom h (ZMod d)) hu
  rw [map_mul, map_natCast, map_one] at this
  exact (ZMod.inv_eq_of_mul_eq_one d _ _ this).symm

theorem unit_nat (p E k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) :
    ((k : ℕ) : ZMod (p ^ E)) * ((k : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ⟨ZMod.unitOfCoprime k (coprime_of_not_dvd hp hk E),
    ZMod.coe_unitOfCoprime k _⟩

theorem kill (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    (p : ZMod (p ^ E)) ^ (E - w) * x = 0 := by
  obtain ⟨y, rfl⟩ := ker_mul p E w hp hwE x hx
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hwE, pow_self_zero, zero_mul]

theorem lift (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x y : ZMod (p ^ E))
    (h : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x =
      ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) y) :
    (p : ZMod (p ^ E)) ^ (E - w) * x = (p : ZMod (p ^ E)) ^ (E - w) * y := by
  have := kill p E w hp hwE (x - y) (by rw [map_sub, h, sub_self])
  rwa [mul_sub, sub_eq_zero] at this

theorem kill1 (p E : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (h : p ∣ p ^ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom h (ZMod p) x = 0) :
    (p : ZMod (p ^ E)) ^ (E - 1) * x = 0 := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := hx
  rw [hz, Nat.cast_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hE, pow_self_zero, zero_mul]

theorem lift1 (p E : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (h : p ∣ p ^ E) (x y : ZMod (p ^ E))
    (hxy : ZMod.castHom h (ZMod p) x = ZMod.castHom h (ZMod p) y) :
    (p : ZMod (p ^ E)) ^ (E - 1) * x = (p : ZMod (p ^ E)) ^ (E - 1) * y := by
  have := kill1 p E hp hE h (x - y) (by rw [map_sub, hxy, sub_self])
  rwa [mul_sub, sub_eq_zero] at this

theorem sum_range_zmod {R : Type*} [AddCommMonoid R] (p : ℕ) [NeZero p] (g : ZMod p → R) :
    ∑ l ∈ range p, g (l : ZMod p) = ∑ x : ZMod p, g x := by
  apply Finset.sum_nbij' (fun l : ℕ => (l : ZMod p)) (fun x => x.val)
  · intro a _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl

theorem inv_pow_sum (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p - 1) :
    ∑ l ∈ range p, ((l : ZMod p)⁻¹) ^ i = 0 := by
  rw [sum_range_zmod p (fun x => (x⁻¹) ^ i)]
  rw [show ∑ x : ZMod p, (x⁻¹) ^ i = ∑ x : ZMod p, x ^ i from
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => rfl)]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; exact hi)

theorem blocks_p {R : Type*} [AddCommMonoid R] (p : ℕ) (g : ZMod p → R) (k : ℕ) :
    ∑ i ∈ range (p * k), g (i : ZMod p) = k • ∑ l ∈ range p, g (l : ZMod p) := by
  rw [sum_mul_blocks (fun i => g (i : ZMod p)) p k]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [sum_const, card_range]

theorem img_filter (p E k i : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) (hi : 1 ≤ i) :
    ZMod.castHom h (ZMod p)
        (∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ E))⁻¹) ^ i) =
      ∑ l ∈ range (p * k), ((l : ZMod p)⁻¹) ^ i := by
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [map_pow, cinv (p ^ E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd, ZMod.inv_zero, zero_pow (by omega)]

theorem p_kills (p E k i : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (hi : 1 ≤ i) (hip : i < p - 1) :
    (p : ZMod (p ^ E)) ^ (E - 1) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ E))⁻¹) ^ i = 0 := by
  have := Fact.mk hp
  have h : p ∣ p ^ E := dvd_pow_self p (by omega)
  apply kill1 p E hp hE h
  rw [img_filter p E k i hp h hi, blocks_p p (fun x => (x⁻¹) ^ i) k, inv_pow_sum p i hip,
    smul_zero]

theorem inv_add_nil {n : ℕ} (u e : ZMod n) (hu : u * u⁻¹ = 1) (he : e ^ 2 = 0) :
    (u + e)⁻¹ = u⁻¹ - e * u⁻¹ ^ 2 := by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination (1 - e * u⁻¹) * hu - u⁻¹ ^ 2 * he

theorem inv_neg' {n : ℕ} (u : ZMod n) (hu : u * u⁻¹ = 1) : (-u)⁻¹ = -u⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination hu

theorem filter_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [Finset.range_add_one, filter_insert, if_neg (by simp)]

end OMA.SisterKappa


namespace OMA.SisterKappa

open Finset OMA.SisterSeed

theorem tt_ex : ∃ f : ∀ (N j : ℕ), ℕ, ∀ (N j : ℕ), f N j = N.choose j * (N - 1).choose j * (N + j - 1).choose j :=
  ⟨fun (N j : ℕ) => N.choose j * (N - 1).choose j * (N + j - 1).choose j, fun _ _ => rfl⟩

theorem tt_def : ∀ (N j : ℕ), Classical.choose tt_ex N j = N.choose j * (N - 1).choose j * (N + j - 1).choose j :=
  Classical.choose_spec tt_ex

theorem kap_ex : ∃ f : ∀ (N q : ℕ), ℕ, ∀ (N q : ℕ), f N q = (N - 1).choose q ^ 2 * (N + q).choose q :=
  ⟨fun (N q : ℕ) => (N - 1).choose q ^ 2 * (N + q).choose q, fun _ _ => rfl⟩

theorem kap_def : ∀ (N q : ℕ), Classical.choose kap_ex N q = (N - 1).choose q ^ 2 * (N + q).choose q :=
  Classical.choose_spec kap_ex

theorem lucas_cast (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) =
      (((n % p).choose (k % p) : ℕ) : ZMod p) * (((n / p).choose (k / p) : ℕ) : ZMod p) := by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem lucas2 (p : ℕ) [hp : Fact p.Prime] (b a u l : ℕ) (hl : l < p) (hu : u < p + l) :
    (((p * b + u).choose (p * a + l) : ℕ) : ZMod p) =
      ((b.choose a : ℕ) : ZMod p) * ((u.choose l : ℕ) : ZMod p) := by
  have hp0 : 0 < p := hp.out.pos
  have e1 : (p * a + l) % p = l := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hl
  have e2 : (p * a + l) / p = a := by rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hl, add_zero]
  rw [lucas_cast p, e1, e2]
  rcases lt_or_ge u p with h | h
  · have e3 : (p * b + u) % p = u := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h
    have e4 : (p * b + u) / p = b := by rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt h, add_zero]
    rw [e3, e4, mul_comm]
  · obtain ⟨v, rfl⟩ : ∃ v, u = p + v := ⟨u - p, by omega⟩
    have hv : v < l := by omega
    have hvp : v < p := by omega
    have e3 : (p * b + (p + v)) % p = v := by
      rw [show p * b + (p + v) = p * (b + 1) + v by ring, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hvp
    have e5 : (p + v) % p = v := by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt hvp
    rw [e3, Nat.choose_eq_zero_of_lt hv, lucas_cast p (p + v) l, e5, Nat.mod_eq_of_lt hl,
      Nat.choose_eq_zero_of_lt hv]
    simp

theorem t_lucas (p : ℕ) [Fact p.Prime] (m s a l : ℕ) (hs : 1 ≤ s) (hsp : s < p) (hl : l < p) :
    (((Classical.choose tt_ex) (p * m + s) (p * a + l) : ℕ) : ZMod p) =
      ((m.choose a * m.choose a * (m + a).choose a : ℕ) : ZMod p) * (((Classical.choose tt_ex) s l : ℕ) : ZMod p) := by
  simp only [tt_def]
  rw [show p * m + s - 1 = p * m + (s - 1) by omega,
    show p * m + s + (p * a + l) - 1 = p * (m + a) + (s + l - 1) by rw [mul_add]; omega]
  push_cast
  rw [lucas2 p m a s l hl (by omega), lucas2 p m a (s - 1) l hl (by omega),
    lucas2 p (m + a) a (s + l - 1) l hl (by omega)]
  ring

theorem k_lucas (p : ℕ) [Fact p.Prime] (m s a r : ℕ) (hs : 1 ≤ s) (hsp : s < p) (hr : r < p) :
    (((Classical.choose kap_ex) (p * m + s) (p * a + r) : ℕ) : ZMod p) =
      ((m.choose a * m.choose a * (m + a).choose a : ℕ) : ZMod p) * (((Classical.choose kap_ex) s r : ℕ) : ZMod p) := by
  simp only [kap_def]
  rw [show p * m + s - 1 = p * m + (s - 1) by omega,
    show p * m + s + (p * a + r) = p * (m + a) + (s + r) by ring]
  push_cast
  rw [lucas2 p m a (s - 1) r hr (by omega), lucas2 p (m + a) a (s + r) r hr (by omega)]
  ring

theorem bb_cast (p m : ℕ) :
    (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod p) =
      ∑ a ∈ range (m + 1), ((m.choose a * m.choose a * (m + a).choose a : ℕ) : ZMod p) := by
  simp only [OMA.SisterRank1.bb_def]
  push_cast
  apply sum_congr rfl
  intro a _
  ring

theorem sum_t_lucas (p : ℕ) [hp : Fact p.Prime] (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p)
    (w : ℕ → ZMod p) (hw : ∀ a l, w (p * a + l) = w l) :
    ∑ k ∈ range (p * m + s + 1), (((Classical.choose tt_ex) (p * m + s) k : ℕ) : ZMod p) * w k =
      (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod p) *
        ∑ k ∈ range (s + 1), (((Classical.choose tt_ex) s k : ℕ) : ZMod p) * w k := by
  have e1 : ∑ k ∈ range (p * m + s + 1), (((Classical.choose tt_ex) (p * m + s) k : ℕ) : ZMod p) * w k =
      ∑ k ∈ range (p * (m + 1)), (((Classical.choose tt_ex) (p * m + s) k : ℕ) : ZMod p) * w k := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; rw [mul_add]; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [tt_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : p * m + s < x)]
      simp
  have e2 : ∑ l ∈ range p, (((Classical.choose tt_ex) s l : ℕ) : ZMod p) * w l =
      ∑ k ∈ range (s + 1), (((Classical.choose tt_ex) s k : ℕ) : ZMod p) * w k := by
    symm
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [tt_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : s < x)]
      simp
  rw [e1, sum_mul_blocks _ p (m + 1), bb_cast, ← e2, sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l hl
  rw [t_lucas p m s a l hs hsp (mem_range.mp hl), hw]
  ring

theorem sum_k_lucas (p : ℕ) [hp : Fact p.Prime] (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    ∑ q ∈ range (p * m + s), (((Classical.choose kap_ex) (p * m + s) q : ℕ) : ZMod p) =
      (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod p) * ∑ q ∈ range s, (((Classical.choose kap_ex) s q : ℕ) : ZMod p) := by
  have e1 : ∑ q ∈ range (p * m + s), (((Classical.choose kap_ex) (p * m + s) q : ℕ) : ZMod p) =
      ∑ q ∈ range (p * (m + 1)), (((Classical.choose kap_ex) (p * m + s) q : ℕ) : ZMod p) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; rw [mul_add]; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [kap_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : p * m + s - 1 < x)]
      simp
  have e2 : ∑ r ∈ range p, (((Classical.choose kap_ex) s r : ℕ) : ZMod p) = ∑ q ∈ range s, (((Classical.choose kap_ex) s q : ℕ) : ZMod p) := by
    symm
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [kap_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : s - 1 < x)]
      simp
  rw [e1, sum_mul_blocks _ p (m + 1), bb_cast, ← e2, sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro r hr
  rw [k_lucas p m s a r hs hsp (mem_range.mp hr)]

end OMA.SisterKappa


namespace OMA.SisterKappa

open Finset OMA.SisterSeed

theorem hinvsq_ex : ∃ f : ∀ (n p : ℕ), ZMod n, ∀ (n p : ℕ), f n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod n)⁻¹) ^ 2 :=
  ⟨fun (n p : ℕ) => ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod n)⁻¹) ^ 2, fun _ _ => rfl⟩

theorem hinvsq_def : ∀ (n p : ℕ), Classical.choose hinvsq_ex n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod n)⁻¹) ^ 2 :=
  Classical.choose_spec hinvsq_ex

theorem h2_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) ((Classical.choose hinvsq_ex) (p ^ E) p) = (Classical.choose hinvsq_ex) (p ^ w) p := by
  simp only [hinvsq_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_pow, cast_inv p E w l hp hwE (mem_filter.mp hl).2]

theorem p_inv3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    (p : ZMod (p ^ 2)) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 = 0 := by
  have := p_kills p 2 k 3 hp (by norm_num) (by norm_num) (by omega)
  rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at this

theorem blk_shift (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a : ℕ) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((p * a + l : ℕ)) : ZMod (p ^ 2))⁻¹) ^ 2 =
      (Classical.choose hinvsq_ex) (p ^ 2) p := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have h3 := p_inv3 p hp h5 1
  rw [mul_one] at h3
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p * a + l : ℕ)) : ZMod (p ^ 2))⁻¹) ^ 2 =
        (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 -
          2 * (a : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3) := by
    intro l hl
    have hu := unit_nat p 2 l hp (mem_filter.mp hl).2
    rw [show (((p * a + l : ℕ)) : ZMod (p ^ 2)) = (l : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * a by
        push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul])]
    linear_combination ((a : ZMod (p ^ 2)) ^ 2 * (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 4) * hz
  rw [sum_congr rfl key, sum_sub_distrib, ← mul_sum, ← mul_sum, h3, mul_zero, sub_zero]
  exact (hinvsq_def (p ^ 2) p).symm

theorem blk2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ∀ k : ℕ,
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 =
      (k : ZMod (p ^ 2)) * (Classical.choose hinvsq_ex) (p ^ 2) p
  | 0 => by simp
  | k + 1 => by
    have IH := blk2 p hp h5 k
    have hb : ∑ l ∈ range p, (if ¬ p ∣ p * k + l then
        ((((p * k + l : ℕ)) : ZMod (p ^ 2))⁻¹) ^ 2 else 0) = (Classical.choose hinvsq_ex) (p ^ 2) p := by
      rw [← blk_shift p hp h5 k, sum_filter]
      apply sum_congr rfl; intro l _
      simp only [Nat.dvd_add_right (dvd_mul_right p k)]
    rw [sum_filter] at IH ⊢
    rw [mul_add, mul_one, sum_range_add, IH, hb]
    push_cast; ring

theorem sq_prod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (k : ℕ) (x : ZMod (p ^ 4)) :
    (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ZMod (p ^ 4))) ^ 2 *
        (1 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * x * (x + (k : ZMod (p ^ 4)))) := by
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY : p ∣ p * k := dvd_mul_right p k
  have hmem : ∀ i ∈ S, i < p * k ∧ ¬ p ∣ i := fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hcomp : ∀ i ∈ S, ¬ p ∣ (p * k - i) := by
    intro i hi h
    obtain ⟨h1, h2'⟩ := hmem i hi
    apply h2'
    have := Nat.dvd_sub hY h
    rwa [Nat.sub_sub_self h1.le] at this
  have hcast : ∀ (n : ℕ), ∀ i ∈ S, ((p * k - i : ℕ) : ZMod n) = (p : ZMod n) * k - i := by
    intro n i hi
    rw [Nat.cast_sub (hmem i hi).1.le]; push_cast; ring
  have hz4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := pow_self_zero p 4
  have hz2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have hrefl := reflect_gen p (p * k) hY (fun i => (p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))
  have hreflF := reflect_gen p (p * k) hY (fun i => (i : ZMod (p ^ 4)))
  rw [← hS] at hrefl hreflF

  set b : ℕ → ZMod (p ^ 4) := fun i => ((i : ℕ) : ZMod (p ^ 4))⁻¹ * (((p * k - i : ℕ) : ZMod (p ^ 4)))⁻¹
    with hbdef
  have hb2 : (p : ZMod (p ^ 4)) ^ 2 * ∑ i ∈ S, b i =
      (p : ZMod (p ^ 4)) ^ 2 * (-(k : ZMod (p ^ 4)) * (Classical.choose hinvsq_ex) (p ^ 4) p) := by
    have := lift p 4 2 hp (by norm_num) (∑ i ∈ S, b i) (-(k : ZMod (p ^ 4)) * (Classical.choose hinvsq_ex) (p ^ 4) p) (by
      rw [map_sum, map_mul, map_neg, map_natCast, h2_map p hp 4 2 (by norm_num)]
      have e1 : ∀ i ∈ S, ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) (b i) =
          -(((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 -
            (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3) := by
        intro i hi
        rw [hbdef]
        simp only
        rw [map_mul, cast_inv p 4 2 i hp (by norm_num) (hmem i hi).2,
          cast_inv p 4 2 (p * k - i) hp (by norm_num) (hcomp i hi), hcast _ i hi]
        have hu0 := unit_nat p 2 i hp (hmem i hi).2
        have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
          rw [inv_neg' _ hu0, neg_mul_neg, hu0]
        rw [show (p : ZMod (p ^ 2)) * k - i = -(i : ZMod (p ^ 2)) + p * k by ring,
          inv_add_nil _ _ hu (by rw [mul_pow, hz2, zero_mul]), inv_neg' _ hu0]
        ring
      rw [sum_congr rfl e1, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, hS,
        blk2 p hp h5 k, p_inv3 p hp h5 k]
      ring)
    rwa [show (4 : ℕ) - 2 = 2 from rfl] at this
  have hab : ∀ i ∈ S, ((i : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i)) * b i = 1 := by
    intro i hi
    rw [hbdef]; simp only
    rw [← hcast _ i hi]
    have h1 := unit_nat p 4 i hp (hmem i hi).2
    have h2' := unit_nat p 4 (p * k - i) hp (hcomp i hi)
    linear_combination (((p * k - i : ℕ) : ZMod (p ^ 4)) * (((p * k - i : ℕ) : ZMod (p ^ 4)))⁻¹) * h1 + h2'
  have ht : ((p : ZMod (p ^ 4)) ^ 2 * (x * (x + (k : ZMod (p ^ 4))))) ^ 2 = 0 := by
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hz4, zero_mul]
  have hpa := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i)) b
    ((p : ZMod (p ^ 4)) ^ 2 * (x * (x + (k : ZMod (p ^ 4))))) ht S hab
  have hA : ∏ i ∈ S, (i : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i) =
      (∏ i ∈ S, (i : ZMod (p ^ 4))) ^ 2 := by
    rw [prod_mul_distrib, sq]
    congr 1
    rw [← hreflF]
    apply prod_congr rfl
    intro i hi
    rw [hcast _ i hi]
  calc (∏ i ∈ S, ((p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))) ^ 2
      = (∏ i ∈ S, ((p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))) *
          ∏ i ∈ S, ((p : ZMod (p ^ 4)) * x + ((p * k - i : ℕ) : ZMod (p ^ 4))) := by
        rw [hrefl, sq]
    _ = ∏ i ∈ S, ((i : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i) +
          (p : ZMod (p ^ 4)) ^ 2 * (x * (x + (k : ZMod (p ^ 4))))) := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [hcast _ i hi]; ring
    _ = _ := by
        rw [hpa, hA]
        linear_combination ((∏ i ∈ S, (i : ZMod (p ^ 4))) ^ 2 * x * (x + (k : ZMod (p ^ 4)))) * hb2 -
          ((∏ i ∈ S, (i : ZMod (p ^ 4))) ^ 2 * x * (x + (k : ZMod (p ^ 4))) * (p : ZMod (p ^ 4)) ^ 2 *
            (k : ZMod (p ^ 4))) * hν

theorem a_term (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (M k : ℕ) (hM : 0 < M) (hk : k < M) :
    2 * ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 4)) =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) *
          (3 * (M : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) := by
  have tid := term_id p M k hp.pos hM hk
  rw [filter_succ] at tid
  have tid4 := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid4
  have hz4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := pow_self_zero p 4
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  set t1 : ZMod (p ^ 4) := ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k) : ℕ)) : ZMod (p ^ 4)) with ht1
  set t0 : ZMod (p ^ 4) := (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) :
    ZMod (p ^ 4)) with ht0
  set F := ∏ i ∈ S, (i : ZMod (p ^ 4)) with hF
  set Q := ∏ i ∈ S, ((p : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) - (i : ZMod (p ^ 4))) with hQd
  set R := ∏ i ∈ S, ((p : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) + (i : ZMod (p ^ 4))) with hRd
  have hFu : IsUnit F := isUnit_F p 4 (p * k) hp
  have hQ : Q ^ 2 = F ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (-(M : ZMod (p ^ 4))) * (-(M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) := by
    rw [← sq_prod p hp h5 ν hν k (-(M : ZMod (p ^ 4))), hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  have hR2 := sq_prod p hp h5 ν hν k (M : ZMod (p ^ 4))
  have hcg := core_gen p 3 2 1 k hp h5 ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M : ℤ) * (M + k), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  rw [← hS, ← hRd, ← hF] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M : ZMod (p ^ 4)) * ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 4)) ^ 3 * (c : ZMod (p ^ 4))) * hRc -
      (p : ZMod (p ^ 4)) ^ 2 * (c : ZMod (p ^ 4)) ^ 2 * hz4
  apply (hFu.pow 3).mul_left_cancel
  linear_combination 2 * tid4 + t0 * Q ^ 2 * h2R +
    t0 * F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M : ZMod (p ^ 4)) * ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) * hQ +
    t0 * F ^ 3 * (p : ZMod (p ^ 4)) ^ 2 * ν ^ 2 * (k : ZMod (p ^ 4)) ^ 2 * (-(M : ZMod (p ^ 4))) *
      (-(M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4))) * (M : ZMod (p ^ 4)) *
      ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4))) * hz4

theorem a_sum (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (N : ℕ) (hN : 0 < N) :
    2 * ∑ k ∈ range (N + 1), (((Classical.choose tt_ex) (p * N) (p * k) : ℕ) : ZMod (p ^ 4)) =
      ∑ k ∈ range (N + 1), (((Classical.choose tt_ex) N k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) *
          (3 * (N : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with h | h
  · simpa only [tt_def] using a_term p hp h5 ν hν N k hN h
  · subst h
    have h0 : 0 < p * k := Nat.mul_pos hp.pos hN
    simp [tt_def, Nat.choose_eq_zero_of_lt (by omega : p * k - 1 < p * k),
      Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]

end OMA.SisterKappa


namespace OMA.SisterKappa

open Finset OMA.SisterSeed

theorem hh_ex : ∃ f : ∀ (n p L : ℕ), ZMod n, ∀ (n p L : ℕ), f n p L = ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod n)⁻¹ :=
  ⟨fun (n p L : ℕ) => ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod n)⁻¹, fun _ _ _ => rfl⟩

theorem hh_def : ∀ (n p L : ℕ), Classical.choose hh_ex n p L = ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod n)⁻¹ :=
  Classical.choose_spec hh_ex

theorem CC_ex : ∃ f : ∀ (n p : ℕ), ZMod n, ∀ (n p : ℕ), f n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod n)⁻¹) ^ 3 + (((l : ℕ) : ZMod n)⁻¹) ^ 2 * (Classical.choose hh_ex) n p l) :=
  ⟨fun (n p : ℕ) => ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod n)⁻¹) ^ 3 + (((l : ℕ) : ZMod n)⁻¹) ^ 2 * (Classical.choose hh_ex) n p l), fun _ _ => rfl⟩

theorem CC_def : ∀ (n p : ℕ), Classical.choose CC_ex n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod n)⁻¹) ^ 3 + (((l : ℕ) : ZMod n)⁻¹) ^ 2 * (Classical.choose hh_ex) n p l) :=
  Classical.choose_spec CC_ex

theorem hh_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) (L : ℕ) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) ((Classical.choose hh_ex) (p ^ E) p L) = (Classical.choose hh_ex) (p ^ w) p L := by
  simp only [hh_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [cast_inv p E w l hp hwE (mem_filter.mp hl).2]

theorem CC_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) ((Classical.choose CC_ex) (p ^ E) p) = (Classical.choose CC_ex) (p ^ w) p := by
  simp only [CC_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_add, map_mul, map_pow, map_pow, cast_inv p E w l hp hwE (mem_filter.mp hl).2,
    hh_map p hp E w hwE]

theorem hh_img (p E L : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) :
    ZMod.castHom h (ZMod p) ((Classical.choose hh_ex) (p ^ E) p L) = ∑ l ∈ range L, (l : ZMod p)⁻¹ := by
  simp only [hh_def]
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [cinv (p ^ E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd, ZMod.inv_zero]

theorem hh_shift (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 2)) * (Classical.choose hh_ex) (p ^ 2) p (p * q + l) = (p : ZMod (p ^ 2)) * (Classical.choose hh_ex) (p ^ 2) p l := by
  have := Fact.mk hp
  have h : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  have := lift1 p 2 hp (by norm_num) h ((Classical.choose hh_ex) (p ^ 2) p (p * q + l)) ((Classical.choose hh_ex) (p ^ 2) p l) (by
    rw [hh_img p 2 _ hp h, hh_img p 2 _ hp h, sum_range_add]
    have h1 := blocks_p p (fun x => (x⁻¹) ^ 1) q
    rw [inv_pow_sum p 1 (by omega), smul_zero] at h1
    simp only [pow_one] at h1
    rw [h1, zero_add]
    apply sum_congr rfl
    intro j _
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add])
  rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at this

theorem k_cong (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : 0 < N) (x : ℕ) :
    ((((p * N - 1).choose x) ^ 2 * (p * N + x).choose x : ℕ) : ZMod (p ^ 2)) =
      (((Classical.choose kap_ex) N (x / p) : ℕ) : ZMod (p ^ 2)) *
        (1 - (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) * (Classical.choose hh_ex) (p ^ 2) p (x + 1)) := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have A1 := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) (choose_sub_id p N hN hp.pos x)
  have A2 := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) (choose_add_id p N x)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_sub, Int.cast_add] at A1 A2
  set S := (range (x + 1)).filter (fun i => ¬ p ∣ i) with hS
  have hHdef : (Classical.choose hh_ex) (p ^ 2) p (x + 1) = ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [hS, hh_def]
  rw [hHdef]
  set H := ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 2))⁻¹ with hH
  set F := ∏ i ∈ S, ((i : ℕ) : ZMod (p ^ 2)) with hF
  set PN := ∏ i ∈ S, ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) with hPNd
  set PP := ∏ i ∈ S, ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) + (i : ZMod (p ^ 2))) with hPPd
  set Pm := ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 2))) with hPm
  have hFu : IsUnit F := isUnit_F p 2 (x + 1) hp
  have ht : ((p : ZMod (p ^ 2)) * N) ^ 2 = 0 := by rw [mul_pow, hz, zero_mul]
  have hPN : PN = Pm * (1 - (p : ZMod (p ^ 2)) * N * H) := by
    have := prod_add_sq (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 2)))
      (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 2))⁻¹) ((p : ZMod (p ^ 2)) * N) ht S (by
        intro i hi
        rw [neg_mul_neg]; exact unit_nat p 2 i hp (mem_filter.mp hi).2)
    rw [sum_neg_distrib] at this
    rw [hPNd, show ∏ i ∈ S, ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) =
      ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * N) from
        prod_congr rfl (fun i _ => by ring), this]
    ring
  have hPP : PP = F * (1 + (p : ZMod (p ^ 2)) * N * H) := by
    have := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 2)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 2))⁻¹) ((p : ZMod (p ^ 2)) * N) ht S (by
        intro i hi
        exact unit_nat p 2 i hp (mem_filter.mp hi).2)
    rw [hPPd, show ∏ i ∈ S, ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) + (i : ZMod (p ^ 2))) =
      ∏ i ∈ S, (((i : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * N) from
        prod_congr rfl (fun i _ => by ring), this]
  have hPm2 : Pm ^ 2 = F ^ 2 := by
    rw [hPm, hF, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  simp only [kap_def]
  push_cast
  apply (hFu.pow 3).mul_left_cancel
  set C1 := (((N - 1).choose (x / p) : ℕ) : ZMod (p ^ 2))
  set C2 := (((N + x / p).choose (x / p) : ℕ) : ZMod (p ^ 2))
  set Cs := (((p * N - 1).choose x : ℕ) : ZMod (p ^ 2))
  set Ca := (((p * N + x).choose x : ℕ) : ZMod (p ^ 2))
  set e := (p : ZMod (p ^ 2)) * N * H
  linear_combination (Cs * F + C1 * PN) * Ca * F * A1 + C1 ^ 2 * PN ^ 2 * A2 +
    (PN + Pm * (1 - e)) * C1 ^ 2 * C2 * PP * hPN + C1 ^ 2 * C2 * Pm ^ 2 * (1 - e) ^ 2 * hPP +
    C1 ^ 2 * C2 * (1 - e) ^ 2 * F * (1 + e) * hPm2 -
    C1 ^ 2 * C2 * F ^ 3 * (1 - e) * (N : ZMod (p ^ 2)) ^ 2 * H ^ 2 * hz

theorem b_z2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((p * N : ℕ) : ZMod (p ^ 2)) - ((j : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 2)) *
        ((((j : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
      (∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2))) *
        (-((Classical.choose hinvsq_ex) (p ^ 2) p) + (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) * (Classical.choose CC_ex) (p ^ 2) p) := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have h3 := p_inv3 p hp h5 1
  rw [mul_one] at h3
  rw [filter_succ, sum_filter, sum_mul_blocks _ p N, sum_mul, Nat.cast_mul p N]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) - ((p * q + l : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 2)) *
        ((((p * q + l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
      (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2)) *
        (-((((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) + (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) *
          ((((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 * (Classical.choose hh_ex) (p ^ 2) p l) +
          2 * (q : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3)) := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp : l < p := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 2 l hp hnd
    have hd : (p * q + l - 1) / p = q := by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have hx : p * q + l - 1 + 1 = p * q + l := by omega
    have hc : ((p * q + l : ℕ) : ZMod (p ^ 2)) = ((l : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * q := by
      push_cast; ring
    have hs := hh_shift p hp h5 q l
    rw [k_cong p hp N hN (p * q + l - 1), hd, hx, hc,
      inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul])]
    set H := (Classical.choose hh_ex) (p ^ 2) p (p * q + l)
    set H0 := (Classical.choose hh_ex) (p ^ 2) p l
    set K := (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2))
    set v := (((l : ℕ) : ZMod (p ^ 2)))⁻¹
    set L := ((l : ℕ) : ZMod (p ^ 2))
    set P := (p : ZMod (p ^ 2))
    set n := (N : ZMod (p ^ 2))
    set Q := (q : ZMod (p ^ 2))
    linear_combination
      (-(P * n - (L + P * Q)) * K * (v ^ 3 - 3 * P * Q * v ^ 4) * n) * hs +
      (K * (1 - P * n * H0) * (-v ^ 2 + 3 * P * Q * v ^ 3)) * hu +
      ((P * n - (L + P * Q)) * K * (1 - P * n * H) * (3 * Q ^ 2 * v ^ 5 - P * Q ^ 3 * v ^ 6) +
        K * ((1 - P * n * H0) * (3 * Q ^ 2 - 3 * n * Q) * v ^ 4 - n ^ 2 * H0 * v ^ 3 -
          2 * n * Q * H0 * v ^ 3)) * hz
  rw [sum_congr rfl key, ← mul_sum]
  congr 1
  simp only [hinvsq_def, CC_def]
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum]
  linear_combination (2 * (q : ZMod (p ^ 2))) * h3

theorem b_sum (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose tt_ex) (p * N) j : ℕ) : ZMod (p ^ 4)) =
      (p : ZMod (p ^ 4)) ^ 3 * (N : ZMod (p ^ 4)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 4))) *
        (-ν + (N : ZMod (p ^ 4)) * (Classical.choose CC_ex) (p ^ 4) p) := by
  have term : ∀ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose tt_ex) (p * N) j : ℕ) : ZMod (p ^ 4)) = ((p * N : ℕ) : ZMod (p ^ 4)) ^ 2 *
        ((((p * N : ℕ) : ZMod (p ^ 4)) - ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 4)) *
          ((((j : ℕ) : ZMod (p ^ 4)))⁻¹) ^ 3) := by
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu := unit_nat p 4 j hp hnd
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) (t_id (p * N) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast] at h
    simp only [tt_def]
    set T := ((((p * N).choose j * (p * N - 1).choose j * (p * N + j - 1).choose j : ℕ)) : ZMod (p ^ 4))
    set J := ((j : ℕ) : ZMod (p ^ 4))
    linear_combination (J⁻¹) ^ 3 * h - T * (J ^ 2 * (J⁻¹) ^ 2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term, ← mul_sum]
  set X := ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * N : ℕ) : ZMod (p ^ 4)) - ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 4)) *
          ((((j : ℕ) : ZMod (p ^ 4)))⁻¹) ^ 3) with hX
  set e := ∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 4)) with he
  have hmap : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2))
        (e * (-((Classical.choose hinvsq_ex) (p ^ 4) p) + (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) * (Classical.choose CC_ex) (p ^ 4) p)) := by
    rw [hX, he, map_mul, map_add, map_neg, map_mul, map_mul, map_natCast, map_natCast,
      h2_map p hp 4 2 (by norm_num), CC_map p hp 4 2 (by norm_num), map_sum, map_sum]
    simp only [map_natCast]
    rw [← b_z2 p hp h5 N hN]
    apply sum_congr rfl
    intro j hj
    rw [map_mul, map_mul, map_sub, map_natCast, map_natCast, map_natCast, map_pow,
      cast_inv p 4 2 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl := lift p 4 2 hp (by norm_num) X _ hmap
  rw [show (4 : ℕ) - 2 = 2 from rfl] at hl
  have hpn : ((p * N : ℕ) : ZMod (p ^ 4)) = (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) := by push_cast; ring
  linear_combination (((p * N : ℕ) : ZMod (p ^ 4)) + (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4))) * X * hpn +
    (N : ZMod (p ^ 4)) ^ 2 * hl - (N : ZMod (p ^ 4)) ^ 2 * (p : ZMod (p ^ 4)) ^ 2 * e * hν

end OMA.SisterKappa


namespace OMA.SisterKappa

open Finset OMA.SisterSeed OMA.SisterRank1

theorem XA_ex : ∃ f : ∀ (q n : ℕ), ZMod q, ∀ (q n : ℕ), f q n = ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)) :=
  ⟨fun (q n : ℕ) => ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)), fun _ _ => rfl⟩

theorem XA_def : ∀ (q n : ℕ), Classical.choose XA_ex q n = ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)) :=
  Classical.choose_spec XA_ex

theorem ee_ex : ∃ f : ∀ (q n : ℕ), ZMod q, ∀ (q n : ℕ), f q n = ∑ j ∈ range n, (((Classical.choose kap_ex) n j : ℕ) : ZMod q) :=
  ⟨fun (q n : ℕ) => ∑ j ∈ range n, (((Classical.choose kap_ex) n j : ℕ) : ZMod q), fun _ _ => rfl⟩

theorem ee_def : ∀ (q n : ℕ), Classical.choose ee_ex q n = ∑ j ∈ range n, (((Classical.choose kap_ex) n j : ℕ) : ZMod q) :=
  Classical.choose_spec ee_ex

theorem Phi_ex : ∃ f : ∀ (q p n : ℕ) (ν : ZMod q), ZMod q, ∀ (q p n : ℕ) (ν : ZMod q), f q p n ν = -ν * (Classical.choose XA_ex) q n - 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n :=
  ⟨fun (q p n : ℕ) (ν : ZMod q) => -ν * (Classical.choose XA_ex) q n - 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n, fun _ _ _ _ => rfl⟩

theorem Phi_def : ∀ (q p n : ℕ) (ν : ZMod q), Classical.choose Phi_ex q p n ν = -ν * (Classical.choose XA_ex) q n - 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n :=
  Classical.choose_spec Phi_ex

theorem cc_cast (q n : ℕ) : (((Classical.choose cc_ex) n : ℤ) : ZMod q) = ∑ j ∈ range (n + 1), (((Classical.choose tt_ex) n j : ℕ) : ZMod q) := by
  simp only [cc_def, tt_def]
  rw [Int.cast_natCast, Nat.cast_sum]

theorem h2_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (Classical.choose hinvsq_ex) p p = 0 := by
  have := Fact.mk hp
  simp only [hinvsq_def]
  rw [sum_filter_of_ne]
  · exact inv_pow_sum p 2 (by omega)
  · intro l _ hne hd
    apply hne
    rw [(ZMod.natCast_eq_zero_iff l p).mpr hd, ZMod.inv_zero]
    ring

theorem h2_zero_gen (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) (hn : n = p) : (Classical.choose hinvsq_ex) n p = 0 := by
  subst hn
  exact h2_zero _ hp h5

theorem exists_nu (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ ν : ZMod (p ^ 4), (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν := by
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 4)) (ZMod (p ^ 1)) ((Classical.choose hinvsq_ex) (p ^ 4) p) = 0 := by
    rw [h2_map p hp 4 1 (by norm_num)]
    exact h2_zero_gen p hp h5 (p ^ 1) (pow_one p)
  obtain ⟨ν, hν⟩ := ker_mul p 4 1 hp (by norm_num) _ h0
  exact ⟨ν, by rw [hν, pow_one]⟩

theorem phi_eq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) (hn : 0 < n) :
    2 * ((((Classical.choose cc_ex) (p * n) : ℤ) : ZMod (p ^ 4)) - (((Classical.choose cc_ex) n : ℤ) : ZMod (p ^ 4))) =
      (p : ZMod (p ^ 4)) ^ 3 * (Classical.choose Phi_ex) (p ^ 4) p n ν := by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4)))
    (split_sum p n hp.pos (fun j => (((Classical.choose tt_ex) (p * n) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast] at hc
  rw [cc_cast, cc_cast, hc, b_sum p hp h5 ν hν n hn]
  have hA := a_sum p hp h5 ν hν n hn
  have hA' : ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (n : ZMod (p ^ 4)) *
          (3 * (n : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) =
      2 * ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod (p ^ 4)) -
        (p : ZMod (p ^ 4)) ^ 3 * ν * (Classical.choose XA_ex) (p ^ 4) n := by
    simp only [XA_def]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [Phi_def, ee_def]
  linear_combination hA.trans hA'

theorem phi_lucas (p : ℕ) (hp : p.Prime) (ν : ZMod (p ^ 4)) (h : p ∣ p ^ 4) (m s : ℕ)
    (hs : 1 ≤ s) (hsp : s < p) :
    ZMod.castHom h (ZMod p) ((Classical.choose Phi_ex) (p ^ 4) p (p * m + s) ν) =
      (((Classical.choose bb_ex) m : ℤ) : ZMod p) * ZMod.castHom h (ZMod p) ((Classical.choose Phi_ex) (p ^ 4) p s ν) := by
  have := Fact.mk hp
  have hX : ∑ k ∈ range (p * m + s + 1), (((Classical.choose tt_ex) (p * m + s) k : ℕ) : ZMod p) *
        ((k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) =
      (((Classical.choose bb_ex) m : ℤ) : ZMod p) * ∑ k ∈ range (s + 1), (((Classical.choose tt_ex) s k : ℕ) : ZMod p) *
        ((k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) :=
    sum_t_lucas p m s hs hsp (fun k => (k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) (by
      intro a l
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add])
  have hns : ((p * m + s : ℕ) : ZMod p) = (s : ZMod p) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simp only [Phi_def, XA_def, ee_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_sum, map_natCast, map_ofNat]
  rw [hns, hX, sum_k_lucas p m s hs hsp]
  ring

theorem kappa_lucas (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 4 ∣ (Classical.choose cc_ex) (p * (p * m + s)) - (Classical.choose cc_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p * s) - (Classical.choose cc_ex) s) := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show (p : ℤ) ^ 4 = ((p ^ 4 : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  obtain ⟨ν, hν⟩ := exists_nu p hp h5
  have h : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
  have e1 := phi_eq p hp h5 ν hν (p * m + s) (by omega)
  have e2 := phi_eq p hp h5 ν hν s (by omega)
  have hl := lift1 p 4 hp (by norm_num) h ((Classical.choose Phi_ex) (p ^ 4) p (p * m + s) ν)
    ((((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 4)) * (Classical.choose Phi_ex) (p ^ 4) p s ν) (by
      rw [phi_lucas p hp ν h m s hs hsp, map_mul, map_intCast])
  rw [show (4 : ℕ) - 1 = 3 from rfl] at hl
  have h2u : IsUnit (2 : ZMod (p ^ 4)) := by
    have hc : Nat.Coprime 2 (p ^ 4) :=
      Nat.Coprime.pow_right 4 ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 4)).mpr hc
    simpa using this
  apply h2u.mul_right_eq_zero.mp
  linear_combination e1 - (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 4)) * e2 + hl

theorem kappa_lucas_s (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 4 ∣ (s : ℤ) * ((Classical.choose cc_ex) (p * (p * m + s)) - (Classical.choose cc_ex) (p * m + s)) -
      (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p * s) - (Classical.choose cc_ex) s) * ((p : ℤ) * m + s) := by
  obtain ⟨a, ha⟩ := kappa_lucas p hp h5 m s hs hsp
  have h3 : (p : ℤ) ^ 3 ∣ (Classical.choose cc_ex) (p * s) - (Classical.choose cc_ex) s := by
    have := seed_strong p 1 s hp h5 le_rfl (by omega)
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at this
    rw [mul_comm s p] at this
    simp only [cc_def]
    exact this
  obtain ⟨b, hb⟩ := h3
  exact ⟨(s : ℤ) * a - (Classical.choose bb_ex) m * b * m, by
    linear_combination (s : ℤ) * ha - (Classical.choose bb_ex) m * (p : ℤ) * (m : ℤ) * hb⟩

end OMA.SisterKappa


namespace OMA.SisterRank1

open Finset

theorem not_dvd_coprime {p j : ℕ} (hp : p.Prime) (h : ¬ p ∣ j) (e : ℕ) : Nat.Coprime j (p ^ e) :=
  Nat.Coprime.pow_right e ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem unit_small (p e j : ℕ) (hp : p.Prime) (hj : 0 < j) (hjp : j < p) :
    IsUnit ((j : ℕ) : ZMod (p ^ e)) :=
  (ZMod.isUnit_iff_coprime j (p ^ e)).2
    (not_dvd_coprime hp (fun h => by have := Nat.le_of_dvd hj h; omega) e)

theorem dvd_choose_of_not_dvd (p N j : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hN : p ∣ N) :
    p ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hN _
  have hc : Nat.Coprime j p := by simpa using not_dvd_coprime hp hj 1
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hc) this)

theorem sq_zero (p : ℕ) : ((p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

theorem choose_mul_mod_sq (p : ℕ) (hp : p.Prime) :
    ∀ a b : ℕ, (((p * a).choose (p * b) : ℕ) : ZMod (p ^ 2)) = ((a.choose b : ℕ) : ZMod (p ^ 2)) := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  intro a
  induction a with
  | zero =>
    intro b
    rcases b with _ | b
    · simp
    · rw [Nat.mul_zero, Nat.choose_eq_zero_of_lt (by positivity), Nat.choose_eq_zero_of_lt (by omega)]
  | succ a ih =>
    intro b
    rcases b with _ | b
    · simp
    have hv : (p * (a + 1)).choose (p * (b + 1)) =
        ∑ i ∈ range (p * (b + 1) + 1), p.choose i * (p * a).choose (p * (b + 1) - i) := by
      rw [show p * (a + 1) = p + p * a by ring, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ i ∈ range (p * (b + 1) + 1),
        (((p.choose i * (p * a).choose (p * (b + 1) - i) : ℕ)) : ZMod (p ^ 2)) =
          (if i = 0 then (((p * a).choose (p * (b + 1)) : ℕ) : ZMod (p ^ 2)) else 0)
          + (if i = p then (((p * a).choose (p * b) : ℕ) : ZMod (p ^ 2)) else 0) := by
      intro i hi
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with h0 | hi0
      · subst h0; simp [show (0 : ℕ) ≠ p by omega]
      rcases lt_trichotomy i p with hlt | heq | hgt
      · rw [if_neg (by omega), if_neg (by omega), zero_add, ZMod.natCast_eq_zero_iff, pow_two]
        apply mul_dvd_mul (hp.dvd_choose_self (by omega) hlt)
        apply dvd_choose_of_not_dvd p _ _ hp _ (dvd_mul_right p a)
        intro hd
        have : p ∣ i := by
          have h2 : p ∣ (p * (b + 1) - i) + i := by
            rw [show p * (b + 1) - i + i = p * (b + 1) by omega]; exact dvd_mul_right _ _
          exact (Nat.dvd_add_right hd).1 h2
        exact absurd (Nat.le_of_dvd hi0 this) (by omega)
      · rw [if_neg (by omega), if_pos heq, zero_add, heq, Nat.choose_self, one_mul,
          show p * (b + 1) - p = p * b by rw [Nat.mul_succ]; omega]
      · rw [if_neg (by omega), if_neg (by omega), Nat.choose_eq_zero_of_lt hgt]; simp
    rw [hv, Nat.cast_sum, sum_congr rfl hterm, sum_add_distrib]
    simp only [Finset.sum_ite_eq', mem_range]
    rw [if_pos (by omega), if_pos (by nlinarith), ih (b + 1), ih b, Nat.choose_succ_succ']
    push_cast; ring

theorem split_sum {R : Type*} [AddCommMonoid R] (p M : ℕ) (hp : 0 < p) (f : ℕ → R) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

theorem bb_pm (p m : ℕ) (hp : p.Prime) :
    (((Classical.choose bb_ex) (p * m) : ℤ) : ZMod (p ^ 2)) = (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) := by
  simp only [bb_def]
  push_cast
  rw [split_sum p m hp.pos]
  have h2 : ∑ j ∈ (range (p * m + 1)).filter (fun j => ¬ p ∣ j),
      (((p * m).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 * (((p * m + j).choose j : ℕ) : ZMod (p ^ 2)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_filter] at hj
    have hd := dvd_choose_of_not_dvd p (p * m) j hp hj.2 (dvd_mul_right p m)
    rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hd 2), zero_mul]
  rw [h2, add_zero]
  apply sum_congr rfl
  intro k _
  rw [← mul_add, choose_mul_mod_sq p hp, choose_mul_mod_sq p hp]

theorem bb_zero : (Classical.choose bb_ex) 0 = 1 := by simp [bb_def]
theorem bb_one : (Classical.choose bb_ex) 1 = 3 := by simp [bb_def, sum_range_succ]

theorem homog {R : Type*} [CommRing R] (p : ℕ) (hu : ∀ j, 0 < j → j < p → IsUnit ((j : ℕ) : R))
    (w : ℕ → R) (h0 : w 0 = 0) (h1 : 1 < p → w 1 = 0)
    (hstep : ∀ s, s + 2 < p → ((s : R) + 2) ^ 2 * w (s + 2) =
      (11 * ((s : R) + 1) ^ 2 + 11 * ((s : R) + 1) + 3) * w (s + 1) + ((s : R) + 1) ^ 2 * w s) :
    ∀ s, s < p → w s = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases s with _ | _ | s
    · exact h0
    · exact h1 hs
    · have e := hstep s hs
      rw [ih (s + 1) (by omega) (by omega), ih s (by omega) (by omega)] at e
      have hu2 : IsUnit (((s : R) + 2) ^ 2) := by
        have := (hu (s + 2) (by omega) hs).pow 2
        push_cast at this; exact this
      have : ((s : R) + 2) ^ 2 * w (s + 2) = 0 := by rw [e]; ring
      exact (hu2.mul_right_eq_zero).1 this

theorem int_mod_p_of_sq (p : ℕ) (x y : ℤ) (h : (x : ZMod (p ^ 2)) = (y : ZMod (p ^ 2))) :
    (x : ZMod p) = (y : ZMod p) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  push_cast at h
  exact dvd_trans (Dvd.intro_left _ (pow_two (p : ℤ)).symm) h

theorem lucas_b (p m : ℕ) (hp : p.Prime) :
    ∀ s, s < p → (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod p) = (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p) := by
  have hp1 := hp.one_lt
  have hX : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; intro s _; simp [bb_zero]
  have hw := homog (R := ZMod p) p
    (fun j hj hjp => (ZMod.isUnit_iff_coprime j p).2 (by
      simpa using not_dvd_coprime hp (fun h => by have := Nat.le_of_dvd hj h; omega) 1))
    (fun s => (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod p) - (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p))
  refine fun s hs => sub_eq_zero.1 (hw ?_ ?_ ?_ s hs)
  · simp only [add_zero, bb_zero, Int.cast_one, mul_one, sub_eq_zero]
    exact int_mod_p_of_sq p _ _ (bb_pm p m hp)
  · intro _
    have e := apery_rec (p * m - 1)
    rw [show p * m - 1 + 2 = p * m + 1 by have := Nat.mul_pos hp.pos hm; omega,
      show p * m - 1 + 1 = p * m + 0 by have := Nat.mul_pos hp.pos hm; omega] at e
    have e' := congrArg (Int.cast : ℤ → ZMod p) e
    have hc : (((p * m - 1 : ℕ) : ℤ) : ZMod p) + 1 = 0 := by
      have : ((p * m - 1 : ℕ) : ℤ) + 1 = ((p * m : ℕ) : ℤ) := by
        have := Nat.mul_pos hp.pos hm; omega
      rw [← Int.cast_one, ← Int.cast_add, this]; push_cast; rw [hX, zero_mul]
    have h0 := int_mod_p_of_sq p _ _ (bb_pm p m hp)
    push_cast at e' hc
    rw [bb_one]; push_cast
    have hc2 : ((p * m - 1 : ℕ) : ZMod p) = -1 := by linear_combination hc
    rw [hc2] at e'
    try simp only [add_zero] at e'
    rw [h0] at e'
    linear_combination e'
  · intro s hs
    have e := apery_rec (p * m + s)
    have eb := apery_rec s
    have e' := congrArg (Int.cast : ℤ → ZMod p) e
    have eb' := congrArg (Int.cast : ℤ → ZMod p) eb
    push_cast at e' eb'
    rw [hX, zero_mul, zero_add] at e'
    rw [show p * m + s + 2 = p * m + (s + 2) by ring, show p * m + s + 1 = p * m + (s + 1) by ring] at e'
    linear_combination e' - (((Classical.choose bb_ex) m : ℤ) : ZMod p) * eb'

theorem lift (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s < p) :
    ((p : ℕ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod (p ^ 2)) =
      ((p : ℕ) : ZMod (p ^ 2)) * ((((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) s : ℤ) : ZMod (p ^ 2))) := by
  have h := lucas_b p m hp s hs
  have h' : (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod p) = (((Classical.choose bb_ex) m * (Classical.choose bb_ex) s : ℤ) : ZMod p) := by push_cast; exact h
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h'
  have e : (Classical.choose bb_ex) (p * m + s) = (Classical.choose bb_ex) m * (Classical.choose bb_ex) s - (p : ℤ) * t := by linear_combination -ht
  rw [e]; push_cast
  linear_combination (-(t : ZMod (p ^ 2))) * sq_zero p

theorem ustep (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((s : ZMod (p ^ 2)) + 2) ^ 2 * (((Classical.choose bb_ex) (p * m + (s + 2)) : ℤ) : ZMod (p ^ 2)) =
      (11 * ((s : ZMod (p ^ 2)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 2)) + 1) + 3) *
          (((Classical.choose bb_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2))
        + ((s : ZMod (p ^ 2)) + 1) ^ 2 * (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod (p ^ 2))
        + ((p : ℕ) : ZMod (p ^ 2)) * ((m : ℕ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) *
          ((22 * ((s : ZMod (p ^ 2)) + 1) + 11) * (((Classical.choose bb_ex) (s + 1) : ℤ) : ZMod (p ^ 2))
            + 2 * ((s : ZMod (p ^ 2)) + 1) * (((Classical.choose bb_ex) s : ℤ) : ZMod (p ^ 2))
            - 2 * ((s : ZMod (p ^ 2)) + 2) * (((Classical.choose bb_ex) (s + 2) : ℤ) : ZMod (p ^ 2))) := by
  have e := apery_rec (p * m + s)
  rw [show p * m + s + 2 = p * m + (s + 2) by ring, show p * m + s + 1 = p * m + (s + 1) by ring] at e
  have e' := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) e
  push_cast at e'
  have l2 := lift p m hp (s + 2) hs
  have l1 := lift p m hp (s + 1) (by omega)
  have l0 := lift p m hp s (by omega)
  set X := ((p : ℕ) : ZMod (p ^ 2))
  set M := ((m : ℕ) : ZMod (p ^ 2))
  set u2 := (((Classical.choose bb_ex) (p * m + (s + 2)) : ℤ) : ZMod (p ^ 2))
  set u1 := (((Classical.choose bb_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2))
  set u0 := (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod (p ^ 2))
  linear_combination e' + (-2 * ((s : ZMod (p ^ 2)) + 2) * M) * l2
    + ((22 * ((s : ZMod (p ^ 2)) + 1) + 11) * M) * l1 + (2 * ((s : ZMod (p ^ 2)) + 1) * M) * l0
    + (M ^ 2 * (-u2 + 11 * u1 + u0)) * sq_zero p

theorem ubase (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (((Classical.choose bb_ex) (p * m + 1) : ℤ) : ZMod (p ^ 2)) =
      3 * (((Classical.choose bb_ex) (p * m) : ℤ) : ZMod (p ^ 2))
        + 5 * ((p : ℕ) : ZMod (p ^ 2)) * ((m : ℕ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) := by
  have hpm : 1 ≤ p * m := Nat.mul_pos hp.pos hm
  have e := apery_rec (p * m - 1)
  rw [show p * m - 1 + 2 = p * m + 1 by omega, show p * m - 1 + 1 = p * m by omega] at e
  have e' := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) e
  push_cast at e'
  have hn : ((p * m - 1 : ℕ) : ZMod (p ^ 2)) = ((p : ℕ) : ZMod (p ^ 2)) * ((m : ℕ) : ZMod (p ^ 2)) - 1 := by
    rw [Nat.cast_sub hpm, Nat.cast_mul, Nat.cast_one]
  rw [hn] at e'
  have l1 := lift p m hp 1 hp.one_lt
  have l0 := lift p m hp 0 hp.pos
  rw [bb_one] at l1
  rw [bb_zero, add_zero] at l0
  push_cast at l1 l0
  set X := ((p : ℕ) : ZMod (p ^ 2))
  set M := ((m : ℕ) : ZMod (p ^ 2))
  set u1 := (((Classical.choose bb_ex) (p * m + 1) : ℤ) : ZMod (p ^ 2))
  set u0 := (((Classical.choose bb_ex) (p * m) : ℤ) : ZMod (p ^ 2))
  linear_combination e' + (-2 * M) * l1 + (11 * M) * l0
    + (M ^ 2 * (-u1 + 11 * u0 + (((Classical.choose bb_ex) (p * m - 1) : ℤ) : ZMod (p ^ 2)))) * sq_zero p

theorem rank_one_b (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s < p) :
    (p : ℤ) ^ 2 ∣ 3 * (Classical.choose bb_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + s) - 3 * (Classical.choose bb_ex) s) := by
  have hp1 := hp.one_lt
  rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [bb_zero]
  set Bm := (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2))
  set M := ((m : ℕ) : ZMod (p ^ 2))
  have hw := homog (R := ZMod (p ^ 2)) p (fun j hj hjp => unit_small p 2 j hp hj hjp)
    (fun s => 3 * (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod (p ^ 2)) - 3 * Bm * (((Classical.choose bb_ex) s : ℤ) : ZMod (p ^ 2))
      - M * Bm * ((((Classical.choose bb_ex) (p + s) : ℤ) : ZMod (p ^ 2)) - 3 * (((Classical.choose bb_ex) s : ℤ) : ZMod (p ^ 2))))
  have hu0 : (((Classical.choose bb_ex) (p * m) : ℤ) : ZMod (p ^ 2)) = Bm := bb_pm p m hp
  have hv0 : (((Classical.choose bb_ex) p : ℤ) : ZMod (p ^ 2)) = 3 := by
    have := bb_pm p 1 hp; rw [mul_one, bb_one] at this; rw [this]; push_cast; ring
  refine hw ?_ ?_ ?_ s hs
  · simp only [add_zero, bb_zero, Int.cast_one, mul_one]
    rw [hu0, hv0]; ring
  · intro _
    have ubm := ubase p m hp hm
    have ub1 := ubase p 1 hp one_pos
    simp only [mul_one, Nat.cast_one] at ub1
    rw [bb_one] at ub1 ⊢
    push_cast at ub1 ⊢
    linear_combination 3 * ubm - M * Bm * ub1 + 9 * hu0 - 3 * M * Bm * hv0
  · intro s hs2
    have Um := ustep p m hp s hs2
    have U1 := ustep p 1 hp s hs2
    simp only [mul_one, Nat.cast_one] at U1
    rw [bb_one] at U1
    push_cast at U1
    have rb := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (apery_rec s)
    push_cast at rb
    rw [show p + (s + 2) = p + s + 2 by ring, show p + (s + 1) = p + s + 1 by ring] at U1
    rw [show p + (s + 2) = p + s + 2 by ring, show p + (s + 1) = p + s + 1 by ring]
    linear_combination 3 * Um - M * Bm * U1 + (-3 * Bm + 3 * M * Bm) * rb

theorem rank_one_c (p m s : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 2 ∣ 3 * (Classical.choose cc_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose cc_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have d1 := rank_one_b p m hp (t + 1) hsp
  have d0 := rank_one_b p m hp t (by omega)
  have f1 := five_c (p * m + t)
  have f2 := five_c t
  have f3 := five_c (p + t)
  rw [show p * m + t + 1 = p * m + (t + 1) by ring] at f1
  rw [show p + t + 1 = p + (t + 1) by ring] at f3
  have key : (3 * (Classical.choose cc_ex) (p * m + (t + 1)) - 3 * (Classical.choose bb_ex) m * (Classical.choose cc_ex) (t + 1)
      - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p + (t + 1)) - 3 * (Classical.choose cc_ex) (t + 1))) * 5 =
      (3 * (Classical.choose bb_ex) (p * m + (t + 1)) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) (t + 1) - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + (t + 1)) - 3 * (Classical.choose bb_ex) (t + 1)))
      + 2 * (3 * (Classical.choose bb_ex) (p * m + t) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) t - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + t) - 3 * (Classical.choose bb_ex) t)) := by
    linear_combination 3 * f1 - 3 * (Classical.choose bb_ex) m * f2 - (m : ℤ) * (Classical.choose bb_ex) m * f3 + 3 * (m : ℤ) * (Classical.choose bb_ex) m * f2
  have hd : (p : ℤ) ^ 2 ∣ _ * 5 := key ▸ dvd_add d1 (dvd_mul_of_dvd_right d0 2)
  have hcop : IsCoprime ((p : ℤ) ^ 2) 5 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc : Nat.Coprime (p ^ 2) 5 :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp (by norm_num)).2 h5)
    have h := Int.gcd_natCast_natCast (p ^ 2) 5
    push_cast at h
    rw [h]; exact hc
  exact hcop.dvd_of_dvd_mul_right hd

theorem rank_one_explicit (p m s : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 2 ∣
      3 * ((∑ j ∈ range (p * m + s + 1), (p * m + s).choose j * (p * m + s - 1).choose j *
            (p * m + s + j - 1).choose j : ℕ) : ℤ)
      - 3 * (∑ k ∈ range (m + 1), ((m.choose k : ℕ) : ℤ) ^ 2 * (((m + k).choose k : ℕ) : ℤ)) *
          ((∑ j ∈ range (s + 1), s.choose j * (s - 1).choose j * (s + j - 1).choose j : ℕ) : ℤ)
      - (m : ℤ) * (∑ k ∈ range (m + 1), ((m.choose k : ℕ) : ℤ) ^ 2 * (((m + k).choose k : ℕ) : ℤ)) *
          (((∑ j ∈ range (p + s + 1), (p + s).choose j * (p + s - 1).choose j *
              (p + s + j - 1).choose j : ℕ) : ℤ)
            - 3 * ((∑ j ∈ range (s + 1), s.choose j * (s - 1).choose j * (s + j - 1).choose j : ℕ) : ℤ)) := by
  simpa only [cc_def, bb_def] using rank_one_c p m s hp h5 hs hsp

end OMA.SisterRank1


namespace OMA.SisterPsi

open Finset OMA.SisterRank1

theorem refl_A (n : ℕ) :
    2 * ∑ s ∈ range (n + 1), (s : ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s)
      = (n : ℤ) * ∑ k ∈ range (n + 1), (Classical.choose bb_ex) k * (Classical.choose bb_ex) (n - k) := by
  have h := Finset.sum_range_reflect (fun s => (s : ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s)) (n + 1)
  have h2 : ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℤ) * (Classical.choose bb_ex) (n - j) * (Classical.choose bb_ex) j
      = ∑ s ∈ range (n + 1), (s : ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s) := by
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    simp only [Nat.add_sub_cancel]
    rw [show n - (n - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [← h2]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have hc : ((n - j : ℕ) : ℤ) = (n : ℤ) - j := by omega
  rw [hc]
  ring

theorem refl_B (n : ℕ) :
    2 * ∑ u ∈ range n, ((u : ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u)
      = ((n : ℤ) + 1) * ∑ u ∈ range n, (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u) := by
  have h := Finset.sum_range_reflect (fun u => ((u : ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u)) n
  have h2 : ∑ j ∈ range n, (((n - 1 - j : ℕ) : ℤ) + 1) * (Classical.choose bb_ex) (n - 1 - j) * (Classical.choose bb_ex) j
      = ∑ u ∈ range n, ((u : ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u) := by
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [show n - 1 - (n - 1 - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [← h2]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have hc : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
  rw [hc]
  ring

theorem ten_sum (n : ℕ) :
    10 * ∑ s ∈ range (n + 1), (s : ℤ) * (Classical.choose cc_ex) s * (Classical.choose bb_ex) (n - s)
      = (n : ℤ) * ∑ k ∈ range (n + 1), (Classical.choose bb_ex) k * (Classical.choose bb_ex) (n - k)
        + 2 * ((n : ℤ) + 1) * ∑ u ∈ range n, (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u) := by
  have hA := refl_A n
  have hB := refl_B n
  rw [sum_range_succ'] at hA ⊢
  have e1 : ∀ i ∈ range n, 10 * ((((i + 1 : ℕ) : ℤ)) * (Classical.choose cc_ex) (i + 1) * (Classical.choose bb_ex) (n - (i + 1)))
      = 2 * ((((i + 1 : ℕ) : ℤ)) * (Classical.choose bb_ex) (i + 1) * (Classical.choose bb_ex) (n - (i + 1)))
        + 4 * (((i : ℤ) + 1) * (Classical.choose bb_ex) i * (Classical.choose bb_ex) (n - 1 - i)) := by
    intro i _
    have h5 := five_c i
    rw [show n - 1 - i = n - (i + 1) by omega]
    push_cast
    linear_combination (2 * ((i : ℤ) + 1) * (Classical.choose bb_ex) (n - (i + 1))) * h5
  rw [mul_add, mul_sum, sum_congr rfl e1, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hA ⊢
  linear_combination hA + 2 * hB

theorem ten_sum_mod (p : ℕ) [Fact p.Prime] :
    (10 : ZMod p) * ∑ s ∈ range p, (s : ZMod p) * ((Classical.choose cc_ex) s : ZMod p) * ((Classical.choose bb_ex) (p - 1 - s) : ZMod p)
      = - ∑ k ∈ range p, ((Classical.choose bb_ex) k : ZMod p) * ((Classical.choose bb_ex) (p - 1 - k) : ZMod p) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (ten_sum (p - 1))
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at h
  rw [show p - 1 + 1 = p by omega] at h
  have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self]; simp
  have hc2 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by rw [hc]; ring
  rw [hc2, hc] at h
  linear_combination h

end OMA.SisterPsi


namespace OMA.SisterH3d

open Finset OMA.SisterRank1 OMA.SisterKappa
open scoped Nat

theorem wz3_term (n k : ℕ) :
    3 * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((k : ℚ) * ((n : ℚ) + 1) * (3 * ((n : ℚ) + 1) - k))
      - ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = ((n : ℚ) + 1) * (
        (if k + 1 = 0 then 0 else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k + 1 - 1 : ℕ) : ℚ)) *
          (n.choose (k + 1 - 1) : ℚ) ^ 2 * ((n + 1 + (k + 1 - 1)).choose (k + 1 - 1) : ℚ))
        - (if k = 0 then 0 else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) *
          (n.choose (k - 1) : ℚ) ^ 2 * ((n + 1 + (k - 1)).choose (k - 1) : ℚ))) := by
  rcases k with _ | j
  · simp; ring
  · simp only [Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, if_false]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq n (j + 1) t (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq n j (t + 1) (by omega), cq (n + 1 + j) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f1 (n + (j + 1)) (n + j) (by omega),
        f1 (n + 1 + j) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + 1 + j) j (j + 1) (by omega),
        cq (j + (j + 1)) (j + 1) j (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + 1 + j) (j + j) (by omega),
        f1 (j + (j + 1)) (j + j) (by omega), f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem wz3_int (n : ℕ) :
    3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 2 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) *
          ((k : ℤ) * ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - k))
      = ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) := by
  have hs : ∑ k ∈ range (n + 2),
      (3 * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((k : ℚ) * ((n : ℚ) + 1) * (3 * ((n : ℚ) + 1) - k))
      - ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
    rw [sum_congr rfl (fun k _ => wz3_term n k), ← mul_sum]
    rw [sum_range_sub (fun k : ℕ => if k = 0 then (0 : ℚ) else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) *
          (n.choose (k - 1) : ℚ) ^ 2 * ((n + 1 + (k - 1)).choose (k - 1) : ℚ))]
    simp [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
  have hq : ((3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 2 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) *
          ((k : ℤ) * ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - k))
      - ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [← hs, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have := (Int.cast_eq_zero).1 hq
  linear_combination this

theorem wz3 (q n : ℕ) :
    3 * ((n + 1 : ℕ) : ZMod q) ^ 3 * (Classical.choose ee_ex) q (n + 1) - 2 * ((n + 1 : ℕ) : ZMod q) ^ 2 * (Classical.choose ee_ex) q (n + 1)
      - (Classical.choose XA_ex) q (n + 1) = ((n + 1 : ℕ) : ZMod q) ^ 3 * (((Classical.choose bb_ex) n : ℤ) : ZMod q) := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (wz3_int n)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Int.cast_sum] at h
  have hee : (Classical.choose ee_ex) q (n + 1) = ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ZMod q) ^ 2 * (((n + 1 + k).choose k : ℕ) : ZMod q) := by
    simp only [ee_def, kap_def]
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    push_cast
    simp
  have hXA : (Classical.choose XA_ex) q (n + 1) = ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ZMod q) * ((n.choose k : ℕ) : ZMod q) *
      (((n + k).choose k : ℕ) : ZMod q) * ((k : ZMod q) * ((n : ZMod q) + 1) * (3 * ((n : ZMod q) + 1) - k)) := by
    simp only [XA_def, tt_def]
    apply sum_congr rfl
    intro k _
    rw [show n + 1 - 1 = n by omega, show n + 1 + k - 1 = n + k by omega]
    push_cast; ring
  have hbb : (((Classical.choose bb_ex) n : ℤ) : ZMod q) = ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ZMod q) ^ 2 * (((n + k).choose k : ℕ) : ZMod q) := by
    simp only [bb_def]
    conv_rhs => rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    push_cast; simp
  rw [hee, hXA, hbb]
  push_cast
  linear_combination h

end OMA.SisterH3d


namespace OMA.SisterH3d

open Finset OMA.SisterSeed OMA.SisterKappa

theorem alt_one {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, (-1 : R) ^ k * ((m.choose (k + 1) : ℕ) : R) = 1 := by
  have h := Int.alternating_sum_range_choose (n := m)
  rw [if_neg (by omega), sum_range_succ'] at h
  have h2 := congrArg (Int.cast : ℤ → R) h
  push_cast at h2
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h2
  have : ∑ k ∈ range m, (-1 : R) ^ k * ((m.choose (k + 1) : ℕ) : R) =
      -∑ k ∈ range m, (-1 : R) ^ (k + 1) * ((m.choose (k + 1) : ℕ) : R) := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro k _; ring
  rw [this]; linear_combination -h2

theorem shift_c {R : Type*} [CommRing R] (u : ℕ → R) (n k : ℕ)
    (hn : ((n + 1 : ℕ) : R) * u (n + 1) = 1) (hk : ((k + 1 : ℕ) : R) * u (k + 1) = 1) :
    ((n.choose k : ℕ) : R) * u (k + 1) = u (n + 1) * (((n + 1).choose (k + 1) : ℕ) : R) := by
  have e := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at e hn hk
  linear_combination (-(((n.choose k : ℕ) : R)) * u (k + 1)) * hn +
    (u (n + 1) * u (k + 1)) * e + (u (n + 1) * (((n + 1).choose (k + 1) : ℕ) : R)) * hk

theorem G1 {R : Type*} [CommRing R] (u : ℕ → R) (N : ℕ)
    (hu : ∀ k, 1 ≤ k → k ≤ N → ((k : ℕ) : R) * u k = 1) (n : ℕ) (hn : n ≤ N) :
    ∑ k ∈ range n, (-1 : R) ^ k * ((n.choose (k + 1) : ℕ) : R) * u (k + 1) =
      ∑ k ∈ range n, u (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∑ k ∈ range (n + 1), (-1 : R) ^ k * (((n + 1).choose (k + 1) : ℕ) : R) * u (k + 1) =
        ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose k : ℕ) : R) * u (k + 1) +
        ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose (k + 1) : ℕ) : R) * u (k + 1) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [Nat.choose_succ_succ]; push_cast; ring
    have e2 : ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose k : ℕ) : R) * u (k + 1) =
        u (n + 1) := by
      rw [show u (n + 1) = u (n + 1) *
          ∑ k ∈ range (n + 1), (-1 : R) ^ k * (((n + 1).choose (k + 1) : ℕ) : R) by
        rw [alt_one (n + 1) (by omega), mul_one], mul_sum]
      apply sum_congr rfl; intro k hk
      have hk' := mem_range.mp hk
      rw [mul_assoc, shift_c u n k (hu _ (by omega) hn) (hu _ (by omega) (by omega))]; ring
    rw [e1, e2, sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, ih (by omega), sum_range_succ, add_comm]

theorem G2 {R : Type*} [CommRing R] (u : ℕ → R) (N : ℕ)
    (hu : ∀ k, 1 ≤ k → k ≤ N → ((k : ℕ) : R) * u k = 1) (n : ℕ) (hn : n ≤ N) :
    ∑ k ∈ range n, (-1 : R) ^ k * ((n.choose (k + 1) : ℕ) : R) * u (k + 1) ^ 2 =
      ∑ i ∈ range n, (∑ k ∈ range (i + 1), u (k + 1)) * u (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∑ k ∈ range (n + 1), (-1 : R) ^ k * (((n + 1).choose (k + 1) : ℕ) : R) * u (k + 1) ^ 2 =
        ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose k : ℕ) : R) * u (k + 1) ^ 2 +
        ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose (k + 1) : ℕ) : R) * u (k + 1) ^ 2 := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [Nat.choose_succ_succ]; push_cast; ring
    have e2 : ∑ k ∈ range (n + 1), (-1 : R) ^ k * ((n.choose k : ℕ) : R) * u (k + 1) ^ 2 =
        u (n + 1) * ∑ k ∈ range (n + 1), (-1 : R) ^ k * (((n + 1).choose (k + 1) : ℕ) : R) *
          u (k + 1) := by
      rw [mul_sum]
      apply sum_congr rfl; intro k hk
      have hk' := mem_range.mp hk
      have := shift_c u n k (hu _ (by omega) hn) (hu _ (by omega) (by omega))
      linear_combination ((-1 : R) ^ k * u (k + 1)) * this
    rw [e1, e2, G1 u N hu (n + 1) hn,
      sum_range_succ (fun k => (-1 : R) ^ k * ((n.choose (k + 1) : ℕ) : R) * u (k + 1) ^ 2),
      Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, ih (by omega),
      sum_range_succ (fun i => (∑ k ∈ range (i + 1), u (k + 1)) * u (i + 1))]
    ring

theorem G3 {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) :
    2 * ∑ i ∈ range n, (∑ k ∈ range (i + 1), u (k + 1)) * u (i + 1) =
      (∑ k ∈ range n, u (k + 1)) ^ 2 + ∑ k ∈ range n, u (k + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ, sum_range_succ]
    ring

theorem bin_pm1 {R : Type*} [CommRing R] (p : ℕ) (u : ℕ → R)
    (hu : ∀ k, 1 ≤ k → k ≤ p - 1 → ((k : ℕ) : R) * u k = 1) (hp2 : (p : R) ^ 2 = 0)
    (k : ℕ) (hk : k ≤ p - 1) :
    (((p - 1).choose k : ℕ) : R) = (-1) ^ k * (1 - p * ∑ i ∈ range k, u (i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (p - 1) k)
    have hs : ((p - 1 - k : ℕ) : R) = (p : R) - ((k + 1 : ℕ) : R) := by
      rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega)]
    push_cast at e
    rw [hs, ih (by omega)] at e
    have hk1 := hu (k + 1) (by omega) hk
    push_cast at hk1 e ⊢
    rw [sum_range_succ]
    linear_combination (u (k + 1)) * e -
      ((((p - 1).choose (k + 1) : ℕ) : R) + (-1) ^ k * (1 - p * ∑ i ∈ range k, u (i + 1))) * hk1 -
      ((-1) ^ k * (∑ i ∈ range k, u (i + 1)) * u (k + 1)) * hp2

theorem filt_re {M : Type*} [AddCommMonoid M] (p n : ℕ) (hn : n < p) (f : ℕ → M) :
    ∑ l ∈ (range (n + 1)).filter (fun l => ¬ p ∣ l), f l = ∑ k ∈ range n, f (k + 1) := by
  rw [sum_filter, sum_range_succ', if_neg (by simp), add_zero]
  apply sum_congr rfl; intro k hk
  rw [if_pos (Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hk; omega))]

theorem p_dvd_zero (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2)) (h : (p : ZMod (p ^ 2)) * x = 0) :
    ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 2)) (ZMod (p ^ 1)) x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [pow_one]; exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [← pow_two]; exact h)

theorem glaisher (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) :
    (p : ZMod (p ^ 4)) ^ 3 * (2 * (Classical.choose CC_ex) (p ^ 4) p - 3 * ν) = 0 := by
  have := Fact.mk hp
  set R := ZMod (p ^ 2)
  set u : ℕ → R := fun k => ((k : ℕ) : R)⁻¹ with hu_def
  have hu : ∀ k, 1 ≤ k → k ≤ p - 1 → ((k : ℕ) : R) * u k = 1 := by
    intro k h1 h2'
    exact unit_nat p 2 k hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp2 : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hpp : p - 1 + 1 = p := by omega

  have hS : ∀ i, ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : R)⁻¹) ^ i =
      ∑ k ∈ range (p - 1), u (k + 1) ^ i := by
    intro i
    rw [show range p = range (p - 1 + 1) by rw [hpp]]
    exact filt_re p (p - 1) (by omega) _
  have hS3 : (p : R) * ∑ k ∈ range (p - 1), u (k + 1) ^ 3 = 0 := by
    have := p_kills p 2 1 3 hp (by norm_num) (by norm_num) (by omega)
    rw [mul_one, hS 3] at this
    simpa using this
  have hH1 : (∑ k ∈ range (p - 1), u (k + 1)) ^ 2 = 0 := by
    have h0 : (p : R) * ∑ k ∈ range (p - 1), u (k + 1) = 0 := by
      have := p_kills p 2 1 1 hp (by norm_num) (by norm_num) (by omega)
      rw [mul_one, hS 1] at this
      simpa using this
    obtain ⟨y, hy⟩ := ker_mul p 2 1 hp (by norm_num) _ (p_dvd_zero p hp _ h0)
    rw [hy, mul_pow, pow_one, hp2, zero_mul]

  have hG2 := G2 u (p - 1) hu (p - 1) le_rfl
  have hG3 := G3 u (p - 1)
  have hL : ∑ k ∈ range (p - 1), (-1 : R) ^ k * (((p - 1).choose (k + 1) : ℕ) : R) * u (k + 1) ^ 2 =
      ∑ k ∈ range (p - 1), (-(u (k + 1) ^ 2) + (p : R) * ((∑ i ∈ range k, u (i + 1)) * u (k + 1) ^ 2) +
        (p : R) * u (k + 1) ^ 3) := by
    apply sum_congr rfl; intro k hk
    have hk' := mem_range.mp hk
    rw [bin_pm1 p u hu hp2 (k + 1) (by omega), sum_range_succ, pow_succ (-1 : R) k]
    have hsq : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(1 - (p : R) * (∑ i ∈ range k, u (i + 1) + u (k + 1))) * u (k + 1) ^ 2) * hsq
  rw [hL, sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum] at hG2
  have hT : 2 * (p : R) * ∑ k ∈ range (p - 1), (∑ i ∈ range k, u (i + 1)) * u (k + 1) ^ 2 =
      3 * ∑ k ∈ range (p - 1), u (k + 1) ^ 2 := by
    linear_combination 2 * hG2 + hG3 + hH1 - 2 * hS3

  have hS2 : (Classical.choose hinvsq_ex) (p ^ 2) p = ∑ k ∈ range (p - 1), u (k + 1) ^ 2 := by
    simp only [hinvsq_def]; exact hS 2
  have hC2 : (Classical.choose CC_ex) (p ^ 2) p = ∑ k ∈ range (p - 1), u (k + 1) ^ 3 +
      ∑ k ∈ range (p - 1), (∑ i ∈ range k, u (i + 1)) * u (k + 1) ^ 2 := by
    simp only [CC_def]
    rw [show range p = range (p - 1 + 1) by rw [hpp], filt_re p (p - 1) (by omega), ← sum_add_distrib]
    apply sum_congr rfl; intro k hk
    have hk' := mem_range.mp hk
    simp only [hh_def]
    rw [filt_re p k (by omega)]
    ring
  have hmap := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2))) hν
  rw [h2_map p hp 4 2 (by norm_num), map_mul, map_natCast, hS2] at hmap
  have hz := kill p 4 2 hp (by norm_num) ((p : ZMod (p ^ 4)) * (2 * (Classical.choose CC_ex) (p ^ 4) p - 3 * ν)) (by
    rw [map_mul, map_sub, map_mul, map_mul, map_natCast, map_ofNat, map_ofNat,
      CC_map p hp 4 2 (by norm_num), hC2]
    linear_combination 2 * hS3 + hT + 3 * hmap)
  norm_num at hz
  linear_combination hz

end OMA.SisterH3d


namespace OMA.SisterH3d

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

theorem kappa_closed (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) :
    2 * ((((Classical.choose cc_ex) (p * (n + 1)) : ℤ) : ZMod (p ^ 4)) - (((Classical.choose cc_ex) (n + 1) : ℤ) : ZMod (p ^ 4))) =
      (p : ZMod (p ^ 4)) ^ 3 * (ν * ((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 * (((Classical.choose bb_ex) n : ℤ) : ZMod (p ^ 4))) := by
  rw [phi_eq p hp h5 ν hν (n + 1) (by omega)]
  have hw := wz3 (p ^ 4) n
  have hg := glaisher p hp h5 ν hν
  simp only [Phi_def]
  linear_combination ((p : ZMod (p ^ 4)) ^ 3 * ν) * hw +
    (((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 * (Classical.choose ee_ex) (p ^ 4) (n + 1)) * hg

theorem nz (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hkp : k < p) : ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk hkp

theorem w_dvd (p s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ∣ (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s := by
  have := Fact.mk hp
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have f3 := five_c (p + t)
  have f2 := five_c t
  have l1 := lucas_b p 1 hp (t + 1) hsp
  have l0 := lucas_b p 1 hp t (by omega)
  rw [mul_one, bb_one] at l1 l0
  rw [Nat.add_assoc] at f3
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz p 5 hp (by norm_num) (by omega)
  have e3 := congrArg (Int.cast : ℤ → ZMod p) f3
  have e2 := congrArg (Int.cast : ℤ → ZMod p) f2
  push_cast at e3 e2 l1 l0 ⊢
  have : (5 : ZMod p) * ((((Classical.choose cc_ex) (p + (t + 1)) : ℤ) : ZMod p) - 3 * (((Classical.choose cc_ex) (t + 1) : ℤ) : ZMod p)) = 0 := by
    linear_combination e3 - 3 * e2 + l1 + 2 * l0
  exact (mul_eq_zero.mp this).resolve_left h5

theorem c_lucas (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (((Classical.choose cc_ex) (p * m + s) : ℤ) : ZMod p) = (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose cc_ex) s : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have h1 := rank_one_c p m s hp (by omega) hs hsp
  have h2 : (p : ℤ) ∣ _ := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) h1
  have hw := w_dvd p s hp h7 hs hsp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 hw
  push_cast at h2 hw
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast nz p 3 hp (by norm_num) (by omega)
  apply mul_left_cancel₀ h3
  linear_combination h2 + ((m : ZMod p) * (((Classical.choose bb_ex) m : ℤ) : ZMod p)) * hw

theorem RK (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) (w : ℤ)
    (hw : (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w) :
    (((Classical.choose cc_ex) (p * m + s) : ℤ) : ZMod (p ^ 2)) * ((p * m + s : ℕ) : ZMod (p ^ 2))⁻¹ =
      (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * ((((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹ +
        (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * ((w : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
          ((s : ℕ) : ZMod (p ^ 2))⁻¹ - (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := rank_one_c p m s hp (by omega) hs hsp
  rw [hw] at h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (by exact_mod_cast h1)
  push_cast at h3
  have hu := unit_nat p 2 s hp (Nat.not_dvd_of_pos_of_lt hs hsp)
  have i3 : (3 : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ = 1 := by
    have := unit_nat p 2 3 hp (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))
    exact_mod_cast this
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hinv : ((p * m + s : ℕ) : ZMod (p ^ 2))⁻¹ = ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
    rw [show ((p * m + s : ℕ) : ZMod (p ^ 2)) = ((s : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) by
      push_cast; ring]
    exact inv_add_nil _ _ hu (by rw [mul_pow, hp2, zero_mul])
  rw [hinv]
  set C := (((Classical.choose cc_ex) (p * m + s) : ℤ) : ZMod (p ^ 2))
  set b := (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2))
  set c := (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2))
  set u := ((s : ℕ) : ZMod (p ^ 2))⁻¹
  set t := (3 : ZMod (p ^ 2))⁻¹
  set P := (p : ZMod (p ^ 2))
  set M := (m : ZMod (p ^ 2))
  linear_combination (t * (u - P * M * u ^ 2)) * h3 - ((C - b * c) * (u - P * M * u ^ 2)) * i3 -
    (t * M ^ 2 * b * (w : ZMod (p ^ 2)) * u ^ 2) * hp2

theorem abstractX {R : Type*} [CommRing R] (P : R) (hP : P ^ 2 = 0) (n : ℕ) (α γ : ℕ → R)
    (B B' M M' : R) (hMM : P * (M + M') = -P) :
    ∑ s ∈ range n, (B * (α (s + 1) + P * M * γ (s + 1))) * (B' * (α (n - s) + P * M' * γ (n - s))) =
      B * B' * ∑ s ∈ range n, (α (s + 1) - P * γ (s + 1)) * α (n - s) := by
  have hr : ∑ s ∈ range n, α (s + 1) * γ (n - s) = ∑ s ∈ range n, γ (s + 1) * α (n - s) := by
    rw [← sum_range_reflect (fun s => γ (s + 1) * α (n - s)) n]
    apply sum_congr rfl; intro s hs
    have := mem_range.mp hs
    rw [show n - 1 - s + 1 = n - s by omega, show n - (n - 1 - s) = s + 1 by omega, mul_comm]
  have e1 : ∑ s ∈ range n, (B * (α (s + 1) + P * M * γ (s + 1))) * (B' * (α (n - s) + P * M' * γ (n - s))) =
      B * B' * (∑ s ∈ range n, α (s + 1) * α (n - s) + P * M * ∑ s ∈ range n, γ (s + 1) * α (n - s) +
        P * M' * ∑ s ∈ range n, α (s + 1) * γ (n - s)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro s _
    linear_combination (B * B' * M * M' * γ (s + 1) * γ (n - s)) * hP
  rw [e1, hr]
  have e2 : ∑ s ∈ range n, (α (s + 1) - P * γ (s + 1)) * α (n - s) =
      ∑ s ∈ range n, α (s + 1) * α (n - s) - P * ∑ s ∈ range n, γ (s + 1) * α (n - s) := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro s _; ring
  rw [e2]
  linear_combination (B * B' * ∑ s ∈ range n, γ (s + 1) * α (n - s)) * hMM

theorem filt_blocks {M : Type*} [AddCommMonoid M] (p L : ℕ) (hp : 0 < p) (f : ℕ → M) :
    ∑ a ∈ (range (p * L + 1)).filter (fun a => ¬ p ∣ a), f a =
      ∑ m ∈ range L, ∑ s ∈ range (p - 1), f (p * m + (s + 1)) := by
  rw [filter_succ, sum_filter, sum_mul_blocks]
  apply sum_congr rfl; intro m _
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp], sum_range_succ',
    if_neg (by simp), add_zero]
  apply sum_congr rfl; intro s hs
  have := mem_range.mp hs
  rw [if_pos]
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)

theorem X_eq (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (w : ℕ → ℤ)
    (hw : ∀ s, 1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w s) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) =
    ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) *
      ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [filt_blocks p (p * j) hp.pos]
  apply sum_congr rfl; intro m hm
  have hm' := mem_range.mp hm
  have hpj : p * (p * j) = p * m + p * (p * j - 1 - m) + p := by
    rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
  rw [sum_congr rfl (fun s hs => by
    have hs' := mem_range.mp hs
    rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by omega,
      RK p m (s + 1) hp h7 (by omega) (by omega) (w (s + 1)) (hw _ (by omega) (by omega)),
      RK p (p * j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega) (w (p - 1 - s)) (hw _ (by omega) (by omega))])]
  apply abstractX (p : ZMod (p ^ 2)) hp2 (p - 1)
    (fun s => (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹)
    (fun s => (w s : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
  have hc : ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * j - 1 - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [hc]
  linear_combination (j : ZMod (p ^ 2)) * hp2

theorem E_mod (p j : ℕ) (hp : p.Prime) :
    ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod p) =
      (∑ k ∈ range p, (((Classical.choose bb_ex) k : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - k) : ℤ) : ZMod p)) *
        ∑ a ∈ range j, (((Classical.choose bb_ex) a : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p) := by
  rw [sum_mul_blocks, mul_sum]
  apply sum_congr rfl; intro a ha
  have ha' := mem_range.mp ha
  rw [sum_mul]
  apply sum_congr rfl; intro s hs
  have hs' := mem_range.mp hs
  have hpj : p * j = p * a + p * (j - 1 - a) + p := by
    rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
  rw [show p * j - 1 - (p * a + s) = p * (j - 1 - a) + (p - 1 - s) by omega,
    lucas_b p a hp s hs', lucas_b p (j - 1 - a) hp (p - 1 - s) (by omega)]
  ring

theorem Q10 (p : ℕ) (hp : p.Prime) :
    (10 : ZMod p) * ∑ s ∈ range (p - 1), (((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) *
      (((Classical.choose bb_ex) s : ℤ) : ZMod p) = ∑ k ∈ range p, (((Classical.choose bb_ex) k : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - k) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have h := OMA.SisterPsi.ten_sum_mod p
  have hpp : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have e : ∑ s ∈ range p, (s : ZMod p) * (((Classical.choose cc_ex) s : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - s) : ℤ) : ZMod p) =
      -∑ s ∈ range (p - 1), (((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p) := by
    rw [show range p = range (p - 1 + 1) by rw [hpp], sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero,
      ← sum_range_reflect _ (p - 1), ← sum_neg_distrib]
    apply sum_congr rfl; intro s hs
    have hs' := mem_range.mp hs
    rw [show p - 1 - 1 - s + 1 = p - 1 - s by omega, show p - 1 - (p - 1 - s) = s by omega,
      show ((p - 1 - s : ℕ) : ZMod p) = -((s + 1 : ℕ) : ZMod p) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring]
    ring
  rw [e] at h
  linear_combination -h

theorem pk_zero (p E : ℕ) (hp : p.Prime) (x : ZMod (p ^ (E + 1))) (h : (p : ZMod (p ^ (E + 1))) ^ E * x = 0) :
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero E)) (ZMod p) x = 0 := by
  have : NeZero (p ^ (E + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : p ^ E * p ∣ p ^ E * x.val := by rw [← pow_succ]; exact h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos E) h'

theorem kap2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) (κ : ℤ)
    (hκ : (Classical.choose cc_ex) (p * (n + 1)) - (Classical.choose cc_ex) (n + 1) = (p : ℤ) ^ 3 * κ) :
    2 * (κ : ZMod p) = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν *
      ((n + 1 : ℕ) : ZMod p) ^ 3 * (((Classical.choose bb_ex) n : ℤ) : ZMod p) := by
  have hk := kappa_closed p hp (by omega) ν hν n
  have hc := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hκ
  push_cast at hc
  rw [hc] at hk
  have hz := pk_zero p 3 hp (2 * (κ : ZMod (p ^ 4)) - ν * ((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 * (((Classical.choose bb_ex) n : ℤ) : ZMod (p ^ 4)))
    (by linear_combination hk)
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_ofNat, map_intCast, map_intCast, map_natCast, sub_eq_zero] at hz
  exact hz

theorem Y_mod (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ k) :
    (10 : ZMod p) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹) =
    -(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) *
      (∑ a ∈ range j, (((Classical.choose bb_ex) a : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p)) *
      ∑ k ∈ range p, (((Classical.choose bb_ex) k : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - k) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  set νp := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν
  rw [← Q10 p hp, filt_blocks p j hp.pos]
  have key : ∀ m ∈ range j, ∀ s ∈ range (p - 1),
      2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)) : ZMod p) * ((p * m + (s + 1) : ℕ) : ZMod p)⁻¹) =
      -νp * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p)) := by
    intro m hm s hs
    have hm' := mem_range.mp hm
    have hs' := mem_range.mp hs
    have hnd : ¬ p ∣ p * m + (s + 1) := fun hd =>
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
    have hk2 := kap2 p hp h7 ν hν (p * m + s) (κ (p * m + (s + 1))) (hκ _ hnd)
    rw [lucas_b p m hp s (by omega)] at hk2
    rw [show p * j - (p * m + (s + 1)) = p * (j - 1 - m) + (p - 1 - s) by
        rcases Nat.eq_zero_or_pos j with h | h
        · omega
        · have : p * j = p * (j - 1 - m) + p * m + p := by
            rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
          omega,
      c_lucas p (j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega)]
    have hx : ((s + 1 : ℕ) : ZMod p) ≠ 0 := nz p (s + 1) hp (by omega) (by omega)
    have e1 : ((p * (j - 1 - m) + (p - 1 - s) : ℕ) : ZMod p) = -((s + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    have e2 : ((p * m + (s + 1) : ℕ) : ZMod p) = ((s + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have e3 : ((p * m + s + 1 : ℕ) : ZMod p) = ((s + 1 : ℕ) : ZMod p) := by
      rw [← e2]; ring_nf
    rw [e3] at hk2
    rw [e1, e2, inv_neg]
    have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
    have hκ' : (κ (p * m + (s + 1)) : ZMod p) =
        νp * ((s + 1 : ℕ) : ZMod p) ^ 3 * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p)) / 2 := by
      rw [← hk2]; field_simp
    rw [hκ']
    field_simp
  rw [sum_congr rfl (fun m hm => sum_congr rfl (key m hm))]
  simp only [← mul_sum, ← sum_mul]
  ring

theorem three_unit (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (3 : ZMod (p ^ 2)) * 3⁻¹ = 1 := by
  have := unit_nat p 2 3 hp (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  exact_mod_cast this

theorem Z_core (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (w : ℕ → ℤ)
    (hw : ∀ s, 1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w s)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) :
    (10 : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) = (Classical.choose hinvsq_ex) (p ^ 2) p := by
  have h3 := three_unit p hp h7
  have hH : (Classical.choose hinvsq_ex) (p ^ 2) p = ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
    simp only [hinvsq_def]
    rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_lt.le], filt_re p (p - 1) (by omega),
      sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro k _; rw [add_comm 1 k]
  have hZ : ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ = 3 * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) := by
    rw [sum_Ico_eq_sum_range, mul_sum]
    apply sum_congr rfl; intro s hs
    have hs' := mem_range.mp hs
    have hw' := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (hw (s + 1) (by omega) (by omega))
    push_cast at hw'
    rw [← add_assoc] at hw'
    have hu1 := unit_nat p 2 (s + 1) hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have hu2 := unit_nat p 2 (p - 1 - s) hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have hm : (((s + 1) * (p - 1 - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
        ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [Nat.cast_mul]
      linear_combination ((p - 1 - s : ℕ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ * hu1 + hu2
    rw [show p - (1 + s) = p - 1 - s by omega, show 1 + s = s + 1 by ring, hm]
    push_cast
    linear_combination -((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ *
      ((s : ZMod (p ^ 2)) + 1)⁻¹) * hw' +
      ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ *
      ((s : ZMod (p ^ 2)) + 1)⁻¹ * (p : ZMod (p ^ 2)) * (w (s + 1) : ZMod (p ^ 2))) * h3
  rw [hZ, ← hH] at hcore
  linear_combination (3 : ZMod (p ^ 2))⁻¹ * hcore - ((10 : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) - (Classical.choose hinvsq_ex) (p ^ 2) p) * h3

theorem L2Z (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ k)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
  have := Fact.mk hp
  have hex : ∀ s, ∃ w : ℤ, 1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w := by
    intro s
    by_cases h : 1 ≤ s ∧ s < p
    · obtain ⟨w, hw⟩ := w_dvd p s hp h7 h.1 h.2; exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  obtain ⟨ν, hν⟩ := exists_nu p hp (by omega)
  have hZ := Z_core p hp h7 w hw hcore
  rw [X_eq p j hp h7 hj w hw, ← sum_mul]
  generalize (∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹)) = Z at hZ ⊢
  have hH2 : (Classical.choose hinvsq_ex) (p ^ 2) p = (p : ZMod (p ^ 2)) *
      ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) ν := by
    rw [← h2_map p hp 4 2 (by norm_num), hν, map_mul, map_natCast]
  rw [hH2] at hZ
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hcomp : (ZMod.castHom hd (ZMod p)).comp (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2))) =
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) := RingHom.ext_zmod _ _
  have hmapν : ZMod.castHom hd (ZMod p) (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) ν) =
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν := by
    rw [← hcomp]; rfl
  generalize ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) ν = ν2 at hZ hmapν
  have hmapE : ZMod.castHom hd (ZMod p)
      (∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))) =
      ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod p) := by
    simp only [map_sum, map_mul, map_intCast]
  have hmapY : ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) =
      ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹) := by
    rw [map_sum]; apply sum_congr rfl; intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    have hk2 : ¬ p ∣ p * j - k := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, map_intCast, map_intCast,
      cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  generalize (∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))) = E at hmapE ⊢
  generalize (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) = Y at hmapY ⊢
  have hx : ZMod.castHom hd (ZMod p) (E * ν2 + 10 * Y) = 0 := by
    rw [map_add, map_mul, map_mul, map_ofNat, hmapE, hmapν, hmapY, Y_mod p j hp h7 ν hν κ hκ, E_mod p j hp]
    ring
  have hk := kill1 p 2 hp (by norm_num) hd _ hx
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hk
  have h10 : (10 : ZMod (p ^ 2)) * 10⁻¹ = 1 := by
    have h10' : ¬ p ∣ 10 := fun h => by
      rw [show (10 : ℕ) = 2 * 5 by norm_num] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    have := unit_nat p 2 10 hp h10'
    exact_mod_cast this
  linear_combination ((10 : ZMod (p ^ 2))⁻¹ * E) * hZ + (10 : ZMod (p ^ 2))⁻¹ * hk -
    (E * Z + (p : ZMod (p ^ 2)) * Y) * h10

end OMA.SisterH3d



namespace OMA.SisterH3d

open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

section Rep
variable (p : ℕ) (hp : p.Prime)
include hp

theorem rep_div (z : ℤ) (n : ℕ) (hn : ¬ p ∣ n) (x : ℚ) (hx : x = (z : ℚ) / (n : ℚ)) (y : ZMod (p ^ 2))
    (hy : y = (z : ZMod (p ^ 2)) * ((n : ℕ) : ZMod (p ^ 2))⁻¹) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y :=
  ⟨z, n, hn, hx, by rw [hy]; linear_combination (-(z : ZMod (p ^ 2))) * unit_nat p 2 n hp hn⟩

theorem rep_nat (n : ℕ) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (n : ℚ) = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) :=
  ⟨n, 1, fun h => by have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega, by simp, by simp⟩

theorem rep_zero : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (0 : ℚ) = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (0 : ZMod (p ^ 2)) :=
  ⟨0, 1, fun h => by have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega, by simp, by simp⟩

theorem rep_mul {x x' : ℚ} {y y' : ZMod (p ^ 2)} (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y) (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y') :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x * x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (y * y') := by
  obtain ⟨u, v, hv, rfl, hu⟩ := h
  obtain ⟨u', v', hv', rfl, hu'⟩ := h'
  refine ⟨u * u', v * v', fun hd => (hp.dvd_mul.mp hd).elim hv hv', ?_, ?_⟩
  · push_cast; rw [div_mul_div_comm]
  · push_cast; rw [hu, hu']; ring

theorem rep_add {x x' : ℚ} {y y' : ZMod (p ^ 2)} (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y) (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y') :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (x + x') = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (y + y') := by
  obtain ⟨u, v, hv, rfl, hu⟩ := h
  obtain ⟨u', v', hv', rfl, hu'⟩ := h'
  refine ⟨u * v' + u' * v, v * v', fun hd => (hp.dvd_mul.mp hd).elim hv hv', ?_, ?_⟩
  · have h1 : (v : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : v = 0 => hv (by rw [h0]; exact dvd_zero p))
    have h2 : (v' : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : v' = 0 => hv' (by rw [h0]; exact dvd_zero p))
    push_cast; field_simp
  · push_cast; rw [hu, hu']; ring

theorem rep_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod (p ^ 2))
    (h : ∀ i ∈ s, ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ f i = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * g i) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (∑ i ∈ s, f i) = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero p hp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact rep_add p hp (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem rep_final {x : ℚ} (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (0 : ZMod (p ^ 2))) : x = 0 ∨ (2 : ℤ) ≤ padicValRat p x := by
  have := Fact.mk hp
  obtain ⟨u, v, hv, rfl, hu⟩ := h
  rw [mul_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  obtain ⟨u', rfl⟩ := hu
  apply A729H3B.valGE_of_pdiv (k := 2)
  refine ⟨u', v, fun hd => hv (Int.natCast_dvd_natCast.mp hd), ?_⟩
  push_cast; ring

end Rep

section Sg7

theorem sg7_sq {R : Type*} [CommRing R] (a : ℕ) : ((-1 : R) ^ a) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem sg7_sub {R : Type*} [CommRing R] (N a : ℕ) (h : a ≤ N) :
    (-1 : R) ^ (N - a) = (-1) ^ N * (-1) ^ a := by
  have h1 : (-1 : R) ^ (N - a) * (-1) ^ a = (-1) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel h]
  linear_combination (-1 : R) ^ a * h1 - (-1 : R) ^ (N - a) * sg7_sq (R := R) a

theorem sg7_pm {R : Type*} [CommRing R] (p m : ℕ) (hp : p % 2 = 1) :
    (-1 : R) ^ (p * m) = (-1) ^ m := by
  rw [pow_mul, Odd.neg_one_pow (Nat.odd_iff.mpr hp)]

/-- An alternating sum of a palindromic sequence of even length vanishes (2 a unit). -/
theorem alt7_zero {R : Type*} [CommRing R] (t : R) (ht : 2 * t = 1) (L : ℕ) (hL : L % 2 = 0)
    (F : ℕ → R) (hF : ∀ m < L, F (L - 1 - m) = F m) :
    ∑ m ∈ range L, (-1 : R) ^ m * F m = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · simp
  have hodd : (-1 : R) ^ (L - 1) = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
  have hS : ∑ m ∈ range L, (-1 : R) ^ (L - 1 - m) * F (L - 1 - m) =
      -∑ m ∈ range L, (-1 : R) ^ m * F m := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    have hm' := mem_range.mp hm
    rw [hF m hm', sg7_sub (R := R) (L - 1) m (by omega), hodd]
    ring
  have hS' : ∑ m ∈ range L, (-1 : R) ^ m * F m = -∑ m ∈ range L, (-1 : R) ^ m * F m :=
    (sum_range_reflect (fun m => (-1 : R) ^ m * F m) L).symm.trans hS
  linear_combination t * hS' - (∑ m ∈ range L, (-1 : R) ^ m * F m) * ht

theorem abstractXs {R : Type*} [CommRing R] (P : R) (hP : P ^ 2 = 0) (n : ℕ) (hn : n % 2 = 0)
    (α γ : ℕ → R) (B B' M M' : R) :
    ∑ s ∈ range n, (-1 : R) ^ (s + 1) * ((B * (α (s + 1) + P * M * γ (s + 1))) *
        (B' * (α (n - s) + P * M' * γ (n - s)))) =
      B * B' * (∑ s ∈ range n, (-1 : R) ^ (s + 1) * (α (s + 1) * α (n - s)) +
        P * (M - M') * ∑ s ∈ range n, (-1 : R) ^ (s + 1) * (γ (s + 1) * α (n - s))) := by
  have hr : ∑ s ∈ range n, (-1 : R) ^ (s + 1) * (α (s + 1) * γ (n - s)) =
      -∑ s ∈ range n, (-1 : R) ^ (s + 1) * (γ (s + 1) * α (n - s)) := by
    rw [← sum_range_reflect (fun s => (-1 : R) ^ (s + 1) * (γ (s + 1) * α (n - s))) n,
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.mp hs
    rw [show n - 1 - s + 1 = n - s by omega, show n - (n - 1 - s) = s + 1 by omega,
      sg7_sub (R := R) n s (by omega), Even.neg_one_pow (Nat.even_iff.mpr hn)]
    ring
  have e1 : ∀ s ∈ range n, (-1 : R) ^ (s + 1) * ((B * (α (s + 1) + P * M * γ (s + 1))) *
        (B' * (α (n - s) + P * M' * γ (n - s)))) =
      B * B' * ((-1 : R) ^ (s + 1) * (α (s + 1) * α (n - s)) +
        P * M * ((-1 : R) ^ (s + 1) * (γ (s + 1) * α (n - s))) +
        P * M' * ((-1 : R) ^ (s + 1) * (α (s + 1) * γ (n - s)))) := by
    intro s _
    linear_combination ((-1 : R) ^ (s + 1) * B * B' * M * M' * γ (s + 1) * γ (n - s)) * hP
  rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib, sum_add_distrib,
    ← mul_sum (range n) (fun s => (-1 : R) ^ (s + 1) * (γ (s + 1) * α (n - s))) (P * M),
    ← mul_sum (range n) (fun s => (-1 : R) ^ (s + 1) * (α (s + 1) * γ (n - s))) (P * M'), hr]
  ring

end Sg7

section Even7

theorem E1p (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) :
    ∑ m ∈ range (p * j), (-1 : ZMod p) ^ m * ((2 * (m : ZMod p) + 1) *
      ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod p))) = 0 := by
  have := Fact.mk hp
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast nz p 2 hp (by norm_num) (by omega))
  have hF : ∑ a ∈ range j, (-1 : ZMod p) ^ a * ((((Classical.choose bb_ex) (a) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p)) = 0 := by
    have hF' : ∀ m < j, (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - (j - 1 - m)) : ℤ) : ZMod p) =
        (((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) := by
      intro m hm
      rw [show j - 1 - (j - 1 - m) = m by omega, mul_comm]
    exact alt7_zero 2⁻¹ h2 j hje _ hF'
  have hterm : ∀ a ∈ range j, ∀ s ∈ range p,
      (-1 : ZMod p) ^ (p * a + s) * ((2 * ((p * a + s : ℕ) : ZMod p) + 1) *
        ((((Classical.choose bb_ex) (p * a + s) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - (p * a + s)) : ℤ) : ZMod p))) =
      ((-1 : ZMod p) ^ a * ((((Classical.choose bb_ex) (a) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p))) *
        ((-1 : ZMod p) ^ s * ((2 * (s : ZMod p) + 1) * ((((Classical.choose bb_ex) (s) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - s) : ℤ) : ZMod p)))) := by
    intro a ha s hs
    have ha' := mem_range.mp ha
    have hs' := mem_range.mp hs
    rw [show p * j - 1 - (p * a + s) = p * (j - 1 - a) + (p - 1 - s) by
          have : p * j = p * (j - 1 - a) + p * a + p := by
            rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
          omega,
      lucas_b p a hp s hs', lucas_b p (j - 1 - a) hp (p - 1 - s) (by omega), pow_add,
      sg7_pm (R := ZMod p) p a hpo]
    have hc : ((p * a + s : ℕ) : ZMod p) = (s : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hc]
    ring
  rw [sum_mul_blocks _ p j, sum_congr rfl (fun a ha => sum_congr rfl (hterm a ha))]
  simp only [← mul_sum, ← sum_mul, hF, zero_mul]

theorem Xs_zero (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (hje : j % 2 = 0) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹)) = 0 := by
  have := Fact.mk hp
  have hex : ∀ s, ∃ w : ℤ, 1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w := by
    intro s
    by_cases h : 1 ≤ s ∧ s < p
    · obtain ⟨w, hw⟩ := w_dvd p s hp h7 h.1 h.2; exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn : (p - 1) % 2 = 0 := by omega
  have ht : (2 : ZMod (p ^ 2)) * 2⁻¹ = 1 := by
    have := unit_nat p 2 2 hp (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ZMod (p ^ 2), ∀ t, α t = (((Classical.choose cc_ex) (t) : ℤ) : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ZMod (p ^ 2), ∀ t, γ t = (w t : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
      ((t : ℕ) : ZMod (p ^ 2))⁻¹ - (((Classical.choose cc_ex) (t) : ℤ) : ZMod (p ^ 2)) * (((t : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := ⟨_, fun _ => rfl⟩
  have hRK : ∀ m t, 1 ≤ t → t < p → (((Classical.choose cc_ex) (p * m + t) : ℤ) : ZMod (p ^ 2)) * ((p * m + t : ℕ) : ZMod (p ^ 2))⁻¹ =
      (((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (α t + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * γ t) := by
    intro m t h1 h2
    rw [hα, hγ]
    exact RK p m t hp h7 h1 h2 (w t) (hw t h1 h2)
  obtain ⟨Sg, hSg⟩ : ∃ S : ZMod (p ^ 2), S = ∑ s ∈ range (p - 1),
      (-1 : ZMod (p ^ 2)) ^ (s + 1) * (γ (s + 1) * α (p - 1 - s)) := ⟨_, rfl⟩
  have hSa : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (s + 1) * (α (s + 1) * α (p - 1 - s)) = 0 := by
    have hF : ∀ m < p - 1, α (p - 1 - 1 - m + 1) * α (p - 1 - (p - 1 - 1 - m)) =
        α (m + 1) * α (p - 1 - m) := by
      intro m hm
      rw [show p - 1 - 1 - m + 1 = p - 1 - m by omega, show p - 1 - (p - 1 - 1 - m) = m + 1 by omega,
        mul_comm]
    have hz : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ s * (α (s + 1) * α (p - 1 - s)) = 0 :=
      alt7_zero 2⁻¹ ht (p - 1) hn _ hF
    have e : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (s + 1) * (α (s + 1) * α (p - 1 - s)) =
        -∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ s * (α (s + 1) * α (p - 1 - s)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      ring
    rw [e, hz, neg_zero]
  have hm_eq : ∀ m ∈ range (p * j), ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
      ((((Classical.choose cc_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - (p * m + (s + 1))) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - (p * m + (s + 1)) : ℕ) : ZMod (p ^ 2))⁻¹)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ m * ((2 * (m : ZMod (p ^ 2)) + 1) *
        ((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))))) * Sg := by
    intro m hm
    have hm' := mem_range.mp hm
    have key : ∀ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
        ((((Classical.choose cc_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
          ((((Classical.choose cc_ex) (p * (p * j) - (p * m + (s + 1))) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - (p * m + (s + 1)) : ℕ) : ZMod (p ^ 2))⁻¹)) =
        (-1 : ZMod (p ^ 2)) ^ m * ((-1 : ZMod (p ^ 2)) ^ (s + 1) *
          (((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (α (s + 1) + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * γ (s + 1))) *
          ((((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * (α (p - 1 - s) + (p : ZMod (p ^ 2)) * ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) *
            γ (p - 1 - s))))) := by
      intro s hs
      have hs' := mem_range.mp hs
      rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by
            have : p * (p * j) = p * (p * j - 1 - m) + p * m + p := by
              rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
            omega,
        hRK m (s + 1) (by omega) (by omega), hRK (p * j - 1 - m) (p - 1 - s) (by omega) (by omega),
        pow_add, sg7_pm (R := ZMod (p ^ 2)) p m hpo]
      ring
    rw [sum_congr rfl key, ← mul_sum, abstractXs (p : ZMod (p ^ 2)) hp2 (p - 1) hn α γ, hSa, ← hSg]
    have hc : ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (j : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) - 1 := by
      rw [Nat.cast_sub (show m ≤ p * j - 1 by omega), Nat.cast_sub (show 1 ≤ p * j by omega)]
      push_cast
      ring
    rw [hc]
    linear_combination (-((-1 : ZMod (p ^ 2)) ^ m * (((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * Sg *
      (j : ZMod (p ^ 2)))) * hp2
  rw [filt_blocks p (p * j) hp.pos, sum_congr rfl hm_eq, ← sum_mul, ← mul_sum]
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hE : (p : ZMod (p ^ 2)) ^ (2 - 1) * ∑ m ∈ range (p * j), (-1 : ZMod (p ^ 2)) ^ m *
      ((2 * (m : ZMod (p ^ 2)) + 1) * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)))) = 0 := by
    apply kill1 p 2 hp (by norm_num) hd
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast,
      map_intCast]
    exact E1p p j hp h7 hje
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hE
  rw [hE, zero_mul]

theorem Y_key (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ k) :
    ∀ m ∈ range j, ∀ s ∈ range (p - 1),
      2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)) : ZMod p) * ((p * m + (s + 1) : ℕ) : ZMod p)⁻¹) =
      -(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) *
        ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p)) := by
  have := Fact.mk hp
  set νp := (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν)
  intro m hm s hs
  have hm' := mem_range.mp hm
  have hs' := mem_range.mp hs
  have hnd : ¬ p ∣ p * m + (s + 1) := fun hd =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
  have hk2 := kap2 p hp h7 ν hν (p * m + s) (κ (p * m + (s + 1))) (hκ _ hnd)
  rw [lucas_b p m hp s (by omega)] at hk2
  rw [show p * j - (p * m + (s + 1)) = p * (j - 1 - m) + (p - 1 - s) by
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · have : p * j = p * (j - 1 - m) + p * m + p := by
          rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
        omega,
    c_lucas p (j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega)]
  have hx : ((s + 1 : ℕ) : ZMod p) ≠ 0 := nz p (s + 1) hp (by omega) (by omega)
  have e1 : ((p * (j - 1 - m) + (p - 1 - s) : ℕ) : ZMod p) = -((s + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have e2 : ((p * m + (s + 1) : ℕ) : ZMod p) = ((s + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have e3 : ((p * m + s + 1 : ℕ) : ZMod p) = ((s + 1 : ℕ) : ZMod p) := by
    rw [← e2]; ring_nf
  rw [e3] at hk2
  rw [e1, e2, inv_neg]
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
  have hκ' : (κ (p * m + (s + 1)) : ZMod p) =
      νp * ((s + 1 : ℕ) : ZMod p) ^ 3 * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) s : ℤ) : ZMod p)) / 2 := by
    rw [← hk2]; field_simp
  rw [hκ']
  field_simp

theorem Ys_p (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ k) :
    ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k), (-1 : ZMod p) ^ k *
      (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹)) = 0 := by
  have := Fact.mk hp
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast nz p 2 hp (by norm_num) (by omega))
  have hF : ∑ m ∈ range j, (-1 : ZMod p) ^ m * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) = 0 := by
    have hF' : ∀ m < j, (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - (j - 1 - m)) : ℤ) : ZMod p) =
        (((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) := by
      intro m hm
      rw [show j - 1 - (j - 1 - m) = m by omega, mul_comm]
    exact alt7_zero 2⁻¹ h2 j hje _ hF'
  rw [filt_blocks p j hp.pos]
  have hterm : ∀ m ∈ range j, ∀ s ∈ range (p - 1), (-1 : ZMod p) ^ (p * m + (s + 1)) *
      (2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)) : ZMod p) * ((p * m + (s + 1) : ℕ) : ZMod p)⁻¹)) =
      ((-1 : ZMod p) ^ m * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p))) *
        (-(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) * ((-1 : ZMod p) ^ (s + 1) * ((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) * (((Classical.choose bb_ex) (s) : ℤ) : ZMod p)))) := by
    intro m hm s hs
    rw [pow_add, sg7_pm (R := ZMod p) p m hpo, Y_key p j hp h7 ν hν κ hκ m hm s hs]
    ring
  rw [sum_congr rfl (fun m hm => sum_congr rfl (hterm m hm))]
  simp only [← mul_sum, ← sum_mul, hF, zero_mul]

theorem PYs_zero (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ k) :
    (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) = 0 := by
  obtain ⟨ν, hν⟩ := exists_nu p hp (by omega)
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hx : ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) = 0 := by
    rw [map_sum]
    refine Eq.trans ?_ (Ys_p p j hp h7 hje ν hν κ hκ)
    apply sum_congr rfl
    intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    have hk2 : ¬ p ∣ p * j - k := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast]
    rw [cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  have hk := kill1 p 2 hp (by norm_num) hd _ hx
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hk
  exact hk

theorem hL727 (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (g : ℕ → ℤ)
    (hg : ∀ i, g i = (1 - (-1 : ℤ) ^ i) * (Classical.choose cc_ex) i)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
    (κg : ℕ → ℤ) (hκg : ∀ k, ¬ p ∣ k → g (p * k) - g k = (p : ℤ) ^ 3 * κg k) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
  have := Fact.mk hp
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hexκ : ∀ k, ∃ κ : ℤ, ¬ p ∣ k →
      (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p : ℤ) ^ 3 * κ := by
    intro k
    by_cases hk : p ∣ k
    · exact ⟨0, fun h => absurd hk h⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
      have hd := seed_full p hp k 1 hk0 one_pos
      rw [if_pos h7, ← cc_def, ← cc_def] at hd
      obtain ⟨κ, hκ⟩ := hd
      refine ⟨κ, fun _ => ?_⟩
      rw [mul_comm p k]
      simpa using hκ
  choose κ hκ using hexκ
  have hκgκ : ∀ k, ¬ p ∣ k → κg k = (1 - (-1 : ℤ) ^ k) * κ k := by
    intro k hk
    have h1 := hκg k hk
    have h2 := hκ k hk
    rw [hg, hg, sg7_pm (R := ℤ) p k hpo] at h1
    have hp3 : ((p : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hp.ne_zero)
    apply mul_left_cancel₀ hp3
    linear_combination -h1 + (1 - (-1 : ℤ) ^ k) * h2
  have hgz : ∀ i, ((g i : ℤ) : ZMod (p ^ 2)) = (1 - (-1 : ZMod (p ^ 2)) ^ i) * (((Classical.choose cc_ex) (i) : ℤ) : ZMod (p ^ 2)) := by
    intro i
    rw [hg i]
    push_cast
    ring
  have hκz : ∀ k, ¬ p ∣ k → ((κg k : ℤ) : ZMod (p ^ 2)) = (1 - (-1 : ZMod (p ^ 2)) ^ k) * ((κ k : ℤ) : ZMod (p ^ 2)) := by
    intro k hk
    rw [hκgκ k hk]
    push_cast
    ring
  have hNj : (-1 : ZMod (p ^ 2)) ^ (p * (p * j)) = (-1) ^ j := by
    rw [sg7_pm (R := ZMod (p ^ 2)) p (p * j) hpo, sg7_pm (R := ZMod (p ^ 2)) p j hpo]
  have hMj : (-1 : ZMod (p ^ 2)) ^ (p * j) = (-1) ^ j := sg7_pm (R := ZMod (p ^ 2)) p j hpo
  have hXg : ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) = (1 + (-1 : ZMod (p ^ 2)) ^ j) * ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹)) - ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹))) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    have ha' := mem_range.mp (mem_filter.mp ha).1
    rw [hgz, hgz, sg7_sub (R := ZMod (p ^ 2)) (p * (p * j)) a (by omega), hNj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹))) * sg7_sq (R := ZMod (p ^ 2)) a
  have hYg : ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = (1 + (-1 : ZMod (p ^ 2)) ^ j) * ((∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) - ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    rw [hgz, hκz k hk'.2, sg7_sub (R := ZMod (p ^ 2)) (p * j) k (by omega), hMj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) * sg7_sq (R := ZMod (p ^ 2)) k
  rw [hXg, hYg]
  have hL := L2Z p j hp h7 hj κ hκ hcore
  rcases Nat.even_or_odd j with he | ho
  · have hje : j % 2 = 0 := Nat.even_iff.mp he
    have hXs := Xs_zero p j hp h7 hj hje
    have hYs := PYs_zero p j hp h7 hje κ hκ
    rw [Even.neg_one_pow he]
    linear_combination 2 * hL - 2 * hXs - 2 * hYs
  · rw [Odd.neg_one_pow ho]
    ring

end Even7

section Q
variable {p : ℕ} [Fact p.Prime]

theorem Tp_ppG (g : ℕ → ℤ) (T : ℕ → PowerSeries ℚ) (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ)) (k : ℕ) (hk : p ∣ k) :
    coeff (p * k) (T p) = 0 ∨ (5 : ℤ) ≤ padicValRat p (coeff (p * k) (T p)) := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne k 0 with rfl | hk0
  · left; rw [hT]; simp
  rw [hT, if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : (p : ℚ) * ((g (p * k) : ℚ) / ((p * k : ℕ) : ℚ)) - (g k : ℚ) / (k : ℚ) =
      ((g (p * k) : ℚ) - (g k : ℚ)) / (k : ℚ) := by
    push_cast; field_simp
  rw [e]
  have := A729H3B.vdiv_nat (A729H3B.seed1 hs k hk0) k hk0
  have hv : 1 ≤ padicValNat p k := one_le_padicValNat_of_dvd hk0 hk
  exact A729A.valGE_mono (by omega) this

theorem level2G (g : ℕ → ℤ) (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ) (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ)) (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (j : ℕ) (hj : 0 < j)
    (hLg : ∀ κ : ℕ → ℤ, (∀ k, ¬ p ∣ k → g (p * k) - g k = (p : ℤ) ^ 3 * κ k) →
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = 0) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) - coeff (p ^ (2 - 1) * j) (T (p ^ (2 - 1)) ^ 2) =
        (p : ℚ) ^ (3 * 2) * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hexκ : ∀ k, ∃ κ : ℤ, ¬ p ∣ k → g (p * k) - g k = (p : ℤ) ^ 3 * κ := by
    intro k
    by_cases hk : p ∣ k
    · exact ⟨0, fun h => absurd hk h⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
      obtain ⟨κ, hκ⟩ := hs k 1 hk0 one_pos
      refine ⟨κ, fun _ => ?_⟩
      rw [mul_comm p k]
      simpa using hκ
  choose κ hκ using hexκ
  have hL := hLg κ hκ

  have hrep : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a : ℚ) / (a : ℚ) * ((g (p * (p * j) - a) : ℚ) / ((p * (p * j) - a : ℕ) : ℚ))) + (p : ℚ) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k) : ℚ) / ((p * j - k : ℕ) : ℚ)) * ((κ k : ℚ) / (k : ℚ))) = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) := by
    apply rep_add p hp
    · apply rep_sum p hp
      intro a ha
      have ha' := mem_filter.mp ha
      have har := mem_range.mp ha'.1
      have ha2 : ¬ p ∣ p * (p * j) - a := fun h => by
        have := Nat.dvd_sub (dvd_mul_right p (p * j)) h
        rw [Nat.sub_sub_self (by omega)] at this
        exact ha'.2 this
      exact rep_mul p hp (rep_div p hp (g a) a ha'.2 _ rfl _ rfl)
        (rep_div p hp (g (p * (p * j) - a)) _ ha2 _ rfl _ rfl)
    · apply rep_mul p hp (rep_nat p hp p)
      apply rep_sum p hp
      intro k hk
      have hk' := mem_filter.mp hk
      have hkr := mem_range.mp hk'.1
      have hk2 : ¬ p ∣ p * j - k := fun h => by
        have := Nat.dvd_sub (dvd_mul_right p j) h
        rw [Nat.sub_sub_self (by omega)] at this
        exact hk'.2 this
      refine rep_mul p hp (rep_mul p hp (rep_div p hp 2 1 ?_ _ (by norm_num) _ ?_)
        (rep_div p hp (g (p * j - k)) _ hk2 _ rfl _ rfl))
        (rep_div p hp (κ k) k hk'.2 _ rfl _ rfl)
      · intro h; have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega
      · rw [Nat.cast_one, ZMod.inv_eq_of_mul_eq_one _ 1 1 (mul_one 1), mul_one]; norm_num
  rw [hL] at hrep
  have hval := rep_final p hp hrep
  have e1 : coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) - coeff (p ^ (2 - 1) * j) (T (p ^ (2 - 1)) ^ 2) =
      (p : ℚ) ^ 2 * (2 * ∑ k ∈ range (p * j + 1), coeff (p * j - k) D * coeff (p * k) (T p) +
        coeff (p * (p * j)) (T p ^ 2)) := by
    refine (A729H3B.mu_rec T hT D hD 1 le_rfl 2 j).trans ?_
    congr 1
    have hz : ∀ k, coeff (p ^ 1 * k) (T (p ^ 1) ^ 0) - coeff (p ^ (1 - 1) * k) (T (p ^ (1 - 1)) ^ 0) = 0 :=
      fun k => A729H3B.mu_zero T 1 k
    have hb1 : ∀ k, coeff (p ^ 1 * k) (T (p ^ 1) ^ 1) - coeff (p ^ (1 - 1) * k) (T (p ^ (1 - 1)) ^ 1) =
        coeff (p * k) (T p ^ 1) := fun k => A729H3B.mu_base T hT 1 k one_ne_zero
    have hb2 : ∀ k, coeff (p ^ 1 * k) (T (p ^ 1) ^ 2) - coeff (p ^ (1 - 1) * k) (T (p ^ (1 - 1)) ^ 2) =
        coeff (p * k) (T p ^ 2) := fun k => A729H3B.mu_base T hT 2 k two_ne_zero
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [hz, hb1, hb2, mul_zero, sum_const_zero, zero_add]
    simp only [Nat.reduceSub, pow_one, pow_zero, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, one_mul, coeff_one]
    rw [sum_range_succ (fun k => (if p * j - k = 0 then (1 : ℚ) else 0) * coeff (p * k) (T p ^ 2)), Nat.sub_self,
      if_pos rfl, one_mul, sum_eq_zero (s := range (p * j))
        (f := fun k => (if p * j - k = 0 then (1 : ℚ) else 0) * coeff (p * k) (T p ^ 2))
        (fun k hk => by rw [if_neg (by have := mem_range.mp hk; omega), zero_mul]), zero_add]
  have e2 : 2 * ∑ k ∈ range (p * j + 1), coeff (p * j - k) D * coeff (p * k) (T p) =
      2 * ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p) + (p : ℚ) ^ 3 * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k) : ℚ) / ((p * j - k : ℕ) : ℚ)) * ((κ k : ℚ) / (k : ℚ)) := by
    conv_lhs => rw [← sum_filter_add_sum_filter_not _ (fun k => p ∣ k)]
    rw [mul_add]
    congr 1
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    have hk2 : ¬ p ∣ p * j - k := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : k = 0 => hk'.2 (by rw [h0]; exact dvd_zero p))
    rw [hD, if_neg hk2, hT, if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos]
    have hq : (g (p * k) : ℚ) = (g k : ℚ) + (p : ℚ) ^ 3 * (κ k : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) (hκ k hk'.2)
      push_cast at this
      linarith
    rw [hq]
    push_cast
    field_simp
    ring
  have e3 : coeff (p * (p * j)) (T p ^ 2) = ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p : ℚ) ^ 2 * ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a : ℚ) / (a : ℚ) * ((g (p * (p * j) - a) : ℚ) / ((p * (p * j) - a : ℕ) : ℚ)) := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← sum_filter_add_sum_filter_not _ (fun i => p ∣ i)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_filter, mem_range] at hi
    have h2 : ¬ p ∣ p * (p * j) - i := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p (p * j)) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hi.2 this
    rw [hT, hT, if_neg hi.2, if_neg h2]
    ring
  have vB : (∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p)) = 0 ∨ (4 : ℤ) ≤ padicValRat p (∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p)) := by
    apply A729A.valGE_sum
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have hDk : coeff (p * j - k) D = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff (p * j - k) D) :=
      A729H3B.D_int D hD hs (p * j - k)
    exact A729A.valGE_mono (by norm_num) (A729A.valGE_mul hDk (Tp_ppG g T hT hs k hk'))
  have vA : (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p)) = 0 ∨ (4 : ℤ) ≤ padicValRat p (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p)) := by
    apply A729A.valGE_sum
    intro i hi
    have hi' := (mem_filter.mp hi).2
    have h2 : p ∣ p * (p * j) - i := Nat.dvd_sub (dvd_mul_right p (p * j)) hi'
    exact A729A.valGE_mono (by norm_num)
      (A729A.valGE_mul (A729H3B.Tp_dvd T hT hs i hi') (A729H3B.Tp_dvd T hT hs _ h2))
  have hv6 : (coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) - coeff (p ^ (2 - 1) * j) (T (p ^ (2 - 1)) ^ 2)) = 0 ∨
      ((3 * 2 : ℕ) : ℤ) ≤ padicValRat p
        (coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) - coeff (p ^ (2 - 1) * j) (T (p ^ (2 - 1)) ^ 2)) := by
    rw [e1, e2, e3]
    have hre : (p : ℚ) ^ 2 * (2 * ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p) + (p : ℚ) ^ 3 * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k) : ℚ) / ((p * j - k : ℕ) : ℚ)) * ((κ k : ℚ) / (k : ℚ)) + (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p : ℚ) ^ 2 * ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a : ℚ) / (a : ℚ) * ((g (p * (p * j) - a) : ℚ) / ((p * (p * j) - a : ℕ) : ℚ)))) =
        (p : ℚ) ^ 2 * ((∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p) + ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k), coeff (p * j - k) D * coeff (p * k) (T p)) + ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p : ℚ) ^ 2 * ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a : ℚ) / (a : ℚ) * ((g (p * (p * j) - a) : ℚ) / ((p * (p * j) - a : ℕ) : ℚ))) + (p : ℚ) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k) : ℚ) / ((p * j - k : ℕ) : ℚ)) * ((κ k : ℚ) / (k : ℚ)))) := by ring
    rw [hre]
    have hin := A729A.valGE_add (A729A.valGE_add (A729A.valGE_add vB vB) vA)
      (A729A.valGE_mono (by norm_num) (A729A.valGE_mul (A729A.valGE_p_pow (p := p) 2) hval))
    exact A729A.valGE_mono (by norm_num) (A729A.valGE_mul (A729A.valGE_p_pow (p := p) 2) hin)
  exact A729H3B.pdiv_of_valGE hv6

end Q

end OMA.SisterH3d



/-!
Step oeis-a362729.R1.H1: the seed congruence for A108628.

Let c(n) = Sum_k C(n,k) C(n+1,k) C(n+k+1,k) (OEIS A108628). Proved here, with no hypotheses:
for every prime p and all m, s >= 1,
  c(m p^s - 1) = c(m p^(s-1) - 1) mod p^(3s) when p >= 5 (so in particular for p >= 7),
  and mod p^s for every prime p.

Proof outline (N = m p^s = p M).
0. An exact identity (telescoping, certificate C(N-1,k-1)^2 C(N+k-1,k-1)):
     c(N-1) = Sum_k v(N,k),  v(N,k) = C(N,k)^2 C(N+k-1,N)
   (this agrees with the OEIS formula a(n) = (2 A005258(n+1) - A005258(n))/5; checked numerically).
1. Split the sum by whether p divides k.
2. Terms k = p k': the exact product identity v(pM, pk') F^3 = v(M, k') Q^2 R with F, Q, R the
   products over i < pk', p not dividing i, of i, pM - i, pM + i. Then Q^2 R = F^3 mod p^(s + 2a)
   with a = min(v_p(k') + 1, s) (reflection i -> pk' - i and the vanishing of block sums of 1/i^2),
   and C(M, k')^2 carries the missing p^(2(s - a)).
3. Terms k prime to p: v(N,k) k^2 = N^2 K(N, k-1) with K(N,x) = C(N-1,x)^2 C(N+x,x), so this part
   is N^2 Sum K(N,k-1)/k^2, and that sum vanishes mod p^s (telescope over the levels m p^t).
4. Mod p^s for every prime: the same identities read mod p^E with p^E dividing N.
Credits: the lemmas of steps 1-3 (block products, block sums, telescope, the K-sum) are copied from
our proof of the sister step oeis-a362726.R1.H1 (seed congruence for A208675), which adapted the
Jacobsthal-style lemmas of our oeis-a357506 steps. Supercongruences of this Coster/Beukers type
are known for related Apery-like sequences (for example Straub, Algebra and Number Theory 8, 2014,
for multivariate Apery numbers); whether a published result covers A108628 itself was not checked.
The argument here is self-contained and elementary.
-/

namespace OMA.Seed729

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

/-- C(pM+k, k) * P(k) = C(M + k/p, k/p) * prod (pM + i). -/
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

/-- C(pM-1, k) * P(k) = C(M-1, k/p) * prod (pM - i), for M >= 1. -/
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

/-- Terms with p not dividing j vanish mod p^E when p^E divides N. -/
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

-- The next three lemmas are copied from work/Proofs/A357506Steps/JacobsthalH3.lean.

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

/-- Inverses agree under reduction from p^E to p^w. -/
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

/-- An element of ZMod (p^E) vanishing in ZMod (p^w) is a multiple of p^w. -/
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

/-- Block sums of inverse squares: over a block of length p^w c starting at a multiple of p^w,
the sum of 1/a^2 over the a prime to p is a multiple of p^w in ZMod (p^E) (p at least 5). -/
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  -- G + F is prime to p
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- K(pM', x) = K(M', x / p) mod p^t when p^t divides p M'. -/
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

/-- K(N, x) = K(N/p, x/p) in ZMod (p^t) when p^t divides N = p M'. -/
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

/-- The sum over j not divisible by p, mod p^s, of K(N, j)/j^2 vanishes (N = m p^s). -/
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  -- shift K(N, j - 1) to K(N, j)
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring


theorem pk_pred_div (p k : ℕ) (hp : 0 < p) (hk : 0 < k) : (p * k - 1) / p = k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show p * (k' + 1) - 1 = p * k' + (p - 1) by rw [mul_add, mul_one]; omega,
    Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p)]
  simp

/-- C(pM, pk) F = C(M, k) Q for k >= 1 (F, Q: products over i < pk prime to p of i, pM - i). -/
theorem cq_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    (((p * M).choose (p * k) : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      ((M.choose k : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  have ha := choose_sub_id p M hM hp (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at ha
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  have e1 := Nat.add_one_mul_choose_eq (p * M - 1) (p * k - 1)
  rw [show p * M - 1 + 1 = p * M by omega, show p * k - 1 + 1 = p * k by omega] at e1
  have e2 := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
  rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e2
  have e1' : ((p : ℤ) * M) * (((p * M - 1).choose (p * k - 1) : ℕ) : ℤ) =
      (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * k) := by exact_mod_cast e1
  have e2' : (M : ℤ) * (((M - 1).choose (k - 1) : ℕ) : ℤ) = ((M.choose k : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast e2
  have hne : (p : ℤ) * k ≠ 0 := by
    have : (0 : ℤ) < p * k := by exact_mod_cast hpk
    omega
  apply mul_right_cancel₀ hne
  linear_combination (-F) * e1' + ((p : ℤ) * Q) * e2' + ((p : ℤ) * M) * ha

/-- C(pM + pk - 1, pk - 1) F = C(M + k - 1, k - 1) R for k >= 1 (R: product of pM + i). -/
theorem cr_id (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + (k - 1)).choose (k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hb := choose_add_id p M (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at hb
  exact hb

theorem choose_shift (N k : ℕ) (hk : 0 < k) : (N + k - 1).choose N = (N + (k - 1)).choose (k - 1) := by
  rw [show N + k - 1 = N + (k - 1) by omega, Nat.choose_symm_add]

/-- The exact termwise identity: v(pM, pk) F^3 = v(M, k) Q^2 R for k >= 1. -/
theorem v_term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hc := cq_id p M k hp hM hk
  have hd := cr_id p M k hp hk
  rw [choose_shift (p * M) (p * k) hpk, choose_shift M k hk]
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F + ((M.choose k : ℕ) : ℤ) * Q) *
      (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) * F * hc
    + ((M.choose k : ℕ) : ℤ) ^ 2 * Q ^ 2 * hd

theorem v_zero (N : ℕ) (hN : 0 < N) : (N.choose 0) ^ 2 * (N + 0 - 1).choose N = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : N + 0 - 1 < N), mul_zero]

/-- The terms k = p k' at level 3s (p >= 5). -/
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hid := v_term_id p M k hp.pos hM hk0
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  -- the factor p^(2(s - σ)) of v(M, k), from C(M, k)^2
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣ (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ (M.choose k) ^ 2 * (M + k - 1).choose M := by
      rw [mul_comm 2 (s - σ), pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      (((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : (((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))) ^ 2 *
          (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 =
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

/-- The terms k = p k' mod p^E whenever p^E divides p M (any prime). -/
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  have hid := v_term_id p M k hp.pos hM hk0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ E)) * (M : ZMod (p ^ E))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M) (p ^ E)).2 hE
    push_cast at this; exact this
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
  push_cast at h2
  rw [hN] at h2
  simp only [zero_sub, zero_add] at h2
  have hQ : (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  rw [hQ] at h2
  have hu := isUnit_F p E (p * k) hp
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
  have hu3 : IsUnit (F ^ 3) := hu.pow 3
  push_cast
  have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) ^ 2 *
        (((p * M + p * k - 1).choose (p * M) : ℕ) : ZMod (p ^ E))
      - ((M.choose k : ℕ) : ZMod (p ^ E)) ^ 2 * (((M + k - 1).choose M : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
    linear_combination h2
  exact (hu3.mul_left_eq_zero).1 this

/-- v(N, j) j^2 = N^2 K(N, j - 1). -/
theorem v_id (N j : ℕ) (hj : 0 < j) :
    (((N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) * (j : ℤ) ^ 2 =
      (N : ℤ) ^ 2 * ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  rw [choose_shift N j hj]
  push_cast
  linear_combination (-((((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)) *
    (((N.choose j : ℕ) : ℤ) * (j : ℤ) + (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ))) * a'

/-- The terms k prime to p vanish mod p^(3s) (p >= 5, N = m p^s). -/
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) := by
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ZMod (p ^ (3 * s))) =
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (v_id (m * p ^ s) j hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * (J * J⁻¹ + 1)) * hu + (J⁻¹) ^ 2 * h
  rw [sum_congr rfl hterm, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y)
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * ((m : ZMod (p ^ (3 * s))) ^ 2 * y) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- The seed congruence for the second form, mod p^(3s), for every prime p >= 5. -/
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          ((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          ((m * p ^ (s - 1)).choose j) ^ 2 * (m * p ^ (s - 1) + j - 1).choose (m * p ^ (s - 1))
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

/-- The seed congruence for the second form mod p^E, for every prime, when p^E divides p M. -/
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1), ((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), (M.choose j) ^ 2 * (M + j - 1).choose M : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    exact term_modE p M k E hp hM hE
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h' ⊢
    exact Dvd.dvd.mul_right (dvd_pow h' two_ne_zero) _

/-- One telescoping step: u(k+1) - v(k+1) = K(k+1) - K(k). -/
theorem tele_term (n x : ℕ) :
    ((n.choose (x + 1) * (n + 1).choose (x + 1) * (n + (x + 1) + 1).choose (x + 1) : ℕ) : ℚ) -
      ((((n + 1).choose (x + 1)) ^ 2 * (n + 1 + (x + 1) - 1).choose (n + 1) : ℕ) : ℚ) =
    ((((n.choose (x + 1)) ^ 2 * (n + 1 + (x + 1)).choose (x + 1)) : ℕ) : ℚ) -
      ((((n.choose x) ^ 2 * (n + 1 + x).choose x) : ℕ) : ℚ) := by
  have f1 := Nat.add_one_mul_choose_eq n x
  have f2 := ch_succ_int n x
  have f3 := Nat.add_one_mul_choose_eq (n + 1 + x) x
  have f4 : (n + 1 + (x + 1) - 1).choose (n + 1) = (n + 1 + x).choose x := by
    rw [show n + 1 + (x + 1) - 1 = n + 1 + x by omega, Nat.choose_symm_add]
  rw [f4, show n + (x + 1) + 1 = n + 1 + x + 1 by ring, show n + 1 + (x + 1) = n + 1 + x + 1 by ring]
  have hx : ((x : ℚ) + 1) ≠ 0 := by positivity
  have g1 : (((n + 1).choose (x + 1) : ℕ) : ℚ) = ((n : ℚ) + 1) * ((n.choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f1
    push_cast at this
    linarith
  have g2 : ((n.choose (x + 1) : ℕ) : ℚ) = ((n.choose x : ℕ) : ℚ) * ((n : ℚ) - x) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℤ => (t : ℚ)) f2
    push_cast at this
    linarith
  have g3 : (((n + 1 + x + 1).choose (x + 1) : ℕ) : ℚ) =
      ((n : ℚ) + 1 + x + 1) * (((n + 1 + x).choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f3
    push_cast at this
    linarith
  push_cast
  rw [g1, g2, g3]
  field_simp
  ring

/-- The second form of A108628: c(n) = Sum_k C(n+1,k)^2 C(n+k,n+1). -/
theorem c_eq (n : ℕ) : ((OMA.S_oeis_a362729.c n : ℕ) : ℚ) =
    ∑ j ∈ range (n + 1 + 1), ((((n + 1).choose j) ^ 2 * (n + 1 + j - 1).choose (n + 1) : ℕ) : ℚ) := by
  have step : ∀ L : ℕ, ∑ k ∈ range (L + 1),
      (((n.choose k * (n + 1).choose k * (n + k + 1).choose k : ℕ) : ℚ) -
        ((((n + 1).choose k) ^ 2 * (n + 1 + k - 1).choose (n + 1) : ℕ) : ℚ)) =
      ((((n.choose L) ^ 2 * (n + 1 + L).choose L) : ℕ) : ℚ) := by
    intro L
    induction L with
    | zero =>
      simp
    | succ x ih =>
      rw [sum_range_succ, ih, tele_term n x]
      ring
  have h := step (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), sum_sub_distrib] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Nat.cast_zero] at h
  rw [sub_eq_zero] at h
  rw [← h, sum_range_succ, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
  unfold OMA.S_oeis_a362729.c
  push_cast
  ring

theorem c_eq_int (N : ℕ) (hN : 0 < N) : ((OMA.S_oeis_a362729.c (N - 1) : ℕ) : ℤ) =
    ((∑ j ∈ range (N + 1), (N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := c_eq n
  exact_mod_cast this

/-- The full seed congruence: mod p^(3s) for p >= 7 (indeed p >= 5), mod p^s for every prime. -/
theorem seed_full : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ) := by
  intro p hp _ m s hm hs
  have hN1 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [c_eq_int _ hN1, c_eq_int _ hM]
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    exact_mod_cast this

end OMA.Seed729

theorem OMA.Seed729.seed_solution : OMA.R_oeis_a362729_R1.H1 := by
  intro p hp hp3 m s hm hs
  exact OMA.Seed729.seed_full p hp hp3 m s hm hs

namespace OMA.SisterH3d

open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa
open scoped Nat

theorem aa_ex : ∃ f : ℕ → ℤ, ∀ n, f n = ((OMA.S_oeis_a362729.c (n - 1) : ℕ) : ℤ) :=
  ⟨fun n => ((OMA.S_oeis_a362729.c (n - 1) : ℕ) : ℤ), fun _ => rfl⟩

theorem aa_def (n : ℕ) : (Classical.choose aa_ex) n = ((OMA.S_oeis_a362729.c (n - 1) : ℕ) : ℤ) :=
  Classical.choose_spec aa_ex n

theorem Ha_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Ha_zero (n : ℕ) : Classical.choose Ha_ex n 0 = 0 := (Classical.choose_spec Ha_ex n).1

theorem Ha_succ (n k : ℕ) : Classical.choose Ha_ex n (k + 1) = 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  (Classical.choose_spec Ha_ex n).2 k

theorem ha_term (n k : ℕ) :
    5 * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ)
      - 2 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      + (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Ha_ex) n (k + 1) - (Classical.choose Ha_ex) n k := by
  rcases k with _ | j
  · simp [Ha_zero, Ha_succ]; ring
  · simp only [Ha_zero, Ha_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega), cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega), f1 (n + j + 1) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem c_q (n : ℕ) :
    ((OMA.S_oeis_a362729.c n : ℕ) : ℚ) = ∑ k ∈ range (n + 2),
      (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ) := by
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
  simp only [OMA.S_oeis_a362729.c]
  push_cast
  ring

theorem five_a (n : ℕ) : 5 * ((OMA.S_oeis_a362729.c n : ℕ) : ℤ) = 2 * (Classical.choose bb_ex) (n + 1) - (Classical.choose bb_ex) n := by
  have hq : 5 * (((OMA.S_oeis_a362729.c n : ℕ) : ℤ) : ℚ) - 2 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ) + (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 2),
        (5 * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ)
        - 2 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
        + (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => ha_term n k), sum_range_sub]
      simp [Ha_zero, Ha_succ]
    rw [Int.cast_natCast, c_q, bb_q (n + 1) (n + 2) (by omega), bb_q n (n + 2) (by omega), ← hs, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((5 * ((OMA.S_oeis_a362729.c n : ℕ) : ℤ) - 2 * (Classical.choose bb_ex) (n + 1) + (Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    push_cast; push_cast at hq; linarith
  have := (Int.cast_eq_zero).1 this
  linear_combination this

theorem two_a (n : ℕ) (hn : 1 ≤ n) :
    2 * (Classical.choose aa_ex) n = (Classical.choose bb_ex) n - (Classical.choose cc_ex) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := five_a m
  have h2 := five_c m
  rw [aa_def, show m + 1 - 1 = m by omega]
  omega

theorem half_dvd (p E : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (X : ℤ) (h : (p : ℤ) ^ E ∣ 2 * X) :
    (p : ℤ) ^ E ∣ X := by
  have hc : IsCoprime ((p : ℤ) ^ E) 2 := by
    apply IsCoprime.pow_left
    have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have := Nat.isCoprime_iff_coprime.mpr this
    simpa using this
  exact hc.dvd_of_dvd_mul_left h

theorem a_lucas (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (((Classical.choose aa_ex) (p * m + s) : ℤ) : ZMod p) = (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose aa_ex) s : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have e1 := congrArg (Int.cast : ℤ → ZMod p) (two_a (p * m + s) (by omega))
  have e2 := congrArg (Int.cast : ℤ → ZMod p) (two_a s hs)
  have l1 := lucas_b p m hp s hsp
  have l2 := c_lucas p m s hp h7 hs hsp
  push_cast at e1 e2
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
  have : (2 : ZMod p) * ((((Classical.choose aa_ex) (p * m + s) : ℤ) : ZMod p) - (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose aa_ex) s : ℤ) : ZMod p)) = 0 := by
    linear_combination e1 - (((Classical.choose bb_ex) m : ℤ) : ZMod p) * e2 + l1 - l2
  have := (mul_eq_zero.mp this).resolve_left h2
  linear_combination this

theorem w_dvd_a (p s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ∣ (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s := by
  have := Fact.mk hp
  have hc := w_dvd p s hp h7 hs hsp
  have l1 := lucas_b p 1 hp s hsp
  rw [mul_one, bb_one] at l1
  have hb : (p : ℤ) ∣ (Classical.choose bb_ex) (p + s) - 3 * (Classical.choose bb_ex) s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [l1]; push_cast; ring
  have e : 2 * ((Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s) =
      ((Classical.choose bb_ex) (p + s) - 3 * (Classical.choose bb_ex) s) - ((Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s) := by
    linear_combination two_a (p + s) (by omega) - 3 * two_a s hs
  have key : (p : ℤ) ^ 1 ∣ 2 * ((Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s) := by
    rw [pow_one, e]; exact dvd_sub hb hc
  simpa using half_dvd p 1 hp (by omega) _ key

theorem rank_one_a (p m s : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 2 ∣ 3 * (Classical.choose aa_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose aa_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s) := by
  apply half_dvd p 2 hp (by omega)
  have e : 2 * (3 * (Classical.choose aa_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose aa_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s)) =
      (3 * (Classical.choose bb_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + s) - 3 * (Classical.choose bb_ex) s)) -
      (3 * (Classical.choose cc_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose cc_ex) s - (m : ℤ) * (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s)) := by
    linear_combination 3 * two_a (p * m + s) (by omega) - 3 * (Classical.choose bb_ex) m * two_a s hs -
      (m : ℤ) * (Classical.choose bb_ex) m * (two_a (p + s) (by omega) - 3 * two_a s hs)
  rw [e]
  exact dvd_sub (rank_one_b p m hp s hsp) (rank_one_c p m s hp h5 hs hsp)

theorem RK_a (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) (w : ℤ)
    (hw : (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w) :
    (((Classical.choose aa_ex) (p * m + s) : ℤ) : ZMod (p ^ 2)) * ((p * m + s : ℕ) : ZMod (p ^ 2))⁻¹ =
      (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * ((((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹ +
        (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * ((w : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
          ((s : ℕ) : ZMod (p ^ 2))⁻¹ - (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := rank_one_a p m s hp (by omega) h7 hs hsp
  rw [hw] at h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (by exact_mod_cast h1)
  push_cast at h3
  have hu := unit_nat p 2 s hp (Nat.not_dvd_of_pos_of_lt hs hsp)
  have i3 : (3 : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ = 1 := by
    have := unit_nat p 2 3 hp (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))
    exact_mod_cast this
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hinv : ((p * m + s : ℕ) : ZMod (p ^ 2))⁻¹ = ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
    rw [show ((p * m + s : ℕ) : ZMod (p ^ 2)) = ((s : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) by
      push_cast; ring]
    exact inv_add_nil _ _ hu (by rw [mul_pow, hp2, zero_mul])
  rw [hinv]
  set C := (((Classical.choose aa_ex) (p * m + s) : ℤ) : ZMod (p ^ 2))
  set b := (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2))
  set c := (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2))
  set u := ((s : ℕ) : ZMod (p ^ 2))⁻¹
  set t := (3 : ZMod (p ^ 2))⁻¹
  set P := (p : ZMod (p ^ 2))
  set M := (m : ZMod (p ^ 2))
  linear_combination (t * (u - P * M * u ^ 2)) * h3 - ((C - b * c) * (u - P * M * u ^ 2)) * i3 -
    (t * M ^ 2 * b * (w : ZMod (p ^ 2)) * u ^ 2) * hp2

theorem X_eq_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (w : ℕ → ℤ)
    (hw : ∀ s, 1 ≤ s → s < p → (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w s) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) =
    ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) *
      ∑ s ∈ range (p - 1),
        ((((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [filt_blocks p (p * j) hp.pos]
  apply sum_congr rfl; intro m hm
  have hm' := mem_range.mp hm
  have hpj : p * (p * j) = p * m + p * (p * j - 1 - m) + p := by
    rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
  rw [sum_congr rfl (fun s hs => by
    have hs' := mem_range.mp hs
    rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by omega,
      RK_a p m (s + 1) hp h7 (by omega) (by omega) (w (s + 1)) (hw _ (by omega) (by omega)),
      RK_a p (p * j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega) (w (p - 1 - s)) (hw _ (by omega) (by omega))])]
  apply abstractX (p : ZMod (p ^ 2)) hp2 (p - 1)
    (fun s => (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹)
    (fun s => (w s : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * (((s : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
  have hc : ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * j - 1 - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [hc]
  linear_combination (j : ZMod (p ^ 2)) * hp2

theorem Xs_zero_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (hje : j % 2 = 0) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹)) = 0 := by
  have := Fact.mk hp
  have hex : ∀ s, ∃ w : ℤ, 1 ≤ s → s < p → (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w := by
    intro s
    by_cases h : 1 ≤ s ∧ s < p
    · obtain ⟨w, hw⟩ := w_dvd_a p s hp h7 h.1 h.2; exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn : (p - 1) % 2 = 0 := by omega
  have ht : (2 : ZMod (p ^ 2)) * 2⁻¹ = 1 := by
    have := unit_nat p 2 2 hp (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ZMod (p ^ 2), ∀ t, α t = (((Classical.choose aa_ex) (t) : ℤ) : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ZMod (p ^ 2), ∀ t, γ t = (w t : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
      ((t : ℕ) : ZMod (p ^ 2))⁻¹ - (((Classical.choose aa_ex) (t) : ℤ) : ZMod (p ^ 2)) * (((t : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := ⟨_, fun _ => rfl⟩
  have hRK : ∀ m t, 1 ≤ t → t < p → (((Classical.choose aa_ex) (p * m + t) : ℤ) : ZMod (p ^ 2)) * ((p * m + t : ℕ) : ZMod (p ^ 2))⁻¹ =
      (((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (α t + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * γ t) := by
    intro m t h1 h2
    rw [hα, hγ]
    exact RK_a p m t hp h7 h1 h2 (w t) (hw t h1 h2)
  obtain ⟨Sg, hSg⟩ : ∃ S : ZMod (p ^ 2), S = ∑ s ∈ range (p - 1),
      (-1 : ZMod (p ^ 2)) ^ (s + 1) * (γ (s + 1) * α (p - 1 - s)) := ⟨_, rfl⟩
  have hSa : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (s + 1) * (α (s + 1) * α (p - 1 - s)) = 0 := by
    have hF : ∀ m < p - 1, α (p - 1 - 1 - m + 1) * α (p - 1 - (p - 1 - 1 - m)) =
        α (m + 1) * α (p - 1 - m) := by
      intro m hm
      rw [show p - 1 - 1 - m + 1 = p - 1 - m by omega, show p - 1 - (p - 1 - 1 - m) = m + 1 by omega,
        mul_comm]
    have hz : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ s * (α (s + 1) * α (p - 1 - s)) = 0 :=
      alt7_zero 2⁻¹ ht (p - 1) hn _ hF
    have e : ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (s + 1) * (α (s + 1) * α (p - 1 - s)) =
        -∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ s * (α (s + 1) * α (p - 1 - s)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      ring
    rw [e, hz, neg_zero]
  have hm_eq : ∀ m ∈ range (p * j), ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
      ((((Classical.choose aa_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - (p * m + (s + 1))) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - (p * m + (s + 1)) : ℕ) : ZMod (p ^ 2))⁻¹)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ m * ((2 * (m : ZMod (p ^ 2)) + 1) *
        ((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))))) * Sg := by
    intro m hm
    have hm' := mem_range.mp hm
    have key : ∀ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
        ((((Classical.choose aa_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
          ((((Classical.choose aa_ex) (p * (p * j) - (p * m + (s + 1))) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - (p * m + (s + 1)) : ℕ) : ZMod (p ^ 2))⁻¹)) =
        (-1 : ZMod (p ^ 2)) ^ m * ((-1 : ZMod (p ^ 2)) ^ (s + 1) *
          (((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (α (s + 1) + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * γ (s + 1))) *
          ((((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * (α (p - 1 - s) + (p : ZMod (p ^ 2)) * ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) *
            γ (p - 1 - s))))) := by
      intro s hs
      have hs' := mem_range.mp hs
      rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by
            have : p * (p * j) = p * (p * j - 1 - m) + p * m + p := by
              rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
            omega,
        hRK m (s + 1) (by omega) (by omega), hRK (p * j - 1 - m) (p - 1 - s) (by omega) (by omega),
        pow_add, sg7_pm (R := ZMod (p ^ 2)) p m hpo]
      ring
    rw [sum_congr rfl key, ← mul_sum, abstractXs (p : ZMod (p ^ 2)) hp2 (p - 1) hn α γ, hSa, ← hSg]
    have hc : ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (j : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) - 1 := by
      rw [Nat.cast_sub (show m ≤ p * j - 1 by omega), Nat.cast_sub (show 1 ≤ p * j by omega)]
      push_cast
      ring
    rw [hc]
    linear_combination (-((-1 : ZMod (p ^ 2)) ^ m * (((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * Sg *
      (j : ZMod (p ^ 2)))) * hp2
  rw [filt_blocks p (p * j) hp.pos, sum_congr rfl hm_eq, ← sum_mul, ← mul_sum]
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hE : (p : ZMod (p ^ 2)) ^ (2 - 1) * ∑ m ∈ range (p * j), (-1 : ZMod (p ^ 2)) ^ m *
      ((2 * (m : ZMod (p ^ 2)) + 1) * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)))) = 0 := by
    apply kill1 p 2 hp (by norm_num) hd
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast,
      map_intCast]
    exact E1p p j hp h7 hje
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hE
  rw [hE, zero_mul]

end OMA.SisterH3d

namespace OMA.SisterH3d

open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

theorem kappa_lucas_a (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 4 ∣ (Classical.choose aa_ex) (p * (p * m + s)) - (Classical.choose aa_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose aa_ex) (p * s) - (Classical.choose aa_ex) s) := by
  apply half_dvd p 4 hp (by omega)
  have h1 : 1 ≤ p * (p * m + s) := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
  have h2 : 1 ≤ p * s := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
  have e : 2 * ((Classical.choose aa_ex) (p * (p * m + s)) - (Classical.choose aa_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose aa_ex) (p * s) - (Classical.choose aa_ex) s)) =
      ((Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s)) -
      ((Classical.choose cc_ex) (p * (p * m + s)) - (Classical.choose cc_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p * s) - (Classical.choose cc_ex) s)) := by
    linear_combination two_a (p * (p * m + s)) h1 - two_a (p * m + s) (by omega) -
      (Classical.choose bb_ex) m * (two_a (p * s) h2 - two_a s hs)
  rw [e]
  exact dvd_sub (hK3 m s hs hsp) (kappa_lucas p hp (by omega) m s hs hsp)

theorem kap_mod_a (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k)
    (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    ((κ (p * m + s) : ℤ) : ZMod p) = (((Classical.choose bb_ex) m : ℤ) : ZMod p) * ((κ s : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have hnd : ¬ p ∣ p * m + s := fun hd =>
    Nat.not_dvd_of_pos_of_lt (by omega) hsp ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
  have hnd' : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt (by omega) hsp
  have hd := kappa_lucas_a p hp h7 hK3 m s hs hsp
  rw [hκ _ hnd, hκ _ hnd'] at hd
  rw [show (p : ℤ) ^ 4 = (p : ℤ) ^ 3 * p by ring,
    show (p : ℤ) ^ 3 * κ (p * m + s) - (Classical.choose bb_ex) m * ((p : ℤ) ^ 3 * κ s) =
      (p : ℤ) ^ 3 * (κ (p * m + s) - (Classical.choose bb_ex) m * κ s) by ring] at hd
  have hp3 : (p : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hp.ne_zero)
  have hd' := (mul_dvd_mul_iff_left hp3).mp hd
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd'
  push_cast at h0
  linear_combination h0

theorem Y_key_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) :
    ∀ m ∈ range j, ∀ s ∈ range (p - 1),
      2 * ((((Classical.choose aa_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)) : ZMod p) * ((p * m + (s + 1) : ℕ) : ZMod p)⁻¹) =
      ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) *
        (2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod p) * ((p - 1 - s : ℕ) : ZMod p)⁻¹) *
          ((κ (s + 1) : ZMod p) * ((s + 1 : ℕ) : ZMod p)⁻¹)) := by
  have := Fact.mk hp
  intro m hm s hs
  have hm' := mem_range.mp hm
  have hs' := mem_range.mp hs
  rw [show p * j - (p * m + (s + 1)) = p * (j - 1 - m) + (p - 1 - s) by
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · have : p * j = p * (j - 1 - m) + p * m + p := by
          rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
        omega,
    a_lucas p (j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega),
    kap_mod_a p hp h7 hK3 κ hκ m (s + 1) (by omega) (by omega)]
  have e1 : ((p * (j - 1 - m) + (p - 1 - s) : ℕ) : ZMod p) = ((p - 1 - s : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have e2 : ((p * m + (s + 1) : ℕ) : ZMod p) = ((s + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [e1, e2]
  ring

theorem Y_mod_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) :
    ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹) =
    (∑ a ∈ range j, (((Classical.choose bb_ex) a : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p)) *
      ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod p) * ((p - 1 - s : ℕ) : ZMod p)⁻¹) *
          ((κ (s + 1) : ZMod p) * ((s + 1 : ℕ) : ZMod p)⁻¹) := by
  rw [filt_blocks p j hp.pos]
  rw [sum_congr rfl (fun m hm => sum_congr rfl (Y_key_a p j hp h7 hK3 κ hκ m hm))]
  simp only [← mul_sum, ← sum_mul]

theorem Ys_p_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) :
    ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k), (-1 : ZMod p) ^ k *
      (2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹)) = 0 := by
  have := Fact.mk hp
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast nz p 2 hp (by norm_num) (by omega))
  have hF : ∑ m ∈ range j, (-1 : ZMod p) ^ m * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) = 0 := by
    have hF' : ∀ m < j, (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - (j - 1 - m)) : ℤ) : ZMod p) =
        (((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p) := by
      intro m hm
      rw [show j - 1 - (j - 1 - m) = m by omega, mul_comm]
    exact alt7_zero 2⁻¹ h2 j hje _ hF'
  rw [filt_blocks p j hp.pos]
  have hterm : ∀ m ∈ range j, ∀ s ∈ range (p - 1), (-1 : ZMod p) ^ (p * m + (s + 1)) *
      (2 * ((((Classical.choose aa_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)) : ZMod p) * ((p * m + (s + 1) : ℕ) : ZMod p)⁻¹)) =
      ((-1 : ZMod p) ^ m * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p))) *
        ((-1 : ZMod p) ^ (s + 1) * (2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod p) * ((p - 1 - s : ℕ) : ZMod p)⁻¹) *
          ((κ (s + 1) : ZMod p) * ((s + 1 : ℕ) : ZMod p)⁻¹))) := by
    intro m hm s hs
    rw [pow_add, sg7_pm (R := ZMod p) p m hpo, Y_key_a p j hp h7 hK3 κ hκ m hm s hs]
    ring
  rw [sum_congr rfl (fun m hm => sum_congr rfl (hterm m hm))]
  simp only [← mul_sum, ← sum_mul, hF, zero_mul]

theorem PYs_zero_a (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) :
    (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) = 0 := by
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hx : ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) = 0 := by
    rw [map_sum]
    refine Eq.trans ?_ (Ys_p_a p j hp h7 hje hK3 κ hκ)
    apply sum_congr rfl
    intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    have hk2 : ¬ p ∣ p * j - k := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast]
    rw [cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  have hk := kill1 p 2 hp (by norm_num) hd _ hx
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hk
  exact hk

end OMA.SisterH3d

namespace OMA.SisterH3d

open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

theorem Z_eq_a (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (w : ℕ → ℤ) (hw : ∀ s, 1 ≤ s → s < p → (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w s) :
    ∑ s ∈ Ico 1 p, (((Classical.choose aa_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose aa_ex) s - (Classical.choose aa_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ = 3 * ∑ s ∈ range (p - 1),
        ((((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) := by
  have h3 := three_unit p hp h7
  rw [sum_Ico_eq_sum_range, mul_sum]
  apply sum_congr rfl; intro s hs
  have hs' := mem_range.mp hs
  have hw' := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (hw (s + 1) (by omega) (by omega))
  push_cast at hw'
  rw [← add_assoc] at hw'
  have hu1 := unit_nat p 2 (s + 1) hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have hu2 := unit_nat p 2 (p - 1 - s) hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have hm : (((s + 1) * (p - 1 - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [Nat.cast_mul]
    linear_combination ((p - 1 - s : ℕ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ * hu1 + hu2
  rw [show p - (1 + s) = p - 1 - s by omega, show 1 + s = s + 1 by ring, hm]
  push_cast
  linear_combination -((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ *
    ((s : ZMod (p ^ 2)) + 1)⁻¹) * hw' +
    ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ *
    ((s : ZMod (p ^ 2)) + 1)⁻¹ * (p : ZMod (p ^ 2)) * (w (s + 1) : ZMod (p ^ 2))) * h3

theorem Zp_a (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (w : ℕ → ℤ) (hw : ∀ s, 1 ≤ s → s < p → (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w s)
    (hres : (∑ s ∈ Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (∑ s ∈ range (p - 1),
        ((((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹)) = 0 := by
  have := Fact.mk hp
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  rw [sum_Ico_eq_sum_range] at hres
  have key : ∀ s ∈ range (p - 1), ZMod.castHom hd (ZMod p)
      (((((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹)) =
      -(((OMA.S_oeis_a362729.c (1 + s - 1) * OMA.S_oeis_a362729.c (p - (1 + s) - 1) : ℕ) : ZMod p) * (((1 + s : ℕ) : ZMod p) ^ 2)⁻¹) := by
    intro s hs
    have hs' := mem_range.mp hs
    have hu1 : ¬ p ∣ s + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hu2 : ¬ p ∣ p - 1 - s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [map_mul, map_sub, map_natCast, map_intCast, ZMod.natCast_self, zero_mul, sub_zero]
    rw [cinv _ _ _ hd (coprime_of_not_dvd hp hu1 2), cinv _ _ _ hd (coprime_of_not_dvd hp hu2 2), aa_def, aa_def,
      show 1 + s - 1 = s by omega, show s + 1 - 1 = s by omega, show p - (1 + s) - 1 = p - 1 - s - 1 by omega,
      show 1 + s = s + 1 by omega]
    have e1 : ((p - 1 - s : ℕ) : ZMod p) = -((s + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    have hx : ((s + 1 : ℕ) : ZMod p) ≠ 0 := nz p (s + 1) hp (by omega) (by omega)
    rw [e1]
    push_cast
    push_cast at hx
    field_simp
  rw [map_sum, sum_congr rfl key, sum_neg_distrib, hres, neg_zero]

theorem ker1 (p : ℕ) (hp : p.Prime) (hd : p ∣ p ^ 2) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom hd (ZMod p) x = 0) : ∃ y : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * y := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, by rw [← ZMod.natCast_zmod_val x, hy]; push_cast; ring⟩

theorem L2A (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k)
    (hres : (∑ s ∈ Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0)
    (hcore : (((∑ k ∈ range p, (Classical.choose bb_ex) k * (Classical.choose bb_ex) (p - 1 - k) : ℤ)) : ZMod (p ^ 2)) * (∑ s ∈ Ico 1 p, (((Classical.choose aa_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose aa_ex) s - (Classical.choose aa_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) +
      3 * (p : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0) :
        ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = 0  := by
  have := Fact.mk hp
  have hex : ∀ s, ∃ w : ℤ, 1 ≤ s → s < p → (Classical.choose aa_ex) (p + s) - 3 * (Classical.choose aa_ex) s = p * w := by
    intro s
    by_cases h : 1 ≤ s ∧ s < p
    · obtain ⟨w, hw⟩ := w_dvd_a p s hp h7 h.1 h.2; exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  have hZ := Z_eq_a p hp h7 w hw
  have hZp := Zp_a p hp h7 w hw hres
  rw [hZ] at hcore
  rw [X_eq_a p j hp h7 hj w hw, ← sum_mul]
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  generalize (∑ s ∈ range (p - 1),
        ((((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose aa_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * (((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)) *
        ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹)) = Z at hZp hcore ⊢
  have hmapE : ZMod.castHom hd (ZMod p)
      (∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))) =
      ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod p) := by
    simp only [map_sum, map_mul, map_intCast]
  have hmapY : ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) =
      ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod p) * ((p * j - k : ℕ) : ZMod p)⁻¹) * ((κ k : ZMod p) * ((k : ℕ) : ZMod p)⁻¹) := by
    rw [map_sum]; apply sum_congr rfl; intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    have hk2 : ¬ p ∣ p * j - k := fun h => by
      have := Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, map_intCast, map_intCast,
      cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  have hmapC : ZMod.castHom hd (ZMod p) (∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹)) =
      ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod p) * ((p - 1 - s : ℕ) : ZMod p)⁻¹) *
          ((κ (s + 1) : ZMod p) * ((s + 1 : ℕ) : ZMod p)⁻¹) := by
    rw [map_sum]; apply sum_congr rfl; intro s hs
    have hs' := mem_range.mp hs
    have hu1 : ¬ p ∣ s + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hu2 : ¬ p ∣ p - 1 - s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, map_intCast, map_intCast,
      cinv _ _ _ hd (coprime_of_not_dvd hp hu2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hu1 2)]
  have hmapQ : ZMod.castHom hd (ZMod p) (((∑ k ∈ range p, (Classical.choose bb_ex) k * (Classical.choose bb_ex) (p - 1 - k) : ℤ)) : ZMod (p ^ 2)) =
      ∑ k ∈ range p, (((Classical.choose bb_ex) k : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - k) : ℤ) : ZMod p) := by
    rw [map_intCast]; push_cast; rfl
  have hmapF : ZMod.castHom hd (ZMod p) (((∑ a ∈ range j, (Classical.choose bb_ex) a * (Classical.choose bb_ex) (j - 1 - a) : ℤ)) : ZMod (p ^ 2)) =
      ∑ a ∈ range j, (((Classical.choose bb_ex) a : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p) := by
    rw [map_intCast]; push_cast; rfl
  generalize (∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2))) = E at hmapE ⊢
  generalize (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) = Y at hmapY ⊢
  generalize (∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹)) = Cc at hmapC hcore
  generalize (((∑ k ∈ range p, (Classical.choose bb_ex) k * (Classical.choose bb_ex) (p - 1 - k) : ℤ)) : ZMod (p ^ 2)) = Qt at hmapQ hcore
  generalize (((∑ a ∈ range j, (Classical.choose bb_ex) a * (Classical.choose bb_ex) (j - 1 - a) : ℤ)) : ZMod (p ^ 2)) = Ft at hmapF
  obtain ⟨z, hz⟩ := ker1 p hp hd Z hZp
  have hE := lift1 p 2 hp (by norm_num) hd E (Qt * Ft) (by rw [map_mul, hmapE, hmapQ, hmapF, E_mod p j hp])
  have hY := lift1 p 2 hp (by norm_num) hd Y (Ft * Cc) (by rw [map_mul, hmapY, hmapF, hmapC, Y_mod_a p j hp h7 hK3 κ hκ])
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hE hY
  have h3 := three_unit p hp h7
  rw [hz] at hcore ⊢
  linear_combination z * hE + hY + Ft * (3 : ZMod (p ^ 2))⁻¹ * hcore -
    Ft * (Qt * (p : ZMod (p ^ 2)) * z + (p : ZMod (p ^ 2)) * Cc) * h3

end OMA.SisterH3d

namespace OMA.SisterH3d

open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

theorem hL729 (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (g : ℕ → ℤ)
    (hg : ∀ i, g i = (1 - (-1 : ℤ) ^ i) * (Classical.choose aa_ex) i)
    (hK3 : ∀ m s : ℕ, 1 ≤ s → s < p → (p : ℤ) ^ 4 ∣ (Classical.choose bb_ex) (p * (p * m + s)) - (Classical.choose bb_ex) (p * m + s) -
      (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p * s) - (Classical.choose bb_ex) s))
    (hres : (∑ s ∈ Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0)
    (hcoreF : ∀ κ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) →
      (((∑ k ∈ range p, (Classical.choose bb_ex) k * (Classical.choose bb_ex) (p - 1 - k) : ℤ)) : ZMod (p ^ 2)) * (∑ s ∈ Ico 1 p, (((Classical.choose aa_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose aa_ex) s - (Classical.choose aa_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) +
      3 * (p : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0)
    (hsd : ∀ k, ¬ p ∣ k → (p : ℤ) ^ 3 ∣ (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k)
    (κg : ℕ → ℤ) (hκg : ∀ k, ¬ p ∣ k → g (p * k) - g k = (p : ℤ) ^ 3 * κg k) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) + (p : ZMod (p ^ 2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
  have := Fact.mk hp
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hexκ : ∀ k, ∃ κ : ℤ, ¬ p ∣ k →
      (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ := by
    intro k
    by_cases hk : p ∣ k
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨κ, hκ⟩ := hsd k hk
      exact ⟨κ, fun _ => hκ⟩
  choose κ hκ using hexκ
  have hcore := hcoreF κ hκ
  have hκgκ : ∀ k, ¬ p ∣ k → κg k = (1 - (-1 : ℤ) ^ k) * κ k := by
    intro k hk
    have h1 := hκg k hk
    have h2 := hκ k hk
    rw [hg, hg, sg7_pm (R := ℤ) p k hpo] at h1
    have hp3 : ((p : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hp.ne_zero)
    apply mul_left_cancel₀ hp3
    linear_combination -h1 + (1 - (-1 : ℤ) ^ k) * h2
  have hgz : ∀ i, ((g i : ℤ) : ZMod (p ^ 2)) = (1 - (-1 : ZMod (p ^ 2)) ^ i) * (((Classical.choose aa_ex) (i) : ℤ) : ZMod (p ^ 2)) := by
    intro i
    rw [hg i]
    push_cast
    ring
  have hκz : ∀ k, ¬ p ∣ k → ((κg k : ℤ) : ZMod (p ^ 2)) = (1 - (-1 : ZMod (p ^ 2)) ^ k) * ((κ k : ℤ) : ZMod (p ^ 2)) := by
    intro k hk
    rw [hκgκ k hk]
    push_cast
    ring
  have hNj : (-1 : ZMod (p ^ 2)) ^ (p * (p * j)) = (-1) ^ j := by
    rw [sg7_pm (R := ZMod (p ^ 2)) p (p * j) hpo, sg7_pm (R := ZMod (p ^ 2)) p j hpo]
  have hMj : (-1 : ZMod (p ^ 2)) ^ (p * j) = (-1) ^ j := sg7_pm (R := ZMod (p ^ 2)) p j hpo
  have hXg : ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹) = (1 + (-1 : ZMod (p ^ 2)) ^ j) * ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹)) - ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹))) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    have ha' := mem_range.mp (mem_filter.mp ha).1
    rw [hgz, hgz, sg7_sub (R := ZMod (p ^ 2)) (p * (p * j)) a (by omega), hNj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * ((((Classical.choose aa_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose aa_ex) (p * (p * j) - a) : ℤ) : ZMod (p ^ 2)) * ((p * (p * j) - a : ℕ) : ZMod (p ^ 2))⁻¹))) * sg7_sq (R := ZMod (p ^ 2)) a
  have hYg : ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹) = (1 + (-1 : ZMod (p ^ 2)) ^ j) * ((∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹)) - ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_filter.mp hk
    have hkr := mem_range.mp hk'.1
    rw [hgz, hκz k hk'.2, sg7_sub (R := ZMod (p ^ 2)) (p * j) k (by omega), hMj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * (2 * ((((Classical.choose aa_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2))⁻¹))) * sg7_sq (R := ZMod (p ^ 2)) k
  rw [hXg, hYg]
  have hL := L2A p j hp h7 hj hK3 κ hκ hres hcore
  rcases Nat.even_or_odd j with he | ho
  · have hje : j % 2 = 0 := Nat.even_iff.mp he
    have hXs := Xs_zero_a p j hp h7 hj hje
    have hYs := PYs_zero_a p j hp h7 hje hK3 κ hκ
    rw [Even.neg_one_pow he]
    linear_combination 2 * hL - 2 * hXs - 2 * hYs
  · rw [Odd.neg_one_pow ho]
    ring

end OMA.SisterH3d

namespace OMA.SisterKappaB

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa

theorem ub_ex : ∃ f : ∀ (N j : ℕ), ℕ, ∀ (N j : ℕ), f N j = N.choose j * N.choose j * (N + j).choose j :=
  ⟨fun (N j : ℕ) => N.choose j * N.choose j * (N + j).choose j, fun _ _ => rfl⟩

theorem ub_def : ∀ (N j : ℕ), Classical.choose ub_ex N j = N.choose j * N.choose j * (N + j).choose j :=
  Classical.choose_spec ub_ex

theorem ub_cast (q n : ℕ) : (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod q) =
    ∑ j ∈ range (n + 1), (((Classical.choose ub_ex) n j : ℕ) : ZMod q) := by
  simp only [ub_def]
  exact bb_cast q n

theorem term_id_b (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M).choose (p * k) * (p * M + p * k).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * M.choose k * (M + k).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM

  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'

  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F * ((((p * M + p * k).choose (p * k) : ℕ) : ℤ) * F) +
      (((M.choose k : ℕ) : ℤ)) * Q * ((((p * M + p * k).choose (p * k) : ℕ) : ℤ) * F)) * hc +
    ((((M.choose k : ℕ) : ℤ)) * Q * ((((M.choose k : ℕ) : ℤ)) * Q)) * hb

theorem a_term_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (M k : ℕ) (hM : 0 < M) (hk : k < M) :
    2 * ((((p * M).choose (p * k) * (p * M).choose (p * k) *
        (p * M + p * k).choose (p * k) : ℕ)) : ZMod (p ^ 4)) =
      (((M.choose k * M.choose k * (M + k).choose k : ℕ)) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) *
          (3 * (M : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) := by
  have tid := term_id_b p M k hp.pos hM hk
  rw [filter_succ] at tid
  have tid4 := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid4
  have hz4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := pow_self_zero p 4
  set S := (range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  set t1 : ZMod (p ^ 4) := ((((p * M).choose (p * k) * (p * M).choose (p * k) *
        (p * M + p * k).choose (p * k) : ℕ)) : ZMod (p ^ 4)) with ht1
  set t0 : ZMod (p ^ 4) := (((M.choose k * M.choose k * (M + k).choose k : ℕ)) :
    ZMod (p ^ 4)) with ht0
  set F := ∏ i ∈ S, (i : ZMod (p ^ 4)) with hF
  set Q := ∏ i ∈ S, ((p : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) - (i : ZMod (p ^ 4))) with hQd
  set R := ∏ i ∈ S, ((p : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) + (i : ZMod (p ^ 4))) with hRd
  have hFu : IsUnit F := isUnit_F p 4 (p * k) hp
  have hQ : Q ^ 2 = F ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (-(M : ZMod (p ^ 4))) * (-(M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) := by
    rw [← sq_prod p hp h5 ν hν k (-(M : ZMod (p ^ 4))), hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  have hR2 := sq_prod p hp h5 ν hν k (M : ZMod (p ^ 4))
  have hcg := core_gen p 3 2 1 k hp h5 ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M : ℤ) * (M + k), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  rw [← hS, ← hRd, ← hF] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M : ZMod (p ^ 4)) * ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 4)) ^ 3 * (c : ZMod (p ^ 4))) * hRc -
      (p : ZMod (p ^ 4)) ^ 2 * (c : ZMod (p ^ 4)) ^ 2 * hz4
  apply (hFu.pow 3).mul_left_cancel
  linear_combination 2 * tid4 + t0 * Q ^ 2 * h2R +
    t0 * F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M : ZMod (p ^ 4)) * ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)))) * hQ +
    t0 * F ^ 3 * (p : ZMod (p ^ 4)) ^ 2 * ν ^ 2 * (k : ZMod (p ^ 4)) ^ 2 * (-(M : ZMod (p ^ 4))) *
      (-(M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4))) * (M : ZMod (p ^ 4)) *
      ((M : ZMod (p ^ 4)) + (k : ZMod (p ^ 4))) * hz4

theorem a_top_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (M : ℕ) (hM : 0 < M) :
    2 * ((((p * M).choose (p * M) * (p * M).choose (p * M) *
        (p * M + p * M).choose (p * M) : ℕ)) : ZMod (p ^ 4)) =
      (((M.choose M * M.choose M * (M + M).choose M : ℕ)) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (M : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) *
          (3 * (M : ZMod (p ^ 4)) - (M : ZMod (p ^ 4)))) := by
  have hb := choose_add_id p M (p * M)
  rw [Nat.mul_div_cancel_left M hp.pos, filter_succ] at hb
  have hb4 := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) hb
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_add] at hb4
  have hz4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := pow_self_zero p 4
  simp only [Nat.choose_self, one_mul, mul_one]
  set S := (range (p * M)).filter (fun i => ¬ p ∣ i) with hS
  set F := ∏ i ∈ S, (i : ZMod (p ^ 4)) with hF
  set R := ∏ i ∈ S, ((p : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) + (i : ZMod (p ^ 4))) with hRd
  have hFu : IsUnit F := isUnit_F p 4 (p * M) hp
  have hR2 := sq_prod p hp h5 ν hν M (M : ZMod (p ^ 4))
  have hcg := core_gen p 3 2 1 M hp h5 ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M : ℤ) * (M + M), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (M : ZMod (p ^ 4)) *
      (M : ZMod (p ^ 4)) * ((M : ZMod (p ^ 4)) + (M : ZMod (p ^ 4)))) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 4)) ^ 3 * (c : ZMod (p ^ 4))) * hRc -
      (p : ZMod (p ^ 4)) ^ 2 * (c : ZMod (p ^ 4)) ^ 2 * hz4
  apply hFu.mul_left_cancel
  push_cast
  linear_combination 2 * hb4 + (((M + M).choose M : ℕ) : ZMod (p ^ 4)) * h2R


theorem a_sum_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (N : ℕ) (hN : 0 < N) :
    2 * ∑ k ∈ range (N + 1), (((Classical.choose ub_ex) (p * N) (p * k) : ℕ) : ZMod (p ^ 4)) =
      ∑ k ∈ range (N + 1), (((Classical.choose ub_ex) N k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) *
          (3 * (N : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with h | h
  · simpa only [ub_def] using a_term_b p hp h5 ν hν N k hN h
  · subst h
    simpa only [ub_def] using a_top_b p hp h5 ν hν k hN

theorem b_z2p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((p * N : ℕ) : ZMod (p ^ 2)) + ((j : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 2)) *
        ((((j : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
      (∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2))) *
        ((Classical.choose hinvsq_ex) (p ^ 2) p - (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) * (Classical.choose CC_ex) (p ^ 2) p) := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have h3 := p_inv3 p hp h5 1
  rw [mul_one] at h3
  rw [filter_succ, sum_filter, sum_mul_blocks _ p N, sum_mul, Nat.cast_mul p N]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) + ((p * q + l : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p ^ 2)) *
        ((((p * q + l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
      (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2)) *
        ((((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 - (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) *
          ((((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 * (Classical.choose hh_ex) (p ^ 2) p l) +
          (2 * (N : ZMod (p ^ 2)) - 2 * (q : ZMod (p ^ 2))) * ((p : ZMod (p ^ 2)) * (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3)) := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp : l < p := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 2 l hp hnd
    have hd : (p * q + l - 1) / p = q := by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have hx : p * q + l - 1 + 1 = p * q + l := by omega
    have hc : ((p * q + l : ℕ) : ZMod (p ^ 2)) = ((l : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * q := by
      push_cast; ring
    have hs := hh_shift p hp h5 q l
    rw [k_cong p hp N hN (p * q + l - 1), hd, hx, hc,
      inv_add_nil _ _ hu (by rw [mul_pow, hz, zero_mul])]
    set H := (Classical.choose hh_ex) (p ^ 2) p (p * q + l)
    set H0 := (Classical.choose hh_ex) (p ^ 2) p l
    set K := (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2))
    set v := (((l : ℕ) : ZMod (p ^ 2)))⁻¹
    set L := ((l : ℕ) : ZMod (p ^ 2))
    set P := (p : ZMod (p ^ 2))
    set n := (N : ZMod (p ^ 2))
    set Q := (q : ZMod (p ^ 2))
    linear_combination
      (-n * (P * n + (L + P * Q)) * K * (v ^ 3 - 3 * P * Q * v ^ 4)) * hs +
      (K * (1 - P * n * H0) * (v ^ 2 - 3 * P * Q * v ^ 3)) * hu +
      ((P * n + (L + P * Q)) * K * (1 - P * n * H) * (3 * Q ^ 2 * v ^ 5 - P * Q ^ 3 * v ^ 6) +
        K * ((1 - P * n * H0) * (-3 * n * Q - 3 * Q ^ 2) * v ^ 4 - n ^ 2 * H0 * v ^ 3 +
          2 * n * Q * H0 * v ^ 3)) * hz
  rw [sum_congr rfl key, ← mul_sum]
  congr 1
  simp only [hinvsq_def, CC_def]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linear_combination (2 * (N : ZMod (p ^ 2)) - 2 * (q : ZMod (p ^ 2))) * h3


theorem t_id_b (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * N.choose j * (N + j).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) + j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have d := Nat.add_one_mul_choose_eq (N + (j - 1)) (j - 1)
  rw [show N + (j - 1) + 1 = N + j by omega, show j - 1 + 1 = j by omega] at d
  have d' : ((N : ℤ) + j) * (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) = (((N + j).choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast d
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  set C := ((N.choose j : ℕ) : ℤ)
  set D := (((N + j).choose j : ℕ) : ℤ)
  linear_combination (-(C * j) * (D * j) - (N * A) * (D * j)) * a' + (-(N * A) * (N * A)) * d'

theorem t_lucas_b (p : ℕ) [Fact p.Prime] (m s a l : ℕ) (hs : 1 ≤ s) (hsp : s < p) (hl : l < p) :
    (((Classical.choose ub_ex) (p * m + s) (p * a + l) : ℕ) : ZMod p) =
      ((m.choose a * m.choose a * (m + a).choose a : ℕ) : ZMod p) * (((Classical.choose ub_ex) s l : ℕ) : ZMod p) := by
  simp only [ub_def]
  rw [show p * m + s + (p * a + l) = p * (m + a) + (s + l) by ring]
  push_cast
  rw [lucas2 p m a s l hl (by omega), lucas2 p (m + a) a (s + l) l hl (by omega)]
  ring

theorem b_sum_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j), (((Classical.choose ub_ex) (p * N) j : ℕ) : ZMod (p ^ 4)) =
      (p : ZMod (p ^ 4)) ^ 3 * (N : ZMod (p ^ 4)) ^ 2 *
        (∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 4))) *
        (ν - (N : ZMod (p ^ 4)) * (Classical.choose CC_ex) (p ^ 4) p) := by
  have term : ∀ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose ub_ex) (p * N) j : ℕ) : ZMod (p ^ 4)) = ((p * N : ℕ) : ZMod (p ^ 4)) ^ 2 *
        ((((p * N : ℕ) : ZMod (p ^ 4)) + ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 4)) *
          ((((j : ℕ) : ZMod (p ^ 4)))⁻¹) ^ 3) := by
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu := unit_nat p 4 j hp hnd
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 4))) (t_id_b (p * N) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast] at h
    simp only [ub_def]
    set T := ((((p * N).choose j * (p * N).choose j * (p * N + j).choose j : ℕ)) : ZMod (p ^ 4))
    set J := ((j : ℕ) : ZMod (p ^ 4))
    linear_combination (J⁻¹) ^ 3 * h - T * (J ^ 2 * (J⁻¹) ^ 2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term, ← mul_sum]
  set X := ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * N : ℕ) : ZMod (p ^ 4)) + ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1)) ^ 2 * (p * N + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 4)) *
          ((((j : ℕ) : ZMod (p ^ 4)))⁻¹) ^ 3) with hX
  set e := ∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 4)) with he
  have hmap : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2))
        (e * ((Classical.choose hinvsq_ex) (p ^ 4) p - (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) * (Classical.choose CC_ex) (p ^ 4) p)) := by
    rw [hX, he, map_mul, map_sub, map_mul, map_mul, map_natCast, map_natCast,
      h2_map p hp 4 2 (by norm_num), CC_map p hp 4 2 (by norm_num), map_sum, map_sum]
    simp only [map_natCast]
    rw [← b_z2p p hp h5 N hN]
    apply sum_congr rfl
    intro j hj
    rw [map_mul, map_mul, map_add, map_natCast, map_natCast, map_natCast, map_pow,
      cast_inv p 4 2 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl := lift p 4 2 hp (by norm_num) X _ hmap
  rw [show (4 : ℕ) - 2 = 2 from rfl] at hl
  have hpn : ((p * N : ℕ) : ZMod (p ^ 4)) = (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) := by push_cast; ring
  linear_combination (((p * N : ℕ) : ZMod (p ^ 4)) + (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4))) * X * hpn +
    (N : ZMod (p ^ 4)) ^ 2 * hl + (N : ZMod (p ^ 4)) ^ 2 * (p : ZMod (p ^ 4)) ^ 2 * e * hν

theorem sum_t_lucas_b (p : ℕ) [hp : Fact p.Prime] (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p)
    (w : ℕ → ZMod p) (hw : ∀ a l, w (p * a + l) = w l) :
    ∑ k ∈ range (p * m + s + 1), (((Classical.choose ub_ex) (p * m + s) k : ℕ) : ZMod p) * w k =
      (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod p) *
        ∑ k ∈ range (s + 1), (((Classical.choose ub_ex) s k : ℕ) : ZMod p) * w k := by
  have e1 : ∑ k ∈ range (p * m + s + 1), (((Classical.choose ub_ex) (p * m + s) k : ℕ) : ZMod p) * w k =
      ∑ k ∈ range (p * (m + 1)), (((Classical.choose ub_ex) (p * m + s) k : ℕ) : ZMod p) * w k := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; rw [mul_add]; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [ub_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : p * m + s < x)]
      simp
  have e2 : ∑ l ∈ range p, (((Classical.choose ub_ex) s l : ℕ) : ZMod p) * w l =
      ∑ k ∈ range (s + 1), (((Classical.choose ub_ex) s k : ℕ) : ZMod p) * w k := by
    symm
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp only [ub_def]
      rw [Nat.choose_eq_zero_of_lt (by omega : s < x)]
      simp
  rw [e1, sum_mul_blocks _ p (m + 1), bb_cast, ← e2, sum_mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l hl
  rw [t_lucas_b p m s a l hs hsp (mem_range.mp hl), hw]
  ring


theorem XAb_ex : ∃ f : ∀ (q n : ℕ), ZMod q, ∀ (q n : ℕ), f q n = ∑ k ∈ range (n + 1), (((Classical.choose ub_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)) :=
  ⟨fun (q n : ℕ) => ∑ k ∈ range (n + 1), (((Classical.choose ub_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)), fun _ _ => rfl⟩

theorem XAb_def : ∀ (q n : ℕ), (Classical.choose XAb_ex) q n = ∑ k ∈ range (n + 1), (((Classical.choose ub_ex) n k : ℕ) : ZMod q) * ((k : ZMod q) * (n : ZMod q) * (3 * (n : ZMod q) - k)) :=
  Classical.choose_spec XAb_ex

theorem Phib_ex : ∃ f : ∀ (q p n : ℕ) (ν : ZMod q), ZMod q, ∀ (q p n : ℕ) (ν : ZMod q), f q p n ν = -ν * (Classical.choose XAb_ex) q n + 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n - 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n :=
  ⟨fun (q p n : ℕ) (ν : ZMod q) => -ν * (Classical.choose XAb_ex) q n + 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n - 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n, fun _ _ _ _ => rfl⟩

theorem Phib_def : ∀ (q p n : ℕ) (ν : ZMod q), (Classical.choose Phib_ex) q p n ν = -ν * (Classical.choose XAb_ex) q n + 2 * ν * (n : ZMod q) ^ 2 * (Classical.choose ee_ex) q n - 2 * (Classical.choose CC_ex) q p * (n : ZMod q) ^ 3 * (Classical.choose ee_ex) q n :=
  Classical.choose_spec Phib_ex

theorem phi_eq_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) (hn : 0 < n) :
    2 * ((((Classical.choose OMA.SisterRank1.bb_ex) (p * n) : ℤ) : ZMod (p ^ 4)) - (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 4))) =
      (p : ZMod (p ^ 4)) ^ 3 * (Classical.choose Phib_ex) (p ^ 4) p n ν := by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4)))
    (OMA.SisterSeed.split_sum p n hp.pos (fun j => (((Classical.choose ub_ex) (p * n) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast] at hc
  rw [ub_cast, ub_cast, hc, b_sum_b p hp h5 ν hν n hn]
  have hA := a_sum_b p hp h5 ν hν n hn
  have hA' : ∑ k ∈ range (n + 1), (((Classical.choose ub_ex) n k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (n : ZMod (p ^ 4)) *
          (3 * (n : ZMod (p ^ 4)) - (k : ZMod (p ^ 4)))) =
      2 * ∑ k ∈ range (n + 1), (((Classical.choose ub_ex) n k : ℕ) : ZMod (p ^ 4)) -
        (p : ZMod (p ^ 4)) ^ 3 * ν * (Classical.choose XAb_ex) (p ^ 4) n := by
    simp only [XAb_def]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [Phib_def, ee_def]
  linear_combination hA.trans hA'

theorem phi_lucas_b (p : ℕ) (hp : p.Prime) (ν : ZMod (p ^ 4)) (h : p ∣ p ^ 4) (m s : ℕ)
    (hs : 1 ≤ s) (hsp : s < p) :
    ZMod.castHom h (ZMod p) ((Classical.choose Phib_ex) (p ^ 4) p (p * m + s) ν) =
      (((Classical.choose bb_ex) m : ℤ) : ZMod p) * ZMod.castHom h (ZMod p) ((Classical.choose Phib_ex) (p ^ 4) p s ν) := by
  have := Fact.mk hp
  have hX : ∑ k ∈ range (p * m + s + 1), (((Classical.choose ub_ex) (p * m + s) k : ℕ) : ZMod p) *
        ((k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) =
      (((Classical.choose bb_ex) m : ℤ) : ZMod p) * ∑ k ∈ range (s + 1), (((Classical.choose ub_ex) s k : ℕ) : ZMod p) *
        ((k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) :=
    sum_t_lucas_b p m s hs hsp (fun k => (k : ZMod p) * (s : ZMod p) * (3 * (s : ZMod p) - k)) (by
      intro a l
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add])
  have hns : ((p * m + s : ℕ) : ZMod p) = (s : ZMod p) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simp only [Phib_def, XAb_def, ee_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_sum, map_natCast, map_ofNat]
  rw [hns, hX, sum_k_lucas p m s hs hsp]
  ring

theorem kappa_lucas_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 4 ∣ (Classical.choose OMA.SisterRank1.bb_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.bb_ex) (p * m + s) - (Classical.choose bb_ex) m * ((Classical.choose OMA.SisterRank1.bb_ex) (p * s) - (Classical.choose OMA.SisterRank1.bb_ex) s) := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show (p : ℤ) ^ 4 = ((p ^ 4 : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  obtain ⟨ν, hν⟩ := exists_nu p hp h5
  have h : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
  have e1 := phi_eq_b p hp h5 ν hν (p * m + s) (by omega)
  have e2 := phi_eq_b p hp h5 ν hν s (by omega)
  have hl := lift1 p 4 hp (by norm_num) h ((Classical.choose Phib_ex) (p ^ 4) p (p * m + s) ν)
    ((((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 4)) * (Classical.choose Phib_ex) (p ^ 4) p s ν) (by
      rw [phi_lucas_b p hp ν h m s hs hsp, map_mul, map_intCast])
  rw [show (4 : ℕ) - 1 = 3 from rfl] at hl
  have h2u : IsUnit (2 : ZMod (p ^ 4)) := by
    have hc : Nat.Coprime 2 (p ^ 4) :=
      Nat.Coprime.pow_right 4 ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 4)).mpr hc
    simpa using this
  apply h2u.mul_right_eq_zero.mp
  linear_combination e1 - (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 4)) * e2 + hl

end OMA.SisterKappaB

namespace OMA.R_oeis_a362729_R1_H3_R1_H3_R1

open Finset OMA.SisterRank1 OMA.SisterH3d

/-- The residue sum (the parent's H2, restated). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) *
      ((s : ZMod p) ^ 2)⁻¹) = 0

/-- The mod p^2 core: with b the Apery numbers A005258, Q = Sum_(k<p) b(k) b(p-1-k), and
kappa(t) = (c(pt-1) - c(t-1))/p^3, the combination Q * S + 3 p * C vanishes mod p^2. -/
def H2 : Prop :=
  ∀ b : ℕ → ℤ, (∀ n, b n = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ κ : ℕ → ℤ,
    (∀ t, 1 ≤ t → t < p → (OMA.S_oeis_a362729.c (p * t - 1) : ℤ) - (OMA.S_oeis_a362729.c (t - 1) : ℤ) = (p : ℤ) ^ 3 * κ t) →
    ((∑ k ∈ Finset.range p, b k * b (p - 1 - k) : ℤ) : ZMod (p ^ 2)) *
      ∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - s - 1) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (OMA.S_oeis_a362729.c (s - 1) : ℤ) - (OMA.S_oeis_a362729.c (p + s - 1) : ℤ) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * ((OMA.S_oeis_a362729.c (s - 1) : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ +
    3 * (p : ZMod (p ^ 2)) * ∑ t ∈ Finset.Ico 1 p, 2 * (((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) *
        ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) * ((κ t : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹) = 0

/-- The parent statement H3 at the levels r ≥ 3. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 3 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) - if p ^ r ∣ i then
        (if (i / p ^ r) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p ^ r - 1) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0) else 0) ^ 2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) - if p ^ (r - 1) ∣ i then
        (if (i / p ^ (r - 1)) % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i / p ^ (r - 1) - 1) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0) else 0) ^ 2) =
      (p : ℚ) ^ (3 * r) * u / v

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362729_R1_H3_R1.H3 := by
  intro h1 h2 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h4
  unfold OMA.R_oeis_a362729_R1_H3_R1.H3
  intro p hp hp7 r j hr hj
  rcases Nat.lt_or_ge r 3 with h | h
  · obtain rfl : r = 2 := by omega
    have : Fact p.Prime := ⟨hp⟩
    have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hK3 := fun m s hs hsp => OMA.SisterKappaB.kappa_lucas_b p hp (by omega) m s hs hsp
    have hres := h1 p hp hp7
    have hseed := A729D.seed_of_H1 (fun q hq hq3 m s hm hs => OMA.Seed729.seed_full q hq hq3 m s hm hs) p hp hp7
    have hsd : ∀ k, ¬ p ∣ k → (p : ℤ) ^ 3 ∣ (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k := by
      intro k hk
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
      have := hseed k 1 hk0 one_pos
      rw [aa_def, aa_def, mul_comm p k]
      simpa using this
    have hcoreF : ∀ κ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose aa_ex) (p * k) - (Classical.choose aa_ex) k = (p : ℤ) ^ 3 * κ k) →
        (((∑ k ∈ range p, (Classical.choose bb_ex) k * (Classical.choose bb_ex) (p - 1 - k) : ℤ)) : ZMod (p ^ 2)) * (∑ s ∈ Ico 1 p, (((Classical.choose aa_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose aa_ex) s - (Classical.choose aa_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) +
        3 * (p : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
      intro κ hκ
      have e := h2 (Classical.choose bb_ex) bb_def p hp hp7 κ (by
        intro t ht1 ht2
        have := hκ t (Nat.not_dvd_of_pos_of_lt ht1 ht2)
        rwa [aa_def, aa_def] at this)
      have hS : (∑ s ∈ Ico 1 p, (((Classical.choose aa_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose aa_ex) s - (Classical.choose aa_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose aa_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) = ∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - s - 1) : ℤ) : ZMod (p ^ 2)) *
          (((6 * (OMA.S_oeis_a362729.c (s - 1) : ℤ) - (OMA.S_oeis_a362729.c (p + s - 1) : ℤ) : ℤ) : ZMod (p ^ 2)) +
            3 * (p : ZMod (p ^ 2)) * ((OMA.S_oeis_a362729.c (s - 1) : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ := by
        apply sum_congr rfl
        intro s hs
        rw [aa_def, aa_def, aa_def]
      have hC : ∑ s ∈ range (p - 1), 2 * ((((Classical.choose aa_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹) *
          ((κ (s + 1) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = ∑ t ∈ Finset.Ico 1 p, 2 * (((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) *
          ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) * ((κ t : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹) := by
        rw [sum_Ico_eq_sum_range]
        apply sum_congr rfl
        intro s hs
        have hs' := mem_range.mp hs
        rw [aa_def, show p - (1 + s) = p - 1 - s by omega, show 1 + s = s + 1 by omega]
      rw [hS, hC]
      exact e
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ i, g i = if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℤ) else 0 :=
      ⟨_, fun _ => rfl⟩
    have hgq : ∀ i : ℕ, (g i : ℚ) / (i : ℚ) =
        if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0 := by
      intro i
      rw [hg i]
      split_ifs <;> push_cast <;> simp
    have hgc : ∀ i, g i = (1 - (-1 : ℤ) ^ i) * (Classical.choose aa_ex) i := by
      intro i
      rw [hg i, aa_def]
      split_ifs with hi
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hi)]
        ring
      · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
        ring
    have hsc : ∀ m s : ℕ, 0 < m → 0 < s →
        (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ) := by
      intro m s hm hs
      have hpar : (m * p ^ s) % 2 = (m * p ^ (s - 1)) % 2 := by
        have e : m * p ^ s = m * p ^ (s - 1) * p := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
        rw [e, Nat.mul_mod, hpo, mul_one, Nat.mod_mod]
      rw [hg, hg, hpar]
      split_ifs
      · rw [← mul_sub]
        exact dvd_mul_of_dvd_right (hseed m s hm hs) _
      · simp
    have key := OMA.SisterH3d.level2G (p := p) g hp7
      (fun q => PowerSeries.mk fun i : ℕ => (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
        if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
      (fun q i => PowerSeries.coeff_mk _ _)
      (PowerSeries.mk fun i : ℕ => if p ∣ i then (g i : ℚ) / (i : ℚ) -
        (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
      (fun i => PowerSeries.coeff_mk _ _)
      hsc j hj (fun κg hκg => OMA.SisterH3d.hL729 p j hp hp7 hj g hgc hK3 hres hcoreF hsd κg hκg)
    simpa only [hgq] using key
  · exact h4 p hp hp7 r j h hj

end OMA.R_oeis_a362729_R1_H3_R1_H3_R1
