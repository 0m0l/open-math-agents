import OMAReductions.R_oeis_a383578_R1

/-!
# A reflected product for Wilson quotients
Pair the reflected odd factors and even factors modulo p^3. The error
term vanishes under signed doubling of the first half of the residue
system. This gives Morley's congruence and an exact half-length test
for the Wilson residue. H1 is a Fermat quotient problem. H2 and H3
exclude the two lifts at odd half-lengths.

See OEIS A383578 and A007540 for the underlying problem.
The smooth-part argument uses the singleton observation of the sibling
finite proof, rewritten here as an equivalence.
Source: https://github.com/lefttosolve2/open-math-agents/blob/cb02f5fb46dc1799a1afac6f54209eb081f33004/proofs/oeis-a383578.R1.H1.lean

Credit: @connoranderson
-/

open Finset Nat OMA.S_oeis_a383578
open scoped Nat
namespace OMA.R_oeis_a383578_R1_H2_R1

lemma peel {R : Type*} [CommRing R] (f : ℕ → R) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, f i * f j = 0) :
    (∏ i ∈ s, (1 - f i)) = 1 - ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hz : f a * ∑ i ∈ s, f i = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun i hi => h a (mem_insert_self _ _) i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha,
      ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    linear_combination hz

/-- Doubling with a sign folds the nonzero residues back onto the first half. -/
lemma fold_range {p m : ℕ} (hm : p = 2*m+1) :
    (Icc 1 m).image (fun i => min (2*i) (p-2*i)) = Icc 1 m ∧
    Set.InjOn (fun i => min (2*i) (p-2*i)) ↑(Icc 1 m) := by
  have hi : Set.InjOn (fun i => min (2*i) (p-2*i)) ↑(Icc 1 m) := by
    intro i hi j hj h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    obtain ⟨h3,h4⟩ := mem_Icc.mp hj
    dsimp only at h
    omega
  refine ⟨?_,hi⟩
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [mem_Icc]
    omega
  · rw [Finset.card_image_of_injOn hi]

lemma unit_small {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hl : i < p) :
    IsUnit (i : ZMod (p^3)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hi hl)).symm.pow_right 3)

lemma scaled_sq {p : ℕ} (x : ZMod (p^3)) :
    (p : ZMod (p^3))^2 * ((p : ZMod (p^3)) - x)^2 = (p : ZMod (p^3))^2 * x^2 := by
  have hz : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination ((p : ZMod (p^3)) - 2*x) * hz

set_option maxHeartbeats 900000 in
lemma vanishing {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    (∑ i ∈ Icc 1 m, (p : ZMod (p^3))^2 * (i : ZMod (p^3))⁻¹^2) = 0 := by
  let S := Icc 1 m
  let g := fun i : ℕ => min (2*i) (p-2*i)
  let a := fun i : ℕ => (p : ZMod (p^3))^2 * (i : ZMod (p^3))⁻¹^2
  have U (i : ℕ) (hi : i ∈ S) : IsUnit (i : ZMod (p^3)) := by
    have hh := mem_Icc.mp hi
    exact unit_small hp hh.1 (by omega)
  have e (i : ℕ) (hi : i ∈ S) : 4 * a (g i) = a i := by
    have h := mem_Icc.mp hi
    have hg : g i ∈ S := by
      unfold S g
      rw [mem_Icc]
      omega
    have hg2 : (p : ZMod (p^3))^2 * (g i : ZMod (p^3))^2 =
        (p : ZMod (p^3))^2 * (2 * (i : ZMod (p^3)))^2 := by
      unfold g
      rcases le_total (2*i) (p-2*i) with h'|h'
      · rw [min_eq_left h', Nat.cast_mul, Nat.cast_ofNat]
      · rw [min_eq_right h', Nat.cast_sub (by omega : 2*i ≤ p), Nat.cast_mul,
          Nat.cast_ofNat, scaled_sq]
    have ei := ZMod.mul_inv_of_unit _ (U i hi)
    have eg := ZMod.mul_inv_of_unit _ (U (g i) hg)
    dsimp only [a]
    calc
      _ = (p : ZMod (p^3))^2 * (2 * (i : ZMod (p^3)))^2 *
          (g i : ZMod (p^3))⁻¹^2 * (i : ZMod (p^3))⁻¹^2 := by
        linear_combination -4 * (p : ZMod (p^3))^2 * (g i : ZMod (p^3))⁻¹^2 *
          ((i : ZMod (p^3)) * (i : ZMod (p^3))⁻¹ + 1) * ei
      _ = _ := by
        rw [← hg2]
        linear_combination (p : ZMod (p^3))^2 * (i : ZMod (p^3))⁻¹^2 *
          ((g i : ZMod (p^3)) * (g i : ZMod (p^3))⁻¹ + 1) * eg
  have hk : ∑ i ∈ S, a (g i) = ∑ i ∈ S, a i := by
    rw [← sum_image (f := a) (g := g) (fold_range hm).2, show S.image g = S from (fold_range hm).1]
  have he : 4 * (∑ i ∈ S, a i) = ∑ i ∈ S, a i := by
    conv_lhs => rw [← hk, mul_sum]
    exact sum_congr rfl e
  have hu : IsUnit (3 : ZMod (p^3)) := by
    simpa using unit_small hp (by decide : 0 < 3) hl
  change ∑ i ∈ S, a i = 0
  apply hu.mul_left_cancel
  linear_combination he

/- Pairing the odd factors with their even complements. -/
set_option maxHeartbeats 900000 in
lemma odd_block {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    (∏ i ∈ Icc 1 m, ((p : ZMod (p^3)) - 2 * i))^2 =
      ∏ i ∈ Icc 1 m, ((-4 : ZMod (p^3)) * i * ((p : ZMod (p^3)) - (i : ZMod (p^3)))) := by
  let a := fun i : ℕ => (2 : ZMod (p^3))⁻¹^2 *
      ((p : ZMod (p^3))^2 * (i : ZMod (p^3))⁻¹^2)
  have hz : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hsum : (∑ i ∈ Icc 1 m, a i) = 0 := by
    dsimp only [a]
    rw [← mul_sum, vanishing hp hl hm, mul_zero]
  have hprod : (∏ i ∈ Icc 1 m, (1 - a i)) = 1 := by
    rw [peel, hsum, sub_zero]
    intro i _ j _
    dsimp only [a]
    linear_combination (2 : ZMod (p^3))⁻¹^4 * (i : ZMod (p^3))⁻¹^2 *
      (j : ZMod (p^3))⁻¹^2 * p * hz
  have htwo : (2 : ZMod (p^3)) * (2 : ZMod (p^3))⁻¹ = 1 := by
    apply ZMod.mul_inv_of_unit
    simpa using unit_small hp (by decide : 0 < 2) (by omega)
  rw [← prod_pow]
  conv_lhs => rw [← mul_one (∏ i ∈ Icc 1 m, ((p : ZMod (p^3)) - 2 * i)^2), ← hprod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  have hei := ZMod.mul_inv_of_unit _ (unit_small hp hi1 (by omega : i < p))
  have he : ((p : ZMod (p^3)) - 2 * i)^2 * a i = (p : ZMod (p^3))^2 := by
    calc
      _ = (p : ZMod (p^3))^2 * ((p : ZMod (p^3)) - 2 * (i : ZMod (p^3)))^2 *
          ((2 : ZMod (p^3))⁻¹^2 * (i : ZMod (p^3))⁻¹^2) := by dsimp only [a]; ring
      _ = (p : ZMod (p^3))^2 * ((2 : ZMod (p^3)) * (2 : ZMod (p^3))⁻¹)^2 *
          ((i : ZMod (p^3)) * (i : ZMod (p^3))⁻¹)^2 := by rw [scaled_sq]; ring
      _ = _ := by rw [hei, htwo]; ring
  rw [mul_sub, he]
  ring

lemma odd_factorial (m : ℕ) :
    (2*m)! = 2^m * m ! * ∏ i ∈ range m, (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, factorial_succ, factorial_succ (2*m),
      ih, prod_range_succ, factorial_succ, pow_succ]
    ring

lemma reflect_odd {p m : ℕ} (hm : p = 2*m+1) :
    (p-1)! = 2^m * m ! * ∏ i ∈ Icc 1 m, (p-2*i) := by
  rw [show p-1 = 2*m by omega, odd_factorial, ← prod_range_reflect (fun i => 2*i+1),
    show Icc 1 m = Ico 1 (m+1) by ext; simp, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  omega

lemma paired_factorial {p m : ℕ} (hm : p = 2*m+1) :
    (∏ i ∈ Icc 1 m, i * (p-i)) = (p-1)! := by
  have h := Nat.factorial_mul_descFactorial (n := p-1) (k := m) (by omega)
  rw [show p-1-m = m by omega, descFactorial_eq_prod_range,
    ← prod_range_add_one_eq_factorial, ← prod_mul_distrib] at h
  rw [← h, show Icc 1 m = Ico 1 (m+1) by ext; simp, prod_Ico_eq_prod_range,
    Nat.add_sub_cancel]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1, Nat.sub_sub, Nat.add_comm 1]

set_option maxHeartbeats 900000 in
lemma half_cube {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    ((p-1)! : ZMod (p^3)) = (-1 : ZMod (p^3))^m * (2^(p-1) * (m ! : ZMod (p^3)))^2 := by
  have odd : ((p-1)! : ZMod (p^3)) = 2^m * (m ! : ZMod (p^3)) *
      ∏ i ∈ Icc 1 m, ((p : ZMod (p^3)) - 2 * i) := by
    rw [reflect_odd hm, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [Nat.cast_sub (by omega : 2*i ≤ p), Nat.cast_mul, Nat.cast_ofNat]
  have even : (∏ i ∈ Icc 1 m, ((-4 : ZMod (p^3)) * i * ((p : ZMod (p^3)) - (i : ZMod (p^3))))) =
      (-4 : ZMod (p^3))^m * ((p-1)! : ZMod (p^3)) := by
    rw [← paired_factorial hm, Nat.cast_prod]
    calc
      _ = ∏ i ∈ Icc 1 m, (-4 : ZMod (p^3)) * (↑(i * (p-i)) : ZMod (p^3)) := by
        refine prod_congr rfl fun i hi => ?_
        have := mem_Icc.mp hi
        rw [Nat.cast_mul, Nat.cast_sub (by omega : i ≤ p)]
        ring
      _ = _ := by rw [prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_sub_cancel]
  have hu : IsUnit ((p-1)! : ZMod (p^3)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_factorial_of_lt (by omega : p-1 < p)).symm.pow_right 3)
  apply hu.mul_right_cancel
  rw [← pow_two, odd]
  conv_rhs => rw [← odd]
  rw [mul_pow, odd_block hp hl hm, even]
  have hpow : (-4 : ZMod (p^3))^m = (-1 : ZMod (p^3))^m * (2^m)^2 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, ← mul_pow]
    norm_num
  rw [hpow, show p-1 = 2*m by omega, Nat.mul_comm 2 m, pow_mul]
  ring

/-- Morley's central binomial congruence follows by cancelling two half factorials. -/
lemma morley {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    ((p-1).choose m : ZMod (p^3)) = (-1 : ZMod (p^3))^m * 4^(p-1) := by
  have hu : IsUnit (m ! : ZMod (p^3)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_factorial_of_lt (by omega : m < p)).symm.pow_right 3)
  have he := Nat.choose_mul_factorial_mul_factorial (n := p-1) (k := m) (by omega)
  rw [show p-1-m = m by omega] at he
  apply hu.mul_right_cancel
  apply hu.mul_right_cancel
  rw [← Nat.cast_mul, ← Nat.cast_mul, he, half_cube hp hl hm, mul_pow,
    ← pow_mul, Nat.mul_comm (p-1) 2, pow_mul]
  ring

lemma half_square {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    ((p-1)! : ZMod (p^2)) = (-1 : ZMod (p^2))^m * (2^(p-1) * (m ! : ZMod (p^2)))^2 := by
  let π := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p^2))
  have h := congrArg π (half_cube hp hl hm)
  simpa only [map_natCast, map_mul, map_pow, map_neg, map_one, map_ofNat] using h

lemma root_cases {p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (x : ZMod (p^2)) (h : x^2 = 1) : x = 1 ∨ x = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hu (z : ZMod (p^2)) (hz : π z ≠ 0) : IsUnit z := by
    have he : ¬ p ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← map_natCast π, ZMod.natCast_zmod_val]
      exact hz
    have hunit := (ZMod.isUnit_iff_coprime z.val (p^2)).mpr
      (((hp.coprime_iff_not_dvd).mpr he).symm.pow_right 2)
    rwa [ZMod.natCast_zmod_val] at hunit
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    rw [← ZMod.natCast_eq_zero_iff] at hnd
    simpa using hnd
  have hmul : (x-1)*(x+1) = 0 := by linear_combination h
  by_cases hm : π (x-1) = 0
  · have hh : π (x+1) ≠ 0 := by
      rw [map_sub, map_one] at hm
      rw [map_add, map_one, sub_eq_zero.mp hm, one_add_one_eq_two]
      exact h₂
    left
    apply sub_eq_zero.mp
    apply (hu _ hh).mul_right_cancel
    rwa [zero_mul]
  · right
    apply eq_neg_of_add_eq_zero_left
    apply (hu _ hm).mul_left_cancel
    rwa [mul_zero]

lemma tail_start : Nat.count Nat.Prime 1224 ≤ 200 := by
  let s := (range 1224).filter fun i =>
    if i ≤ 35 then Nat.Prime i else i.Coprime (35 !)
  have hs : s.card = 200 := by
    unfold s
    decide +kernel
  rw [Nat.count_eq_card_filter_range, ← hs]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h, hp⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h, ?_⟩
  split
  · exact hp
  · exact hp.coprime_factorial_of_lt (by omega)

lemma wilson {p : ℕ} (hp : p.Prime) : p ∣ (p-1)! + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
    (Nat.prime_iff_fac_equiv_neg_one hp.one_lt.ne').mp hp, neg_add_cancel]

lemma smooth_exact {p : ℕ} (hp : p.Prime) :
    smooth p ((p-1)! + 1) = p ↔ ¬ p^2 ∣ (p-1)! + 1 := by
  let k := (p-1)! + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  have hw : p ∣ k := wilson hp
  have hall : k.primeFactors.filter (· ≤ p) = {p} := by
    ext q
    simp only [mem_filter, Nat.mem_primeFactors, mem_singleton]
    constructor
    · rintro ⟨⟨hq, hqk, _⟩, hqp⟩
      by_contra hne
      have hd := Nat.dvd_factorial hq.pos (by omega : q ≤ p-1)
      exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hd).mp hqk))
    · rintro rfl
      exact ⟨⟨hp,hw,hk⟩,le_rfl⟩
  change smooth p k = p ↔ ¬ p^2 ∣ k
  rw [smooth, hall, prod_singleton, hp.pow_dvd_iff_le_factorization hk]
  have he : 1 ≤ k.factorization p := (hp.pow_dvd_iff_le_factorization hk).mp (by simpa using hw)
  have hiff : p ^ k.factorization p = p ↔ k.factorization p = 1 := by
    simpa using (Nat.pow_right_inj (m := k.factorization p) (n := 1) hp.one_lt)
  rw [hiff]
  omega

lemma lift_power {p : ℕ} (hp : p.Prime) {x : ZMod (p^2)}
    (hx : ∃ b, x - 1 = (p : ZMod (p^2)) * b) :
    x^(p-1) = 2 - x := by
  obtain ⟨b,hb⟩ := hx
  have hz : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := peel (fun _ : ℕ => 1-x) (range (p-1)) (by
    intro _ _ _ _
    rw [show 1 - x = -((p : ZMod (p^2)) * b) by linear_combination -hb]
    linear_combination b^2 * hz)
  rw [prod_const, card_range, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hp.one_le,
    Nat.cast_one, sub_sub_cancel] at h
  rw [h]
  linear_combination (p : ZMod (p^2)) * hb + b * hz

lemma corrected_square {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    (((p-1)! : ZMod (p^2)))^(p-1) = (((m ! / 2 : ℕ) : ZMod (p^2))^(p-1))^2 := by
  have two : (2 : ZMod (p^2))^(p*(p-1)) = 1 := by
    have hcop := ((hp.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm.pow_right 2
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1 = 1 by rfl, pow_one,
      ← ZMod.natCast_eq_natCast_iff] at h
    push_cast at h
    exact h
  have fact : (m ! : ZMod (p^2)) = 2 * ((m ! / 2 : ℕ) : ZMod (p^2)) := by
    have h := Nat.mul_div_cancel' (Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ m by omega))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod (p^2)) h.symm
  have hsg : ((-1 : ZMod (p^2))^m)^(p-1) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show p-1 = 2*m by omega, pow_mul]
    norm_num
  rw [half_square hp hl hm, fact, mul_pow, hsg, one_mul, ← pow_mul, Nat.mul_comm 2 (p-1),
    pow_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le,
    mul_pow, ← pow_mul, two, one_mul]

/-- The Wilson residue is twice the Fermat residue of the product from 3 to m. -/
lemma half_lerch {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    ((p-1)! : ZMod (p^2)) + 1 = 2 * ((((m ! / 2 : ℕ) : ZMod (p^2)))^(p-1) - 1) := by
  have hw := wilson hp
  obtain ⟨b,hb⟩ := hw
  have hb' : ((p-1)! : ZMod (p^2)) + 1 = (p : ZMod (p^2)) * b := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p^2)) hb
  have h := lift_power hp (x := -((p-1)! : ZMod (p^2)))
    ⟨-(b : ZMod (p^2)),by linear_combination -hb'⟩
  rw [show p-1 = 2*m by omega, Even.neg_pow (even_two_mul m),
    show 2*m = p-1 by omega, corrected_square hp hl hm] at h
  have hcop : (m ! / 2).Coprime p :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd
      (Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ m by omega)))
      (hp.coprime_factorial_of_lt (by omega)).symm
  have he := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hd : p ∣ (m ! / 2)^(p-1) - 1 := by
    have hpos : 0 < (m ! / 2)^(p-1) := by
      apply pow_pos
      exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.dvd_factorial (by decide : 0 < 2) (by omega))) (by decide)
    exact (Nat.modEq_iff_dvd' hpos).mp he.symm
  obtain ⟨q,hq⟩ := hd
  have hh : (m ! / 2)^(p-1) = 1 + p*q := by
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ m by omega))) (by decide)
    have := pow_pos hpos (p-1)
    omega
  have hx : (((m ! / 2 : ℕ) : ZMod (p^2)))^(p-1) = 1 + (p : ZMod (p^2))*q := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → ZMod (p^2)) hh
  rw [hx] at h ⊢
  have hz : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination -h + (q : ZMod (p^2))^2 * hz

/-- Even half-lengths. The base is the product of 3 through m. -/
def H1 : Prop := ∀ m : ℕ, Even m → 1223 < 2*m+1 → (2*m+1).Prime →
  ¬ (m ! / 2)^(2*m) ≡ 1 [MOD (2*m+1)^2]

/-- Odd half-lengths with the positive lift. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 1223 < 2*m+1 → (2*m+1).Prime →
  ¬ 2^(2*m) * m ! ≡ 1 [MOD (2*m+1)^2]

/-- Odd half-lengths with the negative lift. -/
def H3 : Prop := ∀ m : ℕ, Odd m → 1223 < 2*m+1 → (2*m+1).Prime →
  ¬ (2*m+1)^2 ∣ 2^(2*m) * m ! + 1

lemma odd_tests {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) (ho : Odd m) :
    p^2 ∣ (p-1)! + 1 ↔ 2^(p-1) * m ! ≡ 1 [MOD p^2] ∨ p^2 ∣ 2^(p-1) * m ! + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [half_square hp hl hm, ho.neg_one_pow]
  constructor
  · intro h
    have hh := root_cases hp hl (2^(p-1) * (m ! : ZMod (p^2))) (by linear_combination -h)
    exact hh.imp_right fun he => by rw [he, neg_add_cancel]
  · rintro (h|h)
    · rw [h]
      ring
    · rw [eq_neg_of_add_eq_zero_left h]
      ring

lemma even_test {p m : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : p = 2*m+1) :
    p^2 ∣ (p-1)! + 1 ↔ (m ! / 2)^(p-1) ≡ 1 [MOD p^2] := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_add, Nat.cast_one, Nat.cast_pow, half_lerch hp hl hm]
  have hu : IsUnit (2 : ZMod (p^2)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p^2)).mpr
      (((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm.pow_right 2)
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    rwa [mul_zero]
  · intro h
    rw [h, sub_self, mul_zero]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a383578_R1.H2 := by
  intro he hpos hneg n hn
  have hp : (pr n).Prime := Nat.prime_nth_prime (n-1)
  have hbig : 1223 < pr n := by
    have h := Nat.count_nth (p := Nat.Prime) (n := n-1)
      (fun hfin => False.elim (Nat.infinite_setOfPred_prime hfin))
    by_contra! hle
    have hcnt := Nat.count_monotone Nat.Prime (show pr n + 1 ≤ 1224 by omega)
    rw [Nat.count_succ, if_pos (show (pr n).Prime from hp)] at hcnt
    change Nat.count Nat.Prime (pr n) = n-1 at h
    have := tail_start
    omega
  rw [if_neg (by omega : ¬ (n = 3 ∨ n = 6 ∨ n = 103)), smooth_exact hp]
  intro hw
  obtain ⟨m, hm⟩ := (show (pr n).Prime from hp).odd_of_ne_two (by omega)
  have hh : 3 < pr n := by omega
  have hp' : (2*m+1).Prime := hm ▸ (show (pr n).Prime from hp)
  have hl : 1223 < 2*m+1 := by omega
  rcases Nat.even_or_odd m with ev|od
  · have ht := (even_test hp hh hm).mp hw
    apply he m ev hl hp'
    simpa only [hm, Nat.add_sub_cancel] using ht
  · have ht := (odd_tests hp hh hm od).mp hw
    change (2^(pr n-1) * m ! ≡ 1 [MOD (pr n)^2] ∨
      (pr n)^2 ∣ 2^(pr n-1) * m ! + 1) at ht
    rw [hm,Nat.add_sub_cancel] at ht
    exact ht.elim (hpos m od hl hp') (hneg m od hl hp')

end OMA.R_oeis_a383578_R1_H2_R1
