import OMAReductions.R_oeis_a203526_R1

open Finset
open OMA.S_oeis_a203526 (f v d)

namespace OMA.R_oeis_a203526_R1_H2_R2

private lemma f_prime (i : ℕ) : (f i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma cauchy {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hunit : ∀ i ∈ s, ¬p ∣ f i) (r : ℕ) :
    letI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let c (a : (ZMod (p ^ r))ˣ) : ℤ := (s.filter fun i ↦ (f i : ZMod (p ^ r)) = a).card
    let discrepancy := ∑ a : (ZMod (p ^ r))ˣ, (c a - c (-a)) ^ 2
    let pairs := ∑ i ∈ s, (s.filter fun j ↦ p ^ r ∣ f i + f j).card
    4 * (s.card : ℤ) ^ 2 ≤ ((p ^ r).totient : ℤ) * (4 * (pairs : ℤ) + discrepancy) := by
  intro c discrepancy pairs
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let residue (i : ℕ) : (ZMod (p ^ r))ˣ :=
    if h : p ∣ f i then 1
    else ZMod.unitOfCoprime (f i) ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right r)
  have hres i (hi : i ∈ s) : (↑(residue i) : ZMod (p ^ r)) = f i := by
    dsimp only [residue]
    rw [dif_neg (hunit i hi), ZMod.coe_unitOfCoprime]
  have hclass (a : (ZMod (p ^ r))ˣ) :
      (s.filter fun i ↦ (f i : ZMod (p ^ r)) = a) = s.filter (fun i ↦ residue i = a) := by
    apply filter_congr
    intro i hi
    rw [← hres i hi, Units.val_inj]
  have hc a : c a = ((s.filter (fun i ↦ residue i = a)).card : ℤ) := by
    dsimp [c]
    rw [hclass]
  have hsum : (∑ a, c a) = (s.card : ℤ) := by
    simp_rw [hc]
    simpa only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one] using
      (sum_fiberwise s residue fun _ ↦ (1 : ℤ))
  have hopposite i j (hi : i ∈ s) (hj : j ∈ s) :
      (residue j = -residue i) ↔ p ^ r ∣ f i + f j := by
    rw [← Units.val_inj, Units.val_neg, hres i hi, hres j hj,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    exact eq_neg_iff_add_eq_zero.trans (by rw [add_comm])
  have hproducts : (∑ a, c a * c (-a)) = (pairs : ℤ) := by
    calc
      _ = ∑ a : (ZMod (p ^ r))ˣ, ∑ i ∈ s.filter (fun i ↦ residue i = a),
          c (-residue i) := by
        apply sum_congr rfl
        intro a _
        rw [hc a, card_eq_sum_ones, Nat.cast_sum, sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2, Nat.cast_one, one_mul]
      _ = ∑ i ∈ s, c (-residue i) := sum_fiberwise _ _ _
      _ = _ := by
        dsimp [pairs]
        rw [Nat.cast_sum]
        apply sum_congr rfl
        intro i hi
        rw [hc, show s.filter (fun j ↦ residue j = -residue i) =
          s.filter (fun j ↦ p ^ r ∣ f i + f j) from filter_congr fun j hj ↦ hopposite i j hi hj]
  have hneg : (∑ a, c (-a)) = ∑ a, c a :=
    Equiv.sum_comp (Equiv.neg ((ZMod (p ^ r))ˣ)) c
  have htotal : (∑ a, (c a + c (-a))) = 2 * (s.card : ℤ) := by
    rw [sum_add_distrib, hneg, hsum]
    ring
  have hsq : (∑ a, (c a + c (-a)) ^ 2) = 4 * (pairs : ℤ) + discrepancy := by
    dsimp [discrepancy]
    rw [← hproducts, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun a _ ↦ by ring)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod (p ^ r))ˣ))
    (f := fun a ↦ c a + c (-a))
  rw [htotal, hsq, card_univ, ZMod.card_units_eq_totient] at h
  linarith only [h]

-- The triangular sum argument adapts desk note #1228912 by @JJYYY-JJY.
private lemma twice_triangle (s : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (hsym : ∀ i j, g i j = g j i) (hdiag : ∀ i ∈ s, g i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, g i j) = 2 * ∑ i ∈ s, ∑ j ∈ s.filter (· < i), g i j := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h ↦ (lt_irrefl a) (hmax a h)
    have hrow : (∑ j ∈ insert a s, g a j) = ∑ j ∈ s, g a j := by
      rw [sum_insert ha, hdiag a (mem_insert_self a s), zero_add]
    have hrows : (∑ i ∈ s, ∑ j ∈ insert a s, g i j) =
        (∑ i ∈ s, g a i) + (∑ i ∈ s, ∑ j ∈ s, g i j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ ↦ by rw [sum_insert ha, hsym i a])
    have htri : (∑ i ∈ s, ∑ j ∈ (insert a s).filter (· < i), g i j) =
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), g i j := by
      exact sum_congr rfl fun i hi ↦ by
        rw [filter_insert, if_neg (not_lt_of_ge (hmax i hi).le)]
    have htop : (insert a s).filter (· < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hmax]
    rw [sum_insert ha, hrow, hrows, ih (fun i hi ↦ hdiag i (mem_insert_of_mem hi))]
    rw [sum_insert ha, htop, htri]
    omega

private lemma factorization_v (n p : ℕ) : (v n).factorization p =
    ∑ i ∈ Icc 1 n, ∑ j ∈ Ico 1 i, (f i + f j).factorization p := by
  have hpos i j : 0 < f i + f j := Nat.add_pos_left (f_prime i).pos _
  unfold v
  rw [Nat.factorization_prod_apply fun i _ ↦ (prod_pos fun j _ ↦ hpos i j).ne']
  exact sum_congr rfl fun i _ ↦ Nat.factorization_prod_apply fun j _ ↦ (hpos i j).ne'

private lemma pair_bound {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 n) (hunit : ∀ i ∈ s, ¬p ∣ f i) :
    let pairs (r : ℕ) := ∑ i ∈ s, (s.filter fun j ↦ p ^ r ∣ f i + f j).card
    pairs 1 + pairs 2 ≤ 2 * (v n).factorization p := by
  intro pairs
  let weight i j : ℕ :=
    (if p ^ 1 ∣ f i + f j then 1 else 0) + (if p ^ 2 ∣ f i + f j then 1 else 0)
  have weight_le (i j : ℕ) :
      weight i j ≤ (f i + f j).factorization p := by
    have hn : f i + f j ≠ 0 := (Nat.add_pos_left (f_prime i).pos _).ne'
    by_cases h₂ : p ^ 2 ∣ f i + f j
    · have h₁ : p ∣ f i + f j := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans h₂
      simpa [weight, h₁, h₂] using (hp.pow_dvd_iff_le_factorization hn).mp h₂
    by_cases h₁ : p ∣ f i + f j
    · simpa [weight, h₁, h₂] using (hp.dvd_iff_one_le_factorization hn).mp h₁
    · simp [weight, h₁, h₂]
  have hdiag (i : ℕ) (hi : i ∈ s) : weight i i = 0 := by
    have h : ¬p ∣ f i + f i := by
      rw [← two_mul]
      intro hd
      exact (hp.dvd_mul.mp hd).elim (fun hd ↦
        (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)) (hunit i hi)
    have h₂ : ¬p ^ 2 ∣ f i + f i := fun hd ↦ h ((dvd_pow_self p (by decide)).trans hd)
    simp [weight, h, h₂]
  have htri : (∑ i ∈ s, ∑ j ∈ (s).filter (· < i), weight i j) ≤
      (v n).factorization p := by
    rw [factorization_v]
    refine (sum_le_sum_of_subset hs).trans (sum_le_sum fun i _ ↦ ?_)
    refine (sum_le_sum_of_subset (f := weight i) ?_).trans (sum_le_sum fun j _ ↦ weight_le i j)
    exact fun j hj ↦ mem_Ico.mpr ⟨(mem_Icc.mp (hs (mem_filter.mp hj).1)).1, (mem_filter.mp hj).2⟩
  have hpair : pairs 1 + pairs 2 =
      ∑ i ∈ s, ∑ j ∈ s, weight i j := by
    simp [pairs, weight, sum_add_distrib]
  rw [hpair, twice_triangle _ _ (fun i j ↦ by simp [weight, add_comm (f i) (f j)]) hdiag]
  exact Nat.mul_le_mul_left 2 htri

private lemma factorization_d (n p : ℕ) : (d n).factorization p =
    ∑ i ∈ range n, i.factorial.factorization p :=
  Nat.factorization_prod_apply (fun i _ ↦ Nat.factorial_ne_zero i)

theorem two_bound (n : ℕ) : (d n).factorization 2 ≤ (v n).factorization 2 := by
  rw [factorization_d, factorization_v]
  calc
    _ ≤ ∑ i ∈ range n, i := sum_le_sum fun i _ ↦ by
      have h := Nat.sub_one_mul_factorization_factorial (n := i) Nat.prime_two
      simp only [Nat.reduceSub, one_mul] at h
      exact h.le.trans (Nat.sub_le ..)
    _ = ∑ i ∈ Icc 1 n, ∑ _j ∈ Ico 1 i, 1 := by
      simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
      have hinterval : Icc 1 n = Ico 1 (n + 1) := by
        ext i
        simp only [mem_Icc, mem_Ico]
        omega
      rw [hinterval, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact sum_congr rfl (fun i _ ↦ by omega)
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have odd k (hk : 1 ≤ k) : Odd (f k) :=
        (f_prime k).odd_of_ne_two (by
          have h := Nat.add_two_le_nth_prime k
          change k + 2 ≤ f k at h
          omega)
      have even := (odd i (mem_Icc.mp hi).1).add_odd (odd j (mem_Ico.mp hj).1)
      exact (Nat.prime_two.dvd_iff_one_le_factorization
        (Nat.add_pos_left (f_prime i).pos _).ne').mp (even_iff_two_dvd.mp even)

theorem beyond_n {n p : ℕ} (hp : p.Prime) (h : n ≤ p) :
    (d n).factorization p = 0 := by
  rw [factorization_d]
  apply sum_eq_zero
  intro i hi
  exact Nat.factorization_eq_zero_of_not_dvd fun hd ↦
    (not_le_of_gt ((mem_range.mp hi).trans_le h)) (hp.dvd_factorial.mp hd)

/-- For odd primes at most `sqrt n`, the squared discrepancies between opposite
unit residues modulo `p` and `p²` are small enough to account for the denominator. -/
def H1 : Prop :=
  ∀ (n p : ℕ) (hp : p.Prime), 50 < n → 2 < p → p ^ 2 ≤ n →
    let s := (Icc 1 n).filter fun i ↦ ¬p ∣ f i
    let discrepancy (r : ℕ) : ℤ :=
      haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      let c (a : (ZMod (p ^ r))ˣ) : ℤ := (s.filter fun i ↦ (f i : ZMod (p ^ r)) = a).card
      ∑ a : (ZMod (p ^ r))ˣ, (c a - c (-a)) ^ 2
    (p : ℤ) * ((p : ℤ) - 1) *
        (8 * ((d n).factorization p : ℤ) + discrepancy 1 + discrepancy 2) ≤
      4 * ((p : ℤ) + 1) * (s.card : ℤ) ^ 2

/-- Above `sqrt n`, the number of ordered prime pairs whose sum is divisible by
`p` suffices. Each unordered pair contributes twice. -/
def H2 : Prop :=
  ∀ n p : ℕ, 50 < n → p.Prime → 2 < p → n < p ^ 2 → p < n →
    let s := (Icc 1 n).filter fun i ↦ ¬p ∣ f i
    2 * (d n).factorization p ≤ ∑ i ∈ s, (s.filter fun j ↦ p ∣ f i + f j).card

theorem main : H1 → H2 → OMA.R_oeis_a203526_R1.H2 := by
  intro small large n hn
  have hd : d n ≠ 0 := (prod_pos fun i _ ↦ Nat.factorial_pos i).ne'
  have hv : v n ≠ 0 :=
    (prod_pos fun i _ ↦ prod_pos fun j _ ↦ Nat.add_pos_left (f_prime i).pos (f j)).ne'
  apply (Nat.factorization_le_iff_dvd hd hv).mp
  intro p
  by_cases hp : p.Prime
  · by_cases heq : p = 2
    · subst p
      exact two_bound n
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm heq)
    by_cases hpn : n ≤ p
    · rw [beyond_n hp hpn]
      exact Nat.zero_le _
    let s := (Icc 1 n).filter fun i ↦ ¬p ∣ f i
    have hunit : ∀ i ∈ s, ¬p ∣ f i := fun i hi ↦ (mem_filter.mp hi).2
    let pairs (r : ℕ) := ∑ i ∈ s, (s.filter fun j ↦ p ^ r ∣ f i + f j).card
    have hpairs : pairs 1 + pairs 2 ≤ 2 * (v n).factorization p :=
      pair_bound hp hp2 s (filter_subset _ _) hunit
    by_cases hsq : p ^ 2 ≤ n
    · let discrepancy (r : ℕ) : ℤ :=
        haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
        let c (a : (ZMod (p ^ r))ˣ) : ℤ := (s.filter fun i ↦ (f i : ZMod (p ^ r)) = a).card
        ∑ a : (ZMod (p ^ r))ˣ, (c a - c (-a)) ^ 2
      have h₁ : 4 * (s.card : ℤ) ^ 2 ≤
          ((p ^ 1).totient : ℤ) * (4 * (pairs 1 : ℤ) + discrepancy 1) :=
        cauchy hp s hunit 1
      have h₂ : 4 * (s.card : ℤ) ^ 2 ≤
          ((p ^ 2).totient : ℤ) * (4 * (pairs 2 : ℤ) + discrepancy 2) :=
        cauchy hp s hunit 2
      rw [pow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h₁
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ hp, pow_one,
        Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h₂
      norm_num at h₂
      have hp' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hp₁ : (0 : ℤ) < (p : ℤ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      have hb : (p : ℤ) * ((p : ℤ) - 1) *
          (8 * ((d n).factorization p : ℤ) + discrepancy 1 + discrepancy 2) ≤
          4 * ((p : ℤ) + 1) * (s.card : ℤ) ^ 2 := small n p hp hn hp2 hsq
      have hmul := mul_le_mul_of_nonneg_left h₁ hp'.le
      have ht : (p : ℤ) * ((p : ℤ) - 1) * (8 * ((d n).factorization p : ℤ)) ≤
          (p : ℤ) * ((p : ℤ) - 1) * (4 * ((pairs 1 : ℤ) + (pairs 2 : ℤ))) := by
        linarith only [hmul, h₂, hb]
      have hcancel := le_of_mul_le_mul_left ht (mul_pos hp' hp₁)
      have hpair : (pairs 1 : ℤ) + (pairs 2 : ℤ) ≤ 2 * ((v n).factorization p : ℤ) := by
        exact_mod_cast hpairs
      exact_mod_cast (show ((d n).factorization p : ℤ) ≤ ((v n).factorization p : ℤ) by omega)
    · have h : 2 * (d n).factorization p ≤ pairs 1 := by
        simpa only [pairs, pow_one] using large n p hn hp hp2 (lt_of_not_ge hsq) (lt_of_not_ge hpn)
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (d n) hp]
    exact Nat.zero_le _

end OMA.R_oeis_a203526_R1_H2_R2
