import OMAReductions.R_oeis_a051694_R2

/-!
Proof of Williams / Sun-Sun Fibonacci quotient congruence (`oeis-a051694.R2.H1`)
via the 10-interval harmonic decomposition and parity-doubling bijections in `ZMod p`.
-/

open Finset

private def chi5 (z : ZMod 5) : ℤ :=
  if z = 0 then 0 else if z = 1 ∨ z = 4 then 1 else -1

private lemma chi5_neg (z : ZMod 5) : chi5 (-z) = chi5 z := by
  fin_cases z <;> decide

private lemma chi5_mul (u v : ZMod 5) : chi5 (u * v) = chi5 u * chi5 v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma chi5_sq {z : ZMod 5} (hz : z ≠ 0) : chi5 z * chi5 z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · decide
  · decide
  · decide
  · decide

private lemma choose_pred_zmod {p : ℕ} (hp : p.Prime) :
    ∀ k < p, (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hpas : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      conv_rhs => rw [hp1, Nat.choose_succ_succ]
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsum : (((p - 1).choose k : ℕ) : ZMod p) + (((p - 1).choose (k + 1) : ℕ) : ZMod p) = 0 := by
      have := congrArg (Nat.cast (R := ZMod p)) hpas
      simpa [hzero] using this
    rw [ih (by omega)] at hsum
    rw [pow_succ]
    linear_combination hsum

private lemma choose_div_p_zmod {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    ((p.choose j / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : p * (p - 1).choose (j - 1) = p.choose j * j := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (j - 1)
    rwa [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hj1] at h
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
  have hdiv : (p.choose j / p) * j = (p - 1).choose (j - 1) := by
    have h1 : p * ((p.choose j / p) * j) = p * (p - 1).choose (j - 1) := by
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd, hmul]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hz : ((p.choose j / p : ℕ) : ZMod p) * (j : ZMod p) = (-1 : ZMod p) ^ (j - 1) := by
    have h1 := congrArg (Nat.cast (R := ZMod p)) hdiv
    simpa [choose_pred_zmod hp (j - 1) (by omega)] using h1
  have hj_ne : (j : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
    have hle : p ≤ j := Nat.le_of_dvd (by omega) hd
    omega
  calc ((p.choose j / p : ℕ) : ZMod p)
      = ((p.choose j / p : ℕ) : ZMod p) * (j : ZMod p) * (j : ZMod p)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hj_ne, mul_one]
    _ = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by rw [hz]

private def int10 (p a : ℕ) : Finset ℕ :=
  (Ico 1 p).filter fun m => a * p < 10 * m ∧ 10 * m < (a + 1) * p

private def harm10 (p a : ℕ) : ZMod p :=
  ∑ m ∈ int10 p a, (m : ZMod p)⁻¹

private lemma inv_sub_zmod {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    (((p - m : ℕ) : ZMod p))⁻¹ = -(m : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
    have h1 : ((p - m + m : ℕ) : ZMod p) = (p : ZMod p) := by rw [Nat.sub_add_cancel hm.le]
    rw [Nat.cast_add, ZMod.natCast_self] at h1
    linear_combination h1
  rw [hcast, inv_neg]

private lemma harm10_symm {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : a < 10) :
    harm10 p (9 - a) = -harm10 p a := by
  unfold harm10
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun m _ => p - m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hIco
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have : a * p + (9 - a + 1) * p = 10 * p := by
        rw [← add_mul]; congr 1; omega
      omega
    · have : (a + 1) * p + (9 - a) * p = 10 * p := by
        rw [← add_mul]; congr 1; omega
      omega
  · intro m1 hm1 m2 hm2 heq
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).2
    omega
  · intro m hm
    obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hIco
    refine ⟨p - m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
    · have : (9 - a) * p + (a + 1) * p = 10 * p := by
        rw [← add_mul]; congr 1; omega
      omega
    · have : (9 - a + 1) * p + a * p = 10 * p := by
        rw [← add_mul]; congr 1; omega
      omega
  · intro m hm
    have hmp := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    rw [inv_sub_zmod hp hmp, neg_neg]

private lemma doubling_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (b : ℕ) (hb : b ≤ 1) :
    2 * (harm10 p (2 * b) + harm10 p (2 * b + 1)) = harm10 p b - harm10 p (4 - b) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hp_odd : p % 2 = 1 := by
    have := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp this
  let S : Finset ℕ := (Ico 1 p).filter fun x => b * p < 5 * x ∧ 5 * x < (b + 1) * p
  have hdisj : Disjoint (int10 p (2 * b)) (int10 p (2 * b + 1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.2
    have a2 := (Finset.mem_filter.mp h2).2.1
    omega
  have hunion : int10 p (2 * b) ∪ int10 p (2 * b + 1) = S := by
    ext x
    simp only [Finset.mem_union, int10, S, Finset.mem_filter]
    have h2b1 : 2 * b * p = 2 * (b * p) := by ring
    have h2b2 : (2 * b + 1 + 1) * p = 2 * ((b + 1) * p) := by ring
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega, by have : (2 * b + 1) * p ≤ (2 * b + 1 + 1) * p := Nat.mul_le_mul_right p (by omega); omega⟩
      · exact ⟨h1, by have : 2 * b * p ≤ (2 * b + 1) * p := Nat.mul_le_mul_right p (by omega); omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      have hne : 10 * x ≠ (2 * b + 1) * p := by
        intro heq
        have heven : ((2 * b + 1) * p) % 2 = 0 := by omega
        have hodd : ((2 * b + 1) * p) % 2 = 1 := by
          rw [Nat.mul_mod, hp_odd]
          have : (2 * b + 1) % 2 = 1 := by omega
          rw [this]
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨h1, by omega, hlt⟩
      · right; exact ⟨h1, hgt, by omega⟩
  have hsumS : harm10 p (2 * b) + harm10 p (2 * b + 1) = ∑ x ∈ S, (x : ZMod p)⁻¹ := by
    unfold harm10
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsumS, ← Finset.sum_filter_add_sum_filter_not S (fun x => x % 2 = 0), mul_add]
  have heven_part : 2 * ∑ x ∈ S.filter (fun x => x % 2 = 0), (x : ZMod p)⁻¹ = harm10 p b := by
    rw [Finset.mul_sum]
    unfold harm10
    refine Finset.sum_bij (fun x _ => x / 2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hx1, hxp⟩ := Finset.mem_Ico.mp hIco
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    · intro m hm
      obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hIco
      have hbp : (b + 1) * p ≤ 2 * p := Nat.mul_le_mul_right p (by omega)
      refine ⟨2 * m, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩,
        by omega⟩
    · intro x hx
      have hx2 := (Finset.mem_filter.mp hx).2
      have hx_eq : x = 2 * (x / 2) := by omega
      conv_lhs => rw [hx_eq, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
  have hodd_part : 2 * ∑ x ∈ S.filter (fun x => ¬ x % 2 = 0), (x : ZMod p)⁻¹ = -harm10 p (4 - b) := by
    rw [Finset.mul_sum]
    unfold harm10
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => (p - x) / 2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hx1, hxp⟩ := Finset.mem_Ico.mp hIco
      have h4b : (4 - b) * p + (b + 1) * p = 5 * p := by rw [← add_mul]; congr 1; omega
      have h5b : (4 - b + 1) * p + b * p = 5 * p := by rw [← add_mul]; congr 1; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨hxS1, hx21⟩ := Finset.mem_filter.mp hx1
      obtain ⟨hxS2, hx22⟩ := Finset.mem_filter.mp hx2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS2).1).2
      omega
    · intro m hm
      obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hIco
      have h4b : (4 - b) * p + (b + 1) * p = 5 * p := by rw [← add_mul]; congr 1; omega
      have h5b : (4 - b + 1) * p + b * p = 5 * p := by rw [← add_mul]; congr 1; omega
      refine ⟨p - 2 * m, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩,
        by omega⟩
    · intro x hx
      obtain ⟨hxS, hx2⟩ := Finset.mem_filter.mp hx
      have hxp := (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS).1).2
      have hpx : p - x = 2 * ((p - x) / 2) := by omega
      have hx_cast : (x : ZMod p) = -(2 * (((p - x) / 2 : ℕ) : ZMod p)) := by
        have h1 : ((p - x + x : ℕ) : ZMod p) = (p : ZMod p) := by rw [Nat.sub_add_cancel hxp.le]
        rw [Nat.cast_add, ZMod.natCast_self, hpx, Nat.cast_mul, Nat.cast_ofNat] at h1
        linear_combination h1
      rw [hx_cast, inv_neg, mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
  rw [heven_part, hodd_part, sub_eq_add_neg]

private lemma icc_eq_union_int10 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    Icc (p / 5 + 1) (2 * p / 5) = int10 p 2 ∪ int10 p 3 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h5_not : ¬ 5 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h5 <;> omega
  ext x
  simp only [Finset.mem_Icc, Finset.mem_union, int10, Finset.mem_filter, Finset.mem_Ico]
  have h5ne : 2 * p % 5 ≠ 0 := by omega
  constructor
  · intro ⟨hlo, hhi⟩
    have hlt1 : p < 5 * x := by omega
    have hlt2 : 5 * x < 2 * p := by omega
    have hne : 10 * x ≠ 3 * p := by
      intro heq
      have h1 : (3 * p) % 2 = 0 := by omega
      have h2 : (3 * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact ⟨⟨by omega, by omega⟩, by omega, hlt⟩
    · right; exact ⟨⟨by omega, by omega⟩, hgt, by omega⟩
  · rintro (⟨⟨_, _⟩, h1, h2⟩ | ⟨⟨_, _⟩, h1, h2⟩) <;> omega

theorem OMA.solution : OMA.R_oeis_a051694_R2.H1 := by
  intro p hp hp5
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  change 5 * (((((∑ j ∈ range (p + 1), (p.choose j : ℤ) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5))) ^ 2 - 4) / (p : ℤ) : ℤ) : ZMod p)) =
      8 * ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp5_ne : (p : ZMod 5) ≠ 0 := by
    intro h0
    have hd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp h0
    rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h5 <;> omega
  have hcop10 : Nat.Coprime p 10 := by
    have h2 : ¬ 2 ∣ p := by omega
    have h5 : ¬ 5 ∣ p := fun hd => by rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h5 <;> omega
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).mul_right
      ((Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm)
  let B : ℤ := ∑ j ∈ range (p + 1), (p.choose j : ℤ) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5))
  let S : ℤ := ∑ j ∈ Ico 1 p, ((p.choose j / p : ℕ) : ℤ) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5))
  have hB_eq : B = 2 * chi5 (p : ZMod 5) + (p : ℤ) * S := by
    dsimp only [B, S]
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self, Nat.cast_zero,
      mul_zero, zero_sub, chi5_neg]
    have h2p : 2 * (p : ZMod 5) - (p : ZMod 5) = (p : ZMod 5) := by ring
    rw [h2p, Finset.mul_sum]
    have hmid : ∑ j ∈ Ico 1 p, (p.choose j : ℤ) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) =
        ∑ j ∈ Ico 1 p, (p : ℤ) * (((p.choose j / p : ℕ) : ℤ) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5))) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
      have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
      have hmul : (p.choose j : ℤ) = (p : ℤ) * ((p.choose j / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul, mul_assoc]
    rw [hmid]
    ring
  have hchi_sq : chi5 (p : ZMod 5) ^ 2 = 1 := by
    simpa [sq] using chi5_sq hp5_ne
  have hquot : (B ^ 2 - 4) / (p : ℤ) = 4 * chi5 (p : ZMod 5) * S + (p : ℤ) * S ^ 2 := by
    have hnum : B ^ 2 - 4 = (p : ℤ) * (4 * chi5 (p : ZMod 5) * S + (p : ℤ) * S ^ 2) := by
      rw [hB_eq]
      linear_combination 4 * hchi_sq
    rw [hnum, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
  have hLHS1 : 5 * ((((B ^ 2 - 4) / (p : ℤ) : ℤ) : ZMod p)) =
      2 * ∑ j ∈ Ico 1 p,
        ((chi5 (p : ZMod 5) : ZMod p) * (-1 : ZMod p) ^ (j - 1) *
          (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) * (10 * (j : ZMod p)⁻¹) := by
    rw [hquot]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
    dsimp only [S]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
    rw [choose_div_p_zmod hp hj1 hjp]
    ring
  -- Partition Ico 1 p by the 10-interval bijection (a, m) ↦ 10 * m - a * p
  let f (j : ℕ) : ZMod p :=
    ((chi5 (p : ZMod 5) : ZMod p) * (-1 : ZMod p) ^ (j - 1) *
      (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) * (10 * (j : ZMod p)⁻¹)
  have hpartition : ∑ j ∈ Ico 1 p, f j =
      ∑ a : Fin 10, (- (-1 : ZMod p) ^ a.val * (chi5 (2 * (a.val : ZMod 5) + 1) : ZMod p)) * harm10 p a.val := by
    have hsigma : ∑ a : Fin 10, ∑ m ∈ int10 p a.val, f (10 * m - a.val * p) = ∑ j ∈ Ico 1 p, f j := by
      rw [← Finset.sum_sigma (s := (Finset.univ : Finset (Fin 10))) (t := fun a : Fin 10 => int10 p a.val)
        (f := fun x => f (10 * x.2 - x.1.val * p))]
      refine Finset.sum_bij (fun x _ => 10 * x.2 - x.1.val * p) ?_ ?_ ?_ ?_
      · rintro ⟨a, m⟩ hx
        have hm := (Finset.mem_sigma.mp hx).2
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hm
        dsimp only at hlo hhi ⊢
        have : (a.val + 1) * p = a.val * p + p := by ring
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · rintro ⟨a1, m1⟩ hx1 ⟨a2, m2⟩ hx2 heq
        have hm1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx1).2).2
        have hm2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx2).2).2
        dsimp only at hm1 hm2 heq
        have h10 : 10 * m1 + a2.val * p = 10 * m2 + a1.val * p := by omega
        have hmod : (a1.val * p) % 10 = (a2.val * p) % 10 := by omega
        have ha_eq : a1 = a2 := by
          have hsub : a1.val ≡ a2.val [MOD 10] := by
            have : a1.val * p ≡ a2.val * p [MOD 10] := hmod
            exact Nat.ModEq.cancel_right_of_coprime hcop10.symm this
          have hlt1 : a1.val < 10 := a1.isLt
          have hlt2 : a2.val < 10 := a2.isLt
          exact Fin.ext (by
            rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hsub
            exact hsub)
        subst ha_eq
        have hm_eq : m1 = m2 := by omega
        subst hm_eq
        rfl
      · intro j hj
        obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
        have hsurj : ∃ a : Fin 10, (j + a.val * p) % 10 = 0 := by
          let mulp : Fin 10 → Fin 10 := fun a => ⟨(a.val * p) % 10, Nat.mod_lt _ (by decide)⟩
          have hinj : Function.Injective mulp := by
            intro a1 a2 h
            have hmod : a1.val * p ≡ a2.val * p [MOD 10] := congrArg Fin.val h
            have hc := Nat.ModEq.cancel_right_of_coprime hcop10.symm hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt a1.isLt, Nat.mod_eq_of_lt a2.isLt] at hc
            exact Fin.ext hc
          have hbij := (Fintype.bijective_iff_injective_and_card mulp).mpr ⟨hinj, rfl⟩
          let target : Fin 10 := ⟨(10 - j % 10) % 10, Nat.mod_lt _ (by decide)⟩
          obtain ⟨a, ha⟩ := hbij.2 target
          refine ⟨a, ?_⟩
          have hval : (a.val * p) % 10 = (10 - j % 10) % 10 := congrArg Fin.val ha
          omega
        obtain ⟨a, ha⟩ := hsurj
        let m : ℕ := (j + a.val * p) / 10
        have hm10 : 10 * m = j + a.val * p := by dsimp [m]; omega
        have hm_in : m ∈ int10 p a.val := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, by omega, ?_⟩
          · have ha_lt : a.val < 10 := a.isLt
            nlinarith
          · have : (a.val + 1) * p = a.val * p + p := by ring
            omega
        exact ⟨⟨a, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, hm_in⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [← hsigma]
    apply Finset.sum_congr rfl
    intro a _
    unfold harm10
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hIco, hlo, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmp⟩ := Finset.mem_Ico.mp hIco
    let j : ℕ := 10 * m - a.val * p
    have hj_add : j + a.val * p = 10 * m := by dsimp [j]; omega
    have hj_pos : 1 ≤ j := by omega
    have h10_ne : (10 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp h0
      have hg : p ∣ Nat.gcd p 10 := Nat.dvd_gcd dvd_rfl hd
      rw [hcop10.gcd_eq_one] at hg
      have := Nat.le_of_dvd (by decide) hg
      omega
    have hj_cast : (j : ZMod p) = 10 * (m : ZMod p) := by
      have h1 := congrArg (Nat.cast (R := ZMod p)) hj_add
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_ofNat] at h1
      exact h1
    have hinv : 10 * (j : ZMod p)⁻¹ = (m : ZMod p)⁻¹ := by
      rw [hj_cast, mul_inv, ← mul_assoc, mul_inv_cancel₀ h10_ne, one_mul]
    have hsign : (-1 : ZMod p) ^ (j - 1) = -(-1 : ZMod p) ^ a.val := by
      have hpar : (j - 1) % 2 = (a.val + 1) % 2 := by
        have h2 : (j + a.val * p) % 2 = 0 := by omega
        have hap : (a.val * p) % 2 = a.val % 2 := by rw [Nat.mul_mod, hp_odd]; omega
        omega
      have hpow_mod : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
        intro n
        rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
        have : (-1 : ZMod p) ^ 2 = 1 := by ring
        rw [this, one_pow, one_mul]
        have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        interval_cases (n % 2) <;> simp
      rw [hpow_mod (j - 1), hpar, ← hpow_mod (a.val + 1), pow_succ]
      ring
    have hchi_term : (chi5 (p : ZMod 5) : ZMod p) * (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p) =
        (chi5 (2 * (a.val : ZMod 5) + 1) : ZMod p) := by
      have hj5 : (j : ZMod 5) = -((a.val : ZMod 5) * (p : ZMod 5)) := by
        have h1 := congrArg (Nat.cast (R := ZMod 5)) hj_add
        have h10z : ((10 : ℕ) : ZMod 5) = 0 := by decide
        simp only [Nat.cast_add, Nat.cast_mul, h10z, zero_mul] at h1
        linear_combination h1
      have harg : 2 * (j : ZMod 5) - (p : ZMod 5) = -(2 * (a.val : ZMod 5) + 1) * (p : ZMod 5) := by
        rw [hj5]; ring
      have hint : chi5 (p : ZMod 5) * chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) =
          chi5 (2 * (a.val : ZMod 5) + 1) := by
        rw [harg, neg_mul, chi5_neg, chi5_mul]
        calc chi5 (p : ZMod 5) * (chi5 (2 * (a.val : ZMod 5) + 1) * chi5 (p : ZMod 5))
            = (chi5 (p : ZMod 5) * chi5 (p : ZMod 5)) * chi5 (2 * (a.val : ZMod 5) + 1) := by ring
          _ = 1 * chi5 (2 * (a.val : ZMod 5) + 1) := by rw [chi5_sq hp5_ne]
          _ = chi5 (2 * (a.val : ZMod 5) + 1) := one_mul _
      have := congrArg (Int.cast (R := ZMod p)) hint
      simpa using this
    dsimp only [f]
    change ((chi5 (p : ZMod 5) : ZMod p) * (-1 : ZMod p) ^ (j - 1) *
        (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) * (10 * (j : ZMod p)⁻¹) = _
    rw [hinv, hsign]
    have hcomb : (chi5 (p : ZMod 5) : ZMod p) * (-(-1 : ZMod p) ^ a.val) *
        (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p) =
        -(-1 : ZMod p) ^ a.val * (chi5 (2 * (a.val : ZMod 5) + 1) : ZMod p) := by
      calc (chi5 (p : ZMod 5) : ZMod p) * (-(-1 : ZMod p) ^ a.val) *
            (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)
          = -(-1 : ZMod p) ^ a.val *
            ((chi5 (p : ZMod 5) : ZMod p) * (chi5 (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) := by ring
        _ = -(-1 : ZMod p) ^ a.val * (chi5 (2 * (a.val : ZMod 5) + 1) : ZMod p) := by rw [hchi_term]
    rw [hcomb]
  have hLHS2 : 5 * ((((B ^ 2 - 4) / (p : ℤ) : ℤ) : ZMod p)) =
      -4 * (harm10 p 0 + harm10 p 1 + harm10 p 3 + harm10 p 4) := by
    rw [hLHS1]
    change 2 * ∑ j ∈ Ico 1 p, f j = _
    rw [hpartition]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, Nat.cast_zero, Nat.cast_succ,
      add_zero]
    have c0 : chi5 (2 * (0 : ZMod 5) + 1) = 1 := by decide
    have c1 : chi5 (2 * (0 + 1 : ZMod 5) + 1) = -1 := by decide
    have c2 : chi5 (2 * (0 + 1 + 1 : ZMod 5) + 1) = 0 := by decide
    have c3 : chi5 (2 * (0 + 1 + 1 + 1 : ZMod 5) + 1) = -1 := by decide
    have c4 : chi5 (2 * (0 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = 1 := by decide
    have c5 : chi5 (2 * (0 + 1 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = 1 := by decide
    have c6 : chi5 (2 * (0 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = -1 := by decide
    have c7 : chi5 (2 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = 0 := by decide
    have c8 : chi5 (2 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = -1 := by decide
    have c9 : chi5 (2 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 5) + 1) = 1 := by decide
    have s5 : harm10 p 5 = -harm10 p 4 := harm10_symm hp 4 (by omega)
    have s6 : harm10 p 6 = -harm10 p 3 := harm10_symm hp 3 (by omega)
    have s7 : harm10 p 7 = -harm10 p 2 := harm10_symm hp 2 (by omega)
    have s8 : harm10 p 8 = -harm10 p 1 := harm10_symm hp 1 (by omega)
    have s9 : harm10 p 9 = -harm10 p 0 := harm10_symm hp 0 (by omega)
    rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, s5, s6, s7, s8, s9]
    push_cast
    ring
  have id0 : 2 * (harm10 p 0 + harm10 p 1) = harm10 p 0 - harm10 p 4 := by
    simpa using doubling_identity hp hp5 0 (by omega)
  have id1 : 2 * (harm10 p 2 + harm10 p 3) = harm10 p 1 - harm10 p 3 := by
    simpa using doubling_identity hp hp5 1 (by omega)
  have hRHS : ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹ = harm10 p 2 + harm10 p 3 := by
    rw [icc_eq_union_int10 hp hp5]
    have hdisj : Disjoint (int10 p 2) (int10 p 3) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.2
      have a2 := (Finset.mem_filter.mp h2).2.1
      omega
    rw [Finset.sum_union hdisj]
    rfl
  rw [hLHS2, hRHS]
  linear_combination -4 * id0 - 4 * id1
