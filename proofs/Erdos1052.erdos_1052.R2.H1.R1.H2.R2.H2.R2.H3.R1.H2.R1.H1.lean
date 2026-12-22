import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1_H2_R1

-- Step H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H3.R1.H2.R1 (reductions/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H3.R1.H2.R1.lean)
-- Credit: @julianibarz

/-! Bounds for four odd prime factors of exponent one. -/

namespace OMA.FourSimplePrimes

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
  (odd_square_tail sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod prod_primeFactors_pow_self)

-- Use the exponent-two factor for every odd prime, then correct it on T.
private def squareBoost (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2)⁻¹

private def simpleWeight (p : ℕ) : ℚ :=
  (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)

private theorem one_le_squareBoost (p : ℕ) : 1 ≤ squareBoost p := by
  unfold squareBoost
  exact le_add_of_nonneg_right (by positivity)

private theorem simpleWeight_nonneg (p : ℕ) : 0 ≤ simpleWeight p := by
  unfold simpleWeight
  positivity

private theorem squareBoost_mul_simpleWeight {p : ℕ} (hp : 0 < p) :
    squareBoost p * simpleWeight p = 1 + (p : ℚ)⁻¹ := by
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  unfold squareBoost simpleWeight
  field_simp

private theorem simpleWeight_anti {x y : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    simpleWeight y ≤ simpleWeight x := by
  have hx' : (3 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hy' : (3 : ℚ) ≤ y := hx'.trans hxy'
  have hprod : (2 : ℚ) ≤ ((x : ℚ) - 1) * ((y : ℚ) - 1) := by
    have h := mul_le_mul (show (2 : ℚ) ≤ x - 1 by linarith)
      (show (2 : ℚ) ≤ y - 1 by linarith) (by norm_num)
      (show (0 : ℚ) ≤ x - 1 by linarith)
    linarith
  have hfactor := mul_nonneg (sub_nonneg.mpr hxy')
    (sub_nonneg.mpr hprod)
  unfold simpleWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hfactor]

-- Only the primes below the cutoff need to be included in the finite product.
private def primeTable : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}

private theorem in_primeTable :
    ∀ p : Fin 71, p.val.Prime → p.val ≠ 2 → p.val ∈ primeTable := by decide

private theorem squareBoost_cap (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ P, squareBoost p) ≤ 611 / 500 := by
  let L := P.filter (fun p => p < 71)
  let H := P.filter (fun p => ¬ p < 71)
  have hsub : L ⊆ primeTable := by
    intro p hp
    obtain ⟨hpP, hp71⟩ := mem_filter.mp hp
    exact in_primeTable ⟨p, hp71⟩ (hP p hpP).1 (hP p hpP).2
  have hL : (∏ p ∈ L, squareBoost p) ≤ ∏ p ∈ primeTable, squareBoost p :=
    prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => (by norm_num : (0 : ℚ) ≤ 1).trans (one_le_squareBoost p))
      (fun p _ _ => one_le_squareBoost p)
  have hH : (∏ p ∈ H, squareBoost p) ≤ (140 : ℚ) / 139 := by
    have h := odd_square_tail H 71 (by norm_num) (fun p hp => by
      obtain ⟨hpP, hp71⟩ := mem_filter.mp hp
      exact ⟨le_of_not_gt hp71, (hP p hpP).1.odd_of_ne_two (hP p hpP).2⟩)
    norm_num at h
    exact h
  calc
    (∏ p ∈ P, squareBoost p) =
        (∏ p ∈ L, squareBoost p) * (∏ p ∈ H, squareBoost p) :=
      (prod_filter_mul_prod_filter_not P (fun p => p < 71) squareBoost).symm
    _ ≤ (∏ p ∈ primeTable, squareBoost p) * (140 / 139) :=
      mul_le_mul hL hH (prod_nonneg (fun _ _ => by unfold squareBoost; positivity))
        (prod_nonneg (fun _ _ => by unfold squareBoost; positivity))
    _ ≤ 611 / 500 := by norm_num [primeTable, squareBoost, Finset.prod_insert]

private theorem unitaryBoost_prod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hnpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
  field_simp

private theorem singleThree {n x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hne : x ≠ y)
    (hx : x ∈ n.primeFactors) (hy : y ∈ n.primeFactors)
    (hex : n.factorization x = 1) (hey : n.factorization y = 1)
    (hx3 : 3 ∣ 1 + x) (hy3 : 3 ∣ 1 + y) : False := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hsub : {x, y} ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hpair : 3 ^ 2 ∣ ∏ p ∈ ({x, y} : Finset ℕ), (1 + p ^ n.factorization p) := by
    rw [prod_insert (by simpa using hne), prod_singleton, hex, hey, pow_one, pow_one, pow_two]
    exact mul_dvd_mul hx3 hy3
  have hd : 3 ^ 2 ∣ 2 * n :=
    hsum ▸ hpair.trans (prod_dvd_prod_of_subset _ _ _ hsub)
  have hfac : (2 * n).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hnpos.ne', Finsupp.add_apply, h3,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add]
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by norm_num) hnpos.ne')).mp hd
  omega

private theorem fourSimple_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h9 : 9 ≤ n.factorization 2) {T U : Finset ℕ}
    (hS : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = T ∪ U)
    (hdisj : Disjoint T U) (hcount : U.card ≤ 1) (hlarge : ∀ p ∈ U, 1024 ≤ p) :
    (2 : ℚ) ≤ (513 / 512 * (611 / 500) * (1025 / 1024)) * ∏ p ∈ T, simpleWeight p := by
  let P := n.primeFactors.erase 2
  let A : ℕ → ℚ := fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let f : ℕ → ℚ := fun p => if p ∈ T then simpleWeight p else 1
  let g : ℕ → ℚ := fun p => if p ∈ U then 1025 / 1024 else 1
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hp2, hnP⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hnP, hp2⟩
  have hsimple : ∀ p ∈ T ∪ U, p ∈ P ∧ n.factorization p = 1 := by
    intro p hp
    rw [← hS] at hp
    obtain ⟨hnP, hp2, he⟩ := mem_filter.mp hp
    exact ⟨mem_erase.mpr ⟨hp2, hnP⟩, he⟩
  have hTP : T ⊆ P := fun p hp => (hsimple p (mem_union_left _ hp)).1
  have hUP : U ⊆ P := fun p hp => (hsimple p (mem_union_right _ hp)).1
  have hpoint (p : ℕ) (hp : p ∈ P) : A p ≤ squareBoost p * (f p * g p) := by
    have hp0 := (hP p hp).1.pos
    have hp0' : (0 : ℚ) < p := by exact_mod_cast hp0
    by_cases hpT : p ∈ T
    · have hpU := disjoint_left.mp hdisj hpT
      have he := (hsimple p (mem_union_left _ hpT)).2
      simp only [A, f, g, if_pos hpT, if_neg hpU, mul_one, he, pow_one,
        squareBoost_mul_simpleWeight hp0, le_refl]
    by_cases hpU : p ∈ U
    · have he := (hsimple p (mem_union_right _ hpU)).2
      have hpl : (1024 : ℚ) ≤ p := by exact_mod_cast hlarge p hpU
      have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 1024) hpl
      have ha : A p ≤ 1025 / 1024 := by
        simp only [A, he, pow_one]
        linarith
      simp only [f, g, if_neg hpT, if_pos hpU, one_mul]
      exact ha.trans (le_mul_of_one_le_left (by norm_num) (one_le_squareBoost p))
    have hnP := mem_of_mem_erase hp
    have he0 := (hP p hp).1.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hnP)
    have he1 : n.factorization p ≠ 1 := by
      intro he
      have hu : p ∈ T ∪ U := hS ▸ mem_filter.mpr ⟨hnP, (hP p hp).2, he⟩
      exact (mem_union.mp hu).elim hpT hpU
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.one_lt.le
    have hpw : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ hp1 (by omega)
    have hi := inv_anti₀ (by positivity : 0 < (p : ℚ) ^ 2) hpw
    simpa only [A, squareBoost, f, g, if_neg hpT, if_neg hpU, one_mul, mul_one] using
      add_le_add (le_refl (1 : ℚ)) hi
  have hf : (∏ p ∈ P, f p) = ∏ p ∈ T, simpleWeight p := by
    rw [show (∏ p ∈ P, f p) = ∏ p ∈ P ∩ T, simpleWeight p from
      prod_ite_mem P T simpleWeight, inter_eq_right.mpr hTP]
  have hg : (∏ p ∈ P, g p) ≤ 1025 / 1024 := by
    rw [show (∏ p ∈ P, g p) = ∏ _p ∈ P ∩ U, (1025 / 1024 : ℚ) from
      prod_ite_mem P U (fun _ => 1025 / 1024), inter_eq_right.mpr hUP, prod_const]
    simpa only [pow_one] using (pow_le_pow_right₀
      (by norm_num : (1 : ℚ) ≤ 1025 / 1024) hcount)
  have hA : (∏ p ∈ P, A p) ≤
      (611 / 500) * ((∏ p ∈ T, simpleWeight p) * (1025 / 1024)) := by
    calc
      _ ≤ ∏ p ∈ P, squareBoost p * (f p * g p) :=
        prod_le_prod (fun p _ => by unfold A; positivity) hpoint
      _ = (∏ p ∈ P, squareBoost p) * ((∏ p ∈ T, simpleWeight p) * ∏ p ∈ P, g p) := by
        rw [prod_mul_distrib, prod_mul_distrib, hf]
      _ ≤ _ := by
        have hT0 : 0 ≤ ∏ p ∈ T, simpleWeight p := prod_nonneg (fun p _ => simpleWeight_nonneg p)
        have hg0 : 0 ≤ ∏ p ∈ P, g p := by
          apply prod_nonneg
          intro p hp
          unfold g
          split <;> norm_num
        exact mul_le_mul (squareBoost_cap P hP) (mul_le_mul_of_nonneg_left hg hT0)
          (mul_nonneg hT0 hg0) (by norm_num)
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have ha2 : A 2 ≤ 513 / 512 := by
    have hpow : (2 : ℚ) ^ 9 ≤ (2 : ℚ) ^ n.factorization 2 :=
      pow_le_pow_right₀ (by norm_num) h9
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 9) hpow
    norm_num at hi
    unfold A
    norm_num
    linarith
  have hP0 : 0 ≤ ∏ p ∈ P, A p := prod_nonneg (fun p _ => by unfold A; positivity)
  have hbal : A 2 * (∏ p ∈ P, A p) = 2 :=
    (mul_prod_erase _ A h2).trans (unitaryBoost_prod hn)
  calc
    (2 : ℚ) = A 2 * ∏ p ∈ P, A p := hbal.symm
    _ ≤ (513 / 512) * ((611 / 500) * ((∏ p ∈ T, simpleWeight p) * (1025 / 1024))) :=
      mul_le_mul ha2 hA hP0 (by norm_num)
    _ = _ := by ring

private theorem primeGaps {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    3 ≤ p ∧ p % 2 = 1 ∧ p ≠ 9 ∧ p ≠ 15 := by
  have hlo := hp.two_le
  refine ⟨by omega, Nat.odd_iff.mp (hp.odd_of_ne_two hp2), ?_, ?_⟩
  · rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hp
  · rintro rfl
    exact (by decide : ¬ Nat.Prime 15) hp

end OMA.FourSimplePrimes

open OMA.FourSimplePrimes in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro n hn S h9 T hcard hcases
  obtain ⟨U, hS, hdisj, hcount, hlarge⟩ :
      ∃ U : Finset ℕ, S = T ∪ U ∧ Disjoint T U ∧ U.card ≤ 1 ∧
        ∀ p ∈ U, 1024 ≤ p := by
    rcases hcases with rfl | ⟨z, hz, hzlarge, rfl⟩
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · refine ⟨{z}, ?_, ?_, by simp, by simpa⟩
      · simpa only [Finset.union_comm, Finset.singleton_union] using (Finset.insert_erase hz).symm
      · simp
  have hT {p : ℕ} (hp : p ∈ T) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    Finset.mem_filter.mp (hS ▸ Finset.mem_union_left U hp)
  let f := T.orderEmbOfFin hcard
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  have ha : a ∈ T := T.orderEmbOfFin_mem hcard 0
  have hb : b ∈ T := T.orderEmbOfFin_mem hcard 1
  have hc : c ∈ T := T.orderEmbOfFin_mem hcard 2
  have hd : d ∈ T := T.orderEmbOfFin_mem hcard 3
  have hab : a < b := f.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := f.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := f.strictMono (by decide : (2 : Fin 4) < 3)
  obtain ⟨ha3, hao, ha9, ha15⟩ := primeGaps (Nat.prime_of_mem_primeFactors (hT ha).1) (hT ha).2.1
  obtain ⟨hb3, hbo, hb9, hb15⟩ := primeGaps (Nat.prime_of_mem_primeFactors (hT hb).1) (hT hb).2.1
  obtain ⟨hc3, hco, hc9, hc15⟩ := primeGaps (Nat.prime_of_mem_primeFactors (hT hc).1) (hT hc).2.1
  obtain ⟨hd3, hdo, hd9, hd15⟩ := primeGaps (Nat.prime_of_mem_primeFactors (hT hd).1) (hT hd).2.1
  have hprod :
      (∏ p ∈ T, simpleWeight p) =
        simpleWeight a * simpleWeight b * simpleWeight c * simpleWeight d := by
    calc
      _ = ∏ p ∈ Finset.univ.map f.toEmbedding, simpleWeight p := by
        rw [Finset.map_orderEmbOfFin_univ T hcard]
      _ = _ := by rw [Finset.prod_map, Fin.prod_univ_four]; rfl
  have hbound := fourSimple_bound hn h9 hS hdisj hcount hlarge
  rw [hprod] at hbound
  have compare (v w x y : ℕ) (hv : v ≤ a) (hw : w ≤ b) (hx : x ≤ c) (hy : y ≤ d)
      (hv3 : 3 ≤ v) (hw3 : 3 ≤ w) (hx3 : 3 ≤ x) (hy3 : 3 ≤ y) :
      (2 : ℚ) ≤ (513 / 512 * (611 / 500) * (1025 / 1024)) *
        (simpleWeight v * simpleWeight w * simpleWeight x * simpleWeight y) := by
    have h₁ := mul_le_mul (simpleWeight_anti hv3 hv) (simpleWeight_anti hw3 hw)
      (simpleWeight_nonneg b) (simpleWeight_nonneg v)
    have h₂ := mul_le_mul h₁ (simpleWeight_anti hx3 hx) (simpleWeight_nonneg c)
      (mul_nonneg (simpleWeight_nonneg v) (simpleWeight_nonneg w))
    have h₃ := mul_le_mul h₂ (simpleWeight_anti hy3 hy) (simpleWeight_nonneg d)
      (mul_nonneg (mul_nonneg (simpleWeight_nonneg v) (simpleWeight_nonneg w))
        (simpleWeight_nonneg x))
    exact hbound.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  have hb5 : 5 ≤ b := by omega
  have hc7 : 7 ≤ c := by omega
  -- Two corner bounds suffice for the third and fourth ordered primes.
  have hc11 : ¬ 11 ≤ c := by
    intro h
    have hd13 : 13 ≤ d := by omega
    have hbad := compare 3 5 11 13 ha3 hb5 h hd13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [simpleWeight] at hbad
  have hd19 : ¬ 19 ≤ d := by
    intro h
    have hbad := compare 3 5 7 19 ha3 hb5 hc7 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [simpleWeight] at hbad
  have haeq : a = 3 := by omega
  have hbeq : b = 5 := by omega
  have hceq : c = 7 := by omega
  have hdeq : d = 13 := by
    have h3 : n.factorization 3 = 1 := haeq ▸ (hT ha).2.2
    have h5 : 5 ∈ n.primeFactors := hbeq ▸ (hT hb).1
    have he5 : n.factorization 5 = 1 := hbeq ▸ (hT hb).2.2
    have h11 : d ≠ 11 := by
      intro he
      exact singleThree hn h3 (by norm_num : 5 ≠ 11) h5 (he ▸ (hT hd).1) he5
        (he ▸ (hT hd).2.2) (by norm_num) (by norm_num)
    have h17 : d ≠ 17 := by
      intro he
      exact singleThree hn h3 (by norm_num : 5 ≠ 17) h5 (he ▸ (hT hd).1) he5
        (he ▸ (hT hd).2.2) (by norm_num) (by norm_num)
    omega
  have hset : T = {a, b, c, d} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have himage : Finset.univ.image f = T := Finset.image_orderEmbOfFin_univ T hcard
      rw [← himage] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  rw [hset, haeq, hbeq, hceq, hdeq]
