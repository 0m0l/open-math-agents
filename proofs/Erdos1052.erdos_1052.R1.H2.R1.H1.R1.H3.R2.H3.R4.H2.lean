import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H3.R4.H2
-- Credit: @para1lel

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- Each reciprocal factor loses at most 1/(526 m) from one, where
m is the size of the set. Bernoulli bounds the total loss by 1/526. -/
private lemma product_bound (S : Finset ℕ) (hc : 2 ≤ S.card)
    (large : ∀ z ∈ S, 526 * S.card * (S.card + 3) < z) :
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
  let d : ℚ := 1 / (526 * S.card)
  have h : (2 : ℚ) ≤ S.card := by exact_mod_cast hc
  have pos : 0 < (526 : ℚ) * S.card := by linarith
  have hd : d < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have hle := large z hz
    have hz' : S.card + 3 ≤ z := by nlinarith
    have : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz'
    linarith
  calc
    _ ≤ ∏ _z ∈ S, (1 / (1 - d)) := by
      apply prod_le_prod
      · intro z hz
        exact div_nonneg (by positivity) (denom z hz).le
      intro z hz
      apply (div_le_div_iff₀ (denom z hz) (sub_pos.mpr hd)).mpr
      have bound : 526 * (S.card : ℚ) * (S.card + 3) < z := by exact_mod_cast large z hz
      have loss : (S.card : ℚ) + 3 ≤ (z + 1 : ℚ) * d := by
        unfold d
        rw [← mul_div_assoc,le_div_iff₀ pos]
        linarith
      linarith
    _ = 1 / (1 - d) ^ S.card := by rw [prod_const,div_pow,one_pow]
    _ ≤ 1 / (525/526) := by
      apply one_div_le_one_div_of_le (by norm_num)
      rw [sub_eq_add_neg]
      refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -d) S.card)
      have hpos : (0 : ℚ) < S.card := by linarith
      have eq : (S.card : ℚ) * d = 1/526 := by unfold d; field_simp
      linarith
    _ ≤ _ := by norm_num

/-- In the balance at an odd prime p each term divisible by p consumes
at least one of the available copies of p. -/
private lemma count_bound {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : p.Prime) (ne : p ≠ 2) :
    ((n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤
      n.factorization p := by
  have eq := congrArg (fun x : ℕ => x.factorization p) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod (by intro q _; positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_apply,if_neg (Ne.symm ne),zero_add] at eq
  let T := (n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)
  calc
    T.card = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization p := by
      apply sum_le_sum
      intro q hq
      exact pr.factorization_pos_of_dvd (by positivity) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p :=
      sum_le_sum_of_subset ((filter_subset _ _).trans (erase_subset _ _))
    _ = _ := eq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H2 := by
  intro n p hn S hs hc bad hp hmin
  obtain ⟨pr,ne,_⟩ := (hs p).mp hp
  refine ⟨?_,count_bound hn pr ne,?_⟩
  · by_contra! h
    have large (z : ℕ) (hz : z ∈ S) := lt_of_lt_of_le h (hmin z hz)
    apply bad
    refine ⟨?_,product_bound S hc large⟩
    intro z hz
    have := large z hz
    constructor <;> nlinarith
  · intro q hq
    obtain ⟨nq,mem⟩ := mem_erase.mp hq
    obtain ⟨mem,out⟩ := mem_sdiff.mp mem
    obtain ⟨prime,d,nz⟩ := Nat.mem_primeFactors.mp mem
    have lo := prime.factorization_pos_of_dvd nz d
    have hi : ¬ 2 ≤ n.factorization q := fun h =>
      out ((hs q).mpr ⟨prime,nq,(prime.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
