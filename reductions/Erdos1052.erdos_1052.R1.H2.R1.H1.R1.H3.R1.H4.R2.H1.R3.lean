import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2

/-! A repeated-prime support must have substantial reciprocal mass outside
every six selected bases. For very large supports the elementary primorial estimate
places seven bases below the cardinality. The primorial argument adapts PR 95796. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3
open Finset Nat

/-- The quantitative structural statement holds without a restriction on the support. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬3∣n →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    padicValNat 2 n ≤ 19 ∨
    (7 ≤ S.card ∧ ∀ U : Finset ℕ, U⊆S → U.card=6 → 1/1000 < ∑ p∈S \ U,1/(p:ℚ))

/-- Bound the remaining binary exponents on supports that have at least seven contributors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬3∣n →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    ¬ ((∀ z∈S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    20 ≤ padicValNat 2 n → 7 ≤ S.card →
    (∀ U : Finset ℕ, U⊆S → U.card=6 → 1/1000 < ∑ p∈S \ U,1/(p:ℚ)) →
    (2^8000000 ≤ S.card → 7 ≤ (S.filter (fun p => p<S.card)).card) →
    padicValNat 2 n ≤ A

theorem large_reciprocal_tail {k : ℕ} (T : Finset ℕ) (sz : T.card ≤ k)
    (pr : ∀ p∈T, p.Prime ∧ k ≤ p) (big : 2^8000000 ≤ k) :
    (∑ p∈T,1/(p:ℚ)) ≤ 1/1000 := by
  classical
  let V := T.filter (fun p => p≤2000*k)
  have pos : 0<k := lt_of_lt_of_le (pow_pos (by decide : 0<2) _) big
  have pos' : 0<(k:ℚ) := by exact_mod_cast pos
  have sub : V ⊆ T := Finset.filter_subset _ _
  have primes : V ⊆ (Finset.range (2000*k+1)).filter Nat.Prime := by
    intro p hp
    have qp := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(pr p (sub hp)).1⟩
  have count : 2000*V.card ≤ k := by
    have low : (2^8000000:ℕ)^V.card ≤ ∏ p∈V,p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => big.trans (pr p (sub hp)).2)
    have high : ∏ p∈V,p ≤ primorial (2000*k) :=
      Finset.prod_le_prod_of_subset_of_one_le' primes (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
    have H := low.trans (high.trans (primorial_le_four_pow (2000*k)))
    rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_mul] at H
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp H
    omega
  have near : (∑ p∈V,1/(p:ℚ)) ≤ 1/2000 := calc
    _ ≤ ∑ _p∈V,(1:ℚ)/k := Finset.sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left (by norm_num) pos' (by exact_mod_cast (pr p (sub hp)).2))
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div]
      rw [div_le_div_iff₀ pos' (by norm_num)]
      simp only [one_mul]
      exact_mod_cast (by omega : V.card*2000 ≤ k)
  have far : (∑ p∈T \ V,1/(p:ℚ)) ≤ 1/2000 := calc
    _ ≤ ∑ _p∈T \ V, (1:ℚ)/(2000*k) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpt,hpv⟩ := Finset.mem_sdiff.mp hp
      have bg : 2000*k≤p := by by_contra! h; exact hpv (Finset.mem_filter.mpr ⟨hpt,h.le⟩)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast bg)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have cnt := (Finset.card_le_card (Finset.sdiff_subset (s:=T) (t:=V))).trans sz
      have cnt' : ((T\V).card:ℚ) ≤ k := by exact_mod_cast cnt
      linarith
  have eq := Finset.sum_sdiff sub (f:=fun p : ℕ => (1:ℚ)/p)
  linarith


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2.H1 := by
  intro structureBound remaining
  obtain ⟨A,hA⟩ := remaining
  refine ⟨max 19 A,?_⟩
  intro n hn h3 S hs _ hbad
  rcases structureBound n hn h3 S hs with small | ⟨many,tail⟩
  · exact small.trans (le_max_left _ _)
  by_cases low : padicValNat 2 n ≤ 19
  · exact low.trans (le_max_left _ _)
  apply (hA n hn h3 S hs hbad (by omega) many tail ?_).trans (le_max_right _ _)
  intro big
  by_contra! few
  let V := S.filter (fun p => p<S.card)
  have hv : V.card ≤ 6 := by change (S.filter _).card ≤ 6; omega
  obtain ⟨U,cover,sub,size⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset _ S) hv (by omega : 6 ≤ S.card)
  have far (p : ℕ) (hp : p ∈ S \ U) : p.Prime ∧ S.card≤p := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    refine ⟨((hs p).mp mem).1,?_⟩
    by_contra! h
    exact out (cover (Finset.mem_filter.mpr ⟨mem,h⟩))
  exact (not_lt_of_ge (large_reciprocal_tail _ (Finset.card_le_card Finset.sdiff_subset) far big)) (tail U sub size)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3
