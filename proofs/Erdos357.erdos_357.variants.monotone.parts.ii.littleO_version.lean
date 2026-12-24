import FormalConjectures.ErdosProblems.«357»

/-!
Erdős Problem 357 (monotone `littleO` version). Answer: `n ↦ √n / log n`.
The original proof is by @marcusbuffett (#6913), with the previous shortening by
@Cameron-Lyons (#91604). This version uses Mathlib’s formula for shifted interval sums.

The tail sequence `n - √n + 1, ..., n` has `⌊√n⌋` strictly increasing terms in `[1, n]`
whose contiguous subsums are all distinct, giving `√n = O(h n)` and hence `√n / log n = o(h n)`.
-/

namespace OMA.E357

open Finset Filter Asymptotics

lemma shiftedIntervalSum {k : ℕ} (a b : Fin k) (h : a ≤ b) :
    (∑ i ∈ Icc a b, (i.1 : ℤ)) =
      (∑ i ∈ range (Icc a b).card, (i : ℤ)) + (Icc a b).card * (a.1 : ℤ) := by
  have hlen : (Icc a b).card + a.1 = b.1 + 1 := by
    rw [Fin.card_Icc]
    exact Nat.sub_add_cancel (Nat.le_succ_of_le h)
  calc
    _ = ∑ i ∈ (Icc a b).map Fin.valEmbedding, (i : ℤ) := (sum_map _ _ _).symm
    _ = ∑ i ∈ Ico a.1 (b.1 + 1), (i : ℤ) := by
      rw [Fin.map_valEmbedding_Icc]
      exact congrArg (fun T : Finset ℕ => ∑ i ∈ T, (i : ℤ)) (by ext; simp)
    _ = ∑ i ∈ range (Icc a b).card, ((i + a.1 : ℕ) : ℤ) := by
      rw [range_eq_Ico, sum_Ico_add', zero_add, hlen]
    _ = _ := by simp [Nat.cast_add, sum_add_distrib]

lemma ordConnected_eq_of_card_sum {k : ℕ} {J K : Finset (Fin k)}
    (hJ : (J : Set (Fin k)).OrdConnected) (hK : (K : Set (Fin k)).OrdConnected)
    (hcard : J.card = K.card) (hsum : ∑ i ∈ J, (i.1 : ℤ) = ∑ i ∈ K, (i.1 : ℤ)) : J = K := by
  by_cases hJne : J.Nonempty
  · have hKne := card_pos.1 (hcard ▸ hJne.card_pos)
    have interval (S : Finset (Fin k)) (hS : (S : Set (Fin k)).OrdConnected) (hne : S.Nonempty) :
        S = Icc (S.min' hne) (S.max' hne) := by
      ext i
      exact ⟨fun hi => mem_Icc.2 ⟨min'_le _ _ hi, le_max' _ _ hi⟩,
        fun hi => hS.out (min'_mem _ _) (max'_mem _ _) (mem_Icc.1 hi)⟩
    have hJle := min'_le_max' J hJne
    have hKle := min'_le_max' K hKne
    have hpos : (K.card : ℤ) ≠ 0 := by exact_mod_cast hKne.card_pos.ne'
    rw [interval J hJ hJne, interval K hK hKne] at hcard hsum ⊢
    rw [shiftedIntervalSum _ _ hJle, shiftedIntervalSum _ _ hKle, hcard] at hsum
    rw [interval K hK hKne] at hpos
    have hmin : (J.min' hJne).1 = (K.min' hKne).1 := by
      exact_mod_cast Int.eq_of_mul_eq_mul_left hpos (add_left_cancel hsum)
    rw [Fin.card_Icc, Fin.card_Icc] at hcard
    exact congrArg₂ Icc (Fin.ext hmin) (Fin.ext (by omega))
  · rw [not_nonempty_iff_eq_empty.1 hJne] at hcard ⊢
    exact (card_eq_zero.1 hcard.symm).symm

def tailSeq (n : ℕ) (i : Fin n.sqrt) : ℤ := (n : ℤ) - n.sqrt + 1 + i.1

lemma tailSeq_hasDistinctSums (n : ℕ) : Erdos357.HasDistinctSums (tailSeq n) := by
  intro J hJ K hK hsum
  have hbnd (L : Finset (Fin n.sqrt)) :
      (L.card : ℤ) * ((n : ℤ) - n.sqrt + 1) ≤ ∑ i ∈ L, tailSeq n i ∧
      ∑ i ∈ L, tailSeq n i ≤ (L.card : ℤ) * n := by
    refine ⟨?_, ?_⟩
    · simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show (n : ℤ) - n.sqrt + 1 ≤ tailSeq n i by simp [tailSeq]
    · simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show tailSeq n i ≤ n by have := i.2; simp [tailSeq]; omega
  have hlt_ne {A B : Finset (Fin n.sqrt)} (hAB : A.card < B.card) :
      ∑ i ∈ A, tailSeq n i ≠ ∑ i ∈ B, tailSeq n i := by
    have h1 : (A.card : ℤ) + 1 ≤ B.card := by exact_mod_cast hAB
    have h2 : (B.card : ℤ) ≤ n.sqrt := by exact_mod_cast (show B.card ≤ n.sqrt by simpa using card_le_univ B)
    have h3 : (n.sqrt : ℤ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
    have h4 := (hbnd A).2; have h5 := (hbnd B).1
    nlinarith
  have hcard : J.card = K.card := by
    rcases lt_trichotomy J.card K.card with h | h | h
    · exact (hlt_ne h hsum).elim
    · exact h
    · exact (hlt_ne h hsum.symm).elim
  have hsumVal : ∑ i ∈ J, (i.1 : ℤ) = ∑ i ∈ K, (i.1 : ℤ) := by
    simp only [tailSeq, sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at hsum; linarith
  exact ordConnected_eq_of_card_sum hJ hK hcard hsumVal

lemma sqrt_le_h (n : ℕ) : n.sqrt ≤ Erdos357.h n := by
  refine le_csSup ⟨n, ?_⟩ ⟨tailSeq n, ?_, ?_, tailSeq_hasDistinctSums n⟩
  · rintro k ⟨a, haRange, _, hsums⟩
    have hinj : Function.Injective a := fun i j hij => singleton_injective <| hsums
      (by simpa using (Set.ordConnected_singleton : Set.OrdConnected ({i} : Set (Fin k))))
      (by simpa using (Set.ordConnected_singleton : Set.OrdConnected ({j} : Set (Fin k)))) (by simp [hij])
    have hc := card_le_card (show univ.image a ⊆ Icc (1 : ℤ) n by
      intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact mem_Icc.2 (haRange ⟨i, rfl⟩))
    rw [card_image_of_injective _ hinj] at hc
    simpa [Int.card_Icc] using hc
  · rintro _ ⟨i, rfl⟩
    have h1 := Nat.sqrt_le_self n; have h2 := i.2
    simp only [tailSeq, Set.mem_Icc]; omega
  · intro i j hij; simp only [tailSeq]; have : i.1 ≤ j.1 := hij; omega

end OMA.E357

noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ) / Real.log (n : ℝ)

open Filter Asymptotics OMA.E357 in
theorem OMA.solution : Erdos357.erdos_357.variants.monotone.parts.ii.littleO_version.answer = OMA.answer →
    type_of% @Erdos357.erdos_357.variants.monotone.parts.ii.littleO_version := by
  intro h; rw [h]
  have hbig : (fun n : ℕ ↦ √(n : ℝ)) =O[atTop] (fun n ↦ (Erdos357.h n : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
    have h2 : √(n : ℝ) < (n.sqrt : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).2 <| by
      exact_mod_cast (show n < (n.sqrt + 1) ^ 2 by simpa [pow_two] using Nat.lt_succ_sqrt n)
    have h3 : (n.sqrt : ℝ) ≤ Erdos357.h n := by exact_mod_cast sqrt_le_h n
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (by nlinarith : √(n : ℝ) ≤ 2 * Erdos357.h n)
  have hlit : (fun n : ℕ ↦ √(n : ℝ) / Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
    have h1 : (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (isBigO_refl (fun n : ℕ ↦ √(n : ℝ)) atTop).mul_isLittleO h1
  exact hlit.trans_isBigO hbig
