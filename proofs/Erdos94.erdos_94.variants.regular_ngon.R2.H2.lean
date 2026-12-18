import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2

-- Step Erdos94.erdos_94.variants.regular_ngon.R2.H2: hypothesis H2 of reduction Erdos94.erdos_94.variants.regular_ngon.R2
-- Credit: @YevhenDiachenko0
-- H2 := for even n the regular n-gon has sum of squared distance multiplicities n^3/2 - 3n^2/4.
-- Proof (exact computation): the distance between vertices j, k < n is h(c) with
-- c = min(|j-k|, n-|j-k|) and h(c) = sqrt(2 - 2 cos(2 pi c / n)); h is injective on [0, n/2]
-- (cos is injective on [0, pi]), so the distances are h(1), ..., h(n/2), and the class c = m
-- contains 2n ordered pairs when 2m < n (n when 2m = n), i.e. multiplicity n (resp. n/2).
-- For n = 2(s+1) this gives s n^2 + (s+1)^2 = n^3/2 - 3n^2/4; n = 0 is the empty polygon.

open Finset

namespace OMA.E94R2

noncomputable def P (n : ℕ) : ℕ → EuclideanSpace ℝ (Fin 2) := fun k : ℕ =>
  !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

lemma regularNGon_eq (n : ℕ) : Erdos94.regularNGon n = (range n).image (P n) := rfl

lemma dist_P (n j k : ℕ) : dist (P n j) (P n k) =
    Real.sqrt (2 - 2 * Real.cos (2 * Real.pi * j / n - 2 * Real.pi * k / n)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [P, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * j / n), Real.sin_sq_add_cos_sq (2 * Real.pi * k / n)]

/-- chord length for the class `m` -/
noncomputable def h (n m : ℕ) : ℝ := Real.sqrt (2 - 2 * Real.cos (2 * Real.pi * m / n))

/-- distance class of the vertices `j` and `k` -/
def cl (n j k : ℕ) : ℕ := min (j - k + (k - j)) (n - (j - k + (k - j)))

lemma cos_sub_eq (n j k : ℕ) (hn : 0 < n) (hj : j < n) (hk : k < n) :
    Real.cos (2 * Real.pi * j / n - 2 * Real.pi * k / n) =
      Real.cos (2 * Real.pi * (cl n j k : ℕ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd : Real.cos (2 * Real.pi * j / n - 2 * Real.pi * k / n) =
      Real.cos (2 * Real.pi * ((j - k + (k - j) : ℕ) : ℝ) / n) := by
    rcases le_total k j with h | h
    · rw [show j - k + (k - j) = j - k by omega, Nat.cast_sub h]
      congr 1
      ring
    · rw [show j - k + (k - j) = k - j by omega, Nat.cast_sub h, ← Real.cos_neg]
      congr 1
      ring
  rw [hd]
  unfold cl
  have hdn : j - k + (k - j) ≤ n := by omega
  rcases le_total (j - k + (k - j)) (n - (j - k + (k - j))) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub hdn]
    rw [mul_sub, sub_div, mul_div_assoc (2 * Real.pi) (n : ℝ), div_self hn', mul_one,
      Real.cos_two_pi_sub]

lemma dist_cl (n j k : ℕ) (hn : 0 < n) (hj : j < n) (hk : k < n) :
    dist (P n j) (P n k) = h n (cl n j k) := by
  rw [dist_P, cos_sub_eq n j k hn hj hk]
  rfl

lemma h_inj (n a b : ℕ) (hn : 0 < n) (ha : 2 * a ≤ n) (hb : 2 * b ≤ n) (e : h n a = h n b) :
    a = b := by
  unfold h at e
  rw [Real.sqrt_inj (by nlinarith [Real.cos_le_one (2 * Real.pi * a / n)])
    (by nlinarith [Real.cos_le_one (2 * Real.pi * b / n)])] at e
  have hc : Real.cos (2 * Real.pi * a / n) = Real.cos (2 * Real.pi * b / n) := by linarith
  have hmem : ∀ c : ℕ, 2 * c ≤ n → 2 * Real.pi * c / n ∈ Set.Icc 0 Real.pi := by
    intro c hc2
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hnr]
    have : (2 * c : ℝ) ≤ n := by exact_mod_cast hc2
    nlinarith [Real.pi_pos]
  have key : (2 * Real.pi / n) * (a : ℝ) = (2 * Real.pi / n) * b := by
    have := Real.injOn_cos (hmem a ha) (hmem b hb) hc
    calc (2 * Real.pi / n) * (a : ℝ) = 2 * Real.pi * a / n := by ring
      _ = 2 * Real.pi * b / n := this
      _ = (2 * Real.pi / n) * b := by ring
  have hne : (2 * Real.pi / n) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact_mod_cast mul_left_cancel₀ hne key

lemma h_zero (n : ℕ) : h n 0 = 0 := by
  simp [h]

lemma P_injOn (n : ℕ) (hn : 0 < n) : Set.InjOn (P n) (range n : Set ℕ) := by
  intro j hj k hk e
  rw [coe_range, Set.mem_Iio] at hj hk
  have h0 : dist (P n j) (P n k) = 0 := by rw [e, dist_self]
  rw [dist_cl n j k hn hj hk, ← h_zero n] at h0
  have := h_inj n _ 0 hn (by unfold cl; omega) (by omega) h0
  unfold cl at this
  omega

lemma offDiag_image_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β)
    (hf : Set.InjOn f s) : (s.image f).offDiag = s.offDiag.image (Prod.map f f) := by
  ext ⟨x, y⟩
  simp only [mem_offDiag, mem_image, Prod.map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩
    exact ⟨a, b, ⟨ha, hb, fun h => hne (h ▸ rfl)⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hab (hf ha hb h)⟩

lemma distanceSet_eq (n : ℕ) (hn : 0 < n) :
    distanceSet (Erdos94.regularNGon n) = (Icc 1 (n / 2)).image (h n) := by
  rw [distanceSet, regularNGon_eq, offDiag_image_eq _ _ (P_injOn n hn), image_image]
  ext u
  simp only [mem_image, mem_offDiag, mem_range, mem_Icc, Prod.exists, Function.comp, Prod.map]
  constructor
  · rintro ⟨j, k, ⟨hj, hk, hne⟩, rfl⟩
    refine ⟨cl n j k, ⟨?_, ?_⟩, (dist_cl n j k hn hj hk).symm⟩
    · unfold cl; omega
    · unfold cl; omega
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨0, m, ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [dist_cl n 0 m hn (by omega) (by omega)]
    congr 1
    unfold cl
    omega

lemma count_cl (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n) :
    #((range n).offDiag.filter (fun pr : ℕ × ℕ => cl n pr.1 pr.2 = m)) =
      n * (if 2 * m < n then 2 else 1) := by
  have hrow : ∀ j ∈ range n,
      #((range n).filter (fun k => j ≠ k ∧ cl n j k = m)) = if 2 * m < n then 2 else 1 := by
    intro j hj
    rw [mem_range] at hj
    split_ifs with h2
    · rw [card_eq_two]
      refine ⟨if j + m < n then j + m else j + m - n, if m ≤ j then j - m else j + n - m, ?_, ?_⟩
      · split_ifs <;> omega
      · ext k
        rw [mem_filter, mem_range, mem_insert, mem_singleton]
        unfold cl
        split_ifs <;> omega
    · rw [card_eq_one]
      refine ⟨if j + m < n then j + m else j + m - n, ?_⟩
      ext k
      rw [mem_filter, mem_range, mem_singleton]
      unfold cl
      split_ifs <;> omega
  rw [show (range n).offDiag.filter (fun pr : ℕ × ℕ => cl n pr.1 pr.2 = m) =
      (range n ×ˢ range n).filter (fun pr : ℕ × ℕ => pr.1 ≠ pr.2 ∧ cl n pr.1 pr.2 = m) by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    tauto]
  calc _ = ∑ j ∈ range n, #((range n).filter (fun k => j ≠ k ∧ cl n j k = m)) := by
        rw [card_filter, sum_product]
        refine sum_congr rfl (fun j _ => ?_)
        rw [card_filter]
    _ = ∑ j ∈ range n, (if 2 * m < n then 2 else 1) := sum_congr rfl hrow
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

lemma card_filter_eq (n m : ℕ) (hn : 0 < n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n) :
    #((Erdos94.regularNGon n).offDiag.filter (fun pair => dist pair.1 pair.2 = h n m)) =
      n * (if 2 * m < n then 2 else 1) := by
  rw [regularNGon_eq, offDiag_image_eq _ _ (P_injOn n hn), filter_image, card_image_of_injOn]
  · rw [← count_cl n m hm1 hm2]
    congr 1
    apply filter_congr
    rintro ⟨j, k⟩ hjk
    simp only [mem_offDiag, mem_range] at hjk
    simp only [Prod.map]
    rw [dist_cl n j k hn hjk.1 hjk.2.1]
    constructor
    · intro e
      exact h_inj n _ _ hn (by unfold cl; omega) hm2 e
    · intro e
      rw [e]
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    simp only [coe_filter, Set.mem_ofPred_eq, mem_offDiag, mem_range] at hab hcd
    simp only [Prod.map, Prod.mk.injEq] at e
    have h1 := P_injOn n hn (by simp [hab.1.1]) (by simp [hcd.1.1]) e.1
    have h2 := P_injOn n hn (by simp [hab.1.2.1]) (by simp [hcd.1.2.1]) e.2
    rw [h1, h2]

theorem core (n : ℕ) (hn : 0 < n) :
    ∑ u ∈ distanceSet (Erdos94.regularNGon n),
      (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2 =
      ∑ m ∈ Icc 1 (n / 2), (((if 2 * m < n then n else m : ℕ)) : ℝ) ^ 2 := by
  rw [distanceSet_eq n hn, sum_image]
  · apply sum_congr rfl
    intro m hm
    rw [mem_Icc] at hm
    congr 2
    unfold distanceMultiplicity
    rw [card_filter_eq n m hn hm.1 (by omega)]
    split_ifs with h2 <;> omega
  · intro a ha b hb e
    rw [coe_Icc, Set.mem_Icc] at ha hb
    exact h_inj n a b hn (by omega) (by omega) e

end OMA.E94R2

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2.H2 := by
  intro n heven
  obtain ⟨t, rfl⟩ := heven
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Erdos94.regularNGon, distanceSet]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [OMA.E94R2.core _ (by omega)]
  have hs : (s + 1 + (s + 1)) / 2 = s + 1 := by omega
  rw [hs, sum_Icc_succ_top (by omega), if_neg (by omega),
    sum_congr rfl (g := fun _ => ((s + 1 + (s + 1) : ℕ) : ℝ) ^ 2)
      (fun m hm => by rw [mem_Icc] at hm; rw [if_pos (by omega)])]
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast
  ring
