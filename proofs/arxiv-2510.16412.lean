import OMAStatements.S_arxiv_2510_16412
import Mathlib

namespace A2510
open MeasureTheory Filter Topology Finset

noncomputable def G (M : ℕ → ℝ) (u : ℝ) : ℝ := u + ∑' k, max (u - M k) 0

theorem G_eq {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (N : ℕ) {u : ℝ} (hu : u ≤ N) :
    G M u = u + ∑ k ∈ range N, max (u - M k) 0 := by
  unfold G
  rw [tsum_eq_sum]
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  have : u ≤ M k := hu.trans ((Nat.cast_le.2 hk).trans (hM k))
  exact max_eq_right (by linarith)

theorem big (x y : ℝ) : ∃ N : ℕ, x ≤ N ∧ y ≤ N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max x y)
  exact ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩

theorem G_conv {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : G M (a * x + b * y) ≤ a * G M x + b * G M y := by
  obtain ⟨N, hx, hy⟩ := big x y
  have hxy : a * x + b * y ≤ N := by nlinarith
  rw [G_eq hM N hxy, G_eq hM N hx, G_eq hM N hy, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ k ∈ range N, max (a * x + b * y - M k) 0 ≤
      a * max (x - M k) 0 + b * max (y - M k) 0 := fun k _ => by
    apply max_le
    · have h3 : a * M k + b * M k = M k := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x - M k) 0) ha,
        mul_le_mul_of_nonneg_left (le_max_left (y - M k) 0) hb]
    · have := le_max_right (x - M k) 0
      have := le_max_right (y - M k) 0
      positivity
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib] at h2
  linarith

theorem G_mono {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) {x y : ℝ} (hxy : x ≤ y) :
    G M x ≤ G M y := by
  obtain ⟨N, hx, hy⟩ := big x y
  rw [G_eq hM N hx, G_eq hM N hy]
  have := Finset.sum_le_sum fun k (_ : k ∈ range N) =>
    max_le_max (show x - M k ≤ y - M k by linarith) (le_refl (0:ℝ))
  linarith

theorem G_ge (M : ℕ → ℝ) (u : ℝ) : u ≤ G M u :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => le_max_right _ _)

theorem G_zero {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) : G M 0 = 0 := by
  rw [G_eq hM 0 (by simp)]; simp

theorem G_lower {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) (K : ℕ) (u : ℝ) :
    u + ∑ k ∈ range K, (u - M k) ≤ G M u := by
  obtain ⟨N, hN1, hN2⟩ := big u K
  rw [G_eq hM N hN1]
  have hK : K ≤ N := by exact_mod_cast hN2
  have h1 : ∑ k ∈ range K, (u - M k) ≤ ∑ k ∈ range K, max (u - M k) 0 :=
    Finset.sum_le_sum fun k _ => le_max_left _ _
  have h2 : ∑ k ∈ range K, max (u - M k) 0 ≤ ∑ k ∈ range N, max (u - M k) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun _ _ _ => le_max_right _ _)
  linarith

theorem G_super {M : ℕ → ℝ} (hM : ∀ k : ℕ, (k : ℝ) ≤ M k) :
    Tendsto (fun u => G M u / u) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (max 1 |∑ k ∈ range K, M k|)] with u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hS : ∑ k ∈ range K, M k ≤ u := (le_abs_self _).trans ((le_max_right _ _).trans hu)
  have h1 := G_lower hM K u
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hK (show (0:ℝ) ≤ u by linarith)]

end A2510

open A2510 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412.main := by
  intro α _ μ f hf hf0 h hY hI κ hκ
  obtain ⟨hconv, hmono, h0, hsup⟩ := hY
  have hnn : ∀ t, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have := hmono (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 ht) ht
    rwa [h0] at this
  have hHm : Measurable (fun x => h (f x)) := by
    have hm : Monotone (fun t => h (max t 0)) := fun a b hab =>
      hmono (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
        (max_le_max hab le_rfl)
    have : (fun x => h (f x)) = (fun t => h (max t 0)) ∘ f :=
      funext fun x => by simp [max_eq_left (hf0 x)]
    rw [this]; exact hm.measurable.comp hf
  have hbd : ∀ (r : ℝ), 0 ≤ r → ∀ x, ENNReal.ofReal (max (h (f x) - r) 0) ≤
      ENNReal.ofReal (h (f x)) := fun r hr x =>
    ENNReal.ofReal_le_ofReal (max_le (by linarith) (hnn _ (hf0 x)))
  have hJ : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (max (h (f x) - n) 0) ∂μ)
      atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun (n : ℕ) x => ENNReal.ofReal (max (h (f x) - n) 0)) (f := fun _ => 0)
      (fun x => ENNReal.ofReal (h (f x)))
      (fun n => ENNReal.measurable_ofReal.comp ((hHm.sub_const _).max measurable_const))
      (fun n => Filter.Eventually.of_forall fun x => hbd n (Nat.cast_nonneg n) x)
      hI.ne
      (Filter.Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈h (f x)⌉₊] with n hn
        have : h (f x) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        simp [max_eq_right (show h (f x) - n ≤ 0 by linarith)])
    simpa using this
  have hchoose : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∫⁻ x, ENNReal.ofReal (max (h (f x) - n) 0) ∂μ ≤
      ENNReal.ofReal (κ - 1) * (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) * 2⁻¹ ^ (k + 1) := by
    intro k
    by_cases hc : ENNReal.ofReal (κ - 1) * (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) = 0
    · have hI0 : (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) = 0 := by
        rcases mul_eq_zero.1 hc with h1 | h1
        · exfalso; rw [ENNReal.ofReal_eq_zero] at h1; linarith
        · exact h1
      refine ⟨k, le_rfl, ?_⟩
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ :=
            lintegral_mono fun x => hbd k (Nat.cast_nonneg k) x
        _ = 0 := hI0
        _ ≤ _ := bot_le
    · have hpos : 0 < ENNReal.ofReal (κ - 1) * (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) * 2⁻¹ ^ (k + 1) :=
        ENNReal.mul_pos hc (by simp)
      obtain ⟨n, hn⟩ := ((hJ.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop k)).exists
      exact ⟨n, hn.2, hn.1.le⟩
  choose M hMk hMJ using hchoose
  have hM' : ∀ k : ℕ, (k : ℝ) ≤ (M k : ℝ) := fun k => by exact_mod_cast hMk k
  refine ⟨fun t => G (fun k => (M k : ℝ)) (h t), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    calc G _ (h (a * x + b * y)) ≤ G _ (a * h x + b * h y) := G_mono hM' h1
      _ ≤ a * G _ (h x) + b * G _ (h y) := G_conv hM' _ _ _ _ ha hb hab
  · intro x hx y hy hxy; exact G_mono hM' (hmono hx hy hxy)
  · simp only [h0, G_zero hM']
  · refine tendsto_atTop_mono' atTop ?_ hsup
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_le_div_of_nonneg_right (G_ge _ _) hs.le
  · have hh : Tendsto h atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [hsup.eventually_ge_atTop 1, eventually_gt_atTop 0] with s h1 h2
      rw [le_div_iff₀ h2] at h1; simpa using h1
    exact (G_super hM').comp hh
  · have hpt : ∀ x, ENNReal.ofReal (G (fun k => (M k : ℝ)) (h (f x))) ≤
        ENNReal.ofReal (h (f x)) + ∑' k, ENNReal.ofReal (max (h (f x) - M k) 0) := by
      intro x
      obtain ⟨N, hN, -⟩ := big (h (f x)) 0
      rw [G_eq hM' N hN]
      calc ENNReal.ofReal (h (f x) + ∑ k ∈ Finset.range N, max (h (f x) - (M k : ℝ)) 0)
          ≤ ENNReal.ofReal (h (f x)) +
              ENNReal.ofReal (∑ k ∈ Finset.range N, max (h (f x) - (M k : ℝ)) 0) :=
            ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (h (f x)) +
              ∑ k ∈ Finset.range N, ENNReal.ofReal (max (h (f x) - (M k : ℝ)) 0) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => le_max_right _ _)]
        _ ≤ _ := add_le_add_right (ENNReal.sum_le_tsum _) _
    calc ∫⁻ x, ENNReal.ofReal (G (fun k => (M k : ℝ)) (h (f x))) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (h (f x)) +
            ∑' k, ENNReal.ofReal (max (h (f x) - M k) 0)) ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) +
            ∑' k, ∫⁻ x, ENNReal.ofReal (max (h (f x) - M k) 0) ∂μ := by
          rw [lintegral_add_left (show Measurable fun x => ENNReal.ofReal (h (f x)) from
            ENNReal.measurable_ofReal.comp hHm), lintegral_tsum (fun k =>
            (show Measurable fun x => ENNReal.ofReal (max (h (f x) - (M k : ℝ)) 0) from
              ENNReal.measurable_ofReal.comp ((hHm.sub_const _).max measurable_const)).aemeasurable)]
      _ ≤ (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) + ∑' k : ℕ, ENNReal.ofReal (κ - 1) *
            (∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ) * 2⁻¹ ^ (k + 1) := by
          gcongr with k; exact hMJ k
      _ = ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
            inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          have : ENNReal.ofReal κ = 1 + ENNReal.ofReal (κ - 1) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
            congr 1; ring
          rw [this, add_mul, one_mul]
