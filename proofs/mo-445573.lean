import OMAStatements.S_mo_445573

namespace OMA.S_mo_445573
open Filter Topology

lemma ab_submul (m n : ℕ) : abundancy (m * n) ≤ abundancy m * abundancy n := by
  unfold abundancy
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_image_le_of_nonneg (fun u _ => by positivity)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  push_cast; rw [mul_inv]

lemma ab_lt (m n : ℕ) (hm : 0 < m) (hn : 1 < n) : abundancy m < abundancy (m * n) := by
  unfold abundancy
  have hsub : insert (m * n) m.divisors ⊆ (m * n).divisors := by
    intro d hd
    rw [Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · simp; omega
    · exact Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_right m n) hd
  have hnot : m * n ∉ m.divisors := by
    intro h
    have := Nat.divisor_le h
    have : m * 1 < m * n := Nat.mul_lt_mul_of_pos_left hn hm
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d : ℕ => ((d : ℝ))⁻¹) (fun _ _ _ => by positivity)
  rw [Finset.sum_insert hnot] at h1
  have : (0 : ℝ) < ((m * n : ℕ) : ℝ)⁻¹ := by
    have : 0 < m * n := by positivity
    positivity
  linarith

lemma ab_one : abundancy 1 = 1 := by simp [abundancy]

lemma key (m : ℕ) (hm : 0 < m) (h : ℝ) (h0 : 0 ≤ h) (K : ℕ) :
    countAt (1 + h / abundancy m) K - countAt 1 K ≤
      countAt (abundancy m + h) (m * K) - countAt (abundancy m) (m * K) := by
  classical
  have hA : 0 < abundancy m := by
    have := ab_lt 1 m one_pos
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have := ab_lt 1 m one_pos h1; rw [ab_one] at this; simp at this; linarith
    · have : m = 1 := by omega
      subst this; rw [ab_one]; norm_num
  unfold countAt
  set S1 := (Finset.Icc 1 K).filter (fun n => abundancy n ≤ 1 + h / abundancy m)
  set T1 := (Finset.Icc 1 K).filter (fun n => abundancy n ≤ 1)
  set S2 := (Finset.Icc 1 (m * K)).filter (fun n => abundancy n ≤ abundancy m + h)
  set T2 := (Finset.Icc 1 (m * K)).filter (fun n => abundancy n ≤ abundancy m)
  by_cases hh : 0 ≤ h
  · have hT1 : T1 ⊆ S1 := by
      intro n hn
      simp only [T1, S1, Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, hn.2.trans ?_⟩
      have : 0 ≤ h / abundancy m := div_nonneg hh hA.le
      linarith
    have hT2 : T2 ⊆ S2 := by
      intro n hn
      simp only [T2, S2, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, by linarith [hn.2]⟩
    have c1 := Finset.card_sdiff_of_subset hT1
    have c2 := Finset.card_sdiff_of_subset hT2
    have hle : (S1 \ T1).card ≤ (S2 \ T2).card := by
      refine Finset.card_le_card_of_injOn (fun n => m * n) ?_ ?_
      · intro n hn
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, S1, T1, S2, T2,
          Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hn ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
        have h5 := h4 ⟨h1, h2⟩
        have hn1 : 1 < n := by
          by_contra hc
          have : n = 1 := by omega
          subst this; rw [ab_one] at h5; linarith
        refine ⟨⟨⟨by nlinarith, Nat.mul_le_mul_left m h2⟩, ?_⟩, fun _ => ab_lt m n hm hn1⟩
        have := ab_submul m n
        have : abundancy m * abundancy n ≤ abundancy m * (1 + h / abundancy m) :=
          mul_le_mul_of_nonneg_left h3 hA.le
        rw [mul_add, mul_one, mul_div_cancel₀ _ hA.ne'] at this
        linarith
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hm hab
    have : (S1.card : ℝ) - T1.card = ((S1 \ T1).card : ℕ) := by
      rw [c1, Nat.cast_sub (Finset.card_le_card hT1)]
    have : (S2.card : ℝ) - T2.card = ((S2 \ T2).card : ℕ) := by
      rw [c2, Nat.cast_sub (Finset.card_le_card hT2)]
    have : (((S1 \ T1).card : ℕ) : ℝ) ≤ ((S2 \ T2).card : ℕ) := by exact_mod_cast hle
    linarith
  · exact absurd h0 hh

theorem abundancy_interval_bound : ∀ F : ℝ → ℝ, HasDistribution F → ∀ m : ℕ, 0 < m →
    ∀ h : ℝ, 0 < h → h < abundancy m / m →
    (F (1 + h / abundancy m) - F 1) / m ≤ F (abundancy m + h) - F (abundancy m) := by
  intro F hF m hm h hh _
  have hmK : Tendsto (fun K : ℕ => m * K) atTop atTop :=
    Filter.tendsto_atTop_mono (fun K => Nat.le_mul_of_pos_left K hm) tendsto_id
  have hu : Tendsto (fun K : ℕ => (countAt (1 + h / abundancy m) K - countAt 1 K) / ((m * K : ℕ) : ℝ))
      atTop (𝓝 ((F (1 + h / abundancy m) - F 1) / m)) := by
    have := ((hF (1 + h / abundancy m)).sub (hF 1)).div_const (m : ℝ)
    refine this.congr (fun K => ?_)
    push_cast
    rw [sub_div, sub_div, div_div, div_div, mul_comm (K : ℝ)]
  have hv : Tendsto (fun K : ℕ => (countAt (abundancy m + h) (m * K) - countAt (abundancy m) (m * K))
      / ((m * K : ℕ) : ℝ)) atTop (𝓝 (F (abundancy m + h) - F (abundancy m))) := by
    have := ((hF (abundancy m + h)).sub (hF (abundancy m))).comp hmK
    refine this.congr (fun K => ?_)
    simp only [Function.comp, sub_div]
  refine le_of_tendsto_of_tendsto' hu hv (fun K => ?_)
  exact div_le_div_of_nonneg_right (key m hm h hh.le K) (by positivity)

end OMA.S_mo_445573

theorem OMA.solution : type_of% @OMA.S_mo_445573.main := OMA.S_mo_445573.abundancy_interval_bound
