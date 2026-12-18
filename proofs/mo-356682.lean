import OMAStatements.S_mo_356682

open OMA.S_mo_356682
open Finset

namespace OMA.P_mo_356682

private lemma part1 :
    ∀ T ε L : ℝ, 0 < T → 0 < ε → ∃ K w : ℝ,
      1 < K ∧ L < K ∧ 0 < w ∧ w < 1 ∧ mixture 1 K w 0 = 1 ∧
      ∀ t ∈ Set.Icc 0 T, |mixture 1 K w t - Real.exp t| ≤ ε := by
  intro T ε L hT hε
  let K : ℝ := max 2 (L + 1)
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) (le_max_left 2 (L + 1))
  have hKL : L < K := lt_of_lt_of_le (by linarith) (le_max_right 2 (L + 1))
  have hKpos : 0 < K := by linarith
  let M : ℝ := Real.exp (K * T)
  have hMpos : 0 < M := Real.exp_pos _
  let w : ℝ := min (1 / 2) (ε / M)
  have hwpos : 0 < w := lt_min (by norm_num) (div_pos hε hMpos)
  have hwlt1 : w < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨K, w, hK1, hKL, hwpos, hwlt1, ?_, ?_⟩
  · simp [mixture]
  · intro t ht
    have hdiff : mixture 1 K w t - Real.exp t = w * (Real.exp (K * t) - Real.exp t) := by
      simp only [mixture, one_mul]
      ring
    rw [hdiff]
    have hle1 : Real.exp t ≤ Real.exp (K * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [ht.1]
    have hnonneg : 0 ≤ w * (Real.exp (K * t) - Real.exp t) :=
      mul_nonneg (le_of_lt hwpos) (sub_nonneg.mpr hle1)
    rw [abs_of_nonneg hnonneg]
    have hleM : Real.exp (K * t) - Real.exp t ≤ M := by
      have h1 : Real.exp (K * t) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hKpos))
      have h2 : 0 < Real.exp t := Real.exp_pos t
      linarith
    calc w * (Real.exp (K * t) - Real.exp t)
        ≤ w * M := mul_le_mul_of_nonneg_left hleM (le_of_lt hwpos)
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hMpos)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hMpos)

private lemma le_mixture_iff {r K w s y : ℝ} (hrK : r < K) (hs : 0 < s) :
    y ≤ mixture r K w s ↔ fraction r K s y ≤ w := by
  have hd : 0 < Real.exp (K * s) - Real.exp (r * s) := by
    rw [sub_pos]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hrK hs)
  rw [fraction, div_le_iff₀ hd, mixture]
  constructor <;> intro h <;> linarith

private lemma mixture_le_iff {r K w s y : ℝ} (hrK : r < K) (hs : 0 < s) :
    mixture r K w s ≤ y ↔ w ≤ fraction r K s y := by
  have hd : 0 < Real.exp (K * s) - Real.exp (r * s) := by
    rw [sub_pos]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hrK hs)
  rw [fraction, le_div_iff₀ hd, mixture]
  constructor <;> intro h <;> linarith

private lemma part2 :
    ∀ (T : Finset ℝ) (r K a b : ℝ) (lo hi : ℝ → ℝ),
      r < K → (∀ s ∈ T, 0 < s) →
      ((∃ w ∈ Set.Icc a b, observed T lo hi (mixture r K w)) ↔
        leastFraction T r K a lo ≤ b ∧
        ∀ s ∈ T, leastFraction T r K a lo ≤ fraction r K s (hi s)) := by
  intro T r K a b lo hi hrK hTpos
  constructor
  · rintro ⟨w, ⟨haw, hwb⟩, hobs⟩
    have hle : leastFraction T r K a lo ≤ w := by
      rw [leastFraction, Finset.max'_le_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haw
      · rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        exact (le_mixture_iff hrK (hTpos s hs)).mp (hobs s hs).1
    refine ⟨le_trans hle hwb, fun s hs => ?_⟩
    exact le_trans hle ((mixture_le_iff hrK (hTpos s hs)).mp (hobs s hs).2)
  · rintro ⟨hb, hhi⟩
    refine ⟨leastFraction T r K a lo, ⟨?_, hb⟩, ?_⟩
    · unfold leastFraction
      exact Finset.le_max' _ a (Finset.mem_insert_self a _)
    · intro s hs
      refine ⟨(le_mixture_iff hrK (hTpos s hs)).mpr ?_, (mixture_le_iff hrK (hTpos s hs)).mpr (hhi s hs)⟩
      unfold leastFraction
      exact Finset.le_max' _ (fraction r K s (lo s))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun s => fraction r K s (lo s)) hs))

private lemma part3 :
    ∀ (n : ℕ) (T : Finset ℕ) (δ Q : ℝ) (lo hi : ℕ → ℝ), 0 < δ →
      ((∃ k a : Fin n → ℝ, positiveDistinct k a ∧ hasLargest (fun i => Real.exp (δ*k i)) Q ∧
          observed T lo hi (fun j => ∑ i, a i * Real.exp ((j:ℝ)*δ*k i))) ↔
        ∃ q a : Fin n → ℝ, Function.Injective q ∧ (∀ i, 0 < a i ∧ 1 < q i) ∧
          hasLargest q Q ∧ observed T lo hi (fun j => ∑ i, a i * q i^j)) := by
  intro n T δ Q lo hi hδ
  have hδne : δ ≠ 0 := ne_of_gt hδ
  constructor
  · rintro ⟨k, a, ⟨hkinj, hpos⟩, hQ, hobs⟩
    refine ⟨fun i => Real.exp (δ * k i), a, ?_, ?_, hQ, ?_⟩
    · intro i j hij
      have h1 : δ * k i = δ * k j := Real.exp_injective hij
      exact hkinj (mul_left_cancel₀ hδne h1)
    · intro i
      exact ⟨(hpos i).1, Real.one_lt_exp_iff.mpr (mul_pos hδ (hpos i).2)⟩
    · intro j hj
      have hfun : (∑ i, a i * Real.exp (δ * k i) ^ j) = ∑ i, a i * Real.exp ((j : ℝ) * δ * k i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul, mul_assoc]
      dsimp only
      rw [hfun]
      exact hobs j hj
  · rintro ⟨q, a, hqinj, hpos, hQ, hobs⟩
    let k : Fin n → ℝ := fun i => Real.log (q i) / δ
    have hexp : ∀ i, Real.exp (δ * k i) = q i := by
      intro i
      dsimp only [k]
      rw [mul_div_cancel₀ _ hδne]
      exact Real.exp_log (lt_trans zero_lt_one (hpos i).2)
    refine ⟨k, a, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      have h1 : Real.exp (δ * k i) = Real.exp (δ * k j) := by rw [hij]
      rw [hexp i, hexp j] at h1
      exact hqinj h1
    · intro i
      exact ⟨(hpos i).1, div_pos (Real.log_pos (hpos i).2) hδ⟩
    · simpa only [hexp] using hQ
    · intro j hj
      have hfun : (∑ i, a i * Real.exp ((j : ℝ) * δ * k i)) = ∑ i, a i * q i ^ j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Real.exp_nat_mul, hexp i]
      dsimp only
      rw [hfun]
      exact hobs j hj

end OMA.P_mo_356682

theorem OMA.solution : type_of% @OMA.S_mo_356682.main :=
  ⟨OMA.P_mo_356682.part1, OMA.P_mo_356682.part2, OMA.P_mo_356682.part3⟩
