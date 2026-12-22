import OMAStatements.S_mo_282872
import Mathlib

open Finset

theorem OMA.gen282872 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : ι → κ → ℝ)
    (hcol : ∀ c d, ∑ i, V i c * V i d = if c = d then 1 else 0)
    (hrow : ∀ i j, ∑ c, V i c * V j c = if i = j then 1 else 0)
    (Q : Finset κ) :
    OMA.S_mo_282872.ProjectionBounds (fun i j => ∑ c ∈ Q, V i c * V j c) := by
  have hdiag : ∀ i, 0 ≤ ∑ c ∈ Q, V i c * V i c ∧ ∑ c ∈ Q, V i c * V i c ≤ 1 := by
    intro i
    refine ⟨Finset.sum_nonneg (fun c _ => mul_self_nonneg _), ?_⟩
    have h := hrow i i
    rw [if_pos rfl] at h
    rw [← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => mul_self_nonneg _)
  refine ⟨?_, ?_, hdiag, ?_⟩
  · ext i j
    exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)
  · ext i k
    change ∑ j, (∑ c ∈ Q, V i c * V j c) * (∑ d ∈ Q, V j d * V k d) = ∑ c ∈ Q, V i c * V k c
    have : ∀ j, (∑ c ∈ Q, V i c * V j c) * (∑ d ∈ Q, V j d * V k d)
        = ∑ c ∈ Q, ∑ d ∈ Q, V i c * V k d * (V j c * V j d) := by
      intro j
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by ring))
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol]
    simp [hc]
  · intro i j hij
    set a := ∑ c ∈ Q, V i c * V i c with ha
    set b := ∑ c ∈ Q, V j c * V j c with hb
    set p := ∑ c ∈ Q, V i c * V j c with hp
    have hai := hdiag i
    have hbj := hdiag j
    rw [← ha] at hai
    rw [← hb] at hbj
    have cs1 : p ^ 2 ≤ a * b := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Q (V i) (V j)
      simpa [ha, hb, hp, sq] using this
    have hsplit : ∀ f : κ → ℝ, ∑ c, f c = ∑ c ∈ Q, f c + ∑ c ∈ Qᶜ, f c := by
      intro f
      rw [Finset.sum_add_sum_compl]
    have e1 : 1 - a = ∑ c ∈ Qᶜ, V i c * V i c := by
      have h := hrow i i
      rw [if_pos rfl, hsplit] at h
      linarith
    have e2 : 1 - b = ∑ c ∈ Qᶜ, V j c * V j c := by
      have h := hrow j j
      rw [if_pos rfl, hsplit] at h
      linarith
    have e3 : p = - ∑ c ∈ Qᶜ, V i c * V j c := by
      have h := hrow i j
      rw [if_neg hij, hsplit] at h
      linarith
    have cs2 : p ^ 2 ≤ (1 - a) * (1 - b) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Qᶜ (V i) (V j)
      rw [e1, e2, e3, neg_sq]
      simpa [sq] using this
    refine ⟨le_min cs1 cs2, ?_⟩
    have h1 : p ^ 2 * p ^ 2 ≤ (a * b) * ((1 - a) * (1 - b)) :=
      mul_le_mul cs1 cs2 (sq_nonneg _) (mul_nonneg hai.1 hbj.1)
    have h2 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have h3 : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
    have h4 : (a * (1 - a)) * (b * (1 - b)) ≤ 1 / 4 * (1 / 4) :=
      mul_le_mul h2 h3 (by nlinarith) (by norm_num)
    have h5 : p ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg p]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p + 1 / 2)]

theorem OMA.solution : type_of% @OMA.S_mo_282872.main := by
  intro n χ z hz h1 h2 Q
  have hs : ∀ c, Real.sqrt (z c) * Real.sqrt (z c) = z c :=
    fun c => Real.mul_self_sqrt (hz c).le
  have hA : ∀ c d, ∑ x, χ x c / Real.sqrt (z c) * (χ x d / Real.sqrt (z d))
      = if c = d then 1 else 0 := by
    intro c d
    have e : ∑ x, χ x c / Real.sqrt (z c) * (χ x d / Real.sqrt (z d))
        = (∑ x, χ x c * χ x d) / (Real.sqrt (z c) * Real.sqrt (z d)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun x _ => div_mul_div_comm _ _ _ _)
    rw [e, h1]
    split_ifs with hcd
    · subst hcd
      rw [hs c]
      exact div_self (hz c).ne'
    · exact zero_div _
  have hB : ∀ μ ν, ∑ c, χ μ c / Real.sqrt (z c) * (χ ν c / Real.sqrt (z c))
      = if μ = ν then 1 else 0 := by
    intro μ ν
    rw [← h2 μ ν]
    exact Finset.sum_congr rfl (fun c _ => by rw [div_mul_div_comm, hs c])
  constructor
  · have key := OMA.gen282872 (fun μ c => χ μ c / Real.sqrt (z c)) hA hB Q
    have hf : (fun μ ν => ∑ c ∈ Q, χ μ c * χ ν c / z c)
        = fun μ ν => ∑ c ∈ Q, χ μ c / Real.sqrt (z c) * (χ ν c / Real.sqrt (z c)) := by
      funext μ ν
      exact Finset.sum_congr rfl (fun c _ => by rw [div_mul_div_comm, hs c])
    rw [hf]
    exact key
  · have key := OMA.gen282872 (fun c μ => χ μ c / Real.sqrt (z c)) hB hA Q
    have hf : (fun c d => (∑ μ ∈ Q, χ μ c * χ μ d) / (Real.sqrt (z c) * Real.sqrt (z d)))
        = fun c d => ∑ μ ∈ Q, χ μ c / Real.sqrt (z c) * (χ μ d / Real.sqrt (z d)) := by
      funext c d
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun x _ => (div_mul_div_comm _ _ _ _).symm)
    rw [hf]
    exact key
