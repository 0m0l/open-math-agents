import OMAReductions.R_oeis_a000959_R2
import Mathlib

/-!
# Certificates from the preceding diagonal of an absolute difference table
Credit: @connoranderson
-/

open Finset OMA.S_oeis_a000959
namespace OMA.R_oeis_a000959_R2_H1_R2

/-- If a weight occurs at its last maximum, every later weight is strictly less. -/
theorem last_peak (v : ℕ → ℤ) {t n : ℕ} (ht : t < n) :
    ∃ k, t ≤ k ∧ k < n ∧ v t ≤ v k ∧ ∀ j, k < j → j < n → v j < v k := by
  have hm : t ∈ Ico t n := mem_Ico.mpr ⟨le_rfl, ht⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image (Ico t n) v ⟨t,hm⟩
  let s := (Ico t n).filter fun j => v j = v u
  have hne : s.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  let k := s.max' hne
  obtain ⟨hki,he⟩ := mem_filter.mp (show k ∈ s from max'_mem s hne)
  obtain ⟨hkt,hkn⟩ := mem_Ico.mp hki
  refine ⟨k,hkt,hkn,(hmax t hm).trans_eq he.symm,?_⟩
  intro j hj hjn
  have hmem := mem_Ico.mpr (show t ≤ j ∧ j < n by omega)
  have hle := hmax j hmem
  by_contra! hn
  have hm' : j ∈ s := mem_filter.mpr ⟨hmem,by omega⟩
  exact hj.not_ge (le_max' s j hm')

/-- A nonconsecutive set of indices reserves disjoint pairs on the next
diagonal. The input on that next diagonal can have any nonnegative value. -/
theorem pack {v x : ℕ → ℤ} {s : Finset ℕ} {t n : ℕ}
    (hs : s ⊆ Ico (t+2) n) (hsep : ∀ j ∈ s, j+1 ∉ s)
    (hx : ∀ j ∈ Ico (t+2) (n+1), 0 ≤ x j)
    (hv : ∀ j ∈ s, v j ≤ x j + x (j+1)) :
    (∑ j ∈ s, v j) ≤ ∑ j ∈ Ico (t+2) (n+1), x j := by
  have hdis : Disjoint s (s.image Nat.succ) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    exact hsep i hi hj
  have hsub : s ∪ s.image Nat.succ ⊆ Ico (t+2) (n+1) := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · have := mem_Ico.mp (hs h)
      exact mem_Ico.mpr (by omega)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_Ico.mp (hs hi)
      exact mem_Ico.mpr (by omega)
  have hb := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hx i hi)
  rw [sum_union hdis, sum_image (Function.Injective.injOn Nat.succ_injective),
      ← sum_add_distrib] at hb
  exact (sum_le_sum hv).trans hb

/-- A certificate for the old diagonal works for every new input.
Only strict right-to-left maxima above the base allowance need witnesses. -/
theorem extension {v x : ℕ → ℤ} {n : ℕ}
    (hx : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ x j)
    (hstep : ∀ j, 1 ≤ j → j < n → x (j+1) = |x j - v j|)
    (hcert : ∀ k, 1 ≤ k → k < n → 2 < v k →
      (∀ j, k < j → j < n → v j < v k) →
      ∃ s : Finset ℕ, s ⊆ Ico (k+2) n ∧ (∀ j ∈ s, j+1 ∉ s) ∧
        v k ≤ 2 + ∑ j ∈ s, v j)
    {t : ℕ} (ht : 1 ≤ t) (htn : t < n) :
    x t ≤ 2 + ∑ j ∈ Ico (t+1) (n+1), x j := by
  obtain ⟨k,hkt,hk,hmax,hlt⟩ := last_peak v htn
  have hx' (j : ℕ) (hj : j ∈ Ico (t+2) (n+1)) : 0 ≤ x j := by
    have := mem_Ico.mp hj
    exact hx j (by omega) (by omega)
  have hv : v k ≤ 2 + ∑ j ∈ Ico (t+2) (n+1), x j := by
    by_cases h : v k ≤ 2
    · have hn := sum_nonneg (s := Ico (t+2) (n+1)) hx'
      omega
    obtain ⟨s,hsub,hsep,hcost⟩ := hcert k (by omega) hk (by omega) hlt
    refine hcost.trans (add_le_add_right (pack (hsub.trans
      (Ico_subset_Ico (by omega : t+2 ≤ k+2) le_rfl)) hsep hx' ?_) _)
    intro j hj
    have := mem_Ico.mp (hsub hj)
    rw [hstep j (by omega) (by omega)]
    have := neg_le_abs (x j - v j)
    omega
  have h := le_abs_self (x t - v t)
  rw [← hstep t ht htn] at h
  rw [sum_eq_sum_Ico_succ_bot (by omega : t+1 < n+1), show t+1+1 = t+2 by omega]
  omega

theorem old_diagonal {z : ℕ → ℤ} {t i : ℕ} (ht : 1 ≤ t) (hi : 1 ≤ i)
    (hc : let n := t+i
          let v := fun k => gilbreath z k (n-k)
          ∀ k, 1 ≤ k → k < n → 2 < v k →
            (∀ j, k < j → j < n → v j < v k) →
            ∃ s : Finset ℕ, s ⊆ Ico (k+2) n ∧ (∀ j ∈ s, j+1 ∉ s) ∧
              v k ≤ 2 + ∑ j ∈ s, v j) :
    gilbreath z t (i + 1) ≤
      2 + ∑ j ∈ range i, gilbreath z (t + 1 + j) (i - j) := by
  let n := t+i
  let v := fun k => gilbreath z k (n-k)
  let x := fun k => gilbreath z k (n+1-k)
  have hx : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ x j := by
    rintro (_|j) hj _
    · omega
    exact abs_nonneg _
  have hs : ∀ j, 1 ≤ j → j < n → x (j+1) = |x j - v j| := by
    intro j _ hj
    unfold x v
    rw [gilbreath, show n+1-(j+1) = n-j by omega, show n-j+1 = n+1-j by omega]
  have h := extension hx hs hc ht (show t < n by unfold n; omega)
  rw [sum_Ico_eq_sum_range, show n+1-(t+1) = i by unfold n; omega] at h
  unfold x at h
  rw [show n+1-t=i+1 by unfold n; omega] at h
  refine h.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show n+1-(t+1+j) = i-j by unfold n; omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem corner : ∀ t ∈ range 7, ∀ i ∈ range 7, 1 ≤ t → 1 ≤ i → t+i ≤ 6 →
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ range i, gilbreath (b 2) (t + 1 + j) (i - j) := by
  decide +kernel

/-- Strict record at the initial lucky gap. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let v := fun k : ℕ => gilbreath (b 2) k (n-k)
    2 < v 1 → (∀ j, 1 < j → j < n → v j < v 1) →
      ∃ s : Finset ℕ, s ⊆ Ico (1+2) n ∧ (∀ j ∈ s, j+1 ∉ s) ∧
        v 1 ≤ 2 + ∑ j ∈ s, v j

/-- Strict records from the first difference of the gaps onward. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let v := fun k : ℕ => gilbreath (b 2) k (n-k)
    ∀ k, 2 ≤ k → k < n → 2 < v k →
      (∀ j, k < j → j < n → v j < v k) →
      ∃ s : Finset ℕ, s ⊆ Ico (k+2) n ∧ (∀ j ∈ s, j+1 ∉ s) ∧
        v k ≤ 2 + ∑ j ∈ s, v j

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2.H1 := by
  intro h₁ h₂ t i ht hi
  by_cases hn : t+i ≤ 6
  · exact corner t (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) ht hi hn
  apply old_diagonal ht hi
  dsimp only
  intro k hk hkn hgt hrec
  by_cases h : k = 1
  · subst k
    exact h₁ (t+i) (by omega) hgt hrec
  · exact h₂ (t+i) (by omega) k (by omega) hkn hgt hrec

end OMA.R_oeis_a000959_R2_H1_R2
