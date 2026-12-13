import OMAStatements.S_oeis_a173239
import Mathlib

namespace OMA.Aux173239

open OMA.S_oeis_a173239

def addPart (k n : ℕ) (hk : 1 ≤ k) (σ : Nat.Partition n) : Nat.Partition (n + k) where
  parts := k ::ₘ σ.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with h | h
    · omega
    · exact σ.parts_pos h
  parts_sum := by
    rw [Multiset.sum_cons, σ.parts_sum]
    omega

theorem addPart_injective (k n : ℕ) (hk : 1 ≤ k) : Function.Injective (addPart k n hk) := by
  intro a b hab
  have h := congrArg Nat.Partition.parts hab
  have h' : k ::ₘ a.parts = k ::ₘ b.parts := h
  exact Nat.Partition.ext ((Multiset.cons_inj_right k).mp h')

theorem numParts_add (k n : ℕ) (hk : 1 ≤ k) : numParts k (n + k) = numParts k n + p n := by
  unfold numParts p
  have h1 : ∑ π : Nat.Partition (n + k), π.parts.count k =
      ∑ π ∈ Finset.univ.image (addPart k n hk), π.parts.count k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro π _ hπ
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hπ
    rw [Finset.mem_image]
    refine ⟨⟨π.parts.erase k, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
    · intro i hi
      exact π.parts_pos (Multiset.mem_of_mem_erase hi)
    · have h2 := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons, π.parts_sum] at h2
      omega
    · apply Nat.Partition.ext
      exact Multiset.cons_erase hmem
  rw [h1, Finset.sum_image (fun a _ b _ h => addPart_injective k n hk h)]
  have h3 : ∀ σ : Nat.Partition n,
      (addPart k n hk σ).parts.count k = σ.parts.count k + 1 := by
    intro σ
    show Multiset.count k (k ::ₘ σ.parts) = Multiset.count k σ.parts + 1
    rw [Multiset.count_cons_self]
  simp only [h3]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

theorem numParts_lt (k n : ℕ) (h : n < k) : numParts k n = 0 := by
  unfold numParts
  apply Finset.sum_eq_zero
  intro π _
  rw [Multiset.count_eq_zero]
  intro hmem
  have h2 := Nat.Partition.le_of_mem_parts hmem
  omega

theorem rowSum_step (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    rowSum k n = rowSum k (n - k) + p n := by
  unfold rowSum T
  have hdiv : n / k = (n - k) / k + 1 := by
    rw [← Nat.add_div_right (n - k) (by omega : 0 < k), Nat.sub_add_cancel hn]
  rw [hdiv, Finset.sum_range_succ', Nat.mul_zero, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : n - k * (j + 1) = n - k - k * j := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e]

theorem main_aux (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : rowSum k n = numParts k (n + k) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  rw [numParts_add k n hk]
  by_cases hn : n < k
  · rw [numParts_lt k n hn]
    unfold rowSum T
    rw [Nat.div_eq_of_lt hn]
    simp
  · have hn' : k ≤ n := by omega
    rw [rowSum_step k n hk hn', ih (n - k) (by omega), Nat.sub_add_cancel hn']

end OMA.Aux173239

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  intro k n hk
  exact OMA.Aux173239.main_aux k hk n
