import OMAStatements.S_oeis_a138159
import Mathlib

/-! Proof. (1) An occurrence `i < j < k` of 321 is determined by its middle position `j` together with
a position `i < j` with `p i > p j` (counted by `L[j]`) and a position `k > j` with `p k < p j`
(counted by `R[j]`); grouping the occurrences by `j` gives `Σ_j L[j] R[j]`.
(2) Split the `i` positions left of `i` by whether their value is below `p i`: `i = A + L[i]`, where
`A` counts the left positions with smaller value. Split the `p i` positions whose value is below
`p i` (a bijection onto the values `< p i`) by side: `p i = A + R[i]`. Hence `R[i] + i = p i + L[i]`,
and adding one to positions and values gives the stated form. -/

namespace OMA.P138159

open OMA.S_oeis_a138159 Finset

theorem part1 {n : ℕ} (p : Equiv.Perm (Fin n)) : occ321 p = ∑ i, L p i * R p i := by
  unfold occ321
  rw [card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun j _ => ?_)
  rw [L, R, ← card_product]
  refine card_bij' (fun t _ => (t.1, t.2.2)) (fun x _ => (x.1, j, x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ht
    simp at ht
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := ht
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩ := hx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨h1, h2, h3, h4⟩, by trivial⟩
  · rintro ⟨a, b, c⟩ ht
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [ht.2]
  · intro x _
    rfl

theorem part2 {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    R p i + i.val = (p i).val + L p i := by
  have hlt : (univ.filter (fun j => j < i)).card = i.val := by
    rw [show univ.filter (fun j => j < i) = Iio i by ext; simp, Fin.card_Iio]
  have hp : (univ.filter (fun j => p j < p i)).card = (p i).val := by
    have h : (univ.filter (fun j => p j < p i)).map p.toEmbedding =
        Iio (p i) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_Iio,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        exact ⟨p.symm x, by simpa using hx, by simp⟩
    rw [← card_map p.toEmbedding, h, Fin.card_Iio]
  have hs1 : (univ.filter (fun j => j < i)).card =
      (univ.filter (fun j => j < i ∧ p j < p i)).card + L p i := by
    rw [L, ← card_filter_add_card_filter_not
      (s := univ.filter (fun j => j < i)) (fun j => p j < p i),
      filter_filter, filter_filter]
    congr 2
    ext
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hj, hn⟩
      refine ⟨hj, lt_of_le_of_ne (not_lt.mp hn) ?_⟩
      intro he
      exact (ne_of_lt hj) (p.injective he.symm)
    · rintro ⟨hj, hl⟩
      exact ⟨hj, not_lt.mpr hl.le⟩
  have hs2 : (univ.filter (fun j => p j < p i)).card =
      (univ.filter (fun j => j < i ∧ p j < p i)).card + R p i := by
    rw [R, ← card_filter_add_card_filter_not
      (s := univ.filter (fun j => p j < p i)) (fun j => j < i),
      filter_filter, filter_filter]
    congr 2
    · ext
      simp [and_comm]
    · ext
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp', hn⟩
        refine ⟨lt_of_le_of_ne (not_lt.mp hn) ?_, hp'⟩
        rintro rfl
        exact lt_irrefl _ hp'
      · rintro ⟨hj, hp'⟩
        exact ⟨hp', not_lt.mpr hj.le⟩
  omega

end OMA.P138159

open OMA.S_oeis_a138159 OMA.P138159 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138159.main := fun n p =>
  ⟨part1 p, fun i => by have := part2 p i; omega⟩
