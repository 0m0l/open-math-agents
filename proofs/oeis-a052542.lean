import OMAStatements.S_oeis_a052542

namespace P052542
open OMA.S_oeis_a052542

def V (m : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Composition m)).filter (fun c => ∀ p ∈ c.blocks, Odd p)).image
    Composition.blocks

lemma mem_V (m : ℕ) (l : List ℕ) : l ∈ V m ↔ (∀ x ∈ l, Odd x) ∧ l.sum = m := by
  unfold V
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hc, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨l, fun hx => (h1 _ hx).pos, h2⟩, h1, rfl⟩

def g (m : ℕ) : ℕ := ∑ l ∈ V m, 2 ^ l.length

lemma partA (m : ℕ) : ∑ l ∈ (V (m+1)).filter (fun l => l.head? = some 1), 2 ^ l.length
    = 2 * g m := by
  unfold g
  rw [Finset.mul_sum]
  apply Finset.sum_nbij' List.tail (List.cons 1) <;> rintro (_ | ⟨x, t⟩) <;>
    simp_all [mem_V, Nat.odd_iff, pow_succ] <;> omega

lemma partB (m : ℕ) : ∑ l ∈ (V (m+3)).filter (fun l => ¬ l.head? = some 1), 2 ^ l.length
    = g (m+1) := by
  unfold g
  apply Finset.sum_nbij' (List.modifyHead (fun x => x - 2)) (List.modifyHead (fun x => x + 2)) <;>
    rintro (_ | ⟨x, t⟩) <;> simp_all [mem_V, Nat.odd_iff] <;> omega

lemma key (k : ℕ) : a (k+1) = g (k+1) ∧ a (k+2) = g (k+2) := by
  induction k with
  | zero =>
    have : V 1 = {[1]} ∧ V 2 = {[1, 1]} := by
      constructor <;> ext (_ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩) <;> simp [mem_V, Nat.odd_iff] <;> omega
    simp [g, this]
    decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show a (k+1+2) = 2 * a (k+2) + a (k+1) from rfl, ih.1, ih.2, ← partA, ← partB]
    exact Finset.sum_filter_add_sum_filter_not _ _ _

end P052542

theorem OMA.solution : type_of% @OMA.S_oeis_a052542.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (P052542.key k).1.trans (Finset.sum_image fun x _ y _ => Composition.ext)
