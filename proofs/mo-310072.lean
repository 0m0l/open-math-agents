import OMAStatements.S_mo_310072
import Mathlib

/-!
Sum the two degree indicators to count vertices. Weight them by their
degrees and apply the handshaking lemma to count edges.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b hb hd h3 h1
  have count : (∑ v : V, (1 : ℕ)) =
      ∑ v : V, ((if G.degree v = 3 then 1 else 0) + (if G.degree v = 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    rcases hd v with h | h <;> simp [h]
  have deg : (∑ v : V, G.degree v) =
      ∑ v : V, ((if G.degree v = 3 then 3 else 0) + (if G.degree v = 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    rcases hd v with h | h <;> simp [h]
  rw [G.sum_degrees_eq_twice_card_edges] at deg
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, mul_one] at count deg
  omega
