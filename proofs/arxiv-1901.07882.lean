import OMAStatements.S_arxiv_1901_07882
import Mathlib

/-!
Every term is odd, so an even-length sum cannot represent 3.
-/


theorem evenLength (n p q : ℕ) (hp : Odd p) (hq : Odd q) :
    (∑ i ∈ Finset.range (2 * n), (p + i * (q - p))) % 2 = 0 := by
  have ht (i : ℕ) : (p + i * (q - p)) % 2 = 1 :=
    Nat.odd_iff.1 (hp.add_even ((Nat.Odd.sub_odd hq hp).mul_left i))
  rw [Finset.sum_nat_mod]
  simp [ht]


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_07882.main) := by
  intro h
  obtain ⟨n, p, q, _, _, hp, _, hq, _, he⟩ := h 3 (by decide)
  have hm := evenLength n p q hp hq
  rw [← he] at hm
  contradiction
