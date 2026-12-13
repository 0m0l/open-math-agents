import OMAStatements.S_oeis_a321612
import Mathlib.Tactic

-- Statement #6773, first proof #7031, shortening #177558. We retain
-- the reflection idea and the finite check; see also #7165 and #199819.
-- For k ≥ 32 the first two tests already conflict. In the band
-- n(n + 1) < k ≤ (n + 1)(n + 2), the two reflected indices b,c would
-- satisfy b ≤ n + 1 and c ≥ n-2. A single step is too short, two
-- steps are too long. At k = 31 the indices 4,2 just fit.
open OMA.S_oeis_a321612

private lemma bound {k : ℕ} (h : inTerms k) : k < 32 := by
  by_contra! hk
  have double (i : ℕ) : 2 * tri i = i * (i + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd
  have reflect (i : ℕ) (lo : k ≤ i * (i + 1)) (hi : i * (i + 1) < 2 * k) :
      ∃ b : ℕ, i * (i + 1) + b * (b + 1) = 2 * k := by
    have d := double i
    obtain ⟨⟨b, _⟩, e⟩ := h.2 ⟨tri i, by omega⟩ (by dsimp; omega)
      ⟨⟨i, by nlinarith⟩, rfl⟩
    change tri b = k - tri i at e
    exact ⟨b, by have := double b; omega⟩
  have step (n : ℕ) (hn : 5 ≤ n) : n * (n + 1) < k := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      by_contra! hi
      obtain ⟨b, u⟩ := reflect (n + 1) hi (by nlinarith)
      obtain ⟨c, v⟩ := reflect (n + 2) (by nlinarith) (by nlinarith)
      have hb : b ≤ n + 1 := by nlinarith
      have hc : n ≤ c + 2 := by
        obtain rfl | _ := hn.eq_or_lt <;> nlinarith
      have : c + 2 ≤ b := by nlinarith
      nlinarith
  have := step k (by omega)
  nlinarith

set_option maxRecDepth 4000 in
private lemma checked : ∀ k : Fin 32,
    inTerms k ↔ k.val ∈ ({2, 4, 6, 7, 9, 13, 16, 21, 31} : Set ℕ) := by
  simp only [inTerms, triangular, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a321612.main := by
  ext k
  by_cases h : k < 32
  · exact checked ⟨k, h⟩
  · exact iff_of_false (fun ht => by have := bound ht; omega) fun m => by simp at m; omega
