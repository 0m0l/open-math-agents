-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_oeis_a099501_R1

/-! Finite witness table verification of `oeis-a099501.R1.H1` for `1 ≤ n ≤ 30`. -/

private def tbl : List (ℕ × List ℕ × ℕ) :=
[
  (1, [2], 1),
  (2, [8], 2),
  (3, [10, 12, 15], 30),
  (4, [18], 3),
  (5, [32], 4),
  (6, [40, 45], 30),
  (7, [50], 5),
  (8, [72], 6),
  (9, [98], 7),
  (10, [104, 117], 78),
  (11, [128], 8),
  (12, [162], 9),
  (13, [171, 180, 190], 1710),
  (14, [200], 10),
  (15, [242], 11),
  (16, [288], 12),
  (17, [294, 300], 210),
  (18, [338], 13),
  (19, [392], 14),
  (20, [406, 420, 435], 6090),
  (21, [450], 15),
  (22, [512], 16),
  (23, [539, 550], 385),
  (24, [578], 17),
  (25, [648], 18),
  (26, [722], 19),
  (27, [735, 750], 525),
  (28, [800], 20),
  (29, [882], 21),
  (30, [931, 950], 665)
]

private def okRow (n : ℕ) (r : ℕ × List ℕ × ℕ) : Bool :=
  let S := r.2.1.toFinset
  decide (r.1 = n ∧ 0 < S.card ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∏ x ∈ S, x = 2 * r.2.2 ^ 2)

private lemma htbl : ∀ i : Fin 30, okRow (i.1 + 1) (tbl[i.1]?.getD (0, [], 0)) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n hn30 hn1
  have hlt : n - 1 < 30 := by omega
  have hok := htbl ⟨n - 1, hlt⟩
  have hsub_eq : n - 1 + 1 = n := by omega
  rw [hsub_eq] at hok
  dsimp [okRow] at hok
  rw [decide_eq_true_eq] at hok
  rcases hok with ⟨_, hpos, hsub, hcard, hprod⟩
  exact ⟨_, Finset.card_pos.mp hpos, hsub, hcard, _, hprod⟩
