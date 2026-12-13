import OMAReductions.R_oeis_a357961_R1

/-!
# Step `oeis-a357961.R1.H1`

We certify the first `135` terms of `OMA.S_oeis_a357961` via `Nat.nth_count` (all values `≤ 145`)
and verify that every `1 ≤ n ≤ 100` returns to `n` along a cycle staying within `[1, 134]`.
-/

namespace A357961R1H1Proof

open OMA.S_oeis_a357961

private def vals : List ℕ :=
  [1, 2, 3, 5, 6, 7, 9, 8, 4, 10, 12, 13, 15, 17, 14, 18, 16, 11, 21, 22, 23, 25, 24, 20, 26, 28, 29, 31, 33, 27, 34, 30, 36, 32, 19, 38, 39, 41, 40, 37, 43, 45, 46, 47, 49, 44, 48, 42, 51, 53, 54, 55, 57, 56, 52, 58, 60, 61, 63, 65, 50, 62, 67, 64, 35, 68, 66, 69, 71, 73, 72, 70, 75, 77, 78, 79, 81, 76, 80, 74, 83, 85, 86, 87, 89, 88, 84, 90, 92, 93, 95, 97, 91, 98, 94, 100, 96, 82, 101, 103, 105, 104, 102, 107, 109, 110, 111, 113, 108, 112, 106, 115, 117, 118, 119, 121, 120, 116, 122, 124, 125, 127, 129, 99, 126, 131, 123, 133, 128, 59, 135, 134, 132, 130, 136]

private def ks : List ℕ :=
  [0, 1, 1, 1, 5, 5, 5, 5, 1, 5, 1, 8, 8, 8, 8, 8, 8, 8, 8, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 3, 38, 3, 3, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 2, 38, 38, 2, 38, 38, 38, 53, 38, 38, 1, 53, 1, 38, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 2, 53, 53, 2, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 9, 53]

private def termsC : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => vals.getD (k + 1) 0 :: termsC k

private def aC (n : ℕ) : ℕ := (termsC (n - 1)).headD 0

set_option maxRecDepth 65536 in
private lemma step_table :
    ∀ i : Fin 134,
      let l := termsC i.val
      let v := vals.getD (i.val + 1) 0
      0 < v ∧ v ∉ l ∧
        Nat.count (fun m => decide (0 < m ∧ m ∉ l) = true) v = weight (l.headD 0) - 1 := by
  decide

private lemma next_termsC {i : ℕ} (hi : i < 134) :
    next (termsC i) = vals.getD (i + 1) 0 := by
  classical
  obtain ⟨hpos, hmem, hcnt⟩ := step_table ⟨i, hi⟩
  dsimp only at hpos hmem hcnt
  unfold next
  have hcongr :
      Nat.count (fun m => 0 < m ∧ m ∉ termsC i) (vals.getD (i + 1) 0) =
        Nat.count (fun m => decide (0 < m ∧ m ∉ termsC i) = true) (vals.getD (i + 1) 0) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun m _ => ?_)
    simp
  rw [← hcnt, ← hcongr]
  exact Nat.nth_count ⟨hpos, hmem⟩

private lemma terms_eq_termsC : ∀ k ≤ 134, terms k = termsC k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [terms, termsC, terms_eq_termsC k (by omega), next_termsC (by omega)]

private lemma a_eq_aC {x : ℕ} (hx1 : 1 ≤ x) (hx134 : x ≤ 134) : a x = aC x := by
  unfold a aC
  rw [terms_eq_termsC (x - 1) (by omega)]

private def orbitOk : ℕ → ℕ → ℕ → Bool
  | 0, x, target => decide (x = target)
  | j + 1, x, target => decide (1 ≤ x ∧ x ≤ 134) && orbitOk j (aC x) target

private lemma iter_eq_of_orbitOk :
    ∀ j x target : ℕ, orbitOk j x target = true → a^[j] x = target
  | 0, x, target, h => by simpa [orbitOk] using h
  | j + 1, x, target, h => by
    simp only [orbitOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, a_eq_aC h.1.1 h.1.2]
    exact iter_eq_of_orbitOk j (aC x) target h.2

set_option maxRecDepth 65536 in
private lemma cycles_100 :
    ∀ n : Fin 101, 1 ≤ n.val →
      1 ≤ ks.getD n.val 0 ∧ orbitOk (ks.getD n.val 0) n.val n.val = true := by
  decide

end A357961R1H1Proof

theorem OMA.solution : OMA.R_oeis_a357961_R1.H1 := by
  intro n hhi hlo
  obtain ⟨hk, horb⟩ := A357961R1H1Proof.cycles_100 ⟨n, Nat.lt_succ_of_le hhi⟩ hlo
  exact ⟨A357961R1H1Proof.ks.getD n 0, hk,
    A357961R1H1Proof.iter_eq_of_orbitOk _ n n horb⟩
