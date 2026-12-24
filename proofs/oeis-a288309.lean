import OMAStatements.S_oeis_a288309

-- Original Lean proof by @jleguina.

open OMA.S_oeis_a288309

private def pairs : List ℕ → ℕ
  | 0 :: 0 :: w => pairs w + 1
  | _ :: w => pairs w
  | [] => 0

private lemma scan : ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (∀ d ∈ step w, d ≤ 1) ∧
    (step w).length = w.length + 2 * (w.count 1 + pairs w) ∧
    (step w).count 1 = 2 * w.count 1 + pairs w ∧
    pairs (0 :: step w) + pairs w + w.count 1 = w.length
  | [], _ => by simp [step, pairs]
  | [0], _ => by decide
  | 0 :: 0 :: w, h | 0 :: 1 :: w, h | 1 :: w, h => by
    obtain ⟨hb, hl, ho, hp⟩ := scan w (fun d hd => h d (by simp [hd]))
    simp [step, pairs, hl, ho]
    exact ⟨hb, by omega⟩
  | 0 :: (k + 2) :: w, h | (k + 2) :: w, h => by
    have := h (k + 2) (by simp)
    omega

private lemma next (n : ℕ) : iter (n + 1) = step (iter n) :=
  Function.iterate_succ_apply' ..

private lemma valid : ∀ n : ℕ, (∀ d ∈ iter n, d ≤ 1) ∧ ∃ t, iter n = 0 :: 0 :: t
  | 0 => ⟨by simp [iter], [], rfl⟩
  | n + 1 => by
    obtain ⟨hb, t, ht⟩ := valid n
    rw [next]
    exact ⟨(scan _ hb).1, 1 :: 0 :: step t, by rw [ht]; rfl⟩

private lemma stats (n : ℕ) :
    let w := iter n
    let v := iter (n + 1)
    v.length = w.length + 2 * (w.count 1 + pairs w) ∧
    v.count 1 = 2 * w.count 1 + pairs w ∧
    pairs v + pairs w + w.count 1 = w.length := by
  obtain ⟨hb, t, ht⟩ := valid n
  have h : pairs (0 :: step (iter n)) = pairs (step (iter n)) := by rw [ht]; rfl
  simpa only [next, h] using (scan _ hb).2

theorem OMA.solution : type_of% @OMA.S_oeis_a288309.main := by
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  match n with
  | 0 | 1 | 2 => rfl
  | k + 3 =>
    rw [A, ← ih (k + 2) (by omega), ← ih (k + 1) (by omega), ← ih k (by omega)]
    have := stats k
    have h1 := stats (k + 1)
    have h2 := stats (k + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2
    omega
