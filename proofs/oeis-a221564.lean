import OMAStatements.S_oeis_a221564

-- Source: https://oeis.org/A221564 (Andrew Howroyd's formula and observation on the top card).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/13681 (first proof by @rickmanelius).
-- Instead of decoding signed positions, deal the tail in triples. One pass
-- turns all the triples face up. A second pass undoes them in the same order.
open OMA.S_oeis_a221564 Function

private abbrev Card := ℕ × Bool
private def turn (x : Card) : Card := (x.1, !x.2)

private def BlockPass (n : ℕ) (xs ys : List Card) : Prop :=
  ∀ (h : Card) (t : List Card),
    move^[n] (h :: (xs ++ t)) = turn^[n] h :: (t ++ ys)

private lemma pushThree {n : ℕ} {xs ys : List Card} (p : BlockPass n xs ys) (u v w : Card) :
    BlockPass (n+1) (u :: v :: w :: xs) (turn w :: turn v :: turn u :: ys) := by
  intro h t
  have step (l : List Card) :
      move (h :: u :: v :: w :: l) = turn h :: (l ++ [turn w, turn v, turn u]) := by
    simp [move, turn, List.rotate_cons_succ]
  simp only [List.cons_append, iterate_succ_apply, step]
  rw [List.append_assoc, p, List.append_assoc]
  rfl

-- A whole block has a two-sided pass certificate. The first moved triple
-- alone witnesses that a nonempty face-down prefix cannot be restored.
private lemma deal (n : ℕ) (xs : List Card) (len : xs.length = 3*n)
    (down : ∀ x ∈ xs, x.2 = false) :
    ∃ ys, BlockPass n xs ys ∧ BlockPass n ys xs ∧ (0 < n → ∃ y ∈ ys, y.2 = true) := by
  induction n generalizing xs with
  | zero =>
    simp at len
    subst xs
    exact ⟨[], by simp [BlockPass], by simp [BlockPass], by simp⟩
  | succ n ih =>
    match xs with
    | [] | [_] | [_, _] => simp at len <;> omega
    | u :: v :: w :: zs =>
      obtain ⟨ys, f, g, _⟩ := ih zs (by simp at len; omega)
        (fun z hz => down z (by simp [hz]))
      refine ⟨_, pushThree f u v w, ?_, fun _ => ⟨turn w, by simp, ?_⟩⟩
      · simpa [turn] using pushThree g (turn w) (turn v) (turn u)
      · simp [turn, down w (by simp)]

theorem OMA.solution : type_of% @OMA.S_oeis_a221564.main := by
  intro k hk
  unfold a deck
  rw [List.range_succ_eq_map, List.map_cons]
  let h : Card := (0, false)
  let xs := ((List.range (3*k)).map Nat.succ).map (fun i => (i, false))
  change minimalPeriod move (h :: xs) = 2*k
  have len : xs.length = 3*k := by simp [xs]
  have down : ∀ x ∈ xs, x.2 = false := by simp [xs]
  obtain ⟨ys, f, g, _⟩ := deal k xs len down
  have period : IsPeriodicPt move (2*k) (h :: xs) := by
    have f' := f h []
    have g' := g (turn^[k] h) []
    simp only [List.append_nil, List.nil_append] at f' g'
    change move^[2*k] (h :: xs) = h :: xs
    rw [two_mul, iterate_add_apply, f', g', ← iterate_add_apply, ← two_mul,
        iterate_mul, iterate_fixed (show turn^[2] h = h by rfl)]
  let p := minimalPeriod move (h :: xs)
  have pos : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨2*k, by omega, period⟩
  have big : k < p := by
    by_contra! small
    obtain ⟨zs, step, _, up⟩ := deal p (xs.take (3*p)) (by simp [len]; omega)
      (fun x hx => down x (List.mem_of_mem_take hx))
    have e := step h (xs.drop (3*p))
    rw [List.take_append_drop, (show move^[p] (h :: xs) = h :: xs from
      isPeriodicPt_minimalPeriod move _)] at e
    obtain ⟨y, hy, face⟩ := up pos
    have mem : y ∈ xs := by rw [(List.cons.inj e).2]; simp [hy]
    exact Bool.false_ne_true ((down y mem).symm.trans face)
  obtain ⟨m, hm⟩ : p ∣ 2*k := period.minimalPeriod_dvd
  change p = 2*k
  have : m ≤ 1 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
    omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  rw [show m = 1 by omega, mul_one] at hm
  exact hm.symm
