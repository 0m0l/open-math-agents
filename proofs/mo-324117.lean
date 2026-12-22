import OMAStatements.S_mo_324117

namespace MO324117

open OMA.S_mo_324117

lemma run_nil (i : ℕ) : run [] i = [i] := rfl

lemma run_true (w : List Bool) (i : ℕ) : run (true :: w) i = run w (i + 1) := by
  simp [run]

lemma run_false (w : List Bool) (i : ℕ) : run (false :: w) i = i :: run w 1 := by
  simp [run]

lemma run_pos (w : List Bool) : ∀ i, 0 < i → ∀ x ∈ run w i, 0 < x := by
  induction w with
  | nil => intro i hi x hx; simp [run_nil] at hx; omega
  | cons l w ih =>
    intro i hi x hx
    cases l with
    | true => rw [run_true] at hx; exact ih (i + 1) (by omega) x hx
    | false =>
      rw [run_false] at hx
      rcases List.mem_cons.1 hx with h | h
      · omega
      · exact ih 1 (by omega) x h

lemma run_sum (w : List Bool) : ∀ i, (run w i).sum = w.length + i := by
  induction w with
  | nil => intro i; simp [run_nil]
  | cons l w ih =>
    intro i
    cases l with
    | true => rw [run_true, ih]; simp; omega
    | false => rw [run_false, List.sum_cons, ih]; simp; omega

lemma run_head (w : List Bool) : ∀ i, ∃ a rest, run w i = a :: rest ∧ i ≤ a := by
  induction w with
  | nil => intro i; exact ⟨i, [], rfl, le_refl _⟩
  | cons l w ih =>
    intro i
    cases l with
    | true =>
      obtain ⟨a, rest, h, ha⟩ := ih (i + 1)
      exact ⟨a, rest, by rw [run_true, h], by omega⟩
    | false => exact ⟨i, run w 1, run_false w i, le_refl _⟩

lemma run_inj (w : List Bool) : ∀ w' i, run w i = run w' i → w = w' := by
  induction w with
  | nil =>
    intro w' i h
    cases w' with
    | nil => rfl
    | cons l w' =>
      exfalso
      cases l with
      | true =>
        obtain ⟨a, rest, h1, ha⟩ := run_head w' (i + 1)
        rw [run_nil, run_true, h1] at h
        simp at h; omega
      | false =>
        obtain ⟨a, rest, h1, ha⟩ := run_head w' 1
        rw [run_nil, run_false, h1] at h
        simp at h
  | cons l w ih =>
    intro w' i h
    cases w' with
    | nil =>
      exfalso
      cases l with
      | true =>
        obtain ⟨a, rest, h1, ha⟩ := run_head w (i + 1)
        rw [run_nil, run_true, h1] at h
        simp at h; omega
      | false =>
        obtain ⟨a, rest, h1, ha⟩ := run_head w 1
        rw [run_nil, run_false, h1] at h
        simp at h
    | cons l' w' =>
      cases l with
      | true =>
        cases l' with
        | true =>
          rw [run_true, run_true] at h
          rw [ih w' (i + 1) h]
        | false =>
          exfalso
          obtain ⟨a, rest, h1, ha⟩ := run_head w (i + 1)
          rw [run_true, run_false, h1] at h
          simp at h; omega
      | false =>
        cases l' with
        | true =>
          exfalso
          obtain ⟨a, rest, h1, ha⟩ := run_head w' (i + 1)
          rw [run_false, run_true, h1] at h
          simp at h; omega
        | false =>
          rw [run_false, run_false] at h
          simp only [List.cons.injEq, true_and] at h
          rw [ih w' 1 h]

lemma run_replicate (w : List Bool) (k : ℕ) : ∀ i,
    run (List.replicate k true ++ w) i = run w (i + k) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [List.replicate_succ, List.cons_append, run_true, ih]
    congr 1; omega

lemma run_surj (c : List ℕ) : ∀ a i, (∀ x ∈ a :: c, 0 < x) → i ≤ a →
    ∃ w, run w i = a :: c := by
  induction c with
  | nil =>
    intro a i _ hia
    refine ⟨List.replicate (a - i) true ++ [], ?_⟩
    rw [run_replicate, run_nil]
    congr 2; omega
  | cons b c ih =>
    intro a i hpos hia
    have hb : 0 < b := hpos b (by simp)
    obtain ⟨w', hw'⟩ := ih b 1 (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hb
    refine ⟨List.replicate (a - i) true ++ (false :: w'), ?_⟩
    rw [run_replicate, run_false, hw']
    congr 1; omega

end MO324117

open MO324117

theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    refine ⟨run_pos w 1 (by omega), ?_⟩
    unfold OMA.S_mo_324117.f
    rw [run_sum, hw]
  · intro w _ w' _ h
    exact run_inj w w' 1 h
  · intro c hc
    simp only [Set.mem_setOf_eq] at hc
    obtain ⟨hpos, hsum⟩ := hc
    cases c with
    | nil => simp at hsum
    | cons a c =>
      have ha : 0 < a := hpos a (by simp)
      obtain ⟨w, hw⟩ := run_surj c a 1 hpos ha
      refine ⟨w, ?_, hw⟩
      simp only [Set.mem_setOf_eq]
      have := run_sum w 1
      rw [hw, hsum] at this
      omega
