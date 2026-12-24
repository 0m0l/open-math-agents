import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

/-
Proves `OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3`:
Any list `l` of positive integers satisfying `P` splits at edges with `a + 1 ≠ 2 * b`
into contiguous geometric runs of the form `1 + 2^i * b` (read from right to left).
If every such run has length at most `A`, then `l.length ≤ (breaks + 1) * A`.
-/

private lemma helper
    (P : ℕ → Prop) (A : ℕ)
    (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A) :
    ∀ (rest : List ℕ) (x c : ℕ),
      0 < x → 1 ≤ c →
      (∀ p ∈ rest, 0 < p ∧ P p) →
      (∀ i < c, P (1 + 2 ^ i * (x - 1))) →
      (x :: rest).length + (c - 1) ≤
        ((((x :: rest).zip (x :: rest).tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A := by
  intro rest
  induction rest with
  | nil =>
    intro x c _ hc _ hrun
    have hle : c ≤ A := hA (x - 1) c hrun
    simp only [List.length_cons, List.length_nil, List.tail_cons, List.zip_nil_right,
      List.filter_nil, zero_add, one_mul]
    omega
  | cons y ys ih =>
    intro x c hx hc hrest hrun
    have hy : 0 < y := (hrest y (List.mem_cons_self ..)).1
    have hPy : P y := (hrest y (List.mem_cons_self ..)).2
    have hys : ∀ p ∈ ys, 0 < p ∧ P p := fun p hp => hrest p (List.mem_cons_of_mem y hp)
    have hzip : ((x :: y :: ys).zip (x :: y :: ys).tail) =
        (x, y) :: ((y :: ys).zip (y :: ys).tail) := by
      simp [List.tail_cons, List.zip_cons_cons]
    rw [hzip, List.filter_cons]
    by_cases he : x + 1 ≠ 2 * y
    · rw [if_pos (by simpa using he), List.length_cons]
      have hle : c ≤ A := hA (x - 1) c hrun
      have hrec := ih y 1 hy le_rfl hys (by
        intro i hi
        have : i = 0 := by omega
        subst this
        simpa [show 1 + (y - 1) = y by omega] using hPy)
      simp only [List.length_cons] at hrec ⊢
      rw [add_mul, one_mul]
      omega
    · rw [if_neg (by simpa using he)]
      have hxy : x + 1 = 2 * y := not_not.mp he
      have hrun' : ∀ i < c + 1, P (1 + 2 ^ i * (y - 1)) := by
        intro i hi
        cases i with
        | zero =>
          simpa [show 1 + (y - 1) = y by omega] using hPy
        | succ j =>
          have hj : 1 + 2 ^ (j + 1) * (y - 1) = 1 + 2 ^ j * (x - 1) := by
            have : 2 * (y - 1) = x - 1 := by omega
            rw [pow_succ, mul_assoc, this]
          rw [hj]
          exact hrun j (by omega)
      have hrec := ih y (c + 1) hy (by omega) hys hrun'
      simp only [List.length_cons] at hrec ⊢
      omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A hA l hl
  cases l with
  | nil => simp
  | cons x rest =>
    have hx : 0 < x := (hl x (List.mem_cons_self ..)).1
    have hPx : P x := (hl x (List.mem_cons_self ..)).2
    have hrest : ∀ p ∈ rest, 0 < p ∧ P p := fun p hp => hl p (List.mem_cons_of_mem x hp)
    have h := helper P A hA rest x 1 hx le_rfl hrest (by
      intro i hi
      have : i = 0 := by omega
      subst this
      simpa [show 1 + (x - 1) = x by omega] using hPx)
    simpa using h
