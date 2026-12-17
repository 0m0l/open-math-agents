import OMAStatements.S_oeis_a277848
/- References:
N. J. A. Sloane, OEIS A217727, 2013, https://oeis.org/A217727
M. F. Hasler, OEIS A277848, 2016, https://oeis.org/A277848
-/

-- Problem: A277848: Index at which n occurs in A217727, or 0 if there is no such index.
-- Upstream: formal-conjectures statements/oeis-a277848.lean:0 (declaration OMA.S_oeis_a277848.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a277848

private noncomputable def current (n : ℕ) : ℕ := (terms n).headD 0

private noncomputable def candidate (n : ℕ) : ℕ := ⌊Real.log (current n : ℝ)⌋₊

private def Seen (x : ℕ) : Prop := ∃ n, x ∈ terms n

private theorem current_succ (n : ℕ) :
    current (n + 1) =
      if 2 ≤ candidate n ∧ candidate n ∉ terms n then candidate n else current n ^ 2 := by
  rfl

private theorem mem_terms_succ (x n : ℕ) :
    x ∈ terms (n + 1) ↔ x = current (n + 1) ∨ x ∈ terms n := by
  change x ∈ next (terms n) :: terms n ↔ x = next (terms n) ∨ x ∈ terms n
  exact List.mem_cons

private theorem seen_current {x : ℕ} (hx : Seen x) : ∃ n, current n = x := by
  obtain ⟨n, hn⟩ := hx
  induction n with
  | zero =>
    exact ⟨0, by simpa [terms, current, eq_comm] using hn⟩
  | succ n ih =>
    rcases (mem_terms_succ x n).mp hn with h | h
    · exact ⟨n + 1, h.symm⟩
    · exact ih h

private theorem mem_terms_mono {i j : ℕ} (h : i ≤ j) {x : ℕ}
    (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact (mem_terms_succ x j).mpr (Or.inr ih)

private theorem candidate_seen (n : ℕ) (h : 2 ≤ candidate n) : Seen (candidate n) := by
  by_cases hs : candidate n ∈ terms n
  · exact ⟨n, hs⟩
  · refine ⟨n + 1, (mem_terms_succ _ _).mpr (Or.inl ?_)⟩
    rw [current_succ, if_pos ⟨h, hs⟩]

private theorem current_ge (n : ℕ) : 2 ≤ current n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [current_succ]
    split
    · rename_i h
      exact h.1
    · have h := Nat.mul_le_mul_left (current n) ih
      nlinarith

private theorem current_not_bounded (B : ℕ) (hb : ∀ n, current n ≤ B) : False := by
  classical
  let first : ℕ → ℕ := fun x => if h : Seen x then Classical.choose h else 0
  let N := (Finset.range (B + 1)).sup first
  have hseen (x : ℕ) (hx : x ≤ B) (hs : Seen x) : x ∈ terms N := by
    have hN : first x ≤ N :=
      Finset.le_sup (f := first) (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
    apply mem_terms_mono hN
    simpa only [first, dif_pos hs] using Classical.choose_spec hs
  have hsquare (n : ℕ) (hn : N ≤ n) : current (n + 1) = current n ^ 2 := by
    rw [current_succ]
    split
    · rename_i h
      have heq : current (n + 1) = candidate n := by rw [current_succ, if_pos h]
      have hB : candidate n ≤ B := heq ▸ hb (n + 1)
      exact (h.2 (mem_terms_mono hn (hseen _ hB (candidate_seen n h.1)))).elim
    · rfl
  have hg (k : ℕ) : k ≤ current (N + k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [← Nat.add_assoc, hsquare (N + k) (by omega)]
      have hmul := Nat.mul_le_mul_left (current (N + k)) (current_ge (N + k))
      nlinarith [current_ge (N + k)]
  exact (Nat.not_succ_le_self B) ((hg (B + 1)).trans (hb _))

private theorem log_growth (n : ℕ) :
    Real.log (current (n + 1) : ℝ) ≤ 2 * Real.log (current n : ℝ) := by
  have hnonneg : 0 ≤ Real.log (current n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ current n by have := current_ge n; omega))
  rw [current_succ]
  split
  · rename_i h
    have hc : (0 : ℝ) < candidate n := by exact_mod_cast (show 0 < candidate n by omega)
    have hf : (candidate n : ℝ) ≤ Real.log (current n : ℝ) := Nat.floor_le hnonneg
    linarith [Real.log_le_sub_one_of_pos hc]
  · push_cast
    simp only [Real.log_pow, Nat.cast_ofNat, le_refl]

private theorem candidate_growth (n : ℕ) : candidate (n + 1) ≤ 2 * candidate n + 1 := by
  have hnonneg : 0 ≤ Real.log (current (n + 1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ current (n + 1) by
      have := current_ge (n + 1)
      omega))
  have hle : (candidate (n + 1) : ℝ) ≤ Real.log (current (n + 1) : ℝ) :=
    Nat.floor_le hnonneg
  have hlt : Real.log (current n : ℝ) < (candidate n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h : (candidate (n + 1) : ℝ) < (2 * (candidate n : ℝ) + 2) := by
    linarith [log_growth n]
  have hnat : candidate (n + 1) < 2 * candidate n + 2 := by exact_mod_cast h
  omega

private theorem candidate_not_bounded (R : ℝ)
    (h : ∀ n, (candidate n : ℝ) < R) : False := by
  apply current_not_bounded ⌊Real.exp (R + 1)⌋₊
  intro n
  have hpos : (0 : ℝ) < (current n : ℝ) := by
    exact_mod_cast (show 0 < current n by have := current_ge n; omega)
  have hlt : Real.log (current n : ℝ) < (candidate n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog : Real.log (current n : ℝ) < R + 1 := by linarith [h n]
  apply Nat.le_floor
  simpa only [Real.exp_log hpos] using (Real.exp_le_exp.mpr hlog.le)

theorem OMA.solution : type_of% @OMA.S_oeis_a277848.main := by
  intro m hm
  suffices hs : Seen m by
    obtain ⟨n, hn⟩ := seen_current hs
    exact ⟨n + 1, by omega, by simpa [a, current] using hn⟩
  by_contra hmissing
  have hlarge : (4 : ℝ) ≤ Real.exp (m : ℝ) := by
    calc
      4 ≤ Real.exp 1 * Real.exp 1 := by
        nlinarith [Real.exp_one_gt_two, sq_nonneg (Real.exp 1 - 2)]
      _ = Real.exp (1 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hm)
  have hgap : 2 * Real.exp (m : ℝ) + 1 < Real.exp ((m : ℝ) + 1) := by
    rw [Real.exp_add]
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (m : ℝ))
    linarith
  have havoid (n : ℕ) (hlo : Real.exp (m : ℝ) ≤ candidate n)
      (hhi : (candidate n : ℝ) < Real.exp ((m : ℝ) + 1)) : False := by
    have hc : 2 ≤ candidate n := by
      exact_mod_cast (show (2 : ℝ) ≤ candidate n by linarith)
    obtain ⟨j, hj⟩ := seen_current (candidate_seen n hc)
    have hlowlog := Real.log_le_log (Real.exp_pos _) hlo
    have huplog := Real.log_lt_log ((Real.exp_pos _).trans_le hlo) hhi
    rw [Real.log_exp] at hlowlog huplog
    have hcf : ⌊Real.log (candidate n : ℝ)⌋₊ = m := by
      apply le_antisymm
      · have hnonneg : 0 ≤ Real.log (candidate n : ℝ) :=
          (Nat.cast_nonneg m).trans hlowlog
        have hlt := (Nat.floor_le hnonneg).trans_lt huplog
        exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
      · exact Nat.le_floor hlowlog
    have hjc : candidate j = m := by simpa only [candidate, hj] using hcf
    have hs := candidate_seen j (show 2 ≤ candidate j by rwa [hjc])
    exact hmissing (hjc ▸ hs)
  apply candidate_not_bounded (Real.exp (m : ℝ))
  intro n
  induction n with
  | zero =>
    have hlog : Real.log 2 < 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hnonneg : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hle : (candidate 0 : ℝ) ≤ Real.log 2 := Nat.floor_le hnonneg
    linarith
  | succ n ih =>
    by_contra! hn
    have hg : (candidate (n + 1) : ℝ) ≤ 2 * (candidate n : ℝ) + 1 := by
      exact_mod_cast candidate_growth n
    apply havoid (n + 1) hn
    exact (hg.trans_lt (by linarith)).trans hgap
