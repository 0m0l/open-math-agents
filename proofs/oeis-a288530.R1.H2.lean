import OMAReductions.R_oeis_a288530_R1

-- Step oeis-a288530.R1.H2: T(n, n) = n. Term tri n + j (tri n = n(n+1)/2, j ≤ n) sits at cell
-- (n, n - j). When (n, n) is filled, the earlier cells are (m, m - j) with m < n, and the only ones on
-- a line through (n, n) are the diagonal cells (m, m), m < n, carrying T(m, m) = m by induction; so
-- T(n, n) = mex {0, ..., n - 1} = n.

namespace OMA.A288530

open OMA.S_oeis_a288530

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma tri_mono {m n : ℕ} (h : m ≤ n) : tri m ≤ tri n := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

lemma tri_lt {m n : ℕ} (h : m < n) : tri m < tri n := by
  have h1 := tri_mono (show m + 1 ≤ n by omega)
  rw [tri_succ] at h1
  omega

lemma pos_succ (t : ℕ) : pos (t + 1) =
    if 0 < (pos t).2 then ((pos t).1, (pos t).2 - 1) else ((pos t).1 + 1, (pos t).1 + 1) := rfl

lemma pos_row (n : ℕ) : ∀ j ≤ n, pos (tri n + j) = (n, n - j) := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    have h0 : pos (tri (n + 1)) = (n + 1, n + 1) := by
      rw [tri_succ, show tri n + (n + 1) = (tri n + n) + 1 by ring, pos_succ, ih n le_rfl]
      simp
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ihj =>
      have hprev := ihj (by omega)
      rw [show tri (n + 1) + (j + 1) = (tri (n + 1) + j) + 1 by ring, pos_succ, hprev]
      simp only
      rw [if_pos (by omega)]
      congr 1

lemma decomp (s : ℕ) : ∃ m j, j ≤ m ∧ s = tri m + j := by
  induction s with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ s ih =>
    obtain ⟨m, j, hj, rfl⟩ := ih
    rcases Nat.lt_or_ge j m with h | h
    · exact ⟨m, j + 1, h, by ring⟩
    · refine ⟨m + 1, 0, Nat.zero_le _, ?_⟩
      rw [tri_succ]
      omega

lemma mem_terms (t : ℕ) (e : (ℕ × ℕ) × ℕ) : e ∈ terms t ↔ ∃ s < t, e = (pos s, a s) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    rw [show terms (t + 1) = (pos t, a t) :: terms t from rfl, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨t, by omega, h⟩
      · exact ⟨s, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact Or.inr ⟨s, hlt, h⟩
      · subst heq
        exact Or.inl h

lemma mex_range (n : ℕ) : mex (Finset.range n) = n := by
  unfold mex
  rw [Nat.find_eq_iff]
  simp

lemma T_diag_eq (m : ℕ) : T m m = a (tri m) := by
  simp [T, tri]

lemma diag (n : ℕ) : T n n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [T_diag_eq]
    show next (terms (tri n)) (pos (tri n)) = n
    have hp : pos (tri n) = (n, n) := by simpa using pos_row n 0 (Nat.zero_le _)
    rw [hp]
    unfold next
    have hset : (((terms (tri n)).filter fun e => decide (onLine e.1 (n, n))).map
        Prod.snd).toFinset = Finset.range n := by
      ext x
      rw [List.mem_toFinset, List.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [List.mem_filter, mem_terms, decide_eq_true_eq] at he
        obtain ⟨⟨s, hs, rfl⟩, hon⟩ := he
        obtain ⟨m, j, hj, rfl⟩ := decomp s
        have hmn : m < n := by
          by_contra hc
          push_neg at hc
          have := tri_mono hc
          omega
        rw [pos_row m j hj] at hon
        simp only [onLine] at hon
        have hj0 : j = 0 := by omega
        subst hj0
        have hm := ih m hmn
        rw [T_diag_eq] at hm
        show a (tri m + 0) < n
        rw [add_zero, hm]
        exact hmn
      · intro hx
        refine ⟨(pos (tri x), a (tri x)), ?_, ?_⟩
        · rw [List.mem_filter, mem_terms, decide_eq_true_eq]
          refine ⟨⟨tri x, tri_lt hx, rfl⟩, ?_⟩
          have hpx : pos (tri x) = (x, x) := by simpa using pos_row x 0 (Nat.zero_le _)
          rw [hpx]
          simp only [onLine]
          omega
        · have hx' := ih x hx
          rw [T_diag_eq] at hx'
          exact hx'
    rw [hset, mex_range]

end OMA.A288530

theorem OMA.solution : OMA.R_oeis_a288530_R1.H2 := by
  unfold OMA.R_oeis_a288530_R1.H2
  exact OMA.A288530.diag
