import OMAStatements.S_oeis_a340801

-- Reduction oeis-a340801.R1 of A340801
-- Credit: @kimihiro64
-- The prime-prefix compression is described in upstream PR #124809's discussion.
-- Here explicit proper-divisor certificates verify complete terminating paths.

namespace OMA.R_oeis_a340801_R1
open OMA.S_oeis_a340801 (f)

private def ReachesOne (n : ℕ) : Prop := ∃ i : ℕ, f^[i] n = 1

private theorem reaches_trans {x y : ℕ} (h : ∃ i : ℕ, f^[i] x = y)
    (hy : ReachesOne y) : ReachesOne x := by
  rcases h with ⟨i, hi⟩
  rcases hy with ⟨j, hj⟩
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem step_back {x y : ℕ} (hx : f x = y) (hy : ReachesOne y) :
    ReachesOne x := by
  exact reaches_trans ⟨1, by simpa using hx⟩ hy

private theorem half_back {n : ℕ} (h : n % 2 = 0 ∨ ¬ n.Prime)
    (hnext : ReachesOne (n / 2)) : ReachesOne n := by
  by_cases he : n % 2 = 0
  · exact step_back (by simp [f, he]) hnext
  · have hc := h.resolve_left he
    have h₁ : f n = n - 1 := by simp [f, he, hc]
    have hm : (n - 1) % 2 = 0 := by omega
    have h₂ : f (n - 1) = n / 2 := by rw [f, if_pos hm]; omega
    exact step_back h₁ (step_back h₂ hnext)

private def trace (n endpoint : ℕ) : List ℕ → Bool
  | [] => decide (n = endpoint)
  | d :: ds =>
    decide (n % 2 = 0 ∨ (1 < d ∧ d < n ∧ n % d = 0)) && trace (n / 2) endpoint ds

private theorem trace_sound (ds : List ℕ) {n endpoint : ℕ}
    (h : trace n endpoint ds = true) (he : ReachesOne endpoint) : ReachesOne n := by
  induction ds generalizing n with
  | nil =>
    have hne : n = endpoint := by simpa [trace] using h
    simpa [hne] using he
  | cons d ds ih =>
    simp only [trace, Bool.and_eq_true, decide_eq_true_eq] at h
    apply half_back ?_ (ih h.2)
    rcases h.1 with h₀ | ⟨hd₁, hd₂, hd₃⟩
    · exact Or.inl h₀
    · right
      intro hprime
      rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd₃) with h' | h' <;> omega

private theorem prime_back {p endpoint : ℕ} (hprime : p.Prime)
    (hodd : p % 2 ≠ 0) (ds : List ℕ) (ht : trace (p ^ 2 - 2) endpoint ds = true)
    (he : ReachesOne endpoint) : ReachesOne p := by
  exact step_back (by simp [f, hodd, hprime]) (trace_sound ds ht he)

/-- Odd prime seeds whose exact trajectories have been certified. -/
private def known : List ℕ :=
  [1543, 2917, 4099, 4363, 5839, 8689, 12323, 16661, 16693, 16703, 17431, 23173, 23269, 23417, 23531, 24683, 24709, 32771, 32779, 32909, 32933, 32969, 33029, 34819, 34849, 34877, 46633, 46819, 47111, 47149, 47297, 49171, 49277, 49409, 65579, 65587, 65867, 65927, 66889, 67003, 67033, 69539, 69709, 69739, 69763, 92699, 92753, 93187, 93287, 93319, 98317, 98507, 157, 4889, 55259, 55333, 93463, 93553, 95539, 401, 3209, 4547, 12853, 18149, 25673, 51413, 72643, 72733, 20509, 29023, 41017, 82037, 82051, 30839]

set_option maxHeartbeats 4000000 in
theorem checkedSeeds {p : ℕ} (h : p ∈ known) : ReachesOne p := by
  have h1 : ReachesOne 1 := ⟨0, rfl⟩
  have h1543 : ReachesOne 1543 :=
    prime_back (by norm_num) (by decide) [7, 13, 431, 5, 2, 47, 2, 2, 2, 2, 3, 2, 7, 2, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h2917 : ReachesOne 2917 :=
    prime_back (by norm_num) (by decide) [1553, 277, 19, 2, 5, 2, 3, 5, 3, 2, 7, 2, 31, 2, 3, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h4099 : ReachesOne 4099 :=
    prime_back (by norm_num) (by decide) [7, 13, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h4363 : ReachesOne 4363 :=
    prime_back (by norm_num) (by decide) [17, 23, 11, 2, 5, 3, 283, 2, 2, 3, 29, 2, 3, 23, 3, 2, 2, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h5839 : ReachesOne 5839 :=
    prime_back (by norm_num) (by decide) [41, 3049, 71, 23, 13, 2, 67, 2, 3, 17, 2, 3, 7, 3, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2] (by decide) h1
  have h8689 : ReachesOne 8689 :=
    prime_back (by norm_num) (by decide) [23, 443, 29, 41, 19, 2, 829, 3, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h12323 : ReachesOne 12323 :=
    prime_back (by norm_num) (by decide) [7, 107, 59, 2, 2, 2, 5, 3, 2, 2, 41, 2, 2, 3, 2, 2, 7, 2, 3, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h16661 : ReachesOne 16661 :=
    prime_back (by norm_num) (by decide) [439, 61, 11, 2, 2083, 3, 2, 7, 43, 5, 2, 7, 2, 3, 2, 43, 5, 29, 2, 23, 2, 2, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h16693 : ReachesOne 16693 :=
    prime_back (by norm_num) (by decide) [23, 11, 29, 2, 5, 3, 53, 3, 2, 2, 5, 2, 3, 5, 3, 11, 3, 5, 2, 3, 5, 2, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h16703 : ReachesOne 16703 :=
    prime_back (by norm_num) (by decide) [23, 11, 31, 5, 13, 131, 67, 2, 5, 2, 3, 5, 2, 2, 2, 2, 3, 2, 2, 2, 2, 7, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h17431 : ReachesOne 17431 :=
    prime_back (by norm_num) (by decide) [17, 7069, 11, 23, 2, 2, 2, 2, 2, 13, 2, 3, 7, 3, 2, 2, 2, 2, 19, 3, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h23173 : ReachesOne 23173 :=
    prime_back (by norm_num) (by decide) [7, 97, 11, 2, 5, 2, 2, 2, 3, 2, 2, 79, 2, 2, 3, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h23269 : ReachesOne 23269 :=
    prime_back (by norm_num) (by decide) [593, 23, 11, 2, 2909, 2, 3, 479, 2, 2, 2, 2, 3, 2, 7, 13, 11, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h23417 : ReachesOne 23417 :=
    prime_back (by norm_num) (by decide) [5023, 13, 19, 5, 2, 67, 2, 2, 3, 7, 3, 11, 3, 13, 2, 2, 3, 47, 3, 5, 2, 3, 2, 5, 2, 2, 2, 2, 2] (by decide) h1
  have h23531 : ReachesOne 23531 :=
    prime_back (by norm_num) (by decide) [7, 359, 19, 2, 7, 3, 2, 29, 647, 2, 2, 5, 2, 257, 3, 61, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h24683 : ReachesOne 24683 :=
    prime_back (by norm_num) (by decide) [4513, 13, 1321, 2, 5, 3, 2, 7, 2, 2, 13, 5, 2, 11, 3, 2, 2, 2, 2, 2, 7, 2, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h24709 : ReachesOne 24709 :=
    prime_back (by norm_num) (by decide) [21503, 13, 19, 2, 11, 2, 2, 2, 3, 2, 5, 2, 2, 2, 2, 2, 2, 2, 17, 2, 2, 3, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h32771 : ReachesOne 32771 :=
    prime_back (by norm_num) (by decide) [7, 47, 89, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h32779 : ReachesOne 32779 :=
    prime_back (by norm_num) (by decide) [599, 383, 1031, 2, 17, 3, 61, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h32909 : ReachesOne 32909 :=
    prime_back (by norm_num) (by decide) [127, 181, 3461, 2, 2, 11, 2, 5, 3, 2, 797, 61, 2, 2, 7, 2, 5, 2, 3, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h32933 : ReachesOne 32933 :=
    prime_back (by norm_num) (by decide) [9839, 13, 29, 2, 5, 2, 3, 2, 2, 5, 2, 3, 2, 5, 53, 2, 13, 2, 3, 2, 2, 11, 2, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h32969 : ReachesOne 32969 :=
    prime_back (by norm_num) (by decide) [17, 6361, 181, 53, 2, 2, 587, 5, 13, 2, 251, 3, 13, 2, 2, 3, 5, 2, 2, 3, 2, 2, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h33029 : ReachesOne 33029 :=
    prime_back (by norm_num) (by decide) [7, 13, 11, 2, 7, 2, 2, 2, 2, 3, 2, 31, 2, 2, 2, 2, 2, 7, 3, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2] (by decide) h1
  have h34819 : ReachesOne 34819 :=
    prime_back (by norm_num) (by decide) [191, 1117, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 3, 2, 2, 13, 3, 2, 2, 2, 2, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h34849 : ReachesOne 34849 :=
    prime_back (by norm_num) (by decide) [7, 13, 4861, 7, 43, 479, 2, 2, 2, 2, 7, 2, 17, 2, 2, 2, 3, 5, 2, 2, 2, 3, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h34877 : ReachesOne 34877 :=
    prime_back (by norm_num) (by decide) [7, 457, 11, 2, 2, 2, 2, 5, 2, 11, 3, 139, 3, 2, 13, 7, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h46633 : ReachesOne 46633 :=
    prime_back (by norm_num) (by decide) [4231, 83, 11, 5, 2, 2, 2, 13, 2, 3, 2, 2, 19, 2, 3, 2, 2, 47, 3, 11, 3, 2, 2, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h46819 : ReachesOne 46819 :=
    prime_back (by norm_num) (by decide) [7, 191, 101, 2, 2, 2, 7, 2, 3, 2, 31, 7, 2, 2, 2, 5, 3, 7, 3, 2, 2, 5, 2, 3, 2, 5, 2, 2, 2, 2, 2] (by decide) h1
  have h47111 : ReachesOne 47111 :=
    prime_back (by norm_num) (by decide) [4799, 23, 19, 11777, 2, 1283, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 7, 2, 3, 2, 2, 23, 2, 2, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h47149 : ReachesOne 47149 :=
    prime_back (by norm_num) (by decide) [7, 2917, 19, 2, 2, 7, 5, 1129, 7, 17, 5, 2, 7, 3, 2, 179, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h47297 : ReachesOne 47297 :=
    prime_back (by norm_num) (by decide) [41, 83, 7349, 5, 19, 29, 137, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h49171 : ReachesOne 49171 :=
    prime_back (by norm_num) (by decide) [7, 2267, 151, 2, 2, 7, 5, 2, 1913, 2, 2, 2, 2, 2, 2, 3, 2, 2, 23, 3, 5, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h49277 : ReachesOne 49277 :=
    prime_back (by norm_num) (by decide) [7, 4871, 19, 2, 2, 2, 2, 2, 5, 2, 3, 5, 3, 13, 2, 3, 7, 3, 2, 11, 5, 13, 2, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h49409 : ReachesOne 49409 :=
    prime_back (by norm_num) (by decide) [7, 13, 19, 7, 307, 239, 7, 79, 241, 2, 2, 2, 2, 2, 2, 7, 2, 5, 2, 2, 2, 2, 2, 3, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h65579 : ReachesOne 65579 :=
    prime_back (by norm_num) (by decide) [7, 37, 19, 2, 7, 3, 2, 2, 71, 3, 29, 2, 2, 2, 2, 2, 2, 3, 5, 2, 3, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h65587 : ReachesOne 65587 :=
    prime_back (by norm_num) (by decide) [7, 11, 29, 2, 2, 5, 2, 2, 2, 307, 2, 3, 2, 2, 2, 2, 2, 37, 61, 2, 2, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h65867 : ReachesOne 65867 :=
    prime_back (by norm_num) (by decide) [7, 13, 1999, 2, 5, 3, 59, 3, 5, 3, 2, 7, 2, 41, 2, 3, 7, 3, 13, 2, 3, 2, 2, 11, 2, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h65927 : ReachesOne 65927 :=
    prime_back (by norm_num) (by decide) [7537, 13, 11, 5, 2, 761, 2, 2, 3, 2, 839, 2, 5, 2, 3, 2, 2, 2, 2, 2, 5, 2, 2, 2, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h66889 : ReachesOne 66889 :=
    prime_back (by norm_num) (by decide) [7, 13, 19, 7, 2, 2, 43, 5, 2, 23, 3, 7, 2, 3, 23, 3, 233, 2, 3, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h67003 : ReachesOne 67003 :=
    prime_back (by norm_num) (by decide) [17, 181, 19, 2, 5, 2, 2, 3, 2, 2053, 17, 2, 5, 2, 3, 5, 2, 3, 5, 2, 3, 2, 2, 5, 3, 7, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h67033 : ReachesOne 67033 :=
    prime_back (by norm_num) (by decide) [271, 2341, 211, 5, 2, 67, 3, 7, 3, 2, 2, 2, 17, 7, 2, 2, 2, 2, 61, 2, 5, 2, 3, 5, 3, 7, 2, 3, 2, 2, 2, 2] (by decide) h1
  have h69539 : ReachesOne 69539 :=
    prime_back (by norm_num) (by decide) [281, 97, 31, 2, 2, 2, 11, 3, 5, 2, 2, 2, 2, 2, 2, 3, 2, 79, 2, 23, 3, 5, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h69709 : ReachesOne 69709 :=
    prime_back (by norm_num) (by decide) [7, 44159, 2111, 2, 2, 7, 2, 2, 5, 37, 479, 2, 23, 3, 2, 5, 53, 131, 2, 2, 2, 7, 2, 3, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h69739 : ReachesOne 69739 :=
    prime_back (by norm_num) (by decide) [127, 191, 19, 2, 23, 3, 2, 1181, 2, 2, 557, 47, 2, 2, 2, 11, 3, 5, 2, 2, 2, 3, 19, 3, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h69763 : ReachesOne 69763 :=
    prime_back (by norm_num) (by decide) [2999, 5197, 29, 2, 2, 2, 2, 2, 5, 3, 2, 2, 2, 179, 2, 5, 2, 3, 5, 2, 3, 2, 2, 2, 2, 5, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h92699 : ReachesOne 92699 :=
    prime_back (by norm_num) (by decide) [41177, 13, 181, 2, 11587, 2, 3, 17, 2, 3, 71, 3, 5, 2, 3, 2, 2, 2, 2, 2, 5, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h92753 : ReachesOne 92753 :=
    prime_back (by norm_num) (by decide) [7, 17737, 29, 5, 13, 2, 2, 331, 71, 2, 101, 3, 2, 5, 2, 2, 251, 2, 2, 61, 2, 2, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h93187 : ReachesOne 93187 :=
    prime_back (by norm_num) (by decide) [7, 11, 2269, 2, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 43, 2, 2, 2, 3, 7, 2, 2, 3, 11, 2, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h93287 : ReachesOne 93287 :=
    prime_back (by norm_num) (by decide) [31, 503, 11, 5, 2, 47, 3, 2, 233, 2, 2, 2, 5, 2, 2, 2, 3, 2, 89, 2, 43, 3, 2, 17, 2, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h93319 : ReachesOne 93319 :=
    prime_back (by norm_num) (by decide) [17, 11, 19, 29, 2, 3851, 2, 2, 3, 7, 3, 5, 2, 3, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 3, 7, 3, 2, 2, 2, 2, 2, 2] (by decide) h1
  have h98317 : ReachesOne 98317 :=
    prime_back (by norm_num) (by decide) [17, 503, 14561, 2, 2, 5, 2, 23, 2, 2, 2, 2, 2, 2, 2, 2, 3, 29, 3, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h98507 : ReachesOne 98507 :=
    prime_back (by norm_num) (by decide) [7, 61, 151, 2, 5, 3, 59, 3, 2, 2, 2, 2, 2, 5, 2, 11, 3, 2, 2, 2, 2, 7, 3, 2, 2, 17, 2, 2, 2, 2, 3, 2, 2] (by decide) h1
  have h157 : ReachesOne 157 :=
    prime_back (by norm_num) (by decide) [7] (by decide) h12323
  have h4889 : ReachesOne 4889 :=
    prime_back (by norm_num) (by decide) [7, 11, 59, 7, 2, 19, 3, 2, 2, 2, 2, 11, 3] (by decide) h2917
  have h55259 : ReachesOne 55259 :=
    prime_back (by norm_num) (by decide) [30727, 11, 131, 2, 6907, 2, 3, 2, 907, 2, 197, 2, 3, 2, 2] (by decide) h93187
  have h55333 : ReachesOne 55333 :=
    prime_back (by norm_num) (by decide) [23, 311, 7669, 2, 5, 2, 3, 2, 5, 2, 31, 2, 3, 11, 3, 2, 2, 7, 3] (by decide) h5839
  have h93463 : ReachesOne 93463 :=
    prime_back (by norm_num) (by decide) [41, 3863, 11, 5, 2, 2, 2, 2, 2, 2, 2, 43, 3, 2, 2, 7, 2, 3, 2] (by decide) h16661
  have h93553 : ReachesOne 93553 :=
    prime_back (by norm_num) (by decide) [193, 15131, 12671, 5, 103, 2, 181, 3, 17, 3, 2, 467, 2, 13, 3, 2, 83, 7, 2] (by decide) h16693
  have h95539 : ReachesOne 95539 :=
    prime_back (by norm_num) (by decide) [7, 47, 11, 2, 2, 7, 2, 2, 2, 2, 2, 5, 2, 3, 2, 5, 41, 2] (by decide) h34819
  have h401 : ReachesOne 401 :=
    prime_back (by norm_num) (by decide) [113, 11, 61, 101, 13, 2, 2, 2, 2, 2] (by decide) h157
  have h3209 : ReachesOne 3209 :=
    prime_back (by norm_num) (by decide) [7, 947, 139, 7, 2, 2, 13, 2, 5, 2, 2, 2, 2, 3, 2, 2] (by decide) h157
  have h4547 : ReachesOne 4547 :=
    prime_back (by norm_num) (by decide) [7, 23, 11, 2, 2, 2, 2, 5, 2, 11, 2, 3, 7, 3, 13, 2, 3] (by decide) h157
  have h12853 : ReachesOne 12853 :=
    prime_back (by norm_num) (by decide) [3631, 11, 19, 2, 5, 3, 7, 3, 2, 5, 29, 11, 31, 5, 2, 71, 2, 2, 2, 3] (by decide) h157
  have h18149 : ReachesOne 18149 :=
    prime_back (by norm_num) (by decide) [47, 97, 269, 2, 43, 2, 3, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 7, 2, 2, 2] (by decide) h157
  have h25673 : ReachesOne 25673 :=
    prime_back (by norm_num) (by decide) [7, 61, 59, 5, 2, 2, 13, 401, 2, 2, 5, 11, 37, 2, 2, 2, 89, 2, 2, 3, 2, 2] (by decide) h157
  have h51413 : ReachesOne 51413 :=
    prime_back (by norm_num) (by decide) [34439, 73, 601, 2, 5, 3, 2, 2, 1877, 2, 2, 2, 2, 2, 2, 3, 53, 2, 3, 71, 2, 2, 2, 3] (by decide) h157
  have h72643 : ReachesOne 72643 :=
    prime_back (by norm_num) (by decide) [7, 61, 89, 2, 2, 2, 2, 5, 2, 59, 3, 2, 11, 5, 2, 17, 2, 2, 2, 3, 2, 2, 2, 17, 2] (by decide) h157
  have h72733 : ReachesOne 72733 :=
    prime_back (by norm_num) (by decide) [7, 23, 22171, 2, 2, 2, 5, 2, 3, 5, 2, 3, 5, 2, 3, 2, 2, 2, 2, 2, 5, 2, 13, 2, 3] (by decide) h157
  have h20509 : ReachesOne 20509 :=
    prime_back (by norm_num) (by decide) [12527, 11, 499, 2, 2, 2, 641, 2, 3, 79, 2, 2, 2, 3, 2, 2, 2] (by decide) h3209
  have h29023 : ReachesOne 29023 :=
    prime_back (by norm_num) (by decide) [1153, 11, 19, 5, 53, 17, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2] (by decide) h12853
  have h41017 : ReachesOne 41017 :=
    prime_back (by norm_num) (by decide) [7, 349, 29, 5, 2, 13, 2, 3, 2, 2, 7, 3, 2, 2, 5, 2, 3, 5, 3, 2, 2, 2] (by decide) h401
  have h82037 : ReachesOne 82037 :=
    prime_back (by norm_num) (by decide) [7, 61, 1459, 2, 5, 3, 41, 2, 3, 2, 857, 2, 13, 3, 2, 5, 2, 2] (by decide) h25673
  have h82051 : ReachesOne 82051 :=
    prime_back (by norm_num) (by decide) [7, 37, 19, 2, 2, 2, 2, 2, 7, 3, 2, 2, 2, 2, 67, 3, 43, 3, 61, 2, 2, 2, 3, 2] (by decide) h401
  have h30839 : ReachesOne 30839 :=
    prime_back (by norm_num) (by decide) [7, 11, 31, 7, 2, 2, 151, 2, 5, 3, 7, 2, 2, 2, 3] (by decide) h29023
  simp only [known, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1543
  · exact h2917
  · exact h4099
  · exact h4363
  · exact h5839
  · exact h8689
  · exact h12323
  · exact h16661
  · exact h16693
  · exact h16703
  · exact h17431
  · exact h23173
  · exact h23269
  · exact h23417
  · exact h23531
  · exact h24683
  · exact h24709
  · exact h32771
  · exact h32779
  · exact h32909
  · exact h32933
  · exact h32969
  · exact h33029
  · exact h34819
  · exact h34849
  · exact h34877
  · exact h46633
  · exact h46819
  · exact h47111
  · exact h47149
  · exact h47297
  · exact h49171
  · exact h49277
  · exact h49409
  · exact h65579
  · exact h65587
  · exact h65867
  · exact h65927
  · exact h66889
  · exact h67003
  · exact h67033
  · exact h69539
  · exact h69709
  · exact h69739
  · exact h69763
  · exact h92699
  · exact h92753
  · exact h93187
  · exact h93287
  · exact h93319
  · exact h98317
  · exact h98507
  · exact h157
  · exact h4889
  · exact h55259
  · exact h55333
  · exact h93463
  · exact h93553
  · exact h95539
  · exact h401
  · exact h3209
  · exact h4547
  · exact h12853
  · exact h18149
  · exact h25673
  · exact h51413
  · exact h72643
  · exact h72733
  · exact h20509
  · exact h29023
  · exact h41017
  · exact h82037
  · exact h82051
  · exact h30839

/-- Adding an arbitrary power of two to a certified seed as a factor preserves termination. -/
theorem powers_two (a e : ℕ) (ha : ReachesOne a) : ReachesOne (a * 2 ^ e) := by
  induction e with
  | zero => simpa using ha
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact half_back (by omega) (by simpa using ih)

/-- Only the unverified small odd prime starts remain in this branch. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 2 ≠ 0 → p ≤ 100000 →
  p ∉ known → ReachesOne p

/-- The remaining large prime starts. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 2 ≠ 0 → 100000 < p → ReachesOne p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340801.main := by
  intro h1 h2 n hn
  change ReachesOne n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · by_cases he : n % 2 = 0
      · apply half_back (Or.inl he)
        by_cases h : n / 2 = 1
        · exact ⟨0, h⟩
        · exact ih (n / 2) (by omega) (by omega)
      · by_cases hk : n ∈ known
        · exact checkedSeeds hk
        · by_cases hs : n ≤ 100000
          · exact h1 n hp he hs hk
          · exact h2 n hp he (by omega)
    · apply half_back (Or.inr hp)
      by_cases h : n / 2 = 1
      · exact ⟨0, h⟩
      · exact ih (n / 2) (by omega) (by omega)

end OMA.R_oeis_a340801_R1
