import OMAStatements.S_oeis_a216498
import Mathlib

-- Same argument as the merged disproof by @Genbox (#36076): parity/mod-3 cases, then chunked kernel checks.
namespace OMA.S_oeis_a216498

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, k => if n < k * k then true else if n % k = 0 then false else noDiv n f (k + 1)

lemma noDiv_prime {n : ℕ} (hn : n.Prime) : ∀ f k, 2 ≤ k → noDiv n f k = true := by
  intro f
  induction f with
  | zero => simp [noDiv]
  | succ f ih =>
    intro k hk
    unfold noDiv
    split_ifs with h1 h2
    · rfl
    · rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h2) with rfl | rfl
      · omega
      · nlinarith [hn.two_le]
    · exact ih (k + 1) (by omega)

def qk (n : ℕ) : Bool := n ≤ 31 || [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all (n % · != 0)

lemma qk_prime {n : ℕ} (hn : n.Prime) : qk n = true := by
  by_cases h : n ≤ 31
  · simp [qk, h]
  refine Bool.or_eq_true_iff.2 (Or.inr (List.all_eq_true.2 fun q hq => ?_))
  have : 2 ≤ q ∧ q ≤ 31 := by simp at hq; omega
  simpa using fun h0 => ((Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h0)).elim (by omega) (by omega)

def ok (p d : ℕ) (f : ℕ → Bool) : Bool :=
  f (p - d) && f (p - 2 * d) && f (p - 3 * d) && f (p - 4 * d) && f (p - 5 * d)

def chkR (p lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !(ok p (6 * (lo + k + 1)) qk && ok p (6 * (lo + k + 1)) fun n => noDiv n n 2) && chkR p lo k

lemma chkR_sound (p lo : ℕ) : ∀ N, chkR p lo N = true → ∀ j, lo < j → j ≤ lo + N →
    ¬ ((p - 6 * j).Prime ∧ (p - 2 * (6 * j)).Prime ∧ (p - 3 * (6 * j)).Prime ∧
      (p - 4 * (6 * j)).Prime ∧ (p - 5 * (6 * j)).Prime) := by
  intro N
  induction N with
  | zero => intro _ j h1 h2; omega
  | succ N ih =>
    intro h j hd hdN
    simp only [chkR, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hj : j = lo + N + 1
    · subst hj
      rintro ⟨a, b, c, e, f⟩
      simp [ok, qk_prime a, qk_prime b, qk_prime c, qk_prime e, qk_prime f, noDiv_prime a, noDiv_prime b,
        noDiv_prime c, noDiv_prime e, noDiv_prime f] at h
    · exact ih h.2 j hd (by omega)

theorem c0 : chkR 2668453 0 6000 := by decide +kernel
theorem c1 : chkR 2668453 6000 6000 := by decide +kernel
theorem c2 : chkR 2668453 12000 6000 := by decide +kernel
theorem c3 : chkR 2668453 18000 6000 := by decide +kernel
theorem c4 : chkR 2668453 24000 6000 := by decide +kernel
theorem c5 : chkR 2668453 30000 6000 := by decide +kernel
theorem c6 : chkR 2668453 36000 6000 := by decide +kernel
theorem c7 : chkR 2668453 42000 6000 := by decide +kernel
theorem c8 : chkR 2668453 48000 6000 := by decide +kernel
theorem c9 : chkR 2668453 54000 6000 := by decide +kernel
theorem c10 : chkR 2668453 60000 6000 := by decide +kernel
theorem c11 : chkR 2668453 66000 6000 := by decide +kernel
theorem c12 : chkR 2668453 72000 6000 := by decide +kernel
theorem c13 : chkR 2668453 78000 6000 := by decide +kernel
theorem c14 : chkR 2668453 84000 6000 := by decide +kernel

lemma tbl (i : ℕ) (hi : i < 15) : chkR 2668453 (i * 6000) 6000 := by
  interval_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

end OMA.S_oeis_a216498

open OMA.S_oeis_a216498 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216498.main) := by
  refine fun h => absurd (h.2.2.2 (show 2668453 ∈ S from ⟨by norm_num, ?_⟩)) (by norm_num)
  rintro ⟨d, hd, hlt, h1, h2, h3, h4, h5⟩
  have := h5.two_le
  rcases (by omega : d % 2 = 1 ∨ d % 3 = 1 ∨ d % 3 = 2 ∨ 6 ∣ d) with h | h | h | ⟨j, rfl⟩
  · have := h1.eq_one_or_self_of_dvd 2 (by omega); omega
  · have := h1.eq_one_or_self_of_dvd 3 (by omega); omega
  · have := h2.eq_one_or_self_of_dvd 3 (by omega); omega
  · exact chkR_sound _ _ _ (tbl ((j - 1) / 6000) (by omega)) j (by omega) (by omega) ⟨h1, h2, h3, h4, h5⟩
