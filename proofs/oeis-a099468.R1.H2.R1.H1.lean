import OMAReductions.R_oeis_a099468_R1_H2_R1
import Mathlib

open OMA.S_oeis_a099468

private lemma refute_good {n k v : ℕ} (hg : Good n) (hv : m n k = v) (hlt : v < 2 * n) (hp : v.Prime) :
    n ∈ terms := by
  exfalso
  have hnot := hg k (by simpa [hv] using hlt)
  rw [hv] at hnot
  exact hnot hp

theorem OMA.solution : OMA.R_oeis_a099468_R1_H2_R1.H1 := by
  intro n hgt hle ⟨t, ht⟩ hg
  rcases (by omega :
      n = 401 ∨ n = 403 ∨ n = 405 ∨ n = 407 ∨ n = 409 ∨
      n = 411 ∨ n = 413 ∨ n = 415 ∨ n = 417 ∨ n = 419 ∨
      n = 421 ∨ n = 423 ∨ n = 425 ∨ n = 427 ∨ n = 429) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact refute_good (k := 0) (v := 401) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 5) (v := 443) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 2) (v := 409) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 3) (v := 419) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 0) (v := 409) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 8) (v := 523) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 9) (v := 557) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 2) (v := 419) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 2) (v := 421) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 0) (v := 419) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 0) (v := 421) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 5) (v := 463) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 4) (v := 449) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 2) (v := 431) hg (by decide) (by decide) (by norm_num)
  · exact refute_good (k := 2) (v := 433) hg (by decide) (by decide) (by norm_num)
