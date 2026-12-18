import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2
import Mathlib

/-!
# Proof of `Erdos770.erdos_770.parts.ii.R2.H1`

Bridge: for `n ≥ N(M)` no `m` with `2 < m ≤ M` has `gcd(2ⁿ-1, …, mⁿ-1) = 1` (and `m = ⊤` gives an
empty gcd `0`), so `h n ≥ M + 1`; hence `M ≤ liminf h` for every `M`, i.e. the liminf is `⊤`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R2.H1 := by
  intro hyp
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨N, hN⟩ := hyp M
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold Erdos770.h
  apply le_sInf
  intro m hm
  obtain ⟨h2, hg⟩ := hm
  by_contra hlt
  rw [not_le] at hlt
  have hmtop : m ≠ ⊤ := by
    rintro rfl
    exact absurd hlt (not_lt.mpr le_top)
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hmtop
  have hk2 : 2 < k := by exact_mod_cast h2
  have hkM : k ≤ M := by
    have : (k : ℕ∞) < (M : ℕ∞) := hlt
    exact_mod_cast this.le
  exact hN n hn k hk2 hkM (by simpa using hg)
