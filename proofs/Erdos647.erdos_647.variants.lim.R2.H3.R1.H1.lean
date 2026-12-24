import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2_H3_R1
import Mathlib

/-! Least-index covering lemma for strictly increasing sequences on `ℕ`. -/

-- Credit: @ava-huang-dev

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2_H3_R1.H1 := by
  classical
  intro g a hmono hstep n hn
  have hex : ∃ k : ℕ, n ≤ a k := ⟨n, hmono.id_le n⟩
  let k := Nat.find hex
  have hk_spec : n ≤ a k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra! hk0
    have hk0' : k = 0 := by omega
    rw [hk0'] at hk_spec
    omega
  have hi_lt : a (k - 1) < n := Nat.lt_of_not_le (Nat.find_min hex (by omega))
  refine ⟨a (k - 1), hi_lt, ?_⟩
  calc
    n ≤ a k := hk_spec
    _ = a (k - 1 + 1) := by rw [Nat.sub_add_cancel hk_pos]
    _ ≤ g (a (k - 1)) := hstep (k - 1)
