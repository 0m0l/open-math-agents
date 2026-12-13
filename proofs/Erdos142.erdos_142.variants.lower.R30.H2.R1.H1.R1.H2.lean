import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R30.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H2.R1.H1.R1
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1.H2
  intro N k b s hk hs hsM hx
  have hrec : ∀ j, (b + (j + 1) * s) % (4 * N + 1) = ((b + j * s) % (4 * N + 1) + s) % (4 * N + 1) := by
    intro j
    rw [show b + (j + 1) * s = (b + j * s) + s by ring, Nat.add_mod, Nat.mod_eq_of_lt hsM]
  have hxr : ∀ j < k, 1 ≤ (b + j * s) % (4 * N + 1) ∧ (b + j * s) % (4 * N + 1) ≤ N :=
    fun j hj => Finset.mem_Icc.mp (hx j hj)
  by_cases hsN : s ≤ N
  · have hlin : ∀ j < k, (b + j * s) % (4 * N + 1) = (b + 0 * s) % (4 * N + 1) + j * s := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hxr j (by omega)
        rw [hrec, Nat.mod_eq_of_lt (by omega), h1]
        ring
    exact ⟨(b + 0 * s) % (4 * N + 1), s, hs, fun j hj => ⟨j, hj, (hlin j hj).symm⟩⟩
  · push_neg at hsN
    obtain ⟨D, hD⟩ : ∃ D, D + s = 4 * N + 1 := ⟨4 * N + 1 - s, by omega⟩
    have hDpos : 0 < D := by omega
    have hlin : ∀ j < k, (b + j * s) % (4 * N + 1) + j * D = (b + 0 * s) % (4 * N + 1) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hxr j (by omega)
        have h3 := hxr (j + 1) hj
        rw [hrec] at h3 ⊢
        have hge : 4 * N + 1 ≤ (b + j * s) % (4 * N + 1) + s := by
          by_contra hlt
          push_neg at hlt
          rw [Nat.mod_eq_of_lt hlt] at h3
          omega
        have hval : ((b + j * s) % (4 * N + 1) + s) % (4 * N + 1) =
            (b + j * s) % (4 * N + 1) + s - (4 * N + 1) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hval, add_one_mul]
        omega
    refine ⟨(b + (k - 1) * s) % (4 * N + 1), D, hDpos, fun j hj => ⟨k - 1 - j, by omega, ?_⟩⟩
    have e1 := hlin (k - 1) (by omega)
    have e2 := hlin (k - 1 - j) (by omega)
    have e3 : (k - 1) * D = (k - 1 - j) * D + j * D := by
      rw [← add_mul]
      congr 1
      omega
    omega
