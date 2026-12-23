import OMAStatements.S_mo_339717
import Mathlib

namespace OMA.MO339717

open OMA.S_mo_339717

open OMA.S_mo_339717

open OMA.S_mo_339717
theorem main' : 
    ∀ (S : Type) [TopologicalSpace S]
    (Q : ℕ → ℚ → Type) [∀ k d, TopologicalSpace (Q k d)]
    (forget : ∀ k d, Q k d → S), (∀ k d, IsClosedMap (forget k d)) →
    ∀ (n : ℕ) (D : ℚ) (p q : ℕ → ℚ),
    (stratum forget n D p ∩ closure (stratum forget n D q)).Nonempty →
    height p n = height q n ∧
    ∀ k, k ≤ n → height q k ≤ height p k ∧
      height p n - height p k ≤ height q n - height q k
    := by
  intro S _ Q _ forget hcl n D p q hne
  obtain ⟨x, hxp, hxq⟩ := hne
  obtain ⟨hp1, hp2, hp3, _⟩ := hxp
  have hne' : (stratum forget n D q).Nonempty := closure_nonempty_iff.mp ⟨x, hxq⟩
  obtain ⟨_, hq1, _, _, _⟩ := hne'
  have hbr : ∀ i, i + 1 < n → q (i+1) < q i → height q (i+1) ≤ height p (i+1) := by
    intro i hi hlt
    apply hp3 (i+1) (by omega)
    have hsub : stratum forget n D q ⊆ Set.range (forget (i+1) (height q (i+1))) := by
      rintro y ⟨_, _, _, h4⟩
      exact h4 i hi hlt
    exact (closure_minimal hsub (hcl _ _).isClosed_range) hxq
  have hsucc : ∀ (r : ℕ → ℚ) (k : ℕ), height r (k+1) = height r k + r k := fun r k => Finset.sum_range_succ _ _
  have hchain : ∀ d i, i + 1 + d = n → height p (i+1) < height q (i+1) → p i < q i → False := by
    intro d
    induction d with
    | zero =>
      intro i hi hlt _
      have hin : i + 1 = n := by omega
      rw [hin, hp1, hq1] at hlt
      exact lt_irrefl _ hlt
    | succ d ih =>
      intro i hi hlt hpq
      have h1 : q i ≤ q (i+1) := by
        by_contra hnb
        have h5 := hbr i (by omega) (not_le.mp hnb)
        linarith
      have h2 : p (i+1) ≤ p i := hp2 i (by omega)
      refine ih (i+1) (by omega) ?_ (by linarith)
      rw [hsucc p (i+1), hsucc q (i+1)]
      linarith
  have hmain : ∀ k, k ≤ n → height q k ≤ height p k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [height]
    | succ k ih =>
      intro hk
      by_contra hlt
      have h0 := ih (by omega)
      have hlt' := not_le.mp hlt
      refine hchain (n - (k+1)) k (by omega) hlt' ?_
      rw [hsucc p k, hsucc q k] at hlt'
      linarith
  refine ⟨hp1.trans hq1.symm, fun k hk => ⟨hmain k hk, ?_⟩⟩
  rw [hp1, hq1]
  linarith [hmain k hk]

end OMA.MO339717

theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  exact OMA.MO339717.main'
