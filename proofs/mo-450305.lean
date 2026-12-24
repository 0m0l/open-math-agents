import OMAStatements.S_mo_450305
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

open Polynomial Set OMA.S_mo_450305

theorem OMA.solution : type_of% @OMA.S_mo_450305.main := fun p q hpq => by
  let P := difference p q
  have hpos : 0 < P.natDegree := by
    rcases lt_or_gt_of_ne hpq with hp | hq
    · have hlt : (Chebyshev.T ℝ (p : ℤ)).natDegree < (Chebyshev.T ℝ (q : ℤ)).natDegree := by simpa [Chebyshev.natDegree_T] using hp
      change 0 < (Chebyshev.T ℝ (p : ℤ) - Chebyshev.T ℝ (q : ℤ)).natDegree
      rw [natDegree_sub_eq_right_of_natDegree_lt hlt, Chebyshev.natDegree_T]; omega
    · have hlt : (Chebyshev.T ℝ (q : ℤ)).natDegree < (Chebyshev.T ℝ (p : ℤ)).natDegree := by simpa [Chebyshev.natDegree_T] using hq
      change 0 < (Chebyshev.T ℝ (p : ℤ) - Chebyshev.T ℝ (q : ℤ)).natDegree
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, Chebyshev.natDegree_T]; omega
  refine ⟨((finite_singleton (1 : ℝ)).insert (-1)).union
    ((finite_setOfPred_isRoot fun h => hpos.ne' (derivative_eq_zero.mp h)).subset fun _ h => h.2), ?_⟩
  let f : ℝ → ℝ := fun x => |Real.cos (2 * p * Real.pi * x) - Real.cos (2 * q * Real.pi * x)|
  let g : ℝ → ℝ := fun y => |P.eval y|
  have hchg (x : ℝ) : f x = g (Real.cos (2 * Real.pi * x)) := by
    simp [f, g, P, difference, Chebyshev.T_real_cos, show ∀ m : ℕ, (m : ℝ) * (2 * Real.pi * x) = 2 * m * Real.pi * x by intro; ring]
  have hrng : f '' Icc 0 1 = g '' Icc (-1) 1 := by
    ext v; refine ⟨fun ⟨x, _, r⟩ => r ▸ ⟨_, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, (hchg x).symm⟩, fun ⟨y, hy, r⟩ => ?_⟩
    have h2p : 0 < 2 * Real.pi := by positivity
    refine ⟨Real.arccos y / (2 * Real.pi), ⟨div_nonneg (Real.arccos_nonneg y) h2p.le, (div_le_iff₀ h2p).2 (by linarith [Real.arccos_le_pi y, Real.pi_pos])⟩,
      r ▸ (hchg _).trans (by rw [show 2 * Real.pi * (Real.arccos y / (2 * Real.pi)) = Real.arccos y by field_simp [h2p.ne'], Real.cos_arccos hy.1 hy.2])⟩
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) (f := g) P.continuous.abs.continuousOn
  have hnode : y ∈ candidates p q := by
    by_cases h1 : y = -1; · exact Or.inl (Or.inl h1)
    by_cases h2 : y = 1; · exact Or.inl (Or.inr h2)
    have hi : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩
    refine Or.inr ⟨hi, ?_⟩
    have hn := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi) Ioo_subset_Icc_self
    by_cases hs : 0 ≤ P.eval y
    · have hpmax : IsMaxOn (fun x => P.eval x) (Icc (-1) 1) y := fun z hz => by
        have hh := hmax hz; dsimp [g] at hh; exact (le_abs_self _).trans (by rwa [abs_of_nonneg hs] at hh)
      exact (hpmax.isLocalMax hn).hasDerivAt_eq_zero (P.hasDerivAt y)
    · have hpmin : IsMinOn (fun x => P.eval x) (Icc (-1) 1) y := fun z hz => by
        have hh := hmax hz; dsimp [g] at hh; rw [abs_of_neg (lt_of_not_ge hs)] at hh
        exact (show P.eval y ≤ -|P.eval z| by linarith only [hh]).trans (neg_abs_le _)
      exact (hpmin.isLocalMin hn).hasDerivAt_eq_zero (P.hasDerivAt y)
  have hsub : candidates p q ⊆ Icc (-1 : ℝ) 1 := fun z hz => by rcases hz with (rfl | rfl) | h <;> [exact ⟨le_rfl, by norm_num⟩; exact ⟨by norm_num, le_rfl⟩; exact Ioo_subset_Icc_self h.1]
  change sSup (f '' Icc 0 1) = sSup (g '' candidates p q)
  rw [hrng, IsGreatest.csSup_eq (⟨⟨y, hy, rfl⟩, fun _ ⟨z, hz, r⟩ => r ▸ hmax hz⟩ : IsGreatest (g '' Icc (-1) 1) (g y)),
    IsGreatest.csSup_eq (⟨⟨y, hnode, rfl⟩, fun _ ⟨z, hz, r⟩ => r ▸ hmax (hsub hz)⟩ : IsGreatest (g '' candidates p q) (g y))]
