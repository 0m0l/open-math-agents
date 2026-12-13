import OMAStatements.S_erdos_662
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #185626 by xor2k.

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_662.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  set m := max N 30 with hm
  have hf : OMA.S_erdos_662.f 1 ≤ 25 := by
    unfold OMA.S_erdos_662.f
    have hsub : {z : ℂ | z ∈ OMA.S_erdos_662.triangularLattice ∧ 0 < dist z (0 : ℂ) ∧ dist z (0 : ℂ) ≤ 1}
        ⊆ (fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * OMA.S_erdos_662.omega) ''
          ((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      rintro z ⟨⟨a, b, rfl⟩, -, h2⟩
      refine ⟨(a, b), ?_, rfl⟩
      have h3 : Complex.normSq ((a : ℂ) + (b : ℂ) * OMA.S_erdos_662.omega) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        rw [Complex.dist_eq, sub_zero] at h2
        nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * OMA.S_erdos_662.omega)]
      have h4 : Complex.normSq ((a : ℂ) + (b : ℂ) * OMA.S_erdos_662.omega) = (a:ℝ)^2 + a*b + b^2 := by
        simp [Complex.normSq_apply, OMA.S_erdos_662.omega]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      rw [h4] at h3
      have h5 : a^2 + a*b + b^2 ≤ 1 := by exact_mod_cast h3
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (a+2*b), sq_nonneg (2*a+b), sq_nonneg (a-b)]
    calc _ ≤ ((fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * OMA.S_erdos_662.omega) ''
          ((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).ncard :=
          Set.ncard_le_ncard hsub (Set.Finite.image _ (Finset.finite_toSet _))
      _ ≤ _ := Set.ncard_image_le (Finset.finite_toSet _)
      _ = 25 := by rw [Set.ncard_coe_finset]; decide
  have := hN (m + 1) (by omega) (fun i => ((i : ℕ) : ℂ)) ?_
  · have hc : m ≤ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter
        (fun p => p.1 < p.2 ∧ dist ((fun i : Fin (m+1) => ((i : ℕ) : ℂ)) p.1) ((fun i : Fin (m+1) => ((i : ℕ) : ℂ)) p.2) ≤ 1)).card := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
        (t := ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter
        (fun p => p.1 < p.2 ∧ dist ((fun i : Fin (m+1) => ((i : ℕ) : ℂ)) p.1) ((fun i : Fin (m+1) => ((i : ℕ) : ℂ)) p.2) ≤ 1)))
        (fun k => (k.castSucc, k.succ)) ?_ ?_
      · simpa using this
      · intro k _
        simp [Fin.castSucc_lt_succ_iff]
      · intro a _ b _ h
        simpa using congrArg Prod.fst h
    beta_reduce at this hc
    omega
  · intro i j hij
    have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have e : ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [Complex.dist_eq, e, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
    have : (1:ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
      exact Int.one_le_abs (by omega)
    exact_mod_cast this
