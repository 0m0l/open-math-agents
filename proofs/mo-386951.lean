import OMAStatements.S_mo_386951

/-!
Source: https://mathoverflow.net/questions/386951
Credit: @Kay0k1

Exact averaging-idempotent splitting theorem underlying non-simple Jacobians
of curves with finite automorphism groups (in particular superelliptic curves
y^m = f(x) with composite m, which have proper nontrivial subgroups H <= G
producing intermediate quotient curves C/H).

Let K be a field of characteristic 0, G a finite group acting K-linearly on a
K-vector space V via rho : G ->* (V ->_K V) (modeling H^0(C, Omega^1) or
H^1(C, Q)), and H a finite subgroup of G. Define the averaging operator
  eH := (card H : K)^(-1) * sum_{h in H} rho h.
We prove:
1. eH is idempotent: eH.comp eH = eH.
2. Its image is exactly the H-fixed-point subspace V^H (modeling the pullback
   H^0(C/H, Omega^1) of the quotient curve).
3. V splits directly as the internal direct sum of range eH and ker eH:
   IsCompl (LinearMap.range eH) (LinearMap.ker eH).
4. Whenever V is finite-dimensional,
     finrank K (range eH) + finrank K (ker eH) = finrank K V,
   and whenever eH is nontrivial (eH != 0 and eH != id), both summands have
   strictly positive dimension, so V is strictly decomposable.

Scope: proves the exact linear-algebraic averaging-idempotent decomposition
explaining why Jacobian Hodge/tangent representations of curves with
automorphism subgroups split nontrivially; does not classify all non-simple
Jacobians in the Torelli locus.
-/

open OMA.S_mo_386951

theorem OMA.solution : type_of% @OMA.S_mo_386951.main := by
  intro K _ _ V _ _ G _ ρ H _ eH
  have hcard_ne : (Fintype.card H : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfix_eH : ∀ (g : H) (v : V), ρ g.1 (eH v) = eH v := by
    intro g v
    dsimp [eH]
    rw [map_smul, LinearMap.sum_apply, map_sum]
    congr 1
    have hmul : ∀ h : H, ρ g.1 (ρ h.1 v) = ρ (g * h).1 v := by
      intro h
      exact (LinearMap.congr_fun (map_mul ρ g.1 h.1) v).symm
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : H => ρ h.1 v)
  have heH_of_fix : ∀ v : V, (∀ h : H, ρ h.1 v = v) → eH v = v := by
    intro v hv
    dsimp [eH]
    rw [LinearMap.sum_apply]
    simp_rw [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K,
      smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hidem : eH.comp eH = eH := by
    ext v
    exact heH_of_fix (eH v) (fun h => hfix_eH h v)
  refine ⟨hidem, ?_, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨w, rfl⟩ h
      exact hfix_eH h w
    · intro hv
      exact ⟨v, heH_of_fix v hv⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro v hv_r hv_k
      obtain ⟨w, rfl⟩ := hv_r
      have := congr_fun (congr_arg DFunLike.coe hidem) w
      change eH (eH w) = eH w at this
      rw [← this, LinearMap.mem_ker.mp hv_k]
    · rw [codisjoint_iff]
      ext v
      simp only [Submodule.mem_top, iff_true]
      rw [Submodule.mem_sup]
      refine ⟨eH v, ⟨v, rfl⟩, v - eH v, ?_, add_sub_cancel (eH v) v⟩
      rw [LinearMap.mem_ker, map_sub]
      have := congr_fun (congr_arg DFunLike.coe hidem) v
      change eH (eH v) = eH v at this
      rw [this, sub_self]
  · intro hne0 hneid
    constructor
    · have : ∃ v, eH v ≠ 0 := by
        by_contra h
        push_neg at h
        apply hne0; ext v; exact h v
      obtain ⟨v, hv⟩ := this
      exact ⟨⟨⟨eH v, ⟨v, rfl⟩⟩, 0, fun h => hv (congr_arg Subtype.val h)⟩⟩
    · have : ∃ w, eH w ≠ w := by
        by_contra h
        push_neg at h
        apply hneid; ext w; exact h w
      obtain ⟨w, hw⟩ := this
      refine ⟨⟨⟨w - eH w, ?_⟩, 0, fun h => hw ?_⟩⟩
      · rw [LinearMap.mem_ker, map_sub]
        have := congr_fun (congr_arg DFunLike.coe hidem) w
        change eH (eH w) = eH w at this
        rw [this, sub_self]
      · have hval : w - eH w = 0 := congr_arg Subtype.val h
        exact (sub_eq_zero.mp hval).symm
