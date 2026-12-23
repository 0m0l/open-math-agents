import OMAStatements.S_mo_228310
import Mathlib
/-- Pick nonzero v i in the range of P i; orthogonality makes them independent, so they form a basis by the cardinality hypothesis, and applying P k (k ≠ i) to T (v i) = P i (T (v i)) kills all off-diagonal coordinates. -/
theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  classical
  intro F V I _ _ _ _ _ P hcard hne hidem horth
  rcases isEmpty_or_nonempty I with hI | hI
  · have : Subsingleton V :=
      Module.finrank_zero_iff.mp (by rw [← hcard, Fintype.card_eq_zero])
    exact ⟨Module.Basis.empty V, fun T _ i => isEmptyElim i⟩
  have hx : ∀ i, ∃ x, P i x ≠ 0 := by
    intro i
    by_contra h
    exact hne i (LinearMap.ext fun y => by_contra fun hy => h ⟨y, hy⟩)
  choose x hx using hx
  set v : I → V := fun i => P i (x i) with hv
  have hPv : ∀ k j, P k (v j) = if j = k then v j else 0 := by
    intro k j
    by_cases h : j = k
    · subst h; simp [hv, hidem]
    · simp [hv, h, horth k j (Ne.symm h)]
  have hsum : ∀ (g : I → F) k, P k (∑ j, g j • v j) = g k • v k := by
    intro g k
    rw [map_sum]
    simp only [map_smul, hPv]
    simp
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := hsum g k
    rw [hg, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_right (hx k)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_⟩
  intro T hT i
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard with hb
  have hbv : ∀ j, b j = v j := by
    intro j; rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b.repr (T (b i)) i, ?_⟩
  have hrep : T (b i) = ∑ j, b.repr (T (b i)) j • v j := by
    conv_lhs => rw [← b.sum_repr (T (b i))]
    simp only [hbv]
  have hTi : T (v i) = P i (T (v i)) := by
    rw [← hT]; simp [hidem]
  have hoff : ∀ k, k ≠ i → b.repr (T (b i)) k = 0 := by
    intro k hk
    have h1 := hsum (fun j => b.repr (T (b i)) j) k
    have hz : P k (T (b i)) = 0 := by rw [hbv, hTi, horth k i hk]
    rw [← hrep, hz] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (hx k)
  conv_lhs => rw [hrep]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [hoff k hk, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), hbv]
