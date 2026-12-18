import OMAStatements.S_mo_419050
import Mathlib.Tactic

open OMA.S_mo_419050 Module

lemma W46_cuts_coords {R D E I J S : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E)
    (q : (E ⧸ LinearMap.range d) →ₗ[R] S) : cuts a b d (coords b (LinearMap.range d) q) := by
  intro k
  have h : q ((LinearMap.range d).mkQ (d (a k))) = 0 := by
    rw [Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self d (a k)), map_zero]
  rw [← b.sum_equivFun (d (a k)), map_sum, map_sum] at h
  simp only [map_smul] at h
  simpa [Algebra.smul_def, coords] using h

theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    constructor
    · intro hc
      let L : E →ₗ[R] S :=
        { toFun := fun e => ∑ i, b.equivFun e i • u i
          map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul] }
      have hL : ∀ e, L e = ∑ i, b.equivFun e i • u i := fun e => rfl
      have hle : LinearMap.range d ≤ LinearMap.ker L := by
        rintro x ⟨y, rfl⟩
        rw [LinearMap.mem_ker, ← a.sum_equivFun y, map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, map_smul, hL]
        have := hc k
        simp only [← Algebra.smul_def] at this
        rw [this, smul_zero]
      have hcoords : coords b (LinearMap.range d) ((LinearMap.range d).liftQ L hle) = u := by
        funext i
        simp only [coords, Submodule.mkQ_apply, Submodule.liftQ_apply, hL, Basis.equivFun_self]
        simp [ite_smul, Finset.sum_ite_eq]
      refine ⟨(LinearMap.range d).liftQ L hle, ⟨by rw [hcoords, hj], hcoords⟩, ?_⟩
      rintro q ⟨-, hq⟩
      apply Submodule.linearMap_qext
      apply b.ext
      intro i
      have h1 := congrFun hq i
      have h2 := congrFun hcoords i
      simp only [coords] at h1 h2
      simp only [LinearMap.comp_apply]
      rw [h1, h2]
    · rintro ⟨q, ⟨-, hq⟩, -⟩
      rw [← hq]
      exact W46_cuts_coords a b d q
  · intro T _ _ f q
    have e : coords b (LinearMap.range d) (f.toLinearMap.comp q) = f ∘ coords b (LinearMap.range d) q := by
      funext i; rfl
    refine ⟨e, ?_⟩
    rw [← e]
    exact W46_cuts_coords a b d _
  · intro q k v hv
    have e : coords b (LinearMap.range d) (v • q) = fun i => v * coords b (LinearMap.range d) q i := by
      funext i; rfl
    refine ⟨by rw [e]; exact hv, e, ?_⟩
    rw [← e]
    exact W46_cuts_coords a b d _
