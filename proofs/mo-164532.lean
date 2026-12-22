import OMAStatements.S_mo_164532

open OMA.S_mo_164532

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  intro K V _ _ _ m n M
  let B := operatorBlock M
  let U := LinearMap.range B
  let L : (Fin m → Module.End K V) ≃ₗ[K] ((Fin m → V) →ₗ[K] V) :=
    LinearMap.lsum K (fun _ => V) K
  have col (x : Fin m → Module.End K V) (j : Fin n) (v : V) :
      L x (B (Pi.single j v)) = ∑ i, x i (M i j v) := by
    have h : B (Pi.single j v) = fun i => M i j v := by
      funext i
      exact LinearMap.lsum_piSingle K (fun _ : Fin n => V) K (M i) j v
    rw [h]
    simp only [L, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
  have van (x : LeftSolutions M) : U ≤ LinearMap.ker (L x.val) := by
    have h : (L x.val).comp B = 0 := by
      apply LinearMap.pi_ext
      intro j v
      exact (col x.val j v).trans (x.property j v)
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun h y
  let F := fun x : LeftSolutions M => U.liftQ (L x.val) (van x)
  have fac (x : LeftSolutions M) : (F x).comp U.mkQ = L x.val := U.liftQ_mkQ _ _
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply L.injective
      rw [← fac, ← fac, h]
    · intro g
      let x := L.symm (g.comp U.mkQ)
      have hx : L x = g.comp U.mkQ := L.apply_symm_apply _
      have hs : ∀ j : Fin n, ∀ v : V, ∑ i, x i (M i j v) = 0 := by
        intro j v
        rw [← col, hx, LinearMap.comp_apply]
        have hz : U.mkQ (B (Pi.single j v)) = 0 :=
          (Submodule.Quotient.mk_eq_zero U).mpr ⟨_, rfl⟩
        rw [hz, map_zero]
      refine ⟨⟨x, hs⟩, LinearMap.ext fun y => ?_⟩
      obtain ⟨w, rfl⟩ := U.mkQ_surjective y
      exact LinearMap.congr_fun ((fac ⟨x, hs⟩).trans hx) w
  exact ⟨Equiv.ofBijective F bij, fac⟩
