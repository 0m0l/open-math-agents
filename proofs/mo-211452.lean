import OMAStatements.S_mo_211452

open OMA.S_mo_211452

open CategoryTheory ModuleCat

theorem OMA.solution : type_of% @OMA.S_mo_211452.main := by
  intro A W iA iW j e a b X D e1 er recov n bound N
  let F := restrictScalars.{0} j
  let G := coextendScalars.{0,0,0} j
  have ep : G.PreservesEpimorphisms := by
    constructor
    intro M L f hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    let g := CoextendScalars.equiv j L z
    have sur := (ModuleCat.epi_iff_surjective f).mp hf
    obtain ⟨u,hu⟩ := sur (g (1 : W))
    obtain ⟨v,hv⟩ := sur (g X)
    obtain ⟨w,hw⟩ := sur (g D)
    let t := (LinearMap.toSpanSingleton A M u).comp e +
      (LinearMap.toSpanSingleton A M v).comp a + (LinearMap.toSpanSingleton A M w).comp b
    refine ⟨(CoextendScalars.equiv j M).symm t, ?_⟩
    apply (CoextendScalars.equiv j L).injective
    apply LinearMap.ext
    intro s
    change f.hom (e s • u + a s • v + b s • w) = g s
    change f.hom u = _ at hu
    change f.hom v = _ at hv
    change f.hom w = _ at hw
    rw [map_add,map_add,map_smul,map_smul,map_smul,hu,hv,hw]
    have eq := congrArg g (recov s)
    simp only [map_add] at eq
    exact Eq.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (g.map_smul (e s) (1 : W)).symm
        (g.map_smul (a s) X).symm) (g.map_smul (b s) D).symm) eq
  have proj (P : ModuleCat.{0} W) (hp : Projective P) : Projective (F.obj P) :=
    (restrictCoextendScalarsAdj.{0,0,0} j).map_projective P hp
  have transfer (k : ℕ) (M : ModuleCat.{0} W) (h : HasProjectiveDimensionLE M k) :
      HasProjectiveDimensionLE (F.obj M) k := by
    induction k generalizing M with
    | zero =>
      exact projective_iff_hasProjectiveDimensionLT_one.mp
        (proj M (projective_iff_hasProjectiveDimensionLT_one.mpr h))
    | succ k ih =>
      have ex := M.shortExact_projectiveShortComplex
      have sm := ModuleCat.shortComplex_shortExact (M.projectiveShortComplex.map F)
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
          M.projectiveShortComplex).mp ex.exact)
        ex.moduleCat_injective_f ex.moduleCat_surjective_g
      apply (sm.hasProjectiveDimensionLT_X₃_iff k
        (proj M.projectiveShortComplex.X₂ inferInstance)).mpr
      exact ih _ ((ex.hasProjectiveDimensionLT_X₃_iff k inferInstance).mp h)
  let sectionMap : N ⟶ F.obj (G.obj N) := ModuleCat.ofHom
    (Y := F.obj (G.obj N))
    { toFun := fun x => (CoextendScalars.equiv j N).symm
        ((LinearMap.toSpanSingleton A N x).comp e)
      map_add' := by
        intro x y
        apply (CoextendScalars.equiv j N).injective
        apply LinearMap.ext
        intro s
        exact smul_add (e s) x y
      map_smul' := by
        intro r x
        apply (CoextendScalars.equiv j N).injective
        apply LinearMap.ext
        intro s
        let t : W := s
        change e s • r • x = e (t * j r) • x
        rw [er,mul_smul] }
  have ret : Retract N (F.obj (G.obj N)) := by
    refine ⟨sectionMap, (restrictCoextendScalarsAdj.{0,0,0} j).counit.app N, ?_⟩
    ext x
    change e (1 : W) • x = x
    rw [e1,one_smul]
  have := transfer n (G.obj N) (bound _)
  exact ret.hasProjectiveDimensionLT (n+1)
