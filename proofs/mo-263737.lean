import OMAStatements.S_mo_263737

namespace OMA.S_mo_263737_Proof

open OMA.S_mo_263737

/-! ### Helper lemmas for Sieves and Grothendieck Topologies -/

private lemma sieve_ext {S : SpaceCat} {C : InftyCat S} {c : C.Obj}
    {R T : Sieve C c} (h : ∀ {x : C.Obj} (f : C.hHom x c), R.mem f ↔ T.mem f) : R = T := by
  cases R with
  | mk rmem rclosed =>
    cases T with
    | mk tmem tclosed =>
      have hmem : @rmem = @tmem := by
        funext x f
        exact propext (h f)
      subst hmem
      rfl

private lemma covering_mono {S : SpaceCat} {C : InftyCat S}
    (τ : GrothendieckTopology C) {c : C.Obj} {R T : Sieve C c}
    (hsub : ∀ {x : C.Obj} (f : C.hHom x c), R.mem f → T.mem f)
    (hR : τ.IsCovering c R) : τ.IsCovering c T := by
  refine τ.covering_trans R T hR (fun x f hf => ?_)
  have hmax : pullbackSieve f T = maximalSieve C x := by
    apply sieve_ext
    intro y g
    constructor
    · intro _; trivial
    · intro _; exact T.closed g (hsub f hf)
  rw [hmax]
  exact τ.covering_max x

private lemma generated_restricted_covering {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C)
    (hC1 : IsCoveringDense i τ) {d : i.D.Obj} {T : Sieve C (i.obj d)}
    (hT : τ.IsCovering (i.obj d) T) :
    τ.IsCovering (i.obj d) (generatedSieve i (restrictedSieve i T)) := by
  refine τ.covering_trans T (generatedSieve i (restrictedSieve i T)) hT (fun x h hh => ?_)
  refine τ.covering_trans (subsiteSieve i x)
    (pullbackSieve h (generatedSieve i (restrictedSieve i T))) (hC1 x) (fun y k hk => ?_)
  rcases hk with ⟨d0, k1, k2, rfl⟩
  have hmax : pullbackSieve (C.hcomp k2 k1)
      (pullbackSieve h (generatedSieve i (restrictedSieve i T))) = maximalSieve C y := by
    apply sieve_ext
    intro z m
    constructor
    · intro _; trivial
    · intro _
      refine ⟨d0, C.hcomp k1 m, i.preimageH (C.hcomp h k2), ?_, ?_⟩
      · change T.mem (i.mapH (i.preimageH (C.hcomp h k2)))
        rw [i.mapH_preimageH]
        exact T.closed k2 hh
      · rw [i.mapH_preimageH, C.hassoc, C.hassoc, C.hassoc]
  rw [hmax]
  exact τ.covering_max y

/-! ### Part 1: Induced Grothendieck Topology -/

private def inducedTopology {S : SpaceCat} {C : InftyCat S}
    (i : FullSubCat C) (τ : GrothendieckTopology C)
    (hC1 : IsCoveringDense i τ) : GrothendieckTopology i.D where
  IsCovering := InducedCovering i τ
  covering_max := fun d => by
    have hmax : generatedSieve i (maximalSieve i.D d) = maximalSieve C (i.obj d) := by
      apply sieve_ext
      intro x f
      constructor
      · intro _; trivial
      · intro _
        refine ⟨d, f, i.D.hid d, trivial, ?_⟩
        rw [i.mapH_id, C.hid_left]
    change τ.IsCovering (i.obj d) (generatedSieve i (maximalSieve i.D d))
    rw [hmax]
    exact τ.covering_max (i.obj d)
  covering_pullback := fun {d d'} f R hR => by
    have hpb : τ.IsCovering (i.obj d') (pullbackSieve (i.mapH f) (generatedSieve i R)) :=
      τ.covering_pullback (i.mapH f) (generatedSieve i R) hR
    refine τ.covering_trans (pullbackSieve (i.mapH f) (generatedSieve i R))
      (generatedSieve i (pullbackSieve f R)) hpb (fun x h hh => ?_)
    rcases hh with ⟨d'', g, r, hr, hfeq⟩
    refine τ.covering_trans (subsiteSieve i x)
      (pullbackSieve h (generatedSieve i (pullbackSieve f R))) (hC1 x) (fun y k hk => ?_)
    rcases hk with ⟨d0, k1, k2, rfl⟩
    have hmax : pullbackSieve (C.hcomp k2 k1)
        (pullbackSieve h (generatedSieve i (pullbackSieve f R))) = maximalSieve C y := by
      apply sieve_ext
      intro z m
      constructor
      · intro _; trivial
      · intro _
        let u : i.D.hHom d0 d' := i.preimageH (C.hcomp h k2)
        let v : i.D.hHom d0 d'' := i.preimageH (C.hcomp g k2)
        have huv : i.D.hcomp f u = i.D.hcomp r v := by
          have hmap : i.mapH (i.D.hcomp f u) = i.mapH (i.D.hcomp r v) := by
            rw [i.mapH_comp, i.mapH_comp]
            dsimp only [u, v]
            rw [i.mapH_preimageH, i.mapH_preimageH, C.hassoc, C.hassoc, hfeq]
          have hpre := congrArg i.preimageH hmap
          rw [i.preimageH_mapH, i.preimageH_mapH] at hpre
          exact hpre
        refine ⟨d0, C.hcomp k1 m, u, ?_, ?_⟩
        · change R.mem (i.D.hcomp f u)
          rw [huv]
          exact R.closed v hr
        · dsimp only [u]
          rw [i.mapH_preimageH, C.hassoc, C.hassoc, C.hassoc]
    rw [hmax]
    exact τ.covering_max y
  covering_trans := fun {d} R T hR hT => by
    refine τ.covering_trans (generatedSieve i R) (generatedSieve i T) hR (fun x h hh => ?_)
    rcases hh with ⟨d', g, r, hr, rfl⟩
    have hcov : τ.IsCovering x (pullbackSieve g (generatedSieve i (pullbackSieve r T))) :=
      τ.covering_pullback g (generatedSieve i (pullbackSieve r T)) (hT d' r hr)
    refine covering_mono τ ?_ hcov
    intro y k hk
    rcases hk with ⟨d'', m, u, hu, hgk⟩
    refine ⟨d'', m, i.D.hcomp r u, hu, ?_⟩
    rw [i.mapH_comp, ← C.hassoc, hgk, C.hassoc]

/-! ### Part 2: Sufficiency (`SheafEquivalence`) -/

private lemma part2 {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {τ : GrothendieckTopology C} {PC : PShCat S C} {PD : PShCat S i.D}
    (K : KanTriple i PC PD) (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hC1 : IsCoveringDense i τ) (hC2 : IsLocallyKanDense K τ) :
    SheafEquivalence K τ τD := by
  have hepsAll : ∀ X : PC.Obj, IsLocalEquiv PC τ (K.epsBang X) :=
    K.epsBang_local_of_yoneda τ hC2
  have hunit : ∀ F, IsSheaf PC τ F → PShEquiv PC (K.etaLower F) := by
    intro F hF
    apply PC.yoneda_detects_equiv
    intro c
    have hmate := K.mate_identity (PC.yoneda c) F
    have hLHS : S.IsEquiv (S.comp (K.adjBang (K.iStar (PC.yoneda c)) F)
        (PC.precomp (K.epsBang (PC.yoneda c)) F)) :=
      S.equiv_comp (hC2 c F hF) (K.adjBang_equiv _ F)
    rw [hmate] at hLHS
    exact S.equiv_of_comp_left hLHS (K.adjLower_equiv (PC.yoneda c) (K.iStar F))
  refine ⟨?_, ?_, hunit, fun G _ => K.epsLower_equiv G, ?_, ?_⟩
  · -- iStar_preserves
    intro F hF d R hR
    have hR' : τ.IsCovering (i.obj d) (generatedSieve i R) := (hτD d R).mp hR
    have hsf_loc : IsLocalEquiv PC τ (K.sieveFactor R) := by
      intro F' hF'
      have hnat := congrArg (fun α => PC.precomp α F') (K.epsBang_nat (K.sieveFactor R))
      rw [PC.precomp_comp, PC.precomp_comp] at hnat
      have hbang_eq : S.IsEquiv (PC.precomp (K.iBangMap (K.iStarMap (K.sieveFactor R))) F') := by
        have hadj := K.adjBang_nat_left (K.iStarMap (K.sieveFactor R)) F'
        have hLHS : S.IsEquiv (S.comp (PD.precomp (K.iStarMap (K.sieveFactor R)) (K.iStar F'))
            (K.adjBang _ F')) :=
          S.equiv_comp (K.adjBang_equiv _ F') (K.sieveFactor_iStar_equiv R (K.iStar F')).1
        rw [hadj] at hLHS
        exact S.equiv_of_comp_left hLHS (K.adjBang_equiv _ F')
      have hRHS : S.IsEquiv (S.comp (PC.precomp (K.iBangMap (K.iStarMap (K.sieveFactor R))) F')
          (PC.precomp (K.epsBang _) F')) :=
        S.equiv_comp (hepsAll _ F' hF') hbang_eq
      rw [← hnat] at hRHS
      exact S.equiv_of_comp_left hRHS (hepsAll _ F' hF')
    have hcomm := congrArg (fun α => PC.precomp α F) (K.sieveFactor_comm R)
    rw [PC.precomp_comp, PC.precomp_comp] at hcomm
    have hLHS : S.IsEquiv (S.comp (PC.precomp (K.sieveFactor R) F)
        (PC.precomp (PC.sieveIncl (generatedSieve i R)) F)) :=
      S.equiv_comp (hF (i.obj d) (generatedSieve i R) hR') (hsf_loc F hF)
    rw [hcomm] at hLHS
    have hbang : S.IsEquiv (PC.precomp (K.iBangMap (PD.sieveIncl R)) F) :=
      S.equiv_of_comp_right hLHS (K.yonedaComp_equiv d F).1
    have hadj := K.adjBang_nat_left (PD.sieveIncl R) F
    have hRHS : S.IsEquiv (S.comp (K.adjBang (PD.sieveObj R) F)
        (PC.precomp (K.iBangMap (PD.sieveIncl R)) F)) :=
      S.equiv_comp hbang (K.adjBang_equiv _ F)
    rw [← hadj] at hRHS
    exact S.equiv_of_comp_right hRHS (K.adjBang_equiv _ F)
  · -- iLower_preserves
    intro G hG c R hR
    have hdesc : S.IsEquiv (PD.precomp (K.iStarMap (PC.sieveIncl R)) G) := by
      apply K.sieve_pullback_descent c R G
      intro d f
      have hcov : τ.IsCovering (i.obj d) (generatedSieve i (restrictedSieve i (pullbackSieve f R))) :=
        generated_restricted_covering i τ hC1 (τ.covering_pullback f R hR)
      exact hG d (restrictedSieve i (pullbackSieve f R)) ((hτD d _).mpr hcov)
    have hadj := K.adjLower_nat_left (PC.sieveIncl R) G
    have hLHS : S.IsEquiv (S.comp (PD.precomp (K.iStarMap (PC.sieveIncl R)) G)
        (K.adjLower (PC.yoneda c) G)) :=
      S.equiv_comp (K.adjLower_equiv _ G) hdesc
    rw [hadj] at hLHS
    exact S.equiv_of_comp_left hLHS (K.adjLower_equiv _ G)
  · -- iStar_fully_faithful
    intro F1 F2 _ hF2
    rw [← K.iStarMapSpace_eq F1 F2]
    exact S.equiv_comp (hunit F2 hF2 F1).2 (K.adjLower_equiv F1 (K.iStar F2))
  · -- iLower_fully_faithful
    intro G1 G2 _ _
    have heq := K.iLowerMapSpace_eq G1 G2
    have hRHS : S.IsEquiv (PD.precomp (K.epsLower G1) G2) := (K.epsLower_equiv G1 G2).1
    rw [← heq] at hRHS
    exact S.equiv_of_comp_left hRHS (K.adjLower_equiv (K.iLower G1) G2)

/-! ### Part 3: Necessity (`SheafEquivalence → IsLocallyKanDense`) -/

private lemma part3 {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {τ : GrothendieckTopology C} {PC : PShCat S C} {PD : PShCat S i.D}
    (K : KanTriple i PC PD) (τD : GrothendieckTopology i.D)
    (heqv : SheafEquivalence K τ τD) :
    IsLocallyKanDense K τ := by
  intro c F hF
  have hmate := K.mate_identity (PC.yoneda c) F
  have hRHS : S.IsEquiv (S.comp (K.adjLower (PC.yoneda c) (K.iStar F))
      (PC.postcomp (K.etaLower F) (PC.yoneda c))) :=
    S.equiv_comp (heqv.unit_equiv F hF (PC.yoneda c)).2 (K.adjLower_equiv _ _)
  rw [← hmate] at hRHS
  exact S.equiv_of_comp_left hRHS (K.adjBang_equiv _ F)

/-! ### Part 4: Automaticity under D-hypercomplete descent -/

private lemma part4 {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
    {τ : GrothendieckTopology C} {PC : PShCat S C} {PD : PShCat S i.D}
    (K : KanTriple i PC PD) (τD : GrothendieckTopology i.D)
    (hτD : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hC1 : IsCoveringDense i τ) (hHyp : IsHypercompleteDescent K τ) :
    IsLocallyKanDense K τ ∧ SheafEquivalence K τ τD := by
  have hC2 : IsLocallyKanDense K τ := by
    intro c
    apply hHyp
    intro Z
    have htri := K.triangle_bang (PC.yoneda c)
    constructor
    · have hpre := congrArg (fun α => PD.precomp α Z) htri
      rw [PD.precomp_comp, PD.precomp_id] at hpre
      have hid : S.IsEquiv (S.comp (PD.precomp (K.etaBang (K.iStar (PC.yoneda c))) Z)
          (PD.precomp (K.iStarMap (K.epsBang (PC.yoneda c))) Z)) := by
        rw [hpre]; exact S.equiv_id _
      exact S.equiv_of_comp_left hid (K.etaBang_equiv _ Z).1
    · have hpost := congrArg (fun α => PD.postcomp α Z) htri
      rw [PD.postcomp_comp, PD.postcomp_id] at hpost
      have hid : S.IsEquiv (S.comp (PD.postcomp (K.iStarMap (K.epsBang (PC.yoneda c))) Z)
          (PD.postcomp (K.etaBang (K.iStar (PC.yoneda c))) Z)) := by
        rw [hpost]; exact S.equiv_id _
      exact S.equiv_of_comp_right hid (K.etaBang_equiv _ Z).2
  exact ⟨hC2, part2 K τD hτD hC1 hC2⟩

/-! ### Part 5: Non-vacuity Witness -/

private def trivialSpaceCat : SpaceCat where
  Space := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  IsEquiv := fun _ => True
  equiv_id := fun _ => trivial
  equiv_comp := fun _ _ => trivial
  equiv_of_comp_right := fun _ _ => trivial
  equiv_of_comp_left := fun _ _ => trivial

private def twoObjCat : InftyCat trivialSpaceCat where
  Obj := Bool
  hHom := fun _ _ => Unit
  hid := fun _ => ()
  hcomp := fun _ _ => ()
  hid_left := fun _ => rfl
  hid_right := fun _ => rfl
  hassoc := fun _ _ _ => rfl
  Map := fun _ _ => PUnit.unit

private def oneObjCat : InftyCat trivialSpaceCat where
  Obj := Unit
  hHom := fun _ _ => Unit
  hid := fun _ => ()
  hcomp := fun _ _ => ()
  hid_left := fun _ => rfl
  hid_right := fun _ => rfl
  hassoc := fun _ _ _ => rfl
  Map := fun _ _ => PUnit.unit

private def properSubCat : FullSubCat twoObjCat where
  D := oneObjCat
  obj := fun _ => true
  mapH := fun _ => ()
  mapH_id := fun _ => rfl
  mapH_comp := fun _ _ => rfl
  preimageH := fun _ => ()
  mapH_preimageH := fun _ => rfl
  preimageH_mapH := fun _ => rfl
  mapSpace := fun _ _ => ()
  mapSpace_equiv := fun _ _ => trivial

private def chaoticTop : GrothendieckTopology twoObjCat where
  IsCovering := fun _ _ => True
  covering_max := fun _ => trivial
  covering_pullback := fun _ _ _ => trivial
  covering_trans := fun _ _ _ _ => trivial

private def trivialPSh (C : InftyCat trivialSpaceCat) : PShCat trivialSpaceCat C where
  Obj := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  Map := fun _ _ => PUnit.unit
  precomp := fun _ _ => ()
  postcomp := fun _ _ => ()
  precomp_id := fun _ _ => rfl
  precomp_comp := fun _ _ _ => rfl
  postcomp_id := fun _ _ => rfl
  postcomp_comp := fun _ _ _ => rfl
  yoneda := fun _ => PUnit.unit
  sieveObj := fun _ => PUnit.unit
  sieveIncl := fun _ => ()
  yoneda_detects_equiv := fun _ _ _ => ⟨trivial, trivial⟩

private def trivialKan :
    KanTriple properSubCat (trivialPSh twoObjCat) (trivialPSh oneObjCat) where
  iBang := fun _ => PUnit.unit
  iStar := fun _ => PUnit.unit
  iLower := fun _ => PUnit.unit
  iBangMap := fun _ => ()
  iStarMap := fun _ => ()
  iLowerMap := fun _ => ()
  iStarMapSpace := fun _ _ => ()
  iLowerMapSpace := fun _ _ => ()
  adjBang := fun _ _ => ()
  adjBang_equiv := fun _ _ => trivial
  adjBang_nat_left := fun _ _ => rfl
  etaBang := fun _ => ()
  epsBang := fun _ => ()
  epsBang_nat := fun _ => rfl
  triangle_bang := fun _ => rfl
  adjLower := fun _ _ => ()
  adjLower_equiv := fun _ _ => trivial
  adjLower_nat_left := fun _ _ => rfl
  etaLower := fun _ => ()
  epsLower := fun _ => ()
  etaBang_equiv := fun _ _ => ⟨trivial, trivial⟩
  epsLower_equiv := fun _ _ => ⟨trivial, trivial⟩
  iStarMapSpace_eq := fun _ _ => rfl
  iLowerMapSpace_eq := fun _ _ => rfl
  mate_identity := fun _ _ => rfl
  sieve_pullback_descent := fun _ _ _ _ => trivial
  yonedaComp := fun _ => ()
  yonedaComp_equiv := fun _ _ => ⟨trivial, trivial⟩
  sieveFactor := fun _ => ()
  sieveFactor_comm := fun _ => rfl
  sieveFactor_iStar_equiv := fun _ _ => ⟨trivial, trivial⟩
  epsBang_local_of_yoneda := fun _ _ _ _ _ => trivial

end OMA.S_mo_263737_Proof

theorem OMA.solution : type_of% @OMA.S_mo_263737.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S C i τ hC1
    exact ⟨OMA.S_mo_263737_Proof.inducedTopology i τ hC1, fun _ _ => Iff.rfl⟩
  · intro S C i τ PC PD K τD hτD hC1 hC2
    exact OMA.S_mo_263737_Proof.part2 K τD hτD hC1 hC2
  · intro S C i τ PC PD K τD heqv
    exact OMA.S_mo_263737_Proof.part3 K τD heqv
  · intro S C i τ PC PD K τD hτD hC1 hHyp
    exact OMA.S_mo_263737_Proof.part4 K τD hτD hC1 hHyp
  · exact ⟨OMA.S_mo_263737_Proof.trivialSpaceCat,
      OMA.S_mo_263737_Proof.twoObjCat,
      OMA.S_mo_263737_Proof.properSubCat,
      OMA.S_mo_263737_Proof.chaoticTop,
      OMA.S_mo_263737_Proof.trivialPSh OMA.S_mo_263737_Proof.twoObjCat,
      OMA.S_mo_263737_Proof.trivialPSh OMA.S_mo_263737_Proof.oneObjCat,
      OMA.S_mo_263737_Proof.trivialKan,
      ⟨false, fun _ h => Bool.noConfusion h⟩,
      fun _ => trivial,
      fun _ _ _ => trivial⟩
