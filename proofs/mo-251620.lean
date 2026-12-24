/-
Disproof of MathOverflow 251620: Model structure on spaces with local coefficients
Source: https://mathoverflow.net/questions/251620
-/
import OMAStatements.S_mo_251620

open CategoryTheory CategoryTheory.Limits
open scoped Classical

/-! ### Part 1: TopLocSys constructions, chain lemmas, pullback/pushout, ModelCategory extraction -/
namespace MO251620Proof

open OMA.S_mo_251620

noncomputable section

@[simp]
private lemma comp_map {X Y Z : TopLocSys} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map := rfl

@[simp]
private lemma comp_nat_app {X Y Z : TopLocSys} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : FundamentalGroupoid X.space) :
    (f ≫ g).nat.app x = f.nat.app x ≫ g.nat.app ⟨f.map x.as⟩ := rfl

private lemma hom_ext {X Y : TopLocSys} {f g : X ⟶ Y}
    (hm : f.map = g.map)
    (hn : ∀ (x : FundamentalGroupoid X.space) (a : X.sys.obj x),
      (f.nat.app x) a =
        (Y.sys.map (eqToHom (congrArg (fun m : X.space ⟶ Y.space =>
          FundamentalGroupoid.mk (m x.as)) hm.symm))) ((g.nat.app x) a)) :
    f = g := by
  change TopLocSys.Hom X Y at f g
  cases f with | mk mf nf =>
  cases g with | mk mg ng =>
  dsimp at hm hn
  subst hm
  congr 1
  ext x a
  have h := hn x a
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id] at h
  exact h

private abbrev ptTop : TopCat.{0} := TopCat.of PUnit

private abbrev zeroSys (X : TopCat.{0}) : FundamentalGroupoid X ⥤ AddCommGrpCat.{0} where
  obj _ := AddCommGrpCat.of PUnit
  map _ := 𝟙 _

private abbrev constSys (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    FundamentalGroupoid X ⥤ AddCommGrpCat.{0} where
  obj _ := A
  map _ := 𝟙 A

private abbrev sumSys {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) :
    FundamentalGroupoid X ⥤ AddCommGrpCat.{0} where
  obj x := AddCommGrpCat.of (F.obj x × G.obj x)
  map p := AddCommGrpCat.ofHom
    { toFun := fun v => ((F.map p) v.1, (G.map p) v.2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  map_id x := by ext ⟨a, b⟩ <;> simp
  map_comp p q := by ext ⟨a, b⟩ <;> simp

private abbrev freeQSys (X : TopCat.{0}) (e0 : X) :
    FundamentalGroupoid X ⥤ AddCommGrpCat.{0} where
  obj x := AddCommGrpCat.of (Path.Homotopic.Quotient e0 x.as →₀ ℚ)
  map p := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom (fun α => α.trans p))
  map_id x := by
    ext α
    simp [FundamentalGroupoid.id_eq_path_refl]
  map_comp p q := by
    ext α
    simp [FundamentalGroupoid.comp_eq, Function.comp_def]

private abbrev ptZero : TopLocSys := ⟨ptTop, zeroSys ptTop⟩

private abbrev ptConst (A : AddCommGrpCat.{0}) : TopLocSys := ⟨ptTop, constSys ptTop A⟩

private def toPtZero (X : TopLocSys) : X ⟶ ptZero where
  map := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom 0
      naturality := fun _ _ _ => by ext _; rfl }

private lemma toPtZero_unique {X : TopLocSys} (f g : X ⟶ ptZero) : f = g :=
  hom_ext (by ext _) (fun _ _ => rfl)

private def constPtMap (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    TopLocSys.mk X (constSys X A) ⟶ ptConst A where
  map := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  nat :=
    { app := fun _ => 𝟙 A
      naturality := fun _ _ _ => rfl }

private def ptConstToZero (A : AddCommGrpCat.{0}) : ptConst A ⟶ ptZero := toPtZero _

private def zeroToConst (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    TopLocSys.mk X (zeroSys X) ⟶ TopLocSys.mk X (constSys X A) where
  map := 𝟙 X
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom 0
      naturality := fun _ _ _ => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; intro _
        simp [zeroSys, constSys] }

/-! #### Chain complex lemmas -/

private lemma localChain_zeroSys_subsingleton (X : TopCat.{0}) (n : ℕ) :
    Subsingleton (localChain ⟨X, zeroSys X⟩ n) := by
  refine ⟨fun x y => ?_⟩
  ext σ

private lemma isLocalHomologyEquiv_zeroSys {X Y : TopCat.{0}}
    (f : TopLocSys.mk X (zeroSys X) ⟶ TopLocSys.mk Y (zeroSys Y)) :
    IsLocalHomologyEquiv f := by
  intro n
  have := localChain_zeroSys_subsingleton X n
  have := localChain_zeroSys_subsingleton Y n
  refine ⟨fun y _ => ⟨0, zero_mem _, ?_⟩, fun x _ _ => ?_⟩
  · rw [Subsingleton.elim (localChainMap f n 0 - y) 0]; exact zero_mem _
  · rw [Subsingleton.elim x 0]; exact zero_mem _

private lemma localBoundary_single (X : TopLocSys) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X.space))
    (a : X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    localBoundary X n (DFinsupp.single σ a) =
      DFinsupp.single (σ.comp (faceMap n 0))
        ((X.sys.map
          (FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
            eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
                (congrArg stdSimplex.vertex
                  ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm))) a) +
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        DFinsupp.single (σ.comp (faceMap n j.succ))
          ((X.sys.map
            (eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex j.succ.succAbove 0).trans
                (congrArg stdSimplex.vertex
                  (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm))) a) := by
  rw [localBoundary, DFinsupp.liftAddHom_apply_single, AddMonoidHom.add_apply]
  congr 1
  exact (AddMonoidHom.finsetSum_apply _ _ a).trans (Finset.sum_congr rfl fun _ _ => rfl)

private lemma localChainMap_single {X Y : TopLocSys} (f : X ⟶ Y) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X.space))
    (a : X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    localChainMap f n (DFinsupp.single σ a) =
      DFinsupp.single (f.map.hom.comp σ) ((f.nat.app ⟨σ (stdSimplex.vertex 0)⟩) a) := by
  rw [localChainMap, DFinsupp.liftAddHom_apply_single]
  rfl

private lemma localBoundary_comp_chainMap {X Y : TopLocSys} (f : X ⟶ Y) (n : ℕ)
    (x : localChain X (n + 1)) :
    localBoundary Y n (localChainMap f (n + 1) x) =
      localChainMap f n (localBoundary X n x) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ a r _ _ ih =>
    simp only [map_add, ih]
    congr 1
    let b : Y.sys.obj ⟨(f.map.hom.comp σ) (stdSimplex.vertex 0)⟩ :=
      (f.nat.app ⟨σ (stdSimplex.vertex 0)⟩) a
    have hL : localChainMap f (n + 1) (DFinsupp.single σ a) =
        DFinsupp.single (f.map.hom.comp σ) b := localChainMap_single f (n + 1) σ a
    rw [hL, localBoundary_single, localBoundary_single, map_add, map_sum]
    congr 1
    · refine Eq.trans ?_ (localChainMap_single f n _ _).symm
      congr 1
      have hnat_a := ConcreteCategory.congr_hom
        (f.nat.naturality
          (FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
            eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
                (congrArg stdSimplex.vertex
                  ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm))) a
      dsimp only [Functor.comp_map, FundamentalGroupoid.map_map,
        AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hnat_a
      refine Eq.trans ?_ hnat_a.symm
      congr 1
      have hq :
          ((FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
            eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
              ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
                (congrArg stdSimplex.vertex
                  ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm)) :
            FundamentalGroupoid.mk (σ (stdSimplex.vertex 0)) ⟶
              FundamentalGroupoid.mk ((σ.comp (faceMap n 0)) (stdSimplex.vertex 0))).map f.map.hom =
          FundamentalGroupoid.fromPath
            (Quotient.mk'' ((edge01StdPath n).map (f.map.hom.comp σ).continuous)) ≫
          eqToHom (congrArg (fun v => FundamentalGroupoid.mk ((f.map.hom.comp σ) v))
            ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
              (congrArg stdSimplex.vertex
                ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm) := by
        have hm := (FundamentalGroupoid.map f.map.hom).map_comp
          (FundamentalGroupoid.fromPath
            (Quotient.mk'' ((edge01StdPath n).map σ.continuous) : Path.Homotopic.Quotient _ _))
          (eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
            ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
              (congrArg stdSimplex.vertex
                ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm))
        have h1 :
            (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((edge01StdPath n).map σ.continuous) :
                Path.Homotopic.Quotient _ _)).map f.map.hom =
            FundamentalGroupoid.fromPath
              (Quotient.mk'' ((edge01StdPath n).map (f.map.hom.comp σ).continuous) :
                Path.Homotopic.Quotient _ _) :=
          congrArg (fun p => FundamentalGroupoid.fromPath
            (Quotient.mk'' p : Path.Homotopic.Quotient _ _)) (Path.ext (funext fun _ => rfl))
        exact hm.trans (congrArg₂ CategoryStruct.comp h1
          (eqToHom_map (FundamentalGroupoid.map f.map.hom) _))
      exact congrArg (fun m => (Y.sys.map m).hom) hq.symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul]
      congr 1
      refine Eq.trans ?_ (localChainMap_single f n _ _).symm
      congr 1
      have hnat_a := ConcreteCategory.congr_hom
        (f.nat.naturality
          (eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
            ((stdSimplex.map_vertex j.succ.succAbove 0).trans
              (congrArg stdSimplex.vertex
                (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm))) a
      dsimp only [Functor.comp_map, FundamentalGroupoid.map_map,
        AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hnat_a
      refine Eq.trans ?_ hnat_a.symm
      exact congrArg (fun m => (Y.sys.map m).hom b)
        (eqToHom_map (FundamentalGroupoid.map f.map.hom) _).symm

/-- `stdSimplex ℝ (Fin (n + 1))` is simply connected (convex, hence contractible). -/
private lemma stdSimplex_paths_homotopic {n : ℕ}
    {x y : stdSimplex ℝ (Fin (n + 1))} (p q : Path x y) :
    Path.Homotopic p q := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨stdSimplex.vertex 0, single_mem_stdSimplex ℝ 0⟩
  exact SimplyConnectedSpace.paths_homotopic p q

private lemma succAbove_comp_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (h : i.castSucc < j) :
    j.succAbove ∘ i.succAbove =
      i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt h)).succAbove := by
  funext k
  ext
  have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) h
  have hi : i.val < j.val := h
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma faceMap_comp (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (h : i.castSucc < j) :
    (faceMap (n + 1) j).comp (faceMap n i) =
      (faceMap (n + 1) i.castSucc).comp (faceMap n (j.pred (Fin.ne_zero_of_lt h))) := by
  ext w k
  change (stdSimplex.map j.succAbove (stdSimplex.map i.succAbove w)) k =
    (stdSimplex.map i.castSucc.succAbove
      (stdSimplex.map (j.pred (Fin.ne_zero_of_lt h)).succAbove w)) k
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, succAbove_comp_lt i j h]

/-- Canonical path in `Δⁿ⁺¹` from `v₀` to `(faceMap n i) v₀`. -/
private def faceBasePath (n : ℕ) (i : Fin (n + 2)) :
    Path (stdSimplex.vertex (0 : Fin (n + 2)) : stdSimplex ℝ (Fin (n + 2)))
      ((faceMap n i) (stdSimplex.vertex 0)) :=
  if h : i = 0 then
    (edge01StdPath n).cast rfl (by
      subst h
      change stdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) (stdSimplex.vertex (S := ℝ) 0) =
        stdSimplex.vertex (S := ℝ) 1
      rw [stdSimplex.map_vertex]
      rfl)
  else
    (Path.refl (stdSimplex.vertex (S := ℝ) 0)).cast rfl (by
      change stdSimplex.map i.succAbove (stdSimplex.vertex (S := ℝ) 0) =
        stdSimplex.vertex (S := ℝ) 0
      rw [stdSimplex.map_vertex]
      congr 1
      have hpos : (0 : Fin (n + 1)).castSucc < i := by
        rw [Fin.lt_def]; simp; exact Nat.pos_of_ne_zero (fun hz => h (Fin.ext hz))
      exact Fin.succAbove_of_castSucc_lt i 0 hpos)

private lemma localBoundary_single_sum (X : TopLocSys) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X.space))
    (a : X.sys.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    localBoundary X n (DFinsupp.single σ a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        DFinsupp.single (σ.comp (faceMap n i))
          ((X.sys.map (FundamentalGroupoid.fromPath
            (Quotient.mk'' ((faceBasePath n i).map σ.continuous)))) a) := by
  rw [localBoundary_single]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_zsmul]
    congr 2
    have h1 : eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
          ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
            (congrArg stdSimplex.vertex
              ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm) =
        (FundamentalGroupoid.map σ).map
          (eqToHom (congrArg FundamentalGroupoid.mk
            ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
              (congrArg stdSimplex.vertex
                ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm)) :=
      (eqToHom_map (FundamentalGroupoid.map σ) _).symm
    have h2 : FundamentalGroupoid.fromPath
          (Quotient.mk'' ((edge01StdPath n).map σ.continuous) : Path.Homotopic.Quotient _ _) =
        (FundamentalGroupoid.map σ).map
          (FundamentalGroupoid.fromPath
            (Quotient.mk'' (edge01StdPath n) :
              Path.Homotopic.Quotient (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2)))
                (stdSimplex.vertex (S := ℝ) (1 : Fin (n + 2))))) := rfl
    have h3 : FundamentalGroupoid.fromPath
          (Quotient.mk'' ((faceBasePath n 0).map σ.continuous) : Path.Homotopic.Quotient _ _) =
        (FundamentalGroupoid.map σ).map
          (FundamentalGroupoid.fromPath
            (Quotient.mk'' (faceBasePath n 0) :
              Path.Homotopic.Quotient (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2)))
                ((faceMap n 0) (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1)))))) := rfl
    have hsub : ∀ {u v : FundamentalGroupoid (stdSimplex ℝ (Fin (n + 2)))} (p q : u ⟶ v), p = q :=
      fun p q => Quotient.inductionOn₂ p q fun γ1 γ2 =>
        Quotient.sound (stdSimplex_paths_homotopic γ1 γ2)
    have hmor :
        FundamentalGroupoid.fromPath
            (Quotient.mk'' ((edge01StdPath n).map σ.continuous) : Path.Homotopic.Quotient _ _) ≫
          eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
            ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
              (congrArg stdSimplex.vertex
                ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm) =
        FundamentalGroupoid.fromPath
            (Quotient.mk'' ((faceBasePath n 0).map σ.continuous) :
              Path.Homotopic.Quotient _ _) := by
      rw [h1, h2, h3]
      exact ((FundamentalGroupoid.map σ).map_comp _ _).symm.trans
        (congrArg (FundamentalGroupoid.map σ).map (hsub _ _))
    exact congrArg (fun m => (X.sys.map m).hom) hmor
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ]
    congr 2
    have h1 : eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
          ((stdSimplex.map_vertex j.succ.succAbove 0).trans
            (congrArg stdSimplex.vertex
              (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm) =
        (FundamentalGroupoid.map σ).map
          (eqToHom (congrArg FundamentalGroupoid.mk
            ((stdSimplex.map_vertex j.succ.succAbove 0).trans
              (congrArg stdSimplex.vertex
                (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm)) :=
      (eqToHom_map (FundamentalGroupoid.map σ) _).symm
    have h3 : FundamentalGroupoid.fromPath
          (Quotient.mk'' ((faceBasePath n j.succ).map σ.continuous) : Path.Homotopic.Quotient _ _) =
        (FundamentalGroupoid.map σ).map
          (FundamentalGroupoid.fromPath
            (Quotient.mk'' (faceBasePath n j.succ) :
              Path.Homotopic.Quotient (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2)))
                ((faceMap n j.succ) (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1)))))) := rfl
    have hsub : ∀ {u v : FundamentalGroupoid (stdSimplex ℝ (Fin (n + 2)))} (p q : u ⟶ v), p = q :=
      fun p q => Quotient.inductionOn₂ p q fun γ1 γ2 =>
        Quotient.sound (stdSimplex_paths_homotopic γ1 γ2)
    have hmor :
        eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
          ((stdSimplex.map_vertex j.succ.succAbove 0).trans
            (congrArg stdSimplex.vertex
              (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm) =
        FundamentalGroupoid.fromPath
          (Quotient.mk'' ((faceBasePath n j.succ).map σ.continuous) :
            Path.Homotopic.Quotient _ _) := by
      rw [h1, h3]
      exact congrArg (FundamentalGroupoid.map σ).map (hsub _ _)
    exact congrArg (fun m => (X.sys.map m).hom a) hmor

private lemma localBoundary_localBoundary (X : TopLocSys) (n : ℕ)
    (x : localChain X (n + 2)) :
    localBoundary X n (localBoundary X (n + 1) x) = 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ a r _ _ ih =>
    rw [map_add, map_add, ih, add_zero, localBoundary_single_sum, map_sum]
    simp_rw [map_zsmul, localBoundary_single_sum, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product']
    let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
    let S_lt := S.filter fun p => p.2.castSucc < p.1
    let S_ge := S.filter fun p => ¬ (p.2.castSucc < p.1)
    have hprod : Finset.univ ×ˢ Finset.univ = S := Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.castSucc < p.1)]
    have hbij :
        ∑ p ∈ S_lt, ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
          DFinsupp.single
            (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
              (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
            ((σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2))
            ((X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((faceBasePath n p.2).map (σ.comp (faceMap (n + 1) p.1)).continuous))))
              ((X.sys.map (FundamentalGroupoid.fromPath
                (Quotient.mk'' ((faceBasePath (n + 1) p.1).map σ.continuous)))) a)) =
        - ∑ p ∈ S_ge, ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
          DFinsupp.single
            (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
              (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
            ((σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2))
            ((X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((faceBasePath n p.2).map (σ.comp (faceMap (n + 1) p.1)).continuous))))
              ((X.sys.map (FundamentalGroupoid.fromPath
                (Quotient.mk'' ((faceBasePath (n + 1) p.1).map σ.continuous)))) a)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt
        (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun hlt' => ?_⟩
        have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
        have h2 : p.1.val - 1 < p.2.val := by simpa [Fin.lt_def, h1] using hlt'
        have h3 : p.2.val < p.1.val := hlt
        omega
      · intro p1 _ p2 _ heq
        refine Prod.ext ?_ ?_
        · simpa [Fin.succ_pred] using congrArg Fin.succ (congrArg Prod.snd heq)
        · exact Fin.castSucc_injective _ (congrArg Prod.fst heq)
      · intro q hq
        have hge : q.1 ≤ q.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hq).2
        refine ⟨(q.2.succ, q.1.castPred (by
          intro hlast
          have h1 : q.1.val = n + 2 := by simpa [Fin.ext_iff] using hlast
          have h2 : q.2.val < n + 2 := q.2.isLt
          have h3 : q.1.val ≤ q.2.val := hge
          omega)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.castSucc_castPred]
          exact lt_of_le_of_lt hge Fin.castSucc_lt_succ
        · refine Prod.ext ?_ ?_ <;> simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hfc : (faceMap (n + 1) p.1).comp (faceMap n p.2) =
            (faceMap (n + 1) p.2.castSucc).comp (faceMap n (p.1.pred (Fin.ne_zero_of_lt hlt))) :=
          faceMap_comp n p.2 p.1 hlt
        have hsign : (-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val =
            -((-1 : ℤ) ^ p.2.castSucc.val *
              (-1 : ℤ) ^ (p.1.pred (Fin.ne_zero_of_lt hlt)).val) := by
          have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val + 1 = p.1.val := by
            rw [Fin.val_pred]; have : 0 < p.1.val := lt_of_le_of_lt (Nat.zero_le _) hlt; omega
          rw [← hpred, pow_succ]
          simp [Fin.val_castSucc]; ring
        rw [hsign, neg_smul]
        congr 1
        have h1 : ∀ (q1 : Fin (n + 3)) (q2 : Fin (n + 2)),
            (X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((faceBasePath n q2).map (σ.comp (faceMap (n + 1) q1)).continuous))))
              ((X.sys.map (FundamentalGroupoid.fromPath
                (Quotient.mk'' ((faceBasePath (n + 1) q1).map σ.continuous)))) a) =
            (X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' (((faceBasePath (n + 1) q1).trans
                ((faceBasePath n q2).map (faceMap (n +
                  1) q1).continuous)).map σ.continuous)))) a := by
          intro q1 q2
          rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← X.sys.map_comp]
          have hpath : ((faceBasePath (n + 1) q1).map σ.continuous).trans
              ((faceBasePath n q2).map (σ.comp (faceMap (n + 1) q1)).continuous) =
              ((faceBasePath (n + 1) q1).trans
                ((faceBasePath n q2).map (faceMap (n + 1) q1).continuous)).map σ.continuous := by
            ext t; simp [Path.trans_apply]
          congr 1
          exact congrArg (fun p => (X.sys.map (FundamentalGroupoid.fromPath (Quotient.mk'' p))).hom)
            hpath
        rw [h1 p.1 p.2, h1 p.2.castSucc (p.1.pred (Fin.ne_zero_of_lt hlt))]
        have hpt : (faceMap (n + 1) p.1) ((faceMap n p.2) (stdSimplex.vertex 0)) =
            (faceMap (n + 1) p.2.castSucc)
              ((faceMap n (p.1.pred (Fin.ne_zero_of_lt hlt))) (stdSimplex.vertex 0)) :=
          congrFun (congrArg DFunLike.coe hfc) (stdSimplex.vertex 0)
        have hcomp_s : (σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2) =
            (σ.comp (faceMap (n + 1) p.2.castSucc)).comp
              (faceMap n (p.1.pred (Fin.ne_zero_of_lt hlt))) := by
          ext w; change σ (((faceMap (n + 1) p.1).comp (faceMap n p.2)) w) = _; rw [hfc]; rfl
        let pL := (faceBasePath (n + 1) p.1).trans
          ((faceBasePath n p.2).map (faceMap (n + 1) p.1).continuous)
        let pR := (faceBasePath (n + 1) p.2.castSucc).trans
          ((faceBasePath n (p.1.pred (Fin.ne_zero_of_lt hlt))).map
            (faceMap (n + 1) p.2.castSucc).continuous)
        have hhom : Path.Homotopic (pL.cast rfl hpt.symm) pR := stdSimplex_paths_homotopic _ _
        have hsingle : ∀ {τ1 τ2 : C(stdSimplex ℝ (Fin (n + 1)), X.space)}
            {w1 w2 : stdSimplex ℝ (Fin (n + 3))}
            (hτ : τ1 = τ2) (hw : w1 = w2)
            (h1e : τ1 (stdSimplex.vertex 0) = σ w1)
            (h2e : τ2 (stdSimplex.vertex 0) = σ w2)
            (γ1 : Path (stdSimplex.vertex 0) w1) (γ2 : Path (stdSimplex.vertex 0) w2),
            Path.Homotopic (γ1.cast rfl hw.symm) γ2 →
            DFinsupp.single
              (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
                (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
              τ1 ((X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((γ1.map σ.continuous).cast rfl h1e)))) a) =
            DFinsupp.single
              (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)), X.space) =>
                (X.sys.obj ⟨τ (stdSimplex.vertex 0)⟩ : Type))
              τ2 ((X.sys.map (FundamentalGroupoid.fromPath
              (Quotient.mk'' ((γ2.map σ.continuous).cast rfl h2e)))) a) := by
          rintro τ1 _ w1 _ rfl rfl h1e h2e γ1 γ2 hγ
          congr 1
          refine congrArg (fun p => (X.sys.map (FundamentalGroupoid.fromPath p)).hom a) ?_
          have hγ' : Path.Homotopic γ1 γ2 := by simpa using hγ
          have hcast_hom : ∀ {x y y' : X.space} {p q : Path x y} (hy : y' = y),
              Path.Homotopic p q → Path.Homotopic (p.cast rfl hy) (q.cast rfl hy) := by
            rintro x y _ p q rfl h; exact h
          exact @Quotient.sound _ (Path.Homotopic.setoid _ _) _ _ (hcast_hom h1e (hγ'.map σ))
        congr 1
        exact hsingle hcomp_s hpt rfl rfl pL pR hhom
    rw [hbij, neg_add_cancel]

/-! #### Direct sum splitting of `localChain` -/

private def sumChainFst {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) : localChain ⟨X, sumSys F G⟩ n →+ localChain ⟨X, F⟩ n :=
  DFinsupp.liftAddHom fun σ =>
    (DFinsupp.singleAddHom _ σ).comp (AddMonoidHom.fst _ _)

private def sumChainSnd {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) : localChain ⟨X, sumSys F G⟩ n →+ localChain ⟨X, G⟩ n :=
  DFinsupp.liftAddHom fun σ =>
    (DFinsupp.singleAddHom _ σ).comp (AddMonoidHom.snd _ _)

private def sumChainInl {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) : localChain ⟨X, F⟩ n →+ localChain ⟨X, sumSys F G⟩ n :=
  DFinsupp.liftAddHom fun σ =>
    (DFinsupp.singleAddHom _ σ).comp (AddMonoidHom.inl _ _)

private def sumChainInr {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) : localChain ⟨X, G⟩ n →+ localChain ⟨X, sumSys F G⟩ n :=
  DFinsupp.liftAddHom fun σ =>
    (DFinsupp.singleAddHom _ σ).comp (AddMonoidHom.inr _ _)

private lemma sumChain_decomp {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) (x : localChain ⟨X, sumSys F G⟩ n) :
    sumChainInl F G n (sumChainFst F G n x) + sumChainInr F G n (sumChainSnd F G n x) = x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ v r _ _ ih =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ih]
    congr 1
    simp only [sumChainFst, sumChainSnd, sumChainInl, sumChainInr,
      DFinsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply]
    rw [← DFinsupp.single_add]
    cases v
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)

private lemma sumChainSnd_inr {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (n : ℕ) (x : localChain ⟨X, G⟩ n) :
    sumChainSnd F G n (sumChainInr F G n x) = x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ a r _ _ ih =>
    rw [map_add, map_add, ih]
    simp [sumChainSnd, sumChainInr]

private def sumFstHom {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) :
    TopLocSys.mk X (sumSys F G) ⟶ TopLocSys.mk X F where
  map := 𝟙 X
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
      naturality := fun x y p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; rintro ⟨a, b⟩
        have hq : p.map (ContinuousMap.id X) = p :=
          Quotient.inductionOn p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))
        change (F.map p) a = (F.map (p.map (ContinuousMap.id X))) a
        rw [hq]; rfl }

private def sumSndHom {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) :
    TopLocSys.mk X (sumSys F G) ⟶ TopLocSys.mk X G where
  map := 𝟙 X
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)
      naturality := fun x y p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; rintro ⟨a, b⟩
        have hq : p.map (ContinuousMap.id X) = p :=
          Quotient.inductionOn p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))
        change (G.map p) b = (G.map (p.map (ContinuousMap.id X))) b
        rw [hq]; rfl }

private def sumInlHom {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) :
    TopLocSys.mk X F ⟶ TopLocSys.mk X (sumSys F G) where
  map := 𝟙 X
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
      naturality := fun x y p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; intro a
        have hq : p.map (ContinuousMap.id X) = p :=
          Quotient.inductionOn p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))
        change ((F.map p) a, (0 : G.obj y)) =
          ((F.map (p.map (ContinuousMap.id X))) a, (G.map (p.map (ContinuousMap.id X))) 0)
        rw [hq, map_zero]; rfl }

private def sumInrHom {X : TopCat.{0}} (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) :
    TopLocSys.mk X G ⟶ TopLocSys.mk X (sumSys F G) where
  map := 𝟙 X
  nat :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.inr _ _)
      naturality := fun x y p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; intro b
        have hq : p.map (ContinuousMap.id X) = p :=
          Quotient.inductionOn p fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))
        change ((0 : F.obj y), (G.map p) b) =
          ((F.map (p.map (ContinuousMap.id X))) 0, (G.map (p.map (ContinuousMap.id X))) b)
        rw [hq, map_zero]; rfl }

private lemma localChainMap_sumFst {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ) :
    localChainMap (sumFstHom F G) n = sumChainFst F G n := by
  apply DFinsupp.addHom_ext; intro σ a; rfl

private lemma localChainMap_sumSnd {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ) :
    localChainMap (sumSndHom F G) n = sumChainSnd F G n := by
  apply DFinsupp.addHom_ext; intro σ a; rfl

private lemma localChainMap_sumInl {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ) :
    localChainMap (sumInlHom F G) n = sumChainInl F G n := by
  apply DFinsupp.addHom_ext; intro σ a; rfl

private lemma localChainMap_sumInr {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ) :
    localChainMap (sumInrHom F G) n = sumChainInr F G n := by
  apply DFinsupp.addHom_ext; intro σ a; rfl

private lemma sumChain_boundary_fst {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ)
    (x : localChain ⟨X, sumSys F G⟩ (n + 1)) :
    localBoundary ⟨X, F⟩ n (sumChainFst F G (n + 1) x) =
      sumChainFst F G n (localBoundary ⟨X, sumSys F G⟩ n x) := by
  rw [← localChainMap_sumFst, ← localChainMap_sumFst, localBoundary_comp_chainMap]

private lemma sumChain_boundary_snd {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ)
    (x : localChain ⟨X, sumSys F G⟩ (n + 1)) :
    localBoundary ⟨X, G⟩ n (sumChainSnd F G (n + 1) x) =
      sumChainSnd F G n (localBoundary ⟨X, sumSys F G⟩ n x) := by
  rw [← localChainMap_sumSnd, ← localChainMap_sumSnd, localBoundary_comp_chainMap]

private lemma sumChain_boundary_inr {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}) (n : ℕ)
    (x : localChain ⟨X, G⟩ (n + 1)) :
    localBoundary ⟨X, sumSys F G⟩ n (sumChainInr F G (n + 1) x) =
      sumChainInr F G n (localBoundary ⟨X, G⟩ n x) := by
  rw [← localChainMap_sumInr, ← localChainMap_sumInr, localBoundary_comp_chainMap]

private lemma localChainMap_comp {X Y Z : TopLocSys} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : localChain X n) :
    localChainMap (f ≫ g) n x = localChainMap g n (localChainMap f n x) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ a r _ _ ih =>
    let b : Y.sys.obj ⟨(f.map.hom.comp σ) (stdSimplex.vertex 0)⟩ :=
      (f.nat.app ⟨σ (stdSimplex.vertex 0)⟩) a
    have h1 : localChainMap f n (DFinsupp.single σ a) = DFinsupp.single (f.map.hom.comp σ) b :=
      localChainMap_single f n σ a
    rw [map_add, map_add, map_add, ih, h1, localChainMap_single, localChainMap_single]
    rfl

private lemma isLocalHomologyEquiv_sumInr_of_acyclic {X : TopCat.{0}}
    (F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0})
    (hF : ∀ n, localCycles ⟨X, F⟩ n ≤ localBoundaries ⟨X, F⟩ n) :
    IsLocalHomologyEquiv (sumInrHom F G) := by
  intro n
  refine ⟨fun y hy => ?_, fun x _ hbx => ?_⟩
  · have hy_fst : sumChainFst F G n y ∈ localCycles ⟨X, F⟩ n := by
      cases n with
      | zero => trivial
      | succ k =>
        change localBoundary ⟨X, F⟩ k (sumChainFst F G (k + 1) y) = 0
        rw [sumChain_boundary_fst, (show localBoundary ⟨X, sumSys F G⟩ k y = 0 from hy), map_zero]
    have hy_snd : sumChainSnd F G n y ∈ localCycles ⟨X, G⟩ n := by
      cases n with
      | zero => trivial
      | succ k =>
        change localBoundary ⟨X, G⟩ k (sumChainSnd F G (k + 1) y) = 0
        rw [sumChain_boundary_snd, (show localBoundary ⟨X, sumSys F G⟩ k y = 0 from hy), map_zero]
    obtain ⟨w, hw⟩ := hF n hy_fst
    refine ⟨sumChainSnd F G n y, hy_snd, ?_⟩
    rw [localChainMap_sumInr]
    have hdiff : sumChainInr F G n (sumChainSnd F G n y) - y =
        -sumChainInl F G n (sumChainFst F G n y) := by
      have hdec := sumChain_decomp F G n y
      calc sumChainInr F G n (sumChainSnd F G n y) - y
          = sumChainInr F G n (sumChainSnd F G n y) -
              (sumChainInl F G n (sumChainFst F G n y) +
                sumChainInr F G n (sumChainSnd F G n y)) := by rw [hdec]
        _ = -sumChainInl F G n (sumChainFst F G n y) := by abel
    rw [hdiff, ← hw]
    refine ⟨-sumChainInl F G (n + 1) w, ?_⟩
    rw [map_neg, ← localChainMap_sumInl, localBoundary_comp_chainMap, localChainMap_sumInl]
  · obtain ⟨w, hw⟩ := hbx
    rw [localChainMap_sumInr] at hw
    refine ⟨sumChainSnd F G (n + 1) w, ?_⟩
    rw [sumChain_boundary_snd, hw, sumChainSnd_inr]

private lemma isLocalHomologyEquiv_comp {X Y Z : TopLocSys} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsLocalHomologyEquiv f) (hg : IsLocalHomologyEquiv g) :
    IsLocalHomologyEquiv (f ≫ g) := by
  intro n
  refine ⟨fun z hz => ?_, fun x hx hbx => ?_⟩
  · obtain ⟨y, hy, ⟨wz, hwz⟩⟩ := (hg n).1 z hz
    obtain ⟨x, hx, ⟨wy, hwy⟩⟩ := (hf n).1 y hy
    refine ⟨x, hx, ⟨localChainMap g (n + 1) wy + wz, ?_⟩⟩
    rw [map_add, localBoundary_comp_chainMap, hwy, hwz, localChainMap_comp, map_sub]
    abel
  · rw [localChainMap_comp] at hbx
    have hfx : localChainMap f n x ∈ localCycles Y n := by
      cases n with
      | zero => trivial
      | succ k =>
        change localBoundary Y k (localChainMap f (k + 1) x) = 0
        rw [localBoundary_comp_chainMap, (show localBoundary X k x = 0 from hx), map_zero]
    exact (hf n).2 x hx ((hg n).2 _ hfx hbx)

private lemma isLocalHomologyEquiv_of_precomp_sumInr {X : TopCat.{0}}
    {F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}} {Y : TopLocSys}
    (hF : ∀ n, localCycles ⟨X, F⟩ n ≤ localBoundaries ⟨X, F⟩ n)
    (f : TopLocSys.mk X (sumSys F G) ⟶ Y)
    (hf : IsLocalHomologyEquiv f) :
    IsLocalHomologyEquiv (sumInrHom F G ≫ f) :=
  isLocalHomologyEquiv_comp _ _ (isLocalHomologyEquiv_sumInr_of_acyclic F G hF) hf

private lemma isLocalHomologyEquiv_of_postcomp_sumInr {X : TopCat.{0}}
    {F G : FundamentalGroupoid X ⥤ AddCommGrpCat.{0}} {Y : TopLocSys}
    (f : Y ⟶ TopLocSys.mk X G)
    (hf : IsLocalHomologyEquiv (f ≫ sumInrHom F G)) :
    IsLocalHomologyEquiv f := by
  intro n
  refine ⟨fun z hz => ?_, fun y hy hby => ?_⟩
  · have hzinr : localChainMap (sumInrHom F G) n z ∈ localCycles ⟨X, sumSys F G⟩ n := by
      cases n with
      | zero => trivial
      | succ k =>
        change localBoundary _ k (localChainMap (sumInrHom F G) (k + 1) z) = 0
        rw [localBoundary_comp_chainMap, (show localBoundary ⟨X, G⟩ k z = 0 from hz), map_zero]
    obtain ⟨y, hy, ⟨w, hw⟩⟩ := (hf n).1 _ hzinr
    refine ⟨y, hy, ⟨sumChainSnd F G (n + 1) w, ?_⟩⟩
    rw [sumChain_boundary_snd, hw, localChainMap_comp, localChainMap_sumInr, map_sub,
      sumChainSnd_inr, sumChainSnd_inr]
  · obtain ⟨w, hw⟩ := hby
    have hbinr : localChainMap (f ≫ sumInrHom F G) n y ∈ localBoundaries ⟨X, sumSys F G⟩ n := by
      refine ⟨sumChainInr F G (n + 1) w, ?_⟩
      rw [sumChain_boundary_inr, hw, localChainMap_comp, localChainMap_sumInr]
    exact (hf n).2 y hy hbinr

/-! #### Homology of a point `(*, const A)` -/

private def ptConstSimplex (n : ℕ) : C(stdSimplex ℝ (Fin (n + 1)), ptTop) :=
  ⟨fun _ => PUnit.unit, continuous_const⟩

private lemma ptConst_simplex_eq (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), ptTop)) :
    σ = ptConstSimplex n := by
  ext _

private lemma ptConst_chain_eq (A : AddCommGrpCat.{0}) (n : ℕ)
    (x : localChain (ptConst A) n) :
    x = DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex n) (x (ptConstSimplex n)) := by
  ext σ
  rw [ptConst_simplex_eq n σ]
  exact (DFinsupp.single_eq_same (β := fun _ => (A : Type))).symm

private lemma alt_sum_succ (n : ℕ) :
    (1 : ℤ) + ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_neg hk1, zero_add]
      rcases hk with ⟨m, rfl⟩
      rw [show m + m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_pos hk1]
      rw [Nat.not_even_iff_odd] at hk
      rcases hk with ⟨m, rfl⟩
      rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num

private lemma localBoundary_ptConst (A : AddCommGrpCat.{0}) (n : ℕ) (a : A) :
    localBoundary (ptConst A) n
      (DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex (n + 1)) a) =
      if Even n then 0 else DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex n) a := by
  rw [localBoundary_single]
  have h0 : (ptConstSimplex (n + 1)).comp (faceMap n 0) = ptConstSimplex n :=
    ptConst_simplex_eq n _
  change DFinsupp.single (β := fun _ => (A : Type)) ((ptConstSimplex (n +
    1)).comp (faceMap n 0)) a +
    ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
      DFinsupp.single (β := fun _ => (A : Type)) ((ptConstSimplex (n +
        1)).comp (faceMap n j.succ)) a = _
  have h1 :
      DFinsupp.single (β := fun _ => (A : Type)) ((ptConstSimplex (n + 1)).comp (faceMap n 0)) a =
      (1 : ℤ) • DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex n) a := by
    rw [one_zsmul, h0]
  have h2 :
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        DFinsupp.single (β := fun _ => (A : Type)) ((ptConstSimplex (n +
          1)).comp (faceMap n j.succ)) a =
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1)) •
        DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex n) a := by
    have hcongr :
        ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
          DFinsupp.single (β := fun _ => (A : Type)) ((ptConstSimplex (n +
            1)).comp (faceMap n j.succ)) a =
        ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
          DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex n) a :=
      Finset.sum_congr rfl fun j _ => by
        rw [ptConst_simplex_eq n ((ptConstSimplex (n + 1)).comp (faceMap n j.succ))]
    rw [hcongr, ← Finset.sum_smul]
  rw [h1, h2, ← add_zsmul, alt_sum_succ]
  split_ifs <;> simp

private lemma ptConst_boundaries_zero (A : AddCommGrpCat.{0}) :
    localBoundaries (ptConst A) 0 = ⊥ := by
  ext x
  simp only [localBoundaries, AddMonoidHom.mem_range, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨w, rfl⟩
    rw [ptConst_chain_eq A 1 w, localBoundary_ptConst]
    simp
  · rintro rfl
    exact ⟨0, map_zero _⟩

private lemma ptConst_cycles_le_boundaries (A : AddCommGrpCat.{0}) (n : ℕ) (hn : 1 ≤ n) :
    localCycles (ptConst A) n ≤ localBoundaries (ptConst A) n := by
  cases n with
  | zero => omega
  | succ k =>
    intro x hx
    rw [ptConst_chain_eq A (k + 1) x] at hx ⊢
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      refine ⟨DFinsupp.single (β := fun _ => (A : Type)) (ptConstSimplex (k + 2))
        (x (ptConstSimplex (k + 1))), ?_⟩
      rw [localBoundary_ptConst, if_neg hk1]
    · change localBoundary (ptConst A) k _ = 0 at hx
      rw [localBoundary_ptConst, if_neg hk] at hx
      have hx0 : x (ptConstSimplex (k + 1)) = 0 := by
        have := congrArg (fun z : localChain (ptConst A) k => z (ptConstSimplex k)) hx
        simpa using this
      rw [hx0, DFinsupp.single_zero]
      exact zero_mem _

/-! #### Pullback of `p : E ⟶ ptZero` along `ptConst A ⟶ ptZero` -/

private lemma isPullback_sumConst (E : TopLocSys) (A : AddCommGrpCat.{0}) :
    let EA : TopLocSys := ⟨E.space, sumSys E.sys (constSys E.space A)⟩
    let fstE : EA ⟶ E := sumFstHom E.sys (constSys E.space A)
    let pA : EA ⟶ ptConst A := sumSndHom E.sys (constSys E.space A) ≫ constPtMap E.space A
    IsPullback fstE pA (toPtZero E) (ptConstToZero A) := by
  intro EA fstE pA
  refine ⟨⟨toPtZero_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s m hm1 hm2 => ?_)⟩⟩
  · exact
      { map := s.fst.map
        nat :=
          { app := fun x => AddCommGrpCat.ofHom
              { toFun := fun a => ((s.fst.nat.app x) a, (s.snd.nat.app x) a)
                map_zero' := by ext <;> simp
                map_add' := fun a b => by ext <;> simp }
            naturality := fun x y p => by
              apply AddCommGrpCat.hom_ext
              apply AddMonoidHom.ext; intro a
              have h1 := ConcreteCategory.congr_hom (s.fst.nat.naturality p) a
              have h2 := ConcreteCategory.congr_hom (s.snd.nat.naturality p) a
              exact Prod.ext h1 h2 } }
  · refine hom_ext (rfl : s.fst.map ≫ 𝟙 E.space = s.fst.map) fun x a => ?_
    have heq : (E.sys.map (eqToHom rfl)).hom ((s.fst.nat.app x).hom a) =
      (s.fst.nat.app x).hom a := by
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact heq.symm
  · refine hom_ext (by ext _) fun x a => ?_
    rfl
  · have hmap : m.map = s.fst.map := by
      have := congrArg TopLocSys.Hom.map hm1
      exact (Category.comp_id m.map).symm.trans this
    refine hom_ext hmap fun x a => ?_
    change TopLocSys.Hom s.pt EA at m
    rcases m with ⟨mm, mn⟩
    dsimp at hmap
    subst hmap
    let m' : s.pt ⟶ EA := ⟨s.fst.map, mn⟩
    have hmap_eqToHom_id : ∀ {Y : TopLocSys} {u : FundamentalGroupoid Y.space} (h : u = u)
        (v : Y.sys.obj u), (Y.sys.map (eqToHom h)).hom v = v := by
      intro Y u h v; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    have hnat_eq : ∀ {Y : TopLocSys} {f g : s.pt ⟶ Y} (h : f = g) (hm : f.map = g.map),
        (f.nat.app x).hom a =
          (Y.sys.map (eqToHom (congrArg (fun k : s.pt.space ⟶ Y.space =>
            FundamentalGroupoid.mk (k x.as)) hm.symm))).hom ((g.nat.app x).hom a) := by
      rintro Y f _ rfl _; exact (hmap_eqToHom_id _ _).symm
    have h1 : ((m' ≫ fstE).nat.app x).hom a = (s.fst.nat.app x).hom a :=
      (hnat_eq hm1 (rfl : (m' ≫ fstE).map = s.fst.map)).trans (hmap_eqToHom_id _ _)
    have h2 : ((m' ≫ pA).nat.app x).hom a = (s.snd.nat.app x).hom a :=
      (hnat_eq hm2 (by ext _)).trans (hmap_eqToHom_id _ _)
    have hrhs : (EA.sys.map (eqToHom rfl)).hom
        (((s.fst.nat.app x).hom a, (s.snd.nat.app x).hom a) :
          (E.sys.obj ⟨s.fst.map x.as⟩ : Type) × (A : Type)) =
        ((s.fst.nat.app x).hom a, (s.snd.nat.app x).hom a) :=
      hmap_eqToHom_id _ _
    exact (Prod.ext h1 h2).trans hrhs.symm

/-! #### Pushout of `i : ⟨K, zeroSys K⟩ ⟶ E` along `zeroToConst K ℚ` for simply connected `K` -/

private def constToFreeQ {K : TopCat.{0}} [SimplyConnectedSpace K] (k0 : K)
    {X : TopCat.{0}} (φ : K ⟶ X) :
    TopLocSys.mk K (constSys K (AddCommGrpCat.of ℚ)) ⟶
      TopLocSys.mk X (freeQSys X (φ k0)) where
  map := φ
  nat :=
    { app := fun s => AddCommGrpCat.ofHom
        (Finsupp.singleAddHom
          (Path.Homotopic.Quotient.map
            (Quotient.mk'' (PathConnectedSpace.somePath k0 s.as) :
              Path.Homotopic.Quotient k0 s.as) φ.hom))
      naturality := fun s t p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext; intro q
        let γs : Path.Homotopic.Quotient k0 s.as :=
          Quotient.mk'' (PathConnectedSpace.somePath k0 s.as)
        let γt : Path.Homotopic.Quotient k0 t.as :=
          Quotient.mk'' (PathConnectedSpace.somePath k0 t.as)
        change Finsupp.single (γt.map φ.hom) q =
          Finsupp.mapDomain (fun α => α.trans (p.map φ.hom)) (Finsupp.single (γs.map φ.hom) q)
        rw [Finsupp.mapDomain_single]
        congr 1
        have hsub : γs.trans p = γt := Subsingleton.elim _ _
        have hcomp : (γs.map φ.hom).trans (p.map φ.hom) = (γs.trans p).map φ.hom :=
          ((FundamentalGroupoid.map φ.hom).map_comp γs p).symm
        rw [hcomp, hsub] }

private lemma isPushout_freeQ {K : TopCat.{0}} [SimplyConnectedSpace K] (k0 : K)
    (E : TopLocSys) (i : TopLocSys.mk K (zeroSys K) ⟶ E) :
    let Efree : TopLocSys := ⟨E.space, sumSys E.sys (freeQSys E.space (i.map k0))⟩
    let jQ : TopLocSys.mk K (zeroSys K) ⟶ TopLocSys.mk K (constSys K (AddCommGrpCat.of ℚ)) :=
      zeroToConst K (AddCommGrpCat.of ℚ)
    let iFree : TopLocSys.mk K (constSys K (AddCommGrpCat.of ℚ)) ⟶ Efree :=
      constToFreeQ k0 i.map ≫ sumInrHom E.sys (freeQSys E.space (i.map k0))
    let inlE : E ⟶ Efree := sumInlHom E.sys (freeQSys E.space (i.map k0))
    IsPushout jQ i iFree inlE := by
  intro Efree jQ iFree inlE
  let descOf (s : PushoutCocone jQ i) : Efree ⟶ s.pt := by
    have hmap : s.inl.map = i.map ≫ s.inr.map := by
      have := congrArg TopLocSys.Hom.map s.condition
      exact (Category.id_comp s.inl.map).symm.trans this
    let v0 : ℚ →+ s.pt.sys.obj ⟨s.inr.map (i.map k0)⟩ :=
      ((s.pt.sys.map (eqToHom (congrArg (fun m : K ⟶ s.pt.space =>
        FundamentalGroupoid.mk (m k0)) hmap))).hom).comp (s.inl.nat.app ⟨k0⟩).hom
    let appX (x : FundamentalGroupoid E.space) :
        (E.sys.obj x × (Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ)) →+
          s.pt.sys.obj ⟨s.inr.map x.as⟩ :=
      { toFun := fun v =>
          let fstV : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom v.1
          fstV +
            (Finsupp.liftAddHom fun α : Path.Homotopic.Quotient (i.map k0) x.as =>
              ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp v0) v.2
        map_zero' := by
          let fst0 : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom 0
          let g : (Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ) →+
              s.pt.sys.obj ⟨s.inr.map x.as⟩ :=
            Finsupp.liftAddHom fun α => ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp v0
          change fst0 + g 0 = 0
          have hf0 : fst0 = 0 := map_zero (s.inr.nat.app x).hom
          rw [hf0, map_zero, add_zero]
        map_add' := fun v1 v2 => by
          let f1 : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom v1.1
          let f2 : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom v2.1
          let f12 : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom (v1.1 + v2.1)
          let g : (Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ) →+
              s.pt.sys.obj ⟨s.inr.map x.as⟩ :=
            Finsupp.liftAddHom fun α => ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp v0
          have hfa : f12 = f1 + f2 := map_add (s.inr.nat.app x).hom v1.1 v2.1
          change f12 + g (v1.2 + v2.2) = (f1 + g v1.2) + (f2 + g v2.2)
          rw [hfa, map_add]
          abel }
    exact
      { map := s.inr.map
        nat :=
          { app := fun x => AddCommGrpCat.ofHom (appX x)
            naturality := fun x y p => by
              apply AddCommGrpCat.hom_ext
              apply AddMonoidHom.ext; rintro ⟨a, u⟩
              have h1 := ConcreteCategory.congr_hom (s.inr.nat.naturality p) a
              let fy : s.pt.sys.obj ⟨s.inr.map y.as⟩ := (s.inr.nat.app y).hom ((E.sys.map p).hom a)
              let fx : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom a
              have h1' : fy = (s.pt.sys.map (p.map s.inr.map.hom)).hom fx := h1
              change fy +
                (Finsupp.liftAddHom fun α : Path.Homotopic.Quotient (i.map k0) y.as =>
                  ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp v0)
                  (Finsupp.mapDomain (fun α => α.trans p) u) =
                (s.pt.sys.map (p.map s.inr.map.hom)).hom
                  (fx +
                    (Finsupp.liftAddHom fun α : Path.Homotopic.Quotient (i.map k0) x.as =>
                      ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp v0) u)
              rw [map_add, h1']
              congr 1
              induction u using Finsupp.induction_linear with
              | zero => simp
              | add u1 u2 ih1 ih2 =>
                rw [Finsupp.mapDomain_add, map_add, map_add, map_add, ih1, ih2]
              | single α q =>
                rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single,
                  Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
                  AddMonoidHom.comp_apply]
                have hmc : (α.trans p).map s.inr.map.hom =
                    (α.map s.inr.map.hom).trans (p.map s.inr.map.hom) :=
                  (FundamentalGroupoid.map s.inr.map.hom).map_comp α p
                rw [hmc]
                exact ConcreteCategory.congr_hom
                  (s.pt.sys.map_comp (α.map s.inr.map.hom) (p.map s.inr.map.hom)) (v0 q) } }
  have hdesc_app : ∀ (s : PushoutCocone jQ i) (hmap : s.inl.map = i.map ≫ s.inr.map)
      (x : FundamentalGroupoid E.space) (a : E.sys.obj x)
      (u : Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ)
      (fx : s.pt.sys.obj ⟨s.inr.map x.as⟩) (hfx : fx = (s.inr.nat.app x).hom a),
      (((descOf s).nat.app x).hom (a, u) : s.pt.sys.obj ⟨s.inr.map x.as⟩) =
        fx +
          (Finsupp.liftAddHom fun α : Path.Homotopic.Quotient (i.map k0) x.as =>
            ((s.pt.sys.map (α.map s.inr.map.hom)).hom).comp
              (((s.pt.sys.map (eqToHom (congrArg (fun m : K ⟶ s.pt.space =>
                FundamentalGroupoid.mk (m k0)) hmap))).hom).comp (s.inl.nat.app ⟨k0⟩).hom)) u := by
    intro s hmap x a u fx hfx
    subst hfx
    rfl
  refine ⟨⟨hom_ext (rfl : (jQ ≫ iFree).map = (i ≫ inlE).map)
      (fun x u => by
        cases u
        have h0 : (0 : PUnit) = PUnit.unit := rfl
        rw [← h0, map_zero, map_zero]
        exact (map_zero _).symm)⟩,
    ⟨PushoutCocone.IsColimit.mk _ descOf (fun s => ?_) (fun s => ?_)
      (fun s m hm1 hm2 => ?_)⟩⟩
  · have hmap : s.inl.map = i.map ≫ s.inr.map := by
      have := congrArg TopLocSys.Hom.map s.condition
      exact (Category.id_comp s.inl.map).symm.trans this
    refine hom_ext (hmap.symm) fun t q => ?_
    let γ : Path.Homotopic.Quotient k0 t.as :=
      Quotient.mk'' (PathConnectedSpace.somePath k0 t.as)
    have hL : (((iFree ≫ descOf s).nat.app t).hom q : s.pt.sys.obj ⟨s.inr.map (i.map t.as)⟩) =
        ((descOf s).nat.app ⟨i.map t.as⟩).hom (0, Finsupp.single (γ.map i.map.hom) q) := rfl
    have hf0t : (0 : s.pt.sys.obj ⟨s.inr.map (i.map t.as)⟩) =
        (s.inr.nat.app ⟨i.map t.as⟩).hom 0 := (map_zero (s.inr.nat.app ⟨i.map t.as⟩).hom).symm
    rw [hL, hdesc_app s hmap ⟨i.map t.as⟩ 0 (Finsupp.single (γ.map i.map.hom) q) 0 hf0t]
    rw [zero_add, Finsupp.liftAddHom_apply_single]
    change (s.pt.sys.map ((γ.map i.map.hom).map s.inr.map.hom)).hom
        ((s.pt.sys.map (eqToHom (congrArg (fun m : K ⟶ s.pt.space =>
          FundamentalGroupoid.mk (m k0)) hmap))).hom ((s.inl.nat.app ⟨k0⟩).hom q)) =
      (s.pt.sys.map (eqToHom (congrArg (fun m : K ⟶ s.pt.space =>
        FundamentalGroupoid.mk (m t.as)) hmap))).hom ((s.inl.nat.app t).hom q)
    have hnat := ConcreteCategory.congr_hom (s.inl.nat.naturality γ) q
    change (s.inl.nat.app t).hom q =
      (s.pt.sys.map (γ.map s.inl.map.hom)).hom ((s.inl.nat.app ⟨k0⟩).hom q) at hnat
    rw [hnat]
    have hcomp_l := ConcreteCategory.congr_hom
      (s.pt.sys.map_comp
        (eqToHom (congrArg (fun m : K ⟶ s.pt.space => FundamentalGroupoid.mk (m k0)) hmap))
        ((γ.map i.map.hom).map s.inr.map.hom)) ((s.inl.nat.app ⟨k0⟩).hom q)
    have hcomp_r := ConcreteCategory.congr_hom
      (s.pt.sys.map_comp (γ.map s.inl.map.hom)
        (eqToHom (congrArg (fun m : K ⟶ s.pt.space => FundamentalGroupoid.mk (m t.as)) hmap)))
      ((s.inl.nat.app ⟨k0⟩).hom q)
    change (s.pt.sys.map _ ≫ s.pt.sys.map _).hom _ = (s.pt.sys.map _ ≫ s.pt.sys.map _).hom _
    rw [← hcomp_l, ← hcomp_r]
    apply congrArg (fun m => (s.pt.sys.map m).hom ((s.inl.nat.app ⟨k0⟩).hom q))
    clear hcomp_l hcomp_r
    generalize s.inl.map = f at hmap ⊢
    subst hmap
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Quotient.inductionOn γ fun _ => congrArg Quotient.mk'' (Path.ext (funext fun _ => rfl))
  · have hmap : s.inl.map = i.map ≫ s.inr.map := by
      have := congrArg TopLocSys.Hom.map s.condition
      exact (Category.id_comp s.inl.map).symm.trans this
    refine hom_ext (Category.id_comp _) fun x a => ?_
    let fx : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom a
    have hL : (((inlE ≫ descOf s).nat.app x).hom a : s.pt.sys.obj ⟨s.inr.map x.as⟩) =
        ((descOf s).nat.app x).hom (a, 0) := rfl
    rw [hL, hdesc_app s hmap x a 0 fx rfl, map_zero, add_zero]
    have hmap_eqToHom_id : ∀ {u : FundamentalGroupoid s.pt.space} (h : u = u)
        (w : s.pt.sys.obj u), (s.pt.sys.map (eqToHom h)).hom w = w := by
      intro u h w; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
    exact (hmap_eqToHom_id _ fx).symm
  · have hm_map : m.map = s.inr.map := by
      have := congrArg TopLocSys.Hom.map hm2
      exact (Category.id_comp m.map).symm.trans this
    have hmap : s.inl.map = i.map ≫ s.inr.map := by
      have := congrArg TopLocSys.Hom.map s.condition
      exact (Category.id_comp s.inl.map).symm.trans this
    refine hom_ext hm_map fun x v => ?_
    rcases v with ⟨a, u⟩
    change TopLocSys.Hom Efree s.pt at m
    rcases m with ⟨mm, mn⟩
    dsimp at hm_map
    subst hm_map
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id]
    let fx : s.pt.sys.obj ⟨s.inr.map x.as⟩ := (s.inr.nat.app x).hom a
    rw [hdesc_app s hmap x a u fx rfl]
    have split_au : ((a, u) : E.sys.obj x × (Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ)) =
        (a, 0) + (0, u) := Prod.ext (add_zero a).symm (zero_add u).symm
    rw [split_au, map_add]
    clear split_au
    congr 1
    · let m' : Efree ⟶ s.pt := ⟨s.inr.map, mn⟩
      have hmap_eqToHom_id : ∀ {Y : TopLocSys} {u : FundamentalGroupoid Y.space} (h : u = u)
          (w : Y.sys.obj u), (Y.sys.map (eqToHom h)).hom w = w := by
        intro Y u h w; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
      have hnat_eq : ∀ {f g : E ⟶ s.pt} (h : f = g) (hm : f.map = g.map),
          (f.nat.app x).hom a =
            (s.pt.sys.map (eqToHom (congrArg (fun k : E.space ⟶ s.pt.space =>
              FundamentalGroupoid.mk (k x.as)) hm.symm))).hom ((g.nat.app x).hom a) := by
        rintro f _ rfl _; exact (hmap_eqToHom_id _ _).symm
      exact (hnat_eq hm2 (rfl : (inlE ≫ m').map = s.inr.map)).trans (hmap_eqToHom_id _ _)
    · induction u using Finsupp.induction_linear with
      | zero =>
        have h0 : ((0 : E.sys.obj x), (0 : Path.Homotopic.Quotient (i.map k0) x.as →₀ ℚ)) = 0 := rfl
        rw [h0, map_zero, map_zero]; rfl
      | add u1 u2 ih1 ih2 =>
        have hsp : ((0 : E.sys.obj x), u1 + u2) = ((0, u1) : E.sys.obj x × _) + (0, u2) :=
          Prod.ext (add_zero 0).symm rfl
        rw [hsp, map_add, map_add, ih1, ih2]; rfl
      | single α q =>
        have hnat := ConcreteCategory.congr_hom (mn.naturality α)
          ((0 : E.sys.obj ⟨i.map k0⟩),
            Finsupp.single (Path.Homotopic.Quotient.refl (i.map k0)) q)
        change (mn.app x).hom ((E.sys.map α).hom 0,
            Finsupp.mapDomain (fun β => β.trans α)
              (Finsupp.single (Path.Homotopic.Quotient.refl (i.map k0)) q)) =
          (s.pt.sys.map (α.map s.inr.map.hom)).hom
            ((mn.app ⟨i.map k0⟩).hom (0,
              Finsupp.single (Path.Homotopic.Quotient.refl (i.map k0)) q)) at hnat
        rw [map_zero, Finsupp.mapDomain_single, Path.Homotopic.Quotient.refl_trans] at hnat
        rw [hnat, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
        congr 1
        have hrefl :
            Path.Homotopic.Quotient.map
              (Quotient.mk'' (PathConnectedSpace.somePath k0 k0) :
                Path.Homotopic.Quotient k0 k0) i.map.hom =
              Path.Homotopic.Quotient.refl (i.map k0) := by
          have hloop : (Quotient.mk'' (PathConnectedSpace.somePath k0 k0) :
              Path.Homotopic.Quotient k0 k0) = Path.Homotopic.Quotient.refl k0 :=
            Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)
          rw [hloop]
          rfl
        have hnat_eq : ∀ {f g : TopLocSys.mk K (constSys K (AddCommGrpCat.of ℚ)) ⟶ s.pt}
            (h : f = g) (hm : f.map = g.map),
            (f.nat.app ⟨k0⟩).hom q =
              (s.pt.sys.map (eqToHom (congrArg (fun k : K ⟶ s.pt.space =>
                FundamentalGroupoid.mk (k k0)) hm.symm))).hom ((g.nat.app ⟨k0⟩).hom q) := by
          rintro f _ rfl _; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
        have h1 := hnat_eq hm1 hmap.symm
        change (mn.app ⟨i.map k0⟩).hom (0, Finsupp.single (Path.Homotopic.Quotient.map
            (Quotient.mk'' (PathConnectedSpace.somePath k0 k0) :
              Path.Homotopic.Quotient k0 k0) i.map.hom) q) =
          (s.pt.sys.map (eqToHom (congrArg (fun k : K ⟶ s.pt.space =>
            FundamentalGroupoid.mk (k k0)) hmap))).hom ((s.inl.nat.app ⟨k0⟩).hom q) at h1
        rw [hrefl] at h1
        exact h1

/-! #### Path-connectedness of `X_E` from `H_0(X_E; ℤ) ≅ H_0(*; ℤ)` -/

private lemma pathConnected_of_constPtMap_equiv_int (X : TopCat.{0})
    (heq : IsLocalHomologyEquiv (constPtMap X (AddCommGrpCat.of ℤ))) :
    PathConnectedSpace X := by
  have hne : Nonempty X := by
    obtain ⟨x, _, ⟨w, hw⟩⟩ := (heq 0).1 (DFinsupp.single (ptConstSimplex 0) (1 : ℤ)) trivial
    have hbw : localBoundary (ptConst (AddCommGrpCat.of ℤ)) 0 w = 0 := by
      have : localBoundary (ptConst (AddCommGrpCat.of ℤ)) 0 w ∈
          localBoundaries (ptConst (AddCommGrpCat.of ℤ)) 0 := ⟨w, rfl⟩
      rw [ptConst_boundaries_zero] at this
      exact this
    rw [hbw] at hw
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, map_zero, zero_sub] at hw
      have h0 := congrArg (fun z : localChain (ptConst (AddCommGrpCat.of ℤ)) 0 =>
        z (ptConstSimplex 0)) hw
      simp at h0
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    apply hx_ne
    ext σ
    exact (hempty.false (σ (stdSimplex.vertex 0))).elim
  refine ⟨hne, fun a b => ?_⟩
  let σa : C(stdSimplex ℝ (Fin 1), X) := ⟨fun _ => a, continuous_const⟩
  let σb : C(stdSimplex ℝ (Fin 1), X) := ⟨fun _ => b, continuous_const⟩
  let ca : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 := DFinsupp.single σa (1 : ℤ)
  let cb : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 := DFinsupp.single σb (1 : ℤ)
  have hmem : ca - cb ∈ localBoundaries ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 := by
    apply (heq 0).2 _ trivial
    rw [map_sub]
    have hcab : localChainMap (constPtMap X (AddCommGrpCat.of ℤ)) 0 ca =
        localChainMap (constPtMap X (AddCommGrpCat.of ℤ)) 0 cb := by
      have ha1 := localChainMap_single (constPtMap X (AddCommGrpCat.of ℤ)) 0 σa (1 : ℤ)
      have hb1 := localChainMap_single (constPtMap X (AddCommGrpCat.of ℤ)) 0 σb (1 : ℤ)
      have hσa : (constPtMap X (AddCommGrpCat.of ℤ)).map.hom.comp σa = ptConstSimplex 0 :=
        ptConst_simplex_eq 0 _
      have hσb : (constPtMap X (AddCommGrpCat.of ℤ)).map.hom.comp σb = ptConstSimplex 0 :=
        ptConst_simplex_eq 0 _
      have hca_eq : ca =
        @DFinsupp.single _ _ _ (fun _ _ => Classical.propDecidable _) σa (1 : ℤ) := by
        ext τ; by_cases h : σa = τ <;> simp [ca, DFinsupp.single_apply, h]
      have hcb_eq : cb =
        @DFinsupp.single _ _ _ (fun _ _ => Classical.propDecidable _) σb (1 : ℤ) := by
        ext τ; by_cases h : σb = τ <;> simp [cb, DFinsupp.single_apply, h]
      rw [hca_eq, hcb_eq, ha1, hb1, hσa, hσb]
      rfl
    rw [hcab, sub_self]
    exact zero_mem _
  let χ : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 →+ ℤ :=
    DFinsupp.liftAddHom fun σ =>
      if Joined a (σ (stdSimplex.vertex 0)) then AddMonoidHom.id _ else 0
  have hχ_single : ∀ (σ : C(stdSimplex ℝ (Fin 1), X))
      (z : ({ space := X, sys := constSys X (AddCommGrpCat.of ℤ) } : TopLocSys).sys.obj
        ⟨σ (stdSimplex.vertex 0)⟩),
      χ (DFinsupp.single σ z) = if Joined a (σ (stdSimplex.vertex 0)) then (z : ℤ) else 0 := by
    intro σ z
    dsimp only [χ]
    have := DFinsupp.liftAddHom_apply_single
      (fun τ : C(stdSimplex ℝ (Fin 1), X) =>
        if Joined a (τ (stdSimplex.vertex 0)) then
          AddMonoidHom.id
            ((TopLocSys.mk X (constSys X (AddCommGrpCat.of ℤ))).sys.obj
              ⟨τ (stdSimplex.vertex 0)⟩ : Type)
        else 0) σ z
    refine this.trans ?_
    split_ifs <;> rfl
  have hχ_bdry : ∀ w, χ (localBoundary ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 w) = 0 := by
    intro w
    induction w using DFinsupp.induction with
    | h0 => simp
    | ha τ c r _ _ ih =>
      rw [map_add, map_add, ih, add_zero, localBoundary_single, Fin.sum_univ_one]
      simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_zsmul, map_add, map_neg]
      have h0 : (τ.comp (faceMap 0 0)) (stdSimplex.vertex 0) = τ (stdSimplex.vertex 1) := by
        change τ (stdSimplex.map (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0)) = _
        rw [stdSimplex.map_vertex]
        rfl
      have h1 : (τ.comp (faceMap 0 (Fin.succ 0))) (stdSimplex.vertex 0) =
        τ (stdSimplex.vertex 0) := by
        change τ (stdSimplex.map (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0)) = _
        rw [stdSimplex.map_vertex]
        rfl
      have hjoin : Joined (τ (stdSimplex.vertex 0)) (τ (stdSimplex.vertex 1)) :=
        ⟨(edge01StdPath 0).map τ.continuous⟩
      have hiff : Joined a (τ (stdSimplex.vertex 1)) ↔ Joined a (τ (stdSimplex.vertex 0)) :=
        ⟨fun h => h.trans hjoin.symm, fun h => h.trans hjoin⟩
      have hL := hχ_single (τ.comp (faceMap 0 0)) c
      have hR := hχ_single (τ.comp (faceMap 0 (Fin.succ 0))) c
      have hsum : χ (DFinsupp.single (τ.comp (faceMap 0 0)) c) +
          -χ (DFinsupp.single (τ.comp (faceMap 0 (Fin.succ 0))) c) = 0 := by
        refine (congrArg₂ (fun u v : ℤ => u + -v) hL hR).trans ?_
        rw [h0, h1, hiff]
        split_ifs
        · exact add_neg_cancel (c : ℤ)
        · exact add_neg_cancel (0 : ℤ)
      convert hsum using 2
      · exact congrArg χ (by ext i; simp only [DFinsupp.single_apply]; split_ifs <;> rfl)
      · exact congrArg (fun z => -χ z)
          (by ext i; simp only [DFinsupp.single_apply]; split_ifs <;> rfl)
  obtain ⟨w, hw⟩ := hmem
  have h0 := hχ_bdry w
  rw [hw, map_sub] at h0
  have hχa : χ ca = 1 := by
    dsimp only [ca]
    rw [hχ_single]
    change (if Joined a a then (1 : ℤ) else 0) = 1
    rw [if_pos (Joined.refl a)]
  have hχb : χ cb = if Joined a b then 1 else 0 := by
    dsimp only [cb]
    rw [hχ_single]
    rfl
  rw [hχa, hχb] at h0
  by_contra hnot
  rw [if_neg hnot] at h0
  norm_num at h0

/-! #### Master ModelCategory extraction theorem -/

private theorem extract_model_space
    (M : HomotopicalAlgebra.ModelCategory TopLocSys)
    (hW : @HomotopicalAlgebra.weakEquivalences TopLocSys _ M.categoryWithWeakEquivalences =
      localHomologyEquiv)
    (K : TopCat.{0}) [SimplyConnectedSpace K] (k0 : K) :
    ∃ (X : TopCat.{0}) (e0 : X) (φ : K ⟶ X),
      φ k0 = e0 ∧
      PathConnectedSpace X ∧
      (localCycles ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 ≤
        localBoundaries ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1) ∧
      (∀ n, 1 ≤ n →
        localCycles ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n ≤
          localBoundaries ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n) ∧
      IsLocalHomologyEquiv (constToFreeQ k0 φ) := by
  let _ : HomotopicalAlgebra.ModelCategory TopLocSys := M
  have hW_iff : ∀ {A B : TopLocSys} (g : A ⟶ B),
      HomotopicalAlgebra.weakEquivalences TopLocSys g ↔ IsLocalHomologyEquiv g := by
    intro A B g
    exact congrFun (congrFun (congrFun hW A) B) g |> eq_iff_iff.mp
  let f0 : TopLocSys.mk K (zeroSys K) ⟶ ptZero := toPtZero _
  have hf0_weq : HomotopicalAlgebra.weakEquivalences TopLocSys f0 :=
    (hW_iff f0).2 (isLocalHomologyEquiv_zeroSys f0)
  let fac := MorphismProperty.factorizationData
    (HomotopicalAlgebra.cofibrations TopLocSys)
    (HomotopicalAlgebra.trivialFibrations TopLocSys) f0
  let E := fac.Z
  let i := fac.i
  let p := fac.p
  have hi_cof : HomotopicalAlgebra.cofibrations TopLocSys i := fac.hi
  have hp_tfib : HomotopicalAlgebra.trivialFibrations TopLocSys p := fac.hp
  have hp_weq : HomotopicalAlgebra.weakEquivalences TopLocSys p := hp_tfib.2
  have hi_weq : HomotopicalAlgebra.weakEquivalences TopLocSys i :=
    MorphismProperty.of_postcomp (HomotopicalAlgebra.weakEquivalences TopLocSys) i p hp_weq
      (by rwa [fac.fac])
  have hi_tcof : HomotopicalAlgebra.trivialCofibrations TopLocSys i := ⟨hi_cof, hi_weq⟩
  have hE_acyclic : ∀ n, localCycles E n ≤ localBoundaries E n := by
    have hi_eq := (hW_iff i).1 hi_weq
    intro n y hy
    obtain ⟨x, _, hbx⟩ := (hi_eq n).1 y hy
    have := localChain_zeroSys_subsingleton K n
    have hx0 : x = 0 := Subsingleton.elim _ _
    rw [hx0, map_zero, zero_sub] at hbx
    exact neg_mem_iff.mp hbx
  have hp_eq : p = toPtZero E := toPtZero_unique _ _
  have hconst_equiv : ∀ (A : AddCommGrpCat.{0}),
      IsLocalHomologyEquiv (constPtMap E.space A) := by
    intro A
    have hpb := isPullback_sumConst E A
    have htfib_pA :
        HomotopicalAlgebra.trivialFibrations TopLocSys
          (sumSndHom E.sys (constSys E.space A) ≫ constPtMap E.space A) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb (hp_eq ▸ hp_tfib)
    have hweq_pA :
        IsLocalHomologyEquiv (sumSndHom E.sys (constSys E.space A) ≫ constPtMap E.space A) :=
      (hW_iff _).1 htfib_pA.2
    have hcomp := isLocalHomologyEquiv_of_precomp_sumInr hE_acyclic _ hweq_pA
    have hsimp : sumInrHom E.sys (constSys E.space A) ≫
        (sumSndHom E.sys (constSys E.space A) ≫ constPtMap E.space A) =
        constPtMap E.space A := by
      refine hom_ext (Category.id_comp _) fun x a => ?_
      rfl
    rwa [hsimp] at hcomp
  have hpc : PathConnectedSpace E.space :=
    pathConnected_of_constPtMap_equiv_int E.space (hconst_equiv (AddCommGrpCat.of ℤ))
  have hH1Z :
      localCycles ⟨E.space, constSys E.space (AddCommGrpCat.of ℤ)⟩ 1 ≤
        localBoundaries ⟨E.space, constSys E.space (AddCommGrpCat.of ℤ)⟩ 1 := by
    intro x hx
    apply (hconst_equiv (AddCommGrpCat.of ℤ) 1).2 x hx
    apply ptConst_cycles_le_boundaries _ 1 le_rfl
    change localBoundary _ 0 _ = 0
    rw [localBoundary_comp_chainMap, (show localBoundary _ 0 x = 0 from hx), map_zero]
  have hHnQ : ∀ n, 1 ≤ n →
      localCycles ⟨E.space, constSys E.space (AddCommGrpCat.of ℚ)⟩ n ≤
        localBoundaries ⟨E.space, constSys E.space (AddCommGrpCat.of ℚ)⟩ n := by
    intro n hn x hx
    apply (hconst_equiv (AddCommGrpCat.of ℚ) n).2 x hx
    apply ptConst_cycles_le_boundaries _ n hn
    cases n with
    | zero => omega
    | succ k =>
      change localBoundary _ k _ = 0
      rw [localBoundary_comp_chainMap, (show localBoundary _ k x = 0 from hx), map_zero]
  have hpo := isPushout_freeQ k0 E i
  have htcof_free :
      HomotopicalAlgebra.trivialCofibrations TopLocSys
        (constToFreeQ k0 i.map ≫ sumInrHom E.sys (freeQSys E.space (i.map k0))) :=
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout hpo hi_tcof
  have hfree_equiv : IsLocalHomologyEquiv (constToFreeQ k0 i.map) :=
    isLocalHomologyEquiv_of_postcomp_sumInr _ ((hW_iff _).1 htcof_free.2)
  exact ⟨E.space, i.map k0, i.map, rfl, hpc, hH1Z, hHnQ, hfree_equiv⟩

end

end MO251620Proof

namespace MO251620Alex

noncomputable section

private abbrev I := unitInterval

private lemma stdSimplex_sum_eq_one {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1))) :
    ∑ i : Fin (n + 1), w i = 1 := w.2.2

private lemma stdSimplex_nonneg {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    0 ≤ w i := w.2.1 i

/-! ### Part 2: 6-point Alexandrov model of S², barycentric subdivision, and Mayer–Vietoris -/

open OMA.S_mo_251620 (faceMap)

private lemma succAbove_comp_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (h : i.castSucc < j) :
    j.succAbove ∘ i.succAbove =
      i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt h)).succAbove := by
  funext k
  ext
  have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) h
  have hi : i.val < j.val := h
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at * <;> omega

private lemma faceMap_comp (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (h : i.castSucc < j) :
    (faceMap (n + 1) j).comp (faceMap n i) =
      (faceMap (n + 1) i.castSucc).comp (faceMap n (j.pred (Fin.ne_zero_of_lt h))) := by
  ext w k
  change (stdSimplex.map j.succAbove (stdSimplex.map i.succAbove w)) k =
    (stdSimplex.map i.castSucc.succAbove
      (stdSimplex.map (j.pred (Fin.ne_zero_of_lt h)).succAbove w)) k
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, succAbove_comp_lt i j h]

/-! #### Singular `ℚ`-chains `SingChain X n` -/

abbrev SingChain (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X) →₀ ℚ

def singAug (X : Type*) [TopologicalSpace X] : SingChain X 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

@[simp]
lemma singAug_single {X : Type*} [TopologicalSpace X]
    (σ : C(stdSimplex ℝ (Fin 1), X)) (q : ℚ) :
    singAug X (Finsupp.single σ q) = q := by
  simp [singAug, Finsupp.lsum_single]

def singBdry (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ℚ] SingChain X n :=
  Finsupp.lsum ℚ fun σ : C(stdSimplex ℝ (Fin (n + 2)), X) =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      (∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (σ.comp (faceMap n i)) 1)

lemma singBdry_single {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (q : ℚ) :
    singBdry X n (Finsupp.single σ q) =
      q • ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (σ.comp (faceMap n i)) 1 := by
  simp [singBdry, Finsupp.lsum_single]

def singMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingChain X n →ₗ[ℚ] SingChain Y n :=
  Finsupp.lmapDomain ℚ ℚ (fun σ => f.comp σ)

@[simp]
lemma singMap_single {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (q : ℚ) :
    singMap f n (Finsupp.single σ q) = Finsupp.single (f.comp σ) q :=
  Finsupp.mapDomain_single

private lemma singMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : SingChain X n) :
    singMap g n (singMap f n x) = singMap (g.comp f) n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | single σ q => rw [singMap_single, singMap_single, singMap_single]; rfl

private lemma singMap_id {X : Type*} [TopologicalSpace X] (n : ℕ) (x : SingChain X n) :
    singMap (ContinuousMap.id X) n x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, iha, ihb]
  | single σ q => rw [singMap_single, ContinuousMap.id_comp]

private def inclSub {X : Type*} [TopologicalSpace X] (U : Set X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def jLeft {X : Type*} [TopologicalSpace X] (U V : Set X) : C(↑(U ∩ V), U) :=
  ⟨fun p => ⟨p.1, p.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩

private def jRight {X : Type*} [TopologicalSpace X] (U V : Set X) : C(↑(U ∩ V), V) :=
  ⟨fun p => ⟨p.1, p.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩

lemma singAug_singMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : SingChain X 0) :
    singAug Y (singMap f 0 x) = singAug X x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single σ q => simp

lemma singBdry_singMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingChain X (n + 1)) :
    singBdry Y n (singMap f (n + 1) x) = singMap f n (singBdry X n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single σ q =>
    rw [singMap_single, singBdry_single, singBdry_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, singMap_single]
    rfl

lemma singAug_singBdry {X : Type*} [TopologicalSpace X] (x : SingChain X 1) :
    singAug X (singBdry X 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single σ q =>
    rw [singBdry_single, map_smul, Fin.sum_univ_two]
    simp

lemma singBdry_singBdry {X : Type*} [TopologicalSpace X] (n : ℕ) (x : SingChain X (n + 2)) :
    singBdry X n (singBdry X (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single σ q =>
    rw [singBdry_single, map_smul, map_sum]
    suffices h : ∑ i : Fin (n + 3),
        singBdry X n ((-1 : ℚ) ^ i.val • Finsupp.single (σ.comp (faceMap (n + 1) i)) 1) = 0 by
      rw [h, smul_zero]
    simp only [map_smul, singBdry_single, Finset.smul_sum, smul_smul, one_mul]
    rw [← Finset.sum_product']
    let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
    let S_lt := S.filter fun p => p.2.castSucc < p.1
    let S_ge := S.filter fun p => ¬ (p.2.castSucc < p.1)
    have hprod : Finset.univ ×ˢ Finset.univ = S := Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.castSucc < p.1)]
    have hbij :
        ∑ p ∈ S_lt, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2)) (1 : ℚ) =
        - ∑ p ∈ S_ge, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2)) (1 : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt
        (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun hlt' => ?_⟩
        have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
        have h2 : p.1.val - 1 < p.2.val := by simpa [Fin.lt_def, h1] using hlt'
        have h3 : p.2.val < p.1.val := hlt
        omega
      · intro p1 _ p2 _ heq
        refine Prod.ext ?_ ?_
        · simpa [Fin.succ_pred] using congrArg Fin.succ (congrArg Prod.snd heq)
        · exact Fin.castSucc_injective _ (congrArg Prod.fst heq)
      · intro r hr
        have hge : r.1 ≤ r.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hr).2
        refine ⟨(r.2.succ, r.1.castPred (by
          intro hlast
          have h1 : r.1.val = n + 2 := by simpa [Fin.ext_iff] using hlast
          have h2 : r.2.val < n + 2 := r.2.isLt
          have h3 : r.1.val ≤ r.2.val := hge
          omega)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.castSucc_castPred]
          exact lt_of_le_of_lt hge Fin.castSucc_lt_succ
        · refine Prod.ext ?_ ?_ <;> simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hfc := faceMap_comp n p.2 p.1 hlt
        have hcomp : (σ.comp (faceMap (n + 1) p.1)).comp (faceMap n p.2) =
            (σ.comp (faceMap (n + 1) p.2.castSucc)).comp
              (faceMap n (p.1.pred (Fin.ne_zero_of_lt hlt))) := by
          ext w; change σ (((faceMap (n + 1) p.1).comp (faceMap n p.2)) w) = _; rw [hfc]; rfl
        rw [hcomp, ← neg_smul]
        congr 1
        have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val + 1 = p.1.val := by
          rw [Fin.val_pred]; have : 0 < p.1.val := lt_of_le_of_lt (Nat.zero_le _) hlt; omega
        rw [← hpred, pow_succ]
        simp [Fin.val_castSucc]; ring
    rw [hbij, neg_add_cancel]

/-! #### 6-point Alexandrov space `Alex6` (finite model of S²) and 4-point `Alex4` (model of S¹) -/

structure Alex6 where
  lvl : Fin 3
  side : Bool
  deriving DecidableEq

private def alex6LE (x y : Alex6) : Prop :=
  x = y ∨ x.lvl < y.lvl

instance : PartialOrder Alex6 where
  le := alex6LE
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exact (lt_asymm h1 h2).elim

/-- Alexandrov downset topology on `Alex6`: open sets are downward-closed sets. -/
instance : TopologicalSpace Alex6 where
  IsOpen s := ∀ x y : Alex6, x ≤ y → y ∈ s → x ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter s t hs ht x y hxy hmem := ⟨hs x y hxy hmem.1, ht x y hxy hmem.2⟩
  isOpen_sUnion S hS x y hxy hmem := by
    rcases hmem with ⟨s, hsS, hys⟩
    exact ⟨s, hsS, hS s hsS x y hxy hys⟩

private lemma isOpen_alex6_iff (s : Set Alex6) :
    IsOpen s ↔ ∀ x y : Alex6, x ≤ y → y ∈ s → x ∈ s := Iff.rfl

private lemma isOpen_downset (a : Alex6) : IsOpen {x : Alex6 | x ≤ a} :=
  fun _ _ hxy hya => le_trans hxy hya

/-- Continuity of `if cond then x else top` in any subtype `Y ⊆ Alex6` with maximum `top`. -/
private lemma continuous_alex_cone_map {Z : Type*} [TopologicalSpace Z]
    {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1)
    {U : Set Z} (hU : IsOpen U) (g : U → S) (hg : Continuous g) :
    Continuous (fun z : Z => if h : z ∈ U then g ⟨z, h⟩ else top) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_induced_iff] at hW
  rcases hW with ⟨V, hV, rfl⟩
  by_cases htopV : top.1 ∈ V
  · have huniv : (fun z : Z => if h : z ∈ U then g ⟨z, h⟩ else top) ⁻¹'
        (Subtype.val ⁻¹' V) = Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      split_ifs with h
      · exact hV _ _ (htop (g ⟨z, h⟩)) htopV
      · exact htopV
    rw [huniv]; exact isOpen_univ
  · have hpre : (fun z : Z => if h : z ∈ U then g ⟨z, h⟩ else top) ⁻¹'
        (Subtype.val ⁻¹' V) = Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' V)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hz
        by_cases h : z ∈ U
        · simp only [dif_pos h] at hz
          exact ⟨⟨z, h⟩, hz, rfl⟩
        · simp only [dif_neg h] at hz
          exact (htopV hz).elim
      · rintro ⟨⟨z', hz'⟩, hmem, rfl⟩
        simp only [dif_pos hz']
        exact hmem
    rw [hpre]
    have hopenU : IsOpen (g ⁻¹' (Subtype.val ⁻¹' V)) :=
      hg.isOpen_preimage _ (isOpen_induced hV)
    exact hU.isOpenMap_subtype_val _ hopenU

/-- Every subtype `S ⊆ Alex6` with a top element is contractible (hence simply connected). -/
private lemma contractible_of_top {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1) :
    ContractibleSpace S := by
  have hcont : Continuous (fun p : I × S => if (p.1 : ℝ) < 1 then p.2 else top) := by
    have hU : IsOpen {p : I × S | (p.1 : ℝ) < 1} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)
    exact continuous_alex_cone_map top htop hU (fun p => p.1.2)
      (continuous_snd.comp continuous_subtype_val)
  exact (contractible_iff_id_nullhomotopic S).mpr ⟨top, ⟨{
    toFun := fun p => if (p.1 : ℝ) < 1 then p.2 else top
    continuous_toFun := hcont
    map_zero_left := fun y => by simp
    map_one_left := fun y => by simp
  }⟩⟩

/-- Direct cone operator on `SingChain S n` for any subtype `S ⊆ Alex6` with a top element. -/
private def coneRetract {n : ℕ} (w : stdSimplex ℝ (Fin (n + 2))) (hw : w 0 < 1) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun j => w j.succ / (1 - w 0), by
    have hpos : 0 < 1 - w 0 := sub_pos.mpr hw
    refine ⟨fun j => div_nonneg (w.2.1 j.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div]
    have hsum : w 0 + ∑ j : Fin (n + 1), w j.succ = 1 := by
      have h := stdSimplex_sum_eq_one w
      rwa [Fin.sum_univ_succ] at h
    have hnum : ∑ j : Fin (n + 1), w j.succ = 1 - w 0 := by linarith
    rw [hnum, div_self hpos.ne']⟩

private lemma continuous_coneRetract (n : ℕ) :
    Continuous (fun p : {w : stdSimplex ℝ (Fin (n + 2)) | w 0 < 1} => coneRetract p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have h1 : Continuous (fun p : {w : stdSimplex ℝ (Fin (n + 2)) | w 0 < 1} => p.1.1 j.succ) :=
    (continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
  have h2 : Continuous (fun p : {w : stdSimplex ℝ (Fin (n + 2)) | w 0 < 1} => 1 - p.1.1 0) :=
    continuous_const.sub ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  exact h1.div h2 fun p => (sub_pos.mpr p.2).ne'

private def alexConeSimplex {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1)
    {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), S)) :
    C(stdSimplex ℝ (Fin (n + 2)), S) :=
  ⟨fun w => if h : w 0 < 1 then σ (coneRetract w h) else top, by
    have hU : IsOpen {w : stdSimplex ℝ (Fin (n + 2)) | w 0 < 1} :=
      isOpen_Iio.preimage ((continuous_apply 0).comp continuous_subtype_val)
    exact continuous_alex_cone_map top htop hU (fun p => σ (coneRetract p.1 p.2))
      (σ.continuous.comp (continuous_coneRetract n))⟩

private def alexConeOp {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1) (n : ℕ) :
    SingChain S n →ₗ[ℚ] SingChain S (n + 1) :=
  Finsupp.lmapDomain ℚ ℚ (alexConeSimplex top htop)

private lemma alexConeSimplex_face0 {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1)
    {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), S)) :
    (alexConeSimplex top htop σ).comp (faceMap n 0) = σ := by
  apply ContinuousMap.ext; intro u
  change (if h : (stdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) u) 0 < 1 then
    σ (coneRetract _ h) else top) = σ u
  have h0 : (stdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) u) 0 = 0 := by
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_zero]
  have hlt : (stdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) u) 0 < 1 := by linarith
  rw [dif_pos hlt]
  congr 1
  ext j
  change (stdSimplex.map (Fin.succAbove (0 : Fin (n + 2))) u) j.succ / (1 - _) = u j
  rw [h0, sub_zero, div_one]
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_zero,
    Finset.sum_filter]

private lemma alexConeSimplex_faceSucc_zero {S : Set Alex6} (top : S)
    (htop : ∀ y : S, y.1 ≤ top.1) (σ : C(stdSimplex ℝ (Fin 1), S)) :
    (alexConeSimplex top htop σ).comp (faceMap 0 1) = ⟨fun _ => top, continuous_const⟩ := by
  apply ContinuousMap.ext; intro u
  change (if h : (stdSimplex.map (Fin.succAbove (1 : Fin 2)) u) 0 < 1 then
    σ (coneRetract _ h) else top) = top
  have h0 : (stdSimplex.map (Fin.succAbove (1 : Fin 2)) u) 0 = 1 := by
    have hu : u 0 = 1 := by
      have h := stdSimplex_sum_eq_one u
      rwa [Fin.sum_univ_one] at h
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_one]
    simp [Fin.succAbove, hu]
  have hnlt : ¬ (stdSimplex.map (Fin.succAbove (1 : Fin 2)) u) 0 < 1 := by linarith
  rw [dif_neg hnlt]

private lemma alexConeSimplex_faceSucc {S : Set Alex6} (top : S)
    (htop : ∀ y : S, y.1 ≤ top.1) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), S))
    (j : Fin (n + 2)) :
    (alexConeSimplex top htop σ).comp (faceMap (n + 1) j.succ) =
      alexConeSimplex top htop (σ.comp (faceMap n j)) := by
  apply ContinuousMap.ext; intro u
  change (if h : (stdSimplex.map j.succ.succAbove u) 0 < 1 then
      σ (coneRetract _ h) else top) =
    (if h : u 0 < 1 then σ ((faceMap n j) (coneRetract u h)) else top)
  have h0 : (stdSimplex.map j.succ.succAbove u) 0 = u 0 := by
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rw [Finset.sum_eq_single (0 : Fin (n + 2))]
    · have h0eq : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)
      simp [h0eq]
    · intro k _ hk0
      have hne : j.succ.succAbove k ≠ 0 := by
        intro hz
        have hpos : (0 : Fin (n + 2)).castSucc < j.succ := Fin.succ_pos j
        have h0eq : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt j.succ 0 hpos
        exact hk0 (Fin.succAbove_right_injective (hz.trans h0eq.symm))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  by_cases hu : u 0 < 1
  · have hu' : (stdSimplex.map j.succ.succAbove u) 0 < 1 := by rwa [h0]
    rw [dif_pos hu', dif_pos hu]
    congr 1
    ext k
    change (stdSimplex.map j.succ.succAbove u) k.succ / (1 - _) =
      (stdSimplex.map j.succAbove (coneRetract u hu)) k
    rw [h0]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      coneRetract]
    rw [Finset.sum_div]
    have hsum_zero : ∑ i : Fin (n + 2),
        (if j.succ.succAbove i = k.succ then u i else 0) / (1 - u 0) =
        ∑ r : Fin (n + 1),
          (if j.succAbove r = k then u r.succ / (1 - u 0) else 0) := by
      rw [Fin.sum_univ_succ]
      have hfirst : (if j.succ.succAbove 0 = k.succ then u 0 else 0) / (1 - u 0) = 0 := by
        have h0eq : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)
        rw [h0eq, if_neg (Fin.succ_ne_zero k).symm, zero_div]
      rw [hfirst, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.succ_succAbove_succ]
      by_cases hjk : j.succAbove r = k
      · simp [hjk]
      · have hne : (j.succAbove r).succ ≠ k.succ := fun h => hjk (Fin.succ_injective _ h)
        simp [hjk, hne]
    exact hsum_zero
  · have hu' : ¬ (stdSimplex.map j.succ.succAbove u) 0 < 1 := by rwa [h0]
    rw [dif_neg hu', dif_neg hu]

private lemma alexCone_exact_zero {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1)
    (x : SingChain S 0) (hx : singAug S x = 0) :
    ∃ y : SingChain S 1, singBdry S 0 y = x := by
  refine ⟨alexConeOp top htop 0 x, ?_⟩
  have h : ∀ z : SingChain S 0,
      singBdry S 0 (alexConeOp top htop 0 z) =
        z - (singAug S z) • Finsupp.single ⟨fun _ => top, continuous_const⟩ 1 := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, map_add, add_smul, iha, ihb]; abel
    | single σ q =>
      change singBdry S 0 (Finsupp.mapDomain (alexConeSimplex top htop) (Finsupp.single σ q)) = _
      rw [Finsupp.mapDomain_single, singBdry_single, singAug_single, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        alexConeSimplex_face0, alexConeSimplex_faceSucc_zero, smul_add, smul_neg,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  rw [h x, hx, zero_smul, sub_zero]

private lemma alexCone_exact_succ {S : Set Alex6} (top : S) (htop : ∀ y : S, y.1 ≤ top.1)
    (n : ℕ) (x : SingChain S (n + 1)) (hx : singBdry S n x = 0) :
    ∃ y : SingChain S (n + 2), singBdry S (n + 1) y = x := by
  refine ⟨alexConeOp top htop (n + 1) x, ?_⟩
  have h : ∀ z : SingChain S (n + 1),
      singBdry S (n + 1) (alexConeOp top htop (n + 1) z) +
        alexConeOp top htop n (singBdry S n z) = z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, iha, ihb]
    | single σ q =>
      change singBdry S (n + 1) (Finsupp.mapDomain _ (Finsupp.single σ q)) +
        alexConeOp top htop n (singBdry S n (Finsupp.single σ q)) = _
      rw [Finsupp.mapDomain_single, singBdry_single, singBdry_single, map_smul, map_sum,
        Fin.sum_univ_succ, alexConeSimplex_face0]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        alexConeSimplex_faceSucc, smul_add, Finset.smul_sum, smul_neg,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      have hmap : ∀ j : Fin (n + 2),
          alexConeOp top htop n (Finsupp.single (σ.comp (faceMap n j)) ((-1 : ℚ) ^ j.val)) =
            Finsupp.single (alexConeSimplex top htop (σ.comp (faceMap n j))) ((-1 : ℚ) ^ j.val) :=
        fun j => Finsupp.mapDomain_single
      simp_rw [hmap]
      simp only [Finsupp.smul_single, smul_eq_mul, Finset.sum_neg_distrib]
      abel
  have hx' := h x
  rw [hx, map_zero, add_zero] at hx'
  exact hx'

/-! #### Path-connectedness and simple-connectedness of `Alex6` -/

private def alexStepPath {S : Set Alex6} (x y : S) (hxy : x.1 ≤ y.1) : Path x y where
  toFun t := if (t : ℝ) < 1 then x else y
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_induced_iff] at hW
    rcases hW with ⟨V, hV, rfl⟩
    by_cases hy : y.1 ∈ V
    · have hx : x.1 ∈ V := hV _ _ hxy hy
      have huniv : (fun t : I => if (t : ℝ) < 1 then x else y) ⁻¹' (Subtype.val ⁻¹' V) =
        Set.univ := by
        ext t; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
      rw [huniv]; exact isOpen_univ
    · by_cases hx : x.1 ∈ V
      · have hpre : (fun t : I => if (t : ℝ) < 1 then x else y) ⁻¹' (Subtype.val ⁻¹' V) =
            {t : I | (t : ℝ) < 1} := by
          ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          split_ifs with h <;> simp [hx, hy, h]
        rw [hpre]
        exact isOpen_Iio.preimage continuous_subtype_val
      · have hemp : (fun t : I => if (t : ℝ) < 1 then x else y) ⁻¹' (Subtype.val ⁻¹' V) = ∅ := by
          ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> assumption
        rw [hemp]; exact isOpen_empty
  source' := by simp
  target' := by simp

private abbrev alexP0 : Alex6 := ⟨0, false⟩
private abbrev alexTopA : Alex6 := ⟨2, false⟩
private abbrev alexTopB : Alex6 := ⟨2, true⟩
private abbrev alexMidA : Alex6 := ⟨1, false⟩
private abbrev alexMidB : Alex6 := ⟨1, true⟩
private abbrev alexBotB : Alex6 := ⟨0, true⟩

private abbrev Ua : Set Alex6 := {x | x ≤ alexTopA}
private abbrev Ub : Set Alex6 := {x | x ≤ alexTopB}
private abbrev Alex4Set : Set Alex6 := Ua ∩ Ub

private lemma Ua_union_Ub : Ua ∪ Ub = Set.univ := by
  ext ⟨l, s⟩
  simp only [Set.mem_union, Set.mem_univ, iff_true, Ua, Ub, Set.mem_ofPred_eq]
  fin_cases l
  · left; exact Or.inr (show (0 : Fin 3) < 2 by decide)
  · left; exact Or.inr (show (1 : Fin 3) < 2 by decide)
  · cases s
    · left; exact Or.inl rfl
    · right; exact Or.inl rfl

private lemma mem_Alex4Set_iff (x : Alex6) : x ∈ Alex4Set ↔ x.lvl < 2 := by
  rcases x with ⟨l, s⟩
  simp only [Alex4Set, Set.mem_inter_iff, Ua, Ub, Set.mem_ofPred_eq, LE.le, alex6LE]
  fin_cases l <;> cases s <;> simp [alexTopA, alexTopB]

private lemma alex4_pathConnected : PathConnectedSpace Alex4Set := by
  let p0 : Alex4Set := ⟨alexP0, (mem_Alex4Set_iff _).mpr (show (0 : Fin 3) < 2 by decide)⟩
  let mA : Alex4Set := ⟨alexMidA, (mem_Alex4Set_iff _).mpr (show (1 : Fin 3) < 2 by decide)⟩
  have hjoin : ∀ y : Alex4Set, Joined p0 y := by
    rintro ⟨⟨l, s⟩, hy⟩
    have hl : l < 2 := (mem_Alex4Set_iff _).mp hy
    have hp0_mA : Joined p0 mA := ⟨alexStepPath p0 mA (Or.inr (show (0 : Fin 3) < 1 by decide))⟩
    fin_cases l
    · cases s
      · exact Joined.refl _
      · exact hp0_mA.trans ⟨(alexStepPath ⟨⟨0, true⟩, hy⟩ mA
          (Or.inr (show (0 : Fin 3) < 1 by decide))).symm⟩
    · cases s
      · exact hp0_mA
      · let bB : Alex4Set := ⟨alexBotB, (mem_Alex4Set_iff _).mpr (show (0 : Fin 3) < 2 by decide)⟩
        have hbB : Joined mA bB :=
          ⟨(alexStepPath bB mA (Or.inr (show (0 : Fin 3) < 1 by decide))).symm⟩
        exact hp0_mA.trans (hbB.trans ⟨alexStepPath bB ⟨⟨1, true⟩, hy⟩
          (Or.inr (show (0 : Fin 3) < 1 by decide))⟩)
    · exfalso; revert hl; decide
  exact ⟨⟨p0⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

private lemma alex6_pathConnected : PathConnectedSpace Alex6 := by
  have := alex4_pathConnected
  have h1 : ∀ x : Alex6, Joined alexP0 x := by
    intro x
    by_cases hx : x ∈ Alex4Set
    · obtain ⟨γ⟩ := PathConnectedSpace.joined
        (⟨alexP0, (mem_Alex4Set_iff _).mpr (show (0 : Fin 3) < 2 by decide)⟩ : Alex4Set)
        ⟨x, hx⟩
      exact ⟨γ.map continuous_subtype_val⟩
    · have htop : ∀ y : Alex6, y = alexTopA ∨ y = alexTopB → Joined alexP0 y := by
        rintro y (rfl | rfl)
        · exact ⟨(alexStepPath (S := Set.univ) ⟨alexP0, trivial⟩ ⟨alexTopA, trivial⟩
            (Or.inr (by decide))).map continuous_subtype_val⟩
        · exact ⟨(alexStepPath (S := Set.univ) ⟨alexP0, trivial⟩ ⟨alexTopB, trivial⟩
            (Or.inr (by decide))).map continuous_subtype_val⟩
      rcases x with ⟨l, s⟩
      fin_cases l
      · exact (hx ((mem_Alex4Set_iff _).mpr (show (0 : Fin 3) < 2 by decide))).elim
      · exact (hx ((mem_Alex4Set_iff _).mpr (show (1 : Fin 3) < 2 by decide))).elim
      · cases s
        · exact htop _ (Or.inl rfl)
        · exact htop _ (Or.inr rfl)
  exact ⟨⟨alexP0⟩, fun x y => (h1 x).symm.trans (h1 y)⟩

/-- Restriction of a path `γ` in `Alex6` to a subinterval `[a, b] ⊆ I`. -/
private def subPath {x y : Alex6} (γ : Path x y) (a b : I) (_hab : a ≤ b) :
    Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b, by
    constructor
    · nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
        unitInterval.nonneg a, unitInterval.nonneg b]
    · nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
        unitInterval.le_one a, unitInterval.le_one b]⟩
  continuous_toFun := by
    refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by simp
  target' := by simp

private lemma subPath_trans {x y : Alex6} (γ : Path x y) (a b c : I)
    (hab : a ≤ b) (hbc : b ≤ c) :
    Path.Homotopic ((subPath γ a b hab).trans (subPath γ b c hbc))
      (subPath γ a c (le_trans hab hbc)) := by
  let f : I → I := fun t => ⟨if (t : ℝ) ≤ 1 / 2 then
      (1 - 2 * (t : ℝ)) * a + (2 * (t : ℝ)) * b
    else
      (2 - 2 * (t : ℝ)) * b + (2 * (t : ℝ) - 1) * c, by
    split_ifs with h
    · constructor <;> nlinarith [unitInterval.nonneg t, unitInterval.nonneg a,
        unitInterval.nonneg b, unitInterval.le_one a, unitInterval.le_one b]
    · constructor <;> nlinarith [unitInterval.le_one t, unitInterval.nonneg b,
        unitInterval.nonneg c, unitInterval.le_one b, unitInterval.le_one c]⟩
  let g : I → I := fun t => ⟨(1 - (t : ℝ)) * a + (t : ℝ) * c, by
    constructor <;> nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
      unitInterval.nonneg a, unitInterval.nonneg c, unitInterval.le_one a, unitInterval.le_one c]⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (continuous_if_le (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) fun t ht => by rw [ht]; ring) _
  have hg_cont : Continuous g := Continuous.subtype_mk (by fun_prop) _
  let pf : Path a c :=
    { toFun := f
      continuous_toFun := hf_cont
      source' := by ext; simp [f]
      target' := by
        ext
        change (if (1 : ℝ) ≤ 1 / 2 then (1 - 2 * 1) * (a : ℝ) + 2 * 1 * (b : ℝ)
          else (2 - 2 * 1) * (b : ℝ) + (2 * 1 - 1) * (c : ℝ)) = (c : ℝ)
        rw [if_neg (by norm_num)]; ring }
  let pg : Path a c :=
    { toFun := g
      continuous_toFun := hg_cont
      source' := by ext; simp [g]
      target' := by ext; simp [g] }
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hhom : Path.Homotopic pf pg := SimplyConnectedSpace.paths_homotopic pf pg
  have h1 : (subPath γ a b hab).trans (subPath γ b c hbc) = pf.map γ.continuous := by
    ext t
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs with h
    · show γ _ = γ (f t); congr 1; apply Subtype.ext; dsimp only [f]; rw [if_pos h]
    · show γ _ = γ (f t); congr 1; apply Subtype.ext; dsimp only [f]; rw [if_neg h]; ring
  have h2 : subPath γ a c (le_trans hab hbc) = pg.map γ.continuous := by
    ext t; rfl
  rw [h1, h2]
  exact hhom.map ⟨γ, γ.continuous⟩

private lemma alex6_simplyConnected : SimplyConnectedSpace Alex6 := by
  have := alex6_pathConnected
  have := alex4_pathConnected
  have : ContractibleSpace Ua := contractible_of_top ⟨alexTopA, Or.inl rfl⟩ (fun y => y.2)
  have : ContractibleSpace Ub := contractible_of_top ⟨alexTopB, Or.inl rfl⟩ (fun y => y.2)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  -- Conjugate loop from x to alexP0
  obtain ⟨η⟩ := PathConnectedSpace.joined alexP0 x
  suffices h0 : ∀ (δ : Path alexP0 alexP0), Path.Homotopic δ (Path.refl alexP0) by
    have hconj := h0 (η.trans (γ.trans η.symm))
    have hq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl x) := by
      have h1 : (Path.Homotopic.Quotient.mk η).trans
          ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk η).symm) =
          Path.Homotopic.Quotient.mk (Path.refl alexP0) := by
        simpa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using
          (Path.Homotopic.Quotient.eq.mpr hconj)
      calc Path.Homotopic.Quotient.mk γ
          = (Path.Homotopic.Quotient.mk η).symm.trans
              (((Path.Homotopic.Quotient.mk η).trans
                ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk η).symm)).trans
                (Path.Homotopic.Quotient.mk η)) := by
            simp only [← Path.Homotopic.Quotient.trans_assoc,
              Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
            rw [Path.Homotopic.Quotient.trans_assoc]
            simp
        _ = (Path.Homotopic.Quotient.mk η).symm.trans
              ((Path.Homotopic.Quotient.mk (Path.refl alexP0)).trans
                (Path.Homotopic.Quotient.mk η)) := by rw [h1]
        _ = Path.Homotopic.Quotient.mk (Path.refl x) := by simp
    exact Path.Homotopic.Quotient.eq.mp hq
  intro δ
  have hp04 : alexP0 ∈ Alex4Set := (mem_Alex4Set_iff alexP0).mpr (by decide)
  let α : ∀ y : Alex6, y ∈ Alex4Set → Path alexP0 y := fun y hy =>
    (PathConnectedSpace.somePath (⟨alexP0, hp04⟩ : Alex4Set) ⟨y, hy⟩).map
      continuous_subtype_val
  have hα_in_Ua : ∀ y (hy : y ∈ Alex4Set) (t : I), α y hy t ∈ Ua :=
    fun y hy t => ((PathConnectedSpace.somePath (⟨alexP0, hp04⟩ : Alex4Set) ⟨y, hy⟩) t).2.1
  have hα_in_Ub : ∀ y (hy : y ∈ Alex4Set) (t : I), α y hy t ∈ Ub :=
    fun y hy t => ((PathConnectedSpace.somePath (⟨alexP0, hp04⟩ : Alex4Set) ⟨y, hy⟩) t).2.2
  have hseg : ∀ (m : ℕ) (ts : Fin (m + 1) → I),
      (∀ k : Fin m, ts k.castSucc ≤ ts k.succ) →
      (∀ k : Fin m,
        (∀ t : I, ts k.castSucc ≤ t → t ≤ ts k.succ → δ t ∈ Ua) ∨
        (∀ t : I, ts k.castSucc ≤ t → t ≤ ts k.succ → δ t ∈ Ub)) →
      (h0m : δ (ts 0) ∈ Alex4Set) →
      (hlm : δ (ts (Fin.last m)) ∈ Alex4Set) →
      ∀ (hle : ts 0 ≤ ts (Fin.last m)),
      Path.Homotopic (subPath δ (ts 0) (ts (Fin.last m)) hle)
        ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts (Fin.last m))) hlm)) := by
    intro m
    induction m with
    | zero =>
      intro ts _ _ h0m hlm hle
      have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
      have h0 : subPath δ (ts 0) (ts (Fin.last 0)) hle = Path.refl (δ (ts 0)) := by
        ext t
        have : (1 - (t : ℝ)) * (ts 0 : ℝ) + (t : ℝ) * (ts 0 : ℝ) = (ts 0 : ℝ) := by ring
        simp [subPath, hlast0, this]
      rw [h0]
      exact (Path.Homotopic.symm_trans (α (δ (ts 0)) h0m)).symm
    | succ m ih =>
      intro ts hmono hcov h0m hlm hle
      cases m with
      | zero =>
        have h_in_U : ∀ (U : Set Alex6) [SimplyConnectedSpace U]
            (hδU : ∀ t : I, ts 0 ≤ t → t ≤ ts 1 → δ t ∈ U)
            (hα0 : ∀ t : I, α (δ (ts 0)) h0m t ∈ U)
            (hα1 : ∀ t : I, α (δ (ts 1)) hlm t ∈ U),
            Path.Homotopic (subPath δ (ts 0) (ts 1) hle)
              ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) hlm)) := by
          intro U _ hδU hα0 hα1
          have h0U : δ (ts 0) ∈ U := by rw [← (α (δ (ts 0)) h0m).target]; exact hα0 1
          have h1U : δ (ts 1) ∈ U := by rw [← (α (δ (ts 1)) hlm).target]; exact hα1 1
          let p1 : Path (⟨δ (ts 0), h0U⟩ : U) ⟨δ (ts 1), h1U⟩ :=
            { toFun := fun t => ⟨subPath δ (ts 0) (ts 1) hle t, hδU _ (by
                change (ts 0 : ℝ) ≤ (1 - (t : ℝ)) * (ts 0 : ℝ) + (t : ℝ) * (ts 1 : ℝ)
                nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
                  show (ts 0 : ℝ) ≤ (ts 1 : ℝ) from hle]) (by
                change (1 - (t : ℝ)) * (ts 0 : ℝ) + (t : ℝ) * (ts 1 : ℝ) ≤ (ts 1 : ℝ)
                nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
                  show (ts 0 : ℝ) ≤ (ts 1 : ℝ) from hle])⟩
              continuous_toFun := Continuous.subtype_mk (subPath δ (ts 0) (ts 1) hle).continuous _
              source' := by ext; simp [subPath]
              target' := by ext; simp [subPath] }
          have hp2 : ∀ t : I, ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) hlm)) t ∈ U := by
            intro t
            simp only [Path.trans_apply, Path.symm_apply]
            split_ifs
            · exact hα0 _
            · exact hα1 _
          let p2 : Path (⟨δ (ts 0), h0U⟩ : U) ⟨δ (ts 1), h1U⟩ :=
            { toFun := fun t => ⟨((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) hlm)) t, hp2 t⟩
              continuous_toFun := Continuous.subtype_mk
                ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) hlm)).continuous hp2
              source' := by ext; simp
              target' := by ext; simp }
          have hh : Path.Homotopic p1 p2 := SimplyConnectedSpace.paths_homotopic p1 p2
          exact hh.map ⟨Subtype.val, continuous_subtype_val⟩
        rcases hcov 0 with hUa | hUb
        · exact h_in_U Ua hUa (hα_in_Ua _ h0m) (hα_in_Ua _ hlm)
        · exact h_in_U Ub hUb (hα_in_Ub _ h0m) (hα_in_Ub _ hlm)
      | succ k =>
        by_cases h1 : δ (ts 1) ∈ Alex4Set
        · have hle01 : ts 0 ≤ ts 1 := hmono 0
          have hle1n : ts 1 ≤ ts (Fin.last (k + 2)) := by
            have hrec : ∀ j : Fin (k + 2), ts 1 ≤ ts j.succ := by
              intro j
              induction j using Fin.induction with
              | zero => exact le_refl _
              | succ j ihj => exact le_trans ihj (hmono j.succ)
            exact hrec (Fin.last (k + 1))
          have hfirst : Path.Homotopic (subPath δ (ts 0) (ts 1) hle01)
              ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) h1)) := by
            have h_in_U : ∀ (U : Set Alex6) [SimplyConnectedSpace U]
                (hδU : ∀ t : I, ts 0 ≤ t → t ≤ ts 1 → δ t ∈ U)
                (hα0 : ∀ t : I, α (δ (ts 0)) h0m t ∈ U)
                (hα1 : ∀ t : I, α (δ (ts 1)) h1 t ∈ U),
                Path.Homotopic (subPath δ (ts 0) (ts 1) hle01)
                  ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) h1)) := by
              intro U _ hδU hα0 hα1
              have h0U : δ (ts 0) ∈ U := by rw [← (α (δ (ts 0)) h0m).target]; exact hα0 1
              have h1U : δ (ts 1) ∈ U := by rw [← (α (δ (ts 1)) h1).target]; exact hα1 1
              let p1 : Path (⟨δ (ts 0), h0U⟩ : U) ⟨δ (ts 1), h1U⟩ :=
                { toFun := fun t => ⟨subPath δ (ts 0) (ts 1) hle01 t, hδU _ (by
                    change (ts 0 : ℝ) ≤ (1 - (t : ℝ)) * (ts 0 : ℝ) + (t : ℝ) * (ts 1 : ℝ)
                    nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
                      show (ts 0 : ℝ) ≤ (ts 1 : ℝ) from hle01]) (by
                    change (1 - (t : ℝ)) * (ts 0 : ℝ) + (t : ℝ) * (ts 1 : ℝ) ≤ (ts 1 : ℝ)
                    nlinarith [unitInterval.nonneg t, unitInterval.le_one t,
                      show (ts 0 : ℝ) ≤ (ts 1 : ℝ) from hle01])⟩
                  continuous_toFun :=
                    Continuous.subtype_mk (subPath δ (ts 0) (ts 1) hle01).continuous _
                  source' := by ext; simp [subPath]
                  target' := by ext; simp [subPath] }
              have hp2 : ∀ t : I, ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) h1)) t ∈ U := by
                intro t
                simp only [Path.trans_apply, Path.symm_apply]
                split_ifs
                · exact hα0 _
                · exact hα1 _
              let p2 : Path (⟨δ (ts 0), h0U⟩ : U) ⟨δ (ts 1), h1U⟩ :=
                { toFun := fun t => ⟨((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) h1)) t, hp2 t⟩
                  continuous_toFun := Continuous.subtype_mk
                    ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts 1)) h1)).continuous hp2
                  source' := by ext; simp
                  target' := by ext; simp }
              exact (SimplyConnectedSpace.paths_homotopic p1 p2).map
                ⟨Subtype.val, continuous_subtype_val⟩
            rcases hcov 0 with hUa | hUb
            · exact h_in_U Ua hUa (hα_in_Ua _ h0m) (hα_in_Ua _ h1)
            · exact h_in_U Ub hUb (hα_in_Ub _ h0m) (hα_in_Ub _ h1)
          have hrest := ih (fun j => ts j.succ) (fun j => hmono j.succ)
            (fun j => hcov j.succ) h1 hlm hle1n
          have hrest' : Path.Homotopic (subPath δ (ts 1) (ts (Fin.last (k + 2))) hle1n)
              ((α (δ (ts 1)) h1).symm.trans (α (δ (ts (Fin.last (k + 2)))) hlm)) := hrest
          have hcomb := (subPath_trans δ (ts 0) (ts 1) (ts (Fin.last (k + 2))) hle01 hle1n).symm
          have hq :
              Path.Homotopic.Quotient.mk (subPath δ (ts 0) (ts (Fin.last (k + 2))) hle) =
              Path.Homotopic.Quotient.mk
                ((α (δ (ts 0)) h0m).symm.trans (α (δ (ts (Fin.last (k + 2)))) hlm)) := by
            rw [Path.Homotopic.Quotient.eq.mpr hcomb, Path.Homotopic.Quotient.mk_trans,
              Path.Homotopic.Quotient.eq.mpr hfirst, Path.Homotopic.Quotient.eq.mpr hrest']
            simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
            rw [Path.Homotopic.Quotient.trans_assoc,
              ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (α (δ (ts 1)) h1))]
            simp
          exact Path.Homotopic.Quotient.eq.mp hq
        · let ts' : Fin (k + 2) → I := fun j => if j = 0 then ts 0 else ts j.succ
          have hts'0 : ts' 0 = ts 0 := rfl
          have hlast_ne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          have hts'last : ts' (Fin.last (k + 1)) = ts (Fin.last (k + 2)) := by
            simp [ts', hlast_ne]
          have hmono' : ∀ j : Fin (k + 1), ts' j.castSucc ≤ ts' j.succ := by
            intro j
            by_cases hj : j = 0
            · subst hj
              change ts 0 ≤ ts 2
              exact le_trans (hmono 0) (hmono 1)
            · have hcs : j.castSucc ≠ 0 :=
                fun h => hj (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
              simp only [ts', if_neg hcs, if_neg (Fin.succ_ne_zero j)]
              exact hmono j.succ
          have hcov' : ∀ j : Fin (k + 1),
              (∀ t : I, ts' j.castSucc ≤ t → t ≤ ts' j.succ → δ t ∈ Ua) ∨
              (∀ t : I, ts' j.castSucc ≤ t → t ≤ ts' j.succ → δ t ∈ Ub) := by
            intro j
            by_cases hj : j = 0
            · subst hj
              change (∀ t : I, ts 0 ≤ t → t ≤ ts 2 → δ t ∈ Ua) ∨
                (∀ t : I, ts 0 ≤ t → t ≤ ts 2 → δ t ∈ Ub)
              have hnotboth : δ (ts 1) ∉ Ua ∨ δ (ts 1) ∉ Ub := by
                by_contra hboth
                push Not at hboth
                exact h1 hboth
              rcases hnotboth with hnA | hnB
              · right
                have h0B : ∀ t : I, ts 0 ≤ t → t ≤ ts 1 → δ t ∈ Ub :=
                  (hcov 0).resolve_left fun hA => hnA (hA (ts 1) (hmono 0) (le_refl _))
                have h1B : ∀ t : I, ts 1 ≤ t → t ≤ ts 2 → δ t ∈ Ub :=
                  (hcov 1).resolve_left fun hA => hnA (hA (ts 1) (le_refl _) (hmono 1))
                intro t h0t ht2
                rcases le_total t (ts 1) with ht1 | h1t
                · exact h0B t h0t ht1
                · exact h1B t h1t ht2
              · left
                have h0A : ∀ t : I, ts 0 ≤ t → t ≤ ts 1 → δ t ∈ Ua :=
                  (hcov 0).resolve_right fun hB => hnB (hB (ts 1) (hmono 0) (le_refl _))
                have h1A : ∀ t : I, ts 1 ≤ t → t ≤ ts 2 → δ t ∈ Ua :=
                  (hcov 1).resolve_right fun hB => hnB (hB (ts 1) (le_refl _) (hmono 1))
                intro t h0t ht2
                rcases le_total t (ts 1) with ht1 | h1t
                · exact h0A t h0t ht1
                · exact h1A t h1t ht2
            · have hcs : j.castSucc ≠ 0 :=
                fun h => hj (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
              simp only [ts', if_neg hcs, if_neg (Fin.succ_ne_zero j)]
              exact hcov j.succ
          have hih := ih ts' hmono' hcov' (by rwa [hts'0]) (by rwa [hts'last])
            (by rwa [hts'0, hts'last])
          have hcast_eq : ∀ {a1 a2 b1 b2 : I} (ha : a1 = a2) (hb : b1 = b2)
              (ha4 : δ a1 ∈ Alex4Set) (hb4 : δ b1 ∈ Alex4Set) (hle1 : a1 ≤ b1)
              (ha4' : δ a2 ∈ Alex4Set) (hb4' : δ b2 ∈ Alex4Set) (hle2 : a2 ≤ b2),
              Path.Homotopic (subPath δ a1 b1 hle1) ((α (δ a1) ha4).symm.trans (α (δ b1) hb4)) →
              Path.Homotopic (subPath δ a2 b2 hle2) ((α (δ a2) ha4').symm.trans (α
                (δ b2) hb4')) := by
            rintro _ _ _ _ rfl rfl _ _ _ _ _ _ h; exact h
          exact hcast_eq hts'0 hts'last _ _ _ h0m hlm hle hih
  let cov : Bool → Set I := fun b => if b then δ ⁻¹' Ua else δ ⁻¹' Ub
  have hopen : ∀ b : Bool, IsOpen (cov b) := by
    intro b; cases b
    · exact (isOpen_downset alexTopB).preimage δ.continuous
    · exact (isOpen_downset alexTopA).preimage δ.continuous
  have hsub : (Set.univ : Set I) ⊆ ⋃ b : Bool, cov b := by
    intro t _
    have ht : δ t ∈ Ua ∪ Ub := by rw [Ua_union_Ub]; trivial
    rcases ht with hA | hB
    · exact Set.mem_iUnion.mpr ⟨true, hA⟩
    · exact Set.mem_iUnion.mpr ⟨false, hB⟩
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hsub
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    rw [this] at hN
    have : 0 < 1 / ε := div_pos one_pos hε
    linarith
  let ts : Fin (N + 1) → I := fun k => ⟨(k.val : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (by positivity)⟩
  have hts0 : ts 0 = 0 := by ext; simp [ts]
  have htsN : ts (Fin.last N) = 1 := by
    ext
    change ((N : ℕ) : ℝ) / (N : ℝ) = 1
    exact div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  have hmono : ∀ k : Fin N, ts k.castSucc ≤ ts k.succ := fun k => by
    change (k.val : ℝ) / (N : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) (by positivity)
  have hcov : ∀ k : Fin N,
      (∀ t : I, ts k.castSucc ≤ t → t ≤ ts k.succ → δ t ∈ Ua) ∨
      (∀ t : I, ts k.castSucc ≤ t → t ≤ ts k.succ → δ t ∈ Ub) := by
    intro k
    obtain ⟨b, hb⟩ := hleb (ts k.castSucc) trivial
    have hball : ∀ t : I, ts k.castSucc ≤ t → t ≤ ts k.succ →
      t ∈ Metric.ball (ts k.castSucc) ε := by
      intro t h1 h2
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : 0 ≤ (t : ℝ) - (ts k.castSucc : ℝ) := sub_nonneg.mpr h1
      rw [abs_of_nonneg hdiff]
      have hle_step : (t : ℝ) - (ts k.castSucc : ℝ) ≤ 1 / (N : ℝ) := by
        have hstep : (ts k.succ : ℝ) - (ts k.castSucc : ℝ) = 1 / (N : ℝ) := by
          change ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ)
          push_cast; ring
        linarith [show (t : ℝ) ≤ (ts k.succ : ℝ) from h2]
      have hinv : 1 / (N : ℝ) < ε := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
        have := (div_lt_iff₀ hε).mp hN
        linarith
      linarith
    cases b
    · right; intro t h1 h2; exact hb (hball t h1 h2)
    · left; intro t h1 h2; exact hb (hball t h1 h2)
  have h0eq : δ (ts 0) = alexP0 := by rw [hts0, δ.source]
  have hNeq : δ (ts (Fin.last N)) = alexP0 := by rw [htsN, δ.target]
  have h0m : δ (ts 0) ∈ Alex4Set := by rw [h0eq]; exact hp04
  have hlm : δ (ts (Fin.last N)) ∈ Alex4Set := by rw [hNeq]; exact hp04
  have hres := hseg N ts hmono hcov h0m hlm (by rw [hts0, htsN]; exact zero_le_one)
  have hsub_eq : subPath δ (ts 0) (ts (Fin.last N)) (by rw [hts0, htsN]; exact zero_le_one) =
      δ.cast h0eq hNeq := by
    ext t
    simp [subPath, hts0, htsN]
  have hfinal : Path.Homotopic δ ((α alexP0 hp04).symm.trans (α alexP0 hp04)) := by
    have hcast : ∀ {a b : Alex6} (ha : a = alexP0) (hb : b = alexP0)
        (p : Path a b) (ha4 : a ∈ Alex4Set) (hb4 : b ∈ Alex4Set),
        Path.Homotopic p ((α a ha4).symm.trans (α b hb4)) →
        Path.Homotopic (p.cast ha.symm hb.symm) ((α alexP0 hp04).symm.trans (α alexP0 hp04)) := by
      rintro _ _ rfl rfl p ha4 hb4 hp; exact hp
    have := hcast h0eq hNeq
      (subPath δ (ts 0) (ts (Fin.last N)) (by rw [hts0, htsN]; exact zero_le_one)) h0m hlm hres
    have hcast_back : (δ.cast h0eq hNeq).cast h0eq.symm hNeq.symm = δ := by
      ext t; rfl
    rw [hsub_eq, hcast_back] at this
    exact this
  exact hfinal.trans (Path.Homotopic.symm_trans _)

/-! #### Affine simplices and barycentric subdivision -/

private abbrev AffSimp (m n : ℕ) := Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))

private abbrev AffChain (m n : ℕ) := AffSimp m n →₀ ℚ

private def affRealize {m n : ℕ} (a : AffSimp m n) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun w := ⟨fun k => ∑ i : Fin (n + 1), w i * (a i) k, by
    refine ⟨fun k => Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i) ((a i).2.1 k), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, stdSimplex_sum_eq_one, mul_one]
    exact stdSimplex_sum_eq_one w⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affRealize_apply {m n : ℕ} (a : AffSimp m n) (w : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (m + 1)) :
    (affRealize a w) k = ∑ i : Fin (n + 1), w i * (a i) k := rfl

private lemma affRealize_vertex {m n : ℕ} (a : AffSimp m n) (j : Fin (n + 1)) :
    affRealize a (stdSimplex.vertex j) = a j := by
  ext k
  rw [affRealize_apply, Finset.sum_eq_single j]
  · simp [stdSimplex.vertex_coe]
  · intro i _ hij; simp [stdSimplex.vertex_coe, Pi.single_eq_of_ne hij]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def affId (n : ℕ) : AffSimp n n := fun i => stdSimplex.vertex i

private lemma affRealize_affId (n : ℕ) :
    affRealize (affId n) = ContinuousMap.id (stdSimplex ℝ (Fin (n + 1))) := by
  ext w k
  rw [affRealize_apply, Finset.sum_eq_single k]
  · simp [affId, stdSimplex.vertex_coe]
  · intro i _ hik; simp [affId, stdSimplex.vertex_coe, Pi.single_eq_of_ne hik.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma affRealize_comp {m p n : ℕ} (b : AffSimp m p) (a : AffSimp p n) :
    (affRealize b).comp (affRealize a) = affRealize (fun i => affRealize b (a i)) := by
  ext w k
  change ∑ j : Fin (p + 1), (∑ i : Fin (n + 1), w i * (a i) j) * (b j) k =
    ∑ i : Fin (n + 1), w i * ∑ j : Fin (p + 1), (a i) j * (b j) k
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma affRealize_face {m n : ℕ} (a : AffSimp m (n + 1)) (i : Fin (n + 2)) :
    (affRealize a).comp (faceMap n i) = affRealize (a ∘ i.succAbove) := by
  ext w k
  change ∑ j : Fin (n + 2), (stdSimplex.map i.succAbove w) j * (a j) k =
    ∑ r : Fin (n + 1), w r * (a (i.succAbove r)) k
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (i.succAbove r)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma faceMap_eq_affRealize (n : ℕ) (i : Fin (n + 2)) :
    faceMap n i = affRealize (affId (n + 1) ∘ i.succAbove) := by
  rw [← affRealize_face, affRealize_affId]
  rfl

private def affAug (m : ℕ) : AffChain m 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

@[simp]
private lemma affAug_single {m : ℕ} (a : AffSimp m 0) (q : ℚ) :
    affAug m (Finsupp.single a q) = q := by
  simp [affAug, Finsupp.lsum_single]

private def affBdry (m n : ℕ) : AffChain m (n + 1) →ₗ[ℚ] AffChain m n :=
  Finsupp.lsum ℚ fun a : AffSimp m (n + 1) =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      (∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (a ∘ i.succAbove) 1)

private lemma affBdry_single (m n : ℕ) (a : AffSimp m (n + 1)) (q : ℚ) :
    affBdry m n (Finsupp.single a q) =
      q • ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (a ∘ i.succAbove) 1 := by
  simp [affBdry, Finsupp.lsum_single]

private lemma affAug_affBdry (m : ℕ) (c : AffChain m 1) : affAug m (affBdry m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single a q => rw [affBdry_single, map_smul, Fin.sum_univ_two]; simp

private lemma affBdry_affBdry (m n : ℕ) (c : AffChain m (n + 2)) :
    affBdry m n (affBdry m (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single a q =>
    rw [affBdry_single, map_smul, map_sum]
    suffices h : ∑ i : Fin (n + 3),
        affBdry m n ((-1 : ℚ) ^ i.val • Finsupp.single (a ∘ i.succAbove) 1) = 0 by
      rw [h, smul_zero]
    simp only [map_smul, affBdry_single, Finset.smul_sum, smul_smul, one_mul]
    rw [← Finset.sum_product']
    let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
    let S_lt := S.filter fun p => p.2.castSucc < p.1
    let S_ge := S.filter fun p => ¬ (p.2.castSucc < p.1)
    have hprod : Finset.univ ×ˢ Finset.univ = S := Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.castSucc < p.1)]
    have hbij :
        ∑ p ∈ S_lt, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((a ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℚ) =
        - ∑ p ∈ S_ge, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((a ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt
        (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun hlt' => ?_⟩
        have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
        have h2 : p.1.val - 1 < p.2.val := by simpa [Fin.lt_def, h1] using hlt'
        have h3 : p.2.val < p.1.val := hlt
        omega
      · intro p1 _ p2 _ heq
        refine Prod.ext ?_ ?_
        · simpa [Fin.succ_pred] using congrArg Fin.succ (congrArg Prod.snd heq)
        · exact Fin.castSucc_injective _ (congrArg Prod.fst heq)
      · intro r hr
        have hge : r.1 ≤ r.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hr).2
        refine ⟨(r.2.succ, r.1.castPred (by
          intro hlast
          have h1 : r.1.val = n + 2 := by simpa [Fin.ext_iff] using hlast
          have h2 : r.2.val < n + 2 := r.2.isLt
          have h3 : r.1.val ≤ r.2.val := hge
          omega)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.castSucc_castPred]
          exact lt_of_le_of_lt hge Fin.castSucc_lt_succ
        · refine Prod.ext ?_ ?_ <;> simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hcomp : (a ∘ p.1.succAbove) ∘ p.2.succAbove =
            (a ∘ p.2.castSucc.succAbove) ∘ (p.1.pred (Fin.ne_zero_of_lt hlt)).succAbove := by
          rw [Function.comp_assoc, succAbove_comp_lt p.2 p.1 hlt, ← Function.comp_assoc]
        rw [hcomp, ← neg_smul]
        congr 1
        have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val + 1 = p.1.val := by
          rw [Fin.val_pred]; have : 0 < p.1.val := lt_of_le_of_lt (Nat.zero_le _) hlt; omega
        rw [← hpred, pow_succ]
        simp [Fin.val_castSucc]; ring
    rw [hbij, neg_add_cancel]

private def affMap {m p : ℕ} (b : AffSimp m p) (n : ℕ) : AffChain p n →ₗ[ℚ] AffChain m n :=
  Finsupp.lmapDomain ℚ ℚ (fun a : AffSimp p n => fun i => affRealize b (a i))

@[simp]
private lemma affMap_single {m p : ℕ} (b : AffSimp m p) (n : ℕ) (a : AffSimp p n) (q : ℚ) :
    affMap b n (Finsupp.single a q) = Finsupp.single (fun i => affRealize b (a i)) q :=
  Finsupp.mapDomain_single

private lemma affBdry_affMap {m p : ℕ} (b : AffSimp m p) (n : ℕ) (c : AffChain p (n + 1)) :
    affBdry m n (affMap b (n + 1) c) = affMap b n (affBdry p n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single a q =>
    rw [affMap_single, affBdry_single, affBdry_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_single]; rfl

private def affEval {X : Type*} [TopologicalSpace X] {m : ℕ}
    (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (n : ℕ) : AffChain m n →ₗ[ℚ] SingChain X n :=
  Finsupp.lmapDomain ℚ ℚ (fun a => σ.comp (affRealize a))

@[simp]
private lemma affEval_single {X : Type*} [TopologicalSpace X] {m : ℕ}
    (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (n : ℕ) (a : AffSimp m n) (q : ℚ) :
    affEval σ n (Finsupp.single a q) = Finsupp.single (σ.comp (affRealize a)) q :=
  Finsupp.mapDomain_single

private lemma singBdry_affEval {X : Type*} [TopologicalSpace X] {m : ℕ}
    (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (n : ℕ) (c : AffChain m (n + 1)) :
    singBdry X n (affEval σ (n + 1) c) = affEval σ n (affBdry m n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single a q =>
    rw [affEval_single, singBdry_single, affBdry_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affEval_single, ContinuousMap.comp_assoc, affRealize_face]

private lemma affEval_affMap {X : Type*} [TopologicalSpace X] {m p : ℕ}
    (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (b : AffSimp m p) (n : ℕ) (c : AffChain p n) :
    affEval σ n (affMap b n c) = affEval (σ.comp (affRealize b)) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single a q =>
    rw [affMap_single, affEval_single, affEval_single, ContinuousMap.comp_assoc, affRealize_comp]

private def affCone {m : ℕ} (v : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    AffChain m n →ₗ[ℚ] AffChain m (n + 1) :=
  Finsupp.lmapDomain ℚ ℚ (fun a => Fin.cons v a)

@[simp]
private lemma affCone_single {m : ℕ} (v : stdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (a : AffSimp m n) (q : ℚ) :
    affCone v n (Finsupp.single a q) = Finsupp.single (Fin.cons v a) q :=
  Finsupp.mapDomain_single

private lemma affMap_affCone {m p : ℕ} (b : AffSimp m p) (v : stdSimplex ℝ (Fin (p + 1)))
    (n : ℕ) (c : AffChain p n) :
    affMap b (n + 1) (affCone v n c) = affCone (affRealize b v) n (affMap b n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single a q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j

private lemma affBdry_affCone_zero {m : ℕ} (v : stdSimplex ℝ (Fin (m + 1))) (c : AffChain m 0) :
    affBdry m 0 (affCone v 0 c) = c - (affAug m c) • Finsupp.single (fun _ => v) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, add_smul, ihx, ihy]; abel
  | single a q =>
    rw [affCone_single, affBdry_single, affAug_single, Fin.sum_univ_two]
    have h0 : Fin.cons v a ∘ (0 : Fin 2).succAbove = a := by funext i; fin_cases i; rfl
    have h1 : Fin.cons v a ∘ (1 : Fin 2).succAbove = fun _ => v := by funext i; fin_cases i; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1,
      smul_add, smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one]
    abel

private lemma affBdry_affCone_succ {m : ℕ} (v : stdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (c : AffChain m (n + 1)) :
    affBdry m (n + 1) (affCone v (n + 1) c) + affCone v n (affBdry m n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ihx, ihy]
  | single a q =>
    rw [affCone_single, affBdry_single, affBdry_single, map_smul, map_sum, Fin.sum_univ_succ]
    have h0 : Fin.cons v a ∘ (0 : Fin (n + 3)).succAbove = a := by
      funext i; simp [Fin.succAbove_zero]
    have hsucc : ∀ j : Fin (n + 2),
        Fin.cons v a ∘ j.succ.succAbove = Fin.cons v (a ∘ j.succAbove) := by
      intro j; funext i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp only [Function.comp_apply,
          Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)]
        rfl
      · simp [Fin.succ_succAbove_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      h0, hsucc, smul_add, Finset.smul_sum, smul_neg, affCone_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_neg_distrib]
    abel

private def affBary {m n : ℕ} (a : AffSimp m n) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun k => (∑ i : Fin (n + 1), (a i) k) / (n + 1 : ℝ), by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    refine ⟨fun k => div_nonneg (Finset.sum_nonneg fun i _ => (a i).2.1 k) hpos.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [stdSimplex_sum_eq_one]
    simp [div_self hpos.ne']⟩

private lemma affRealize_affBary {m p n : ℕ} (b : AffSimp m p) (a : AffSimp p n) :
    affRealize b (affBary a) = affBary (fun i => affRealize b (a i)) := by
  ext k
  change ∑ j : Fin (p + 1), ((∑ i : Fin (n + 1), (a i) j) / (n + 1 : ℝ)) * (b j) k =
    (∑ i : Fin (n + 1), ∑ j : Fin (p + 1), (a i) j * (b j) k) / (n + 1 : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

private def affSd (m : ℕ) : (n : ℕ) → AffChain m n →ₗ[ℚ] AffChain m n
  | 0 => LinearMap.id
  | n + 1 => Finsupp.lsum ℚ fun a =>
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
        (affCone (affBary a) n (affSd m n (affBdry m n (Finsupp.single a 1))))

private lemma affSd_zero (m : ℕ) (c : AffChain m 0) : affSd m 0 c = c := rfl

private lemma affSd_succ_single (m n : ℕ) (a : AffSimp m (n + 1)) (q : ℚ) :
    affSd m (n + 1) (Finsupp.single a q) =
      q • affCone (affBary a) n (affSd m n (affBdry m n (Finsupp.single a 1))) := by
  simp [affSd, Finsupp.lsum_single]

private lemma affBdry_affSd (m : ℕ) : ∀ (n : ℕ) (c : AffChain m (n + 1)),
    affBdry m n (affSd m (n + 1) c) = affSd m n (affBdry m n c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | single a q =>
      rw [affSd_succ_single, map_smul, affBdry_affCone_zero, affSd_zero, affAug_affBdry,
        zero_smul, sub_zero, affSd_zero, affBdry_single, affBdry_single, one_smul]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | single a q =>
      rw [affSd_succ_single, map_smul]
      have hcone := affBdry_affCone_succ (affBary a) n
        (affSd m (n + 1) (affBdry m (n + 1) (Finsupp.single a 1)))
      have hvan : affBdry m n (affSd m (n + 1) (affBdry m (n + 1) (Finsupp.single a 1))) = 0 := by
        rw [affBdry_affSd m n, affBdry_affBdry, map_zero]
      rw [hvan, map_zero, add_zero] at hcone
      rw [hcone, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma affMap_affSd {m p : ℕ} (b : AffSimp m p) : ∀ (n : ℕ) (c : AffChain p n),
    affMap b n (affSd p n c) = affSd m n (affMap b n c)
  | 0, _ => rfl
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | single a q =>
      rw [affSd_succ_single, affMap_single, affSd_succ_single, map_smul, affMap_affCone,
        affRealize_affBary, affMap_affSd b n, ← affBdry_affMap, affMap_single]

private def affT (m : ℕ) : (n : ℕ) → AffChain m n →ₗ[ℚ] AffChain m (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.lsum ℚ fun a =>
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
        (affCone (affBary a) (n + 1)
          (affSd m (n + 1) (Finsupp.single a 1) - Finsupp.single a 1 -
            affT m n (affBdry m n (Finsupp.single a 1))))

private lemma affT_succ_single (m n : ℕ) (a : AffSimp m (n + 1)) (q : ℚ) :
    affT m (n + 1) (Finsupp.single a q) =
      q • affCone (affBary a) (n + 1)
        (affSd m (n + 1) (Finsupp.single a 1) - Finsupp.single a 1 -
          affT m n (affBdry m n (Finsupp.single a 1))) := by
  simp [affT, Finsupp.lsum_single]

private lemma affBdry_affT (m : ℕ) : ∀ (n : ℕ) (c : AffChain m (n + 1)),
    affBdry m (n + 1) (affT m (n + 1) c) + affT m n (affBdry m n c) =
      affSd m (n + 1) c - c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, ihx, ihy]; abel
    | single a q =>
      have h0 : affT m 0 (affBdry m 0 (Finsupp.single a 1)) = 0 := rfl
      have h0q : affT m 0 (affBdry m 0 (Finsupp.single a q)) = 0 := rfl
      rw [affT_succ_single, h0, h0q, sub_zero, add_zero, map_smul]
      have hcone := affBdry_affCone_succ (affBary a) 0
        (affSd m 1 (Finsupp.single a 1) - Finsupp.single a 1)
      have hvan : affBdry m 0 (affSd m 1 (Finsupp.single a 1) - Finsupp.single a 1) = 0 := by
        rw [map_sub, affBdry_affSd, affSd_zero, sub_self]
      rw [hvan, map_zero, add_zero] at hcone
      rw [hcone, smul_sub, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, ihx, ihy]; abel
    | single a q =>
      rw [affT_succ_single, map_smul]
      have hcone := affBdry_affCone_succ (affBary a) (n + 1)
        (affSd m (n + 2) (Finsupp.single a 1) - Finsupp.single a 1 -
          affT m (n + 1) (affBdry m (n + 1) (Finsupp.single a 1)))
      have hih := affBdry_affT m n (affBdry m (n + 1) (Finsupp.single a 1))
      rw [affBdry_affBdry, map_zero, add_zero] at hih
      have hvan : affBdry m (n + 1)
          (affSd m (n + 2) (Finsupp.single a 1) - Finsupp.single a 1 -
            affT m (n + 1) (affBdry m (n + 1) (Finsupp.single a 1))) = 0 := by
        rw [map_sub, map_sub, affBdry_affSd, hih]; abel
      rw [hvan, map_zero, add_zero] at hcone
      rw [hcone, smul_sub, smul_sub, ← map_smul, ← map_smul, ← map_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      abel

private lemma affMap_affT {m p : ℕ} (b : AffSimp m p) : ∀ (n : ℕ) (c : AffChain p n),
    affMap b (n + 1) (affT p n c) = affT m n (affMap b n c)
  | 0, _ => by simp [affT]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | single a q =>
      rw [affT_succ_single, affMap_single, affT_succ_single, map_smul, affMap_affCone,
        affRealize_affBary]
      congr 2
      rw [map_sub, map_sub, affMap_affSd, affMap_affT b n, ← affBdry_affMap, affMap_single]

/-! #### Diameter shrink of `affSd` in the `ℓ∞` metric on `stdSimplex` -/

private lemma dist_affRealize_le {m n : ℕ} (a : AffSimp m n) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (u v : stdSimplex ℝ (Fin (n + 1))) :
    dist (affRealize a u) (affRealize a v) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro k
  rw [Real.dist_eq]
  change |∑ i, u i * (a i) k - ∑ j, v j * (a j) k| ≤ D
  have hrew : ∑ i, u i * (a i) k - ∑ j, v j * (a j) k =
      ∑ i, ∑ j, u i * v j * ((a i) k - (a j) k) := by
    have h1 : ∑ i, u i * (a i) k = ∑ i, ∑ j, u i * v j * (a i) k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, u i * v j * (a i) k = u i * (∑ j, v j) * (a i) k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, stdSimplex_sum_eq_one v, mul_one]
    have h2 : ∑ j, v j * (a j) k = ∑ i, ∑ j, u i * v j * (a j) k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ i, u i * v j * (a j) k = (∑ i, u i) * v j * (a j) k := by
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [this, stdSimplex_sum_eq_one u, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  calc |∑ i, ∑ j, u i * v j * ((a i) k - (a j) k)|
      ≤ ∑ i, |∑ j, u i * v j * ((a i) k - (a j) k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |u i * v j * ((a i) k - (a j) k)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, u i * v j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (stdSimplex_nonneg u i) (stdSimplex_nonneg v j))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (stdSimplex_nonneg u i)
          (stdSimplex_nonneg v j))
        have hdk := (dist_pi_le_iff hD).mp (by simpa [Subtype.dist_eq] using ha i j) k
        rw [Real.dist_eq] at hdk; exact hdk
    _ = D := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, stdSimplex_sum_eq_one v, mul_one,
          stdSimplex_sum_eq_one u, one_mul]

private lemma dist_affBary_vertex_le {m n : ℕ} (a : AffSimp m n) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (i : Fin (n + 1)) :
    dist (affBary a) (a i) ≤ (n : ℝ) / (n + 1 : ℝ) * D := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hR : 0 ≤ (n : ℝ) / (n + 1 : ℝ) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hR]
  intro k
  rw [Real.dist_eq]
  change |(∑ j : Fin (n + 1), (a j) k) / (n + 1 : ℝ) - (a i) k| ≤ (n : ℝ) / (n + 1 : ℝ) * D
  have hrew : (∑ j : Fin (n + 1), (a j) k) / (n + 1 : ℝ) - (a i) k =
      (∑ j : Fin (n + 1), ((a j) k - (a i) k)) / (n + 1 : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    push_cast
    rw [mul_div_cancel_left₀ _ hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
  calc |∑ j : Fin (n + 1), ((a j) k - (a i) k)|
      ≤ ∑ j : Fin (n + 1), |(a j) k - (a i) k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i, |(a j) k - (a i) k| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, abs_zero, zero_add]
    _ ≤ ∑ _j ∈ Finset.univ.erase i, D := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdk := (dist_pi_le_iff hD).mp (by simpa [Subtype.dist_eq] using ha j i) k
        rw [Real.dist_eq] at hdk; exact hdk
    _ = (n : ℝ) * D := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma dist_affBary_affRealize_le {m n : ℕ} (a : AffSimp m n) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (w : stdSimplex ℝ (Fin (n + 1))) :
    dist (affBary a) (affRealize a w) ≤ (n : ℝ) / (n + 1 : ℝ) * D := by
  have hR : 0 ≤ (n : ℝ) / (n + 1 : ℝ) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hR]
  intro k
  rw [Real.dist_eq]
  change |(affBary a) k - ∑ r : Fin (n + 1), w r * (a r) k| ≤ (n : ℝ) / (n + 1 : ℝ) * D
  have hrew : (affBary a) k - ∑ r : Fin (n + 1), w r * (a r) k =
      ∑ r : Fin (n + 1), w r * ((affBary a) k - (a r) k) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex_sum_eq_one w, one_mul]
  rw [hrew]
  calc |∑ r, w r * ((affBary a) k - (a r) k)|
      ≤ ∑ r, |w r * ((affBary a) k - (a r) k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, w r * ((n : ℝ) / (n + 1 : ℝ) * D) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex_nonneg w r)]
        refine mul_le_mul_of_nonneg_left ?_ (stdSimplex_nonneg w r)
        have hdk := (dist_pi_le_iff hR).mp
          (by simpa [Subtype.dist_eq] using dist_affBary_vertex_le a hD ha r) k
        rw [Real.dist_eq] at hdk; exact hdk
    _ = (n : ℝ) / (n + 1 : ℝ) * D := by
        rw [← Finset.sum_mul, stdSimplex_sum_eq_one w, one_mul]

private lemma affSd_support_in_image {m : ℕ} :
    ∀ (n : ℕ) (a : AffSimp m n) (b : AffSimp m n),
      b ∈ (affSd m n (Finsupp.single a 1)).support →
      ∀ j, ∃ w : stdSimplex ℝ (Fin (n + 1)), b j = affRealize a w := by
  intro n a b hb j
  have hnat : affSd m n (Finsupp.single a 1) =
      affMap a n (affSd n n (Finsupp.single (affId n) 1)) := by
    rw [affMap_affSd, affMap_single]
    congr 2; funext i; exact (affRealize_vertex a i).symm
  rw [hnat] at hb
  have hsub := Finsupp.mapDomain_support hb
  rcases Finset.mem_image.mp hsub with ⟨b0, _, rfl⟩
  exact ⟨b0 j, rfl⟩

private lemma affSd_diam {m : ℕ} :
    ∀ (n : ℕ) (a : AffSimp m n) {D : ℝ} (_hD : 0 ≤ D),
      (∀ i j, dist (a i) (a j) ≤ D) →
      ∀ b ∈ (affSd m n (Finsupp.single a 1)).support,
      ∀ i j, dist (b i) (b j) ≤ (n : ℝ) / (n + 1 : ℝ) * D
  | 0, a, D, _, _, b, hb, i, j => by
    fin_cases i; fin_cases j; simp
  | n + 1, a, D, hD, ha, b, hb, i, j => by
    rw [affSd_succ_single, one_smul] at hb
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hb) with ⟨b', hb', rfl⟩
    rw [affBdry_single, one_smul, map_sum] at hb'
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb') with ⟨r, _, hbr⟩
    rw [map_smul] at hbr
    have hbr' : b' ∈ (affSd m n (Finsupp.single (a ∘ r.succAbove) 1)).support :=
      Finsupp.support_smul hbr
    have hface_diam : ∀ u v, dist ((a ∘ r.succAbove) u) ((a ∘ r.succAbove) v) ≤ D :=
      fun u v => ha _ _
    have hmono : (n : ℝ) / (n + 1 : ℝ) * D ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp; positivity
    · obtain ⟨w', hw'⟩ := affSd_support_in_image n (a ∘ r.succAbove) b' hbr' j'
      change dist (affBary a) (b' j') ≤ _
      rw [hw', ← affRealize_face]
      exact dist_affBary_affRealize_le a hD ha (faceMap n r w')
    · obtain ⟨w', hw'⟩ := affSd_support_in_image n (a ∘ r.succAbove) b' hbr' i'
      change dist (b' i') (affBary a) ≤ _
      rw [dist_comm, hw', ← affRealize_face]
      exact dist_affBary_affRealize_le a hD ha (faceMap n r w')
    · change dist (b' i') (b' j') ≤ _
      exact (affSd_diam n (a ∘ r.succAbove) hD hface_diam b' hbr' i' j').trans hmono

private def affSdIter (m n : ℕ) : ℕ → AffChain m n →ₗ[ℚ] AffChain m n
  | 0 => LinearMap.id
  | k + 1 => (affSd m n).comp (affSdIter m n k)

private lemma affSdIter_diam (m n : ℕ) : ∀ (k : ℕ) (a : AffSimp m n) {D : ℝ} (_hD : 0 ≤ D),
    (∀ i j, dist (a i) (a j) ≤ D) →
    ∀ b ∈ (affSdIter m n k (Finsupp.single a 1)).support,
    ∀ i j, dist (b i) (b j) ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * D
  | 0, a, D, _, ha, b, hb, i, j => by
    have : b = a := by simpa [affSdIter] using hb
    subst this; simpa using ha i j
  | k + 1, a, D, hD, ha, b, hb, i, j => by
    change b ∈ (affSd m n (affSdIter m n k (Finsupp.single a 1))).support at hb
    have hexp : affSdIter m n k (Finsupp.single a 1) =
        ∑ c ∈ (affSdIter m n k (Finsupp.single a 1)).support,
          (affSdIter m n k (Finsupp.single a 1) c) • Finsupp.single c 1 := by
      ext c
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hexp, map_sum] at hb
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb) with ⟨c, hc, hbc⟩
    rw [map_smul] at hbc
    have hbc' : b ∈ (affSd m n (Finsupp.single c 1)).support := Finsupp.support_smul hbc
    have hc_diam := affSdIter_diam m n k a hD ha c hc
    have hstep := affSd_diam n c (by positivity) hc_diam b hbc' i j
    rw [pow_succ']
    linarith

/-! #### Singular barycentric subdivision `singSd`, `singT`, and small chains -/

private def singSd (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ℚ] SingChain X n :=
  Finsupp.lsum ℚ fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (affEval σ n (affSd n n (Finsupp.single (affId n) 1)))

private lemma singSd_single {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (q : ℚ) :
    singSd X n (Finsupp.single σ q) =
      q • affEval σ n (affSd n n (Finsupp.single (affId n) 1)) := by
  simp [singSd, Finsupp.lsum_single]

private lemma singSd_zero {X : Type*} [TopologicalSpace X] (x : SingChain X 0) :
    singSd X 0 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, iha, ihb]
  | single σ q =>
    rw [singSd_single, affSd_zero, affEval_single, affRealize_affId]
    simp

private lemma singSd_singMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : SingChain X n) :
    singMap f n (singSd X n x) = singSd Y n (singMap f n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single σ q =>
    rw [singSd_single, singMap_single, singSd_single, map_smul]
    congr 1
    have hcomp : ∀ c : AffChain n n, singMap f n (affEval σ n c) = affEval (f.comp σ) n c := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]
      | single a r => rw [affEval_single, singMap_single, affEval_single]; rfl
    exact hcomp _

private lemma singBdry_singSd {X : Type*} [TopologicalSpace X] (n : ℕ) (x : SingChain X (n + 1)) :
    singBdry X n (singSd X (n + 1) x) = singSd X n (singBdry X n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single σ q =>
    rw [singSd_single, singBdry_single, map_smul, map_smul, map_sum,
      singBdry_affEval, affBdry_affSd, affBdry_single, one_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, singSd_single, one_smul]
    congr 1
    have h1 : Finsupp.single (affId (n + 1) ∘ i.succAbove) (1 : ℚ) =
        affMap (affId (n + 1) ∘ i.succAbove) n (Finsupp.single (affId n) 1) := by
      rw [affMap_single]; congr 1; funext j; exact (affRealize_vertex _ j).symm
    rw [h1, ← affMap_affSd, affEval_affMap, ← faceMap_eq_affRealize]

private def singT (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ℚ] SingChain X (n + 1) :=
  Finsupp.lsum ℚ fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (affEval σ (n + 1) (affT n n (Finsupp.single (affId n) 1)))

private lemma singT_single {X : Type*} [TopologicalSpace X] (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (q : ℚ) :
    singT X n (Finsupp.single σ q) =
      q • affEval σ (n + 1) (affT n n (Finsupp.single (affId n) 1)) := by
  simp [singT, Finsupp.lsum_single]

private lemma singBdry_singT {X : Type*} [TopologicalSpace X] (n : ℕ) (x : SingChain X (n + 1)) :
    singBdry X (n + 1) (singT X (n + 1) x) + singT X n (singBdry X n x) =
      singSd X (n + 1) x - x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, iha, ihb]; abel
  | single σ q =>
    rw [singT_single, singBdry_single, singSd_single, map_smul, map_smul, map_sum,
      singBdry_affEval]
    have hht := affBdry_affT (n + 1) n (Finsupp.single (affId (n + 1)) 1)
    have h1 : affBdry (n + 1) (n + 1) (affT (n + 1) (n + 1) (Finsupp.single (affId (n + 1)) 1)) =
        affSd (n + 1) (n + 1) (Finsupp.single (affId (n + 1)) 1) - Finsupp.single (affId (n +
          1)) 1 -
          affT (n + 1) n (affBdry (n + 1) n (Finsupp.single (affId (n + 1)) 1)) := by
      rw [← hht]; abel
    rw [h1, map_sub, map_sub, affEval_single, affRealize_affId]
    have hTface :
        affEval σ (n + 1) (affT (n + 1) n (affBdry (n + 1) n (Finsupp.single (affId (n + 1)) 1))) =
        ∑ i : Fin (n + 2),
          (-1 : ℚ) ^ i.val • singT X n (Finsupp.single (σ.comp (faceMap n i)) 1) := by
      rw [affBdry_single, one_smul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, singT_single, one_smul]
      congr 1
      have hfac : Finsupp.single (affId (n + 1) ∘ i.succAbove) (1 : ℚ) =
          affMap (affId (n + 1) ∘ i.succAbove) n (Finsupp.single (affId n) 1) := by
        rw [affMap_single]; congr 1; funext j; exact (affRealize_vertex _ j).symm
      rw [hfac, ← affMap_affT, affEval_affMap, ← faceMap_eq_affRealize]
    rw [hTface]
    simp_rw [map_smul]
    simp only [smul_sub, ContinuousMap.comp_id, Finsupp.smul_single, smul_eq_mul, mul_one]
    abel

private def singSdIter (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ℕ → SingChain X n →ₗ[ℚ] SingChain X n
  | 0 => LinearMap.id
  | k + 1 => (singSd X n).comp (singSdIter X n k)

private def singTIter (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ℕ → SingChain X n →ₗ[ℚ] SingChain X (n + 1)
  | 0 => 0
  | k + 1 => singTIter X n k + (singT X n).comp (singSdIter X n k)

private lemma singSdIter_add {X : Type*} [TopologicalSpace X] (n k m : ℕ) (x : SingChain X n) :
    singSdIter X n (k + m) x = singSdIter X n m (singSdIter X n k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change singSd X n (singSdIter X n (k + m) x) =
      singSd X n (singSdIter X n m (singSdIter X n k x))
    rw [ih]

private lemma singSdIter_zero_deg {X : Type*} [TopologicalSpace X] (k : ℕ) (x : SingChain X 0) :
    singSdIter X 0 k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => change singSd X 0 (singSdIter X 0 k x) = x; rw [singSd_zero, ih]

private lemma singSdIter_singMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n k : ℕ) (x : SingChain X n) :
    singMap f n (singSdIter X n k x) = singSdIter Y n k (singMap f n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change singMap f n (singSd X n (singSdIter X n k x)) =
      singSd Y n (singSdIter Y n k (singMap f n x))
    rw [singSd_singMap, ih]

private lemma singBdry_singSdIter {X : Type*} [TopologicalSpace X] (n k : ℕ)
    (x : SingChain X (n + 1)) :
    singBdry X n (singSdIter X (n + 1) k x) = singSdIter X n k (singBdry X n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change singBdry X n (singSd X (n + 1) (singSdIter X (n + 1) k x)) =
      singSd X n (singSdIter X n k (singBdry X n x))
    rw [singBdry_singSd, ih]

private lemma singBdry_singTIter {X : Type*} [TopologicalSpace X] (n k : ℕ)
    (x : SingChain X (n + 1)) :
    singBdry X (n + 1) (singTIter X (n + 1) k x) + singTIter X n k (singBdry X n x) =
      singSdIter X (n + 1) k x - x := by
  induction k with
  | zero => simp [singTIter, singSdIter]
  | succ k ih =>
    change singBdry X (n + 1) (singTIter X (n + 1) k x + singT X (n + 1) (singSdIter X (n +
      1) k x)) +
      (singTIter X n k (singBdry X n x) + singT X n (singSdIter X n k (singBdry X n x))) =
      singSd X (n + 1) (singSdIter X (n + 1) k x) - x
    rw [map_add, ← singBdry_singSdIter]
    have hstep := singBdry_singT n (singSdIter X (n + 1) k x)
    have hcomb :
        (singBdry X (n + 1) (singTIter X (n + 1) k x) + singTIter X n k (singBdry X n x)) +
        (singBdry X (n + 1) (singT X (n + 1) (singSdIter X (n + 1) k x)) +
          singT X n (singBdry X n (singSdIter X (n + 1) k x))) =
        (singSdIter X (n + 1) k x - x) +
        (singSd X (n + 1) (singSdIter X (n + 1) k x) - singSdIter X (n + 1) k x) := by
      rw [ih, hstep]
    calc _ = (singBdry X (n + 1) (singTIter X (n + 1) k x) + singTIter X n k (singBdry X n x)) +
            (singBdry X (n + 1) (singT X (n + 1) (singSdIter X (n + 1) k x)) +
              singT X n (singBdry X n (singSdIter X (n + 1) k x))) := by abel
      _ = _ := by rw [hcomb]; abel

private lemma singSdIter_eq_affEval {X : Type*} [TopologicalSpace X] (n k : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singSdIter X n k (Finsupp.single σ 1) =
      affEval σ n (affSdIter n n k (Finsupp.single (affId n) 1)) := by
  induction k with
  | zero =>
    change Finsupp.single σ 1 = affEval σ n (Finsupp.single (affId n) 1)
    rw [affEval_single, affRealize_affId, ContinuousMap.comp_id]
  | succ k ih =>
    change singSd X n (singSdIter X n k (Finsupp.single σ 1)) =
      affEval σ n (affSd n n (affSdIter n n k (Finsupp.single (affId n) 1)))
    rw [ih]
    generalize affSdIter n n k (Finsupp.single (affId n) 1) = c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | single a q =>
      rw [affEval_single, singSd_single, show Finsupp.single a q = q • Finsupp.single a 1 by simp,
        map_smul, map_smul]
      congr 1
      rw [← affEval_affMap, affMap_affSd, affMap_single]
      congr 3; funext j; exact affRealize_vertex a j

private def IsSmall {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (x : SingChain X n) : Prop :=
  ∀ σ ∈ x.support, Set.range σ ⊆ U ∨ Set.range σ ⊆ V

private lemma isSmall_add {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {x y : SingChain X n} (hx : IsSmall U V x) (hy : IsSmall U V y) :
    IsSmall U V (x + y) := by
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact hx σ h
  · exact hy σ h

private lemma isSmall_singSd {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {x : SingChain X n} (hx : IsSmall U V x) : IsSmall U V (singSd X n x) := by
  have hexp : x = ∑ σ ∈ x.support, x σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hexp, map_sum]
  intro τ hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨σ, hσ, hστ⟩
  rw [map_smul] at hστ
  have h1 : τ ∈ (singSd X n (Finsupp.single σ 1)).support := Finsupp.support_smul hστ
  rw [singSd_single, one_smul] at h1
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨a, _, rfl⟩
  rcases hx σ hσ with hU | hV
  · left; exact (Set.range_comp_subset_range (affRealize a) σ).trans hU
  · right; exact (Set.range_comp_subset_range (affRealize a) σ).trans hV

private lemma isSmall_singSdIter {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (k : ℕ) {x : SingChain X n} (hx : IsSmall U V x) : IsSmall U V (singSdIter X n k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact isSmall_singSd ih

private lemma small_of_sdIter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) (x : SingChain X n) :
    ∃ k : ℕ, IsSmall U V (singSdIter X n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, fun _ h => by simp at h⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨k1, hk1⟩
    rcases ihy with ⟨k2, hk2⟩
    refine ⟨max k1 k2, ?_⟩
    rw [map_add]
    refine isSmall_add ?_ ?_
    · rw [show max k1 k2 = k1 + (max k1 k2 - k1) by omega, singSdIter_add]
      exact isSmall_singSdIter _ hk1
    · rw [show max k1 k2 = k2 + (max k1 k2 - k2) by omega, singSdIter_add]
      exact isSmall_singSdIter _ hk2
  | single σ q =>
    let cov : Bool → Set (stdSimplex ℝ (Fin (n + 1))) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
    have hopen : ∀ b : Bool, IsOpen (cov b) := by
      intro b; cases b
      · exact hV.preimage σ.continuous
      · exact hU.preimage σ.continuous
    have hsub : (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) ⊆ ⋃ b : Bool, cov b := by
      intro w _
      have hw : σ w ∈ U ∪ V := by rw [hUV]; trivial
      rcases hw with h1 | h2
      · exact Set.mem_iUnion.mpr ⟨true, h1⟩
      · exact Set.mem_iUnion.mpr ⟨false, h2⟩
    obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hsub
    have hlt1 : (n : ℝ) / (n + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt1
    refine ⟨k, fun τ hτ => ?_⟩
    rw [show Finsupp.single σ q = q • Finsupp.single σ 1 by simp, map_smul] at hτ
    have hτ1 : τ ∈ (singSdIter X n k (Finsupp.single σ 1)).support := Finsupp.support_smul hτ
    rw [singSdIter_eq_affEval] at hτ1
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ1) with ⟨b, hb, rfl⟩
    have hid_diam : ∀ i j : Fin (n + 1), dist (affId n i) (affId n j) ≤ 1 := by
      intro i j
      rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
      intro r
      rw [Real.dist_eq]
      change |(Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) r -
        (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) r| ≤ 1
      by_cases hi : r = i <;> by_cases hj : r = j <;>
        simp [hi, hj, Pi.single_apply] <;> split_ifs <;> norm_num
    have hb_diam := affSdIter_diam n n k (affId n) zero_le_one hid_diam b hb
    have hD : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k := by positivity
    obtain ⟨c, hc⟩ := hleb (affRealize b (stdSimplex.vertex 0)) trivial
    have hball : ∀ w, affRealize b w ∈ Metric.ball (affRealize b (stdSimplex.vertex 0)) ε := by
      intro w
      rw [Metric.mem_ball]
      have hd := dist_affRealize_le b (by linarith) hb_diam w (stdSimplex.vertex 0)
      linarith
    cases c
    · right; rintro _ ⟨w, rfl⟩; exact hc (hball w)
    · left; rintro _ ⟨w, rfl⟩; exact hc (hball w)

/-! #### Mayer–Vietoris connecting relation `IsMVRep` -/

private lemma singMap_injective {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (singMap f n) := by
  refine Finsupp.mapDomain_injective fun σ1 σ2 h => ?_
  ext w; exact hf (congrFun (congrArg DFunLike.coe h) w)

private lemma split_isSmall {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (x : SingChain X n) (hx : IsSmall U V x) :
    ∃ (a : SingChain U n) (b : SingChain V n),
      singMap (inclSub U) n a + singMap (inclSub V) n b = x := by
  have hexp : x = ∑ σ ∈ x.support, x σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hexp]
  have hterm : ∀ σ ∈ x.support, ∃ (a : SingChain U n) (b : SingChain V n),
      singMap (inclSub U) n a + singMap (inclSub V) n b = x σ • Finsupp.single σ 1 := by
    intro σ hσ
    rcases hx σ hσ with hU | hV
    · let σU : C(stdSimplex ℝ (Fin (n + 1)), U) :=
        ⟨fun w => ⟨σ w, hU ⟨w, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩
      refine ⟨Finsupp.single σU (x σ), 0, ?_⟩
      rw [map_zero, add_zero, singMap_single, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    · let σV : C(stdSimplex ℝ (Fin (n + 1)), V) :=
        ⟨fun w => ⟨σ w, hV ⟨w, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩
      refine ⟨0, Finsupp.single σV (x σ), ?_⟩
      rw [map_zero, zero_add, singMap_single, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  choose aF bF hF using hterm
  refine ⟨∑ σ ∈ x.support.attach, aF σ.1 σ.2, ∑ σ ∈ x.support.attach, bF σ.1 σ.2, ?_⟩
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  calc ∑ σ ∈ x.support.attach,
        (singMap (inclSub U) n (aF σ.1 σ.2) + singMap (inclSub V) n (bF σ.1 σ.2))
      = ∑ σ ∈ x.support.attach, x σ.1 • Finsupp.single σ.1 1 :=
        Finset.sum_congr rfl fun σ _ => hF σ.1 σ.2
    _ = ∑ σ ∈ x.support, x σ • Finsupp.single σ 1 :=
        Finset.sum_attach x.support (fun σ => x σ • Finsupp.single σ 1)

private lemma ker_sum_singMap {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (a : SingChain U n) (b : SingChain V n)
    (hab : singMap (inclSub U) n a + singMap (inclSub V) n b = 0) :
    ∃ c : SingChain (↑(U ∩ V) : Type _) n,
      singMap (jLeft U V) n c = a ∧ singMap (jRight U V) n c = -b := by
  have hmemV : ∀ σ ∈ a.support, Set.range ((inclSub U).comp σ) ⊆ V := by
    intro σ hσ
    have hcoeff : singMap (inclSub U) n a ((inclSub U).comp σ) = a σ :=
      Finsupp.mapDomain_apply (fun τ1 τ2 h => by
        apply ContinuousMap.ext; intro w
        exact Subtype.ext (congrFun (congrArg DFunLike.coe h) w)) a σ
    have hsum0 : singMap (inclSub U) n a ((inclSub U).comp σ) +
        singMap (inclSub V) n b ((inclSub U).comp σ) = 0 := by
      have := congrArg (fun z : SingChain X n => z ((inclSub U).comp σ)) hab
      simpa using this
    have hne : singMap (inclSub V) n b ((inclSub U).comp σ) ≠ 0 := by
      intro h0; rw [h0, add_zero, hcoeff] at hsum0
      exact (Finsupp.mem_support_iff.mp hσ) hsum0
    have hsupp : (inclSub U).comp σ ∈ (singMap (inclSub V) n b).support :=
      Finsupp.mem_support_iff.mpr hne
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hsupp) with ⟨τ, _, hτ⟩
    rintro _ ⟨w, rfl⟩
    have : ((inclSub U).comp σ) w = ((inclSub V).comp τ) w :=
      congrFun (congrArg DFunLike.coe hτ.symm) w
    rw [this]; exact (τ w).2
  have hexp : a = ∑ σ ∈ a.support, a σ • Finsupp.single σ 1 := by
    ext σ; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  let liftUV : ∀ σ ∈ a.support, C(stdSimplex ℝ (Fin (n + 1)), ↑(U ∩ V)) := fun σ hσ =>
    ⟨fun w => ⟨(σ w).1, (σ w).2, hmemV σ hσ ⟨w, rfl⟩⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp σ.continuous) _⟩
  let c : SingChain ↑(U ∩ V) n := ∑ σ ∈ a.support.attach, a σ.1 • Finsupp.single (liftUV σ.1 σ.2) 1
  have hcU : singMap (jLeft U V) n c = a := by
    rw [map_sum]
    calc ∑ σ ∈ a.support.attach, singMap (jLeft U V) n (a σ.1 • Finsupp.single (liftUV σ.1 σ.2) 1)
        = ∑ σ ∈ a.support.attach, a σ.1 • Finsupp.single σ.1 1 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_smul, singMap_single]; rfl
      _ = ∑ σ ∈ a.support, a σ • Finsupp.single σ 1 :=
          Finset.sum_attach a.support (fun σ => a σ • Finsupp.single σ 1)
      _ = a := hexp.symm
  have hcV : singMap (jRight U V) n c = -b := by
    apply singMap_injective (inclSub V) Subtype.val_injective n
    rw [singMap_comp, show (inclSub V).comp (jRight U V) = (inclSub U).comp (jLeft U V) from rfl,
      ← singMap_comp, hcU, map_neg]
    exact eq_neg_of_add_eq_zero_left hab
  exact ⟨c, hcU, hcV⟩

private def IsMVRep {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (x : SingChain X (n + 1)) (c : SingChain ↑(U ∩ V) n) : Prop :=
  ∃ (k : ℕ) (a : SingChain U (n + 1)) (b : SingChain V (n + 1)),
    singMap (inclSub U) (n + 1) a + singMap (inclSub V) (n + 1) b = singSdIter X (n + 1) k x ∧
    singMap (jLeft U V) n c = singBdry U n a ∧
    singMap (jRight U V) n c = - singBdry V n b

private lemma mvRep_exists {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (x : SingChain X (n + 1)) (hx : singBdry X n x = 0) :
    ∃ c : SingChain ↑(U ∩ V) n, IsMVRep U V n x c := by
  obtain ⟨k, hk⟩ := small_of_sdIter hU hV hUV (n + 1) x
  obtain ⟨a, b, hab⟩ := split_isSmall U V (n + 1) _ hk
  have hbd : singMap (inclSub U) n (singBdry U n a) +
      singMap (inclSub V) n (singBdry V n b) = 0 := by
    rw [← singBdry_singMap, ← singBdry_singMap, ← map_add, hab, singBdry_singSdIter, hx, map_zero]
  obtain ⟨c, hcU, hcV⟩ := ker_sum_singMap U V n _ _ hbd
  exact ⟨c, k, a, b, hab, hcU, hcV⟩

private lemma mvRep_cycle {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {x : SingChain X (n + 2)} {c : SingChain ↑(U ∩ V) (n + 1)}
    (h : IsMVRep U V (n + 1) x c) : singBdry ↑(U ∩ V) n c = 0 := by
  rcases h with ⟨_, a, _, _, hcU, _⟩
  apply singMap_injective (jLeft U V)
    (fun _ _ he => Subtype.ext (congrArg (Subtype.val : U → X) he)) n
  rw [← singBdry_singMap, hcU, singBdry_singBdry, map_zero]

private lemma mvRep_aug_zero {X : Type*} [TopologicalSpace X] {U V : Set X}
    {x : SingChain X 1} {c : SingChain ↑(U ∩ V) 0} (h : IsMVRep U V 0 x c) :
    singAug ↑(U ∩ V) c = 0 := by
  rcases h with ⟨_, a, _, _, hcU, _⟩
  rw [← singAug_singMap (jLeft U V), hcU, singAug_singBdry]

private lemma mvRep_diff_mem_bdry {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    {x1 x2 : SingChain X (n + 1)} {c1 c2 : SingChain ↑(U ∩ V) n}
    (h1 : IsMVRep U V n x1 c1) (h2 : IsMVRep U V n x2 c2)
    (hdiff : ∃ y : SingChain X (n + 2), singBdry X (n + 1) y = x1 - x2) :
    ∃ d : SingChain ↑(U ∩ V) (n + 1), singBdry ↑(U ∩ V) n d = c1 - c2 := by
  rcases h1 with ⟨k1, a1, b1, hab1, hc1U, hc1V⟩
  rcases h2 with ⟨k2, a2, b2, hab2, hc2U, hc2V⟩
  rcases hdiff with ⟨y, hy⟩
  obtain ⟨ky, hky⟩ := small_of_sdIter hU hV hUV (n + 2) y
  let K := max (max k1 k2) ky
  have hk1K : k1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2K : k2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkyK : ky ≤ K := le_max_right _ _
  have hKy : IsSmall U V (singSdIter X (n + 2) K y) := by
    rw [show K = ky + (K - ky) by omega, singSdIter_add]
    exact isSmall_singSdIter _ hky
  obtain ⟨yU, yV, hyUV⟩ := split_isSmall U V (n + 2) _ hKy
  let a1' := singSdIter U (n + 1) (K - k1) a1
  let b1' := singSdIter V (n + 1) (K - k1) b1
  let c1' := singSdIter ↑(U ∩ V) n (K - k1) c1
  let a2' := singSdIter U (n + 1) (K - k2) a2
  let b2' := singSdIter V (n + 1) (K - k2) b2
  let c2' := singSdIter ↑(U ∩ V) n (K - k2) c2
  have hab1' : singMap (inclSub U) (n + 1) a1' +
      singMap (inclSub V) (n + 1) b1' = singSdIter X (n + 1) K x1 := by
    dsimp only [a1', b1']
    rw [singSdIter_singMap, singSdIter_singMap, ← map_add, hab1, ← singSdIter_add,
      show k1 + (K - k1) = K by omega]
  have hab2' : singMap (inclSub U) (n + 1) a2' +
      singMap (inclSub V) (n + 1) b2' = singSdIter X (n + 1) K x2 := by
    dsimp only [a2', b2']
    rw [singSdIter_singMap, singSdIter_singMap, ← map_add, hab2, ← singSdIter_add,
      show k2 + (K - k2) = K by omega]
  have hzero :
      singMap (inclSub U) (n + 1) (a1' - a2' - singBdry U (n + 1) yU) +
      singMap (inclSub V) (n + 1) (b1' - b2' - singBdry V (n + 1) yV) = 0 := by
    simp only [map_sub, ← singBdry_singMap]
    have hdy : singBdry X (n + 1) (singMap (inclSub U) (n + 2) yU) +
        singBdry X (n + 1) (singMap (inclSub V) (n + 2) yV) =
        singSdIter X (n + 1) K x1 - singSdIter X (n + 1) K x2 := by
      rw [← map_add, hyUV, singBdry_singSdIter, hy, map_sub]
    calc _ = (singMap (inclSub U) (n + 1) a1' + singMap (inclSub V) (n + 1) b1') -
            (singMap (inclSub U) (n + 1) a2' + singMap (inclSub V) (n + 1) b2') -
            (singBdry X (n + 1) (singMap (inclSub U) (n + 2) yU) +
              singBdry X (n + 1) (singMap (inclSub V) (n + 2) yV)) := by abel
      _ = 0 := by rw [hab1', hab2', hdy]; abel
  obtain ⟨d0, hd0U, _⟩ := ker_sum_singMap U V (n + 1) _ _ hzero
  have hd0_bdry : singBdry ↑(U ∩ V) n d0 = c1' - c2' := by
    apply singMap_injective (jLeft U V)
      (fun _ _ he => Subtype.ext (congrArg (Subtype.val : U → X) he)) n
    rw [← singBdry_singMap, hd0U, map_sub, map_sub, singBdry_singBdry, sub_zero, map_sub]
    dsimp only [a1', a2', c1', c2']
    rw [singSdIter_singMap, singSdIter_singMap, hc1U, hc2U, singBdry_singSdIter,
      singBdry_singSdIter]
  have hshift : ∀ (m : ℕ) (c : SingChain ↑(U ∩ V) n),
      (∀ (x : SingChain X (n + 1)), IsMVRep U V n x c →
        ∃ t : SingChain ↑(U ∩ V) (n + 1), singBdry ↑(U ∩ V) n t =
          singSdIter ↑(U ∩ V) n m c - c) := by
    intro m c x hx
    cases n with
    | zero =>
      refine ⟨0, ?_⟩; rw [map_zero, singSdIter_zero_deg, sub_self]
    | succ r =>
      refine ⟨singTIter ↑(U ∩ V) (r + 1) m c, ?_⟩
      have hcyc := mvRep_cycle hx
      have ht := singBdry_singTIter r m c
      rw [hcyc, map_zero, add_zero] at ht
      exact ht
  obtain ⟨t1, ht1⟩ := hshift (K - k1) c1 x1 ⟨k1, a1, b1, hab1, hc1U, hc1V⟩
  obtain ⟨t2, ht2⟩ := hshift (K - k2) c2 x2 ⟨k2, a2, b2, hab2, hc2U, hc2V⟩
  refine ⟨d0 - t1 + t2, ?_⟩
  rw [map_add, map_sub, hd0_bdry, ht1, ht2]
  dsimp only [c1', c2']
  abel

private lemma mvRep_exact {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU_ex : ∀ (n : ℕ) (z : SingChain U (n + 1)), singBdry U n z = 0 → ∃ w, singBdry U (n + 1) w =
      z)
    (hV_ex : ∀ (n : ℕ) (z : SingChain V (n + 1)), singBdry V n z = 0 → ∃ w, singBdry V (n + 1) w =
      z)
    (n : ℕ) {x : SingChain X (n + 1)} (hx : singBdry X n x = 0)
    {c : SingChain ↑(U ∩ V) n} (hrep : IsMVRep U V n x c)
    (hcb : ∃ d : SingChain ↑(U ∩ V) (n + 1), singBdry ↑(U ∩ V) n d = c) :
    ∃ y : SingChain X (n + 2), singBdry X (n + 1) y = x := by
  rcases hrep with ⟨k, a, b, hab, hcU, hcV⟩
  rcases hcb with ⟨d, rfl⟩
  have hda : singBdry U n (a - singMap (jLeft U V) (n + 1) d) = 0 := by
    rw [map_sub, singBdry_singMap, hcU, sub_self]
  have hdb : singBdry V n (b + singMap (jRight U V) (n + 1) d) = 0 := by
    rw [map_add, singBdry_singMap, hcV, add_neg_cancel]
  obtain ⟨yU, hyU⟩ := hU_ex n _ hda
  obtain ⟨yV, hyV⟩ := hV_ex n _ hdb
  have hcomp : singMap (inclSub U) (n + 1) (singMap (jLeft U V) (n + 1) d) =
      singMap (inclSub V) (n + 1) (singMap (jRight U V) (n + 1) d) := by
    rw [singMap_comp, singMap_comp]; rfl
  have hT := singBdry_singTIter n k x
  rw [hx, map_zero, add_zero] at hT
  refine ⟨singMap (inclSub U) (n + 2) yU + singMap (inclSub V) (n + 2) yV -
    singTIter X (n + 1) k x, ?_⟩
  rw [map_sub, map_add, singBdry_singMap, singBdry_singMap, hyU, hyV, map_sub, map_add, hT,
    ← hab, hcomp]
  abel

private lemma mvRep_add {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {x1 x2 : SingChain X (n + 1)} {c1 c2 : SingChain ↑(U ∩ V) n}
    (h1 : IsMVRep U V n x1 c1) (h2 : IsMVRep U V n x2 c2) :
    ∃ (k1' k2' : ℕ),
      IsMVRep U V n (x1 + x2) (singSdIter ↑(U ∩ V) n k1' c1 + singSdIter ↑(U ∩ V) n k2' c2) := by
  rcases h1 with ⟨k1, a1, b1, hab1, hc1U, hc1V⟩
  rcases h2 with ⟨k2, a2, b2, hab2, hc2U, hc2V⟩
  let K := max k1 k2
  refine ⟨K - k1, K - k2, K,
    singSdIter U (n + 1) (K - k1) a1 + singSdIter U (n + 1) (K - k2) a2,
    singSdIter V (n + 1) (K - k1) b1 + singSdIter V (n + 1) (K - k2) b2, ?_, ?_, ?_⟩
  · simp only [map_add, singSdIter_singMap]
    calc _ = singSdIter X (n + 1) (K - k1)
              (singMap (inclSub U) (n + 1) a1 + singMap (inclSub V) (n + 1) b1) +
            singSdIter X (n + 1) (K - k2)
              (singMap (inclSub U) (n + 1) a2 + singMap (inclSub V) (n + 1) b2) := by
              rw [map_add, map_add]; abel
      _ = singSdIter X (n + 1) K x1 + singSdIter X (n + 1) K x2 := by
            rw [hab1, hab2, ← singSdIter_add, ← singSdIter_add,
              show k1 + (K - k1) = K by omega, show k2 + (K - k2) = K by omega]
  · simp only [map_add, singSdIter_singMap, hc1U, hc2U, singBdry_singSdIter]
  · simp only [map_add, singSdIter_singMap, hc1V, hc2V, map_neg, singBdry_singSdIter, neg_add]

private lemma mvRep_smul {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (r : ℚ) {x : SingChain X (n + 1)} {c : SingChain ↑(U ∩ V) n}
    (h : IsMVRep U V n x c) : IsMVRep U V n (r • x) (r • c) := by
  rcases h with ⟨k, a, b, hab, hcU, hcV⟩
  refine ⟨k, r • a, r • b, ?_, ?_, ?_⟩
  · rw [map_smul, map_smul, ← smul_add, hab, map_smul]
  · rw [map_smul, map_smul, hcU]
  · rw [map_smul, map_smul, hcV, smul_neg]

/-! #### Homology of `Alex4Set` (model of S¹) and `Alex6` (model of S²) -/

private lemma singAug_exact_of_pathConnected {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (x : SingChain X 0) :
    singAug X x = 0 ↔ ∃ y : SingChain X 1, singBdry X 0 y = x := by
  constructor
  · intro hx
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    let σ0 : C(stdSimplex ℝ (Fin 1), X) := ⟨fun _ => x0, continuous_const⟩
    have hstep : ∀ σ : C(stdSimplex ℝ (Fin 1), X),
        ∃ e : SingChain X 1, singBdry X 0 e = Finsupp.single σ 1 - Finsupp.single σ0 1 := by
      intro σ
      obtain ⟨γ⟩ := PathConnectedSpace.joined x0 (σ (stdSimplex.vertex 0))
      let τ : C(stdSimplex ℝ (Fin 2), X) :=
        ⟨fun w => γ ⟨w 1, stdSimplex_nonneg w 1, by
          have := stdSimplex_sum_eq_one w
          rw [Fin.sum_univ_two] at this
          linarith [stdSimplex_nonneg w 0]⟩,
          γ.continuous.comp (Continuous.subtype_mk
            ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _)⟩
      refine ⟨Finsupp.single τ 1, ?_⟩
      rw [singBdry_single, one_smul, Fin.sum_univ_two]
      have h0 : τ.comp (faceMap 0 0) = σ := by
        ext u
        have hu : u = stdSimplex.vertex 0 := by
          ext i; fin_cases i
          have h := stdSimplex_sum_eq_one u
          rw [Fin.sum_univ_one] at h
          simp [h]
        rw [hu]
        have hv : (faceMap 0 0) (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
          change stdSimplex.map (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0) = _
          rw [stdSimplex.map_vertex]; rfl
        change τ ((faceMap 0 0) (stdSimplex.vertex 0)) = σ (stdSimplex.vertex 0)
        rw [hv]
        have h1 : (⟨(stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 1,
            stdSimplex_nonneg _ 1, by
              have := stdSimplex_sum_eq_one (stdSimplex.vertex (S := ℝ) (1 : Fin 2))
              rw [Fin.sum_univ_two] at this
              linarith [stdSimplex_nonneg (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 0]⟩ : I) = 1 :=
          Subtype.ext (by simp [stdSimplex.vertex_coe])
        exact (congrArg γ h1).trans γ.target
      have h1 : τ.comp (faceMap 0 1) = σ0 := by
        ext u
        have hu : u = stdSimplex.vertex 0 := by
          ext i; fin_cases i
          have h := stdSimplex_sum_eq_one u
          rw [Fin.sum_univ_one] at h
          simp [h]
        rw [hu]
        have hv : (faceMap 0 1) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
          change stdSimplex.map (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0) = _
          rw [stdSimplex.map_vertex]; rfl
        change τ ((faceMap 0 1) (stdSimplex.vertex 0)) = x0
        rw [hv]
        have h0' : (⟨(stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1,
            stdSimplex_nonneg _ 1, by
              have := stdSimplex_sum_eq_one (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
              rw [Fin.sum_univ_two] at this
              linarith [stdSimplex_nonneg (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 0]⟩ : I) = 0 :=
          Subtype.ext (by simp [stdSimplex.vertex_coe])
        exact (congrArg γ h0').trans γ.source
      simp [h0, h1, sub_eq_add_neg]
    have hgen : ∀ z : SingChain X 0,
        ∃ y : SingChain X 1, singBdry X 0 y = z - (singAug X z) • Finsupp.single σ0 1 := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b iha ihb =>
        rcases iha with ⟨ya, hya⟩; rcases ihb with ⟨yb, hyb⟩
        refine ⟨ya + yb, ?_⟩
        rw [map_add, hya, hyb, map_add, add_smul]; abel
      | single σ q =>
        rcases hstep σ with ⟨e, he⟩
        refine ⟨q • e, ?_⟩
        rw [map_smul, he, smul_sub, singAug_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rcases hgen x with ⟨y, hy⟩
    rw [hx, zero_smul, sub_zero] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact singAug_singBdry y

private abbrev Va4 : Set Alex4Set := {y | y.1 ≤ alexMidA}
private abbrev Vb4 : Set Alex4Set := {y | y.1 ≤ alexMidB}

private lemma isOpen_Va4 : IsOpen Va4 :=
  (isOpen_downset alexMidA).preimage continuous_subtype_val

private lemma isOpen_Vb4 : IsOpen Vb4 :=
  (isOpen_downset alexMidB).preimage continuous_subtype_val

private lemma Va4_union_Vb4 : Va4 ∪ Vb4 = Set.univ := by
  ext ⟨⟨l, s⟩, h4⟩
  have hl : l < 2 := (mem_Alex4Set_iff _).mp h4
  simp only [Set.mem_union, Set.mem_univ, iff_true, Va4, Vb4, Set.mem_ofPred_eq]
  fin_cases l
  · left; exact Or.inr (show (0 : Fin 3) < 1 by decide)
  · cases s
    · left; exact Or.inl rfl
    · right; exact Or.inl rfl
  · exfalso; revert hl; decide

private def homeoVa4 : Va4 ≃ₜ {x : Alex6 | x ≤ alexMidA} where
  toFun y := ⟨y.1.1, y.2⟩
  invFun x := ⟨⟨x.1, (mem_Alex4Set_iff x.1).mpr (by
    rcases x.2 with h | h
    · rw [h]; show (1 : Fin 3) < 2; decide
    · exact lt_trans h (show (1 : Fin 3) < 2 by decide))⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val _) _

private def homeoVb4 : Vb4 ≃ₜ {x : Alex6 | x ≤ alexMidB} where
  toFun y := ⟨y.1.1, y.2⟩
  invFun x := ⟨⟨x.1, (mem_Alex4Set_iff x.1).mpr (by
    rcases x.2 with h | h
    · rw [h]; show (1 : Fin 3) < 2; decide
    · exact lt_trans h (show (1 : Fin 3) < 2 by decide))⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val _) _

private lemma exact_of_homeo_succ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (hB : ∀ (n : ℕ) (z : SingChain B (n + 1)), singBdry B n z = 0 →
      ∃ w, singBdry B (n + 1) w = z) :
    ∀ (n : ℕ) (z : SingChain A (n + 1)), singBdry A n z = 0 →
      ∃ w, singBdry A (n + 1) w = z := by
  intro n z hz
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have hzB : singBdry B n (singMap f (n + 1) z) = 0 := by
    rw [singBdry_singMap, hz, map_zero]
  obtain ⟨w, hw⟩ := hB n _ hzB
  refine ⟨singMap g (n + 2) w, ?_⟩
  rw [singBdry_singMap, hw, singMap_comp]
  have hgf : g.comp f = ContinuousMap.id A := by ext a; exact e.left_inv a
  rw [hgf, singMap_id]

private lemma Va4_exact_succ (n : ℕ) (z : SingChain Va4 (n + 1)) (hz : singBdry Va4 n z = 0) :
    ∃ w, singBdry Va4 (n + 1) w = z :=
  exact_of_homeo_succ homeoVa4
    (fun k => alexCone_exact_succ (S := {x : Alex6 | x ≤ alexMidA}) ⟨alexMidA, Or.inl rfl⟩
      (fun y => y.2) k) n z hz

private lemma Vb4_exact_succ (n : ℕ) (z : SingChain Vb4 (n + 1)) (hz : singBdry Vb4 n z = 0) :
    ∃ w, singBdry Vb4 (n + 1) w = z :=
  exact_of_homeo_succ homeoVb4
    (fun k => alexCone_exact_succ (S := {x : Alex6 | x ≤ alexMidB}) ⟨alexMidB, Or.inl rfl⟩
      (fun y => y.2) k) n z hz

private lemma Va4_exact_zero (z : SingChain Va4 0) (hz : singAug Va4 z = 0) :
    ∃ w, singBdry Va4 0 w = z := by
  let f : C(Va4, {x : Alex6 | x ≤ alexMidA}) := ⟨homeoVa4, homeoVa4.continuous⟩
  let g : C({x : Alex6 | x ≤ alexMidA}, Va4) := ⟨homeoVa4.symm, homeoVa4.symm.continuous⟩
  have hzB : singAug {x : Alex6 | x ≤ alexMidA} (singMap f 0 z) = 0 := by
    rw [singAug_singMap, hz]
  obtain ⟨w, hw⟩ := alexCone_exact_zero (S := {x : Alex6 | x ≤ alexMidA}) ⟨alexMidA, Or.inl rfl⟩
    (fun y => y.2) _ hzB
  refine ⟨singMap g 1 w, ?_⟩
  rw [singBdry_singMap, hw, singMap_comp]
  have hgf : g.comp f = ContinuousMap.id Va4 := by
    apply ContinuousMap.ext; intro a; exact homeoVa4.left_inv a
  rw [hgf, singMap_id]

private lemma Vb4_exact_zero (z : SingChain Vb4 0) (hz : singAug Vb4 z = 0) :
    ∃ w, singBdry Vb4 0 w = z := by
  let f : C(Vb4, {x : Alex6 | x ≤ alexMidB}) := ⟨homeoVb4, homeoVb4.continuous⟩
  let g : C({x : Alex6 | x ≤ alexMidB}, Vb4) := ⟨homeoVb4.symm, homeoVb4.symm.continuous⟩
  have hzB : singAug {x : Alex6 | x ≤ alexMidB} (singMap f 0 z) = 0 := by
    rw [singAug_singMap, hz]
  obtain ⟨w, hw⟩ := alexCone_exact_zero (S := {x : Alex6 | x ≤ alexMidB}) ⟨alexMidB, Or.inl rfl⟩
    (fun y => y.2) _ hzB
  refine ⟨singMap g 1 w, ?_⟩
  rw [singBdry_singMap, hw, singMap_comp]
  have hgf : g.comp f = ContinuousMap.id Vb4 := by
    apply ContinuousMap.ext; intro a; exact homeoVb4.left_inv a
  rw [hgf, singMap_id]

private abbrev BotSet := ↑(Va4 ∩ Vb4)

private def botPt (b : Bool) : BotSet :=
  ⟨⟨⟨0, b⟩, (mem_Alex4Set_iff _).mpr (show (0 : Fin 3) < 2 by decide)⟩,
    Or.inr (show (0 : Fin 3) < 1 by decide), Or.inr (show (0 : Fin 3) < 1 by decide)⟩

private lemma botPt_injective : Function.Injective botPt := fun _ _ h => by
  have := congrArg (fun p : BotSet => p.1.1.side) h; simpa [botPt] using this

private lemma botSet_eq (p : BotSet) : p = botPt p.1.1.side := by
  rcases p with ⟨⟨⟨l, s⟩, _⟩, hA, hB⟩
  ext
  change Alex6.mk l s = ⟨0, s⟩
  fin_cases l
  · rfl
  · cases s
    · exfalso; rcases hB with h | h
      · simp [alexMidB] at h
      · exact lt_irrefl _ h
    · exfalso; rcases hA with h | h
      · simp [alexMidA] at h
      · exact lt_irrefl _ h
  · exfalso; rcases hA with h | h
    · simp [alexMidA] at h
    · change (2 : Fin 3) < 1 at h; revert h; decide

private lemma botSet_isOpen_singleton (b : Bool) : IsOpen ({botPt b} : Set BotSet) := by
  have hopen6 : IsOpen ({Alex6.mk 0 b} : Set Alex6) := by
    intro x y hxy hy
    have hy' : y = ⟨0, b⟩ := hy
    subst hy'
    rcases hxy with rfl | hlt
    · rfl
    · exfalso; exact (Nat.not_lt_zero _ hlt)
  have hpre : (fun p : BotSet => p.1.1) ⁻¹' ({Alex6.mk 0 b} : Set Alex6) = {botPt b} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hp
      ext; exact hp
    · rintro rfl; rfl
  rw [← hpre]
  exact hopen6.preimage (continuous_subtype_val.comp continuous_subtype_val)

private lemma botSet_simplex_const {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), BotSet)) :
    σ = ⟨fun _ => σ (stdSimplex.vertex 0), continuous_const⟩ := by
  have hconn : ConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
    have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
        ⟨stdSimplex.vertex 0, single_mem_stdSimplex ℝ 0⟩
    infer_instance
  let b0 := (σ (stdSimplex.vertex 0)).1.1.side
  have h0 : σ (stdSimplex.vertex 0) = botPt b0 := botSet_eq _
  have hclopen : IsClopen (σ ⁻¹' {botPt b0}) := by
    refine ⟨?_, (botSet_isOpen_singleton b0).preimage σ.continuous⟩
    rw [← isOpen_compl_iff]
    have hcompl : (σ ⁻¹' {botPt b0})ᶜ = σ ⁻¹' {botPt (!b0)} := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [botSet_eq (σ w), botPt_injective.eq_iff, botPt_injective.eq_iff]
      cases (σ w).1.1.side <;> cases b0 <;> decide
    rw [hcompl]
    exact (botSet_isOpen_singleton (!b0)).preimage σ.continuous
  have huniv : σ ⁻¹' {botPt b0} = Set.univ :=
    hclopen.eq_univ ⟨stdSimplex.vertex 0, by simp [h0]⟩
  apply ContinuousMap.ext; intro w
  have hw : w ∈ σ ⁻¹' {botPt b0} := by rw [huniv]; trivial
  exact hw.trans h0.symm

private def botConstSimp (n : ℕ) (b : Bool) : C(stdSimplex ℝ (Fin (n + 1)), BotSet) :=
  ⟨fun _ => botPt b, continuous_const⟩

private lemma botConstSimp_injective (n : ℕ) :
  Function.Injective (botConstSimp n) := fun _ _ h => by
  have := congrArg (fun f : C(stdSimplex ℝ (Fin (n + 1)), BotSet) =>
    (f (stdSimplex.vertex 0)).1.1.side) h
  simpa [botConstSimp, botPt] using this

private lemma botSet_simplex_eq (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), BotSet)) :
    σ = botConstSimp n (σ (stdSimplex.vertex 0)).1.1.side := by
  rw [botSet_simplex_const σ]
  apply ContinuousMap.ext; intro _; exact botSet_eq _

private def botEvalFalse : SingChain BotSet 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun σ => if σ = botConstSimp 0 false then LinearMap.id else 0

private lemma botEvalFalse_single (b : Bool) (q : ℚ) :
    botEvalFalse (Finsupp.single (botConstSimp 0 b) q) = if b = false then q else 0 := by
  simp only [botEvalFalse, Finsupp.lsum_single, (botConstSimp_injective 0).eq_iff]
  split_ifs <;> simp

private lemma botSet_bdry_const (n : ℕ) (b : Bool) :
    singBdry BotSet n (Finsupp.single (botConstSimp (n + 1) b) (1 : ℚ)) =
      if Even n then 0 else Finsupp.single (botConstSimp n b) 1 := by
  rw [singBdry_single, one_smul]
  have hface : ∀ i : Fin (n + 2), (botConstSimp (n + 1) b).comp (faceMap n i) = botConstSimp n b :=
    fun _ => rfl
  simp_rw [hface, ← Finset.sum_smul]
  clear hface
  have halt : ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val = if Even n then 0 else 1 := by
    induction n with
    | zero => simp [Fin.sum_univ_two]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      rw [ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [if_pos hk, if_neg hk1, zero_add]
        rcases hk with ⟨m, rfl⟩
        rw [show (Fin.last (m + m + 2)).val = 2 * (m + 1) by simp; omega, pow_mul]; norm_num
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [if_neg hk, if_pos hk1]
        rw [Nat.not_even_iff_odd] at hk
        rcases hk with ⟨m, rfl⟩
        rw [show (Fin.last (2 * m + 1 + 2)).val = 2 * (m + 1) + 1 by simp; omega, pow_succ, pow_mul]
        norm_num
  rw [halt]; split_ifs <;> simp

private lemma botEvalFalse_bdry (d : SingChain BotSet 1) :
    botEvalFalse (singBdry BotSet 0 d) = 0 := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single σ q =>
    let b := (σ (stdSimplex.vertex 0)).1.1.side
    rw [botSet_simplex_eq 1 σ,
      show Finsupp.single (botConstSimp 1 b) q = q • Finsupp.single (botConstSimp 1 b) 1 by simp,
      map_smul, botSet_bdry_const, if_pos Even.zero, smul_zero, map_zero]

private lemma botSet_H0_exact (c : SingChain BotSet 0) (haug : singAug BotSet c = 0) :
    botEvalFalse c = 0 ↔ ∃ d : SingChain BotSet 1, singBdry BotSet 0 d = c := by
  constructor
  · intro hev
    refine ⟨0, ?_⟩
    rw [map_zero]
    ext σ
    rw [botSet_simplex_eq 0 σ]
    have hdecomp : c = c (botConstSimp 0 false) • Finsupp.single (botConstSimp 0 false) 1 +
        c (botConstSimp 0 true) • Finsupp.single (botConstSimp 0 true) 1 := by
      ext τ
      rw [botSet_simplex_eq 0 τ]
      cases (τ (stdSimplex.vertex 0)).1.1.side <;>
        simp [(botConstSimp_injective 0).eq_iff]
    have hf0 : c (botConstSimp 0 false) = 0 := by
      have := congrArg botEvalFalse hdecomp
      rw [hev, map_add, map_smul, map_smul, botEvalFalse_single, botEvalFalse_single] at this
      simpa using this.symm
    have ht0 : c (botConstSimp 0 true) = 0 := by
      have := congrArg (singAug BotSet) hdecomp
      rw [haug, map_add, map_smul, map_smul, singAug_single, singAug_single, hf0] at this
      simp [smul_eq_mul] at this; linarith
    cases (σ (stdSimplex.vertex 0)).1.1.side
    · simp [hf0]
    · simp [ht0]
  · rintro ⟨d, rfl⟩
    exact botEvalFalse_bdry d

private lemma botSet_H_succ_zero (n : ℕ) (c : SingChain BotSet (n + 1))
    (hc : singBdry BotSet n c = 0) :
    ∃ d : SingChain BotSet (n + 2), singBdry BotSet (n + 1) d = c := by
  have hdecomp : ∀ (m : ℕ) (z : SingChain BotSet m),
      z = z (botConstSimp m false) • Finsupp.single (botConstSimp m false) 1 +
        z (botConstSimp m true) • Finsupp.single (botConstSimp m true) 1 := by
    intro m z
    ext τ
    rw [botSet_simplex_eq m τ]
    cases (τ (stdSimplex.vertex 0)).1.1.side <;>
      simp [(botConstSimp_injective m).eq_iff]
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    refine ⟨c (botConstSimp (n + 1) false) • Finsupp.single (botConstSimp (n + 2) false) 1 +
        c (botConstSimp (n + 1) true) • Finsupp.single (botConstSimp (n + 2) true) 1, ?_⟩
    rw [map_add, map_smul, map_smul, botSet_bdry_const, botSet_bdry_const]
    simp only [if_neg hn1]
    exact (hdecomp (n + 1) c).symm
  · refine ⟨0, ?_⟩
    rw [map_zero]
    have hbd := congrArg (singBdry BotSet n) (hdecomp (n + 1) c)
    rw [hc, map_add, map_smul, map_smul, botSet_bdry_const, botSet_bdry_const] at hbd
    simp only [if_neg hn] at hbd
    have hf0 : c (botConstSimp (n + 1) false) = 0 := by
      have := congrArg (fun z : SingChain BotSet n => z (botConstSimp n false)) hbd
      simpa [Finsupp.single_apply, (botConstSimp_injective n).eq_iff] using this.symm
    have ht0 : c (botConstSimp (n + 1) true) = 0 := by
      have := congrArg (fun z : SingChain BotSet n => z (botConstSimp n true)) hbd
      simpa [Finsupp.single_apply, (botConstSimp_injective n).eq_iff] using this.symm
    rw [hdecomp (n + 1) c, hf0, ht0, zero_smul, zero_smul, add_zero]

/-! #### `H_*(Alex4Set; ℚ)` -/

private def qAlex4 (x : SingChain Alex4Set 1) (hx : singBdry Alex4Set 0 x = 0) : ℚ :=
  botEvalFalse (Classical.choose (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 x hx))

private lemma qAlex4_eq_of_rep {x : SingChain Alex4Set 1} (hx : singBdry Alex4Set 0 x = 0)
    {c : SingChain BotSet 0} (hc : IsMVRep Va4 Vb4 0 x c) :
    qAlex4 x hx = botEvalFalse c := by
  have hch := Classical.choose_spec (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 x hx)
  obtain ⟨d, hd⟩ := mvRep_diff_mem_bdry isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 hch hc
    ⟨0, by rw [map_zero, sub_self]⟩
  have := botEvalFalse_bdry d
  rw [hd, map_sub] at this
  exact sub_eq_zero.mp this

private lemma qAlex4_add (x : SingChain Alex4Set 1) (hx : singBdry Alex4Set 0 x = 0)
    (y : SingChain Alex4Set 1) (hy : singBdry Alex4Set 0 y = 0) :
    qAlex4 (x + y) (by rw [map_add, hx, hy, add_zero]) = qAlex4 x hx + qAlex4 y hy := by
  have h1 := Classical.choose_spec (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 x hx)
  have h2 := Classical.choose_spec (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 y hy)
  obtain ⟨k1, k2, h12⟩ := mvRep_add h1 h2
  rw [qAlex4_eq_of_rep _ h12, map_add, singSdIter_zero_deg, singSdIter_zero_deg]
  rfl

private lemma qAlex4_smul (r : ℚ) (x : SingChain Alex4Set 1) (hx : singBdry Alex4Set 0 x = 0) :
    qAlex4 (r • x) (by rw [map_smul, hx, smul_zero]) = r * qAlex4 x hx := by
  have h1 := Classical.choose_spec (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 x hx)
  rw [qAlex4_eq_of_rep _ (mvRep_smul r h1), map_smul, smul_eq_mul]
  rfl

private lemma qAlex4_exact (x : SingChain Alex4Set 1) (hx : singBdry Alex4Set 0 x = 0) :
    qAlex4 x hx = 0 ↔ ∃ y : SingChain Alex4Set 2, singBdry Alex4Set 1 y = x := by
  have hch := Classical.choose_spec (mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 x hx)
  constructor
  · intro h0
    have hcb := (botSet_H0_exact _ (mvRep_aug_zero hch)).mp h0
    exact mvRep_exact Va4_exact_succ Vb4_exact_succ 0 hx hch hcb
  · rintro ⟨y, rfl⟩
    have h0rep : IsMVRep Va4 Vb4 0 0 0 := ⟨0, 0, 0, by simp, by simp, by simp⟩
    obtain ⟨d, hd⟩ := mvRep_diff_mem_bdry isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 0 hch h0rep
      ⟨y, by rw [sub_zero]⟩
    have hbd := botEvalFalse_bdry d
    rw [hd, sub_zero] at hbd
    exact hbd

private lemma qAlex4_surj :
    ∃ (z : SingChain Alex4Set 1) (hz : singBdry Alex4Set 0 z = 0), qAlex4 z hz = 1 := by
  let c : SingChain BotSet 0 :=
    Finsupp.single (botConstSimp 0 false) 1 - Finsupp.single (botConstSimp 0 true) 1
  have haug : singAug BotSet c = 0 := by simp [c]
  obtain ⟨a, ha⟩ := Va4_exact_zero (singMap (jLeft Va4 Vb4) 0 c) (by rw [singAug_singMap, haug])
  obtain ⟨b, hb⟩ := Vb4_exact_zero (- singMap (jRight Va4 Vb4) 0 c)
    (by rw [map_neg, singAug_singMap, haug, neg_zero])
  let z := singMap (inclSub Va4) 1 a + singMap (inclSub Vb4) 1 b
  have hz : singBdry Alex4Set 0 z = 0 := by
    rw [map_add, singBdry_singMap, singBdry_singMap, ha, hb, map_neg]
    have hcomp : singMap (inclSub Va4) 0 (singMap (jLeft Va4 Vb4) 0 c) =
        singMap (inclSub Vb4) 0 (singMap (jRight Va4 Vb4) 0 c) := by
      rw [singMap_comp, singMap_comp]; rfl
    rw [hcomp, add_neg_cancel]
  have hrep : IsMVRep Va4 Vb4 0 z c := ⟨0, a, b, rfl, ha.symm, by rw [hb, neg_neg]⟩
  refine ⟨z, hz, ?_⟩
  rw [qAlex4_eq_of_rep hz hrep]
  simp [c, map_sub, botEvalFalse_single]

private lemma alex4_H_ge2_zero (n : ℕ) (x : SingChain Alex4Set (n + 2))
    (hx : singBdry Alex4Set (n + 1) x = 0) :
    ∃ y : SingChain Alex4Set (n + 3), singBdry Alex4Set (n + 2) y = x := by
  obtain ⟨c, hc⟩ := mvRep_exists isOpen_Va4 isOpen_Vb4 Va4_union_Vb4 (n + 1) x hx
  have hcb := botSet_H_succ_zero n c (mvRep_cycle hc)
  exact mvRep_exact Va4_exact_succ Vb4_exact_succ (n + 1) hx hc hcb

/-! #### `H_*(Alex6; ℚ)`: `H_0 ≃ ℚ`, `H_1 = 0`, `H_2 ≃ ℚ`, `H_{≥3} = 0` -/

private lemma Ua_exact_succ (n : ℕ) (z : SingChain Ua (n + 1)) (hz : singBdry Ua n z = 0) :
    ∃ w, singBdry Ua (n + 1) w = z :=
  alexCone_exact_succ (S := Ua) ⟨alexTopA, Or.inl rfl⟩ (fun y => y.2) n z hz

private lemma Ub_exact_succ (n : ℕ) (z : SingChain Ub (n + 1)) (hz : singBdry Ub n z = 0) :
    ∃ w, singBdry Ub (n + 1) w = z :=
  alexCone_exact_succ (S := Ub) ⟨alexTopB, Or.inl rfl⟩ (fun y => y.2) n z hz

lemma alex6_H0_surj : ∃ c0 : SingChain Alex6 0, singAug Alex6 c0 = 1 :=
  ⟨Finsupp.single ⟨fun _ => alexP0, continuous_const⟩ 1, singAug_single _ _⟩

lemma alex6_H0_exact (x : SingChain Alex6 0) :
    singAug Alex6 x = 0 ↔ ∃ y : SingChain Alex6 1, singBdry Alex6 0 y = x := by
  have := alex6_pathConnected
  exact singAug_exact_of_pathConnected x

lemma alex6_H1_zero (x : SingChain Alex6 1) (hx : singBdry Alex6 0 x = 0) :
    ∃ y : SingChain Alex6 2, singBdry Alex6 1 y = x := by
  have := alex4_pathConnected
  obtain ⟨c,
    hc⟩ := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 0 x hx
  have hcb := (singAug_exact_of_pathConnected c).mp (mvRep_aug_zero hc)
  exact mvRep_exact Ua_exact_succ Ub_exact_succ 0 hx hc hcb

def qAlex6 (x : SingChain Alex6 2) (hx : singBdry Alex6 1 x = 0) : ℚ :=
  let h := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 x hx
  qAlex4 (Classical.choose h) (mvRep_cycle (Classical.choose_spec h))

private lemma qAlex6_eq_of_rep {x : SingChain Alex6 2} (hx : singBdry Alex6 1 x = 0)
    {c : SingChain Alex4Set 1} (hc : IsMVRep Ua Ub 1 x c) :
    qAlex6 x hx = qAlex4 c (mvRep_cycle hc) := by
  have hch := Classical.choose_spec
    (mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 x hx)
  obtain ⟨d, hd⟩ := mvRep_diff_mem_bdry (isOpen_downset alexTopA) (isOpen_downset alexTopB)
    Ua_union_Ub 1 hch hc ⟨0, by rw [map_zero, sub_self]⟩
  have h0 : qAlex4 (Classical.choose _ - c)
    (by rw [map_sub, mvRep_cycle hch, mvRep_cycle hc, sub_self]) = 0 :=
    (qAlex4_exact _ _).mpr ⟨d, hd⟩
  have hneg : qAlex4 (-c)
    (by rw [map_neg, mvRep_cycle hc, neg_zero]) = -qAlex4 c (mvRep_cycle hc) := by
    have := qAlex4_smul (-1) c (mvRep_cycle hc); simpa using this
  have hadd := qAlex4_add _ (mvRep_cycle hch) (-c) (by rw [map_neg, mvRep_cycle hc, neg_zero])
  have hsub : qAlex4 (Classical.choose _ - c)
      (by rw [map_sub, mvRep_cycle hch, mvRep_cycle hc, sub_self]) =
      qAlex4 _ (mvRep_cycle hch) - qAlex4 c (mvRep_cycle hc) := by
    simpa [sub_eq_add_neg, hneg] using hadd
  rw [hsub] at h0
  exact sub_eq_zero.mp h0

lemma qAlex6_add (x : SingChain Alex6 2) (hx : singBdry Alex6 1 x = 0)
    (y : SingChain Alex6 2) (hy : singBdry Alex6 1 y = 0) :
    qAlex6 (x + y) (by rw [map_add, hx, hy, add_zero]) = qAlex6 x hx + qAlex6 y hy := by
  let h1e := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 x hx
  let h2e := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 y hy
  let c1 := Classical.choose h1e
  let c2 := Classical.choose h2e
  have h1 : IsMVRep Ua Ub 1 x c1 := Classical.choose_spec h1e
  have h2 : IsMVRep Ua Ub 1 y c2 := Classical.choose_spec h2e
  obtain ⟨k1, k2, h12⟩ := mvRep_add h1 h2
  rw [qAlex6_eq_of_rep _ h12]
  have hc1 : singBdry Alex4Set 0 (singSdIter Alex4Set 1 k1 c1) = 0 := by
    rw [singBdry_singSdIter, mvRep_cycle h1, map_zero]
  have hc2 : singBdry Alex4Set 0 (singSdIter Alex4Set 1 k2 c2) = 0 := by
    rw [singBdry_singSdIter, mvRep_cycle h2, map_zero]
  rw [qAlex4_add _ hc1 _ hc2]
  have hsd : ∀ (k : ℕ) (c : SingChain Alex4Set 1) (hc : singBdry Alex4Set 0 c = 0),
      qAlex4 (singSdIter Alex4Set 1 k c)
        (by rw [singBdry_singSdIter, hc, map_zero]) = qAlex4 c hc := by
    intro k c hc
    have ht := singBdry_singTIter 0 k c
    rw [hc, map_zero, add_zero] at ht
    have h0 : qAlex4 (singSdIter Alex4Set 1 k c - c)
        (by rw [map_sub, singBdry_singSdIter, hc, map_zero, sub_self]) = 0 :=
      (qAlex4_exact _ _).mpr ⟨singTIter Alex4Set 1 k c, ht⟩
    have hneg : qAlex4 (-c) (by rw [map_neg, hc, neg_zero]) = -qAlex4 c hc := by
      have := qAlex4_smul (-1) c hc; simpa using this
    have hadd := qAlex4_add (singSdIter Alex4Set 1 k c)
      (by rw [singBdry_singSdIter, hc, map_zero]) (-c)
      (by rw [map_neg, hc, neg_zero])
    have hsub : qAlex4 (singSdIter Alex4Set 1 k c - c)
        (by rw [map_sub, singBdry_singSdIter, hc, map_zero, sub_self]) =
        qAlex4 (singSdIter Alex4Set 1 k c) (by rw [singBdry_singSdIter, hc, map_zero]) -
          qAlex4 c hc := by
      simpa [sub_eq_add_neg, hneg] using hadd
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  rw [hsd k1 c1 (mvRep_cycle h1), hsd k2 c2 (mvRep_cycle h2)]
  rfl

lemma qAlex6_smul (r : ℚ) (x : SingChain Alex6 2) (hx : singBdry Alex6 1 x = 0) :
    qAlex6 (r • x) (by rw [map_smul, hx, smul_zero]) = r * qAlex6 x hx := by
  let h1e := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 x hx
  let c1 := Classical.choose h1e
  have h1 : IsMVRep Ua Ub 1 x c1 := Classical.choose_spec h1e
  rw [qAlex6_eq_of_rep _ (mvRep_smul r h1), qAlex4_smul r c1 (mvRep_cycle h1)]
  rfl

lemma qAlex6_exact (x : SingChain Alex6 2) (hx : singBdry Alex6 1 x = 0) :
    qAlex6 x hx = 0 ↔ ∃ y : SingChain Alex6 3, singBdry Alex6 2 y = x := by
  have hch := Classical.choose_spec
    (mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB) Ua_union_Ub 1 x hx)
  constructor
  · intro h0
    have hcb := (qAlex4_exact _ (mvRep_cycle hch)).mp h0
    exact mvRep_exact Ua_exact_succ Ub_exact_succ 1 hx hch hcb
  · rintro ⟨y, rfl⟩
    have h0rep : IsMVRep Ua Ub 1 0 0 := ⟨0, 0, 0, by simp, by simp, by simp⟩
    obtain ⟨d, hd⟩ := mvRep_diff_mem_bdry (isOpen_downset alexTopA) (isOpen_downset alexTopB)
      Ua_union_Ub 1 hch h0rep ⟨y, by rw [sub_zero]⟩
    rw [sub_zero] at hd
    exact (qAlex4_exact _ (mvRep_cycle hch)).mpr ⟨d, hd⟩

lemma qAlex6_surj :
    ∃ (z : SingChain Alex6 2) (hz : singBdry Alex6 1 z = 0), qAlex6 z hz = 1 := by
  obtain ⟨c, hc, hqc⟩ := qAlex4_surj
  obtain ⟨a, ha⟩ := Ua_exact_succ 0 (singMap (jLeft Ua Ub) 1 c)
    (by rw [singBdry_singMap, hc, map_zero])
  obtain ⟨b, hb⟩ := Ub_exact_succ 0 (- singMap (jRight Ua Ub) 1 c)
    (by rw [map_neg, singBdry_singMap, hc, map_zero, neg_zero])
  let z := singMap (inclSub Ua) 2 a + singMap (inclSub Ub) 2 b
  have hz : singBdry Alex6 1 z = 0 := by
    rw [map_add, singBdry_singMap, singBdry_singMap, ha, hb, map_neg]
    have hcomp : singMap (inclSub Ua) 1 (singMap (jLeft Ua Ub) 1 c) =
        singMap (inclSub Ub) 1 (singMap (jRight Ua Ub) 1 c) := by
      rw [singMap_comp, singMap_comp]; rfl
    rw [hcomp, add_neg_cancel]
  have hrep : IsMVRep Ua Ub 1 z c := ⟨0, a, b, rfl, ha.symm, by rw [hb, neg_neg]⟩
  refine ⟨z, hz, ?_⟩
  rw [qAlex6_eq_of_rep hz hrep]
  exact hqc

lemma alex6_H_ge3_zero (n : ℕ) (x : SingChain Alex6 (n + 3))
    (hx : singBdry Alex6 (n + 2) x = 0) :
    ∃ y : SingChain Alex6 (n + 4), singBdry Alex6 (n + 3) y = x := by
  obtain ⟨c, hc⟩ := mvRep_exists (isOpen_downset alexTopA) (isOpen_downset alexTopB)
    Ua_union_Ub (n + 2) x hx
  have hcb := alex4_H_ge2_zero n c (mvRep_cycle hc)
  exact mvRep_exact Ua_exact_succ Ub_exact_succ (n + 2) hx hc hcb

end

end MO251620Alex

namespace MO251620Alg

noncomputable section

/-! ### Part 3: Purely algebraic Bar-complex + Horseshoe cup-product contradiction -/

/-- A `ℚ`-linear map between `ℚ`-vector spaces with `G`-actions that commutes with `G`. -/
structure GLinearMap (G M N : Type*) [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] where
  toLinearMap : M →ₗ[ℚ] N
  map_gsmul' : ∀ (g : G) (m : M), toLinearMap (g • m) = g • toLinearMap m

instance {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] :
    FunLike (GLinearMap G M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

instance {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] :
    LinearMapClass (GLinearMap G M N) ℚ M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
private lemma GLinearMap.coe_mk {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (L : M →ₗ[ℚ] N) (h : ∀ g m, L (g • m) = g • L m) (x : M) :
    (GLinearMap.mk L h : GLinearMap G M N) x = L x := rfl

@[simp]
private lemma GLinearMap.map_qsmul {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (f : GLinearMap G M N) (q : ℚ) (x : M) : f (q • x) = q • f x :=
  f.toLinearMap.map_smul q x

@[simp]
private lemma GLinearMap.map_gsmul {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (f : GLinearMap G M N) (g : G) (x : M) : f (g • x) = g • f x :=
  f.map_gsmul' g x

private def GLinearMap.comp {G M N P : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    [AddCommGroup P] [Module ℚ P] [DistribMulAction G P]
    (g : GLinearMap G N P) (f : GLinearMap G M N) : GLinearMap G M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_gsmul' a m := by
    change g (f (a • m)) = a • g (f m)
    rw [f.map_gsmul, g.map_gsmul]

@[simp]
private lemma GLinearMap.comp_apply {G M N P : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    [AddCommGroup P] [Module ℚ P] [DistribMulAction G P]
    (g : GLinearMap G N P) (f : GLinearMap G M N) (x : M) :
    (g.comp f) x = g (f x) := rfl

private def GLinearMap.id (G M : Type*) [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] : GLinearMap G M M where
  toLinearMap := LinearMap.id
  map_gsmul' _ _ := rfl

@[simp]
private lemma GLinearMap.id_apply {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] (x : M) :
    GLinearMap.id G M x = x := rfl

private def GLinearMap.sub {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (f g : GLinearMap G M N) : GLinearMap G M N where
  toLinearMap := f.toLinearMap - g.toLinearMap
  map_gsmul' a m := by
    change f (a • m) - g (a • m) = a • (f m - g m)
    rw [f.map_gsmul, g.map_gsmul, smul_sub]

@[simp]
private lemma GLinearMap.sub_apply {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (f g : GLinearMap G M N) (x : M) :
    (f.sub g) x = f x - g x := rfl

/-- A `G`-invariant `ℚ`-linear functional `M →ₗ[ℚ] ℚ` (avoids putting a `G`-action on `ℚ`). -/
structure GInvForm (G M : Type*) [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] where
  toLinearMap : M →ₗ[ℚ] ℚ
  map_gsmul' : ∀ (g : G) (m : M), toLinearMap (g • m) = toLinearMap m

instance {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] :
    FunLike (GInvForm G M) M ℚ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

instance {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] :
    LinearMapClass (GInvForm G M) ℚ M ℚ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp]
private lemma GInvForm.coe_mk {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (L : M →ₗ[ℚ] ℚ) (h : ∀ g m, L (g • m) = L m) (x : M) :
    (GInvForm.mk L h : GInvForm G M) x = L x := rfl

@[simp]
private lemma GInvForm.map_qsmul {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (f : GInvForm G M) (q : ℚ) (x : M) : f (q • x) = q * f x :=
  f.toLinearMap.map_smul q x

@[simp]
private lemma GInvForm.map_gsmul {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (f : GInvForm G M) (g : G) (x : M) : f (g • x) = f x :=
  f.map_gsmul' g x

private def GInvForm.comp {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (α : GInvForm G N) (f : GLinearMap G M N) : GInvForm G M where
  toLinearMap := α.toLinearMap.comp f.toLinearMap
  map_gsmul' g m := by
    change α (f (g • m)) = α (f m)
    rw [f.map_gsmul, α.map_gsmul]

@[simp]
private lemma GInvForm.comp_apply {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N]
    (α : GInvForm G N) (f : GLinearMap G M N) (x : M) :
    (α.comp f) x = α (f x) := rfl

private def GInvForm.sub {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (α β : GInvForm G M) : GInvForm G M where
  toLinearMap := α.toLinearMap - β.toLinearMap
  map_gsmul' g m := by
    change α (g • m) - β (g • m) = α m - β m
    rw [α.map_gsmul, β.map_gsmul]

@[simp]
private lemma GInvForm.sub_apply {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (α β : GInvForm G M) (x : M) :
    (α.sub β) x = α x - β x := rfl

private def GInvForm.qsmul {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (q : ℚ) (α : GInvForm G M) : GInvForm G M where
  toLinearMap := q • α.toLinearMap
  map_gsmul' g m := by
    change q • α (g • m) = q • α m
    rw [α.map_gsmul]

@[simp]
private lemma GInvForm.qsmul_apply {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M]
    (q : ℚ) (α : GInvForm G M) (x : M) :
    (GInvForm.qsmul q α) x = q * α x := rfl

/-- Free left `ℚ[G]`-module on an index type `I`. -/
private abbrev FreeGMod (G I : Type*) := (I × G) →₀ ℚ

private instance {G I : Type*} [Group G] : DistribMulAction G (FreeGMod G I) where
  smul g x := Finsupp.mapDomain (fun p : I × G => (p.1, g * p.2)) x
  one_smul x := by
    change Finsupp.mapDomain (fun p : I × G => (p.1, 1 * p.2)) x = x
    have h : (fun p : I × G => (p.1, (1 : G) * p.2)) = id := by funext ⟨i, k⟩; simp
    rw [h, Finsupp.mapDomain_id]
  mul_smul g h x := by
    change Finsupp.mapDomain (fun p : I × G => (p.1, g * h * p.2)) x =
      Finsupp.mapDomain (fun p : I × G => (p.1, g * p.2))
        (Finsupp.mapDomain (fun p : I × G => (p.1, h * p.2)) x)
    rw [← Finsupp.mapDomain_comp]
    congr 1; funext ⟨i, k⟩; simp [mul_assoc]
  smul_zero _ := Finsupp.mapDomain_zero
  smul_add _ _ _ := Finsupp.mapDomain_add

private instance {G I : Type*} [Group G] : SMulCommClass G ℚ (FreeGMod G I) where
  smul_comm g q x := by
    change Finsupp.mapDomain _ (q • x) = q • Finsupp.mapDomain _ x
    exact Finsupp.mapDomain_smul q x

private lemma FreeGMod.gsmul_single {G I : Type*} [Group G] (g : G) (i : I) (h : G) (q : ℚ) :
    g • (Finsupp.single (i, h) q : FreeGMod G I) = Finsupp.single (i, g * h) q :=
  Finsupp.mapDomain_single

private def freeLift {G I N : Type*} [Group G]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (φ : I → N) : GLinearMap G (FreeGMod G I) N where
  toLinearMap := Finsupp.lsum ℚ fun p : I × G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (p.2 • φ p.1)
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    | single p q =>
      rcases p with ⟨i, h⟩
      rw [FreeGMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, mul_smul]
      rw [smul_comm]

@[simp]
private lemma freeLift_single {G I N : Type*} [Group G]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (φ : I → N) (i : I) (h : G) (q : ℚ) :
    freeLift φ (Finsupp.single (i, h) q) = q • (h • φ i) := by
  simp [freeLift, Finsupp.lsum_single]

private lemma exists_freeLift_along {G I M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] [SMulCommClass G ℚ M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (f : GLinearMap G (FreeGMod G I) N) (p : GLinearMap G M N)
    (h : ∀ i : I, ∃ m : M, p m = f (Finsupp.single (i, 1) 1)) :
    ∃ g : GLinearMap G (FreeGMod G I) M, ∀ x, p (g x) = f x := by
  let φ : I → M := fun i => Classical.choose (h i)
  refine ⟨freeLift φ, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single r q =>
    rcases r with ⟨i, k⟩
    rw [freeLift_single, GLinearMap.map_qsmul, GLinearMap.map_gsmul,
      Classical.choose_spec (h i)]
    have hsk : (Finsupp.single (i, k) q : FreeGMod G I) =
        q • (k • Finsupp.single (i, 1) 1) := by
      rw [FreeGMod.gsmul_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hsk]
    rw [GLinearMap.map_qsmul, GLinearMap.map_gsmul]

private lemma exists_freeLift_form {G I M : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] [SMulCommClass G ℚ M]
    (f : GInvForm G (FreeGMod G I)) (p : GInvForm G M)
    (h : ∀ i : I, ∃ m : M, p m = f (Finsupp.single (i, 1) 1)) :
    ∃ g : GLinearMap G (FreeGMod G I) M, ∀ x, p (g x) = f x := by
  let φ : I → M := fun i => Classical.choose (h i)
  refine ⟨freeLift φ, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single r q =>
    rcases r with ⟨i, k⟩
    rw [freeLift_single, GInvForm.map_qsmul, GInvForm.map_gsmul,
      Classical.choose_spec (h i)]
    have hsk : (Finsupp.single (i, k) q : FreeGMod G I) =
        q • (k • Finsupp.single (i, 1) 1) := by
      rw [FreeGMod.gsmul_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hsk]
    rw [GInvForm.map_qsmul, GInvForm.map_gsmul]

/-! #### Homogeneous Bar Complex `B_n(G)` -/

private abbrev BarMod (G : Type*) (n : ℕ) := (Fin (n + 1) → G) →₀ ℚ

private instance {G : Type*} [Group G] (n : ℕ) : DistribMulAction G (BarMod G n) where
  smul g x := Finsupp.mapDomain (fun v : Fin (n + 1) → G => fun i => g * v i) x
  one_smul x := by
    change Finsupp.mapDomain (fun v i => (1 : G) * v i) x = x
    have h : (fun (v : Fin (n + 1) → G) i => (1 : G) * v i) = id := by funext v i; simp
    rw [h, Finsupp.mapDomain_id]
  mul_smul g h x := by
    change Finsupp.mapDomain (fun v i => g * h * v i) x =
      Finsupp.mapDomain (fun v i => g * v i) (Finsupp.mapDomain (fun v i => h * v i) x)
    rw [← Finsupp.mapDomain_comp]
    congr 1; funext v i; simp [mul_assoc]
  smul_zero _ := Finsupp.mapDomain_zero
  smul_add _ _ _ := Finsupp.mapDomain_add

private instance {G : Type*} [Group G] (n : ℕ) : SMulCommClass G ℚ (BarMod G n) where
  smul_comm g q x := by
    change Finsupp.mapDomain _ (q • x) = q • Finsupp.mapDomain _ x
    exact Finsupp.mapDomain_smul q x

private lemma BarMod.gsmul_single {G : Type*} [Group G] {n : ℕ}
    (g : G) (v : Fin (n + 1) → G) (q : ℚ) :
    g • (Finsupp.single v q : BarMod G n) = Finsupp.single (fun i => g * v i) q :=
  Finsupp.mapDomain_single

private def barLift {G N : Type*} [Group G] {n : ℕ}
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (φ : (Fin n → G) → N) : GLinearMap G (BarMod G n) N where
  toLinearMap := Finsupp.lsum ℚ fun v : Fin (n + 1) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (v 0 • φ (fun j => (v 0)⁻¹ * v j.succ))
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    | single v q =>
      rw [BarMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [mul_smul, smul_comm]

private lemma barLift_single {G N : Type*} [Group G] {n : ℕ}
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (φ : (Fin n → G) → N) (v : Fin (n + 1) → G) (q : ℚ) :
    barLift φ (Finsupp.single v q) = q • (v 0 • φ (fun j => (v 0)⁻¹ * v j.succ)) := by
  simp [barLift, Finsupp.lsum_single]

private lemma exists_barLift_along {G M N : Type*} [Group G] {n : ℕ}
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] [SMulCommClass G ℚ M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (f : GLinearMap G (BarMod G n) N) (p : GLinearMap G M N)
    (h : ∀ w : Fin n → G, ∃ m : M, p m = f (Finsupp.single (Fin.cons 1 w) 1)) :
    ∃ g : GLinearMap G (BarMod G n) M, ∀ x, p (g x) = f x := by
  let φ : (Fin n → G) → M := fun w => Classical.choose (h w)
  refine ⟨barLift φ, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [barLift_single, GLinearMap.map_qsmul, GLinearMap.map_gsmul,
      Classical.choose_spec (h (fun j => (v 0)⁻¹ * v j.succ))]
    have hv : (Finsupp.single v q : BarMod G n) =
        q • (v 0 • Finsupp.single (Fin.cons 1 (fun j => (v 0)⁻¹ * v j.succ)) 1) := by
      rw [BarMod.gsmul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    conv_rhs => rw [hv]
    rw [GLinearMap.map_qsmul, GLinearMap.map_gsmul]

private def barAug (G : Type*) [Group G] : GInvForm G (BarMod G 0) where
  toLinearMap := Finsupp.lsum ℚ fun _ => LinearMap.id
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, ihx, ihy]
    | single v q =>
      rw [BarMod.gsmul_single]
      simp [Finsupp.lsum_single]

@[simp]
private lemma barAug_single {G : Type*} [Group G] (v : Fin 1 → G) (q : ℚ) :
    barAug G (Finsupp.single v q) = q := by
  simp [barAug, Finsupp.lsum_single]

private def barBdry (G : Type*) [Group G] (n : ℕ) :
    GLinearMap G (BarMod G (n + 1)) (BarMod G n) where
  toLinearMap := Finsupp.lsum ℚ fun v : Fin (n + 2) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      (∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1)
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    | single v q =>
      rw [BarMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
      rw [smul_comm g q]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, BarMod.gsmul_single]
      rfl

private lemma barBdry_single {G : Type*} [Group G] (n : ℕ)
    (v : Fin (n + 2) → G) (q : ℚ) :
    barBdry G n (Finsupp.single v q) =
      q • ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1 := by
  simp only [barBdry, GLinearMap.coe_mk, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply]

private lemma barAug_barBdry {G : Type*} [Group G] (x : BarMod G 1) :
    barAug G (barBdry G 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single v q =>
    rw [barBdry_single, GInvForm.map_qsmul, Fin.sum_univ_two]
    simp

private lemma succAbove_comp_succAbove_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (h : i.castSucc < j) :
    j.succAbove ∘ i.succAbove =
      i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt h)).succAbove := by
  funext k
  ext
  have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) h
  have hi : i.val < j.val := h
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma barBdry_barBdry {G : Type*} [Group G] (n : ℕ) (x : BarMod G (n + 2)) :
    barBdry G n (barBdry G (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single v q =>
    rw [barBdry_single, GLinearMap.map_qsmul]
    suffices h : barBdry G n
        (∑ i : Fin (n + 3), (-1 : ℚ) ^ i.val • Finsupp.single (v ∘ i.succAbove) 1) = 0 by
      rw [h, smul_zero]
    rw [map_sum]
    simp only [GLinearMap.map_qsmul, barBdry_single, Finset.smul_sum, smul_smul, one_mul]
    rw [← Finset.sum_product']
    let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
    let S_lt := S.filter fun p => p.2.castSucc < p.1
    let S_ge := S.filter fun p => ¬ (p.2.castSucc < p.1)
    have hprod : Finset.univ ×ˢ Finset.univ = S := Finset.univ_product_univ
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.castSucc < p.1)]
    have hbij : ∑ p ∈ S_lt, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℚ) =
        - ∑ p ∈ S_ge, ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
          Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt
        (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hlt'
        have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
        have h2 : p.1.val - 1 < p.2.val := by simpa [Fin.lt_def, h1] using hlt'
        have h3 : p.2.val < p.1.val := hlt
        omega
      · intro p1 hp1 p2 hp2 heq
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        refine Prod.ext ?_ ?_
        · have := congrArg Fin.succ hsnd
          simpa [Fin.succ_pred] using this
        · exact Fin.castSucc_injective _ hfst
      · intro r hr
        have hge : r.1 ≤ r.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hr).2
        refine ⟨(r.2.succ, r.1.castPred (by
          intro hlast
          have h1 : r.1.val = n + 2 := by simpa [Fin.ext_iff] using hlast
          have h2 : r.2.val < n + 2 := r.2.isLt
          have h3 : r.1.val ≤ r.2.val := hge
          omega)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.castSucc_castPred]
          exact lt_of_le_of_lt hge Fin.castSucc_lt_succ
        · refine Prod.ext ?_ ?_ <;> simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hcomp : (v ∘ p.1.succAbove) ∘ p.2.succAbove =
            (v ∘ p.2.castSucc.succAbove) ∘ (p.1.pred (Fin.ne_zero_of_lt hlt)).succAbove := by
          rw [Function.comp_assoc, Function.comp_assoc, succAbove_comp_succAbove_of_lt _ _ hlt]
        rw [hcomp, ← neg_smul]
        congr 1
        have hpred : (p.1.pred (Fin.ne_zero_of_lt hlt)).val + 1 = p.1.val := by
          rw [Fin.val_pred]; have : 0 < p.1.val := lt_of_le_of_lt (Nat.zero_le _) hlt; omega
        rw [← hpred, pow_succ]
        simp [Fin.val_castSucc]
        ring
    rw [hbij, neg_add_cancel]

/-- Contracting homotopy `s_n : B_n →ₗ[ℚ] B_{n+1}` (`v ↦ (1, v)`). -/
private def barContr (G : Type*) [Group G] (n : ℕ) : BarMod G n →ₗ[ℚ] BarMod G (n + 1) :=
  Finsupp.lsum ℚ fun v : Fin (n + 1) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (Finsupp.single (Fin.cons 1 v) 1)

private lemma barContr_single {G : Type*} [Group G] (n : ℕ) (v : Fin (n + 1) → G) (q : ℚ) :
    barContr G n (Finsupp.single v q) = Finsupp.single (Fin.cons 1 v) q := by
  simp [barContr, Finsupp.lsum_single]

private lemma barBdry_barContr_zero {G : Type*} [Group G] (x : BarMod G 0) :
    barBdry G 0 (barContr G 0 x) = x - (barAug G x) • Finsupp.single (fun _ => 1) 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, add_smul, ihx, ihy]; abel
  | single v q =>
    rw [barContr_single, barBdry_single, barAug_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      smul_add, smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h0 : Fin.cons (1 : G) v ∘ Fin.succAbove (0 : Fin 2) = v := by
      funext i; fin_cases i; rfl
    have h1 : Fin.cons (1 : G) v ∘ Fin.succAbove (1 : Fin 2) = fun _ => 1 := by
      funext i; fin_cases i; rfl
    rw [h0, h1]
    abel

private lemma barBdry_barContr_succ {G : Type*} [Group G] (n : ℕ) (x : BarMod G (n + 1)) :
    barBdry G (n + 1) (barContr G (n + 1) x) + barContr G n (barBdry G n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ihx, ihy]
  | single v q =>
    rw [barContr_single, barBdry_single, barBdry_single, LinearMap.map_smul, map_sum,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      barContr_single, smul_add, Finset.smul_sum,
      smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h0 : Fin.cons (1 : G) v ∘ Fin.succAbove (0 : Fin (n + 3)) = v := by
      funext i; simp [Fin.succAbove_zero]
    have hsucc : ∀ j : Fin (n + 2),
        Fin.cons (1 : G) v ∘ Fin.succAbove j.succ = Fin.cons 1 (v ∘ j.succAbove) := by
      intro j; funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k; simp [Fin.succ_succAbove_succ]
    rw [h0]
    simp_rw [hsucc]
    simp [Finset.sum_neg_distrib]

private lemma bar_exact_zero {G : Type*} [Group G] {x : BarMod G 0} (hx : barAug G x = 0) :
    ∃ y : BarMod G 1, barBdry G 0 y = x :=
  ⟨barContr G 0 x, by rw [barBdry_barContr_zero, hx, zero_smul, sub_zero]⟩

private lemma bar_exact_succ {G : Type*} [Group G] {n : ℕ} {x : BarMod G (n + 1)}
    (hx : barBdry G n x = 0) :
    ∃ y : BarMod G (n + 2), barBdry G (n + 1) y = x :=
  ⟨barContr G (n + 1) x, by
    have := barBdry_barContr_succ n x
    rw [hx, map_zero, add_zero] at this
    exact this⟩

/-! #### Cup product and Reversal map `τ` on `B_•(G)` -/

private abbrev BarCochain (G : Type*) [Group G] (n : ℕ) :=
  GInvForm G (BarMod G n)

private def cupProd {G : Type*} [Group G] {p q : ℕ}
    (α : BarCochain G p) (β : BarCochain G q) : BarCochain G (p + q) where
  toLinearMap := Finsupp.lsum ℚ fun v : Fin (p + q + 1) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      (α (Finsupp.single (fun i : Fin (p + 1) => v ⟨i.val, by omega⟩) 1) *
       β (Finsupp.single (fun j : Fin (q + 1) => v ⟨p + j.val, by omega⟩) 1))
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, ihx, ihy]
    | single v c =>
      rw [BarMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
      congr 1
      have ha := α.map_gsmul g (Finsupp.single (fun i : Fin (p + 1) => v ⟨i.val, by omega⟩) 1)
      have hb := β.map_gsmul g (Finsupp.single (fun j : Fin (q + 1) => v ⟨p + j.val, by omega⟩) 1)
      rw [BarMod.gsmul_single] at ha hb
      rw [ha, hb]

private lemma cupProd_single {G : Type*} [Group G] {p q : ℕ}
    (α : BarCochain G p) (β : BarCochain G q) (v : Fin (p + q + 1) → G) :
    cupProd α β (Finsupp.single v 1) =
      α (Finsupp.single (fun i : Fin (p + 1) => v ⟨i.val, by omega⟩) 1) *
      β (Finsupp.single (fun j : Fin (q + 1) => v ⟨p + j.val, by omega⟩) 1) := by
  simp [cupProd, Finsupp.lsum_single]

private def barRev (G : Type*) [Group G] (n : ℕ) : GLinearMap G (BarMod G n) (BarMod G n) where
  toLinearMap := Finsupp.lsum ℚ fun v : Fin (n + 1) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      ((-1 : ℚ) ^ (n * (n + 1) / 2) • Finsupp.single (v ∘ Fin.rev) 1)
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    | single v c =>
      rw [BarMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
        smul_comm g, BarMod.gsmul_single]
      rfl

private lemma barRev_single {G : Type*} [Group G] (n : ℕ) (v : Fin (n + 1) → G) (q : ℚ) :
    barRev G n (Finsupp.single v q) =
      (q * (-1 : ℚ) ^ (n * (n + 1) / 2)) • Finsupp.single (v ∘ Fin.rev) 1 := by
  simp only [barRev, GLinearMap.coe_mk, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, mul_smul]

private lemma barAug_barRev {G : Type*} [Group G] (x : BarMod G 0) :
    barAug G (barRev G 0 x) = barAug G x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [barRev_single, GInvForm.map_qsmul, barAug_single, barAug_single]
    simp

private lemma barBdry_barRev {G : Type*} [Group G] (n : ℕ) (x : BarMod G (n + 1)) :
    barBdry G n (barRev G (n + 1) x) = barRev G n (barBdry G n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [barRev_single, GLinearMap.map_qsmul, barBdry_single, barBdry_single,
      GLinearMap.map_qsmul, map_sum, one_smul, Finset.smul_sum, Finset.smul_sum]
    simp_rw [GLinearMap.map_qsmul, barRev_single, one_mul, smul_smul]
    refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j _ => ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩) fun i _ => ?_
    have hcomp : (v ∘ Fin.rev) ∘ i.succAbove = (v ∘ i.rev.succAbove) ∘ Fin.rev := by
      funext k
      simp only [Function.comp_apply, Fin.rev_succAbove]
    rw [hcomp]
    congr 1
    have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
    have hrev_val : i.rev.val + i.val = n + 1 := by
      rw [Fin.val_rev]; omega
    rw [htri, pow_add, show (-1 : ℚ) ^ (n + 1) = (-1 : ℚ) ^ i.rev.val * (-1 : ℚ) ^ i.val by
      rw [← pow_add, hrev_val]]
    have hsq : (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ i.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      q * ((-1 : ℚ) ^ (n * (n + 1) / 2) * ((-1) ^ i.rev.val * (-1) ^ i.val)) * (-1) ^ i.val
        = q * (-1) ^ (n * (n + 1) / 2) * (-1) ^ i.rev.val * ((-1) ^ i.val * (-1) ^ i.val) := by ring
      _ = q * (-1) ^ (n * (n + 1) / 2) * (-1) ^ i.rev.val * 1 := by rw [hsq]
      _ = q * ((-1) ^ i.rev.val * (-1) ^ (n * (n + 1) / 2)) := by ring

private lemma barRev_homotopic_id_6 {G : Type*} [Group G] :
    ∃ (h2 : GLinearMap G (BarMod G 2) (BarMod G 3))
      (h3 : GLinearMap G (BarMod G 3) (BarMod G 4))
      (h5 : GLinearMap G (BarMod G 5) (BarMod G 6))
      (h6 : GLinearMap G (BarMod G 6) (BarMod G 7)),
      (∀ x, barBdry G 3 (h3 x) + h2 (barBdry G 2 x) = barRev G 3 x - x) ∧
      (∀ x, barBdry G 6 (h6 x) + h5 (barBdry G 5 x) = barRev G 6 x - x) := by
  obtain ⟨h0, hh0⟩ := exists_barLift_along
    (GLinearMap.sub (barRev G 0) (GLinearMap.id G _)) (barBdry G 0) fun w =>
    bar_exact_zero (by
      rw [GLinearMap.sub_apply, GLinearMap.id_apply, map_sub, barAug_barRev, sub_self])
  have mkNext : ∀ (n : ℕ) (hn : GLinearMap G (BarMod G n) (BarMod G (n + 1))),
      (∀ x, barBdry G n (hn (barBdry G n x)) = barBdry G n (barRev G (n + 1) x - x)) →
      ∃ hn1 : GLinearMap G (BarMod G (n + 1)) (BarMod G (n + 2)),
        (∀ x, barBdry G (n + 1) (hn1 x) + hn (barBdry G n x) = barRev G (n + 1) x - x) ∧
        (∀ x, barBdry G (n + 1) (hn1 (barBdry G (n + 1) x)) =
          barBdry G (n + 1) (barRev G (n + 2) x - x)) := by
    intro n hn hhn
    obtain ⟨hn1, hhn1⟩ := exists_barLift_along
      (GLinearMap.sub (GLinearMap.sub (barRev G (n + 1)) (GLinearMap.id G _))
        (hn.comp (barBdry G n)))
      (barBdry G (n + 1)) fun w =>
      bar_exact_succ (by
        simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub]
        rw [hhn, map_sub, sub_self])
    have hmain : ∀ x, barBdry G (n + 1) (hn1 x) + hn (barBdry G n x) = barRev G (n + 1) x - x := by
      intro x
      have := hhn1 x
      change barBdry G (n + 1) (hn1 x) = (barRev G (n + 1) x - x) - hn (barBdry G n x) at this
      rw [this]; abel
    refine ⟨hn1, hmain, fun x => ?_⟩
    have h1 := hmain (barBdry G (n + 1) x)
    rw [barBdry_barBdry, map_zero, add_zero] at h1
    rw [h1, map_sub, barBdry_barRev]
  have hh0' : ∀ x, barBdry G 0 (h0 (barBdry G 0 x)) = barBdry G 0 (barRev G 1 x - x) := by
    intro x; rw [hh0, GLinearMap.sub_apply, GLinearMap.id_apply, map_sub, barBdry_barRev]
  obtain ⟨h1, _, hh1'⟩ := mkNext 0 h0 hh0'
  obtain ⟨h2, _, hh2'⟩ := mkNext 1 h1 hh1'
  obtain ⟨h3, hh3, hh3'⟩ := mkNext 2 h2 hh2'
  obtain ⟨h4, _, hh4'⟩ := mkNext 3 h3 hh3'
  obtain ⟨h5, _, hh5'⟩ := mkNext 4 h4 hh4'
  obtain ⟨h6, hh6, _⟩ := mkNext 5 h5 hh5'
  exact ⟨h2, h3, h5, h6, hh3, hh6⟩

private lemma barBdry_3_eval {G : Type*} [Group G] (ξ : BarCochain G 3) (a0 a1 a2 a3 a4 : G) :
    ξ (barBdry G 3 (Finsupp.single ![a0, a1, a2, a3, a4] 1)) =
      ξ (Finsupp.single ![a1, a2, a3, a4] 1) -
      ξ (Finsupp.single ![a0, a2, a3, a4] 1) +
      ξ (Finsupp.single ![a0, a1, a3, a4] 1) -
      ξ (Finsupp.single ![a0, a1, a2, a4] 1) +
      ξ (Finsupp.single ![a0, a1, a2, a3] 1) := by
  rw [barBdry_single, one_smul, map_sum, Fin.sum_univ_five]
  simp only [GInvForm.map_qsmul]
  have e0 : ![a0, a1, a2, a3, a4] ∘ Fin.succAbove (0 : Fin 5) = ![a1, a2, a3, a4] := by
    funext i; fin_cases i <;> rfl
  have e1 : ![a0, a1, a2, a3, a4] ∘ Fin.succAbove (1 : Fin 5) = ![a0, a2, a3, a4] := by
    funext i; fin_cases i <;> rfl
  have e2 : ![a0, a1, a2, a3, a4] ∘ Fin.succAbove (2 : Fin 5) = ![a0, a1, a3, a4] := by
    funext i; fin_cases i <;> rfl
  have e3 : ![a0, a1, a2, a3, a4] ∘ Fin.succAbove (3 : Fin 5) = ![a0, a1, a2, a4] := by
    funext i; fin_cases i <;> rfl
  have e4 : ![a0, a1, a2, a3, a4] ∘ Fin.succAbove (4 : Fin 5) = ![a0, a1, a2, a3] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3, e4]; norm_num; ring

private lemma barBdry_2_eval {G : Type*} [Group G] (α : BarCochain G 2) (a0 a1 a2 a3 : G) :
    α (barBdry G 2 (Finsupp.single ![a0, a1, a2, a3] 1)) =
      α (Finsupp.single ![a1, a2, a3] 1) -
      α (Finsupp.single ![a0, a2, a3] 1) +
      α (Finsupp.single ![a0, a1, a3] 1) -
      α (Finsupp.single ![a0, a1, a2] 1) := by
  rw [barBdry_single, one_smul, map_sum, Fin.sum_univ_four]
  simp only [GInvForm.map_qsmul]
  have e0 : ![a0, a1, a2, a3] ∘ Fin.succAbove (0 : Fin 4) = ![a1, a2, a3] := by
    funext i; fin_cases i <;> rfl
  have e1 : ![a0, a1, a2, a3] ∘ Fin.succAbove (1 : Fin 4) = ![a0, a2, a3] := by
    funext i; fin_cases i <;> rfl
  have e2 : ![a0, a1, a2, a3] ∘ Fin.succAbove (2 : Fin 4) = ![a0, a1, a3] := by
    funext i; fin_cases i <;> rfl
  have e3 : ![a0, a1, a2, a3] ∘ Fin.succAbove (3 : Fin 4) = ![a0, a1, a2] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3]; norm_num; ring

private lemma cupProd_3_3_cocycle {G : Type*} [Group G] (ξ : BarCochain G 3)
    (hξ : ∀ x, ξ (barBdry G 3 x) = 0) (x : BarMod G 7) :
    cupProd ξ ξ (barBdry G 6 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GLinearMap.map_qsmul, GInvForm.map_qsmul]
    suffices h : cupProd ξ ξ (barBdry G 6 (Finsupp.single v 1)) = 0 by rw [h, mul_zero]
    rw [barBdry_single, one_smul, map_sum, Fin.sum_univ_eight]
    simp only [GInvForm.map_qsmul, cupProd_single]
    have hhead : ξ (barBdry G 3 (Finsupp.single ![v 0, v 1, v 2, v 3, v 4] 1)) = 0 := hξ _
    have htail : ξ (barBdry G 3 (Finsupp.single ![v 3, v 4, v 5, v 6, v 7] 1)) = 0 := hξ _
    rw [barBdry_3_eval] at hhead htail
    have c : ∀ (i : Fin 8) (a0 a1 a2 a3 b0 b1 b2 b3 : G),
        (∀ k : Fin 4, (v ∘ i.succAbove) ⟨k.val, by omega⟩ = ![a0, a1, a2, a3] k) →
        (∀ k : Fin 4, (v ∘ i.succAbove) ⟨3 + k.val, by omega⟩ = ![b0, b1, b2, b3] k) →
        ξ (Finsupp.single (fun k : Fin 4 => (v ∘ i.succAbove) ⟨k.val, by omega⟩) 1) *
          ξ (Finsupp.single (fun k : Fin 4 => (v ∘ i.succAbove) ⟨3 + k.val, by omega⟩) 1) =
        ξ (Finsupp.single ![a0, a1, a2, a3] 1) * ξ (Finsupp.single ![b0, b1, b2, b3] 1) := by
      intro i a0 a1 a2 a3 b0 b1 b2 b3 h1 h2
      rw [funext h1, funext h2]
    rw [c 0 (v 1) (v 2) (v 3) (v 4) (v 4) (v 5) (v 6) (v 7)
      (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 1 (v 0) (v 2) (v 3) (v 4) (v 4) (v 5) (v 6) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 2 (v 0) (v 1) (v 3) (v 4) (v 4) (v 5) (v 6) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 3 (v 0) (v 1) (v 2) (v 4) (v 4) (v 5) (v 6) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 4 (v 0) (v 1) (v 2) (v 3) (v 3) (v 5) (v 6) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 5 (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (v 6) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 6 (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (v 5) (v 7)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 7 (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)]
    norm_num
    linear_combination
      ξ (Finsupp.single ![v 4, v 5, v 6, v 7] 1) * hhead -
        ξ (Finsupp.single ![v 0, v 1, v 2, v 3] 1) * htail

private lemma cupProd_cobdry_left {G : Type*} [Group G]
    (α : BarCochain G 2) (β : BarCochain G 3) (hβ : ∀ x, β (barBdry G 3 x) = 0)
    (x : BarMod G 6) :
    cupProd (α.comp (barBdry G 2)) β x = cupProd α β (barBdry G 5 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GInvForm.map_qsmul, GLinearMap.map_qsmul, GInvForm.map_qsmul]
    congr 1
    rw [cupProd_single, GInvForm.comp_apply]
    have hL1 : (fun i : Fin 4 => v ⟨i.val, by omega⟩) = ![v 0, v 1, v 2, v 3] := by
      funext k; fin_cases k <;> rfl
    have hL2 : (fun j : Fin 4 => v ⟨2 + 1 + j.val, by omega⟩) = ![v 3, v 4, v 5, v 6] := by
      funext k; fin_cases k <;> rfl
    rw [hL1, hL2, barBdry_2_eval, barBdry_single, one_smul, map_sum, Fin.sum_univ_seven]
    simp only [GInvForm.map_qsmul, cupProd_single]
    have htail : β (barBdry G 3 (Finsupp.single ![v 2, v 3, v 4, v 5, v 6] 1)) = 0 := hβ _
    rw [barBdry_3_eval] at htail
    have c : ∀ (i : Fin 7) (a0 a1 a2 b0 b1 b2 b3 : G),
        (∀ k : Fin 3, (v ∘ i.succAbove) ⟨k.val, by omega⟩ = ![a0, a1, a2] k) →
        (∀ k : Fin 4, (v ∘ i.succAbove) ⟨2 + k.val, by omega⟩ = ![b0, b1, b2, b3] k) →
        α (Finsupp.single (fun k : Fin 3 => (v ∘ i.succAbove) ⟨k.val, by omega⟩) 1) *
          β (Finsupp.single (fun k : Fin 4 => (v ∘ i.succAbove) ⟨2 + k.val, by omega⟩) 1) =
        α (Finsupp.single ![a0, a1, a2] 1) * β (Finsupp.single ![b0, b1, b2, b3] 1) := by
      intro i a0 a1 a2 b0 b1 b2 b3 h1 h2
      rw [funext h1, funext h2]
    rw [c 0 (v 1) (v 2) (v 3) (v 3) (v 4) (v 5) (v 6)
      (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 1 (v 0) (v 2) (v 3) (v 3) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 2 (v 0) (v 1) (v 3) (v 3) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 3 (v 0) (v 1) (v 2) (v 2) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 4 (v 0) (v 1) (v 2) (v 2) (v 3) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 5 (v 0) (v 1) (v 2) (v 2) (v 3) (v 4) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 6 (v 0) (v 1) (v 2) (v 2) (v 3) (v 4) (v 5)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)]
    norm_num
    linear_combination
      -α (Finsupp.single ![v 0, v 1, v 2] 1) * htail

private lemma cupProd_cobdry_right {G : Type*} [Group G]
    (α : BarCochain G 3) (β : BarCochain G 2) (hα : ∀ x, α (barBdry G 3 x) = 0)
    (x : BarMod G 6) :
    cupProd α (β.comp (barBdry G 2)) x = - cupProd α β (barBdry G 5 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, neg_add, ihx, ihy]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GInvForm.map_qsmul, GLinearMap.map_qsmul, GInvForm.map_qsmul, ← mul_neg]
    congr 1
    rw [cupProd_single, GInvForm.comp_apply]
    have hL1 : (fun i : Fin 4 => v ⟨i.val, by omega⟩) = ![v 0, v 1, v 2, v 3] := by
      funext k; fin_cases k <;> rfl
    have hL2 : (fun j : Fin 4 => v ⟨3 + j.val, by omega⟩) = ![v 3, v 4, v 5, v 6] := by
      funext k; fin_cases k <;> rfl
    rw [hL1, hL2, barBdry_2_eval, barBdry_single, one_smul, map_sum, Fin.sum_univ_seven]
    simp only [GInvForm.map_qsmul, cupProd_single]
    have hhead : α (barBdry G 3 (Finsupp.single ![v 0, v 1, v 2, v 3, v 4] 1)) = 0 := hα _
    rw [barBdry_3_eval] at hhead
    have c : ∀ (i : Fin 7) (a0 a1 a2 a3 b0 b1 b2 : G),
        (∀ k : Fin 4, (v ∘ i.succAbove) ⟨k.val, by omega⟩ = ![a0, a1, a2, a3] k) →
        (∀ k : Fin 3, (v ∘ i.succAbove) ⟨3 + k.val, by omega⟩ = ![b0, b1, b2] k) →
        α (Finsupp.single (fun k : Fin 4 => (v ∘ i.succAbove) ⟨k.val, by omega⟩) 1) *
          β (Finsupp.single (fun k : Fin 3 => (v ∘ i.succAbove) ⟨3 + k.val, by omega⟩) 1) =
        α (Finsupp.single ![a0, a1, a2, a3] 1) * β (Finsupp.single ![b0, b1, b2] 1) := by
      intro i a0 a1 a2 a3 b0 b1 b2 h1 h2
      rw [funext h1, funext h2]
    rw [c 0 (v 1) (v 2) (v 3) (v 4) (v 4) (v 5) (v 6)
      (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 1 (v 0) (v 2) (v 3) (v 4) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 2 (v 0) (v 1) (v 3) (v 4) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 3 (v 0) (v 1) (v 2) (v 4) (v 4) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 4 (v 0) (v 1) (v 2) (v 3) (v 3) (v 5) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 5 (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (v 6)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl),
        c 6 (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (v 5)
          (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)]
    norm_num
    linear_combination
      β (Finsupp.single ![v 4, v 5, v 6] 1) * hhead

private lemma cupProd_3_self_is_cobdry {G : Type*} [Group G] (ξ : BarCochain G 3)
    (hξ : ∀ x, ξ (barBdry G 3 x) = 0) :
    ∃ η : BarCochain G 5, ∀ x, cupProd ξ ξ x = η (barBdry G 5 x) := by
  obtain ⟨h2, h3, h5, h6, hh3, hh6⟩ := barRev_homotopic_id_6 (G := G)
  let ξ' : BarCochain G 3 := ξ.comp (barRev G 3)
  let lam : BarCochain G 2 := ξ.comp h2
  have hξ'_eq : ∀ x, ξ' x = ξ x + lam (barBdry G 2 x) := by
    intro x
    have := congrArg ξ (hh3 x)
    rw [map_add, map_sub, hξ, zero_add] at this
    change lam (barBdry G 2 x) = ξ' x - ξ x at this
    linarith
  have hξ'_coc : ∀ x, ξ' (barBdry G 3 x) = 0 := by
    intro x
    rw [hξ'_eq, hξ, barBdry_barBdry, map_zero, add_zero]
  have hrev6 : ∀ x, cupProd ξ ξ (barRev G 6 x) = - cupProd ξ' ξ' x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, neg_add, ihx, ihy]
    | single v q =>
      rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
        GLinearMap.map_qsmul, GInvForm.map_qsmul, GInvForm.map_qsmul, ← mul_neg]
      congr 1
      rw [barRev_single, one_mul, show (-1 : ℚ) ^ (6 * 7 / 2) = -1 by norm_num, neg_one_smul,
        map_neg, cupProd_single, cupProd_single]
      congr 1
      have hleft : ξ' (Finsupp.single (fun i : Fin 4 => v ⟨i.val, by omega⟩) 1) =
          ξ (Finsupp.single (fun j : Fin 4 => (v ∘ Fin.rev) ⟨3 + j.val, by omega⟩) 1) := by
        change ξ (barRev G 3 _) = _
        rw [barRev_single, one_mul, show (-1 : ℚ) ^ (3 * 4 / 2) = 1 by norm_num, one_smul]
        congr 2; funext j; fin_cases j <;> rfl
      have hright : ξ' (Finsupp.single (fun j : Fin 4 => v ⟨3 + j.val, by omega⟩) 1) =
          ξ (Finsupp.single (fun i : Fin 4 => (v ∘ Fin.rev) ⟨i.val, by omega⟩) 1) := by
        change ξ (barRev G 3 _) = _
        rw [barRev_single, one_mul, show (-1 : ℚ) ^ (3 * 4 / 2) = 1 by norm_num, one_smul]
        congr 2; funext i; fin_cases i <;> rfl
      rw [hleft, hright, mul_comm]
  have hstep1 : ∀ x, cupProd ξ' ξ' x = cupProd ξ ξ' x + cupProd (lam.comp (barBdry G 2)) ξ' x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, add_add_add_comm, ihx, ihy]
    | single v q =>
      rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
        GInvForm.map_qsmul, GInvForm.map_qsmul, GInvForm.map_qsmul, ← mul_add]
      congr 1
      rw [cupProd_single, cupProd_single, cupProd_single]
      change ξ' _ * ξ' _ = ξ _ * ξ' _ + lam (barBdry G 2 _) * ξ' _
      rw [hξ'_eq]; ring
  have hstep2 : ∀ x, cupProd ξ ξ' x = cupProd ξ ξ x + cupProd ξ (lam.comp (barBdry G 2)) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, add_add_add_comm, ihx, ihy]
    | single v q =>
      rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
        GInvForm.map_qsmul, GInvForm.map_qsmul, GInvForm.map_qsmul, ← mul_add]
      congr 1
      rw [cupProd_single, cupProd_single, cupProd_single]
      change ξ _ * ξ' _ = ξ _ * ξ _ + ξ _ * lam (barBdry G 2 _)
      rw [hξ'_eq]; ring
  have hdiff : ∀ x, cupProd ξ' ξ' x = cupProd ξ ξ x +
      cupProd lam ξ' (barBdry G 5 x) - cupProd ξ lam (barBdry G 5 x) := by
    intro x
    rw [hstep1, hstep2, cupProd_cobdry_left lam ξ' hξ'_coc, cupProd_cobdry_right ξ lam hξ]
    ring
  let η : BarCochain G 5 :=
    GInvForm.qsmul (1 / 2 : ℚ)
      (GInvForm.sub
        (GInvForm.sub (cupProd ξ lam) (cupProd lam ξ'))
        ((cupProd ξ ξ).comp h5))
  refine ⟨η, fun x => ?_⟩
  have h6eq := congrArg (cupProd ξ ξ) (hh6 x)
  rw [map_add, map_sub, cupProd_3_3_cocycle ξ hξ, zero_add, hrev6, hdiff] at h6eq
  change cupProd ξ ξ x = (1 / 2 : ℚ) *
    ((cupProd ξ lam (barBdry G 5 x) - cupProd lam ξ' (barBdry G 5 x)) -
      cupProd ξ ξ (h5 (barBdry G 5 x)))
  linarith

/-! #### Product `G`-module helper for Horseshoe resolution `R_n = C_n × B_{n-3}` -/

private instance {G M N : Type*} [Group G]
    [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup N] [DistribMulAction G N] : DistribMulAction G (M × N) where
  smul g p := (g • p.1, g • p.2)
  one_smul p := by ext <;> simp
  mul_smul g h p := by ext <;> simp [mul_smul]
  smul_zero g := by ext <;> simp
  smul_add g p q := by ext <;> simp [smul_add]

private instance {G M N : Type*} [Group G]
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] [SMulCommClass G ℚ M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N] :
    SMulCommClass G ℚ (M × N) where
  smul_comm g q p := by ext <;> exact smul_comm g q _

private lemma exists_prodLift_along {G I M N : Type*} [Group G] {k : ℕ}
    [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] [SMulCommClass G ℚ M]
    [AddCommGroup N] [Module ℚ N] [DistribMulAction G N] [SMulCommClass G ℚ N]
    (f : GLinearMap G (FreeGMod G I × BarMod G k) N) (p : GLinearMap G M N)
    (h1 : ∀ i : I, ∃ m : M, p m = f (Finsupp.single (i, 1) 1, 0))
    (h2 : ∀ w : Fin k → G, ∃ m : M, p m = f (0, Finsupp.single (Fin.cons 1 w) 1)) :
    ∃ g : GLinearMap G (FreeGMod G I × BarMod G k) M, ∀ x, p (g x) = f x := by
  let inl : GLinearMap G (FreeGMod G I) (FreeGMod G I × BarMod G k) :=
    { toLinearMap := LinearMap.inl ℚ _ _, map_gsmul' := fun _ _ => by ext <;> simp }
  let inr : GLinearMap G (BarMod G k) (FreeGMod G I × BarMod G k) :=
    { toLinearMap := LinearMap.inr ℚ _ _, map_gsmul' := fun _ _ => by ext <;> simp }
  obtain ⟨g1, hg1⟩ := exists_freeLift_along (f.comp inl) p h1
  obtain ⟨g2, hg2⟩ := exists_barLift_along (f.comp inr) p h2
  refine ⟨{
    toLinearMap := g1.toLinearMap.coprod g2.toLinearMap
    map_gsmul' := fun a ⟨c, b⟩ => by
      change g1 (a • c) + g2 (a • b) = a • (g1 c + g2 b)
      rw [GLinearMap.map_gsmul, GLinearMap.map_gsmul, smul_add]
  }, fun ⟨c, b⟩ => ?_⟩
  change p (g1 c + g2 b) = f (c, b)
  rw [map_add, hg1, hg2]
  change f (c, 0) + f (0, b) = f (c, b)
  rw [← map_add]
  congr 1; ext <;> simp

/-! #### Slant map `S_k : B_{k+3} → B_k` from a 3-cocycle `ξ` -/

private def slantMap {G : Type*} [Group G] (ξ : BarCochain G 3) (k : ℕ) :
    GLinearMap G (BarMod G (k + 3)) (BarMod G k) where
  toLinearMap := Finsupp.lsum ℚ fun v : Fin (k + 4) → G =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      (ξ (Finsupp.single (fun i : Fin 4 => v ⟨i.val, by omega⟩) 1) •
        Finsupp.single (fun j : Fin (k + 1) => v ⟨3 + j.val, by omega⟩) 1)
  map_gsmul' g x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    | single v q =>
      rw [BarMod.gsmul_single]
      simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
        smul_comm g, BarMod.gsmul_single]
      congr 2
      have hξg := ξ.map_gsmul g (Finsupp.single (fun i : Fin 4 => v ⟨i.val, by omega⟩) 1)
      rw [BarMod.gsmul_single] at hξg
      exact hξg

private lemma slantMap_single {G : Type*} [Group G] (ξ : BarCochain G 3) (k : ℕ)
    (v : Fin (k + 4) → G) :
    slantMap ξ k (Finsupp.single v 1) =
      ξ (Finsupp.single (fun i : Fin 4 => v ⟨i.val, by omega⟩) 1) •
        Finsupp.single (fun j : Fin (k + 1) => v ⟨3 + j.val, by omega⟩) 1 := by
  simp [slantMap, Finsupp.lsum_single]

private lemma barAug_slantMap_zero {G : Type*} [Group G] (ξ : BarCochain G 3)
    (x : BarMod G 3) :
    barAug G (slantMap ξ 0 x) = ξ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GLinearMap.map_qsmul, GInvForm.map_qsmul, GInvForm.map_qsmul,
      slantMap_single, GInvForm.map_qsmul, barAug_single]
    simp

private lemma slantMap_barBdry {G : Type*} [Group G] (ξ : BarCochain G 3)
    (hξ : ∀ x, ξ (barBdry G 3 x) = 0) (k : ℕ) (x : BarMod G (k + 4)) :
    slantMap ξ k (barBdry G (k + 3) x) = - barBdry G k (slantMap ξ (k + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, neg_add, ihx, ihy]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GLinearMap.map_qsmul, GLinearMap.map_qsmul, GLinearMap.map_qsmul,
      GLinearMap.map_qsmul, ← smul_neg]
    congr 1
    rw [barBdry_single, one_smul, map_sum, slantMap_single, GLinearMap.map_qsmul,
      barBdry_single, one_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    simp_rw [GLinearMap.map_qsmul, slantMap_single, smul_smul, ← neg_smul]
    have hhead : ξ (barBdry G 3 (Finsupp.single (fun a : Fin 5 => v ⟨a.val, by omega⟩) 1)) = 0 :=
      hξ _
    rw [barBdry_single, one_smul, map_sum] at hhead
    simp only [GInvForm.map_qsmul] at hhead
    rw [Fin.sum_univ_five] at hhead
    have hsplit : ∀ f : Fin (k + 5) → BarMod G k,
        ∑ i : Fin (k + 5), f i =
          f 0 + f 1 + f 2 + f 3 + ∑ r : Fin (k + 1), f ⟨r.val + 4, by omega⟩ := by
      intro f
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h3 : (2 : Fin (k + 4)).succ = (3 : Fin (k + 5)) := rfl
      rw [h3]
      have hrem : ∑ y : Fin (k + 1), f y.succ.succ.succ.succ =
          ∑ r : Fin (k + 1), f ⟨r.val + 4, by omega⟩ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rfl
      rw [hrem]; abel
    rw [hsplit]
    conv_rhs => rw [Fin.sum_univ_succ]
    have htail0 : ∀ i : Fin 4,
        (fun j : Fin (k + 1) =>
          (v ∘ (⟨i.val, by omega⟩ : Fin (k + 5)).succAbove) ⟨3 + j.val, by omega⟩) =
        (fun j : Fin (k + 1) => v ⟨4 + j.val, by omega⟩) := by
      intro i; funext j
      simp only [Function.comp_apply, Fin.succAbove]
      have hlt : ¬ (⟨3 + j.val, by omega⟩ : Fin (k + 4)).castSucc <
          (⟨i.val, by omega⟩ : Fin (k + 5)) := by
        rw [Fin.lt_def]; simp; omega
      rw [if_neg hlt]; congr 1; ext; simp; omega
    have htail_rhs0 :
        (fun j : Fin (k + 2) => v ⟨3 + j.val, by omega⟩) ∘ Fin.succAbove (0 : Fin (k + 2)) =
        (fun j : Fin (k + 1) => v ⟨4 + j.val, by omega⟩) := by
      funext j; simp [Fin.succAbove_zero]; congr 1; ext; simp; omega
    have hhead_eq : ∀ (i : Fin 4),
        (fun a : Fin 4 =>
          (v ∘ (⟨i.val, by omega⟩ : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) =
        (fun a : Fin 5 => v ⟨a.val, by omega⟩) ∘ (⟨i.val, by omega⟩ : Fin 5).succAbove := by
      intro i; funext a
      simp only [Function.comp_apply, Fin.succAbove]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; rw [Fin.lt_def] at h1 ⊢; simpa using h1
      · exfalso; apply h1; rw [Fin.lt_def] at h2 ⊢; simpa using h2
      · rfl
    have hfirst4 :
        ((-1 : ℚ) ^ (0 : Fin (k + 5)).val *
          ξ (Finsupp.single
            (fun a : Fin 4 => (v ∘ (0 : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) 1)) •
          Finsupp.single
            (fun j : Fin (k + 1) => (v ∘ (0 : Fin (k + 5)).succAbove) ⟨3 + j.val,
              by omega⟩) (1 : ℚ) +
        ((-1 : ℚ) ^ (1 : Fin (k + 5)).val *
          ξ (Finsupp.single
            (fun a : Fin 4 => (v ∘ (1 : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) 1)) •
          Finsupp.single
            (fun j : Fin (k + 1) => (v ∘ (1 : Fin (k + 5)).succAbove) ⟨3 + j.val,
              by omega⟩) (1 : ℚ) +
        ((-1 : ℚ) ^ (2 : Fin (k + 5)).val *
          ξ (Finsupp.single
            (fun a : Fin 4 => (v ∘ (2 : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) 1)) •
          Finsupp.single
            (fun j : Fin (k + 1) => (v ∘ (2 : Fin (k + 5)).succAbove) ⟨3 + j.val,
              by omega⟩) (1 : ℚ) +
        ((-1 : ℚ) ^ (3 : Fin (k + 5)).val *
          ξ (Finsupp.single
            (fun a : Fin 4 => (v ∘ (3 : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) 1)) •
          Finsupp.single
            (fun j : Fin (k + 1) => (v ∘ (3 : Fin (k + 5)).succAbove) ⟨3 + j.val,
              by omega⟩) (1 : ℚ) =
        (-(ξ (Finsupp.single (fun i : Fin 4 => v ⟨i.val, by omega⟩) 1) *
          (-1 : ℚ) ^ (0 : Fin (k + 2)).val)) •
          Finsupp.single
            ((fun j : Fin (k + 2) => v ⟨3 + j.val,
              by omega⟩) ∘ Fin.succAbove (0 : Fin (k + 2))) (1 : ℚ) := by
      have t0 := htail0 0; have t1 := htail0 1; have t2 := htail0 2; have t3 := htail0 3
      have e0 := hhead_eq 0; have e1 := hhead_eq 1; have e2 := hhead_eq 2; have e3 := hhead_eq 3
      have fin0 : (0 : Fin (k + 5)) = ⟨(0 : Fin 4).val, by omega⟩ := rfl
      have fin1 : (1 : Fin (k + 5)) = ⟨(1 : Fin 4).val, by omega⟩ := rfl
      have fin2 : (2 : Fin (k + 5)) = ⟨(2 : Fin 4).val, by omega⟩ := rfl
      have fin3 : (3 : Fin (k + 5)) = ⟨(3 : Fin 4).val, by omega⟩ := rfl
      rw [fin0, fin1, fin2, fin3, t0, t1, t2, t3, htail_rhs0, ← add_smul, ← add_smul, ← add_smul]
      congr 1
      have e4 : (fun i : Fin 4 => v ⟨i.val, by omega⟩) =
          (fun a : Fin 5 => v ⟨a.val, by omega⟩) ∘ Fin.succAbove (4 : Fin 5) := by
        funext a; simp [Fin.succAbove, Fin.lt_def]
      have f25 : (⟨(2 : Fin 4).val, by omega⟩ : Fin 5) = 2 := rfl
      have f35 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 5) = 3 := rfl
      rw [e0, e1, e2, e3, e4, f25, f35]
      norm_num at hhead ⊢
      linarith
    rw [hfirst4]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hhead_r :
        (fun a : Fin 4 =>
          (v ∘ (⟨r.val + 4, by omega⟩ : Fin (k + 5)).succAbove) ⟨a.val, by omega⟩) =
        (fun a : Fin 4 => v ⟨a.val, by omega⟩) := by
      funext a
      simp only [Function.comp_apply, Fin.succAbove]
      have hlt : (⟨a.val, by omega⟩ : Fin (k + 4)).castSucc <
          (⟨r.val + 4, by omega⟩ : Fin (k + 5)) := by
        rw [Fin.lt_def]; simp; omega
      rw [if_pos hlt]; rfl
    have htail_r :
        (fun j : Fin (k + 1) =>
          (v ∘ (⟨r.val + 4, by omega⟩ : Fin (k + 5)).succAbove) ⟨3 + j.val, by omega⟩) =
        (fun j : Fin (k + 2) => v ⟨3 + j.val, by omega⟩) ∘ r.succ.succAbove := by
      funext j
      simp only [Function.comp_apply, Fin.succAbove]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; rw [Fin.lt_def] at h1 ⊢; simp at h1 ⊢; omega
      · exfalso; apply h1; rw [Fin.lt_def] at h2 ⊢; simp at h2 ⊢; omega
      · rfl
    rw [hhead_r, htail_r]
    congr 1
    simp only [Fin.val_succ, pow_succ]
    norm_num
    ring

private lemma ξ_slantMap_three {G : Type*} [Group G] (ξ : BarCochain G 3) (x : BarMod G 6) :
    ξ (slantMap ξ 3 x) = cupProd ξ ξ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | single v q =>
    rw [show Finsupp.single v q = q • Finsupp.single v 1 by simp,
      GLinearMap.map_qsmul, GInvForm.map_qsmul, GInvForm.map_qsmul,
      slantMap_single, GInvForm.map_qsmul, cupProd_single]

/-! #### Main purely algebraic impossibility theorem -/

theorem algebraic_no_such_complex
    (G : Type) [Group G]
    (I : ℕ → Type)
    (d : ∀ n, GLinearMap G (FreeGMod G (I (n + 1))) (FreeGMod G (I n)))
    (hd : ∀ n x, d n (d (n + 1) x) = 0)
    (ε : GInvForm G (FreeGMod G (I 0)))
    (hε_surj : ∃ c0, ε c0 = 1)
    (hε_exact : ∀ x, ε x = 0 ↔ ∃ y, d 0 y = x)
    (hH1 : ∀ x, d 0 x = 0 → ∃ y, d 1 y = x)
    (q : ∀ x : FreeGMod G (I 2), d 1 x = 0 → ℚ)
    (hq_add : ∀ x hx y hy, q (x + y) (by rw [map_add, hx, hy, add_zero]) = q x hx + q y hy)
    (hq_qsmul : ∀ (a : ℚ) x hx,
      q (a • x) (by rw [GLinearMap.map_qsmul, hx, smul_zero]) = a * q x hx)
    (hq_gsmul : ∀ (g : G) x hx,
      q (g • x) (by rw [GLinearMap.map_gsmul, hx, smul_zero]) = q x hx)
    (hq_surj : ∃ (z2 : FreeGMod G (I 2)) (hz2 : d 1 z2 = 0), q z2 hz2 = 1)
    (hq_exact : ∀ x hx, q x hx = 0 ↔ ∃ y, d 2 y = x)
    (hH3 : ∀ x, d 2 x = 0 → ∃ y, d 3 y = x)
    (hH4 : ∀ x, d 3 x = 0 → ∃ y, d 4 y = x)
    (hH5 : ∀ x, d 4 x = 0 → ∃ y, d 5 y = x)
    (hH6 : ∀ x, d 5 x = 0 → ∃ y, d 6 y = x)
    (hCoh2 : ∀ ψ : GInvForm G (FreeGMod G (I 2)),
      (∀ w, ψ (d 2 w) = 0) → ∃ φ : GInvForm G (FreeGMod G (I 1)), ∀ x, ψ x = φ (d 1 x))
    (hCoh5 : ∀ α : GInvForm G (FreeGMod G (I 5)),
      (∀ w, α (d 5 w) = 0) → ∃ γ : GInvForm G (FreeGMod G (I 4)), ∀ x, α x = γ (d 4 x)) :
    False := by
  have hq_congr : ∀ {x y : FreeGMod G (I 2)} (h : x = y) (hx : d 1 x = 0) (hy : d 1 y = 0),
      q x hx = q y hy := by
    rintro x y rfl hx hy; rfl
  have hq_zero : q 0 (map_zero _) = 0 := by
    have := hq_qsmul 0 0 (map_zero _)
    simpa using this
  have hq_sub : ∀ x hx y hy, q (x - y) (by rw [map_sub, hx, hy, sub_zero]) = q x hx - q y hy := by
    intro x hx y hy
    have hneg : q (-y) (by rw [map_neg, hy, neg_zero]) = -q y hy := by
      have := hq_qsmul (-1) y hy
      simpa using this
    have hadd := hq_add x hx (-y) (by rw [map_neg, hy, neg_zero])
    simpa [sub_eq_add_neg, hneg] using hadd
  -- Step A: lift id_ℚ to f0, f1, f2 and define 3-cocycle ξ
  obtain ⟨c0, hc0⟩ := hε_surj
  let f0 : GLinearMap G (BarMod G 0) (FreeGMod G (I 0)) := barLift fun _ => c0
  have hf0 : ∀ x, ε (f0 x) = barAug G x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
    | single v a =>
      rw [barLift_single, GInvForm.map_qsmul, GInvForm.map_gsmul, hc0, barAug_single, mul_one]
  obtain ⟨f1, hf1⟩ := exists_barLift_along (f0.comp (barBdry G 0)) (d 0) fun w =>
    (hε_exact _).mp (by change ε (f0 (barBdry G 0 _)) = 0; rw [hf0, barAug_barBdry])
  obtain ⟨f2, hf2⟩ := exists_barLift_along (f1.comp (barBdry G 1)) (d 1) fun w =>
    hH1 _ (by
      change d 0 (f1 (barBdry G 1 _)) = 0
      rw [hf1]
      change f0 (barBdry G 0 (barBdry G 1 _)) = 0
      rw [barBdry_barBdry, map_zero])
  have hf2_cycle : ∀ x : BarMod G 3, d 1 (f2 (barBdry G 2 x)) = 0 := by
    intro x
    rw [hf2]
    change f1 (barBdry G 1 (barBdry G 2 x)) = 0
    rw [barBdry_barBdry, map_zero]
  let ξ : BarCochain G 3 :=
    { toLinearMap :=
        { toFun := fun x => q (f2 (barBdry G 2 x)) (hf2_cycle x)
          map_add' := fun x y => by
            have := hq_add (f2 (barBdry G 2 x)) (hf2_cycle x) (f2 (barBdry G 2 y)) (hf2_cycle y)
            simpa [map_add] using this
          map_smul' := fun a x => by
            have := hq_qsmul a (f2 (barBdry G 2 x)) (hf2_cycle x)
            simpa [GLinearMap.map_qsmul] using this }
      map_gsmul' := fun g x => by
        change q (f2 (barBdry G 2 (g • x))) _ = q (f2 (barBdry G 2 x)) _
        have := hq_gsmul g (f2 (barBdry G 2 x)) (hf2_cycle x)
        simpa [GLinearMap.map_gsmul] using this }
  have hξ_coc : ∀ x : BarMod G 4, ξ (barBdry G 3 x) = 0 := by
    intro x
    change q (f2 (barBdry G 2 (barBdry G 3 x))) _ = 0
    have h0 : f2 (barBdry G 2 (barBdry G 3 x)) = 0 := by rw [barBdry_barBdry, map_zero]
    simp [h0, hq_zero]
  -- Step B: lift z2 to u0..u4 : B_k → C_{k+2}
  obtain ⟨z2, hz2, hqz2⟩ := hq_surj
  let u0 : GLinearMap G (BarMod G 0) (FreeGMod G (I 2)) := barLift fun _ => z2
  have hu0_cycle : ∀ b, d 1 (u0 b) = 0 := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
    | single v a =>
      rw [barLift_single, GLinearMap.map_qsmul, GLinearMap.map_gsmul, hz2, smul_zero, smul_zero]
  have hu0_q : ∀ b, q (u0 b) (hu0_cycle b) = barAug G b := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => exact (hq_congr (map_zero _) _ _).trans hq_zero |>.trans (map_zero _).symm
    | add x y ihx ihy =>
      refine (hq_congr (map_add u0 x y) (hu0_cycle (x + y))
        (by rw [map_add, hu0_cycle, hu0_cycle, add_zero])).trans ?_
      rw [hq_add (u0 x) (hu0_cycle x) (u0 y) (hu0_cycle y), ihx, ihy, map_add]
    | single v a =>
      rw [barAug_single]
      have hs := hq_qsmul a (v 0 • z2) (by rw [GLinearMap.map_gsmul, hz2, smul_zero])
      rw [hq_gsmul (v 0) z2 hz2, hqz2, mul_one] at hs
      exact (hq_congr (barLift_single _ v a) _ _).trans hs
  obtain ⟨u1, hu1⟩ := exists_barLift_along (u0.comp (barBdry G 0)) (d 2) fun w =>
    (hq_exact _ (hu0_cycle _)).mp (by
      exact (hq_congr (GLinearMap.comp_apply u0 (barBdry G 0) _) _ _).trans
        ((hu0_q _).trans (barAug_barBdry _)))
  obtain ⟨u2, hu2⟩ := exists_barLift_along (u1.comp (barBdry G 1)) (d 3) fun w =>
    hH3 _ (by
      change d 2 (u1 (barBdry G 1 _)) = 0
      rw [hu1]; change u0 (barBdry G 0 (barBdry G 1 _)) = 0; rw [barBdry_barBdry, map_zero])
  obtain ⟨u3, hu3⟩ := exists_barLift_along (u2.comp (barBdry G 2)) (d 4) fun w =>
    hH4 _ (by
      change d 3 (u2 (barBdry G 2 _)) = 0
      rw [hu2]; change u1 (barBdry G 1 (barBdry G 2 _)) = 0; rw [barBdry_barBdry, map_zero])
  obtain ⟨u4, hu4⟩ := exists_barLift_along (u3.comp (barBdry G 3)) (d 5) fun w =>
    hH5 _ (by
      change d 4 (u3 (barBdry G 3 _)) = 0
      rw [hu3]; change u2 (barBdry G 2 (barBdry G 3 _)) = 0; rw [barBdry_barBdry, map_zero])
  -- Step C: prove ξ is NOT a coboundary
  have hξ_nontriv : ¬ ∃ μ : BarCochain G 2, ∀ b, ξ b = μ (barBdry G 2 b) := by
    rintro ⟨μ, hμ⟩
    let corr : GLinearMap G (BarMod G 2) (FreeGMod G (I 2)) :=
      { toLinearMap := Finsupp.lsum ℚ fun v : Fin 3 → G =>
          (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
            (μ (Finsupp.single v 1) • u0 (Finsupp.single (fun _ => v 2) 1))
        map_gsmul' := fun g x => by
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
          | single v a =>
            rw [BarMod.gsmul_single]
            simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
              smul_comm g, ← GLinearMap.map_gsmul, BarMod.gsmul_single]
            congr 2
            have hμg := μ.map_gsmul g (Finsupp.single v 1)
            rw [BarMod.gsmul_single] at hμg
            exact hμg }
    have hcorr_single : ∀ (v : Fin 3 → G) (a : ℚ),
        corr (Finsupp.single v a) =
          a • (μ (Finsupp.single v 1) • u0 (Finsupp.single (fun _ => v 2) 1)) := by
      intro v a
      simp [corr, Finsupp.lsum_single]
    have hcorr_cycle : ∀ b, d 1 (corr b) = 0 := by
      intro b
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
      | single v a =>
        rw [hcorr_single, GLinearMap.map_qsmul, GLinearMap.map_qsmul, hu0_cycle,
          smul_zero, smul_zero]
    have hcorr_q : ∀ b, q (corr b) (hcorr_cycle b) = μ b := by
      intro b
      induction b using Finsupp.induction_linear with
      | zero => exact (hq_congr (map_zero _) _ _).trans hq_zero |>.trans (map_zero _).symm
      | add x y ihx ihy =>
        refine (hq_congr (map_add corr x y) (hcorr_cycle (x + y))
          (by rw [map_add, hcorr_cycle, hcorr_cycle, add_zero])).trans ?_
        rw [hq_add (corr x) (hcorr_cycle x) (corr y) (hcorr_cycle y), ihx, ihy, map_add]
      | single v a =>
        refine (hq_congr (hcorr_single v a) (hcorr_cycle _)
          (by rw [GLinearMap.map_qsmul, GLinearMap.map_qsmul, hu0_cycle, smul_zero,
            smul_zero])).trans ?_
        rw [hq_qsmul a _ (by rw [GLinearMap.map_qsmul, hu0_cycle, smul_zero]),
          hq_qsmul _ _ (hu0_cycle _), hu0_q, barAug_single, mul_one]
        rw [show Finsupp.single v a = a • Finsupp.single v 1 by simp, GInvForm.map_qsmul]
    let f2' : GLinearMap G (BarMod G 2) (FreeGMod G (I 2)) := GLinearMap.sub f2 corr
    have hf2' : ∀ x, d 1 (f2' x) = f1 (barBdry G 1 x) := by
      intro x
      rw [GLinearMap.sub_apply, map_sub, hf2, GLinearMap.comp_apply, hcorr_cycle, sub_zero]
    obtain ⟨f3', hf3'⟩ := exists_barLift_along (f2'.comp (barBdry G 2)) (d 2) fun w =>
      (hq_exact _ (by
        rw [GLinearMap.comp_apply, hf2', barBdry_barBdry, map_zero])).mp (by
        have heq : (f2'.comp (barBdry G 2)) (Finsupp.single (Fin.cons 1 w) 1) =
            f2 (barBdry G 2 (Finsupp.single (Fin.cons 1 w) 1)) -
              corr (barBdry G 2 (Finsupp.single (Fin.cons 1 w) 1)) := rfl
        refine (hq_congr heq _ (by rw [map_sub, hf2_cycle, hcorr_cycle, sub_zero])).trans ?_
        rw [hq_sub _ (hf2_cycle _) _ (hcorr_cycle _), hcorr_q]
        change ξ _ - μ (barBdry G 2 _) = 0
        rw [hμ, sub_self])
    obtain ⟨g0, hg0⟩ := exists_freeLift_form ε (barAug G) fun i =>
      ⟨(ε (Finsupp.single (i, 1) 1)) • Finsupp.single (fun _ => 1) 1, by simp⟩
    obtain ⟨g1, hg1⟩ := exists_freeLift_along (g0.comp (d 0)) (barBdry G 0) fun i =>
      bar_exact_zero (by
        rw [GLinearMap.comp_apply, hg0]
        exact (hε_exact _).mpr ⟨_, rfl⟩)
    obtain ⟨g2, hg2⟩ := exists_freeLift_along (g1.comp (d 1)) (barBdry G 1) fun i =>
      bar_exact_succ (by
        rw [GLinearMap.comp_apply, hg1, GLinearMap.comp_apply, hd, map_zero])
    obtain ⟨k0, hk0⟩ := exists_freeLift_along
      (GLinearMap.sub (GLinearMap.id G _) (f0.comp g0)) (d 0) fun i =>
      (hε_exact _).mp (by
        rw [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub, hf0, hg0,
          sub_self])
    obtain ⟨k1, hk1⟩ := exists_freeLift_along
      (GLinearMap.sub (GLinearMap.sub (GLinearMap.id G _) (f1.comp g1)) (k0.comp (d 0))) (d 1)
      fun i =>
      hH1 _ (by
        simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
          hf1, hk0, hg1]
        abel)
    let D2 : GLinearMap G (FreeGMod G (I 2)) (FreeGMod G (I 2)) :=
      GLinearMap.sub (GLinearMap.sub (GLinearMap.id G _) (f2'.comp g2)) (k1.comp (d 1))
    have hD2_cycle : ∀ x, d 1 (D2 x) = 0 := by
      intro x
      simp only [D2, GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hf2', hk1, hg2, hd, map_zero]
      abel
    let ψ : GInvForm G (FreeGMod G (I 2)) :=
      { toLinearMap :=
          { toFun := fun x => q (D2 x) (hD2_cycle x)
            map_add' := fun x y => by
              have := hq_add (D2 x) (hD2_cycle x) (D2 y) (hD2_cycle y)
              simpa [map_add] using this
            map_smul' := fun a x => by
              have := hq_qsmul a (D2 x) (hD2_cycle x)
              simpa [GLinearMap.map_qsmul] using this }
        map_gsmul' := fun g x => by
          have := hq_gsmul g (D2 x) (hD2_cycle x)
          simpa [GLinearMap.map_gsmul] using this }
    have hψ_coc : ∀ w, ψ (d 2 w) = 0 := by
      intro w
      change q (D2 (d 2 w)) (hD2_cycle (d 2 w)) = 0
      rw [hq_exact]
      have hg2w : barBdry G 1 (g2 (d 2 w)) = 0 := by
        rw [hg2, GLinearMap.comp_apply, hd, map_zero]
      obtain ⟨b, hb⟩ := bar_exact_succ hg2w
      refine ⟨w - f3' b, ?_⟩
      simp only [D2, GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hf3', hd, map_zero, sub_zero, hb]
    obtain ⟨φ, hφ⟩ := hCoh2 ψ hψ_coc
    have h0 : ψ z2 = 0 := by rw [hφ, hz2, map_zero]
    have h1 : ψ z2 = 1 := by
      change q (D2 z2) (hD2_cycle z2) = 1
      have hD2z : D2 z2 = z2 - f2' (g2 z2) := by
        simp only [D2, GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply,
          hz2, map_zero, sub_zero]
      have hg2z : barBdry G 1 (g2 z2) = 0 := by
        rw [hg2, GLinearMap.comp_apply, hz2, map_zero]
      obtain ⟨b, hb⟩ := bar_exact_succ hg2z
      have hf2'g2z : f2' (g2 z2) = d 2 (f3' b) := by
        rw [← hb]; exact (hf3' b).symm
      have hqbdry : q (d 2 (f3' b)) (hd 1 _) = 0 := (hq_exact _ _).mpr ⟨f3' b, rfl⟩
      refine (hq_congr (hD2z.trans (congrArg (z2 - ·) hf2'g2z)) _
        (by rw [map_sub, hz2, hd, sub_zero])).trans ?_
      rw [hq_sub z2 hz2 (d 2 (f3' b)) (hd 1 _), hqz2, hqbdry, sub_zero]
    linarith
  -- Step D: Horseshoe resolution R_0..R_7
  let dR2 : GLinearMap G (FreeGMod G (I 3) × BarMod G 0) (FreeGMod G (I 2)) :=
    { toLinearMap := (d 2).toLinearMap.coprod u0.toLinearMap
      map_gsmul' := fun g ⟨c, b⟩ => by
        change d 2 (g • c) + u0 (g • b) = g • (d 2 c + u0 b)
        rw [GLinearMap.map_gsmul, GLinearMap.map_gsmul, smul_add] }
  let mkDR : ∀ (k : ℕ) (uk : GLinearMap G (BarMod G (k + 1)) (FreeGMod G (I (k + 3)))),
      GLinearMap G (FreeGMod G (I (k + 4)) × BarMod G (k + 1))
        (FreeGMod G (I (k + 3)) × BarMod G k) := fun k uk =>
    { toLinearMap :=
        ((d (k + 3)).toLinearMap.coprod uk.toLinearMap).prod
          ((- (barBdry G k).toLinearMap).comp (LinearMap.snd ℚ _ _))
      map_gsmul' := fun g ⟨c, b⟩ => by
        refine Prod.ext ?_ ?_
        · change d (k + 3) (g • c) + uk (g • b) = g • (d (k + 3) c + uk b)
          rw [GLinearMap.map_gsmul, GLinearMap.map_gsmul, smul_add]
        · change - barBdry G k (g • b) = g • (- barBdry G k b)
          rw [GLinearMap.map_gsmul, smul_neg] }
  let dR3 := mkDR 0 u1
  let dR4 := mkDR 1 u2
  let dR5 := mkDR 2 u3
  let dR6 := mkDR 3 u4
  have hdR12 : ∀ x, d 1 (dR2 x) = 0 := fun ⟨c, b⟩ => by
    change d 1 (d 2 c + u0 b) = 0; rw [map_add, hd, hu0_cycle, add_zero]
  have hdR23 : ∀ x, dR2 (dR3 x) = 0 := fun ⟨c, b⟩ => by
    change d 2 (d 3 c + u1 b) + u0 (- barBdry G 0 b) = 0
    rw [map_add, hd, hu1, GLinearMap.comp_apply, map_neg]; abel
  have hdR34 : ∀ x, dR3 (dR4 x) = 0 := fun ⟨c, b⟩ => by
    refine Prod.ext ?_ ?_
    · change d 3 (d 4 c + u2 b) + u1 (- barBdry G 1 b) = 0
      rw [map_add, hd, hu2, GLinearMap.comp_apply, map_neg]; abel
    · change - barBdry G 0 (- barBdry G 1 b) = 0
      rw [map_neg, barBdry_barBdry, neg_zero, neg_zero]
  have hdR45 : ∀ x, dR4 (dR5 x) = 0 := fun ⟨c, b⟩ => by
    refine Prod.ext ?_ ?_
    · change d 4 (d 5 c + u3 b) + u2 (- barBdry G 2 b) = 0
      rw [map_add, hd, hu3, GLinearMap.comp_apply, map_neg]; abel
    · change - barBdry G 1 (- barBdry G 2 b) = 0
      rw [map_neg, barBdry_barBdry, neg_zero, neg_zero]
  have hdR56 : ∀ x, dR5 (dR6 x) = 0 := fun ⟨c, b⟩ => by
    refine Prod.ext ?_ ?_
    · change d 5 (d 6 c + u4 b) + u3 (- barBdry G 3 b) = 0
      rw [map_add, hd, hu4, GLinearMap.comp_apply, map_neg]; abel
    · change - barBdry G 2 (- barBdry G 3 b) = 0
      rw [map_neg, barBdry_barBdry, neg_zero, neg_zero]
  have hR_ex2 : ∀ z, d 1 z = 0 → ∃ x, dR2 x = z := by
    intro z hz
    let b : BarMod G 0 := (q z hz) • Finsupp.single (fun _ => 1) 1
    have hq0 : q (z - u0 b) (by rw [map_sub, hz, hu0_cycle, sub_zero]) = 0 := by
      rw [hq_sub z hz (u0 b) (hu0_cycle b), hu0_q]; simp [b]
    obtain ⟨c, hc⟩ := (hq_exact _ _).mp hq0
    exact ⟨(c, b), by change d 2 c + u0 b = z; rw [hc]; abel⟩
  have hR_ex3 : ∀ x, dR2 x = 0 → ∃ y, dR3 y = x := by
    rintro ⟨c, b⟩ hx
    change d 2 c + u0 b = 0 at hx
    have haug : barAug G b = 0 := by
      have h0 : q (d 2 c) (hd 1 c) = 0 := (hq_exact _ _).mpr ⟨c, rfl⟩
      have hsum : q (d 2 c + u0 b) (by rw [map_add, hd, hu0_cycle, add_zero]) = 0 :=
        (hq_congr hx _ _).trans hq_zero
      rw [hq_add (d 2 c) (hd 1 c) (u0 b) (hu0_cycle b), h0, hu0_q, zero_add] at hsum
      exact hsum
    obtain ⟨b', hb'⟩ := bar_exact_zero haug
    have hdc : d 2 (c + u1 b') = 0 := by
      rw [map_add, hu1, GLinearMap.comp_apply, hb']; exact hx
    obtain ⟨c', hc'⟩ := hH3 _ hdc
    refine ⟨(c', -b'), Prod.ext ?_ ?_⟩
    · change d 3 c' + u1 (-b') = c; rw [hc', map_neg]; abel
    · change - barBdry G 0 (-b') = b; rw [map_neg, neg_neg, hb']
  have hR_ex4 : ∀ x, dR3 x = 0 → ∃ y, dR4 y = x := by
    rintro ⟨c, b⟩ hx
    have hc0 : d 3 c + u1 b = 0 := congrArg Prod.fst hx
    have hb0 : - barBdry G 0 b = 0 := congrArg Prod.snd hx
    obtain ⟨b', hb'⟩ := bar_exact_succ (neg_eq_zero.mp hb0)
    have hdc : d 3 (c + u2 b') = 0 := by
      rw [map_add, hu2, GLinearMap.comp_apply, hb']; exact hc0
    obtain ⟨c', hc'⟩ := hH4 _ hdc
    refine ⟨(c', -b'), Prod.ext ?_ ?_⟩
    · change d 4 c' + u2 (-b') = c; rw [hc', map_neg]; abel
    · change - barBdry G 1 (-b') = b; rw [map_neg, neg_neg, hb']
  have hR_ex5 : ∀ x, dR4 x = 0 → ∃ y, dR5 y = x := by
    rintro ⟨c, b⟩ hx
    have hc0 : d 4 c + u2 b = 0 := congrArg Prod.fst hx
    have hb0 : - barBdry G 1 b = 0 := congrArg Prod.snd hx
    obtain ⟨b', hb'⟩ := bar_exact_succ (neg_eq_zero.mp hb0)
    have hdc : d 4 (c + u3 b') = 0 := by
      rw [map_add, hu3, GLinearMap.comp_apply, hb']; exact hc0
    obtain ⟨c', hc'⟩ := hH5 _ hdc
    refine ⟨(c', -b'), Prod.ext ?_ ?_⟩
    · change d 5 c' + u3 (-b') = c; rw [hc', map_neg]; abel
    · change - barBdry G 2 (-b') = b; rw [map_neg, neg_neg, hb']
  have hR_ex6 : ∀ x, dR5 x = 0 → ∃ y, dR6 y = x := by
    rintro ⟨c, b⟩ hx
    have hc0 : d 5 c + u3 b = 0 := congrArg Prod.fst hx
    have hb0 : - barBdry G 2 b = 0 := congrArg Prod.snd hx
    obtain ⟨b', hb'⟩ := bar_exact_succ (neg_eq_zero.mp hb0)
    have hdc : d 5 (c + u4 b') = 0 := by
      rw [map_add, hu4, GLinearMap.comp_apply, hb']; exact hc0
    obtain ⟨c', hc'⟩ := hH6 _ hdc
    refine ⟨(c', -b'), Prod.ext ?_ ?_⟩
    · change d 6 c' + u4 (-b') = c; rw [hc', map_neg]; abel
    · change - barBdry G 3 (-b') = b; rw [map_neg, neg_neg, hb']
  -- Step E: Explicit chain map F_• : B_• → R_• up to degree 6
  obtain ⟨f3, hf3⟩ := exists_barLift_along
    (GLinearMap.sub (f2.comp (barBdry G 2)) (u0.comp (slantMap ξ 0))) (d 2) fun w =>
    (hq_exact _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.comp_apply, map_sub, hf2_cycle, hu0_cycle,
        sub_zero])).mp (by
      have heq : (GLinearMap.sub (f2.comp (barBdry G 2)) (u0.comp (slantMap ξ 0)))
            (Finsupp.single (Fin.cons 1 w) 1) =
          f2 (barBdry G 2 (Finsupp.single (Fin.cons 1 w) 1)) -
            u0 (slantMap ξ 0 (Finsupp.single (Fin.cons 1 w) 1)) := rfl
      refine (hq_congr heq _ (by rw [map_sub, hf2_cycle, hu0_cycle, sub_zero])).trans ?_
      rw [hq_sub _ (hf2_cycle _) _ (hu0_cycle _), hu0_q, barAug_slantMap_zero]
      exact sub_self _)
  obtain ⟨f4, hf4⟩ := exists_barLift_along
    (GLinearMap.sub (f3.comp (barBdry G 3)) (u1.comp (slantMap ξ 1))) (d 3) fun w =>
    hH3 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.comp_apply, map_sub, hf3, hu1,
        barBdry_barBdry, map_zero, zero_sub, slantMap_barBdry ξ hξ_coc 0, map_neg, neg_neg,
        sub_self])
  obtain ⟨f5, hf5⟩ := exists_barLift_along
    (GLinearMap.sub (f4.comp (barBdry G 4)) (u2.comp (slantMap ξ 2))) (d 4) fun w =>
    hH4 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.comp_apply, map_sub, hf4, hu2,
        barBdry_barBdry, map_zero, zero_sub, slantMap_barBdry ξ hξ_coc 1, map_neg, neg_neg,
        sub_self])
  obtain ⟨f6, hf6⟩ := exists_barLift_along
    (GLinearMap.sub (f5.comp (barBdry G 5)) (u3.comp (slantMap ξ 3))) (d 5) fun w =>
    hH5 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.comp_apply, map_sub, hf5, hu3,
        barBdry_barBdry, map_zero, zero_sub, slantMap_barBdry ξ hξ_coc 2, map_neg, neg_neg,
        sub_self])
  let mkF : ∀ (k : ℕ) (fk : GLinearMap G (BarMod G (k + 3)) (FreeGMod G (I (k + 3)))),
      GLinearMap G (BarMod G (k + 3)) (FreeGMod G (I (k + 3)) × BarMod G k) := fun k fk =>
    { toLinearMap := fk.toLinearMap.prod (slantMap ξ k).toLinearMap
      map_gsmul' := fun g x => Prod.ext (fk.map_gsmul g x) ((slantMap ξ k).map_gsmul g x) }
  let F3 := mkF 0 f3
  let F4 := mkF 1 f4
  let F5 := mkF 2 f5
  let F6 := mkF 3 f6
  have hF3 : ∀ x, dR2 (F3 x) = f2 (barBdry G 2 x) := fun x => by
    change d 2 (f3 x) + u0 (slantMap ξ 0 x) = _
    rw [hf3, GLinearMap.sub_apply, GLinearMap.comp_apply, GLinearMap.comp_apply]; abel
  have hF4 : ∀ x, dR3 (F4 x) = F3 (barBdry G 3 x) := fun x => Prod.ext
    (by
      change d 3 (f4 x) + u1 (slantMap ξ 1 x) = f3 (barBdry G 3 x)
      rw [hf4, GLinearMap.sub_apply, GLinearMap.comp_apply, GLinearMap.comp_apply]; abel)
    (by
      change - barBdry G 0 (slantMap ξ 1 x) = slantMap ξ 0 (barBdry G 3 x)
      exact (slantMap_barBdry ξ hξ_coc 0 x).symm)
  have hF5 : ∀ x, dR4 (F5 x) = F4 (barBdry G 4 x) := fun x => Prod.ext
    (by
      change d 4 (f5 x) + u2 (slantMap ξ 2 x) = f4 (barBdry G 4 x)
      rw [hf5, GLinearMap.sub_apply, GLinearMap.comp_apply, GLinearMap.comp_apply]; abel)
    (by
      change - barBdry G 1 (slantMap ξ 2 x) = slantMap ξ 1 (barBdry G 4 x)
      exact (slantMap_barBdry ξ hξ_coc 1 x).symm)
  have hF6 : ∀ x, dR5 (F6 x) = F5 (barBdry G 5 x) := fun x => Prod.ext
    (by
      change d 5 (f6 x) + u3 (slantMap ξ 3 x) = f5 (barBdry G 5 x)
      rw [hf6, GLinearMap.sub_apply, GLinearMap.comp_apply, GLinearMap.comp_apply]; abel)
    (by
      change - barBdry G 2 (slantMap ξ 3 x) = slantMap ξ 2 (barBdry G 5 x)
      exact (slantMap_barBdry ξ hξ_coc 2 x).symm)
  -- Step F: Chain map G_0..G_6 : R_n → B_n and homotopy H_0..H_6 : R_n → R_{n+1}
  obtain ⟨G0, hG0⟩ := exists_freeLift_form ε (barAug G) fun i =>
    ⟨(ε (Finsupp.single (i, 1) 1)) • Finsupp.single (fun _ => 1) 1, by simp⟩
  obtain ⟨G1, hG1⟩ := exists_freeLift_along (G0.comp (d 0)) (barBdry G 0) fun i =>
    bar_exact_zero (by rw [GLinearMap.comp_apply, hG0]; exact (hε_exact _).mpr ⟨_, rfl⟩)
  obtain ⟨G2, hG2⟩ := exists_freeLift_along (G1.comp (d 1)) (barBdry G 1) fun i =>
    bar_exact_succ (by rw [GLinearMap.comp_apply, hG1, GLinearMap.comp_apply, hd, map_zero])
  obtain ⟨G3, hG3⟩ := exists_prodLift_along (G2.comp dR2) (barBdry G 2)
    (fun i => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG2, GLinearMap.comp_apply, hdR12, map_zero]))
    (fun w => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG2, GLinearMap.comp_apply, hdR12, map_zero]))
  obtain ⟨G4, hG4⟩ := exists_prodLift_along (G3.comp dR3) (barBdry G 3)
    (fun i => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG3, GLinearMap.comp_apply, hdR23, map_zero]))
    (fun w => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG3, GLinearMap.comp_apply, hdR23, map_zero]))
  obtain ⟨G5, hG5⟩ := exists_prodLift_along (G4.comp dR4) (barBdry G 4)
    (fun i => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG4, GLinearMap.comp_apply, hdR34, map_zero]))
    (fun w => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG4, GLinearMap.comp_apply, hdR34, map_zero]))
  obtain ⟨G6, hG6⟩ := exists_prodLift_along (G5.comp dR5) (barBdry G 5)
    (fun i => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG5, GLinearMap.comp_apply, hdR45, map_zero]))
    (fun w => bar_exact_succ
      (by rw [GLinearMap.comp_apply, hG5, GLinearMap.comp_apply, hdR45, map_zero]))
  obtain ⟨H0, hH0⟩ := exists_freeLift_along
    (GLinearMap.sub (f0.comp G0) (GLinearMap.id G _)) (d 0) fun i =>
    (hε_exact _).mp (by
      rw [GLinearMap.sub_apply, GLinearMap.comp_apply, GLinearMap.id_apply, map_sub, hf0, hG0,
        sub_self])
  obtain ⟨H1, hH1'⟩ := exists_freeLift_along
    (GLinearMap.sub (GLinearMap.sub (f1.comp G1) (GLinearMap.id G _)) (H0.comp (d 0))) (d 1)
    fun i =>
    hH1 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hf1, hH0, hG1]
      abel)
  obtain ⟨H2, hH2'⟩ := exists_freeLift_along
    (GLinearMap.sub (GLinearMap.sub (f2.comp G2) (GLinearMap.id G _)) (H1.comp (d 1))) dR2
    fun i =>
    hR_ex2 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hf2, hH1', hG2, hd, map_zero]
      abel)
  obtain ⟨H3, hH3'⟩ := exists_prodLift_along
    (GLinearMap.sub (GLinearMap.sub (F3.comp G3) (GLinearMap.id G _)) (H2.comp dR2)) dR3
    (fun i => hR_ex3 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF3, hH2', hG3, hdR12, map_zero]
      abel))
    (fun w => hR_ex3 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF3, hH2', hG3, hdR12, map_zero]
      abel))
  obtain ⟨H4, hH4'⟩ := exists_prodLift_along
    (GLinearMap.sub (GLinearMap.sub (F4.comp G4) (GLinearMap.id G _)) (H3.comp dR3)) dR4
    (fun i => hR_ex4 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF4, hH3', hG4, hdR23, map_zero]
      abel))
    (fun w => hR_ex4 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF4, hH3', hG4, hdR23, map_zero]
      abel))
  obtain ⟨H5, hH5'⟩ := exists_prodLift_along
    (GLinearMap.sub (GLinearMap.sub (F5.comp G5) (GLinearMap.id G _)) (H4.comp dR4)) dR5
    (fun i => hR_ex5 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF5, hH4', hG5, hdR34, map_zero]
      abel))
    (fun w => hR_ex5 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF5, hH4', hG5, hdR34, map_zero]
      abel))
  obtain ⟨H6, hH6'⟩ := exists_prodLift_along
    (GLinearMap.sub (GLinearMap.sub (F6.comp G6) (GLinearMap.id G _)) (H5.comp dR5)) dR6
    (fun i => hR_ex6 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF6, hH5', hG6, hdR45, map_zero]
      abel))
    (fun w => hR_ex6 _ (by
      simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub,
        hF6, hH5', hG6, hdR45, map_zero]
      abel))
  -- Cocycle Θ := (c, b) ↦ ξ b on R_6
  let Θ : GInvForm G (FreeGMod G (I 6) × BarMod G 3) :=
    { toLinearMap := ξ.toLinearMap.comp (LinearMap.snd ℚ _ _)
      map_gsmul' := fun g ⟨_, b⟩ => ξ.map_gsmul g b }
  have hΘ_coc : ∀ y, Θ (dR6 y) = 0 := fun ⟨_, b⟩ => by
    change ξ (- barBdry G 3 b) = 0
    rw [map_neg, hξ_coc, neg_zero]
  obtain ⟨η, hη⟩ := cupProd_3_self_is_cobdry ξ hξ_coc
  let Φ : GInvForm G (FreeGMod G (I 5) × BarMod G 2) :=
    GInvForm.sub (η.comp G5) (Θ.comp H5)
  have hΘ_eq : ∀ x, Θ x = Φ (dR5 x) := by
    intro x
    have h6 := congrArg Θ (hH6' x)
    rw [hΘ_coc] at h6
    simp only [GLinearMap.sub_apply, GLinearMap.id_apply, GLinearMap.comp_apply, map_sub] at h6
    have hF6G6 : Θ (F6 (G6 x)) = η (G5 (dR5 x)) := by
      change ξ (slantMap ξ 3 (G6 x)) = _
      rw [ξ_slantMap_three, hη, hG6, GLinearMap.comp_apply]
    rw [hF6G6] at h6
    rw [GInvForm.sub_apply, GInvForm.comp_apply, GInvForm.comp_apply]
    linarith
  let α5 : GInvForm G (FreeGMod G (I 5)) :=
    { toLinearMap := Φ.toLinearMap.comp (LinearMap.inl ℚ _ _)
      map_gsmul' := fun g c => by
        have h := Φ.map_gsmul g (c, 0)
        change Φ (g • c, g • (0 : BarMod G 2)) = Φ (c, 0) at h
        rw [smul_zero] at h
        exact h }
  let β2 : BarCochain G 2 :=
    { toLinearMap := Φ.toLinearMap.comp (LinearMap.inr ℚ _ _)
      map_gsmul' := fun g b => by
        have h := Φ.map_gsmul g (0, b)
        change Φ (g • (0 : FreeGMod G (I 5)), g • b) = Φ (0, b) at h
        rw [smul_zero] at h
        exact h }
  have hΦ_split : ∀ c b, Φ (c, b) = α5 c + β2 b := by
    intro c b
    change Φ (c, b) = Φ (c, 0) + Φ (0, b)
    rw [← map_add]; congr 1; exact Prod.ext (add_zero c).symm (zero_add b).symm
  have hα5_coc : ∀ w, α5 (d 5 w) = 0 := by
    intro w
    have := hΘ_eq (w, 0)
    change ξ 0 = Φ (d 5 w + u3 0, - barBdry G 2 0) at this
    simp only [map_zero, add_zero, neg_zero] at this
    exact this.symm
  obtain ⟨γ4, hγ4⟩ := hCoh5 α5 hα5_coc
  apply hξ_nontriv
  refine ⟨GInvForm.sub (γ4.comp u2) β2, fun b => ?_⟩
  have h := hΘ_eq (0, b)
  change ξ b = Φ (d 5 0 + u3 b, - barBdry G 2 b) at h
  rw [map_zero, zero_add, hΦ_split, hγ4, hu3, GLinearMap.comp_apply, map_neg] at h
  rw [GInvForm.sub_apply, GInvForm.comp_apply, sub_eq_add_neg]
  exact h

end

end MO251620Alg

/-! ### Part 4: Bridge from `TopLocSys` / `Alex6` to `FreeGMod` and final disproof -/

namespace MO251620Glue

open CategoryTheory OMA.S_mo_251620 MO251620Proof MO251620Alex MO251620Alg

noncomputable section

private lemma dfinsupp_single_eq {ι : Type*} {β : ι → Type*} [∀ i, AddZeroClass (β i)]
    (d1 d2 : DecidableEq ι) (i : ι) (b : β i) :
    @DFinsupp.single ι β _ d1 i b = @DFinsupp.single ι β _ d2 i b := by
  ext j; by_cases h : i = j <;> simp [DFinsupp.single_apply, h]

/-! #### Bridge `SingChain X n ≃+ localChain ⟨X, constSys X ℚ⟩ n` -/

private def singToLocalConst (X : TopCat.{0}) (n : ℕ) :
    SingChain X n →+ localChain ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n :=
  Finsupp.liftAddHom fun σ =>
    DFinsupp.singleAddHom
      (fun τ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
        ((constSys X (AddCommGrpCat.of ℚ)).obj ⟨τ (stdSimplex.vertex 0)⟩ : Type)) σ

private def localConstToSing (X : TopCat.{0}) (n : ℕ) :
    localChain ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n →+ SingChain X n :=
  DFinsupp.liftAddHom fun σ => Finsupp.singleAddHom σ

private lemma singToLocalConst_single (X : TopCat.{0}) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (q : ℚ) :
    singToLocalConst X n (Finsupp.single σ q) =
      DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := constSys X (AddCommGrpCat.of ℚ) } : TopLocSys).space) =>
          (({ space := X, sys := constSys X (AddCommGrpCat.of ℚ) } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σ q := by
  rw [singToLocalConst, Finsupp.liftAddHom_apply_single, DFinsupp.singleAddHom_apply]

private lemma localConstToSing_single (X : TopCat.{0}) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (q : ℚ) :
    localConstToSing X n
      (DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := constSys X (AddCommGrpCat.of ℚ) } : TopLocSys).space) =>
          (({ space := X, sys := constSys X (AddCommGrpCat.of ℚ) } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σ q) =
      Finsupp.single σ q := by
  rw [localConstToSing, DFinsupp.liftAddHom_apply_single, Finsupp.singleAddHom_apply]

private lemma localConstToSing_singToLocalConst (X : TopCat.{0}) (n : ℕ) (x : SingChain X n) :
    localConstToSing X n (singToLocalConst X n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, iha, ihb]
  | single σ q => rw [singToLocalConst_single, localConstToSing_single]

private lemma singToLocalConst_localConstToSing (X : TopCat.{0}) (n : ℕ)
    (x : localChain ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n) :
    singToLocalConst X n (localConstToSing X n x) = x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ q r _ _ ih =>
    rw [map_add, map_add, ih]
    congr 1
    rw [localConstToSing_single, singToLocalConst_single]

private lemma singToLocalConst_bdry (X : TopCat.{0}) (n : ℕ) (x : SingChain X (n + 1)) :
    localBoundary ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n (singToLocalConst X (n + 1) x) =
      singToLocalConst X n (singBdry X n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single σ q =>
    rw [singBdry_single, Fin.sum_univ_succ, smul_add, map_add, Finset.smul_sum, map_sum,
      singToLocalConst_single, localBoundary_single]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        singToLocalConst_single]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Finsupp.smul_single, smul_eq_mul, mul_one, singToLocalConst_single]
      ext τ
      by_cases h : σ.comp (faceMap n j.succ) = τ
      · subst h
        simp only [DFinsupp.zsmul_apply, DFinsupp.single_eq_same, zsmul_eq_mul]
        simp [mul_comm]
      · simp [DFinsupp.single_apply, h]

private lemma localConstToSing_bdry (X : TopCat.{0}) (n : ℕ)
    (x : localChain ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ (n + 1)) :
    singBdry X n (localConstToSing X (n + 1) x) =
      localConstToSing X n (localBoundary ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ n x) := by
  rw [← localConstToSing_singToLocalConst X n (singBdry X n _),
    ← singToLocalConst_bdry, singToLocalConst_localConstToSing]

/-! #### Loop group `LoopG X e0` and free `ℚ[G]`-module bridge -/

private abbrev LoopG (X : Type) [TopologicalSpace X] (e0 : X) : Type :=
  Path.Homotopic.Quotient e0 e0

private instance instGroupLoopG (X : Type) [TopologicalSpace X] (e0 : X) :
    Group (LoopG X e0) where
  mul g h := g.trans h
  one := Path.Homotopic.Quotient.refl e0
  inv g := g.symm
  mul_assoc a b c := Path.Homotopic.Quotient.trans_assoc a b c
  one_mul a := Path.Homotopic.Quotient.refl_trans a
  mul_one a := Path.Homotopic.Quotient.trans_refl a
  inv_mul_cancel a := Path.Homotopic.Quotient.symm_trans a

private abbrev SimpIdx (X : TopCat.{0}) (n : ℕ) : Type :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

private def basePath (X : TopCat.{0}) [PathConnectedSpace X] (e0 x : X) :
    Path.Homotopic.Quotient e0 x :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e0 x)

private def freeChainToMod (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ) :
    localChain ⟨X, freeQSys X e0⟩ n →+ FreeGMod (LoopG X e0) (SimpIdx X n) :=
  DFinsupp.liftAddHom fun σ =>
    Finsupp.liftAddHom fun α =>
      Finsupp.singleAddHom (σ, α.trans (basePath X e0 (σ (stdSimplex.vertex 0))).symm)

private def modToFreeChain (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ) :
    FreeGMod (LoopG X e0) (SimpIdx X n) →+ localChain ⟨X, freeQSys X e0⟩ n :=
  Finsupp.liftAddHom fun p : SimpIdx X n × LoopG X e0 =>
    (DFinsupp.singleAddHom
      (fun τ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
        ((freeQSys X e0).obj ⟨τ (stdSimplex.vertex 0)⟩ : Type)) p.1).comp
      (Finsupp.singleAddHom (p.2.trans (basePath X e0 (p.1 (stdSimplex.vertex 0)))))

private lemma freeChainToMod_single (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (σ : SimpIdx X n) (α : Path.Homotopic.Quotient e0 (σ (stdSimplex.vertex 0))) (q : ℚ) :
    freeChainToMod X e0 n
      (DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := freeQSys X e0 } : TopLocSys).space) =>
          (({ space := X, sys := freeQSys X e0 } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σ (Finsupp.single α q)) =
      Finsupp.single (σ, α.trans (basePath X e0 (σ (stdSimplex.vertex 0))).symm) q := by
  rw [freeChainToMod, DFinsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
    Finsupp.singleAddHom_apply]

private lemma modToFreeChain_single (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (σ : SimpIdx X n) (g : LoopG X e0) (q : ℚ) :
    modToFreeChain X e0 n (Finsupp.single (σ, g) q) =
      DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := freeQSys X e0 } : TopLocSys).space) =>
          (({ space := X, sys := freeQSys X e0 } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σ (Finsupp.single (g.trans (basePath X e0 (σ (stdSimplex.vertex 0)))) q) := by
  rw [modToFreeChain, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
    Finsupp.singleAddHom_apply, DFinsupp.singleAddHom_apply]

private lemma freeChainToMod_modToFreeChain (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X)
    (n : ℕ) (x : FreeGMod (LoopG X e0) (SimpIdx X n)) :
    freeChainToMod X e0 n (modToFreeChain X e0 n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, iha, ihb]
  | single p q =>
    rcases p with ⟨σ, g⟩
    rw [modToFreeChain_single, freeChainToMod_single,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

private lemma modToFreeChain_freeChainToMod (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X)
    (n : ℕ) (x : localChain ⟨X, freeQSys X e0⟩ n) :
    modToFreeChain X e0 n (freeChainToMod X e0 n x) = x := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ u r _ hu ih =>
    clear hu
    rw [map_add, map_add, ih]
    congr 1
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u1 u2 ih1 ih2 =>
      rw [DFinsupp.single_add, map_add, map_add, ih1, ih2]
    | single α q =>
      rw [freeChainToMod_single, modToFreeChain_single,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]

private def face0Loop (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (σ : SimpIdx X (n + 1)) : LoopG X e0 :=
  let p0 : Path.Homotopic.Quotient (σ (stdSimplex.vertex 0))
      ((σ.comp (faceMap n 0)) (stdSimplex.vertex 0)) :=
    FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
      eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
        ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
          (congrArg stdSimplex.vertex
            ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm)
  ((basePath X e0 (σ (stdSimplex.vertex 0))).trans p0).trans
    (basePath X e0 ((σ.comp (faceMap n 0)) (stdSimplex.vertex 0))).symm

private def faceSuccLoop (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (σ : SimpIdx X (n + 1)) (j : Fin (n + 1)) : LoopG X e0 :=
  let pj : Path.Homotopic.Quotient (σ (stdSimplex.vertex 0))
      ((σ.comp (faceMap n j.succ)) (stdSimplex.vertex 0)) :=
    eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
      ((stdSimplex.map_vertex j.succ.succAbove 0).trans
        (congrArg stdSimplex.vertex
          (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm)
  ((basePath X e0 (σ (stdSimplex.vertex 0))).trans pj).trans
    (basePath X e0 ((σ.comp (faceMap n j.succ)) (stdSimplex.vertex 0))).symm

private lemma freeChainToMod_map_single (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    {x : X} (τ : SimpIdx X n) (p : Path.Homotopic.Quotient x (τ (stdSimplex.vertex 0)))
    (g : LoopG X e0) (q : ℚ) :
    freeChainToMod X e0 n
      (DFinsupp.single
        (β := fun τ' : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := freeQSys X e0 } : TopLocSys).space) =>
          (({ space := X, sys := freeQSys X e0 } : TopLocSys).sys.obj
            ⟨τ' (stdSimplex.vertex 0)⟩ : Type))
        τ (((freeQSys X e0).map p).hom (Finsupp.single (g.trans (basePath X e0 x)) q))) =
      Finsupp.single (τ, g * (((basePath X e0 x).trans p).trans
        (basePath X e0 (τ (stdSimplex.vertex 0))).symm : LoopG X e0)) q := by
  have hmap : ((freeQSys X e0).map p).hom (Finsupp.single (g.trans (basePath X e0 x)) q) =
      Finsupp.single ((g.trans (basePath X e0 x)).trans p) q := Finsupp.mapDomain_single
  rw [hmap, freeChainToMod_single]
  congr 1
  refine Prod.ext rfl ?_
  change ((g.trans (basePath X e0 x)).trans p).trans _ =
    g.trans (((basePath X e0 x).trans p).trans _)
  simp only [Path.Homotopic.Quotient.trans_assoc]

private lemma freeChainToMod_bdry_single (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X)
    (n : ℕ) (σ : SimpIdx X (n + 1)) (g : LoopG X e0) (q : ℚ) :
    freeChainToMod X e0 n
      (localBoundary ⟨X, freeQSys X e0⟩ n
        (modToFreeChain X e0 (n + 1) (Finsupp.single (σ, g) q))) =
      Finsupp.single (σ.comp (faceMap n 0), g * face0Loop X e0 n σ) q +
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + 1)) •
        Finsupp.single (σ.comp (faceMap n j.succ), g * faceSuccLoop X e0 n σ j) q := by
  let p0 : Path.Homotopic.Quotient (σ (stdSimplex.vertex 0))
      ((σ.comp (faceMap n 0)) (stdSimplex.vertex 0)) :=
    FundamentalGroupoid.fromPath (Quotient.mk'' ((edge01StdPath n).map σ.continuous)) ≫
      eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
        ((stdSimplex.map_vertex (Fin.succAbove (0 : Fin (n + 2))) 0).trans
          (congrArg stdSimplex.vertex
            ((congrFun Fin.succAbove_zero 0).trans Fin.succ_zero_eq_one))).symm)
  let pj (j : Fin (n + 1)) : Path.Homotopic.Quotient (σ (stdSimplex.vertex 0))
      ((σ.comp (faceMap n j.succ)) (stdSimplex.vertex 0)) :=
    eqToHom (congrArg (fun v => FundamentalGroupoid.mk (σ v))
      ((stdSimplex.map_vertex j.succ.succAbove 0).trans
        (congrArg stdSimplex.vertex
          (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)))).symm)
  rw [modToFreeChain_single, localBoundary_single, map_add, map_sum]
  congr 1
  · exact freeChainToMod_map_single X e0 n (σ.comp (faceMap n 0)) p0 g q
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact (map_zsmul _ _ _).trans
      (congrArg _ (freeChainToMod_map_single X e0 n (σ.comp (faceMap n j.succ)) (pj j) g q))

private def dFree (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ) :
    GLinearMap (LoopG X e0)
      (FreeGMod (LoopG X e0) (SimpIdx X (n + 1)))
      (FreeGMod (LoopG X e0) (SimpIdx X n)) :=
  freeLift fun σ =>
    freeChainToMod X e0 n
      (localBoundary ⟨X, freeQSys X e0⟩ n
        (modToFreeChain X e0 (n + 1) (Finsupp.single (σ, 1) 1)))

private lemma gsmul_zsmul_single {G I : Type} [Group G] (g : G) (q : ℚ) (z : ℤ) (τ : I) (h : G) :
    q • (g • (z • (Finsupp.single (τ, h) (1 : ℚ) : FreeGMod G I))) =
      z • (Finsupp.single (τ, g * h) q : FreeGMod G I) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    Finsupp.smul_single, FreeGMod.gsmul_single, Finsupp.smul_single, Finsupp.smul_single,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

private lemma dFree_eq (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (x : FreeGMod (LoopG X e0) (SimpIdx X (n + 1))) :
    dFree X e0 n x =
      freeChainToMod X e0 n (localBoundary ⟨X,
        freeQSys X e0⟩ n (modToFreeChain X e0 (n + 1) x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single p q =>
    rcases p with ⟨σ, g⟩
    rw [dFree, freeLift_single, freeChainToMod_bdry_single X e0 n σ 1 1,
      freeChainToMod_bdry_single X e0 n σ g q]
    simp only [one_mul, smul_add, Finset.smul_sum]
    congr 1
    · rw [FreeGMod.gsmul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact gsmul_zsmul_single g q ((-1 : ℤ) ^ (j.val + 1)) (σ.comp (faceMap n j.succ)) _

private lemma dFree_dFree (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (x : FreeGMod (LoopG X e0) (SimpIdx X (n + 2))) :
    dFree X e0 n (dFree X e0 (n + 1) x) = 0 := by
  rw [dFree_eq, dFree_eq, modToFreeChain_freeChainToMod, localBoundary_localBoundary, map_zero]

/-! #### Coinvariant projection `projQ`, section `secQ`, and augmentation `εFree` -/

private def projQ (X : TopCat.{0}) (e0 : X) (n : ℕ) :
    FreeGMod (LoopG X e0) (SimpIdx X n) →ₗ[ℚ] SingChain X n :=
  Finsupp.lmapDomain ℚ ℚ (fun p : SimpIdx X n × LoopG X e0 => p.1)

private lemma projQ_single (X : TopCat.{0}) (e0 : X) (n : ℕ)
    (σ : SimpIdx X n) (g : LoopG X e0) (q : ℚ) :
    projQ X e0 n (Finsupp.single (σ, g) q) = Finsupp.single σ q :=
  Finsupp.mapDomain_single

private lemma projQ_gsmul (X : TopCat.{0}) (e0 : X) (n : ℕ)
    (g : LoopG X e0) (x : FreeGMod (LoopG X e0) (SimpIdx X n)) :
    projQ X e0 n (g • x) = projQ X e0 n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [smul_add, map_add, map_add, iha, ihb]
  | single p q =>
    rcases p with ⟨σ, h⟩
    rw [FreeGMod.gsmul_single, projQ_single, projQ_single]

private lemma projQ_zsmul_single (X : TopCat.{0}) (e0 : X) (n : ℕ)
    (z : ℤ) (τ : SimpIdx X n) (h : LoopG X e0) (q : ℚ) :
    projQ X e0 n (z • (Finsupp.single (τ, h) q : FreeGMod (LoopG X e0) (SimpIdx X n))) =
      q • ((z : ℚ) • Finsupp.single τ (1 : ℚ)) := by
  rw [map_zsmul, projQ_single, ← Int.cast_smul_eq_zsmul ℚ]
  simp [Finsupp.smul_single, smul_eq_mul, mul_comm]

private lemma projQ_dFree (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (n : ℕ)
    (x : FreeGMod (LoopG X e0) (SimpIdx X (n + 1))) :
    projQ X e0 n (dFree X e0 n x) = singBdry X n (projQ X e0 (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single p q =>
    rcases p with ⟨σ, g⟩
    rw [projQ_single, singBdry_single, Fin.sum_univ_succ, smul_add, Finset.smul_sum,
      dFree_eq, freeChainToMod_bdry_single, map_add, map_sum, projQ_single]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : (((-1 : ℤ) ^ (j.val + 1) : ℤ) : ℚ) = (-1 : ℚ) ^ (j.succ.val) := by
        simp [Fin.val_succ]
      rw [← hcast]
      exact projQ_zsmul_single X e0 n ((-1 : ℤ) ^ (j.val + 1)) (σ.comp (faceMap n j.succ)) _ q

private def secQ (X : TopCat.{0}) (e0 : X) (n : ℕ) :
    SingChain X n →ₗ[ℚ] FreeGMod (LoopG X e0) (SimpIdx X n) :=
  Finsupp.lmapDomain ℚ ℚ (fun σ : SimpIdx X n => (σ, (1 : LoopG X e0)))

private lemma secQ_single (X : TopCat.{0}) (e0 : X) (n : ℕ) (σ : SimpIdx X n) (q : ℚ) :
    secQ X e0 n (Finsupp.single σ q) = Finsupp.single (σ, 1) q :=
  Finsupp.mapDomain_single

private lemma projQ_secQ (X : TopCat.{0}) (e0 : X) (n : ℕ) (y : SingChain X n) :
    projQ X e0 n (secQ X e0 n y) = y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, iha, ihb]
  | single σ q => rw [secQ_single, projQ_single]

private def εFree (X : TopCat.{0}) (e0 : X) :
    GInvForm (LoopG X e0) (FreeGMod (LoopG X e0) (SimpIdx X 0)) where
  toLinearMap := (singAug X).comp (projQ X e0 0)
  map_gsmul' g m := by
    change singAug X (projQ X e0 0 (g • m)) = singAug X (projQ X e0 0 m)
    rw [projQ_gsmul]

private lemma εFree_dFree (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X)
    (y : FreeGMod (LoopG X e0) (SimpIdx X 1)) :
    εFree X e0 (dFree X e0 0 y) = 0 := by
  change singAug X (projQ X e0 0 (dFree X e0 0 y)) = 0
  rw [projQ_dFree, singAug_singBdry]

/-! #### Cohomology vanishing `H^{k+1}(G; ℚ) = 0` from `H_{k+1}(X; ℚ) = 0` -/

private lemma coh_zero_of_HnQ (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X) (k : ℕ)
    (hHnQ : localCycles ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ (k + 1) ≤
      localBoundaries ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ (k + 1))
    (ψ : GInvForm (LoopG X e0) (FreeGMod (LoopG X e0) (SimpIdx X (k + 1))))
    (hψ : ∀ w, ψ (dFree X e0 (k + 1) w) = 0) :
    ∃ φ : GInvForm (LoopG X e0) (FreeGMod (LoopG X e0) (SimpIdx X k)),
      ∀ x, ψ x = φ (dFree X e0 k x) := by
  let ψS : SingChain X (k + 1) →ₗ[ℚ] ℚ := ψ.toLinearMap.comp (secQ X e0 (k + 1))
  have hψ_fac : ∀ x : FreeGMod (LoopG X e0) (SimpIdx X (k + 1)),
      ψ x = ψS (projQ X e0 (k + 1) x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | single p q =>
      rcases p with ⟨σ, g⟩
      have hs : (Finsupp.single (σ, g) q : FreeGMod (LoopG X e0) (SimpIdx X (k + 1))) =
          g • Finsupp.single (σ, 1) q := by
        rw [FreeGMod.gsmul_single, mul_one]
      rw [hs, GInvForm.map_gsmul, projQ_gsmul, projQ_single]
      change ψ (Finsupp.single (σ, 1) q) = ψ (secQ X e0 (k + 1) (Finsupp.single σ q))
      rw [secQ_single]
  have hψS_ker : ∀ u : SingChain X (k + 1), singBdry X k u = 0 → ψS u = 0 := by
    intro u hu
    have hcyc : singToLocalConst X (k + 1) u ∈
        localCycles ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ (k + 1) := by
      change localBoundary ⟨X, constSys X (AddCommGrpCat.of ℚ)⟩ k _ = 0
      rw [singToLocalConst_bdry, hu, map_zero]
    obtain ⟨v, hv⟩ := hHnQ hcyc
    let vS : SingChain X (k + 2) := localConstToSing X (k + 2) v
    have hvS : singBdry X (k + 1) vS = u := by
      dsimp only [vS]
      rw [localConstToSing_bdry, hv, localConstToSing_singToLocalConst]
    rw [← hvS, ← projQ_secQ X e0 (k + 2) vS, ← projQ_dFree, ← hψ_fac]
    exact hψ (secQ X e0 (k + 2) vS)
  let R : Submodule ℚ (SingChain X k) := LinearMap.range (singBdry X k)
  have hf0_wd : ∀ {u1 u2 : SingChain X (k + 1)},
      singBdry X k u1 = singBdry X k u2 → ψS u1 = ψS u2 := by
    intro u1 u2 heq
    have hsub : singBdry X k (u1 - u2) = 0 := by rw [map_sub, heq, sub_self]
    have h0 := hψS_ker (u1 - u2) hsub
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let f0 : R →ₗ[ℚ] ℚ :=
    { toFun := fun y => ψS (Classical.choose y.2)
      map_add' := fun y1 y2 => by
        have h1 := Classical.choose_spec y1.2
        have h2 := Classical.choose_spec y2.2
        have h12 := Classical.choose_spec (y1 + y2).2
        have heq : singBdry X k (Classical.choose (y1 + y2).2) =
            singBdry X k (Classical.choose y1.2 + Classical.choose y2.2) := by
          rw [map_add, h1, h2]; exact h12
        rw [hf0_wd heq, map_add]
      map_smul' := fun r y => by
        have hy := Classical.choose_spec y.2
        have hry := Classical.choose_spec (r • y).2
        have heq : singBdry X k (Classical.choose (r • y).2) =
            singBdry X k (r • Classical.choose y.2) := by
          rw [map_smul, hy]; exact hry
        rw [hf0_wd heq, map_smul]; rfl }
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl R
  let φS : SingChain X k →ₗ[ℚ] ℚ := f0.comp (R.projectionOnto T hT)
  refine ⟨⟨φS.comp (projQ X e0 k), fun g m => by
    change φS (projQ X e0 k (g • m)) = φS (projQ X e0 k m)
    rw [projQ_gsmul]⟩, fun x => ?_⟩
  rw [hψ_fac x]
  change ψS (projQ X e0 (k + 1) x) = φS (projQ X e0 k (dFree X e0 k x))
  rw [projQ_dFree]
  dsimp only [φS, LinearMap.comp_apply]
  have hmem : singBdry X k (projQ X e0 (k + 1) x) ∈ R := ⟨projQ X e0 (k + 1) x, rfl⟩
  rw [Submodule.projectionOnto_apply_of_mem_left hT hmem]
  exact (hf0_wd (Classical.choose_spec hmem)).symm

/-! #### Triviality of every `χ : LoopG X e0 →* ℚˣ` from `H_1(X; ℤ) = 0` -/

private lemma hom_units_trivial_of_H1Z (X : TopCat.{0}) [PathConnectedSpace X] (e0 : X)
    (hH1Z : localCycles ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 ≤
      localBoundaries ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1)
    (χ : LoopG X e0 →* ℚˣ) (g : LoopG X e0) :
    χ g = 1 := by
  let loop1 (σ : C(stdSimplex ℝ (Fin 2), X)) : LoopG X e0 :=
    (basePath X e0 (σ (stdSimplex.vertex 0))).trans
      ((Path.Homotopic.Quotient.mk ((edge01StdPath 0).map σ.continuous)).trans
        (basePath X e0 (σ (stdSimplex.vertex 1))).symm)
  have hloop_cast : ∀ {a b a' b' : X} (ha : a' = a) (hb : b' = b)
      (p : Path.Homotopic.Quotient a b),
      (basePath X e0 a').trans ((p.cast ha hb).trans (basePath X e0 b').symm) =
        (basePath X e0 a).trans (p.trans (basePath X e0 b).symm) := by
    rintro _ _ _ _ rfl rfl p
    simp [Path.Homotopic.Quotient.cast_rfl_rfl]
  let ω : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 →+ Additive ℚˣ :=
    DFinsupp.liftAddHom fun σ =>
      { toFun := fun m : ℤ => m • Additive.ofMul (χ (loop1 σ))
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul _ a b }
  have hω_single : ∀ (σ : C(stdSimplex ℝ (Fin 2), X)) (m : ℤ),
      ω (DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin 2),
            ({ space := X, sys := constSys X (AddCommGrpCat.of ℤ) } : TopLocSys).space) =>
          (({ space := X, sys := constSys X (AddCommGrpCat.of ℤ) } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σ m) =
        m • Additive.ofMul (χ (loop1 σ)) := fun σ m => by
    rw [DFinsupp.liftAddHom_apply_single]; rfl
  have hω_bdry : ∀ z : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 2,
      ω (localBoundary ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 z) = 0 := by
    intro z
    induction z using DFinsupp.induction with
    | h0 => simp
    | ha τ m r _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      rw [localBoundary_single, Fin.sum_univ_two, map_add, map_add, map_zsmul, map_zsmul,
        hω_single, hω_single, hω_single]
      have h00 : (faceMap 1 0) (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
        change stdSimplex.map (Fin.succAbove (0 : Fin 3)) (stdSimplex.vertex 0) = _
        rw [stdSimplex.map_vertex]; rfl
      have h01 : (faceMap 1 0) (stdSimplex.vertex 1) = stdSimplex.vertex 2 := by
        change stdSimplex.map (Fin.succAbove (0 : Fin 3)) (stdSimplex.vertex 1) = _
        rw [stdSimplex.map_vertex]; rfl
      have h10 : (faceMap 1 1) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
        change stdSimplex.map (Fin.succAbove (1 : Fin 3)) (stdSimplex.vertex 0) = _
        rw [stdSimplex.map_vertex]; rfl
      have h11 : (faceMap 1 1) (stdSimplex.vertex 1) = stdSimplex.vertex 2 := by
        change stdSimplex.map (Fin.succAbove (1 : Fin 3)) (stdSimplex.vertex 1) = _
        rw [stdSimplex.map_vertex]; rfl
      have h20 : (faceMap 1 2) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
        change stdSimplex.map (Fin.succAbove (2 : Fin 3)) (stdSimplex.vertex 0) = _
        rw [stdSimplex.map_vertex]; rfl
      have h21 : (faceMap 1 2) (stdSimplex.vertex 1) = stdSimplex.vertex 1 := by
        change stdSimplex.map (Fin.succAbove (2 : Fin 3)) (stdSimplex.vertex 1) = _
        rw [stdSimplex.map_vertex]; rfl
      let ed0 := ((edge01StdPath 0).map (faceMap 1 0).continuous).cast h00.symm h01.symm
      let ed1 := ((edge01StdPath 0).map (faceMap 1 1).continuous).cast h10.symm h11.symm
      let ed2 := ((edge01StdPath 0).map (faceMap 1 2).continuous).cast h20.symm h21.symm
      have hhom_std : Path.Homotopic (ed2.trans ed0) ed1 := stdSimplex_paths_homotopic _ _
      have hhom_τ : (Path.Homotopic.Quotient.mk (ed2.map τ.continuous)).trans
          (Path.Homotopic.Quotient.mk (ed0.map τ.continuous)) =
          Path.Homotopic.Quotient.mk (ed1.map τ.continuous) := by
        have := Path.Homotopic.Quotient.eq.mpr (hhom_std.map τ)
        simpa [Path.map_trans, Path.Homotopic.Quotient.mk_trans] using this
      have hl0 : loop1 (τ.comp (faceMap 1 0)) =
          (basePath X e0 (τ (stdSimplex.vertex 1))).trans
            ((Path.Homotopic.Quotient.mk (ed0.map τ.continuous)).trans
              (basePath X e0 (τ (stdSimplex.vertex 2))).symm) := by
        dsimp only [loop1]
        have hmk :
          Path.Homotopic.Quotient.mk ((edge01StdPath 0).map (τ.comp (faceMap 1 0)).continuous) =
            (Path.Homotopic.Quotient.mk (ed0.map τ.continuous)).cast
              (congrArg τ h00) (congrArg τ h01) := by
          apply congrArg Path.Homotopic.Quotient.mk; ext t; rfl
        rw [hmk]; exact hloop_cast (congrArg τ h00) (congrArg τ h01) _
      have hl1 : loop1 (τ.comp (faceMap 1 1)) =
          (basePath X e0 (τ (stdSimplex.vertex 0))).trans
            ((Path.Homotopic.Quotient.mk (ed1.map τ.continuous)).trans
              (basePath X e0 (τ (stdSimplex.vertex 2))).symm) := by
        dsimp only [loop1]
        have hmk :
          Path.Homotopic.Quotient.mk ((edge01StdPath 0).map (τ.comp (faceMap 1 1)).continuous) =
            (Path.Homotopic.Quotient.mk (ed1.map τ.continuous)).cast
              (congrArg τ h10) (congrArg τ h11) := by
          apply congrArg Path.Homotopic.Quotient.mk; ext t; rfl
        rw [hmk]; exact hloop_cast (congrArg τ h10) (congrArg τ h11) _
      have hl2 : loop1 (τ.comp (faceMap 1 2)) =
          (basePath X e0 (τ (stdSimplex.vertex 0))).trans
            ((Path.Homotopic.Quotient.mk (ed2.map τ.continuous)).trans
              (basePath X e0 (τ (stdSimplex.vertex 1))).symm) := by
        dsimp only [loop1]
        have hmk :
          Path.Homotopic.Quotient.mk ((edge01StdPath 0).map (τ.comp (faceMap 1 2)).continuous) =
            (Path.Homotopic.Quotient.mk (ed2.map τ.continuous)).cast
              (congrArg τ h20) (congrArg τ h21) := by
          apply congrArg Path.Homotopic.Quotient.mk; ext t; rfl
        rw [hmk]; exact hloop_cast (congrArg τ h20) (congrArg τ h21) _
      have hmul : loop1 (τ.comp (faceMap 1 2)) * loop1 (τ.comp (faceMap 1 0)) =
          loop1 (τ.comp (faceMap 1 1)) := by
        rw [hl2, hl0, hl1]
        change ((basePath X e0 _).trans ((Path.Homotopic.Quotient.mk (ed2.map τ.continuous)).trans
          (basePath X e0 _).symm)).trans ((basePath X e0 _).trans
            ((Path.Homotopic.Quotient.mk (ed0.map τ.continuous)).trans (basePath X e0 _).symm)) = _
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (basePath X e0 (τ (stdSimplex.vertex 1))).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (ed2.map τ.continuous)),
          hhom_τ]
      have hchi : Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 0)))) +
          ((-1 : ℤ) • Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 1)))) +
            Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 2))))) = 0 := by
        rw [neg_one_zsmul]
        have h1 : Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 2)))) +
            Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 0)))) =
            Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 1)))) := by
          rw [← ofMul_mul, ← map_mul, hmul]
        rw [← h1]
        abel
      have hsign0 : ((-1 : ℤ) ^ ((0 : Fin 2).val + 1)) = -1 := by decide
      have hsign1 : ((-1 : ℤ) ^ ((1 : Fin 2).val + 1)) = 1 := by decide
      change m • Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 0)))) +
        (((-1 : ℤ) ^ ((0 : Fin 2).val +
          1)) • (m • Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 1))))) +
          ((-1 : ℤ) ^ ((1 : Fin 2).val +
            1)) • (m • Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 2)))))) = 0
      rw [hsign0, hsign1, one_zsmul, neg_one_zsmul, ← zsmul_neg, ← zsmul_add, ← zsmul_add]
      rw [show Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 0)))) +
          (-Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 1)))) +
            Additive.ofMul (χ (loop1 (τ.comp (faceMap 1 2))))) = 0 by
        simpa [neg_one_zsmul] using hchi, smul_zero]
  induction g using Quotient.inductionOn with
  | h δ =>
    let σδ : C(stdSimplex ℝ (Fin 2), X) :=
      ⟨fun w => δ (stdSimplexHomeomorphUnitInterval w),
        δ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩
    have hσ0 : σδ (stdSimplex.vertex 0) = e0 := by
      change δ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = e0
      have h0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 := rfl
      rw [h0, δ.source]
    have hσ1 : σδ (stdSimplex.vertex 1) = e0 := by
      change δ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = e0
      have h1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 := rfl
      rw [h1, δ.target]
    let cδ : localChain ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 :=
      DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin 2),
            ({ space := X, sys := constSys X (AddCommGrpCat.of ℤ) } : TopLocSys).space) =>
          (({ space := X, sys := constSys X (AddCommGrpCat.of ℤ) } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        σδ (1 : ℤ)
    have hcyc : cδ ∈ localCycles ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 1 := by
      change localBoundary ⟨X, constSys X (AddCommGrpCat.of ℤ)⟩ 0 cδ = 0
      dsimp only [cδ]
      rw [localBoundary_single, Fin.sum_univ_one]
      have hface_eq : σδ.comp (faceMap 0 0) = σδ.comp (faceMap 0 1) := by
        apply ContinuousMap.ext; intro u
        have hu : u = stdSimplex.vertex 0 := by
          ext i; fin_cases i; simp
        rw [hu]
        have hf0 : (faceMap 0 0) (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
          change stdSimplex.map (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0) = _
          rw [stdSimplex.map_vertex]; rfl
        have hf1 : (faceMap 0 1) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
          change stdSimplex.map (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0) = _
          rw [stdSimplex.map_vertex]; rfl
        change σδ ((faceMap 0 0) (stdSimplex.vertex 0)) = σδ ((faceMap 0 1) (stdSimplex.vertex 0))
        rw [hf0, hf1, hσ1, hσ0]
      rw [hface_eq]
      simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul]
      exact add_neg_cancel _
    obtain ⟨z, hz⟩ := hH1Z hcyc
    have hω0 : ω cδ = 0 := by rw [← hz]; exact hω_bdry z
    rw [hω_single, one_zsmul] at hω0
    have hpath : (edge01StdPath 0).map σδ.continuous = δ.cast hσ0 hσ1 := by
      ext t
      change δ (stdSimplexHomeomorphUnitInterval
        (stdSimplex.map (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1)
          (stdSimplexHomeomorphUnitInterval.symm t))) = δ t
      have hid : (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1) = id := by
        funext i; fin_cases i <;> rfl
      rw [hid, stdSimplex.map_id_apply, stdSimplexHomeomorphUnitInterval.apply_symm_apply]
    have hloop_eq : loop1 σδ =
        (basePath X e0 e0) * (Path.Homotopic.Quotient.mk δ) * (basePath X e0 e0)⁻¹ := by
      dsimp only [loop1]
      rw [hpath, Path.Homotopic.Quotient.mk_cast, hloop_cast hσ0 hσ1]
      change (basePath X e0 e0).trans ((Path.Homotopic.Quotient.mk δ).trans
        (basePath X e0 e0).symm) =
        ((basePath X e0 e0).trans (Path.Homotopic.Quotient.mk δ)).trans (basePath X e0 e0).symm
      exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    have hchi1 : χ (loop1 σδ) = 1 := by
      simpa using congrArg Additive.toMul hω0
    rw [hloop_eq, map_mul, map_mul, map_inv] at hchi1
    simpa [mul_comm, mul_left_comm, mul_assoc] using hchi1

/-! #### Final disproof of `OMA.S_mo_251620.main` -/

private theorem no_model_structure
    (M : HomotopicalAlgebra.ModelCategory TopLocSys)
    (hW : @HomotopicalAlgebra.weakEquivalences TopLocSys _ M.categoryWithWeakEquivalences =
      localHomologyEquiv) : False := by
  have := alex6_simplyConnected
  obtain ⟨X, e0, φ, hφ, hPC, hH1Z, hHnQ, hEq⟩ :=
    extract_model_space M hW (TopCat.of Alex6) alexP0
  subst hφ
  let G := LoopG X (φ alexP0)
  let F := constToFreeQ alexP0 φ
  let Φ (n : ℕ) : SingChain Alex6 n →+ FreeGMod G (SimpIdx X n) :=
    (freeChainToMod X (φ alexP0) n).comp
      ((localChainMap F n).comp (singToLocalConst (TopCat.of Alex6) n))
  have hΦ_single : ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), Alex6)) (q : ℚ),
      Φ n (Finsupp.single σ q) =
        Finsupp.single (φ.hom.comp σ,
          (Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath alexP0 (σ
              (stdSimplex.vertex 0))))
            φ.hom).trans
            (basePath X (φ alexP0) ((φ.hom.comp σ) (stdSimplex.vertex 0))).symm) q := by
    intro n σ q
    dsimp only [Φ, AddMonoidHom.comp_apply]
    rw [singToLocalConst_single, localChainMap_single]
    let α : Path.Homotopic.Quotient (φ alexP0) ((φ.hom.comp σ) (stdSimplex.vertex 0)) :=
      Path.Homotopic.Quotient.map
        (Quotient.mk'' (PathConnectedSpace.somePath alexP0 (σ (stdSimplex.vertex 0)))) φ.hom
    change freeChainToMod X (φ alexP0) n
      (DFinsupp.single
        (β := fun τ : C(stdSimplex ℝ (Fin (n + 1)),
            ({ space := X, sys := freeQSys X (φ alexP0) } : TopLocSys).space) =>
          (({ space := X, sys := freeQSys X (φ alexP0) } : TopLocSys).sys.obj
            ⟨τ (stdSimplex.vertex 0)⟩ : Type))
        (φ.hom.comp σ) (Finsupp.single α q)) =
      Finsupp.single (φ.hom.comp σ,
        α.trans (basePath X (φ alexP0) ((φ.hom.comp σ) (stdSimplex.vertex 0))).symm) q
    rw [freeChainToMod_single]
  have hΦ_qsmul : ∀ (n : ℕ) (r : ℚ) (x : SingChain Alex6 n), Φ n (r • x) = r • Φ n x := by
    intro n r x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [smul_add, map_add, map_add, smul_add, iha, ihb]
    | single σ q =>
      rw [Finsupp.smul_single, hΦ_single, hΦ_single, Finsupp.smul_single]
  have hΦ_bdry : ∀ (n : ℕ) (x : SingChain Alex6 (n + 1)),
      dFree X (φ alexP0) n (Φ (n + 1) x) = Φ n (singBdry Alex6 n x) := by
    intro n x
    dsimp only [Φ, AddMonoidHom.comp_apply]
    rw [dFree_eq, modToFreeChain_freeChainToMod, localBoundary_comp_chainMap,
      singToLocalConst_bdry]
  have hε_Φ : ∀ x : SingChain Alex6 0, εFree X (φ alexP0) (Φ 0 x) = singAug Alex6 x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | single σ q =>
      rw [hΦ_single, singAug_single]
      dsimp only [εFree, GInvForm.coe_mk, LinearMap.comp_apply]
      rw [projQ_single, singAug_single]
  have hSurj0 : ∀ y : FreeGMod G (SimpIdx X 0),
      ∃ (a : SingChain Alex6 0) (w : FreeGMod G (SimpIdx X 1)),
        dFree X (φ alexP0) 0 w = Φ 0 a - y := by
    intro y
    obtain ⟨x, _, v, hv⟩ := (hEq 0).1 (modToFreeChain X (φ alexP0) 0 y) trivial
    refine ⟨localConstToSing (TopCat.of Alex6) 0 x, freeChainToMod X (φ alexP0) 1 v, ?_⟩
    rw [dFree_eq, modToFreeChain_freeChainToMod, hv, map_sub, freeChainToMod_modToFreeChain]
    dsimp only [Φ, AddMonoidHom.comp_apply]
    rw [singToLocalConst_localConstToSing]
  have hSurjSucc : ∀ (n : ℕ) (y : FreeGMod G (SimpIdx X (n + 1))),
      dFree X (φ alexP0) n y = 0 →
      ∃ (a : SingChain Alex6 (n + 1)), singBdry Alex6 n a = 0 ∧
        ∃ w : FreeGMod G (SimpIdx X (n + 2)), dFree X (φ alexP0) (n + 1) w = Φ (n + 1) a - y := by
    intro n y hy
    have hyc : modToFreeChain X (φ alexP0) (n + 1) y ∈
        localCycles ⟨X, freeQSys X (φ alexP0)⟩ (n + 1) := by
      change localBoundary ⟨X, freeQSys X (φ alexP0)⟩ n
        (modToFreeChain X (φ alexP0) (n + 1) y) = 0
      rw [← modToFreeChain_freeChainToMod X (φ alexP0) n
        (localBoundary ⟨X, freeQSys X (φ alexP0)⟩ n (modToFreeChain X (φ alexP0) (n + 1) y)),
        ← dFree_eq, hy, map_zero]
    obtain ⟨x, hxc, v, hv⟩ := (hEq (n + 1)).1 (modToFreeChain X (φ alexP0) (n + 1) y) hyc
    refine ⟨localConstToSing (TopCat.of Alex6) (n + 1) x, ?_,
      freeChainToMod X (φ alexP0) (n + 2) v, ?_⟩
    · change singBdry (TopCat.of Alex6) n (localConstToSing (TopCat.of Alex6) (n + 1) x) = 0
      have hxc' : localBoundary ⟨TopCat.of Alex6,
          constSys (TopCat.of Alex6) (AddCommGrpCat.of ℚ)⟩ n x = 0 := hxc
      rw [localConstToSing_bdry, hxc', map_zero]
    · rw [dFree_eq, modToFreeChain_freeChainToMod, hv, map_sub, freeChainToMod_modToFreeChain]
      dsimp only [Φ, AddMonoidHom.comp_apply]
      rw [singToLocalConst_localConstToSing]
  have hInjSucc : ∀ (n : ℕ) (a : SingChain Alex6 (n + 1)),
      singBdry Alex6 n a = 0 →
      (∃ w : FreeGMod G (SimpIdx X (n + 2)), dFree X (φ alexP0) (n + 1) w = Φ (n + 1) a) →
      ∃ u : SingChain Alex6 (n + 2), singBdry Alex6 (n + 1) u = a := by
    intro n a ha ⟨w, hw⟩
    have hac : singToLocalConst (TopCat.of Alex6) (n + 1) a ∈
        localCycles ⟨TopCat.of Alex6, constSys (TopCat.of Alex6) (AddCommGrpCat.of ℚ)⟩ (n + 1) := by
      change localBoundary ⟨TopCat.of Alex6, constSys (TopCat.of Alex6) (AddCommGrpCat.of ℚ)⟩ n
        (singToLocalConst (TopCat.of Alex6) (n + 1) a) = 0
      rw [singToLocalConst_bdry, ha, map_zero]
    have hbd : localChainMap F (n + 1) (singToLocalConst (TopCat.of Alex6) (n + 1) a) ∈
        localBoundaries ⟨X, freeQSys X (φ alexP0)⟩ (n + 1) := by
      refine ⟨modToFreeChain X (φ alexP0) (n + 2) w, ?_⟩
      rw [← modToFreeChain_freeChainToMod X (φ alexP0) (n + 1)
        (localBoundary ⟨X, freeQSys X (φ alexP0)⟩ (n + 1)
          (modToFreeChain X (φ alexP0) (n + 2) w)), ← dFree_eq, hw]
      dsimp only [Φ, AddMonoidHom.comp_apply]
      rw [modToFreeChain_freeChainToMod]
    obtain ⟨v, hv⟩ := (hEq (n + 1)).2 (singToLocalConst (TopCat.of Alex6) (n + 1) a) hac hbd
    refine ⟨localConstToSing (TopCat.of Alex6) (n + 2) v, ?_⟩
    change singBdry (TopCat.of Alex6) (n + 1) (localConstToSing (TopCat.of Alex6) (n + 2) v) = a
    rw [localConstToSing_bdry, hv, localConstToSing_singToLocalConst]
  have hε_surj : ∃ c0, εFree X (φ alexP0) c0 = 1 := by
    refine ⟨Finsupp.single (⟨fun _ => φ alexP0, continuous_const⟩, 1) 1, ?_⟩
    dsimp only [εFree, GInvForm.coe_mk, LinearMap.comp_apply]
    rw [projQ_single, singAug_single]
  have hε_exact : ∀ x, εFree X (φ alexP0) x = 0 ↔ ∃ y, dFree X (φ alexP0) 0 y = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, w, hw⟩ := hSurj0 x
      have ha0 : singAug Alex6 a = 0 := by
        rw [← hε_Φ a, show Φ 0 a = dFree X (φ alexP0) 0 w + x by rw [hw]; abel,
          map_add, εFree_dFree, hx, add_zero]
      obtain ⟨u, hu⟩ := (alex6_H0_exact a).mp ha0
      refine ⟨Φ 1 u - w, ?_⟩
      rw [map_sub, hΦ_bdry, hu, hw]; abel
    · rintro ⟨y, rfl⟩
      exact εFree_dFree X (φ alexP0) y
  have hVanish : ∀ (n : ℕ),
      (∀ a : SingChain Alex6 (n + 1), singBdry Alex6 n a = 0 →
        ∃ u : SingChain Alex6 (n + 2), singBdry Alex6 (n + 1) u = a) →
      ∀ y : FreeGMod G (SimpIdx X (n + 1)), dFree X (φ alexP0) n y = 0 →
        ∃ w : FreeGMod G (SimpIdx X (n + 2)), dFree X (φ alexP0) (n + 1) w = y := by
    intro n hA y hy
    obtain ⟨a, ha, w, hw⟩ := hSurjSucc n y hy
    obtain ⟨u, hu⟩ := hA a ha
    refine ⟨Φ (n + 2) u - w, ?_⟩
    rw [map_sub, hΦ_bdry, hu, hw]; abel
  have hH1 := hVanish 0 alex6_H1_zero
  have hH3 := hVanish 2 (alex6_H_ge3_zero 0)
  have hH4 := hVanish 3 (alex6_H_ge3_zero 1)
  have hH5 := hVanish 4 (alex6_H_ge3_zero 2)
  have hH6 := hVanish 5 (alex6_H_ge3_zero 3)
  let q : ∀ y : FreeGMod G (SimpIdx X 2), dFree X (φ alexP0) 1 y = 0 → ℚ := fun y hy =>
    let h := hSurjSucc 1 y hy
    qAlex6 (Classical.choose h) (Classical.choose_spec h).1
  have hq_eq : ∀ {y : FreeGMod G (SimpIdx X 2)} (hy : dFree X (φ alexP0) 1 y = 0)
      {a : SingChain Alex6 2} (ha : singBdry Alex6 1 a = 0)
      (hw : ∃ w, dFree X (φ alexP0) 2 w = Φ 2 a - y),
      q y hy = qAlex6 a ha := by
    intro y hy a ha ⟨w, hw⟩
    let h := hSurjSucc 1 y hy
    let a0 := Classical.choose h
    have ha0 : singBdry Alex6 1 a0 = 0 := (Classical.choose_spec h).1
    obtain ⟨w0, hw0⟩ := (Classical.choose_spec h).2
    have hdiff_b : ∃ u : SingChain Alex6 3, singBdry Alex6 2 u = a0 - a := by
      refine hInjSucc 1 (a0 - a) (by rw [map_sub, ha0, ha, sub_self]) ⟨w0 - w, ?_⟩
      rw [map_sub, hw0, hw, map_sub]; abel
    have h0 : qAlex6 (a0 - a) (by rw [map_sub, ha0, ha, sub_self]) = 0 :=
      (qAlex6_exact (a0 - a) (by rw [map_sub, ha0, ha, sub_self])).mpr hdiff_b
    have hneg : qAlex6 (-a) (by rw [map_neg, ha, neg_zero]) = -qAlex6 a ha := by
      have := qAlex6_smul (-1) a ha; simpa using this
    have hadd := qAlex6_add a0 ha0 (-a) (by rw [map_neg, ha, neg_zero])
    have hsub : qAlex6 (a0 - a) (by rw [map_sub, ha0, ha, sub_self]) =
        qAlex6 a0 ha0 - qAlex6 a ha := by
      simpa [sub_eq_add_neg, hneg] using hadd
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  have hq_add : ∀ x hx y hy,
      q (x + y) (by rw [map_add, hx, hy, add_zero]) = q x hx + q y hy := by
    intro x hx y hy
    let h1 := hSurjSucc 1 x hx
    let h2 := hSurjSucc 1 y hy
    let a1 := Classical.choose h1; have ha1 := (Classical.choose_spec h1).1
    obtain ⟨w1, hw1⟩ := (Classical.choose_spec h1).2
    let a2 := Classical.choose h2; have ha2 := (Classical.choose_spec h2).1
    obtain ⟨w2, hw2⟩ := (Classical.choose_spec h2).2
    have h12 : ∃ w, dFree X (φ alexP0) 2 w = Φ 2 (a1 + a2) - (x + y) :=
      ⟨w1 + w2, by rw [map_add, map_add, hw1, hw2]; abel⟩
    rw [hq_eq (by rw [map_add, hx, hy, add_zero]) (by rw [map_add, ha1, ha2, add_zero]) h12,
      qAlex6_add]
  have hq_qsmul : ∀ (r : ℚ) x hx,
      q (r • x) (by rw [GLinearMap.map_qsmul, hx, smul_zero]) = r * q x hx := by
    intro r x hx
    let h1 := hSurjSucc 1 x hx
    let a1 := Classical.choose h1; have ha1 := (Classical.choose_spec h1).1
    obtain ⟨w1, hw1⟩ := (Classical.choose_spec h1).2
    have hr : ∃ w, dFree X (φ alexP0) 2 w = Φ 2 (r • a1) - r • x :=
      ⟨r • w1, by rw [GLinearMap.map_qsmul, hw1, hΦ_qsmul, smul_sub]⟩
    rw [hq_eq (by rw [GLinearMap.map_qsmul, hx, smul_zero]) (by rw [map_smul, ha1, smul_zero]) hr,
      qAlex6_smul]
  have hq_surj : ∃ (z2 : FreeGMod G (SimpIdx X 2)) (hz2 : dFree X (φ alexP0) 1 z2 = 0),
      q z2 hz2 = 1 := by
    obtain ⟨z, hz, hqz⟩ := qAlex6_surj
    have hz2 : dFree X (φ alexP0) 1 (Φ 2 z) = 0 := by rw [hΦ_bdry, hz, map_zero]
    refine ⟨Φ 2 z, hz2, ?_⟩
    rw [hq_eq hz2 hz ⟨0, by rw [map_zero, sub_self]⟩, hqz]
  have hq_exact : ∀ x hx, q x hx = 0 ↔ ∃ y, dFree X (φ alexP0) 2 y = x := by
    intro x hx
    constructor
    · intro h0
      let h1 := hSurjSucc 1 x hx
      let a1 := Classical.choose h1; have ha1 := (Classical.choose_spec h1).1
      obtain ⟨w1, hw1⟩ := (Classical.choose_spec h1).2
      obtain ⟨u, hu⟩ := (qAlex6_exact a1 ha1).mp h0
      refine ⟨Φ 3 u - w1, ?_⟩
      rw [map_sub, hΦ_bdry, hu, hw1]; abel
    · rintro ⟨w, hw⟩
      have h0 : qAlex6 0 (map_zero (singBdry Alex6 1)) = 0 := by
        have := qAlex6_smul 0 0 (map_zero (singBdry Alex6 1)); simpa using this
      rw [hq_eq hx (map_zero (singBdry Alex6 1))
        ⟨-w, by rw [map_neg, hw, map_zero, zero_sub]⟩, h0]
  have hq_gsmul : ∀ (g : G) x hx,
      q (g • x) (by rw [GLinearMap.map_gsmul, hx, smul_zero]) = q x hx := by
    obtain ⟨z2, hz2, hqz2⟩ := hq_surj
    let χVal (g : G) : ℚ := q (g • z2) (by rw [GLinearMap.map_gsmul, hz2, smul_zero])
    have hq_sub : ∀ x hx y hy,
        q (x - y) (by rw [map_sub, hx, hy, sub_zero]) = q x hx - q y hy := by
      intro x hx y hy
      have hneg : q (-y) (by rw [map_neg, hy, neg_zero]) = -q y hy := by
        have := hq_qsmul (-1) y hy; simpa using this
      have hadd := hq_add x hx (-y) (by rw [map_neg, hy, neg_zero])
      simpa [sub_eq_add_neg, hneg] using hadd
    have hq_mul : ∀ (g : G) (x : FreeGMod G (SimpIdx X 2)) (hx : dFree X (φ alexP0) 1 x = 0),
        q (g • x) (by rw [GLinearMap.map_gsmul, hx, smul_zero]) = χVal g * q x hx := by
      intro g x hx
      let r := q x hx
      have h0_cyc : dFree X (φ alexP0) 1 (x - r • z2) = 0 := by
        rw [map_sub, GLinearMap.map_qsmul, hx, hz2, smul_zero, sub_self]
      have h0 : q (x - r • z2) h0_cyc = 0 := by
        rw [hq_sub x hx (r • z2) (by rw [GLinearMap.map_qsmul, hz2, smul_zero]),
          hq_qsmul r z2 hz2, hqz2, mul_one]
        exact sub_self r
      obtain ⟨y, hy⟩ := (hq_exact (x - r • z2) h0_cyc).mp h0
      have hgy : dFree X (φ alexP0) 2 (g • y) = g • x - r • (g • z2) := by
        rw [GLinearMap.map_gsmul, hy, smul_sub, smul_comm]
      have hgz2 : dFree X (φ alexP0) 1 (g • z2) = 0 := by
        rw [GLinearMap.map_gsmul, hz2, smul_zero]
      have hgx : dFree X (φ alexP0) 1 (g • x) = 0 := by
        rw [GLinearMap.map_gsmul, hx, smul_zero]
      have hsub_cyc : dFree X (φ alexP0) 1 (g • x - r • (g • z2)) = 0 := by
        rw [map_sub, GLinearMap.map_qsmul, hgx, hgz2, smul_zero, sub_self]
      have h0' : q (g • x - r • (g • z2)) hsub_cyc = 0 :=
        (hq_exact (g • x - r • (g • z2)) hsub_cyc).mpr ⟨g • y, hgy⟩
      rw [hq_sub (g • x) hgx (r • (g • z2)) (by rw [GLinearMap.map_qsmul, hgz2, smul_zero]),
        hq_qsmul r (g • z2) hgz2] at h0'
      have := sub_eq_zero.mp h0'
      rw [this, mul_comm]
    have hχ1 : χVal 1 = 1 := by
      dsimp only [χVal]
      have h1 : (1 : G) • z2 = z2 := one_smul G z2
      have hcongr : ∀ {a b : FreeGMod G (SimpIdx X 2)} (he : a = b) (ha) (hb),
          q a ha = q b hb := by rintro _ _ rfl _ _; rfl
      exact (hcongr h1 (by rw [GLinearMap.map_gsmul, hz2, smul_zero]) hz2).trans hqz2
    have hχmul : ∀ g h : G, χVal (g * h) = χVal g * χVal h := by
      intro g h
      have hgh : (g * h) • z2 = g • (h • z2) := mul_smul g h z2
      have hcongr : ∀ {a b : FreeGMod G (SimpIdx X 2)} (he : a = b) (ha) (hb),
          q a ha = q b hb := by rintro _ _ rfl _ _; rfl
      have h1 : χVal (g * h) =
          q (g • (h • z2))
            (by rw [GLinearMap.map_gsmul, GLinearMap.map_gsmul, hz2, smul_zero, smul_zero]) :=
        hcongr hgh (by rw [GLinearMap.map_gsmul, hz2, smul_zero])
          (by rw [GLinearMap.map_gsmul, GLinearMap.map_gsmul, hz2, smul_zero, smul_zero])
      exact h1.trans (hq_mul g (h • z2) (by rw [GLinearMap.map_gsmul, hz2, smul_zero]))
    let χ : G →* ℚˣ :=
      { toFun := fun g =>
          { val := χVal g
            inv := χVal g⁻¹
            val_inv := by rw [← hχmul, mul_inv_cancel, hχ1]
            inv_val := by rw [← hχmul, inv_mul_cancel, hχ1] }
        map_one' := by ext; exact hχ1
        map_mul' := fun g h => by ext; exact hχmul g h }
    intro g x hx
    have htriv : χ g = 1 := hom_units_trivial_of_H1Z X (φ alexP0) hH1Z χ g
    have hval1 : χVal g = 1 := congrArg Units.val htriv
    rw [hq_mul g x hx, hval1, one_mul]
  have hCoh2 := coh_zero_of_HnQ X (φ alexP0) 1 (hHnQ 2 (by decide))
  have hCoh5 := coh_zero_of_HnQ X (φ alexP0) 4 (hHnQ 5 (by decide))
  exact algebraic_no_such_complex G (SimpIdx X) (dFree X (φ alexP0))
    (dFree_dFree X (φ alexP0)) (εFree X (φ alexP0)) hε_surj hε_exact hH1
    q hq_add hq_qsmul hq_gsmul hq_surj hq_exact hH3 hH4 hH5 hH6 hCoh2 hCoh5

end

end MO251620Glue

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251620.main) :=
  fun ⟨M, hW⟩ => MO251620Glue.no_model_structure M hW
