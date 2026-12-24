import OMAStatements.S_mo_425177
import Mathlib.LinearAlgebra.Prod

open CategoryTheory

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_425177.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ C D _ _ _ _ _ _ F G adj S T sc sd cl cr dl dr add smul ha hs
    let H := S.functor ⋙ G
    let L := H ⋙ T.inverse
    let u (A : C) := T.counitIso.app (H.obj A)
    let p (A : C) (Y : D) : (Y ⟶ T.functor.obj (L.obj A)) ≃ₗ[k] (Y ⟶ H.obj A) :=
      { toFun := fun g => g ≫ (u A).hom
        invFun := fun g => g ≫ (u A).inv
        left_inv := by intro g; simp
        right_inv := by intro g; simp
        map_add' := add _
        map_smul' := smul _ }
    let q (A : C) (Y : D) : (Y ⟶ H.obj A) ≃ₗ[k] (F.obj Y ⟶ S.functor.obj A) :=
      { (adj.homEquiv Y (S.functor.obj A)).symm with
        map_add' := ha _ _
        map_smul' := hs _ _ }
    let e (A : C) (Y : D) : (L.obj A ⟶ Y) ≃ₗ[k] (A ⟶ F.obj Y) :=
      (sd _ _).trans ((((p A Y).trans (q A Y)).arrowCongr
        (LinearEquiv.refl k k)).trans (sc A (F.obj Y)).symm)
    have fw (A : C) (Y : D) (g : L.obj A ⟶ Y) (h : F.obj Y ⟶ S.functor.obj A) :
        sc A _ (e A Y g) h =
          sd _ _ g (adj.homEquiv Y _ h ≫ (u A).inv) := by
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rfl
    have bw (A : C) (Y : D) (g : A ⟶ F.obj Y) (h : Y ⟶ T.functor.obj (L.obj A)) :
        sd _ _ ((e A Y).symm g) h =
          sc A _ g ((adj.homEquiv Y _).symm (h ≫ (u A).hom)) := by
      change sd _ _ ((sd _ _).symm _) h = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨Adjunction.mkOfHomEquiv (F := L) (G := F)
      { homEquiv := fun A Y => (e A Y).toEquiv
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := ?_ }⟩
    · intro A' A Y a g
      apply (sd (L.obj A') Y).injective
      apply LinearMap.ext
      intro h
      change sd _ _ ((e A' Y).symm (a ≫ g)) h =
        sd _ _ (L.map a ≫ (e A Y).symm g) h
      rw [bw, cl, dl, bw]
      have nat : T.functor.map (L.map a) ≫ (u A).hom =
          (u A').hom ≫ G.map (S.functor.map a) :=
        T.counitIso.hom.naturality (H.map a)
      rw [Category.assoc, nat, ← Category.assoc, adj.homEquiv_naturality_right_symm]
    · intro A Y Z g b
      apply (sc A (F.obj Z)).injective
      apply LinearMap.ext
      intro h
      change sc _ _ (e A Z (g ≫ b)) h = sc _ _ (e A Y g ≫ F.map b) h
      rw [fw, dr, cr, fw, adj.homEquiv_naturality_left, Category.assoc]
  · intro R _ f hf
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      exact sub_eq_zero.mp (hf _ (by rw [mul_sub, h, sub_self]))
    · intro M _ _ d hd
      refine ⟨fun n => (LinearEquiv.refl R (M n)).prodCongr
        (if n % 2 = 0 then LinearEquiv.neg R else LinearEquiv.refl R (M (n + 1))), ?_⟩
      intro n x
      by_cases h : n % 2 = 0
      · have hn : (n + 1) % 2 ≠ 0 := by omega
        simp [h, hn, hd, sub_eq_add_neg]
      · have hn : (n + 1) % 2 = 0 := by omega
        simp [h, hn, hd, sub_eq_add_neg]
    · intro M N _ _ _ _ h
      let K := LinearMap.ker (f • (LinearMap.id : M →ₗ[R] M))
      have mem (g : N →ₗ[R] M) (x : N) : g x ∈ K := by
        change f • g x = 0
        rw [← map_smul, h, map_zero]
      exact ⟨{
        toFun := fun g => g.codRestrict K (mem g)
        invFun := fun g => K.subtype.comp g
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }⟩
  · intro k _ _
    let π := TrivSqZeroExt.fstHom k k k
    have mul (x : DualNumber k) :
        DualNumber.eps * x = (⟨0, x.fst⟩ : DualNumber k) := by
      apply TrivSqZeroExt.ext
      · exact zero_mul x.fst
      · change (0 : k) * x.snd + (1 : k) * x.fst = x.fst
        simp
    have im (x : DualNumber k) :
        π x = 0 ↔ ∃ y : DualNumber k, DualNumber.eps * y = x := by
      constructor
      · intro h
        refine ⟨⟨x.snd, 0⟩, ?_⟩
        exact (mul ⟨x.snd, 0⟩).trans (TrivSqZeroExt.ext h.symm rfl)
      · rintro ⟨y, rfl⟩
        exact congrArg π (mul y)
    have he : π DualNumber.eps = 0 := rfl
    refine ⟨⟨?_, DualNumber.eps_mul_eps⟩, ?_, ⟨im, fun x => ⟨⟨x, 0⟩, rfl⟩⟩,
      ⟨1, ?_, ?_⟩, ?_, ⟨π, fun r x => map_mul π r x, ?_⟩⟩
    · intro h
      exact one_ne_zero (show (1 : k) = 0 from congrArg TrivSqZeroExt.snd h)
    · intro x
      rw [← im]
      exact ⟨fun h => congrArg TrivSqZeroExt.snd ((mul x).symm.trans h),
        fun h => (mul x).trans (TrivSqZeroExt.ext rfl h)⟩
    · exact (congrArg (· * (1 : k)) he).trans (zero_mul _)
    · rintro ⟨y, hy⟩
      change π DualNumber.eps * y = 1 at hy
      simp [he] at hy
    · intro φ h x
      rw [h]
      exact (congrArg (· * φ x) he).trans (zero_mul _)
    · simp
