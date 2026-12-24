import OMAReductions.R_mo_257917_R1

-- Credit: @GusEllerm

/-!
# Vanishing of Zariski-local étale 1-cocycles for vector groups

Proves `OMA.R_mo_257917_R1.H1`: if `G ≅ 𝔸(Fin r; Base)` with the additive group law
on coordinates, then any étale 1-cocycle `c` over an étale surjection `p : Y ⟶ A`
splits locally on `A` for `[1]`.

Over an affine open `U ⊆ A`, quasi-compactness of `U` and openness of étale maps
yield finitely many affine opens of `Y ×_A U` whose images cover `U`. Their finite
coproduct `W` is affine and `W ⟶ U` is flat, quasi-compact, and surjective, hence
faithfully flat. Contracting the base-changed Amitsur complex and reflecting exactness
via faithful flatness produces a splitting `bS` on `Spec Γ(W, ⊤)`. The adjusted map
`(w, y) ↦ bS(w) + c(w, y)` on `Spec Γ(W, ⊤) ×_U (Y ×_A U)` is independent of `w` by
the cocycle equation and descends to `Y ×_A U` via `EffectiveEpi.desc`.
-/

namespace OMA.P_mo_257917_R1_H1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open OMA.S_mo_257917 (Base times product Cocycle LocallySplit)
open scoped MonoidalCategory

private lemma over_ext {X Y : Over Base} {f g : X ⟶ Y} (h : f.left = g.left) : f = g := by
  ext1
  exact h

private lemma amitsur_h1_zero {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (c : S ⊗[R] S)
    (hc : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S ⊗[R] S) (B := S)) c +
          (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S))
            (AlgHom.id R S)) c =
          (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := S))
            (AlgHom.id R S)) c) :
    ∃ b : S, (b ⊗ₜ[R] (1 : S)) + c = (1 : S) ⊗ₜ[R] b := by
  let iL : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft (R := R) (S := R)
  let iR : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  let d01 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S :=
    Algebra.TensorProduct.includeLeft (R := R) (S := R)
  let d02 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.map iL (AlgHom.id R S)
  let d12 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.map iR (AlgHom.id R S)
  let δ : S →ₗ[R] S ⊗[R] S := iR.toLinearMap - iL.toLinearMap
  let δ₁ : S ⊗[R] S →ₗ[R] (S ⊗[R] S) ⊗[R] S :=
    d01.toLinearMap - d02.toLinearMap + d12.toLinearMap
  have hcomp : δ₁.comp δ = 0 := by
    ext x
    simp [δ, δ₁, d01, d02, d12, iL, iR, TensorProduct.sub_tmul]
  let h : S ⊗[R] (S ⊗[R] S) →ₗ[R] S ⊗[R] S :=
    (LinearMap.mul' R S).rTensor S ∘ₗ (TensorProduct.assoc R S S S).symm.toLinearMap
  let h₁ : S ⊗[R] ((S ⊗[R] S) ⊗[R] S) →ₗ[R] S ⊗[R] (S ⊗[R] S) :=
    (TensorProduct.assoc R S S S).toLinearMap ∘ₗ
      (h.rTensor S ∘ₗ (TensorProduct.assoc R S (S ⊗[R] S) S).symm.toLinearMap)
  have hhomotopy :
      ∀ z : S ⊗[R] (S ⊗[R] S),
        h₁ ((δ₁.lTensor S) z) + (δ.lTensor S) (h z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [← add_add_add_comm, ih₁, ih₂]
    | tmul s u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, map_add]
        rw [← add_add_add_comm, ih₁, ih₂]
      | tmul x y =>
        simp [h, h₁, δ, δ₁, d01, d02, d12, iL, iR, sub_eq_add_neg]
        abel
  have hex_tensor : Function.Exact (δ.lTensor S) (δ₁.lTensor S) := by
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      rw [LinearMap.mem_range]
      refine ⟨h z, ?_⟩
      have := hhomotopy z
      rw [hz, map_zero, zero_add] at this
      exact this
    · intro z hz
      rw [LinearMap.mem_range] at hz
      obtain ⟨w, rfl⟩ := hz
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp]
      simp
  have hex : Function.Exact δ δ₁ :=
    (Module.FaithfullyFlat.lTensor_exact_iff_exact R S δ δ₁).mp hex_tensor
  have hc_ker : δ₁ c = 0 := by
    change d01 c - d02 c + d12 c = 0
    have h1 : d01 c + d12 c = d02 c := hc
    calc d01 c - d02 c + d12 c = (d01 c + d12 c) - d02 c := by abel
      _ = d02 c - d02 c := by rw [h1]
      _ = 0 := sub_self _
  obtain ⟨b, hb⟩ := (hex c).mp hc_ker
  refine ⟨b, ?_⟩
  change (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) = c at hb
  calc (b ⊗ₜ[R] (1 : S)) + c = (b ⊗ₜ[R] (1 : S)) + ((1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S)) := by
        rw [hb]
    _ = (1 : S) ⊗ₜ[R] b := by abel

private lemma eq_of_coord_eq {G : Grp (Over Base)} {r : ℕ}
    (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base)) {T : Over Base} {f g : T ⟶ G.X}
    (h : ∀ i : Fin r,
      (f ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
      (g ≫ e.hom).left.appTop (AffineSpace.coord Base i)) : f = g := by
  have he : f ≫ e.hom = g ≫ e.hom := by
    apply over_ext
    apply AffineSpace.hom_ext
    · exact (f ≫ e.hom).w.trans (g ≫ e.hom).w.symm
    · exact h
  exact (cancel_mono e.hom).mp he

private lemma product_precomp {G : Grp (Over Base)} {T' T : Over Base}
    (k : T' ⟶ T) (x y : T ⟶ G.X) :
    k ≫ product G x y = product G (k ≫ x) (k ≫ y) := by
  simp [product, ← Category.assoc]

private lemma exists_affine_flat_cover {U Y_U : Over Base} [IsAffine U.left]
    (q : Y_U ⟶ U) [Etale q.left] [Surjective q.left] :
    ∃ (W : Scheme) (_ : IsAffine W) (wY : W ⟶ Y_U.left),
      Flat (wY ≫ q.left) ∧ Surjective (wY ≫ q.left) := by
  let 𝒰Y := Y_U.left.affineCover
  have hopen_img : ∀ y : Y_U.left, IsOpen (Set.range (𝒰Y.f (𝒰Y.idx y) ≫ q.left)) := by
    intro y
    have : IsOpenImmersion (𝒰Y.f (𝒰Y.idx y)) := inferInstance
    have : Etale (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := inferInstance
    have : Smooth (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := inferInstance
    have : Flat (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := inferInstance
    have : LocallyOfFinitePresentation (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := inferInstance
    have : UniversallyOpen (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := inferInstance
    exact (𝒰Y.f (𝒰Y.idx y) ≫ q.left).isOpenMap.isOpen_range
  have hcover_U : (Set.univ : Set U.left) ⊆ ⋃ y : Y_U.left, Set.range (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := by
    intro u _
    obtain ⟨y, hy⟩ := ‹Surjective q.left›.surj u
    obtain ⟨v, hv⟩ := 𝒰Y.covers y
    refine Set.mem_iUnion.mpr ⟨y, v, ?_⟩
    change q.left (𝒰Y.f (𝒰Y.idx y) v) = u
    rw [hv, hy]
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y_U.left => Set.range (𝒰Y.f (𝒰Y.idx y) ≫ q.left)) hopen_img hcover_U
  let V : I → Scheme := fun y => 𝒰Y.X (𝒰Y.idx y.1)
  have : ∀ y : I, IsAffine (V y) := fun y => inferInstanceAs (IsAffine (𝒰Y.X (𝒰Y.idx y.1)))
  let W : Scheme := ∐ V
  have hAffW : IsAffine W := inferInstance
  let wY_left : W ⟶ Y_U.left := Sigma.desc fun y => 𝒰Y.f (𝒰Y.idx y.1)
  have hFlat_wY : Flat wY_left := by
    have : ∀ y : I, Flat (𝒰Y.f (𝒰Y.idx y.1)) := fun y => by
      have : IsOpenImmersion (𝒰Y.f (𝒰Y.idx y.1)) := inferInstance
      have : Etale (𝒰Y.f (𝒰Y.idx y.1)) := inferInstance
      have : Smooth (𝒰Y.f (𝒰Y.idx y.1)) := inferInstance
      exact inferInstance
    exact inferInstance
  have : Smooth q.left := inferInstance
  have : Flat q.left := inferInstance
  have hFlat_π : Flat (wY_left ≫ q.left) := inferInstance
  have hSurj_π : Surjective (wY_left ≫ q.left) := by
    refine ⟨fun u => ?_⟩
    have hu : u ∈ ⋃ y ∈ I, Set.range (𝒰Y.f (𝒰Y.idx y) ≫ q.left) := hI (Set.mem_univ u)
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨y, hy, v, hv⟩ := hu
    refine ⟨Sigma.ι V ⟨y, hy⟩ v, ?_⟩
    change (Sigma.ι V ⟨y, hy⟩ ≫ wY_left ≫ q.left) v = u
    rw [← Category.assoc, colimit.ι_desc]
    exact hv
  exact ⟨W, hAffW, wY_left, hFlat_π, hSurj_π⟩

private lemma exists_lift_spec_tensor {R S : CommRingCat.{0}} [Algebra R S]
    {T : Scheme.{0}} (w1 w2 : T ⟶ Spec S)
    (hw : w1 ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S) =
          w2 ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S)) :
    ∃ k : T ⟶ Spec (.of (S ⊗[R] S)),
      k ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := S))) = w1 ∧
      k ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom) = w2 := by
  refine ⟨pullback.lift w1 w2 hw ≫ (pullbackSpecIso R S S).hom, ?_, ?_⟩
  · have h1 : (pullbackSpecIso R S S).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := S))) =
      pullback.fst _ _ := pullbackSpecIso_hom_fst R S S
    rw [Category.assoc, h1, pullback.lift_fst]
  · have h2 : (pullbackSpecIso R S S).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom) =
      pullback.snd _ _ := pullbackSpecIso_hom_snd R S S
    rw [Category.assoc, h2, pullback.lift_snd]

private lemma cocycle_on_triple {A : CommGrp (Over Base)} {G : Grp (Over Base)}
    {Y X1 X2 X3 : Over Base} (p : Y ⟶ A.X) (c : pullback p p ⟶ G.X) (hc : Cocycle G p c)
    (f1 : X1 ⟶ Y) (p1 p2 : X2 ⟶ X1) (hp12 : (p1 ≫ f1) ≫ p = (p2 ≫ f1) ≫ p)
    (q12 q13 q23 : X3 ⟶ X2)
    (hq1 : q12 ≫ p1 = q13 ≫ p1) (hq2 : q12 ≫ p2 = q23 ≫ p1) (hq3 : q23 ≫ p2 = q13 ≫ p2) :
    let c2 : X2 ⟶ G.X := pullback.lift (p1 ≫ f1) (p2 ≫ f1) hp12 ≫ c
    product G (q12 ≫ c2) (q23 ≫ c2) = q13 ≫ c2 := by
  intro c2
  have h12 : (q12 ≫ p1 ≫ f1) ≫ p = (q12 ≫ p2 ≫ f1) ≫ p := by
    calc (q12 ≫ p1 ≫ f1) ≫ p = q12 ≫ ((p1 ≫ f1) ≫ p) := by simp only [Category.assoc]
      _ = q12 ≫ ((p2 ≫ f1) ≫ p) := by rw [hp12]
      _ = (q12 ≫ p2 ≫ f1) ≫ p := by simp only [Category.assoc]
  have h23 : (q12 ≫ p2 ≫ f1) ≫ p = (q23 ≫ p2 ≫ f1) ≫ p := by
    calc (q12 ≫ p2 ≫ f1) ≫ p = ((q12 ≫ p2) ≫ f1) ≫ p := by simp only [Category.assoc]
      _ = ((q23 ≫ p1) ≫ f1) ≫ p := by rw [hq2]
      _ = q23 ≫ ((p1 ≫ f1) ≫ p) := by simp only [Category.assoc]
      _ = q23 ≫ ((p2 ≫ f1) ≫ p) := by rw [hp12]
      _ = (q23 ≫ p2 ≫ f1) ≫ p := by simp only [Category.assoc]
  have hcc := hc X3 (q12 ≫ p1 ≫ f1) (q12 ≫ p2 ≫ f1) (q23 ≫ p2 ≫ f1) h12 h23
  have e12 : q12 ≫ c2 = pullback.lift (q12 ≫ p1 ≫ f1) (q12 ≫ p2 ≫ f1) h12 ≫ c := by
    dsimp only [c2]; rw [← Category.assoc]; congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have e23 : q23 ≫ c2 = pullback.lift (q12 ≫ p2 ≫ f1) (q23 ≫ p2 ≫ f1) h23 ≫ c := by
    dsimp only [c2]; rw [← Category.assoc]; congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ← hq2,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have e13 : q13 ≫ c2 = pullback.lift (q12 ≫ p1 ≫ f1) (q23 ≫ p2 ≫ f1) (h12.trans h23) ≫ c := by
    dsimp only [c2]; rw [← Category.assoc]; congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, ← hq1,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← hq3,
        Category.assoc]
  rw [e12, e23, e13]
  exact hcc

private lemma split_on_affine_cover {A : CommGrp (Over Base)} {G : Grp (Over Base)}
    {r : ℕ} (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base))
    (he : ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
      (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
        (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
        (y ≫ e.hom).left.appTop (AffineSpace.coord Base i))
    {Y : Over Base} (p : Y ⟶ A.X) (c : pullback p p ⟶ G.X) (hc : Cocycle G p c)
    {U : Over Base} [IsAffine U.left] (j : U ⟶ A.X)
    {W : Scheme} [IsAffine W] (wY_left : W ⟶ (pullback (j ≫ times A 1) p).left)
    (hFlat : Flat (wY_left ≫ (pullback.fst (j ≫ times A 1) p).left))
    (hSurj : Surjective (wY_left ≫ (pullback.fst (j ≫ times A 1) p).left)) :
    let Y_U := pullback (j ≫ times A 1) p
    let q : Y_U ⟶ U := pullback.fst (j ≫ times A 1) p
    let iY : Y_U ⟶ Y := pullback.snd (j ≫ times A 1) p
    let S : CommRingCat := Γ(W, ⊤)
    let φ_base : Spec S ⟶ U.left := W.isoSpec.inv ≫ wY_left ≫ q.left
    let X1_over : Over Base := Over.mk (φ_base ≫ U.hom)
    let φ : X1_over ⟶ U := Over.homMk φ_base rfl
    let wY : X1_over ⟶ Y_U := Over.homMk (W.isoSpec.inv ≫ wY_left) (by
      change W.isoSpec.inv ≫ wY_left ≫ Y_U.hom = W.isoSpec.inv ≫ (wY_left ≫ q.left) ≫ U.hom
      rw [Category.assoc, q.w])
    let f1 : X1_over ⟶ Y := wY ≫ iY
    ∃ bS : X1_over ⟶ G.X,
      ∀ (T : Over Base) (w1 w2 : T ⟶ X1_over), w1 ≫ φ = w2 ≫ φ →
        ∀ (hfp : (w1 ≫ f1) ≫ p = (w2 ≫ f1) ≫ p),
        product G (w1 ≫ bS) (pullback.lift (w1 ≫ f1) (w2 ≫ f1) hfp ≫ c) = w2 ≫ bS := by
  intro Y_U q iY S φ_base X1_over φ wY f1
  let π : W ⟶ U.left := wY_left ≫ q.left
  let R : CommRingCat := Γ(U.left, ⊤)
  let : Algebra R S := π.appTop.hom.toAlgebra
  have hFF_hom : π.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := π)).mp ⟨hFlat, hSurj⟩
  have : Module.FaithfullyFlat R S := hFF_hom
  have hwY_q : wY ≫ q = φ := over_ext rfl
  have hf1_p : f1 ≫ p = φ ≫ j ≫ times A 1 := by
    change (wY ≫ iY) ≫ p = φ ≫ j ≫ times A 1
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hwY_q]
  have hφ_spec : φ_base ≫ U.left.isoSpec.hom = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    change W.isoSpec.inv ≫ π ≫ U.left.toSpecΓ = Spec.map π.appTop
    rw [Scheme.toSpecΓ_naturality, show W.toSpecΓ = W.isoSpec.hom from rfl, Iso.inv_hom_id_assoc]
  let iL : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft (R := R) (S := R)
  let iR : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  let d01 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S :=
    Algebra.TensorProduct.includeLeft (R := R) (S := R)
  let d02 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.map iL (AlgHom.id R S)
  let d12 : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := Algebra.TensorProduct.map iR (AlgHom.id R S)
  let X2 : Scheme := Spec (.of (S ⊗[R] S))
  let p1_s : X2 ⟶ Spec S := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := S)))
  let p2_s : X2 ⟶ Spec S := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom)
  have hp12_spec : p1_s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      p2_s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hp12_φ : p1_s ≫ φ_base = p2_s ≫ φ_base := by
    rw [← cancel_mono U.left.isoSpec.hom]
    calc (p1_s ≫ φ_base) ≫ U.left.isoSpec.hom
        = p1_s ≫ (φ_base ≫ U.left.isoSpec.hom) := Category.assoc _ _ _
      _ = p1_s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by rw [hφ_spec]
      _ = p2_s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := hp12_spec
      _ = p2_s ≫ (φ_base ≫ U.left.isoSpec.hom) := by rw [hφ_spec]
      _ = (p2_s ≫ φ_base) ≫ U.left.isoSpec.hom := (Category.assoc _ _ _).symm
  let X2_over : Over Base := Over.mk (p1_s ≫ X1_over.hom)
  let p1 : X2_over ⟶ X1_over := Over.homMk p1_s rfl
  let p2 : X2_over ⟶ X1_over := Over.homMk p2_s (by
    calc p2_s ≫ X1_over.hom = (p2_s ≫ φ_base) ≫ U.hom := (Category.assoc _ _ _).symm
      _ = (p1_s ≫ φ_base) ≫ U.hom := by rw [hp12_φ]
      _ = p1_s ≫ X1_over.hom := Category.assoc _ _ _)
  have hp12 : p1 ≫ φ = p2 ≫ φ := over_ext hp12_φ
  have hp12_f1p : (p1 ≫ f1) ≫ p = (p2 ≫ f1) ≫ p := by
    calc (p1 ≫ f1) ≫ p = p1 ≫ (f1 ≫ p) := Category.assoc _ _ _
      _ = p1 ≫ (φ ≫ j ≫ times A 1) := by rw [hf1_p]
      _ = (p1 ≫ φ) ≫ (j ≫ times A 1) := (Category.assoc _ _ _).symm
      _ = (p2 ≫ φ) ≫ (j ≫ times A 1) := by rw [hp12]
      _ = p2 ≫ (φ ≫ j ≫ times A 1) := Category.assoc _ _ _
      _ = p2 ≫ (f1 ≫ p) := by rw [hf1_p]
      _ = (p2 ≫ f1) ≫ p := (Category.assoc _ _ _).symm
  let c2 : X2_over ⟶ G.X := pullback.lift (p1 ≫ f1) (p2 ≫ f1) hp12_f1p ≫ c
  let X3 : Scheme := Spec (.of ((S ⊗[R] S) ⊗[R] S))
  let q12_s : X3 ⟶ X2 := Spec.map (CommRingCat.ofHom d01.toRingHom)
  let q13_s : X3 ⟶ X2 := Spec.map (CommRingCat.ofHom d02.toRingHom)
  let q23_s : X3 ⟶ X2 := Spec.map (CommRingCat.ofHom d12.toRingHom)
  have hq12_p1 : q12_s ≫ p1_s = q13_s ≫ p1_s := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  have hq12_p2 : q12_s ≫ p2_s = q23_s ≫ p1_s := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  have hq23_p2 : q23_s ≫ p2_s = q13_s ≫ p2_s := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  let X3_over : Over Base := Over.mk (q12_s ≫ X2_over.hom)
  let q12 : X3_over ⟶ X2_over := Over.homMk q12_s rfl
  let q13 : X3_over ⟶ X2_over := Over.homMk q13_s (by
    calc q13_s ≫ X2_over.hom = (q13_s ≫ p1_s) ≫ X1_over.hom := (Category.assoc _ _ _).symm
      _ = (q12_s ≫ p1_s) ≫ X1_over.hom := by rw [hq12_p1]
      _ = q12_s ≫ X2_over.hom := Category.assoc _ _ _)
  let q23 : X3_over ⟶ X2_over := Over.homMk q23_s (by
    have hp2w : p2_s ≫ X1_over.hom = p1_s ≫ X1_over.hom := p2.w
    calc q23_s ≫ X2_over.hom = (q23_s ≫ p1_s) ≫ X1_over.hom := (Category.assoc _ _ _).symm
      _ = (q12_s ≫ p2_s) ≫ X1_over.hom := by rw [hq12_p2]
      _ = q12_s ≫ (p2_s ≫ X1_over.hom) := Category.assoc _ _ _
      _ = q12_s ≫ (p1_s ≫ X1_over.hom) := by rw [hp2w]
      _ = q12_s ≫ X2_over.hom := rfl)
  have hq1 : q12 ≫ p1 = q13 ≫ p1 := over_ext hq12_p1
  have hq2 : q12 ≫ p2 = q23 ≫ p1 := over_ext hq12_p2
  have hq3 : q23 ≫ p2 = q13 ≫ p2 := over_ext hq23_p2
  have hcoc3 : product G (q12 ≫ c2) (q23 ≫ c2) = q13 ≫ c2 :=
    cocycle_on_triple p c hc f1 p1 p2 hp12_f1p q12 q13 q23 hq1 hq2 hq3
  let c_coord : Fin r → S ⊗[R] S := fun i =>
    (Scheme.ΓSpecIso (.of (S ⊗[R] S))).hom ((c2 ≫ e.hom).left.appTop (AffineSpace.coord Base i))
  have hc_amitsur : ∀ i : Fin r, d01 (c_coord i) + d12 (c_coord i) = d02 (c_coord i) := by
    intro i
    have hcoord := congrArg
      (fun (m : X3_over ⟶ G.X) =>
        (Scheme.ΓSpecIso (.of ((S ⊗[R] S) ⊗[R] S))).hom
          ((m ≫ e.hom).left.appTop (AffineSpace.coord Base i)))
      hcoc3
    rw [he X3_over (q12 ≫ c2) (q23 ≫ c2) i, map_add] at hcoord
    have hnat : ∀ (f : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S) (m : X3_over ⟶ X2_over),
        m.left = Spec.map (CommRingCat.ofHom f.toRingHom) →
        (Scheme.ΓSpecIso (.of ((S ⊗[R] S) ⊗[R] S))).hom
          (((m ≫ c2) ≫ e.hom).left.appTop (AffineSpace.coord Base i)) = f (c_coord i) := by
      intro f m hm
      have hcomp : ((m ≫ c2) ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
          m.left.appTop ((c2 ≫ e.hom).left.appTop (AffineSpace.coord Base i)) := rfl
      rw [hcomp, hm]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom))
        ((c2 ≫ e.hom).left.appTop (AffineSpace.coord Base i))
    rw [hnat d01 q12 rfl, hnat d12 q23 rfl, hnat d02 q13 rfl] at hcoord
    exact hcoord
  choose b_coord hb_coord using fun i => amitsur_h1_zero (c_coord i) (hc_amitsur i)
  let bS_aff : X1_over ⟶ Over.mk (𝔸(Fin r; Base) ↘ Base) :=
    Over.homMk
      (AffineSpace.homOfVector X1_over.hom fun i => (Scheme.ΓSpecIso S).inv (b_coord i))
      (AffineSpace.homOfVector_over _ _)
  let bS : X1_over ⟶ G.X := bS_aff ≫ e.inv
  have hbS_coord : ∀ i : Fin r,
      (bS ≫ e.hom).left.appTop (AffineSpace.coord Base i) = (Scheme.ΓSpecIso S).inv (b_coord i) := by
    intro i
    have : bS ≫ e.hom = bS_aff := by
      dsimp only [bS]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [this]
    exact AffineSpace.homOfVector_appTop_coord _ _ i
  have hbS_X2 : product G (p1 ≫ bS) c2 = p2 ≫ bS := by
    apply eq_of_coord_eq e
    intro i
    rw [he X2_over (p1 ≫ bS) c2 i]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (S ⊗[R] S))).hom).1
    rw [map_add]
    have hnat1 : (Scheme.ΓSpecIso (.of (S ⊗[R] S))).hom
        (((p1 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i)) = b_coord i ⊗ₜ[R] (1 : S) := by
      have h1 : ((p1 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
          p1_s.appTop ((bS ≫ e.hom).left.appTop (AffineSpace.coord Base i)) := rfl
      rw [h1, hbS_coord i]
      have hspec := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := S))))
        ((Scheme.ΓSpecIso S).inv (b_coord i))
      refine hspec.trans ?_
      change Algebra.TensorProduct.includeLeftRingHom
        ((Scheme.ΓSpecIso S).hom ((Scheme.ΓSpecIso S).inv (b_coord i))) = _
      have hid : (Scheme.ΓSpecIso S).hom ((Scheme.ΓSpecIso S).inv (b_coord i)) = b_coord i :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso S).inv_hom_id (b_coord i)
      rw [hid]
      rfl
    have hnat2 : (Scheme.ΓSpecIso (.of (S ⊗[R] S))).hom
        (((p2 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i)) = (1 : S) ⊗ₜ[R] b_coord i := by
      have h2 : ((p2 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
          p2_s.appTop ((bS ≫ e.hom).left.appTop (AffineSpace.coord Base i)) := rfl
      rw [h2, hbS_coord i]
      have hspec := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).toRingHom))
        ((Scheme.ΓSpecIso S).inv (b_coord i))
      refine hspec.trans ?_
      change (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S))
        ((Scheme.ΓSpecIso S).hom ((Scheme.ΓSpecIso S).inv (b_coord i))) = _
      have hid : (Scheme.ΓSpecIso S).hom ((Scheme.ΓSpecIso S).inv (b_coord i)) = b_coord i :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso S).inv_hom_id (b_coord i)
      rw [hid]
      rfl
    rw [hnat1, hnat2]
    exact hb_coord i
  refine ⟨bS, ?_⟩
  intro T w1 w2 hw hfp
  have hw_left : w1.left ≫ φ_base = w2.left ≫ φ_base := congrArg Over.Hom.left hw
  have hw_spec : w1.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S) =
      w2.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S) := by
    calc w1.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S)
        = w1.left ≫ (φ_base ≫ U.left.isoSpec.hom) := by rw [← hφ_spec]
      _ = (w1.left ≫ φ_base) ≫ U.left.isoSpec.hom := (Category.assoc _ _ _).symm
      _ = (w2.left ≫ φ_base) ≫ U.left.isoSpec.hom := by rw [hw_left]
      _ = w2.left ≫ (φ_base ≫ U.left.isoSpec.hom) := Category.assoc _ _ _
      _ = w2.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S) : R ⟶ S) := by rw [hφ_spec]
  obtain ⟨k_left, hk1, hk2⟩ := exists_lift_spec_tensor (R := R) (S := S) w1.left w2.left hw_spec
  let k : T ⟶ X2_over := Over.homMk k_left (by
    calc k_left ≫ X2_over.hom = (k_left ≫ p1_s) ≫ X1_over.hom := (Category.assoc _ _ _).symm
      _ = w1.left ≫ X1_over.hom := by rw [hk1]
      _ = T.hom := w1.w)
  have hk_p1 : k ≫ p1 = w1 := over_ext hk1
  have hk_p2 : k ≫ p2 = w2 := over_ext hk2
  have hpull := congrArg (fun m => k ≫ m) hbS_X2
  have hpull1 : k ≫ (p1 ≫ bS) = w1 ≫ bS := by rw [← Category.assoc, hk_p1]
  have hpull2 : k ≫ (p2 ≫ bS) = w2 ≫ bS := by rw [← Category.assoc, hk_p2]
  rw [product_precomp, hpull1, hpull2] at hpull
  have hkc : k ≫ c2 = pullback.lift (w1 ≫ f1) (w2 ≫ f1) hfp ≫ c := by
    dsimp only [c2]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hk_p1]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hk_p2]
  rwa [hkc] at hpull

private lemma descend_from_cover {A : CommGrp (Over Base)} {G : Grp (Over Base)}
    {r : ℕ} (e : G.X ≅ Over.mk (𝔸(Fin r; Base) ↘ Base))
    (he : ∀ (T : Over Base) (x y : T ⟶ G.X) (i : Fin r),
      (product G x y ≫ e.hom).left.appTop (AffineSpace.coord Base i) =
        (x ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
        (y ≫ e.hom).left.appTop (AffineSpace.coord Base i))
    {Y : Over Base} (p : Y ⟶ A.X) (c : pullback p p ⟶ G.X) (hc : Cocycle G p c)
    {U : Over Base} (j : U ⟶ A.X)
    {X1_over : Over Base} (φ : X1_over ⟶ U)
    [QuasiCompact φ.left] [Flat φ.left] [Surjective φ.left]
    (wY : X1_over ⟶ pullback (j ≫ times A 1) p)
    (hwY_q : wY ≫ pullback.fst (j ≫ times A 1) p = φ)
    (bS : X1_over ⟶ G.X)
    (hbS_any : ∀ (T : Over Base) (w1 w2 : T ⟶ X1_over), w1 ≫ φ = w2 ≫ φ →
      ∀ (hfp : (w1 ≫ wY ≫ pullback.snd (j ≫ times A 1) p) ≫ p =
        (w2 ≫ wY ≫ pullback.snd (j ≫ times A 1) p) ≫ p),
      product G (w1 ≫ bS)
        (pullback.lift (w1 ≫ wY ≫ pullback.snd (j ≫ times A 1) p)
          (w2 ≫ wY ≫ pullback.snd (j ≫ times A 1) p) hfp ≫ c) = w2 ≫ bS) :
    ∃ b : pullback (j ≫ times A 1) p ⟶ G.X,
      ∀ (T : Over Base) (u : T ⟶ U) (x y : T ⟶ Y)
        (h : u ≫ j ≫ times A 1 = x ≫ p) (k : u ≫ j ≫ times A 1 = y ≫ p),
        product G (pullback.lift u x h ≫ b) (pullback.lift x y (h.symm.trans k) ≫ c) =
          pullback.lift u y k ≫ b := by
  let Y_U : Over Base := pullback (j ≫ times A 1) p
  let q : Y_U ⟶ U := pullback.fst (j ≫ times A 1) p
  let iY : Y_U ⟶ Y := pullback.snd (j ≫ times A 1) p
  let f1 : X1_over ⟶ Y := wY ≫ iY
  have hf1_p : f1 ≫ p = φ ≫ j ≫ times A 1 := by
    change (wY ≫ iY) ≫ p = φ ≫ j ≫ times A 1
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hwY_q]
  let Z : Over Base := pullback φ q
  let pr1 : Z ⟶ X1_over := pullback.fst φ q
  let pr2 : Z ⟶ Y_U := pullback.snd φ q
  have hpb_Z : IsPullback pr1.left pr2.left φ.left q.left :=
    (IsPullback.of_hasPullback φ q).map (Over.forget Base)
  have : QuasiCompact pr2.left := MorphismProperty.of_isPullback hpb_Z inferInstance
  have : Flat pr2.left := MorphismProperty.of_isPullback hpb_Z inferInstance
  have : Surjective pr2.left := MorphismProperty.of_isPullback hpb_Z inferInstance
  have : EffectiveEpi pr2.left := inferInstance
  have hpr_eq : (pr1 ≫ f1) ≫ p = (pr2 ≫ iY) ≫ p := by
    calc (pr1 ≫ f1) ≫ p = pr1 ≫ (f1 ≫ p) := Category.assoc _ _ _
      _ = pr1 ≫ (φ ≫ j ≫ times A 1) := by rw [hf1_p]
      _ = (pr1 ≫ φ) ≫ (j ≫ times A 1) := (Category.assoc _ _ _).symm
      _ = (pr2 ≫ q) ≫ (j ≫ times A 1) := by rw [pullback.condition]
      _ = pr2 ≫ (q ≫ j ≫ times A 1) := Category.assoc _ _ _
      _ = pr2 ≫ (iY ≫ p) := by rw [pullback.condition]
      _ = (pr2 ≫ iY) ≫ p := (Category.assoc _ _ _).symm
  let g : Z ⟶ G.X := product G (pr1 ≫ bS) (pullback.lift (pr1 ≫ f1) (pr2 ≫ iY) hpr_eq ≫ c)
  have hg_eq : ∀ {T_s : Scheme} (t1 t2 : T_s ⟶ Z.left),
      t1 ≫ pr2.left = t2 ≫ pr2.left → t1 ≫ g.left = t2 ≫ g.left := by
    intro T_s t1 t2 ht
    let T_over : Over Base := Over.mk (t1 ≫ Z.hom)
    let t1_o : T_over ⟶ Z := Over.homMk t1 rfl
    let t2_o : T_over ⟶ Z := Over.homMk t2 (by
      change t2 ≫ Z.hom = t1 ≫ Z.hom
      rw [← pr2.w, ← Category.assoc, ← Category.assoc, ht])
    have ht_o : t1_o ≫ pr2 = t2_o ≫ pr2 := over_ext ht
    have hw_eq : (t1_o ≫ pr1) ≫ φ = (t2_o ≫ pr1) ≫ φ := by
      calc (t1_o ≫ pr1) ≫ φ = t1_o ≫ (pr1 ≫ φ) := Category.assoc _ _ _
        _ = t1_o ≫ (pr2 ≫ q) := by rw [pullback.condition]
        _ = (t1_o ≫ pr2) ≫ q := (Category.assoc _ _ _).symm
        _ = (t2_o ≫ pr2) ≫ q := by rw [ht_o]
        _ = t2_o ≫ (pr2 ≫ q) := Category.assoc _ _ _
        _ = t2_o ≫ (pr1 ≫ φ) := by rw [← pullback.condition]
        _ = (t2_o ≫ pr1) ≫ φ := (Category.assoc _ _ _).symm
    have h12 : (t1_o ≫ pr1 ≫ f1) ≫ p = (t2_o ≫ pr1 ≫ f1) ≫ p := by
      calc (t1_o ≫ pr1 ≫ f1) ≫ p = (t1_o ≫ pr1) ≫ (f1 ≫ p) := by simp only [Category.assoc]
        _ = (t1_o ≫ pr1) ≫ (φ ≫ j ≫ times A 1) := by rw [hf1_p]
        _ = ((t1_o ≫ pr1) ≫ φ) ≫ (j ≫ times A 1) := (Category.assoc _ _ _).symm
        _ = ((t2_o ≫ pr1) ≫ φ) ≫ (j ≫ times A 1) := by rw [hw_eq]
        _ = (t2_o ≫ pr1) ≫ (φ ≫ j ≫ times A 1) := Category.assoc _ _ _
        _ = (t2_o ≫ pr1) ≫ (f1 ≫ p) := by rw [hf1_p]
        _ = (t2_o ≫ pr1 ≫ f1) ≫ p := by simp only [Category.assoc]
    have h2y : (t2_o ≫ pr1 ≫ f1) ≫ p = (t2_o ≫ pr2 ≫ iY) ≫ p := by
      calc (t2_o ≫ pr1 ≫ f1) ≫ p = t2_o ≫ ((pr1 ≫ f1) ≫ p) := by simp only [Category.assoc]
        _ = t2_o ≫ ((pr2 ≫ iY) ≫ p) := by rw [hpr_eq]
        _ = (t2_o ≫ pr2 ≫ iY) ≫ p := by simp only [Category.assoc]
    have hcoc_t := hc T_over (t1_o ≫ pr1 ≫ f1) (t2_o ≫ pr1 ≫ f1) (t2_o ≫ pr2 ≫ iY) h12 h2y
    have hb_t := hbS_any T_over (t1_o ≫ pr1) (t2_o ≫ pr1) hw_eq (by
      dsimp only [f1, iY] at h12
      simpa only [Category.assoc] using h12)
    have hres : t1_o ≫ g = t2_o ≫ g := by
      apply eq_of_coord_eq e
      intro i
      have h1 : t1_o ≫ g = product G (t1_o ≫ pr1 ≫ bS)
          (pullback.lift (t1_o ≫ pr1 ≫ f1) (t2_o ≫ pr2 ≫ iY) (h12.trans h2y) ≫ c) := by
        dsimp only [g]
        rw [product_precomp]
        congr 1
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ht_o,
            Category.assoc]
      have h2 : t2_o ≫ g = product G (t2_o ≫ pr1 ≫ bS)
          (pullback.lift (t2_o ≫ pr1 ≫ f1) (t2_o ≫ pr2 ≫ iY) h2y ≫ c) := by
        dsimp only [g]
        rw [product_precomp]
        congr 1
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rw [h1, h2, he, he, ← hcoc_t, he]
      have hbi := congrArg
        (fun (m : T_over ⟶ G.X) => (m ≫ e.hom).left.appTop (AffineSpace.coord Base i)) hb_t
      rw [he] at hbi
      have hbi' : ((t1_o ≫ pr1 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i) +
          ((pullback.lift (t1_o ≫ pr1 ≫ f1) (t2_o ≫ pr1 ≫ f1) h12 ≫ c) ≫ e.hom).left.appTop
            (AffineSpace.coord Base i) =
          ((t2_o ≫ pr1 ≫ bS) ≫ e.hom).left.appTop (AffineSpace.coord Base i) := by
        simpa only [Category.assoc] using hbi
      rw [← add_assoc, hbi']
    exact congrArg Over.Hom.left hres
  let b_left : Y_U.left ⟶ G.X.left := EffectiveEpi.desc pr2.left g.left hg_eq
  have hb_fac : pr2.left ≫ b_left = g.left := EffectiveEpi.fac pr2.left g.left hg_eq
  let b : Y_U ⟶ G.X := Over.homMk b_left (by
    rw [← cancel_epi pr2.left, ← Category.assoc, hb_fac, g.w, pr2.w])
  have hpr2_b : pr2 ≫ b = g := over_ext hb_fac
  refine ⟨b, ?_⟩
  intro T u x y h k
  let T'_over : Over Base := pullback u φ
  let π_T : T'_over ⟶ T := pullback.fst u φ
  let w_T : T'_over ⟶ X1_over := pullback.snd u φ
  have hpb_T : IsPullback π_T.left w_T.left u.left φ.left :=
    (IsPullback.of_hasPullback u φ).map (Over.forget Base)
  have : QuasiCompact π_T.left := MorphismProperty.of_isPullback hpb_T.flip inferInstance
  have : Flat π_T.left := MorphismProperty.of_isPullback hpb_T.flip inferInstance
  have : Surjective π_T.left := MorphismProperty.of_isPullback hpb_T.flip inferInstance
  have : EffectiveEpi π_T.left := inferInstance
  have hlift_eq : π_T ≫ product G (pullback.lift u x h ≫ b)
      (pullback.lift x y (h.symm.trans k) ≫ c) =
      π_T ≫ pullback.lift u y k ≫ b := by
    let zx : T'_over ⟶ Z := pullback.lift w_T (π_T ≫ pullback.lift u x h) (by
      rw [Category.assoc, pullback.lift_fst, pullback.condition])
    let zy : T'_over ⟶ Z := pullback.lift w_T (π_T ≫ pullback.lift u y k) (by
      rw [Category.assoc, pullback.lift_fst, pullback.condition])
    have hzx_b : π_T ≫ pullback.lift u x h ≫ b = zx ≫ g := by
      rw [← hpr2_b, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (pullback.lift_snd _ _ _).symm
    have hzy_b : π_T ≫ pullback.lift u y k ≫ b = zy ≫ g := by
      rw [← hpr2_b, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (pullback.lift_snd _ _ _).symm
    have hwx : (w_T ≫ f1) ≫ p = (π_T ≫ x) ≫ p := by
      calc (w_T ≫ f1) ≫ p = w_T ≫ (f1 ≫ p) := Category.assoc _ _ _
        _ = w_T ≫ (φ ≫ j ≫ times A 1) := by rw [hf1_p]
        _ = (w_T ≫ φ) ≫ (j ≫ times A 1) := (Category.assoc _ _ _).symm
        _ = (π_T ≫ u) ≫ (j ≫ times A 1) := by rw [pullback.condition]
        _ = π_T ≫ (u ≫ j ≫ times A 1) := Category.assoc _ _ _
        _ = π_T ≫ (x ≫ p) := by rw [h]
        _ = (π_T ≫ x) ≫ p := (Category.assoc _ _ _).symm
    have hxy : (π_T ≫ x) ≫ p = (π_T ≫ y) ≫ p := by
      rw [Category.assoc, Category.assoc, ← h, k]
    have hzx_g : zx ≫ g = product G (w_T ≫ bS) (pullback.lift (w_T ≫ f1) (π_T ≫ x) hwx ≫ c) := by
      dsimp only [g]
      rw [product_precomp]
      congr 1
      · rw [← Category.assoc, pullback.lift_fst]
      · rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
            pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, Category.assoc, pullback.lift_snd]
    have hzy_g : zy ≫ g = product G (w_T ≫ bS)
        (pullback.lift (w_T ≫ f1) (π_T ≫ y) (hwx.trans hxy) ≫ c) := by
      dsimp only [g]
      rw [product_precomp]
      congr 1
      · rw [← Category.assoc, pullback.lift_fst]
      · rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
            pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, Category.assoc, pullback.lift_snd]
    have hcoc_T := hc T'_over (w_T ≫ f1) (π_T ≫ x) (π_T ≫ y) hwx hxy
    have hπc : π_T ≫ pullback.lift x y (h.symm.trans k) ≫ c =
        pullback.lift (π_T ≫ x) (π_T ≫ y) hxy ≫ c := by
      rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [product_precomp, hzx_b, hzy_b, hzx_g, hzy_g, hπc]
    apply eq_of_coord_eq e
    intro i
    rw [he, he, he, ← hcoc_T, he, add_assoc]
  exact over_ext ((cancel_epi π_T.left).mp (congrArg Over.Hom.left hlift_eq))

theorem main : OMA.R_mo_257917_R1.H1 := by
  intro A G ⟨r, e, he⟩ Y p hEt hSurj c hc a
  have : Etale p.left := hEt
  have : Surjective p.left := hSurj
  let 𝒰A := A.X.left.affineCover
  let U0 : Scheme := 𝒰A.X (𝒰A.idx a)
  let j0 : U0 ⟶ A.X.left := 𝒰A.f (𝒰A.idx a)
  let U : Over Base := Over.mk (j0 ≫ A.X.hom)
  let j : U ⟶ A.X := Over.homMk j0 rfl
  have : IsAffine U.left := inferInstanceAs (IsAffine U0)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion j0)
  have haU : a ∈ Set.range j.left := 𝒰A.covers a
  let Y_U : Over Base := pullback (j ≫ times A 1) p
  let q : Y_U ⟶ U := pullback.fst (j ≫ times A 1) p
  let iY : Y_U ⟶ Y := pullback.snd (j ≫ times A 1) p
  have hpb_YU : IsPullback q.left iY.left (j ≫ times A 1).left p.left :=
    (IsPullback.of_hasPullback (j ≫ times A 1) p).map (Over.forget Base)
  have : Etale q.left := MorphismProperty.of_isPullback hpb_YU.flip hEt
  have : Surjective q.left := MorphismProperty.of_isPullback hpb_YU.flip hSurj
  obtain ⟨W, hAffW, wY_left, hFlat, hSurjW⟩ := exists_affine_flat_cover q
  obtain ⟨bS, hbS_any⟩ := split_on_affine_cover e he p c hc j wY_left hFlat hSurjW
  let S : CommRingCat := Γ(W, ⊤)
  let φ_base : Spec S ⟶ U.left := W.isoSpec.inv ≫ wY_left ≫ q.left
  let X1_over : Over Base := Over.mk (φ_base ≫ U.hom)
  let φ : X1_over ⟶ U := Over.homMk φ_base rfl
  let wY : X1_over ⟶ Y_U := Over.homMk (W.isoSpec.inv ≫ wY_left) (by
    change W.isoSpec.inv ≫ wY_left ≫ Y_U.hom = W.isoSpec.inv ≫ (wY_left ≫ q.left) ≫ U.hom
    rw [Category.assoc, q.w])
  have hwY_q : wY ≫ q = φ := over_ext rfl
  have : IsAffine X1_over.left := inferInstanceAs (IsAffine (Spec S))
  have : IsAffineHom φ.left := inferInstance
  have : Flat φ.left := inferInstanceAs (Flat (W.isoSpec.inv ≫ wY_left ≫ q.left))
  have : Surjective φ.left := inferInstanceAs (Surjective (W.isoSpec.inv ≫ wY_left ≫ q.left))
  have : QuasiCompact φ.left := inferInstance
  obtain ⟨b, hb⟩ := descend_from_cover e he p c hc j φ wY hwY_q bS hbS_any
  exact ⟨U, j, inferInstance, haU, b, hb⟩

end OMA.P_mo_257917_R1_H1

theorem OMA.solution : OMA.R_mo_257917_R1.H1 :=
  OMA.P_mo_257917_R1_H1.main
