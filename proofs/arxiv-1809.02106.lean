import OMAStatements.S_arxiv_1809_02106

namespace OMA.P_arxiv_1809_02106

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open OMA.S_arxiv_1809_02106
open scoped Matrix BigOperators

noncomputable section

/-! ### Part 1: Trace dual basis for a finite separable field extension -/

structure DualBasis (K L : Type) [Field K] [Field L] [Algebra K L] where
  n : ℕ
  b : Fin n → L
  c : Fin n → L
  trace_bc : ∀ i j, Algebra.trace K L (b i * c j) = if i = j then 1 else 0
  repr_b : ∀ x : L, x = ∑ i, Algebra.trace K L (x * c i) • b i
  repr_c : ∀ x : L, x = ∑ i, Algebra.trace K L (b i * x) • c i
  sum_bc : ∑ i, b i * c i = 1

def buildDualBasis (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : DualBasis K L := by
  let pb : PowerBasis K L := Field.powerBasisOfFiniteOfSeparable K L
  let n : ℕ := pb.dim
  let b : Fin n → L := fun i => pb.basis i
  let T : Matrix (Fin n) (Fin n) K := Algebra.traceMatrix K b
  have hTdet : T.det ≠ 0 := det_traceMatrix_ne_zero' pb
  have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet
  let U : Matrix (Fin n) (Fin n) K := T⁻¹
  have hTU : T * U = 1 := Matrix.mul_nonsing_inv T hTunit
  have hUT : U * T = 1 := Matrix.nonsing_inv_mul T hTunit
  have hTsymm : Tᵀ = T := by
    ext i j
    simp [T, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hUsymm : Uᵀ = U := by
    have h1 : Uᵀ * T = 1 := by
      have := congrArg Matrix.transpose hTU
      rw [Matrix.transpose_mul, Matrix.transpose_one, hTsymm] at this
      exact this
    calc
      Uᵀ = Uᵀ * (T * U) := by rw [hTU, Matrix.mul_one]
      _ = (Uᵀ * T) * U := (Matrix.mul_assoc _ _ _).symm
      _ = U := by rw [h1, Matrix.one_mul]
  let c : Fin n → L := fun i => ∑ j, U i j • b j
  have htrace_bc : ∀ i j, Algebra.trace K L (b i * c j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : Algebra.trace K L (b i * c j) =
        ∑ k, U j k * Algebra.trace K L (b i * b k) := by
      simp only [c, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    rw [h1]
    have h2 : ∑ k, U j k * Algebra.trace K L (b i * b k) = (T * Uᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply]
      congr 1; ext k; ring
    rw [h2, hUsymm, hTU, Matrix.one_apply]
  have hrepr_b : ∀ x : L, x = ∑ i, Algebra.trace K L (x * c i) • b i := by
    intro x
    have hx : x = ∑ j, pb.basis.repr x j • b j := by
      simpa [b] using (pb.basis.sum_repr x).symm
    have hr : ∀ i, Algebra.trace K L (x * c i) = pb.basis.repr x i := by
      intro i
      conv_lhs => rw [hx]
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, htrace_bc]
      simp
    simp only [hr]
    exact hx
  have hrepr_c : ∀ x : L, x = ∑ i, Algebra.trace K L (b i * x) • c i := by
    intro x
    have hx : x = ∑ k, Algebra.trace K L (x * c k) • b k := hrepr_b x
    have hc_span : ∀ k, ∑ i, Algebra.trace K L (b i * b k) • c i = b k := by
      intro k
      calc
        ∑ i, Algebra.trace K L (b i * b k) • c i
            = ∑ i, ∑ j, (Algebra.trace K L (b i * b k) * U i j) • b j := by
              congr 1; ext i; simp only [c, Finset.smul_sum, smul_smul]
        _ = ∑ j, (∑ i, Algebra.trace K L (b i * b k) * U i j) • b j := by
              rw [Finset.sum_comm]
              congr 1; ext j; rw [Finset.sum_smul]
        _ = ∑ j, (T * U) k j • b j := by
              congr 1; ext j; congr 1
              simp only [Matrix.mul_apply, T, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
              congr 1; ext i; rw [mul_comm (b i) (b k)]
        _ = b k := by
              rw [hTU]
              simp [Matrix.one_apply]
    conv_lhs => rw [hx]
    calc
      ∑ k, Algebra.trace K L (x * c k) • b k
          = ∑ k, Algebra.trace K L (x * c k) • (∑ i, Algebra.trace K L (b i * b k) • c i) := by
            congr 1; ext k; rw [hc_span k]
      _ = ∑ i, (∑ k, Algebra.trace K L (x * c k) * Algebra.trace K L (b i * b k)) • c i := by
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            congr 1; ext i
            rw [Finset.sum_smul]
      _ = ∑ i, Algebra.trace K L (b i * x) • c i := by
            congr 1; ext i; congr 1
            conv_rhs => rw [hx]
            simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  have hsum_bc : ∑ i, b i * c i = 1 := by
    let E := AlgebraicClosure L
    have hcard : Fintype.card (Fin n) = Fintype.card (L →ₐ[K] E) := by
      rw [Fintype.card_fin, AlgHom.card, show n = pb.dim from rfl, pb.finrank]
    let e : Fin n ≃ (L →ₐ[K] E) := Fintype.equivOfCardEq hcard
    let M : Matrix (Fin n) (Fin n) E := Algebra.embeddingsMatrixReindex K E b e
    have hTM : T.map (algebraMap K E) = M * Mᵀ :=
      Algebra.traceMatrix_eq_embeddingsMatrixReindex_mul_trans K E b e
    have hTmap_det : (T.map (algebraMap K E)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff (algebraMap K E) (RingHom.injective _)).mpr hTdet
    have hMdet : M.det ≠ 0 := by
      intro h0
      apply hTmap_det
      rw [hTM, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
    have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
    have hMtunit : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
    have hUmap : U.map (algebraMap K E) = (Mᵀ)⁻¹ * M⁻¹ := by
      have h1 : M * Mᵀ * U.map (algebraMap K E) = 1 := by
        rw [← hTM, ← Matrix.map_mul, hTU, Matrix.map_one]
        · exact map_zero _
        · exact map_one _
      have h2 : Mᵀ * U.map (algebraMap K E) = M⁻¹ := by
        calc
          Mᵀ * U.map (algebraMap K E)
              = M⁻¹ * (M * (Mᵀ * U.map (algebraMap K E))) := by
                rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hMunit, Matrix.one_mul]
          _ = M⁻¹ * (M * Mᵀ * U.map (algebraMap K E)) := by rw [← Matrix.mul_assoc M]
          _ = M⁻¹ := by rw [h1, Matrix.mul_one]
      calc
        U.map (algebraMap K E)
            = (Mᵀ)⁻¹ * (Mᵀ * U.map (algebraMap K E)) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Mᵀ hMtunit, Matrix.one_mul]
        _ = (Mᵀ)⁻¹ * M⁻¹ := by rw [h2]
    have hMtUM : Mᵀ * U.map (algebraMap K E) * M = 1 := by
      rw [hUmap]
      calc
        Mᵀ * ((Mᵀ)⁻¹ * M⁻¹) * M
            = (Mᵀ * (Mᵀ)⁻¹) * (M⁻¹ * M) := by simp [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv Mᵀ hMtunit, Matrix.nonsing_inv_mul M hMunit, Matrix.mul_one]
    have hpos : 0 < n := by
      have := pb.finrank
      have hfr : 0 < Module.finrank K L := Module.finrank_pos
      omega
    let k0 : Fin n := ⟨0, hpos⟩
    apply (e k0).injective
    rw [map_one]
    change (e k0) (∑ i, b i * c i) = 1
    rw [map_sum]
    have hMentry : ∀ i j, M i j = e j (b i) := by
      intro i j
      simp [M, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Algebra.embeddingsMatrix_apply]
    have hentry : ∑ i, e k0 (b i * c i) = (Mᵀ * U.map (algebraMap K E) * M) k0 k0 := by
      rw [Matrix.mul_apply]
      calc
        ∑ i, e k0 (b i * c i)
            = ∑ i, ∑ j, e k0 (b i) * algebraMap K E (U i j) * e k0 (b j) := by
              congr 1; ext i
              simp only [c, Finset.mul_sum, map_sum, map_mul, Algebra.smul_def,
                AlgHom.commutes]
              congr 1; ext j; rw [mul_assoc]
        _ = ∑ j, ∑ i, e k0 (b i) * algebraMap K E (U i j) * e k0 (b j) := Finset.sum_comm
        _ = ∑ j, (Mᵀ * U.map (algebraMap K E)) k0 j * M j k0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.transpose_apply, Matrix.map_apply, hMentry, hMentry]
    rw [hentry, hMtUM, Matrix.one_apply_eq]
  exact ⟨n, b, c, htrace_bc, hrepr_b, hrepr_c, hsum_bc⟩

lemma DualBasis.equivar {K L : Type} [Field K] [Field L] [Algebra K L]
    (db : DualBasis K L) {V : Type*} [AddCommGroup V] [Module K V]
    (β : L →ₗ[K] L →ₗ[K] V) (a : L) :
    ∑ i, β (db.c i) (db.b i * a) = ∑ i, β (a * db.c i) (db.b i) := by
  calc
    ∑ i, β (db.c i) (db.b i * a)
        = ∑ i, β (db.c i) (∑ k, Algebra.trace K L (db.b i * a * db.c k) • db.b k) := by
          congr 1; ext i; rw [← db.repr_b (db.b i * a)]
    _ = ∑ i, ∑ k, Algebra.trace K L (db.b i * a * db.c k) • β (db.c i) (db.b k) := by
          congr 1; ext i; simp [map_sum, map_smul]
    _ = ∑ k, ∑ i, Algebra.trace K L (db.b i * (a * db.c k)) • β (db.c i) (db.b k) := by
          rw [Finset.sum_comm]
          congr 1; ext k; congr 1; ext i; rw [mul_assoc]
    _ = ∑ k, β (∑ i, Algebra.trace K L (db.b i * (a * db.c k)) • db.c i) (db.b k) := by
          congr 1; ext k; simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ k, β (a * db.c k) (db.b k) := by
          congr 1; ext k; rw [← db.repr_c (a * db.c k)]

/-! ### Part 2: Preadditive and Abelian structure on `ScalarExt C K L` -/

section CatStructure

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear K C]

lemma sExtHom_ext {M N : ScalarExt C K L} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  change ScalarExtHom M N at f g
  cases f; cases g; dsimp at h; subst h; rfl

lemma hom_eq {M N : ScalarExt C K L} {f g : M ⟶ N} (h : f = g) : f.hom = g.hom :=
  congrArg ScalarExtHom.hom h

lemma end_mul_eq {X : C} (f g : End X) : f * g = g ≫ f := rfl
lemma end_one_eq {X : C} : (1 : End X) = 𝟙 X := rfl
lemma end_zero_eq {X : C} : (0 : End X) = (0 : X ⟶ X) := rfl
lemma end_add_eq {X : C} (f g : End X) : f + g = (f : X ⟶ X) + (g : X ⟶ X) := rfl
lemma end_smul_eq {X : C} (r : K) (f : End X) : r • f = r • (f : X ⟶ X) := rfl
lemma end_algMap_eq {X : C} (r : K) : (algebraMap K (End X)) r = r • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

lemma act_one {M : ScalarExt C K L} : M.act 1 = 𝟙 M.obj := map_one M.act
lemma act_mul {M : ScalarExt C K L} (a b : L) : M.act (a * b) = M.act b ≫ M.act a := map_mul M.act a b
lemma act_zero {M : ScalarExt C K L} : M.act 0 = 0 := map_zero M.act
lemma act_add {M : ScalarExt C K L} (a b : L) : M.act (a + b) = M.act a + M.act b := map_add M.act a b
lemma act_smul {M : ScalarExt C K L} (r : K) (a : L) : M.act (r • a) = r • M.act a := map_smul M.act r a
lemma act_algMap {M : ScalarExt C K L} (r : K) : M.act (algebraMap K L r) = r • 𝟙 M.obj := by
  rw [Algebra.algebraMap_eq_smul_one, act_smul, act_one]

instance scalarExtPreadditive : Preadditive (ScalarExt C K L) where
  homGroup M N :=
    { add := fun f g => ⟨f.hom + g.hom, fun a => by
        rw [Preadditive.add_comp, Preadditive.comp_add, f.comm a, g.comm a]⟩
      zero := ⟨0, fun a => by simp⟩
      neg := fun f => ⟨-f.hom, fun a => by
        rw [Preadditive.neg_comp, Preadditive.comp_neg, f.comm a]⟩
      sub := fun f g => ⟨f.hom - g.hom, fun a => by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, f.comm a, g.comm a]⟩
      nsmul := fun m f => ⟨m • f.hom, fun a => by
        have h1 : (m • f.hom) ≫ N.act a = m • (f.hom ≫ N.act a) :=
          (Preadditive.rightComp M.obj (N.act a)).map_nsmul m f.hom
        have h2 : M.act a ≫ (m • f.hom) = m • (M.act a ≫ f.hom) :=
          (Preadditive.leftComp N.obj (M.act a)).map_nsmul m f.hom
        rw [h1, h2, f.comm a]⟩
      zsmul := fun m f => ⟨m • f.hom, fun a => by
        have h1 : (m • f.hom) ≫ N.act a = m • (f.hom ≫ N.act a) :=
          (Preadditive.rightComp M.obj (N.act a)).map_zsmul m f.hom
        have h2 : M.act a ≫ (m • f.hom) = m • (M.act a ≫ f.hom) :=
          (Preadditive.leftComp N.obj (M.act a)).map_zsmul m f.hom
        rw [h1, h2, f.comm a]⟩
      add_assoc := fun f g h => sExtHom_ext (add_assoc f.hom g.hom h.hom)
      zero_add := fun f => sExtHom_ext (zero_add f.hom)
      add_zero := fun f => sExtHom_ext (add_zero f.hom)
      nsmul_zero := fun f => sExtHom_ext (zero_nsmul f.hom)
      nsmul_succ := fun m f => sExtHom_ext (succ_nsmul f.hom m)
      zsmul_zero' := fun f => sExtHom_ext (zero_zsmul f.hom)
      zsmul_succ' := fun m f => sExtHom_ext (SubNegMonoid.zsmul_succ' m f.hom)
      zsmul_neg' := fun m f => sExtHom_ext (SubNegMonoid.zsmul_neg' m f.hom)
      sub_eq_add_neg := fun f g => sExtHom_ext (sub_eq_add_neg f.hom g.hom)
      neg_add_cancel := fun f => sExtHom_ext (neg_add_cancel f.hom)
      add_comm := fun f g => sExtHom_ext (add_comm f.hom g.hom) }
  add_comp _ _ _ f f' g := sExtHom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := sExtHom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

@[simp] lemma sExt_add_hom {M N : ScalarExt C K L} (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma sExt_zero_hom {M N : ScalarExt C K L} : (0 : M ⟶ N).hom = 0 := rfl
@[simp] lemma sExt_neg_hom {M N : ScalarExt C K L} (f : M ⟶ N) : (-f).hom = -f.hom := rfl
@[simp] lemma sExt_comp_hom {M N P : ScalarExt C K L} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[simp] lemma sExt_id_hom (M : ScalarExt C K L) :
    ScalarExtHom.hom (𝟙 M : M ⟶ M) = 𝟙 M.obj := rfl

lemma res_faithful : (resFunctor C K L).Faithful where
  map_injective h := sExtHom_ext h

lemma isIso_of_res_isIso {M N : ScalarExt C K L} (f : M ⟶ N) [IsIso f.hom] : IsIso f := by
  refine ⟨⟨⟨inv f.hom, fun a => ?_⟩, sExtHom_ext (IsIso.hom_inv_id f.hom),
    sExtHom_ext (IsIso.inv_hom_id f.hom)⟩⟩
  have hc := f.comm a
  calc
    inv f.hom ≫ M.act a = inv f.hom ≫ M.act a ≫ (f.hom ≫ inv f.hom) := by simp
    _ = inv f.hom ≫ (M.act a ≫ f.hom) ≫ inv f.hom := by simp [Category.assoc]
    _ = inv f.hom ≫ (f.hom ≫ N.act a) ≫ inv f.hom := by rw [← hc]
    _ = (inv f.hom ≫ f.hom) ≫ N.act a ≫ inv f.hom := by simp [Category.assoc]
    _ = N.act a ≫ inv f.hom := by simp

def sExtProdObj {J : Type} [Finite J] (F : J → ScalarExt C K L) : ScalarExt C K L :=
  { obj := ∏ᶜ (fun j => (F j).obj)
    act :=
      { toFun := fun a => Pi.lift (f := fun j => (F j).obj) fun j => Pi.π (fun j => (F j).obj) j ≫ (F j).act a
        map_one' := by
          apply limit.hom_ext; intro j
          change Pi.lift _ ≫ Pi.π _ j.as = (1 : End _) ≫ Pi.π _ j.as
          rw [Pi.lift_π, act_one, Category.comp_id, end_one_eq, Category.id_comp]
        map_mul' := fun a b => by
          apply limit.hom_ext; intro j
          change Pi.lift _ ≫ Pi.π _ j.as = (Pi.lift _ ≫ Pi.lift _) ≫ Pi.π _ j.as
          rw [Pi.lift_π, Category.assoc, Pi.lift_π, ← Category.assoc, Pi.lift_π,
            Category.assoc, act_mul]
        map_zero' := by
          apply limit.hom_ext; intro j
          change Pi.lift _ ≫ Pi.π _ j.as = (0 : End _) ≫ Pi.π _ j.as
          rw [Pi.lift_π, act_zero, comp_zero, end_zero_eq, zero_comp]
        map_add' := fun a b => by
          apply limit.hom_ext; intro j
          change Pi.lift _ ≫ Pi.π _ j.as = (Pi.lift _ + Pi.lift _) ≫ Pi.π _ j.as
          rw [Pi.lift_π, act_add, Preadditive.comp_add, Preadditive.add_comp, Pi.lift_π, Pi.lift_π]
        commutes' := fun r => by
          apply limit.hom_ext; intro j
          change Pi.lift _ ≫ Pi.π _ j.as = (algebraMap K (End _) r) ≫ Pi.π _ j.as
          rw [Pi.lift_π, act_algMap, Linear.comp_smul, Category.comp_id,
            end_algMap_eq, Linear.smul_comp, Category.id_comp] } }

def sExtProdFan {J : Type} [Finite J] (F : J → ScalarExt C K L) : Fan F :=
  Fan.mk (sExtProdObj F) fun j =>
    ⟨Pi.π (fun j => (F j).obj) j, fun a => by
      change Pi.π (fun j => (F j).obj) j ≫ (F j).act a =
        Pi.lift (f := fun j => (F j).obj) (fun k => Pi.π (fun j => (F j).obj) k ≫ (F k).act a) ≫
          Pi.π (fun j => (F j).obj) j
      simp [Pi.lift_π]⟩

def sExtProdIsLimit {J : Type} [Finite J] (F : J → ScalarExt C K L) :
    IsLimit (sExtProdFan F) :=
  Fan.IsLimit.mk (sExtProdFan F)
    (fun s =>
      ⟨Pi.lift (f := fun j => (F j).obj) fun j => (s.proj j).hom, fun a => by
        apply limit.hom_ext; intro j
        change (Pi.lift (f := fun j => (F j).obj) (fun k => (s.proj k).hom) ≫
            Pi.lift (f := fun j => (F j).obj) (fun k => Pi.π (fun j => (F j).obj) k ≫ (F k).act a)) ≫
            Pi.π (fun j => (F j).obj) j.as =
          (s.pt.act a ≫ Pi.lift (f := fun j => (F j).obj) (fun k => (s.proj k).hom)) ≫
            Pi.π (fun j => (F j).obj) j.as
        rw [Category.assoc, Pi.lift_π, ← Category.assoc, Pi.lift_π,
          Category.assoc, Pi.lift_π, (s.proj j.as).comm a]⟩)
    (fun s j => sExtHom_ext (by
      change Pi.lift (f := fun j => (F j).obj) (fun k => (s.proj k).hom) ≫ Pi.π _ j = (s.proj j).hom
      exact Pi.lift_π _ j))
    (fun s m hm => sExtHom_ext (by
      apply limit.hom_ext; intro j
      have hmj : m.hom ≫ Pi.π (fun k => (F k).obj) j.as = (s.proj j.as).hom := hom_eq (hm j.as)
      change m.hom ≫ Pi.π (fun k => (F k).obj) j.as =
        Pi.lift (f := fun k => (F k).obj) (fun k => (s.proj k).hom) ≫ Pi.π (fun k => (F k).obj) j.as
      rw [hmj, Pi.lift_π]))

instance sExtHasFiniteProducts : HasFiniteProducts (ScalarExt C K L) where
  out n := ⟨fun F =>
    letI : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      ⟨⟨⟨sExtProdFan (F.obj ∘ Discrete.mk), sExtProdIsLimit (F.obj ∘ Discrete.mk)⟩⟩⟩
    hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

def sExtKernelObj {M N : ScalarExt C K L} (f : M ⟶ N) : ScalarExt C K L where
  obj := kernel f.hom
  act :=
    { toFun := fun a =>
        kernel.lift f.hom (kernel.ι f.hom ≫ M.act a) (by
          rw [Category.assoc, ← f.comm a, ← Category.assoc, kernel.condition, zero_comp])
      map_one' := by
        apply (cancel_mono (kernel.ι f.hom)).mp
        simp [end_one_eq, act_one]
      map_mul' := fun a b => by
        apply (cancel_mono (kernel.ι f.hom)).mp
        change kernel.lift f.hom (kernel.ι f.hom ≫ M.act (a * b)) _ ≫ kernel.ι f.hom =
          (kernel.lift f.hom (kernel.ι f.hom ≫ M.act b) _ ≫
            kernel.lift f.hom (kernel.ι f.hom ≫ M.act a) _) ≫ kernel.ι f.hom
        rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← Category.assoc,
          kernel.lift_ι, Category.assoc, act_mul]
      map_zero' := by
        apply (cancel_mono (kernel.ι f.hom)).mp
        simp [end_zero_eq, act_zero]
      map_add' := fun a b => by
        apply (cancel_mono (kernel.ι f.hom)).mp
        rw [end_add_eq, Preadditive.add_comp, kernel.lift_ι, kernel.lift_ι, kernel.lift_ι,
          act_add, Preadditive.comp_add]
      commutes' := fun r => by
        apply (cancel_mono (kernel.ι f.hom)).mp
        rw [end_algMap_eq, Linear.smul_comp, Category.id_comp, kernel.lift_ι,
          act_algMap, Linear.comp_smul, Category.comp_id] }

def sExtKernelFork {M N : ScalarExt C K L} (f : M ⟶ N) : KernelFork f :=
  KernelFork.ofι (⟨kernel.ι f.hom, fun a => by
    change kernel.ι f.hom ≫ M.act a = kernel.lift f.hom (kernel.ι f.hom ≫ M.act a) _ ≫ kernel.ι f.hom
    exact (kernel.lift_ι _ _ _).symm⟩ : sExtKernelObj f ⟶ M) (sExtHom_ext (kernel.condition f.hom))

def sExtKernelIsLimit {M N : ScalarExt C K L} (f : M ⟶ N) : IsLimit (sExtKernelFork f) :=
  Fork.IsLimit.mk (sExtKernelFork f)
    (fun s =>
      ⟨kernel.lift f.hom s.ι.hom (by
        have h := hom_eq (Fork.condition s)
        rwa [sExt_comp_hom, comp_zero, sExt_zero_hom] at h), fun a => by
        apply (cancel_mono (kernel.ι f.hom)).mp
        change (kernel.lift f.hom s.ι.hom _ ≫ kernel.lift f.hom (kernel.ι f.hom ≫ M.act a) _) ≫ kernel.ι f.hom =
          (s.pt.act a ≫ kernel.lift f.hom s.ι.hom _) ≫ kernel.ι f.hom
        rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
          Category.assoc, kernel.lift_ι, s.ι.comm a]⟩)
    (fun s => sExtHom_ext (by
      change kernel.lift f.hom s.ι.hom _ ≫ kernel.ι f.hom = s.ι.hom
      exact kernel.lift_ι _ _ _))
    (fun s m hm => sExtHom_ext (by
      apply (cancel_mono (kernel.ι f.hom)).mp
      have := hom_eq hm
      change m.hom ≫ kernel.ι f.hom = kernel.lift f.hom s.ι.hom _ ≫ kernel.ι f.hom
      rw [kernel.lift_ι]
      exact this))

instance sExtHasKernels : HasKernels (ScalarExt C K L) where
  has_limit f := ⟨⟨⟨sExtKernelFork f, sExtKernelIsLimit f⟩⟩⟩

def sExtCokernelObj {M N : ScalarExt C K L} (f : M ⟶ N) : ScalarExt C K L where
  obj := cokernel f.hom
  act :=
    { toFun := fun a =>
        cokernel.desc f.hom (N.act a ≫ cokernel.π f.hom) (by
          rw [← Category.assoc, f.comm a, Category.assoc, cokernel.condition, comp_zero])
      map_one' := by
        apply (cancel_epi (cokernel.π f.hom)).mp
        simp [end_one_eq, act_one]
      map_mul' := fun a b => by
        apply (cancel_epi (cokernel.π f.hom)).mp
        rw [end_mul_eq, cokernel.π_desc, ← Category.assoc, cokernel.π_desc,
          Category.assoc, cokernel.π_desc, ← Category.assoc, act_mul]
      map_zero' := by
        apply (cancel_epi (cokernel.π f.hom)).mp
        simp [end_zero_eq, act_zero]
      map_add' := fun a b => by
        apply (cancel_epi (cokernel.π f.hom)).mp
        rw [end_add_eq, Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc, cokernel.π_desc,
          act_add, Preadditive.add_comp]
      commutes' := fun r => by
        apply (cancel_epi (cokernel.π f.hom)).mp
        rw [end_algMap_eq, Linear.comp_smul, Category.comp_id, cokernel.π_desc,
          act_algMap, Linear.smul_comp, Category.id_comp] }

def sExtCokernelCofork {M N : ScalarExt C K L} (f : M ⟶ N) : CokernelCofork f :=
  CokernelCofork.ofπ (⟨cokernel.π f.hom, fun a => by
    change cokernel.π f.hom ≫ cokernel.desc f.hom (N.act a ≫ cokernel.π f.hom) _ = N.act a ≫ cokernel.π f.hom
    exact cokernel.π_desc _ _ _⟩ : N ⟶ sExtCokernelObj f) (sExtHom_ext (cokernel.condition f.hom))

def sExtCokernelIsColimit {M N : ScalarExt C K L} (f : M ⟶ N) : IsColimit (sExtCokernelCofork f) :=
  Cofork.IsColimit.mk (sExtCokernelCofork f)
    (fun s =>
      ⟨cokernel.desc f.hom s.π.hom (by
        have h := hom_eq (Cofork.condition s)
        rwa [sExt_comp_hom, zero_comp, sExt_zero_hom] at h), fun a => by
        apply (cancel_epi (cokernel.π f.hom)).mp
        change cokernel.π f.hom ≫ (cokernel.desc f.hom s.π.hom _ ≫ s.pt.act a) =
          cokernel.π f.hom ≫ (cokernel.desc f.hom (N.act a ≫ cokernel.π f.hom) _ ≫ cokernel.desc f.hom s.π.hom _)
        rw [← Category.assoc, cokernel.π_desc, ← Category.assoc, cokernel.π_desc,
          Category.assoc, cokernel.π_desc, s.π.comm a]⟩)
    (fun s => sExtHom_ext (by
      change cokernel.π f.hom ≫ cokernel.desc f.hom s.π.hom _ = s.π.hom
      exact cokernel.π_desc _ _ _))
    (fun s m hm => sExtHom_ext (by
      apply (cancel_epi (cokernel.π f.hom)).mp
      have := hom_eq hm
      change cokernel.π f.hom ≫ m.hom = cokernel.π f.hom ≫ cokernel.desc f.hom s.π.hom _
      rw [cokernel.π_desc]
      exact this))

instance sExtHasCokernels : HasCokernels (ScalarExt C K L) where
  has_colimit f := ⟨⟨⟨sExtCokernelCofork f, sExtCokernelIsColimit f⟩⟩⟩

lemma mono_iff_res_mono {M N : ScalarExt C K L} (f : M ⟶ N) : Mono f ↔ Mono f.hom := by
  constructor
  · intro hf
    rw [Preadditive.mono_iff_cancel_zero]
    intro W g hg
    let k : sExtKernelObj f ⟶ M := (sExtKernelFork f).ι
    have hk_eq : k ≫ f = 0 := sExtHom_ext (kernel.condition f.hom)
    have hk0 : k = 0 := (cancel_mono f).mp (by simpa using hk_eq : k ≫ f = 0 ≫ f)
    have hk_hom0 : kernel.ι f.hom = 0 := congrArg ScalarExtHom.hom hk0
    have hl : kernel.lift f.hom g hg ≫ kernel.ι f.hom = g := kernel.lift_ι _ _ _
    rw [hk_hom0, comp_zero] at hl
    exact hl.symm
  · intro hf
    exact ⟨fun {W} g h hgh => sExtHom_ext ((cancel_mono f.hom).mp (congrArg ScalarExtHom.hom hgh))⟩

lemma epi_iff_res_epi {M N : ScalarExt C K L} (f : M ⟶ N) : Epi f ↔ Epi f.hom := by
  constructor
  · intro hf
    rw [Preadditive.epi_iff_cancel_zero]
    intro W g hg
    let q : N ⟶ sExtCokernelObj f := (sExtCokernelCofork f).π
    have hq_eq : f ≫ q = 0 := sExtHom_ext (cokernel.condition f.hom)
    have hq0 : q = 0 := (cancel_epi f).mp (by simpa using hq_eq : f ≫ q = f ≫ 0)
    have hq_hom0 : cokernel.π f.hom = 0 := congrArg ScalarExtHom.hom hq0
    have hd : cokernel.π f.hom ≫ cokernel.desc f.hom g hg = g := cokernel.π_desc _ _ _
    rw [hq_hom0, zero_comp] at hd
    exact hd.symm
  · intro hf
    exact ⟨fun {W} g h hgh => sExtHom_ext ((cancel_epi f.hom).mp (congrArg ScalarExtHom.hom hgh))⟩

def sExtNormalMono {M N : ScalarExt C K L} (f : M ⟶ N) [Mono f] : NormalMono f := by
  haveI : Mono f.hom := (mono_iff_res_mono f).mp inferInstance
  let g : N ⟶ sExtCokernelObj f := (sExtCokernelCofork f).π
  have hw : f ≫ g = 0 := sExtHom_ext (cokernel.condition f.hom)
  refine ⟨sExtCokernelObj f, g, hw, Fork.IsLimit.mk (KernelFork.ofι f hw) ?_ ?_ ?_⟩
  · intro s
    have hc : s.ι.hom ≫ cokernel.π f.hom = 0 := by
      have h := hom_eq (Fork.condition s)
      rw [comp_zero, sExt_zero_hom] at h
      exact h
    refine ⟨Abelian.monoLift f.hom s.ι.hom hc, fun a => ?_⟩
    apply (cancel_mono f.hom).mp
    change (Abelian.monoLift f.hom s.ι.hom hc ≫ M.act a) ≫ f.hom =
      (s.pt.act a ≫ Abelian.monoLift f.hom s.ι.hom hc) ≫ f.hom
    calc
      (Abelian.monoLift f.hom s.ι.hom hc ≫ M.act a) ≫ f.hom
          = Abelian.monoLift f.hom s.ι.hom hc ≫ (f.hom ≫ N.act a) := by
            rw [Category.assoc, ← f.comm a]
      _ = s.ι.hom ≫ N.act a := by rw [← Category.assoc, Abelian.monoLift_comp]
      _ = s.pt.act a ≫ s.ι.hom := s.ι.comm a
      _ = (s.pt.act a ≫ Abelian.monoLift f.hom s.ι.hom hc) ≫ f.hom := by
            rw [Category.assoc, Abelian.monoLift_comp]
  · intro s
    exact sExtHom_ext (Abelian.monoLift_comp f.hom s.ι.hom (by
      have h := hom_eq (Fork.condition s)
      rw [comp_zero, sExt_zero_hom] at h
      exact h))
  · intro s m hm
    apply sExtHom_ext
    apply (cancel_mono f.hom).mp
    have hfac : Abelian.monoLift f.hom s.ι.hom (by
      have h := hom_eq (Fork.condition s)
      rw [comp_zero, sExt_zero_hom] at h
      exact h) ≫ f.hom = s.ι.hom := Abelian.monoLift_comp _ _ _
    exact (hom_eq hm).trans hfac.symm

def sExtNormalEpi {M N : ScalarExt C K L} (f : M ⟶ N) [Epi f] : NormalEpi f := by
  haveI : Epi f.hom := (epi_iff_res_epi f).mp inferInstance
  let g : sExtKernelObj f ⟶ M := (sExtKernelFork f).ι
  have hw : g ≫ f = 0 := sExtHom_ext (kernel.condition f.hom)
  refine ⟨sExtKernelObj f, g, hw, Cofork.IsColimit.mk (CokernelCofork.ofπ f hw) ?_ ?_ ?_⟩
  · intro s
    have hc : kernel.ι f.hom ≫ s.π.hom = 0 := by
      have h := hom_eq (Cofork.condition s)
      rw [zero_comp, sExt_zero_hom] at h
      exact h
    refine ⟨Abelian.epiDesc f.hom s.π.hom hc, fun a => ?_⟩
    apply (cancel_epi f.hom).mp
    change f.hom ≫ (Abelian.epiDesc f.hom s.π.hom hc ≫ s.pt.act a) =
      f.hom ≫ (N.act a ≫ Abelian.epiDesc f.hom s.π.hom hc)
    calc
      f.hom ≫ (Abelian.epiDesc f.hom s.π.hom hc ≫ s.pt.act a)
          = s.π.hom ≫ s.pt.act a := by rw [← Category.assoc, Abelian.comp_epiDesc]
      _ = M.act a ≫ s.π.hom := s.π.comm a
      _ = (M.act a ≫ f.hom) ≫ Abelian.epiDesc f.hom s.π.hom hc := by
            rw [Category.assoc, Abelian.comp_epiDesc]
      _ = f.hom ≫ (N.act a ≫ Abelian.epiDesc f.hom s.π.hom hc) := by
            rw [← f.comm a, Category.assoc]
  · intro s
    exact sExtHom_ext (Abelian.comp_epiDesc f.hom s.π.hom (by
      have h := hom_eq (Cofork.condition s)
      rw [zero_comp, sExt_zero_hom] at h
      exact h))
  · intro s m hm
    apply sExtHom_ext
    apply (cancel_epi f.hom).mp
    have hfac : f.hom ≫ Abelian.epiDesc f.hom s.π.hom (by
      have h := hom_eq (Cofork.condition s)
      rw [zero_comp, sExt_zero_hom] at h
      exact h) = s.π.hom := Abelian.comp_epiDesc _ _ _
    exact (hom_eq hm).trans hfac.symm

def sExtAbelian : Abelian (ScalarExt C K L) :=
  haveI : IsNormalMonoCategory (ScalarExt C K L) := ⟨fun f hf => ⟨sExtNormalMono f⟩⟩
  haveI : IsNormalEpiCategory (ScalarExt C K L) := ⟨fun f hf => ⟨sExtNormalEpi f⟩⟩
  Abelian.mk

/-! ### Part 3: Induction functor and biadjunction `Ind ⊣ Res ⊣ Ind` -/

def indAct (db : DualBasis K L) (X : C) (a : L) :
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    (⨁ fun _ : Fin db.n => X) ⟶ (⨁ fun _ : Fin db.n => X) :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  biproduct.desc fun i => biproduct.lift fun j => Algebra.trace K L (a * db.b i * db.c j) • 𝟙 X

lemma indAct_entry (db : DualBasis K L) (X : C) (a : L) (i j : Fin db.n) :
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a ≫ biproduct.π (fun _ : Fin db.n => X) j =
      Algebra.trace K L (a * db.b i * db.c j) • 𝟙 X := by
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  simp [indAct]

def indObj (db : DualBasis K L) (X : C) : ScalarExt C K L :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  { obj := ⨁ fun _ : Fin db.n => X
    act :=
      { toFun := indAct db X
        map_one' := by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          rw [Category.assoc, indAct_entry, one_mul, db.trace_bc i j, end_one_eq,
            Category.comp_id, biproduct.ι_π]
          split_ifs <;> simp
        map_mul' := fun a₁ a₂ => by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          rw [end_mul_eq, Category.assoc, indAct_entry]
          have hcomp :
              biproduct.ι (fun _ : Fin db.n => X) i ≫
                (indAct db X a₂ ≫ indAct db X a₁) ≫ biproduct.π (fun _ : Fin db.n => X) j =
              ∑ k : Fin db.n,
                Algebra.trace K L (a₂ * db.b i * db.c k) •
                (Algebra.trace K L (a₁ * db.b k * db.c j) • 𝟙 X) := by
            calc
              biproduct.ι (fun _ : Fin db.n => X) i ≫
                  (indAct db X a₂ ≫ indAct db X a₁) ≫ biproduct.π (fun _ : Fin db.n => X) j
                  = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a₂) ≫
                      (𝟙 _ ≫ (indAct db X a₁ ≫ biproduct.π (fun _ : Fin db.n => X) j)) := by
                    simp [Category.assoc]
              _ = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a₂) ≫
                      ((∑ k : Fin db.n,
                        biproduct.π (fun _ : Fin db.n => X) k ≫ biproduct.ι (fun _ : Fin db.n => X) k) ≫
                        (indAct db X a₁ ≫ biproduct.π (fun _ : Fin db.n => X) j)) := by
                    rw [biproduct.total]
              _ = ∑ k : Fin db.n,
                    (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a₂ ≫
                      biproduct.π (fun _ : Fin db.n => X) k) ≫
                    (biproduct.ι (fun _ : Fin db.n => X) k ≫ indAct db X a₁ ≫
                      biproduct.π (fun _ : Fin db.n => X) j) := by
                    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
              _ = ∑ k : Fin db.n,
                    Algebra.trace K L (a₂ * db.b i * db.c k) •
                    (Algebra.trace K L (a₁ * db.b k * db.c j) • 𝟙 X) := by
                    congr 1; ext k
                    rw [indAct_entry, indAct_entry, Linear.smul_comp, Category.id_comp]
          rw [Category.assoc, hcomp]
          simp only [smul_smul, ← Finset.sum_smul]
          congr 1
          have hr := db.repr_b (a₂ * db.b i)
          calc
            Algebra.trace K L (a₁ * a₂ * db.b i * db.c j)
                = Algebra.trace K L (a₁ * (a₂ * db.b i) * db.c j) := by rw [mul_assoc a₁ a₂]
            _ = Algebra.trace K L (a₁ * (∑ k, Algebra.trace K L (a₂ * db.b i * db.c k) • db.b k) * db.c j) := by
                  rw [← hr]
            _ = ∑ k, Algebra.trace K L (a₂ * db.b i * db.c k) *
                  Algebra.trace K L (a₁ * db.b k * db.c j) := by
                  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
                    map_sum, map_smul, smul_eq_mul]
        map_zero' := by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          rw [Category.assoc, indAct_entry]
          simp [end_zero_eq]
        map_add' := fun a₁ a₂ => by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          have hL : biproduct.ι (fun _ : Fin db.n => X) i ≫
              (indAct db X a₁ + indAct db X a₂) ≫ biproduct.π (fun _ : Fin db.n => X) j =
            biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a₁ ≫ biproduct.π (fun _ : Fin db.n => X) j +
            biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a₂ ≫ biproduct.π (fun _ : Fin db.n => X) j := by
            rw [Preadditive.add_comp, Preadditive.comp_add]
          rw [end_add_eq, Category.assoc, indAct_entry, Category.assoc, hL, indAct_entry, indAct_entry,
            add_mul, add_mul, map_add, add_smul]
        commutes' := fun r => by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          rw [end_algMap_eq, Category.assoc, indAct_entry, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, smul_mul_assoc, one_mul, map_smul, db.trace_bc i j,
            Linear.comp_smul, Category.comp_id, Linear.smul_comp, biproduct.ι_π]
          split_ifs <;> simp } }

def indFunctor (db : DualBasis K L) : C ⥤ ScalarExt C K L :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  { obj := fun X => indObj db X
    map := fun {X Y} g =>
      ⟨biproduct.map fun _ => g, fun a => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        have h1 : biproduct.ι (fun _ : Fin db.n => X) i ≫
            biproduct.map (fun _ : Fin db.n => g) ≫ indAct db Y a ≫ biproduct.π (fun _ : Fin db.n => Y) j =
          Algebra.trace K L (a * db.b i * db.c j) • g := by
          rw [biproduct.ι_map_assoc, indAct_entry, Linear.comp_smul, Category.comp_id]
        have h2 : biproduct.ι (fun _ : Fin db.n => X) i ≫
            indAct db X a ≫ biproduct.map (fun _ : Fin db.n => g) ≫ biproduct.π (fun _ : Fin db.n => Y) j =
          Algebra.trace K L (a * db.b i * db.c j) • g := by
          rw [biproduct.map_π, ← Category.assoc (indAct db X a),
            ← Category.assoc (biproduct.ι (fun _ : Fin db.n => X) i), indAct_entry,
            Linear.smul_comp, Category.id_comp]
        have hactY : (indObj db Y).act a = indAct db Y a := rfl
        have hactX : (indObj db X).act a = indAct db X a := rfl
        change (biproduct.ι (fun _ : Fin db.n => X) i ≫
            biproduct.map (fun _ : Fin db.n => g) ≫ (indObj db Y).act a) ≫
              biproduct.π (fun _ : Fin db.n => Y) j =
          (biproduct.ι (fun _ : Fin db.n => X) i ≫
            (indObj db X).act a ≫ biproduct.map (fun _ : Fin db.n => g)) ≫
              biproduct.π (fun _ : Fin db.n => Y) j
        rw [hactY, hactX]
        calc
          (biproduct.ι (fun _ : Fin db.n => X) i ≫
              biproduct.map (fun _ : Fin db.n => g) ≫ indAct db Y a) ≫
                biproduct.π (fun _ : Fin db.n => Y) j
              = biproduct.ι (fun _ : Fin db.n => X) i ≫
                  (biproduct.map (fun _ : Fin db.n => g) ≫ indAct db Y a) ≫
                    biproduct.π (fun _ : Fin db.n => Y) j := by
                simp only [Category.assoc]
          _ = biproduct.ι (fun _ : Fin db.n => X) i ≫
                biproduct.map (fun _ : Fin db.n => g) ≫ indAct db Y a ≫
                  biproduct.π (fun _ : Fin db.n => Y) j := by
                rw [Category.assoc (biproduct.map (fun _ : Fin db.n => g))]
          _ = Algebra.trace K L (a * db.b i * db.c j) • g := h1
          _ = biproduct.ι (fun _ : Fin db.n => X) i ≫
                indAct db X a ≫ biproduct.map (fun _ : Fin db.n => g) ≫
                  biproduct.π (fun _ : Fin db.n => Y) j := h2.symm
          _ = biproduct.ι (fun _ : Fin db.n => X) i ≫
                (indAct db X a ≫ biproduct.map (fun _ : Fin db.n => g)) ≫
                  biproduct.π (fun _ : Fin db.n => Y) j := by
                rw [← Category.assoc (indAct db X a)]
          _ = (biproduct.ι (fun _ : Fin db.n => X) i ≫
                indAct db X a ≫ biproduct.map (fun _ : Fin db.n => g)) ≫
                  biproduct.π (fun _ : Fin db.n => Y) j := by
                exact (Category.assoc _ _ _).symm⟩
    map_id := fun X => sExtHom_ext (by
      apply biproduct.hom_ext
      intro j
      change biproduct.map (fun _ : Fin db.n => 𝟙 X) ≫ biproduct.π (fun _ : Fin db.n => X) j =
        𝟙 _ ≫ biproduct.π (fun _ : Fin db.n => X) j
      rw [biproduct.map_π, Category.comp_id, Category.id_comp])
    map_comp := fun {X Y Z} f g => sExtHom_ext (by
      apply biproduct.hom_ext
      intro j
      change biproduct.map (fun _ : Fin db.n => f ≫ g) ≫ biproduct.π (fun _ : Fin db.n => Z) j =
        (biproduct.map (fun _ : Fin db.n => f) ≫ biproduct.map (fun _ : Fin db.n => g)) ≫
          biproduct.π (fun _ : Fin db.n => Z) j
      rw [biproduct.map_π, Category.assoc, biproduct.map_π, biproduct.map_π_assoc]) }

def indUnit (db : DualBasis K L) (X : C) : X ⟶ (indObj db X).obj :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  ∑ i : Fin db.n, Algebra.trace K L (db.c i) • biproduct.ι (fun _ : Fin db.n => X) i

def indCounit (db : DualBasis K L) (X : C) : (indObj db X).obj ⟶ X :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  biproduct.desc fun i => Algebra.trace K L (db.b i) • 𝟙 X

lemma indUnit_act (db : DualBasis K L) (X : C) (j : Fin db.n) :
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    indUnit db X ≫ (indObj db X).act (db.b j) = biproduct.ι (fun _ : Fin db.n => X) j := by
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  apply biproduct.hom_ext
  intro k
  have hact : (indObj db X).act (db.b j) = indAct db X (db.b j) := rfl
  rw [hact]
  trans indUnit db X ≫ indAct db X (db.b j) ≫ biproduct.π (fun _ : Fin db.n => X) k
  · exact Category.assoc _ _ _
  dsimp only [indUnit]
  trans ∑ i : Fin db.n, (Algebra.trace K L (db.c i) • biproduct.ι (fun _ : Fin db.n => X) i) ≫
      (indAct db X (db.b j) ≫ biproduct.π (fun _ : Fin db.n => X) k)
  · exact Preadditive.sum_comp _ _ _
  rw [biproduct.ι_π]
  simp only [Linear.smul_comp, Category.assoc, indAct_entry, smul_smul, ← Finset.sum_smul]
  have hsum :
      ∑ i : Fin db.n, Algebra.trace K L (db.c i) * Algebra.trace K L (db.b j * db.b i * db.c k) =
        if j = k then 1 else 0 := by
    calc
      ∑ i : Fin db.n, Algebra.trace K L (db.c i) * Algebra.trace K L (db.b j * db.b i * db.c k)
          = Algebra.trace K L (db.b j * (∑ i, Algebra.trace K L (1 * db.c i) • db.b i) * db.c k) := by
            simp only [one_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
              map_sum, map_smul, smul_eq_mul]
      _ = Algebra.trace K L (db.b j * db.c k) := by rw [← db.repr_b 1, mul_one]
      _ = if j = k then 1 else 0 := db.trace_bc j k
  rw [hsum]
  split_ifs <;> simp

lemma act_indCounit (db : DualBasis K L) (X : C) (j : Fin db.n) :
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    (indObj db X).act (db.c j) ≫ indCounit db X = biproduct.π (fun _ : Fin db.n => X) j := by
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  apply biproduct.hom_ext'
  intro i
  change biproduct.ι (fun _ : Fin db.n => X) i ≫
      indAct db X (db.c j) ≫ biproduct.desc (fun k => Algebra.trace K L (db.b k) • 𝟙 X) =
    biproduct.ι (fun _ : Fin db.n => X) i ≫ biproduct.π (fun _ : Fin db.n => X) j
  rw [biproduct.ι_π]
  have h1 :
      biproduct.ι (fun _ : Fin db.n => X) i ≫
        indAct db X (db.c j) ≫ biproduct.desc (fun k => Algebra.trace K L (db.b k) • 𝟙 X) =
      ∑ k : Fin db.n,
        Algebra.trace K L (db.c j * db.b i * db.c k) • (Algebra.trace K L (db.b k) • 𝟙 X) := by
    calc
      biproduct.ι (fun _ : Fin db.n => X) i ≫
          indAct db X (db.c j) ≫ biproduct.desc (fun k => Algebra.trace K L (db.b k) • 𝟙 X)
          = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X (db.c j)) ≫
              (𝟙 _ ≫ biproduct.desc (fun k => Algebra.trace K L (db.b k) • 𝟙 X)) := by
            simp [Category.assoc]
      _ = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X (db.c j)) ≫
              ((∑ k : Fin db.n,
                biproduct.π (fun _ : Fin db.n => X) k ≫ biproduct.ι (fun _ : Fin db.n => X) k) ≫
                biproduct.desc (fun k => Algebra.trace K L (db.b k) • 𝟙 X)) := by
            rw [biproduct.total]
      _ = ∑ k : Fin db.n,
            (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X (db.c j) ≫
              biproduct.π (fun _ : Fin db.n => X) k) ≫
            (Algebra.trace K L (db.b k) • 𝟙 X) := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            congr 1; ext k; simp only [Category.assoc, biproduct.ι_desc]
      _ = ∑ k : Fin db.n,
            Algebra.trace K L (db.c j * db.b i * db.c k) • (Algebra.trace K L (db.b k) • 𝟙 X) := by
            congr 1; ext k; rw [indAct_entry, Linear.smul_comp, Category.id_comp]
  rw [h1]
  simp only [smul_smul, ← Finset.sum_smul]
  have hsum :
      ∑ k : Fin db.n, Algebra.trace K L (db.c j * db.b i * db.c k) * Algebra.trace K L (db.b k) =
        if i = j then 1 else 0 := by
    calc
      ∑ k : Fin db.n, Algebra.trace K L (db.c j * db.b i * db.c k) * Algebra.trace K L (db.b k)
          = Algebra.trace K L (∑ k, Algebra.trace K L (db.c j * db.b i * db.c k) • db.b k) := by
            simp [map_sum, map_smul, smul_eq_mul]
      _ = Algebra.trace K L (db.b i * db.c j) := by rw [← db.repr_b (db.c j * db.b i), mul_comm]
      _ = if i = j then 1 else 0 := db.trace_bc i j
  rw [hsum]
  split_ifs <;> simp

def indAdjRes (db : DualBasis K L) : indFunctor db ⊣ resFunctor C K L :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  Adjunction.mkOfHomEquiv
    { homEquiv := fun (X : C) (M : ScalarExt C K L) =>
        ({ toFun := fun (φ : indObj db X ⟶ M) => indUnit db X ≫ φ.hom
           invFun := fun (ψ : X ⟶ M.obj) =>
            ⟨biproduct.desc fun i => ψ ≫ M.act (db.b i), fun a => by
              apply biproduct.hom_ext'
              intro i
              change biproduct.ι (fun _ : Fin db.n => X) i ≫
                  biproduct.desc (fun k => ψ ≫ M.act (db.b k)) ≫ M.act a =
                biproduct.ι (fun _ : Fin db.n => X) i ≫
                  indAct db X a ≫ biproduct.desc (fun k => ψ ≫ M.act (db.b k))
              rw [← Category.assoc, biproduct.ι_desc]
              have hL :
                  biproduct.ι (fun _ : Fin db.n => X) i ≫
                    indAct db X a ≫ biproduct.desc (fun k => ψ ≫ M.act (db.b k)) =
                  ∑ k : Fin db.n,
                    Algebra.trace K L (a * db.b i * db.c k) • (ψ ≫ M.act (db.b k)) := by
                calc
                  biproduct.ι (fun _ : Fin db.n => X) i ≫
                      indAct db X a ≫ biproduct.desc (fun k => ψ ≫ M.act (db.b k))
                      = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a) ≫
                          (𝟙 _ ≫ biproduct.desc (fun k => ψ ≫ M.act (db.b k))) := by
                        simp only [Category.id_comp, Category.assoc]
                  _ = (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a) ≫
                          ((∑ k : Fin db.n,
                            biproduct.π (fun _ : Fin db.n => X) k ≫
                              biproduct.ι (fun _ : Fin db.n => X) k) ≫
                            biproduct.desc (fun k => ψ ≫ M.act (db.b k))) := by
                        rw [biproduct.total]
                  _ = ∑ k : Fin db.n,
                        (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a ≫
                          biproduct.π (fun _ : Fin db.n => X) k) ≫ (ψ ≫ M.act (db.b k)) := by
                        rw [Preadditive.sum_comp, Preadditive.comp_sum]
                        congr 1; ext k
                        simp only [Category.assoc, biproduct.ι_desc]
                  _ = ∑ k : Fin db.n,
                        Algebra.trace K L (a * db.b i * db.c k) • (ψ ≫ M.act (db.b k)) := by
                        congr 1; ext k; rw [indAct_entry, Linear.smul_comp, Category.id_comp]
              rw [hL]
              calc
                (ψ ≫ M.act (db.b i)) ≫ M.act a
                    = ψ ≫ (M.act (db.b i) ≫ M.act a) := Category.assoc _ _ _
                _ = ψ ≫ M.act (a * db.b i) := by rw [← act_mul]
                _ = ψ ≫ M.act (∑ k, Algebra.trace K L (a * db.b i * db.c k) • db.b k) := by
                      rw [← db.repr_b (a * db.b i)]
                _ = ∑ k : Fin db.n,
                      Algebra.trace K L (a * db.b i * db.c k) • (ψ ≫ M.act (db.b k)) := by
                      rw [map_sum, Preadditive.comp_sum]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [act_smul, Linear.comp_smul]⟩
           left_inv := fun (φ : indObj db X ⟶ M) => by
            apply sExtHom_ext
            apply biproduct.hom_ext'
            intro i
            change biproduct.ι (fun _ : Fin db.n => X) i ≫
                biproduct.desc (fun k => (indUnit db X ≫ φ.hom) ≫ M.act (db.b k)) =
              biproduct.ι (fun _ : Fin db.n => X) i ≫ φ.hom
            rw [biproduct.ι_desc, Category.assoc, φ.comm (db.b i), ← Category.assoc, indUnit_act]
            rfl
           right_inv := fun (ψ : X ⟶ M.obj) => by
            change indUnit db X ≫ biproduct.desc (fun k => ψ ≫ M.act (db.b k)) = ψ
            calc
              (∑ i : Fin db.n, Algebra.trace K L (db.c i) • biproduct.ι (fun _ : Fin db.n => X) i) ≫
                  biproduct.desc (fun k => ψ ≫ M.act (db.b k))
                  = ∑ i : Fin db.n,
                      (Algebra.trace K L (db.c i) • biproduct.ι (fun _ : Fin db.n => X) i) ≫
                        biproduct.desc (fun k => ψ ≫ M.act (db.b k)) := by
                    exact Preadditive.sum_comp _ _ _
              _ = ∑ i : Fin db.n, Algebra.trace K L (db.c i) • (ψ ≫ M.act (db.b i)) := by
                    congr 1; ext i; rw [Linear.smul_comp, biproduct.ι_desc]
              _ = ψ ≫ M.act (∑ i : Fin db.n, Algebra.trace K L (1 * db.c i) • db.b i) := by
                    rw [map_sum, Preadditive.comp_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [one_mul, act_smul, Linear.comp_smul]
              _ = ψ := by rw [← db.repr_b 1, act_one, Category.comp_id] } :
          (indObj db X ⟶ M) ≃ (X ⟶ M.obj))
      homEquiv_naturality_left_symm := fun {X' X M} (f : X' ⟶ X) (g : X ⟶ M.obj) => by
        apply sExtHom_ext
        apply biproduct.hom_ext'
        intro i
        change biproduct.ι (fun _ : Fin db.n => X') i ≫
            biproduct.desc (fun k => (f ≫ g) ≫ M.act (db.b k)) =
          biproduct.ι (fun _ : Fin db.n => X') i ≫
            biproduct.map (fun _ : Fin db.n => f) ≫ biproduct.desc (fun k => g ≫ M.act (db.b k))
        rw [biproduct.ι_desc, biproduct.ι_map_assoc, biproduct.ι_desc, Category.assoc]
      homEquiv_naturality_right := fun {X M M'} (f : indObj db X ⟶ M) (g : M ⟶ M') => by
        change indUnit db X ≫ (f.hom ≫ g.hom) = (indUnit db X ≫ f.hom) ≫ g.hom
        exact (Category.assoc _ _ _).symm }

def resAdjInd (db : DualBasis K L) : resFunctor C K L ⊣ indFunctor db :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  Adjunction.mkOfHomEquiv
    { homEquiv := fun (M : ScalarExt C K L) (X : C) =>
        ({ toFun := fun (ψ : M.obj ⟶ X) =>
            ⟨biproduct.lift fun i => M.act (db.c i) ≫ ψ, fun a => by
              apply biproduct.hom_ext
              intro j
              have hgoal := @Category.assoc C _ _ _ _ _
                (biproduct.lift (fun i => M.act (db.c i) ≫ ψ))
                (indAct db X a) (biproduct.π (fun _ : Fin db.n => X) j)
              change (biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫ indAct db X a) ≫
                  biproduct.π (fun _ : Fin db.n => X) j =
                (M.act a ≫ biproduct.lift (fun i => M.act (db.c i) ≫ ψ)) ≫
                  biproduct.π (fun _ : Fin db.n => X) j
              rw [hgoal, Category.assoc (M.act a), biproduct.lift_π]
              have hR :
                  biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫
                    indAct db X a ≫ biproduct.π (fun _ : Fin db.n => X) j =
                  ∑ i : Fin db.n,
                    Algebra.trace K L (a * db.b i * db.c j) • (M.act (db.c i) ≫ ψ) := by
                calc
                  biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫
                      indAct db X a ≫ biproduct.π (fun _ : Fin db.n => X) j
                      = (biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫ 𝟙 _) ≫
                          (indAct db X a ≫ biproduct.π (fun _ : Fin db.n => X) j) := by
                        simp only [Category.comp_id]
                  _ = (biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫
                          (∑ i : Fin db.n,
                            biproduct.π (fun _ : Fin db.n => X) i ≫
                              biproduct.ι (fun _ : Fin db.n => X) i)) ≫
                          (indAct db X a ≫ biproduct.π (fun _ : Fin db.n => X) j) := by
                        rw [biproduct.total]
                  _ = ∑ i : Fin db.n,
                        (M.act (db.c i) ≫ ψ) ≫
                          (biproduct.ι (fun _ : Fin db.n => X) i ≫ indAct db X a ≫
                            biproduct.π (fun _ : Fin db.n => X) j) := by
                        rw [Preadditive.comp_sum, Preadditive.sum_comp]
                        congr 1; ext i
                        simp only [Category.assoc, biproduct.lift_π_assoc]
                  _ = ∑ i : Fin db.n,
                        Algebra.trace K L (a * db.b i * db.c j) • (M.act (db.c i) ≫ ψ) := by
                        congr 1; ext i; rw [indAct_entry, Linear.comp_smul, Category.comp_id]
              rw [hR]
              calc
                ∑ i : Fin db.n, Algebra.trace K L (a * db.b i * db.c j) • (M.act (db.c i) ≫ ψ)
                    = M.act (∑ i : Fin db.n, Algebra.trace K L (db.b i * (a * db.c j)) • db.c i) ≫ ψ := by
                      rw [map_sum, Preadditive.sum_comp]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [act_smul, Linear.smul_comp]
                      congr 2; ring
                _ = M.act (a * db.c j) ≫ ψ := by rw [← db.repr_c (a * db.c j)]
                _ = M.act (db.c j * a) ≫ ψ := by rw [mul_comm a (db.c j)]
                _ = M.act a ≫ M.act (db.c j) ≫ ψ := by rw [act_mul, Category.assoc]⟩
           invFun := fun (φ : M ⟶ indObj db X) => φ.hom ≫ indCounit db X
           left_inv := fun (ψ : M.obj ⟶ X) => by
            change biproduct.lift (fun i => M.act (db.c i) ≫ ψ) ≫
              biproduct.desc (fun i => Algebra.trace K L (db.b i) • 𝟙 X) = ψ
            rw [biproduct.lift_desc]
            calc
              ∑ i : Fin db.n, (M.act (db.c i) ≫ ψ) ≫ (Algebra.trace K L (db.b i) • 𝟙 X)
                  = ∑ i : Fin db.n, Algebra.trace K L (db.b i) • (M.act (db.c i) ≫ ψ) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Linear.comp_smul, Category.comp_id]
              _ = M.act (∑ i : Fin db.n, Algebra.trace K L (db.b i * 1) • db.c i) ≫ ψ := by
                    rw [map_sum, Preadditive.sum_comp]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [mul_one, act_smul, Linear.smul_comp]
              _ = ψ := by rw [← db.repr_c 1, act_one, Category.id_comp]
           right_inv := fun (φ : M ⟶ indObj db X) => by
            apply sExtHom_ext
            apply biproduct.hom_ext
            intro j
            change biproduct.lift (fun i => M.act (db.c i) ≫ φ.hom ≫ indCounit db X) ≫
                biproduct.π (fun _ : Fin db.n => X) j =
              φ.hom ≫ biproduct.π (fun _ : Fin db.n => X) j
            rw [biproduct.lift_π, ← Category.assoc, ← φ.comm (db.c j), Category.assoc, act_indCounit] } :
          (M.obj ⟶ X) ≃ (M ⟶ indObj db X))
      homEquiv_naturality_left_symm := fun {M' M X} (f : M' ⟶ M) (g : M ⟶ indObj db X) => by
        change (f.hom ≫ g.hom) ≫ indCounit db X = f.hom ≫ (g.hom ≫ indCounit db X)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {M X X'} (f : M.obj ⟶ X) (g : X ⟶ X') => by
        apply sExtHom_ext
        apply biproduct.hom_ext
        intro j
        change biproduct.lift (fun i => M.act (db.c i) ≫ (f ≫ g)) ≫
            biproduct.π (fun _ : Fin db.n => X') j =
          (biproduct.lift (fun i => M.act (db.c i) ≫ f) ≫ biproduct.map (fun _ : Fin db.n => g)) ≫
            biproduct.π (fun _ : Fin db.n => X') j
        rw [biproduct.lift_π, Category.assoc, biproduct.map_π, biproduct.lift_π_assoc, Category.assoc] }

/-! ### Part 4: Semisimplicity lemmas -/

lemma isSemisimple_of_iso {D : Type 1} [Category.{0} D] {X Y : D}
    (e : X ≅ Y) (hX : IsSemisimple X) : IsSemisimple Y := by
  intro N ι hι
  have : Mono (ι ≫ e.inv) := mono_comp _ _
  obtain ⟨r, hr⟩ := hX (ι ≫ e.inv) inferInstance
  refine ⟨e.inv ≫ r, ?_⟩
  rw [← Category.assoc, hr]

lemma isSemisimple_of_zero {D : Type 1} [Category.{0} D] [Preadditive D]
    {X : D} (hX : IsZero X) : IsSemisimple X := by
  intro N ι _
  have hN : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono ι).mp
    exact hX.eq_of_tgt _ _
  exact ⟨0, hN.eq_of_tgt _ _⟩

lemma isSemisimple_of_simple {D : Type 1} [Category.{0} D] [Abelian D]
    (X : D) [Simple X] : IsSemisimple X := by
  intro N ι hι
  by_cases h0 : ι = 0
  · have hN : IsZero N := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_mono ι).mp
      simp [h0]
    exact ⟨0, hN.eq_of_tgt _ _⟩
  · haveI : IsIso ι := isIso_of_mono_of_nonzero h0
    exact ⟨inv ι, IsIso.hom_inv_id ι⟩

lemma isSemisimple_of_splitEpi {D : Type 1} [Category.{0} D]
    {X Y : D} (p : X ⟶ Y) (s : Y ⟶ X) (hsp : s ≫ p = 𝟙 Y)
    (hX : IsSemisimple X) : IsSemisimple Y := by
  intro N ι hι
  have : Mono s := SplitMono.mono ⟨p, hsp⟩
  have : Mono (ι ≫ s) := mono_comp _ _
  obtain ⟨r, hr⟩ := hX (ι ≫ s) inferInstance
  refine ⟨s ≫ r, ?_⟩
  rw [← Category.assoc, hr]

lemma isSemisimple_of_epi {D : Type 1} [Category.{0} D] [Abelian D]
    {X Y : D} (p : X ⟶ Y) [Epi p] (hX : IsSemisimple X) : IsSemisimple Y := by
  obtain ⟨r, hr⟩ := hX (kernel.ι p) inferInstance
  have hq : (𝟙 X - r ≫ kernel.ι p) ≫ p = p := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, kernel.condition, comp_zero, sub_zero]
  have hker_r : kernel.ι p ≫ (𝟙 X - r ≫ kernel.ι p) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  let s : Y ⟶ X := Abelian.epiDesc p (𝟙 X - r ≫ kernel.ι p) hker_r
  have hs : p ≫ s = 𝟙 X - r ≫ kernel.ι p := Abelian.comp_epiDesc p _ hker_r
  have hsp : s ≫ p = 𝟙 Y := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hs, hq, Category.comp_id]
  exact isSemisimple_of_splitEpi p s hsp hX

lemma isSemisimple_biprod {D : Type 1} [Category.{0} D] [Abelian D]
    {X Y : D} (hX : IsSemisimple X) (hY : IsSemisimple Y) : IsSemisimple (X ⊞ Y) := by
  intro N ι hι
  let f : N ⟶ X := ι ≫ biprod.fst
  let g : N ⟶ Y := ι ≫ biprod.snd
  let k : kernel f ⟶ N := kernel.ι f
  haveI : Mono (k ≫ g) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W t ht
    have htf : (t ≫ k) ≫ f = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
    have htg : (t ≫ k) ≫ g = 0 := by simpa [Category.assoc] using ht
    have htι : (t ≫ k) ≫ ι = 0 := by
      apply biprod.hom_ext
      · simpa [f, Category.assoc] using htf
      · simpa [g, Category.assoc] using htg
    have htk : t ≫ k = 0 := (cancel_mono ι).mp (by simpa using htι)
    exact (cancel_mono k).mp (by simpa using htk)
  obtain ⟨r₁, hr₁⟩ := hY (k ≫ g) inferInstance
  let s₁ : N ⟶ kernel f := g ≫ r₁
  have hk_s₁ : k ≫ s₁ = 𝟙 (kernel f) := by simpa [s₁, Category.assoc] using hr₁
  let e : kernel s₁ ⟶ N := kernel.ι s₁
  haveI : Mono (e ≫ f) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W t ht
    have ht1 : (t ≫ e) ≫ f = 0 := by simpa [Category.assoc] using ht
    let u : W ⟶ kernel f := kernel.lift f (t ≫ e) ht1
    have hu : u ≫ k = t ≫ e := kernel.lift_ι f (t ≫ e) ht1
    have hu0 : u = 0 := by
      have : u ≫ (k ≫ s₁) = 0 := by rw [← Category.assoc, hu, Category.assoc, kernel.condition, comp_zero]
      rwa [hk_s₁, Category.comp_id] at this
    have hte0 : t ≫ e = 0 := by rw [← hu, hu0, zero_comp]
    exact (cancel_mono e).mp (by simpa using hte0)
  obtain ⟨r₂, hr₂⟩ := hX (e ≫ f) inferInstance
  refine ⟨biprod.desc (r₂ ≫ e) (r₁ ≫ k), ?_⟩
  let w : N ⟶ N := ι ≫ biprod.desc (r₂ ≫ e) (r₁ ≫ k)
  have hw_eq : w = f ≫ r₂ ≫ e + s₁ ≫ k := by
    calc
      w = ι ≫ (𝟙 (X ⊞ Y) ≫ biprod.desc (r₂ ≫ e) (r₁ ≫ k)) := by simp [w]
      _ = ι ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            biprod.desc (r₂ ≫ e) (r₁ ≫ k)) := by rw [biprod.total]
      _ = ι ≫ (biprod.fst ≫ r₂ ≫ e + biprod.snd ≫ r₁ ≫ k) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc,
              biprod.inl_desc, biprod.inr_desc]
      _ = f ≫ r₂ ≫ e + s₁ ≫ k := by
            rw [Preadditive.comp_add]; simp only [f, g, s₁, Category.assoc]
  have hk_w : k ≫ w = k := by
    rw [hw_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      kernel.condition, zero_comp, zero_comp, zero_add, ← Category.assoc, hk_s₁, Category.id_comp]
  have he_w : e ≫ w = e := by
    have h1 : e ≫ f ≫ r₂ ≫ e = e := by
      calc e ≫ f ≫ r₂ ≫ e = ((e ≫ f) ≫ r₂) ≫ e := by simp only [Category.assoc]
        _ = e := by rw [hr₂, Category.id_comp]
    have h2 : e ≫ s₁ ≫ k = 0 := by
      rw [← Category.assoc e s₁ k, kernel.condition s₁, zero_comp]
    rw [hw_eq, Preadditive.comp_add, h1, h2, add_zero]
  have hd_eq : (𝟙 N - s₁ ≫ k) ≫ s₁ = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hk_s₁, Category.comp_id, sub_self]
  let d : N ⟶ kernel s₁ := kernel.lift s₁ (𝟙 N - s₁ ≫ k) hd_eq
  have hd : d ≫ e = 𝟙 N - s₁ ≫ k := kernel.lift_ι s₁ (𝟙 N - s₁ ≫ k) hd_eq
  calc
    w = (s₁ ≫ k + d ≫ e) ≫ w := by rw [hd]; simp
    _ = s₁ ≫ (k ≫ w) + d ≫ (e ≫ w) := by simp [Preadditive.add_comp, Category.assoc]
    _ = s₁ ≫ k + d ≫ e := by rw [hk_w, he_w]
    _ = 𝟙 N := by rw [hd]; simp

lemma isSemisimple_biproduct_fin {D : Type 1} [Category.{0} D] [Abelian D]
    {X : D} (hX : IsSemisimple X) : ∀ n : ℕ,
      letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
      IsSemisimple (⨁ fun _ : Fin n => X)
  | 0 => by
    letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
    apply isSemisimple_of_zero
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim0
  | n + 1 => by
    letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
    let e : (⨁ fun _ : Fin (n + 1) => X) ≅ X ⊞ (⨁ fun _ : Fin n => X) :=
      { hom := biprod.lift (biproduct.π (fun _ : Fin (n + 1) => X) 0)
          (biproduct.lift fun i : Fin n => biproduct.π (fun _ : Fin (n + 1) => X) i.succ)
        inv := biprod.desc (biproduct.ι (fun _ : Fin (n + 1) => X) 0)
          (biproduct.desc fun i : Fin n => biproduct.ι (fun _ : Fin (n + 1) => X) i.succ)
        hom_inv_id := by
          have hmid :
              biproduct.lift (fun i : Fin n => biproduct.π (fun _ : Fin (n + 1) => X) i.succ) ≫
                biproduct.desc (fun i : Fin n => biproduct.ι (fun _ : Fin (n + 1) => X) i.succ) =
              ∑ i : Fin n,
                biproduct.π (fun _ : Fin (n + 1) => X) i.succ ≫
                  biproduct.ι (fun _ : Fin (n + 1) => X) i.succ := biproduct.lift_desc
          apply biproduct.hom_ext'
          intro j
          apply biproduct.hom_ext
          intro k
          rw [Category.assoc, biprod.lift_desc, hmid, Preadditive.add_comp, Preadditive.comp_add,
            Preadditive.sum_comp, Preadditive.comp_sum, Category.comp_id, biproduct.ι_π]
          refine Fin.cases ?_ ?_ j
          · refine Fin.cases ?_ ?_ k
            · simp [biproduct.ι_π, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
            · intro l
              simp only [biproduct.ι_π_assoc, biproduct.ι_π, Fin.succ_ne_zero,
                (Fin.succ_ne_zero l).symm, ↓reduceDIte, zero_comp, zero_add]
              rw [Finset.sum_eq_zero]
              · simp [(Fin.succ_ne_zero l).symm]
              · intro i _
                have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                rw [← Category.assoc, biproduct.ι_π_assoc, dif_neg hne, zero_comp, zero_comp]
          · intro i
            refine Fin.cases ?_ ?_ k
            · rw [← Category.assoc, biproduct.ι_π_assoc, dif_neg (Fin.succ_ne_zero i),
                zero_comp, zero_comp, zero_add]
              exact Finset.sum_eq_zero fun m _ => by
                have hne : m.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero m
                rw [Category.assoc, biproduct.ι_π, dif_neg hne, comp_zero, comp_zero]
            · intro l
              rw [← Category.assoc, biproduct.ι_π_assoc, dif_neg (Fin.succ_ne_zero i),
                zero_comp, zero_comp, zero_add]
              by_cases h : i = l
              · subst h
                rw [Finset.sum_eq_single i]
                · simp [biproduct.ι_π_assoc, biproduct.ι_π]
                · intro m _ hm
                  have hne : i.succ ≠ m.succ := fun heq => hm (Fin.succ_inj.mp heq).symm
                  rw [← Category.assoc, biproduct.ι_π_assoc, dif_neg hne, zero_comp, zero_comp]
                · intro hmem; exact (hmem (Finset.mem_univ i)).elim
              · rw [Finset.sum_eq_zero]
                · simp [biproduct.ι_π, Fin.succ_inj, h]
                · intro m _
                  by_cases hm : i = m
                  · subst hm
                    have hne : i.succ ≠ l.succ := fun heq => h (Fin.succ_inj.mp heq)
                    rw [← Category.assoc, biproduct.ι_π_assoc, dif_pos rfl, eqToHom_refl,
                      Category.id_comp, biproduct.ι_π, dif_neg hne]
                  · have hne : i.succ ≠ m.succ := fun heq => hm (Fin.succ_inj.mp heq)
                    rw [← Category.assoc, biproduct.ι_π_assoc, dif_neg hne, zero_comp, zero_comp]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp
            · apply biproduct.hom_ext; intro i
              simp [biproduct.ι_π, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
          · apply biprod.hom_ext
            · apply biproduct.hom_ext'; intro i
              simp [biproduct.ι_π, Fin.succ_ne_zero]
            · apply biproduct.hom_ext'; intro i
              apply biproduct.hom_ext; intro j
              by_cases h : i = j
              · subst h; simp [biproduct.ι_π]
              · simp [biproduct.ι_π, h, Fin.succ_inj] }
    exact isSemisimple_of_iso e.symm (isSemisimple_biprod hX (isSemisimple_biproduct_fin hX n))

/-! ### Part 5: Separable Maschke lemma and `Ind`, `Res` preserve semisimplicity -/

lemma ind_preserves_semisimple (db : DualBasis K L) (X : C) (hX : IsSemisimple X) :
    IsSemisimple ((indFunctor db).obj X) := by
  intro N ι hι
  have : Mono ι.hom := (mono_iff_res_mono ι).mp hι
  have hY : IsSemisimple ((indFunctor db).obj X).obj := isSemisimple_biproduct_fin hX db.n
  obtain ⟨r, hr⟩ := hY ι.hom inferInstance
  let Y := (indFunctor db).obj X
  let r' : Y.obj ⟶ N.obj := ∑ i : Fin db.n, Y.act (db.c i) ≫ r ≫ N.act (db.b i)
  have hcomm : ∀ a : L, r' ≫ N.act a = Y.act a ≫ r' := by
    intro a
    let β : L →ₗ[K] L →ₗ[K] (Y.obj ⟶ N.obj) :=
      { toFun := fun u =>
          { toFun := fun v => Y.act u ≫ r ≫ N.act v
            map_add' := fun v₁ v₂ => by
              rw [act_add, Preadditive.comp_add, Preadditive.comp_add]
            map_smul' := fun s v => by
              rw [act_smul, Linear.comp_smul, Linear.comp_smul, RingHom.id_apply] }
        map_add' := fun u₁ u₂ => by
          ext v
          change Y.act (u₁ + u₂) ≫ r ≫ N.act v =
            Y.act u₁ ≫ r ≫ N.act v + Y.act u₂ ≫ r ≫ N.act v
          rw [act_add, Preadditive.add_comp]
        map_smul' := fun s u => by
          ext v
          change Y.act (s • u) ≫ r ≫ N.act v = s • (Y.act u ≫ r ≫ N.act v)
          rw [act_smul, Linear.smul_comp] }
    have heq := db.equivar β a
    calc
      r' ≫ N.act a = ∑ i : Fin db.n, Y.act (db.c i) ≫ r ≫ N.act (db.b i * a) := by
        simp only [r', Preadditive.sum_comp, Category.assoc]
        congr 1; ext i; congr 2
        rw [mul_comm (db.b i) a, act_mul]
      _ = ∑ i : Fin db.n, Y.act (a * db.c i) ≫ r ≫ N.act (db.b i) := by
            simpa [β] using heq
      _ = Y.act a ≫ r' := by
        simp only [r', Preadditive.comp_sum]
        congr 1; ext i
        rw [mul_comm a (db.c i), act_mul]
        simp only [Category.assoc]
  have hret : ι.hom ≫ r' = 𝟙 N.obj := by
    calc
      ι.hom ≫ r' = ∑ i : Fin db.n, N.act (db.c i) ≫ (ι.hom ≫ r) ≫ N.act (db.b i) := by
        simp only [r', Preadditive.comp_sum]
        congr 1; ext i
        rw [← Category.assoc ι.hom, ι.comm (db.c i), Category.assoc, Category.assoc]
      _ = ∑ i : Fin db.n, N.act (db.b i * db.c i) := by
        congr 1; ext i
        rw [hr, Category.id_comp, act_mul]
      _ = N.act (∑ i : Fin db.n, db.b i * db.c i) := (map_sum N.act _ _).symm
      _ = 𝟙 N.obj := by rw [db.sum_bc, act_one]
  exact ⟨⟨r', hcomm⟩, sExtHom_ext hret⟩

lemma res_preserves_semisimple (db : DualBasis K L) (M : ScalarExt C K L)
    (hArt : IsArtinianObject ((resFunctor C K L).obj M)) (hM : IsSemisimple M) :
    IsSemisimple ((resFunctor C K L).obj M) := by
  letI : Abelian (ScalarExt C K L) := sExtAbelian
  haveI : (resFunctor C K L).PreservesMonomorphisms :=
    ⟨fun f hf => (mono_iff_res_mono f).mp hf⟩
  haveI : (resFunctor C K L).PreservesEpimorphisms :=
    ⟨fun f hf => (epi_iff_res_epi f).mp hf⟩
  haveI : (resFunctor C K L).Faithful := res_faithful
  have hwf_M : WellFounded (· < · : Subobject M.obj → Subobject M.obj → Prop) := by
    have hlt : WellFoundedLT (Subobject M.obj) :=
      (ObjectProperty.is_iff isArtinianObject M.obj).mp hArt
    exact hlt.wf
  have hwf : WellFoundedLT (Subobject M) := by
    refine ⟨Subrelation.wf (r := InvImage (· < ·) (fun S : Subobject M =>
      haveI : Mono S.arrow.hom := (mono_iff_res_mono S.arrow).mp inferInstance
      Subobject.mk S.arrow.hom)) ?_ (InvImage.wf _ hwf_M)⟩
    intro S₁ S₂ hlt
    haveI : Mono S₁.arrow.hom := (mono_iff_res_mono S₁.arrow).mp inferInstance
    haveI : Mono S₂.arrow.hom := (mono_iff_res_mono S₂.arrow).mp inferInstance
    change Subobject.mk S₁.arrow.hom < Subobject.mk S₂.arrow.hom
    have hle : Subobject.mk S₁.arrow.hom ≤ Subobject.mk S₂.arrow.hom :=
      Subobject.mk_le_mk_of_comm (Subobject.ofLE S₁ S₂ hlt.le).hom
        (hom_eq (Subobject.ofLE_arrow hlt.le))
    refine lt_of_le_of_ne hle ?_
    intro heq
    haveI : IsIso (Subobject.ofLE S₁ S₂ hlt.le).hom := by
      have hfac : (Subobject.ofLE S₁ S₂ hlt.le).hom ≫ S₂.arrow.hom = S₁.arrow.hom :=
        hom_eq (Subobject.ofLE_arrow hlt.le)
      let eIso : (Subobject.underlying.obj S₁).obj ≅ (Subobject.underlying.obj S₂).obj :=
        Subobject.isoOfMkEqMk S₁.arrow.hom S₂.arrow.hom heq
      have hcomp : (Subobject.ofLE S₁ S₂ hlt.le).hom = eIso.hom := by
        apply (cancel_mono S₂.arrow.hom).mp
        rw [hfac]
        simp [eIso]
      rw [hcomp]; infer_instance
    haveI : IsIso (Subobject.ofLE S₁ S₂ hlt.le) := isIso_of_res_isIso _
    have hge : S₂ ≤ S₁ :=
      Subobject.le_of_comm (inv (Subobject.ofLE S₁ S₂ hlt.le)) (by
        rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow])
    exact hlt.ne (le_antisymm hlt.le hge)
  by_contra hnot
  let bad : Set (Subobject M) := {S | ¬ IsSemisimple (Subobject.underlying.obj S).obj}
  have htop : (⊤ : Subobject M) ∈ bad := by
    intro htopSS
    apply hnot
    have hge : (Subobject.mk (𝟙 M)) ≤ (⊤ : Subobject M) := le_top
    haveI htop_iso : IsIso (⊤ : Subobject M).arrow := inferInstance
    haveI htop_res : IsIso (⊤ : Subobject M).arrow.hom :=
      ⟨⟨(inv (⊤ : Subobject M).arrow).hom,
        by rw [← sExt_comp_hom, IsIso.hom_inv_id, sExt_id_hom],
        by rw [← sExt_comp_hom, IsIso.inv_hom_id, sExt_id_hom]⟩⟩
    exact isSemisimple_of_iso (@asIso _ _ _ _ _ htop_res) htopSS
  obtain ⟨Ksub, hKbad, hKmin⟩ := hwf.wf.has_min bad ⟨⊤, htop⟩
  let Kobj : ScalarExt C K L := Subobject.underlying.obj Ksub
  have hKss : IsSemisimple Kobj := by
    intro N ι hι
    have : Mono (ι ≫ Ksub.arrow) := mono_comp _ _
    obtain ⟨r, hr⟩ := hM (ι ≫ Ksub.arrow) inferInstance
    exact ⟨Ksub.arrow ≫ r, by rw [← Category.assoc, hr]⟩
  have hKobj_ne : ¬ IsZero Kobj.obj := fun hz => hKbad (isSemisimple_of_zero hz)
  have hKobj_art : IsArtinianObject Kobj.obj := by
    haveI : Mono Ksub.arrow.hom := (mono_iff_res_mono Ksub.arrow).mp inferInstance
    exact (ObjectProperty.is_iff isArtinianObject Kobj.obj).mpr
      (isArtinianObject.prop_of_mono Ksub.arrow.hom ((ObjectProperty.is_iff isArtinianObject M.obj).mp hArt))
  by_cases hsimp : Simple Kobj
  · letI : Simple Kobj := hsimp
    letI : IsArtinianObject Kobj.obj := hKobj_art
    let U : C := simpleSubobject hKobj_ne
    let u : U ⟶ Kobj.obj := simpleSubobjectArrow hKobj_ne
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hU0 : IsZero U := by
        rw [IsZero.iff_id_eq_zero]
        apply (cancel_mono u).mp
        simp [hu0]
      exact Simple.not_isZero U hU0
    let φ : (indFunctor db).obj U ⟶ Kobj := ((indAdjRes db).homEquiv U Kobj).symm u
    have hφ_ne : φ ≠ 0 := by
      intro h0
      apply hu_ne
      have h1 : ((indAdjRes db).homEquiv U Kobj) φ = u := Equiv.apply_symm_apply _ u
      rw [← h1, h0]
      exact comp_zero
    haveI : Epi φ := epi_of_nonzero_to_simple hφ_ne
    haveI : Epi φ.hom := (epi_iff_res_epi φ).mp inferInstance
    have hUSS : IsSemisimple U := isSemisimple_of_simple U
    have hIndSS : IsSemisimple ((indFunctor db).obj U).obj :=
      isSemisimple_biproduct_fin hUSS db.n
    exact hKbad (isSemisimple_of_epi φ.hom hIndSS)
  · have hex : ∃ (N : ScalarExt C K L) (f : N ⟶ Kobj), Mono f ∧ f ≠ 0 ∧ ¬ IsIso f := by
      by_contra hall
      push_neg at hall
      apply hsimp
      refine ⟨fun {N} f hf => ⟨fun hiso h0 => ?_, fun hne => hall N f hf hne⟩⟩
      subst h0
      haveI : IsIso (0 : N ⟶ Kobj) := hiso
      have hzK : IsZero Kobj := by
        rw [IsZero.iff_id_eq_zero]
        rw [← IsIso.inv_hom_id (0 : N ⟶ Kobj), comp_zero]
      exact hKobj_ne (by
        rw [IsZero.iff_id_eq_zero]
        exact hom_eq (hzK.eq_of_src (𝟙 Kobj) 0))
    obtain ⟨N, f, hf_mono, hf_ne, hf_ni⟩ := hex
    haveI : Mono f := hf_mono
    obtain ⟨r, hr⟩ := hKss f inferInstance
    let Q : ScalarExt C K L := kernel r
    let q : Q ⟶ Kobj := kernel.ι r
    haveI : Mono q := inferInstance
    haveI : Mono q.hom := (mono_iff_res_mono q).mp inferInstance
    let S₁ : Subobject M := Subobject.mk (f ≫ Ksub.arrow)
    let S₂ : Subobject M := Subobject.mk (q ≫ Ksub.arrow)
    have hS₁_le : S₁ ≤ Ksub := Subobject.mk_le_of_comm f rfl
    have hS₂_le : S₂ ≤ Ksub := Subobject.mk_le_of_comm q rfl
    have hS₁_lt : S₁ < Ksub := by
      refine lt_of_le_of_ne hS₁_le ?_
      intro heq
      apply hf_ni
      have hfac : Subobject.ofLE S₁ Ksub hS₁_le =
          (Subobject.underlyingIso (f ≫ Ksub.arrow)).hom ≫ f := by
        apply (cancel_mono Ksub.arrow).mp
        simp [S₁]
      haveI : IsIso (Subobject.ofLE S₁ Ksub hS₁_le) :=
        ⟨⟨Subobject.ofLE Ksub S₁ heq.ge,
          (cancel_mono S₁.arrow).mp (by simp),
          (cancel_mono Ksub.arrow).mp (by simp)⟩⟩
      haveI : IsIso ((Subobject.underlyingIso (f ≫ Ksub.arrow)).hom ≫ f) := by rwa [← hfac]
      exact IsIso.of_isIso_comp_left (Subobject.underlyingIso (f ≫ Ksub.arrow)).hom f
    have hS₂_lt : S₂ < Ksub := by
      refine lt_of_le_of_ne hS₂_le ?_
      intro heq
      apply hf_ne
      haveI : IsIso (Subobject.ofLE S₂ Ksub hS₂_le) := by
        have hfac : Subobject.ofLE S₂ Ksub hS₂_le ≫ Subobject.ofLE Ksub S₂ heq.ge = 𝟙 _ := by
          apply (cancel_mono S₂.arrow).mp; simp
        have hfac2 : Subobject.ofLE Ksub S₂ heq.ge ≫ Subobject.ofLE S₂ Ksub hS₂_le = 𝟙 _ := by
          apply (cancel_mono Ksub.arrow).mp; simp
        exact ⟨⟨Subobject.ofLE Ksub S₂ heq.ge, hfac, hfac2⟩⟩
      have hfac : Subobject.ofLE S₂ Ksub hS₂_le =
          (Subobject.underlyingIso (q ≫ Ksub.arrow)).hom ≫ q := by
        apply (cancel_mono Ksub.arrow).mp
        simp [S₂]
      haveI : IsIso ((Subobject.underlyingIso (q ≫ Ksub.arrow)).hom ≫ q) := by rwa [← hfac]
      haveI : IsIso q := IsIso.of_isIso_comp_left (Subobject.underlyingIso (q ≫ Ksub.arrow)).hom q
      have hr0 : r = 0 := by
        apply (cancel_epi q).mp
        simp [q, kernel.condition]
      have hf1 : (𝟙 N) = 0 := by rw [← hr, hr0, comp_zero]
      calc f = 𝟙 N ≫ f := (Category.id_comp f).symm
        _ = 0 ≫ f := by rw [hf1]
        _ = 0 := zero_comp
    have hS₁_ss : IsSemisimple (Subobject.underlying.obj S₁).obj := by
      by_contra h1; exact hKmin S₁ h1 hS₁_lt
    have hS₂_ss : IsSemisimple (Subobject.underlying.obj S₂).obj := by
      by_contra h2; exact hKmin S₂ h2 hS₂_lt
    have hN_ss : IsSemisimple N.obj := by
      let e : (Subobject.underlying.obj S₁).obj ≅ N.obj :=
        { hom := (Subobject.underlyingIso (f ≫ Ksub.arrow)).hom.hom
          inv := (Subobject.underlyingIso (f ≫ Ksub.arrow)).inv.hom
          hom_inv_id := hom_eq (Subobject.underlyingIso (f ≫ Ksub.arrow)).hom_inv_id
          inv_hom_id := hom_eq (Subobject.underlyingIso (f ≫ Ksub.arrow)).inv_hom_id }
      exact isSemisimple_of_iso e hS₁_ss
    have hQ_ss : IsSemisimple Q.obj := by
      let e : (Subobject.underlying.obj S₂).obj ≅ Q.obj :=
        { hom := (Subobject.underlyingIso (q ≫ Ksub.arrow)).hom.hom
          inv := (Subobject.underlyingIso (q ≫ Ksub.arrow)).inv.hom
          hom_inv_id := hom_eq (Subobject.underlyingIso (q ≫ Ksub.arrow)).hom_inv_id
          inv_hom_id := hom_eq (Subobject.underlyingIso (q ≫ Ksub.arrow)).inv_hom_id }
      exact isSemisimple_of_iso e hS₂_ss
    have hd_r : (𝟙 Kobj - r ≫ f) ≫ r = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hr, Category.comp_id, sub_self]
    let d : Kobj ⟶ Q := kernel.lift r (𝟙 Kobj - r ≫ f) hd_r
    have hqr0 : q.hom ≫ r.hom = 0 := hom_eq (kernel.condition r)
    have hdq : d.hom ≫ q.hom = 𝟙 Kobj.obj - r.hom ≫ f.hom := hom_eq (kernel.lift_ι r _ hd_r)
    let eK : N.obj ⊞ Q.obj ≅ Kobj.obj :=
      { hom := biprod.desc f.hom q.hom
        inv := biprod.lift r.hom d.hom
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simpa using hom_eq hr
            · apply (cancel_mono q.hom).mp
              simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, biprod.inl_snd,
                Category.id_comp, zero_comp]
              rw [hdq, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
                show f.hom ≫ r.hom = 𝟙 N.obj from hom_eq hr, Category.id_comp, sub_self]
          · apply biprod.hom_ext
            · simpa using hqr0
            · apply (cancel_mono q.hom).mp
              simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, biprod.inr_snd,
                Category.id_comp]
              rw [hdq, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
                hqr0, zero_comp, sub_zero]
        inv_hom_id := by
          simp only [biprod.lift_desc, hdq]
          simp }
    exact hKbad (isSemisimple_of_iso eK (isSemisimple_biprod hN_ss hQ_ss))

end CatStructure

end

end OMA.P_arxiv_1809_02106

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02106.main := by
  intro K L _ _ _ _ _ C _ _ _
  let db := OMA.P_arxiv_1809_02106.buildDualBasis K L
  refine ⟨⟨OMA.P_arxiv_1809_02106.sExtAbelian⟩,
    OMA.P_arxiv_1809_02106.indFunctor db,
    ⟨OMA.P_arxiv_1809_02106.indAdjRes db⟩,
    ⟨OMA.P_arxiv_1809_02106.resAdjInd db⟩,
    OMA.P_arxiv_1809_02106.ind_preserves_semisimple db,
    OMA.P_arxiv_1809_02106.res_preserves_semisimple db⟩
