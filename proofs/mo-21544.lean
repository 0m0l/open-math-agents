import OMAStatements.S_mo_21544

universe u

namespace OMA.Mo21544

open Matrix LinearMap Submodule Polynomial

/-! ## Module 1: Basic Equivalence & Structural Lemmas -/

/-- A bilinear form `f` on `V` is equivalent to its transpose. -/
def Good {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) : Prop :=
  ∃ e : V ≃ₗ[F] V, ∀ x y : V, f (e x) (e y) = f y x

lemma good_of_equiv {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {f : LinearMap.BilinForm F V} {g : LinearMap.BilinForm F W}
    (φ : V ≃ₗ[F] W) (hφ : ∀ x y, g (φ x) (φ y) = f x y) (hg : Good g) : Good f := by
  obtain ⟨e, he⟩ := hg
  refine ⟨φ.trans (e.trans φ.symm), fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply]
  have h1 := hφ (φ.symm (e (φ x))) (φ.symm (e (φ y)))
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [← h1, he, hφ]

lemma good_of_symm {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} (hf : ∀ x y, f x y = f y x) : Good f :=
  ⟨LinearEquiv.refl F V, fun x y => hf x y⟩

lemma good_of_isCompl {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} {U W : Submodule F V}
    (hUW : IsCompl U W)
    (horth : ∀ u ∈ U, ∀ w ∈ W, f u w = 0 ∧ f w u = 0)
    (hU : Good (f.restrict U)) (hW : Good (f.restrict W)) : Good f := by
  obtain ⟨eU, heU⟩ := hU
  obtain ⟨eW, heW⟩ := hW
  let φ : (U × W) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl U W hUW
  let eProd : (U × W) ≃ₗ[F] (U × W) := eU.prodCongr eW
  have hφ_apply : ∀ p : U × W, φ p = (p.1 : V) + (p.2 : V) := fun _ => rfl
  refine ⟨φ.symm.trans (eProd.trans φ), fun x y => ?_⟩
  obtain ⟨⟨ux, wx⟩, rfl⟩ := φ.surjective x
  obtain ⟨⟨uy, wy⟩, rfl⟩ := φ.surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [eProd, LinearEquiv.prodCongr_apply, hφ_apply, map_add, LinearMap.add_apply]
  have h1 := (horth (eU ux) (eU ux).2 (eW wy) (eW wy).2).1
  have h2 := (horth (eU uy) (eU uy).2 (eW wx) (eW wx).2).2
  have h3 := (horth uy uy.2 wx wx.2).1
  have h4 := (horth ux ux.2 wy wy.2).2
  have hUeq : f (eU ux) (eU uy) = f uy ux := heU ux uy
  have hWeq : f (eW wx) (eW wy) = f wy wx := heW wx wy
  rw [h1, h2, h3, h4, hUeq, hWeq]

/-- A bilinear form on a space with a 0-Jordan basis is `Good` via reversal. -/
lemma good_of_jordanBasis {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} {r : ℕ} (b : Module.Basis (Fin r) F V)
    (hb : ∀ i j : Fin r, f (b i) (b j) = if i.val = j.val + 1 then 1 else 0) :
    Good f := by
  let rev : Fin r ≃ Fin r := Fin.revPerm
  let e : V ≃ₗ[F] V := b.equiv b rev
  refine ⟨e, fun x y => ?_⟩
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he_i : e (b i) = b (rev i) := b.equiv_apply i b rev
  have he_j : e (b j) = b (rev j) := b.equiv_apply j b rev
  rw [he_i, he_j, hb (rev i) (rev j), hb j i]
  have hiff : (rev i).val = (rev j).val + 1 ↔ j.val = i.val + 1 := by
    simp only [rev, Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [hiff]
  ring

/-- Bridge from `Good` on `BilinForm` to `OMA.S_mo_21544.main`. -/
lemma matrix_good_of_bilin {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (h : Good (Matrix.toBilin' A)) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  obtain ⟨e, he⟩ := h
  let P : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F))
  let Q : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F))
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : (e : (Fin n → F) →ₗ[F] (Fin n → F)).comp (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)) =
        LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)).comp (e : (Fin n → F) →ₗ[F] (Fin n → F)) =
        LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  refine ⟨P, isUnit_iff_exists.mpr ⟨Q, hPQ, hQP⟩, ?_⟩
  ext i j
  have h1 := he (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.toBilin'_apply'] at h1
  have hPvec : ∀ v : Fin n → F, e v = P.mulVec v := fun v => by
    have := LinearMap.toMatrix'_mulVec (e : (Fin n → F) →ₗ[F] (Fin n → F)) v
    exact this.symm
  rw [hPvec (Pi.single i 1), hPvec (Pi.single j 1)] at h1
  calc
    (P.transpose * A * P) i j
        = (Pi.single i (1 : F)) ⬝ᵥ (P.transpose * A * P).mulVec (Pi.single j 1) := by
            simp [Matrix.mulVec_single]
    _ = (P.mulVec (Pi.single i 1)) ⬝ᵥ (A.mulVec (P.mulVec (Pi.single j 1))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = (Pi.single j (1 : F)) ⬝ᵥ A.mulVec (Pi.single i 1) := h1
    _ = A.transpose i j := by
            simp [Matrix.mulVec_single, Matrix.transpose_apply]

/-! ## Module 2: Nondegeneracy & Gabriel Decomposition (Singular Case) -/

/-- Left nondegeneracy of a bilinear form. -/
def Nondegenerate {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) : Prop :=
  ∀ x : V, (∀ y : V, f x y = 0) → x = 0

lemma nondegenerate_bijective {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hf x (fun y => by simpa using LinearMap.congr_fun hx y)
  have hfin : Module.finrank F V = Module.finrank F (Module.Dual F V) :=
    (Subspace.dual_finrank_eq).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

lemma nondegenerate_flip {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) :
    Nondegenerate f.flip := by
  have hsurj : Function.Surjective f := (nondegenerate_bijective hf).2
  intro y hy
  by_contra hy0
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F V, φ y ≠ 0 := by
    let b := Module.Basis.ofVectorSpace F V
    have hne : b.repr y ≠ 0 := by
      intro h; exact hy0 (b.repr.injective (by simpa using h))
    obtain ⟨i, hi⟩ : ∃ i, b.repr y i ≠ 0 := by
      by_contra h; push Not at h; exact hne (by ext i; exact h i)
    exact ⟨b.coord i, hi⟩
  obtain ⟨x, hx⟩ := hsurj φ
  have h0 : φ y = 0 := by
    rw [← hx]
    exact hy x
  exact hφ h0

lemma nondegenerate_flip_bijective {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) :
    Function.Bijective f.flip :=
  nondegenerate_bijective (nondegenerate_flip hf)

/-- Dimension-counting helper: if `W ⊔ U = ⊤` and their finranks are bounded by `a, b` summing to `finrank V`,
then `IsCompl W U` and both finrank bounds are tight. -/
lemma isCompl_of_sup_eq_top_of_finrank_le {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W U : Submodule F V} {a b : ℕ}
    (hsup : W ⊔ U = ⊤) (hW : Module.finrank F W ≤ a) (hU : Module.finrank F U ≤ b)
    (hab : a + b = Module.finrank F V) :
    IsCompl W U ∧ Module.finrank F W = a ∧ Module.finrank F U = b := by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hsup, finrank_top] at hadd
  have hinf0 : Module.finrank F ↥(W ⊓ U) = 0 := by omega
  have hW_eq : Module.finrank F W = a := by omega
  have hU_eq : Module.finrank F U = b := by omega
  have hbot : W ⊓ U = ⊥ := Submodule.finrank_eq_zero.mp hinf0
  exact ⟨⟨disjoint_iff.mpr hbot, codisjoint_iff.mpr hsup⟩, hW_eq, hU_eq⟩

/-- A 0-Jordan block inside `V` for the bilinear form `f`. -/
structure JordanBlock {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) where
  dim : ℕ
  dim_pos : 0 < dim
  vec : Fin dim → V
  bilin_eq : ∀ i j : Fin dim, f (vec i) (vec j) = if i.val = j.val + 1 then 1 else 0

/-- Orthogonal direct sum of 0-Jordan blocks and a nondegenerate subspace. -/
structure GabrielDecomp {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V) where
  s : ℕ
  blocks : Fin s → JordanBlock f
  nondeg : Submodule F V
  nondeg_nd : Nondegenerate (f.restrict nondeg)
  orth_blocks : ∀ t₁ t₂ : Fin s, t₁ ≠ t₂ → ∀ i j,
    f ((blocks t₁).vec i) ((blocks t₂).vec j) = 0
  orth_nondeg : ∀ t i, ∀ c ∈ nondeg,
    f ((blocks t).vec i) c = 0 ∧ f c ((blocks t).vec i) = 0
  indep : LinearIndependent F
    (fun p : (Σ t : Fin s, Fin (blocks t).dim) => (blocks p.1).vec p.2)
  compl : IsCompl
    (Submodule.span F (Set.range (fun p : (Σ t : Fin s, Fin (blocks t).dim) => (blocks p.1).vec p.2)))
    nondeg

/-- Reduction of `Good f` to `Good (f.restrict d.nondeg)` given a Gabriel decomposition. -/
lemma good_of_gabrielDecomp {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} (d : GabrielDecomp f)
    (hnd : Good (f.restrict d.nondeg)) : Good f := by
  let ι := Σ t : Fin d.s, Fin (d.blocks t).dim
  let v : ι → V := fun p => (d.blocks p.1).vec p.2
  let U : Submodule F V := Submodule.span F (Set.range v)
  have horth : ∀ u ∈ U, ∀ c ∈ d.nondeg, f u c = 0 ∧ f c u = 0 := by
    intro u hu c hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨t, i⟩, rfl⟩
      exact d.orth_nondeg t i c hc
    · simp
    · intro x y _ _ hx hy
      exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
    · intro a x _ hx
      exact ⟨by simp [hx.1], by simp [hx.2]⟩
  refine good_of_isCompl d.compl horth ?_ hnd
  let b : Module.Basis ι F U := Module.Basis.span d.indep
  let rev : ι ≃ ι :=
    { toFun := fun p => ⟨p.1, Fin.revPerm p.2⟩
      invFun := fun p => ⟨p.1, Fin.revPerm p.2⟩
      left_inv := fun ⟨t, i⟩ => by simp
      right_inv := fun ⟨t, i⟩ => by simp }
  let e : U ≃ₗ[F] U := b.equiv b rev
  refine ⟨e, fun x y => ?_⟩
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hep : e (b p) = b (rev p) := b.equiv_apply p b rev
  have heq : e (b q) = b (rev q) := b.equiv_apply q b rev
  rw [hep, heq]
  have hbp : ∀ r : ι, ((b r : U) : V) = v r := fun r =>
    congrArg Subtype.val (Module.Basis.span_apply d.indep r)
  have hbil : ((f.restrict U) (b (rev p))) (b (rev q)) = ((f.restrict U) (b q)) (b p) := by
    change f ((b (rev p) : U) : V) ((b (rev q) : U) : V) = f ((b q : U) : V) ((b p : U) : V)
    rw [hbp, hbp, hbp, hbp]
    rcases p with ⟨tp, ip⟩
    rcases q with ⟨tq, iq⟩
    by_cases htpq : tp = tq
    · subst htpq
      simp only [rev, Equiv.coe_fn_mk, v]
      rw [(d.blocks tp).bilin_eq, (d.blocks tp).bilin_eq]
      have hiff : (Fin.revPerm ip).val = (Fin.revPerm iq).val + 1 ↔ iq.val = ip.val + 1 := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      simp only [hiff]
    · simp only [rev, Equiv.coe_fn_mk, v]
      rw [d.orth_blocks tp tq htpq, d.orth_blocks tq tp (Ne.symm htpq)]
  rw [hbil]
  ring

def gabrielDecomp_of_nondegenerate {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) : GabrielDecomp f where
  s := 0
  blocks := Fin.elim0
  nondeg := ⊤
  nondeg_nd := fun x hx => Subtype.ext (hf x.1 (fun y => hx ⟨y, trivial⟩))
  orth_blocks := fun t => Fin.elim0 t
  orth_nondeg := fun t => Fin.elim0 t
  indep := linearIndependent_empty_type
  compl := by
    have hempty : Set.range (fun p : (Σ t : Fin 0, Fin (Fin.elim0 t : JordanBlock f).dim) =>
        (Fin.elim0 p.1 : JordanBlock f).vec p.2) = ∅ := by
      ext x; simp
    rw [hempty, Submodule.span_empty]
    exact isCompl_bot_top

/-- A single Jordan block spanning all of `V`. -/
def gabrielDecomp_single {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} (J : JordanBlock f)
    (hJ_span : Submodule.span F (Set.range J.vec) = ⊤)
    (hJ_indep : LinearIndependent F J.vec) : GabrielDecomp f where
  s := 1
  blocks := fun _ => J
  nondeg := ⊥
  nondeg_nd := fun x _ => Subtype.ext x.2
  orth_blocks := fun t₁ t₂ hne => absurd (Subsingleton.elim t₁ t₂) hne
  orth_nondeg := fun _ _ c hc => by rw [Submodule.mem_bot] at hc; subst hc; simp
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum p
    rw [Fintype.sum_sigma, Fin.sum_univ_one] at hsum
    have h0 := (Fintype.linearIndependent_iff.mp hJ_indep) (fun i => g ⟨0, i⟩) hsum
    rcases p with ⟨t, i⟩
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    exact h0 i
  compl := by
    have hrange : Set.range (fun p : (Σ _ : Fin 1, Fin J.dim) => J.vec p.2) = Set.range J.vec := by
      ext x
      constructor
      · rintro ⟨⟨_, i⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨0, i⟩, rfl⟩
    rw [hrange, hJ_span]
    exact isCompl_top_bot

/-- Lift a `JordanBlock` from a submodule `U` to `V`. -/
def JordanBlock.lift {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} {U : Submodule F V}
    (J : JordanBlock (f.restrict U)) : JordanBlock f where
  dim := J.dim
  dim_pos := J.dim_pos
  vec := fun i => (J.vec i : V)
  bilin_eq := J.bilin_eq

/-- Prepend a single orthogonal Jordan block `J` spanning `W` to a Gabriel decomposition of `U`. -/
def gabrielDecomp_prepend_block {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} {W U : Submodule F V}
    (hWU : IsCompl W U)
    (horth : ∀ w ∈ W, ∀ u ∈ U, f w u = 0 ∧ f u w = 0)
    (J : JordanBlock f)
    (hJ_span : Submodule.span F (Set.range J.vec) = W)
    (hJ_indep : LinearIndependent F J.vec)
    (d : GabrielDecomp (f.restrict U)) : GabrielDecomp f := by
  let blocks' : Fin (d.s + 1) → JordanBlock f := Fin.cons J (fun t => (d.blocks t).lift)
  let nondeg' : Submodule F V := d.nondeg.map U.subtype
  have hJ_mem : ∀ i, J.vec i ∈ W := fun i => hJ_span ▸ Submodule.subset_span ⟨i, rfl⟩
  have hd_mem : ∀ t i, ((d.blocks t).lift.vec i) ∈ U := fun t i => ((d.blocks t).vec i).2
  have hspan_eq :
      Submodule.span F (Set.range (fun p : (Σ t : Fin (d.s + 1), Fin (blocks' t).dim) =>
        (blocks' p.1).vec p.2)) =
      W ⊔ (Submodule.span F (Set.range (fun p : (Σ t : Fin d.s, Fin (d.blocks t).dim) =>
        (d.blocks p.1).vec p.2))).map U.subtype := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨t, i⟩, rfl⟩
      refine Fin.cases ?_ ?_ t i
      · intro i
        exact Submodule.mem_sup_left (hJ_mem i)
      · intro t i
        refine Submodule.mem_sup_right ?_
        exact ⟨(d.blocks t).vec i, Submodule.subset_span ⟨⟨t, i⟩, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rw [← hJ_span, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨⟨0, i⟩, rfl⟩
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨t, i⟩, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨t.succ, i⟩, rfl⟩
  refine
    { s := d.s + 1
      blocks := blocks'
      nondeg := nondeg'
      nondeg_nd := ?_
      orth_blocks := ?_
      orth_nondeg := ?_
      indep := ?_
      compl := ?_ }
  · intro x hx
    rcases x with ⟨x, hxmem⟩
    rcases hxmem with ⟨u, hu, rfl⟩
    have hu0 : u = 0 := by
      have := d.nondeg_nd ⟨u, hu⟩ (fun y => hx ⟨(y.1 : V), ⟨y.1, y.2, rfl⟩⟩)
      exact congrArg Subtype.val this
    ext; simp [hu0]
  · intro t₁ t₂
    refine Fin.cases ?_ ?_ t₁ <;> refine Fin.cases ?_ ?_ t₂
    · intro hne; exact absurd rfl hne
    · intro t₂ _ i j
      exact (horth _ (hJ_mem i) _ (hd_mem t₂ j)).1
    · intro t₁ _ i j
      exact (horth _ (hJ_mem j) _ (hd_mem t₁ i)).2
    · intro t₂ t₁ hne i j
      have hne' : t₁ ≠ t₂ := fun h => hne (congrArg Fin.succ h)
      exact d.orth_blocks t₁ t₂ hne' i j
  · intro t i c hc
    rcases hc with ⟨u, hu, rfl⟩
    refine Fin.cases ?_ ?_ t i
    · intro i
      exact horth _ (hJ_mem i) _ u.2
    · intro t i
      exact d.orth_nondeg t i u hu
  · rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fintype.sum_sigma, Fin.sum_univ_succ] at hsum
    have hmemW : (∑ i : Fin (blocks' 0).dim, g ⟨0, i⟩ • (blocks' 0).vec i) ∈ W :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hJ_mem i)
    have hmemU : (∑ t : Fin d.s, ∑ i : Fin (blocks' t.succ).dim,
        g ⟨t.succ, i⟩ • (blocks' t.succ).vec i) ∈ U :=
      Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (hd_mem t i)
    have hW0 : ∑ i : Fin (blocks' 0).dim, g ⟨0, i⟩ • (blocks' 0).vec i = 0 := by
      have hmemWU : (∑ i : Fin (blocks' 0).dim, g ⟨0, i⟩ • (blocks' 0).vec i) ∈ W ⊓ U := by
        refine ⟨hmemW, ?_⟩
        have heq : (∑ i : Fin (blocks' 0).dim, g ⟨0, i⟩ • (blocks' 0).vec i) =
            -(∑ t : Fin d.s, ∑ i : Fin (blocks' t.succ).dim,
              g ⟨t.succ, i⟩ • (blocks' t.succ).vec i) := eq_neg_of_add_eq_zero_left hsum
        rw [heq]
        exact Submodule.neg_mem _ hmemU
      rw [hWU.inf_eq_bot] at hmemWU
      exact hmemWU
    have hU0 : ∑ t : Fin d.s, ∑ i : Fin (blocks' t.succ).dim,
        g ⟨t.succ, i⟩ • (blocks' t.succ).vec i = 0 := by
      simpa [hW0] using hsum
    intro ⟨t, i⟩
    refine Fin.cases ?_ ?_ t i
    · intro i
      exact (Fintype.linearIndependent_iff.mp hJ_indep) (fun j => g ⟨0, j⟩) hW0 i
    · intro t i
      have hU0' : ∑ p : (Σ t : Fin d.s, Fin (d.blocks t).dim),
          g ⟨p.1.succ, p.2⟩ • (d.blocks p.1).vec p.2 = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, Fintype.sum_sigma]
        exact hU0
      exact (Fintype.linearIndependent_iff.mp d.indep) (fun p => g ⟨p.1.succ, p.2⟩) hU0' ⟨t, i⟩
  · rw [hspan_eq]
    let U_blk := Submodule.span F (Set.range (fun p : (Σ t : Fin d.s, Fin (d.blocks t).dim) =>
      (d.blocks p.1).vec p.2))
    have hU_sup : U_blk.map U.subtype ⊔ nondeg' = U := by
      rw [← Submodule.map_sup, d.compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    have hU_inf : U_blk.map U.subtype ⊓ nondeg' = ⊥ := by
      rw [← Submodule.map_inf _ (Submodule.injective_subtype U), d.compl.inf_eq_bot, Submodule.map_bot]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_sup.mp hx1 with ⟨w, hw, u, hu, rfl⟩
      have huU : u ∈ U := Submodule.map_subtype_le U U_blk hu
      have hwuU : w + u ∈ U := Submodule.map_subtype_le U d.nondeg hx2
      have hwU : w ∈ U := by
        have := U.sub_mem hwuU huU
        simpa using this
      have hw0 : w = 0 := by
        have : w ∈ W ⊓ U := ⟨hw, hwU⟩
        rw [hWU.inf_eq_bot] at this
        exact this
      rw [hw0, zero_add] at hx2 ⊢
      have : u ∈ U_blk.map U.subtype ⊓ nondeg' := ⟨hu, hx2⟩
      rw [hU_inf] at this
      exact this
    · rw [codisjoint_iff, sup_assoc, hU_sup, hWU.sup_eq_top]

/-- Append an orthogonal nondegenerate subspace `C'` to a Gabriel decomposition of `U`. -/
def gabrielDecomp_append_nondeg {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {f : LinearMap.BilinForm F V} {C' U : Submodule F V}
    (hCU : IsCompl C' U)
    (horth : ∀ c ∈ C', ∀ u ∈ U, f c u = 0 ∧ f u c = 0)
    (hC'_nd : Nondegenerate (f.restrict C'))
    (d : GabrielDecomp (f.restrict U)) : GabrielDecomp f := by
  let blocks' : Fin d.s → JordanBlock f := fun t => (d.blocks t).lift
  let nondeg' : Submodule F V := d.nondeg.map U.subtype ⊔ C'
  let U_blk := Submodule.span F (Set.range (fun p : (Σ t : Fin d.s, Fin (d.blocks t).dim) =>
    (d.blocks p.1).vec p.2))
  have hspan_eq :
      Submodule.span F (Set.range (fun p : (Σ t : Fin d.s, Fin (blocks' t).dim) =>
        (blocks' p.1).vec p.2)) = U_blk.map U.subtype := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨t, i⟩, rfl⟩
      exact ⟨(d.blocks t).vec i, ⟨⟨t, i⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨t, i⟩, rfl⟩, rfl⟩
      exact ⟨⟨t, i⟩, rfl⟩
  refine
    { s := d.s
      blocks := blocks'
      nondeg := nondeg'
      nondeg_nd := ?_
      orth_blocks := fun t₁ t₂ hne i j => d.orth_blocks t₁ t₂ hne i j
      orth_nondeg := ?_
      indep := d.indep.map' U.subtype (Submodule.ker_subtype U)
      compl := ?_ }
  · intro x hx
    rcases x with ⟨x, hxmem⟩
    rcases Submodule.mem_sup.mp hxmem with ⟨u, hu, c, hc, rfl⟩
    rcases hu with ⟨u', hu', rfl⟩
    have hu0 : u' = 0 := by
      have := d.nondeg_nd ⟨u', hu'⟩ fun y => by
        have hxy := hx ⟨(y.1 : V), Submodule.mem_sup_left ⟨y.1, y.2, rfl⟩⟩
        change f ((u' : V) + c) (y.1 : V) = 0 at hxy
        rw [map_add, LinearMap.add_apply, (horth c hc (y.1 : V) y.1.2).1, add_zero] at hxy
        exact hxy
      exact congrArg Subtype.val this
    have hc0 : c = 0 := by
      have := hC'_nd ⟨c, hc⟩ fun y => by
        have hxy := hx ⟨y.1, Submodule.mem_sup_right y.2⟩
        change f ((u' : V) + c) y.1 = 0 at hxy
        rw [map_add, LinearMap.add_apply, (horth y.1 y.2 (u' : V) u'.2).2, zero_add] at hxy
        exact hxy
      exact congrArg Subtype.val this
    ext; simp [hu0, hc0]
  · intro t i x hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, c, hc, rfl⟩
    rcases hu with ⟨u', hu', rfl⟩
    have h1 := d.orth_nondeg t i u' hu'
    have h2 := horth c hc ((d.blocks t).vec i : V) ((d.blocks t).vec i).2
    have h1a : f ((d.blocks t).vec i : V) (u' : V) = 0 := h1.1
    have h1b : f (u' : V) ((d.blocks t).vec i : V) = 0 := h1.2
    exact ⟨by simp [blocks', JordanBlock.lift, h1a, h2.2],
           by simp [blocks', JordanBlock.lift, h1b, h2.1]⟩
  · rw [hspan_eq]
    have hU_sup : U_blk.map U.subtype ⊔ d.nondeg.map U.subtype = U := by
      rw [← Submodule.map_sup, d.compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    have hU_inf : U_blk.map U.subtype ⊓ d.nondeg.map U.subtype = ⊥ := by
      rw [← Submodule.map_inf _ (Submodule.injective_subtype U), d.compl.inf_eq_bot, Submodule.map_bot]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_sup.mp hx2 with ⟨u, hu, c, hc, rfl⟩
      have hxU : u + c ∈ U := Submodule.map_subtype_le U U_blk hx1
      have huU : u ∈ U := Submodule.map_subtype_le U d.nondeg hu
      have hcU : c ∈ U := by
        have := U.sub_mem hxU huU
        simpa using this
      have hc0 : c = 0 := by
        have : c ∈ C' ⊓ U := ⟨hc, hcU⟩
        rw [hCU.inf_eq_bot] at this
        exact this
      rw [hc0, add_zero] at hx1 ⊢
      have : u ∈ U_blk.map U.subtype ⊓ d.nondeg.map U.subtype := ⟨hx1, hu⟩
      rw [hU_inf] at this
      exact this
    · rw [codisjoint_iff, ← sup_assoc, hU_sup, sup_comm, hCU.sup_eq_top]

/-- Span of a finite family has finrank at most the cardinality of the index type. -/
lemma finrank_span_range_le {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] (v : ι → V) :
    Module.finrank F (Submodule.span F (Set.range v)) ≤ Fintype.card ι := by
  classical
  have h1 : Module.finrank F (Submodule.span F (Set.range v)) ≤ (Set.range v).toFinset.card := by
    simpa [Set.coe_toFinset] using finrank_span_le_card (R := F) (s := Set.range v)
  have h2 : (Set.range v).toFinset.card ≤ Fintype.card ι := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  exact le_trans h1 h2

/-- A finite family whose span has finrank equal to its cardinality is linearly independent. -/
lemma linearIndependent_of_finrank_span_eq_card {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ι : Type*} [Fintype ι] (v : ι → V)
    (h : Module.finrank F (Submodule.span F (Set.range v)) = Fintype.card ι) :
    LinearIndependent F v := by
  let S := Submodule.span F (Set.range v)
  let v' : ι → S := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have htop : ⊤ ≤ Submodule.span F (Set.range v') := by
    rw [top_le_iff]
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype S)
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨v' i, ⟨i, rfl⟩, rfl⟩
  let L : (ι → F) →ₗ[F] S :=
    { toFun := fun g => ∑ i, g i • v' i
      map_add' := fun g₁ g₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by simp [Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective L := by
    intro x
    have hx : x ∈ Submodule.span F (Set.range v') := htop trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, hg⟩
  have hfin : Module.finrank F (ι → F) = Module.finrank F S := by
    rw [Module.finrank_pi, h]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  have hind : LinearIndependent F v' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : L g = L 0 := by simpa [L] using hg
    exact congrFun (hinj h0) i
  exact hind.map' S.subtype (Submodule.ker_subtype S)

/-- Subcase 2b of Gabriel decomposition: `W` is purely a sum of 0-Jordan blocks. -/
lemma gabriel_case_nondeg_empty {F : Type*} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V}
    (ih : ∀ {W : Type u} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W < Module.finrank F V →
      ∀ g : LinearMap.BilinForm F W, Nonempty (GabrielDecomp g))
    {v₀ v₁ : V} (hv₀ : ∀ y, f v₀ y = 0) (hv₁₀ : f v₁ v₀ = 1) (hv₁₁ : f v₁ v₁ = 0)
    {s : ℕ} (B : Fin s → JordanBlock f)
    (hB_orth : ∀ t₁ t₂ : Fin s, t₁ ≠ t₂ → ∀ i j, f ((B t₁).vec i) ((B t₂).vec j) = 0)
    (hB_v₀ : ∀ t i, f ((B t).vec i) v₀ = 0)
    (hB_v₁ : ∀ t i, f v₁ ((B t).vec i) = 0)
    (hspan : Submodule.span F ({v₀, v₁} ∪ Set.range (fun p : (Σ t : Fin s, Fin (B t).dim) =>
      (B p.1).vec p.2)) = ⊤)
    (hcard : 2 + ∑ t : Fin s, (B t).dim = Module.finrank F V) :
    Nonempty (GabrielDecomp f) := by
  classical
  -- Step 1: Kill u t i := f (B t .vec i) v₁ for i ≥ 1.
  let u : (t : Fin s) → Fin (B t).dim → F := fun t i => f ((B t).vec i) v₁
  let shift : V := ∑ t : Fin s, ∑ i : Fin (B t).dim,
    if h : 1 ≤ i.val then u t i • (B t).vec ⟨i.val - 1, by omega⟩ else 0
  let v₁' : V := v₁ - shift
  let v₁'' : V := v₁' - (f v₁' v₁') • v₀
  let b' : (t : Fin s) → Fin (B t).dim → V := fun t j =>
    (B t).vec j + (if h : j.val + 2 < (B t).dim then u t ⟨j.val + 2, h⟩ else 0) • v₀
  have hshift_v₀ : f shift v₀ = 0 := by
    simp only [shift, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp [hB_v₀]
  have hv₁'_v₀ : f v₁' v₀ = 1 := by
    simp [v₁', hv₁₀, hshift_v₀]
  have hv₁''_v₀ : f v₁'' v₀ = 1 := by
    simp [v₁'', hv₁'_v₀, hv₀]
  have hv₁''_v₁'' : f v₁'' v₁'' = 0 := by
    simp only [v₁'', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hv₀, hv₁'_v₀, mul_one, mul_zero, sub_zero, sub_self]
  have hb'_v₀ : ∀ t j, f (b' t j) v₀ = 0 := fun t j => by
    simp only [b', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB_v₀, hv₀, mul_zero, add_zero]
  have hb'_bilin : ∀ t₁ t₂ j₁ j₂, f (b' t₁ j₁) (b' t₂ j₂) = f ((B t₁).vec j₁) ((B t₂).vec j₂) := by
    intro t₁ t₂ j₁ j₂
    simp only [b', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv₀, hB_v₀, mul_zero, add_zero]
  have hshift_B : ∀ t j, f shift ((B t).vec j) =
      if h : j.val + 2 < (B t).dim then u t ⟨j.val + 2, h⟩ else 0 := by
    intro t j
    simp only [shift, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single t]
    · by_cases hj : j.val + 2 < (B t).dim
      · rw [dif_pos hj, Finset.sum_eq_single ⟨j.val + 2, hj⟩]
        · have h1 : 1 ≤ (⟨j.val + 2, hj⟩ : Fin (B t).dim).val := by simp
          rw [dif_pos h1, map_smul, LinearMap.smul_apply, smul_eq_mul, (B t).bilin_eq]
          simp
        · intro i _ hne
          split_ifs with h1
          · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, (B t).bilin_eq]
            have hneq : ¬ (i.val - 1 = j.val + 1) := by
              intro heq
              apply hne
              apply Fin.ext
              simp; omega
            rw [if_neg hneq, mul_zero]
          · simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg hj]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h1
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, (B t).bilin_eq]
          have hneq : ¬ (i.val - 1 = j.val + 1) := by omega
          rw [if_neg hneq, mul_zero]
        · simp
    · intro t' _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h1
      · simp [hB_orth t' t hne]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hv₁''_b' : ∀ t j, f v₁'' (b' t j) = 0 := by
    intro t j
    simp only [v₁'', b', map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hv₀, hv₁'_v₀]
    simp only [v₁', map_sub, LinearMap.sub_apply, hB_v₁, hshift_B, hv₁₀, hshift_v₀]
    ring
  have hB_shift : ∀ t j, f ((B t).vec j) shift =
      if 1 ≤ j.val then u t j else 0 := by
    intro t j
    simp only [shift, map_sum]
    rw [Finset.sum_eq_single t]
    · by_cases hj : 1 ≤ j.val
      · rw [if_pos hj, Finset.sum_eq_single j]
        · rw [dif_pos hj, map_smul, smul_eq_mul, (B t).bilin_eq]
          have heq : j.val = j.val - 1 + 1 := by omega
          rw [if_pos heq, mul_one]
        · intro i _ hne
          split_ifs with h1
          · rw [map_smul, smul_eq_mul, (B t).bilin_eq]
            have hneq : ¬ (j.val = i.val - 1 + 1) := by
              intro heq; apply hne; apply Fin.ext; omega
            rw [if_neg hneq, mul_zero]
          · simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h1
        · rw [map_smul, smul_eq_mul, (B t).bilin_eq]
          have hneq : ¬ (j.val = i.val - 1 + 1) := by omega
          rw [if_neg hneq, mul_zero]
        · simp
    · intro t' _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h1
      · simp [hB_orth t t' (Ne.symm hne)]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hb'_v₁'' : ∀ t j, f (b' t j) v₁'' = if j.val = 0 then u t j else 0 := by
    intro t j
    have h1 : f (b' t j) v₁'' = f ((B t).vec j) v₁'' := by
      simp only [b', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hv₀, mul_zero, add_zero]
    have h2 : f ((B t).vec j) v₁'' = f ((B t).vec j) v₁' := by
      simp only [v₁'', map_sub, map_smul, smul_eq_mul, hB_v₀, mul_zero, sub_zero]
    have h3 : f ((B t).vec j) v₁' = u t j - (if 1 ≤ j.val then u t j else 0) := by
      simp only [v₁', map_sub, hB_shift]; rfl
    rw [h1, h2, h3]
    by_cases hj : j.val = 0
    · have hj1 : ¬ (1 ≤ j.val) := by omega
      simp [hj, hj1]
    · have hj1 : 1 ≤ j.val := by omega
      simp [hj, hj1]
  have hspan' : Submodule.span F ({v₀, v₁''} ∪ Set.range (fun p : (Σ t : Fin s, Fin (B t).dim) =>
      b' p.1 p.2)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    let S' := Submodule.span F ({v₀, v₁''} ∪ Set.range (fun p : (Σ t : Fin s, Fin (B t).dim) =>
      b' p.1 p.2))
    have hv₀_mem : v₀ ∈ S' := Submodule.subset_span (Or.inl (Set.mem_insert _ _))
    have hv₁''_mem : v₁'' ∈ S' := Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ rfl))
    have hb'_mem : ∀ t j, b' t j ∈ S' := fun t j =>
      Submodule.subset_span (Or.inr ⟨⟨t, j⟩, rfl⟩)
    have hB_mem : ∀ t j, (B t).vec j ∈ S' := fun t j => by
      have heq : (B t).vec j = b' t j -
          (if h : j.val + 2 < (B t).dim then u t ⟨j.val + 2, h⟩ else 0) • v₀ := by
        simp [b']
      rw [heq]
      exact S'.sub_mem (hb'_mem t j) (S'.smul_mem _ hv₀_mem)
    have hshift_mem : shift ∈ S' := by
      refine S'.sum_mem fun t _ => S'.sum_mem fun i _ => ?_
      split_ifs
      · exact S'.smul_mem _ (hB_mem t _)
      · exact S'.zero_mem
    have hv₁'_mem : v₁' ∈ S' := by
      have heq : v₁' = v₁'' + (f v₁' v₁') • v₀ := by simp [v₁'']
      rw [heq]
      exact S'.add_mem hv₁''_mem (S'.smul_mem _ hv₀_mem)
    have hv₁_mem : v₁ ∈ S' := by
      have heq : v₁ = v₁' + shift := by simp [v₁']
      rw [heq]
      exact S'.add_mem hv₁'_mem hshift_mem
    rintro x (hx | ⟨⟨t, j⟩, rfl⟩)
    · rcases hx with rfl | rfl
      · exact hv₀_mem
      · exact hv₁_mem
    · exact hB_mem t j
  -- Helper: build a JordanBlock from b' t
  let B' : Fin s → JordanBlock f := fun t =>
    { dim := (B t).dim
      dim_pos := (B t).dim_pos
      vec := b' t
      bilin_eq := fun i j => by rw [hb'_bilin, (B t).bilin_eq] }
  -- Step 2: Case split on s and u t 0
  by_cases hs0 : s = 0
  · subst hs0
    let J : JordanBlock f :=
      { dim := 2
        dim_pos := by omega
        vec := ![v₀, v₁'']
        bilin_eq := fun i j => by
          fin_cases i <;> fin_cases j <;> simp [hv₀, hv₁''_v₀, hv₁''_v₁''] }
    have hJ_span : Submodule.span F (Set.range J.vec) = ⊤ := by
      rw [← hspan']
      congr 1
      ext x
      simp [J]; tauto
    have hJ_indep : LinearIndependent F J.vec := by
      apply linearIndependent_of_finrank_span_eq_card
      rw [hJ_span, finrank_top]
      simpa using hcard.symm
    exact ⟨gabrielDecomp_single J hJ_span hJ_indep⟩
  by_cases hzero : ∃ t₀ : Fin s, u t₀ ⟨0, (B t₀).dim_pos⟩ = 0
  · obtain ⟨t₀, ht₀⟩ := hzero
    let W' : Submodule F V := Submodule.span F (Set.range (B' t₀).vec)
    let ιU := Option (Option (Σ t : {t : Fin s // t ≠ t₀}, Fin (B t.1).dim))
    let vU : ιU → V := fun x => match x with
      | none => v₀
      | some none => v₁''
      | some (some p) => b' p.1.1 p.2
    let U' : Submodule F V := Submodule.span F (Set.range vU)
    have hsup : W' ⊔ U' = ⊤ := by
      rw [eq_top_iff, ← hspan', Submodule.span_le]
      rintro x ((rfl | rfl) | ⟨⟨t, j⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨none, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨some none, rfl⟩)
      · by_cases ht : t = t₀
        · subst ht
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨some (some ⟨⟨t, ht⟩, j⟩), rfl⟩)
    have hW_le : Module.finrank F W' ≤ (B t₀).dim := by
      simpa using finrank_span_range_le (B' t₀).vec
    have hcard_U : Fintype.card ιU = 2 + ∑ t ∈ Finset.univ.erase t₀, (B t).dim := by
      simp only [ιU, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
      have : ∑ t : {t : Fin s // t ≠ t₀}, (B t.1).dim = ∑ t ∈ Finset.univ.erase t₀, (B t).dim := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase t₀) (fun t => (B t).dim)]
        refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun y _ => ⟨⟨y.1, (Finset.mem_erase.mp y.2).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      omega
    have hU_le : Module.finrank F U' ≤ 2 + ∑ t ∈ Finset.univ.erase t₀, (B t).dim :=
      hcard_U ▸ finrank_span_range_le vU
    have hsum_dim : (B t₀).dim + (2 + ∑ t ∈ Finset.univ.erase t₀, (B t).dim) = Module.finrank F V := by
      have hadd := Finset.add_sum_erase Finset.univ (fun t => (B t).dim) (Finset.mem_univ t₀)
      omega
    obtain ⟨hWU, hW_eq, hU_eq⟩ := isCompl_of_sup_eq_top_of_finrank_le hsup hW_le hU_le hsum_dim
    have hJ_indep : LinearIndependent F (B' t₀).vec :=
      linearIndependent_of_finrank_span_eq_card (B' t₀).vec (by simpa [W'] using hW_eq)
    have horth : ∀ w ∈ W', ∀ y ∈ U', f w y = 0 ∧ f y w = 0 := by
      intro w hw y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨q, rfl⟩
          rcases q with _ | _ | ⟨⟨t, hne⟩, i⟩
          · exact ⟨hb'_v₀ t₀ j, hv₀ _⟩
          · refine ⟨?_, hv₁''_b' t₀ j⟩
            rw [hb'_v₁'']
            split_ifs with hj0
            · have : j = ⟨0, (B t₀).dim_pos⟩ := Fin.ext hj0
              rw [this, ht₀]
            · rfl
          · exact ⟨by rw [hb'_bilin, hB_orth t₀ t (Ne.symm hne)],
                   by rw [hb'_bilin, hB_orth t t₀ hne]⟩
        · simp
        · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        · intro c a _ ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩
      · simp
      · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      · intro c a _ ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩
    have hU_lt : Module.finrank F U' < Module.finrank F V := by
      have hpos := (B t₀).dim_pos
      omega
    obtain ⟨dU⟩ := ih hU_lt (f.restrict U')
    exact ⟨gabrielDecomp_prepend_block hWU horth (B' t₀) rfl hJ_indep dU⟩
  push Not at hzero
  by_cases hs1 : s = 1
  · subst hs1
    let a : F := u 0 ⟨0, (B 0).dim_pos⟩
    have ha : a ≠ 0 := hzero 0
    let k : ℕ := (B 0).dim
    let J : JordanBlock f :=
      { dim := k + 2
        dim_pos := by omega
        vec := fun i =>
          if h0 : i.val = 0 then a • v₀
          else if h1 : i.val = 1 then a⁻¹ • v₁''
          else b' 0 ⟨i.val - 2, by omega⟩
        bilin_eq := fun i j => by
          by_cases hi0 : i.val = 0
          · simp [hi0, hv₀]
          by_cases hi1 : i.val = 1
          · by_cases hj0 : j.val = 0
            · simp [hi1, hj0, hv₁''_v₀, mul_inv_cancel₀ ha]
            by_cases hj1 : j.val = 1
            · simp [hi0, hi1, hj0, hj1, hv₁''_v₁'']
            · have : ¬ (1 = j.val + 1) := by omega
              simp [hi0, hi1, hj0, hj1, hv₁''_b', this]
          · by_cases hj0 : j.val = 0
            · have : ¬ (i.val = 0 + 1) := by omega
              simp [hi0, hi1, hj0, hb'_v₀, this]
            by_cases hj1 : j.val = 1
            · rw [dif_neg hi0, dif_neg hi1, dif_neg hj0, dif_pos hj1]
              rw [map_smul, smul_eq_mul, hb'_v₁'']
              by_cases hi2 : i.val = 2
              · have hsub : (⟨i.val - 2, by omega⟩ : Fin k).val = 0 := by simp [hi2]
                have heq0 : (⟨i.val - 2, by omega⟩ : Fin k) = ⟨0, (B 0).dim_pos⟩ := Fin.ext hsub
                rw [if_pos hsub, heq0]
                have : i.val = j.val + 1 := by omega
                simp [this, a, inv_mul_cancel₀ ha]
              · have hsub : (⟨i.val - 2, by omega⟩ : Fin k).val ≠ 0 := by simp; omega
                have : ¬ (i.val = j.val + 1) := by omega
                simp [hsub, this]
            · rw [dif_neg hi0, dif_neg hi1, dif_neg hj0, dif_neg hj1]
              rw [hb'_bilin, (B 0).bilin_eq]
              have hiff : i.val - 2 = j.val - 2 + 1 ↔ i.val = j.val + 1 := by omega
              simp [hiff] }
    have hJ_span : Submodule.span F (Set.range J.vec) = ⊤ := by
      rw [eq_top_iff, ← hspan', Submodule.span_le]
      let SJ := Submodule.span F (Set.range J.vec)
      have hJdim : J.dim = k + 2 := rfl
      have hv₀_mem : v₀ ∈ SJ := by
        have h0 : J.vec ⟨0, by rw [hJdim]; omega⟩ = a • v₀ := by simp [J]
        have : a⁻¹ • J.vec ⟨0, by rw [hJdim]; omega⟩ = v₀ := by rw [h0, smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [← this]
        exact SJ.smul_mem _ (Submodule.subset_span ⟨⟨0, by rw [hJdim]; omega⟩, rfl⟩)
      have hv₁''_mem : v₁'' ∈ SJ := by
        have h1 : J.vec ⟨1, by rw [hJdim]; omega⟩ = a⁻¹ • v₁'' := by simp [J]
        have : a • J.vec ⟨1, by rw [hJdim]; omega⟩ = v₁'' := by rw [h1, smul_smul, mul_inv_cancel₀ ha, one_smul]
        rw [← this]
        exact SJ.smul_mem _ (Submodule.subset_span ⟨⟨1, by rw [hJdim]; omega⟩, rfl⟩)
      rintro x ((rfl | rfl) | ⟨⟨t, j⟩, rfl⟩)
      · exact hv₀_mem
      · exact hv₁''_mem
      · have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        dsimp only
        have hj : J.vec ⟨j.val + 2, by rw [hJdim]; have := j.isLt; omega⟩ = b' 0 j := by simp [J]
        rw [← hj]
        exact Submodule.subset_span ⟨⟨j.val + 2, by rw [hJdim]; have := j.isLt; omega⟩, rfl⟩
    have hJ_indep : LinearIndependent F J.vec := by
      apply linearIndependent_of_finrank_span_eq_card
      rw [hJ_span, finrank_top]
      simp only [J, Fintype.card_fin, k]
      rw [← hcard, Fin.sum_univ_one]
      omega
    exact ⟨gabrielDecomp_single J hJ_span hJ_indep⟩
  -- Remaining case: s ≥ 2 and ∀ t, u t 0 ≠ 0
  have hs2 : 2 ≤ s := by omega
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let t₁ : Fin s := if (B i0).dim ≤ (B i1).dim then i0 else i1
  let t₂ : Fin s := if (B i0).dim ≤ (B i1).dim then i1 else i0
  have ht12 : t₁ ≠ t₂ := by
    simp only [t₁, t₂]
    split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp [i0, i1] at this
  have hdim_le : (B t₁).dim ≤ (B t₂).dim := by
    simp only [t₁, t₂]
    split_ifs with h <;> omega
  let k₁ : ℕ := (B t₁).dim
  let k₂ : ℕ := (B t₂).dim
  let a₁ : F := u t₁ ⟨0, (B t₁).dim_pos⟩
  let a₂ : F := u t₂ ⟨0, (B t₂).dim_pos⟩
  have ha₁ : a₁ ≠ 0 := hzero t₁
  have ha₂ : a₂ ≠ 0 := hzero t₂
  by_cases hodd : k₁ % 2 = 1
  · -- k₁ is odd: split off w₂ (of dimension k₂)
    let c : F := a₂ / a₁
    let w₁ : Fin k₁ → V := fun i =>
      b' t₁ i + if i.val % 2 = 1 then c • b' t₂ ⟨i.val, by omega⟩ else 0
    let w₂ : Fin k₂ → V := fun j =>
      b' t₂ j - if h : j.val < k₁ ∧ j.val % 2 = 0 then c • b' t₁ ⟨j.val, h.1⟩ else 0
    let J₂ : JordanBlock f :=
      { dim := k₂
        dim_pos := (B t₂).dim_pos
        vec := w₂
        bilin_eq := fun j₁ j₂ => by
          simp only [w₂, map_sub, LinearMap.sub_apply]
          have h12 : f (b' t₂ j₁) (if h : j₂.val < k₁ ∧ j₂.val % 2 = 0 then c • b' t₁ ⟨j₂.val, h.1⟩ else 0) = 0 := by
            split_ifs
            · simp [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
            · simp
          have h21 : f (if h : j₁.val < k₁ ∧ j₁.val % 2 = 0 then c • b' t₁ ⟨j₁.val, h.1⟩ else 0) (b' t₂ j₂) = 0 := by
            split_ifs
            · simp [hb'_bilin, hB_orth t₁ t₂ ht12]
            · simp
          have h22 : f (if h : j₁.val < k₁ ∧ j₁.val % 2 = 0 then c • b' t₁ ⟨j₁.val, h.1⟩ else 0)
              (if h : j₂.val < k₁ ∧ j₂.val % 2 = 0 then c • b' t₁ ⟨j₂.val, h.1⟩ else 0) = 0 := by
            split_ifs with h₁ h₂
            · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin, (B t₁).bilin_eq]
              have : ¬ (j₁.val = j₂.val + 1) := by omega
              simp [this]
            · simp
            · simp
            · simp
          rw [h12, h21, h22, hb'_bilin, (B t₂).bilin_eq]
          ring }
    let W' : Submodule F V := Submodule.span F (Set.range J₂.vec)
    let ιU := Option (Option (Fin k₁ ⊕ (Σ t : {t : Fin s // t ≠ t₁ ∧ t ≠ t₂}, Fin (B t.1).dim)))
    let vU : ιU → V := fun x => match x with
      | none => v₀
      | some none => v₁''
      | some (some (Sum.inl i)) => w₁ i
      | some (some (Sum.inr p)) => b' p.1.1 p.2
    let U' : Submodule F V := Submodule.span F (Set.range vU)
    have hsup : W' ⊔ U' = ⊤ := by
      rw [eq_top_iff, ← hspan', Submodule.span_le]
      have hw₁_mem : ∀ i, w₁ i ∈ W' ⊔ U' := fun i =>
        Submodule.mem_sup_right (Submodule.subset_span ⟨some (some (Sum.inl i)), rfl⟩)
      have hw₂_mem : ∀ j, w₂ j ∈ W' ⊔ U' := fun j =>
        Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
      rintro x ((rfl | rfl) | ⟨⟨t, j⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨none, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨some none, rfl⟩)
      · by_cases ht1 : t = t₁
        · subst ht1
          dsimp only
          by_cases hpar : j.val % 2 = 1
          · have hj2 : w₂ ⟨j.val, by omega⟩ = b' t₂ ⟨j.val, by omega⟩ := by
              have : ¬ (j.val < k₁ ∧ j.val % 2 = 0) := by omega
              simp [w₂, this]
            have heq : b' t₁ j = w₁ j - c • w₂ ⟨j.val, by omega⟩ := by
              simp [w₁, hpar, hj2]
            rw [heq]
            exact (W' ⊔ U').sub_mem (hw₁_mem j) ((W' ⊔ U').smul_mem _ (hw₂_mem _))
          · have heq : b' t₁ j = w₁ j := by simp [w₁, hpar]
            rw [heq]; exact hw₁_mem j
        · by_cases ht2 : t = t₂
          · subst ht2
            dsimp only
            by_cases hlt : j.val < k₁ ∧ j.val % 2 = 0
            · have hj1 : w₁ ⟨j.val, hlt.1⟩ = b' t₁ ⟨j.val, hlt.1⟩ := by
                have : ¬ (j.val % 2 = 1) := by omega
                simp [w₁, this]
              have heq : b' t₂ j = w₂ j + c • w₁ ⟨j.val, hlt.1⟩ := by
                simp [w₂, hlt, hj1]
              rw [heq]
              exact (W' ⊔ U').add_mem (hw₂_mem j) ((W' ⊔ U').smul_mem _ (hw₁_mem _))
            · have heq : b' t₂ j = w₂ j := by simp [w₂, hlt]
              rw [heq]; exact hw₂_mem j
          · exact Submodule.mem_sup_right
              (Submodule.subset_span ⟨some (some (Sum.inr ⟨⟨t, ht1, ht2⟩, j⟩)), rfl⟩)
    have hW_le : Module.finrank F W' ≤ k₂ := by
      simpa [J₂] using finrank_span_range_le J₂.vec
    have hcard_U : Fintype.card ιU = 2 + k₁ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim := by
      simp only [ιU, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      have : ∑ t : {t : Fin s // t ≠ t₁ ∧ t ≠ t₂}, (B t.1).dim =
          ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim := by
        rw [← Finset.sum_coe_sort ((Finset.univ.erase t₁).erase t₂) (fun t => (B t).dim)]
        refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2,
            Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun y _ => ⟨⟨y.1, (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1,
            (Finset.mem_erase.mp y.2).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      omega
    have hU_le : Module.finrank F U' ≤ 2 + k₁ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim :=
      hcard_U ▸ finrank_span_range_le vU
    have hsum_dim : k₂ + (2 + k₁ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim) =
        Module.finrank F V := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t => (B t).dim) (Finset.mem_univ t₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase t₁) (fun t => (B t).dim)
        (Finset.mem_erase.mpr ⟨Ne.symm ht12, Finset.mem_univ t₂⟩)
      change k₁ + ∑ t ∈ Finset.univ.erase t₁, (B t).dim = ∑ t : Fin s, (B t).dim at h1
      change k₂ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim =
        ∑ t ∈ Finset.univ.erase t₁, (B t).dim at h2
      omega
    obtain ⟨hWU, hW_eq, hU_eq⟩ := isCompl_of_sup_eq_top_of_finrank_le hsup hW_le hU_le hsum_dim
    have hJ_indep : LinearIndependent F J₂.vec :=
      linearIndependent_of_finrank_span_eq_card J₂.vec (by simpa [W', J₂] using hW_eq)
    have horth : ∀ w ∈ W', ∀ y ∈ U', f w y = 0 ∧ f y w = 0 := by
      intro w hw y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨q, rfl⟩
          rcases q with _ | _ | i | ⟨⟨t, ht1, ht2⟩, i⟩ <;> dsimp only [vU]
          · refine ⟨?_, hv₀ _⟩
            simp only [J₂, w₂, map_sub, LinearMap.sub_apply, hb'_v₀]
            split_ifs <;> simp [hb'_v₀]
          · refine ⟨?_, ?_⟩
            · simp only [J₂, w₂, map_sub, LinearMap.sub_apply, hb'_v₁'']
              by_cases hj0 : j.val = 0
              · have hcond : j.val < k₁ ∧ j.val % 2 = 0 := ⟨by have := (B t₁).dim_pos; omega, by omega⟩
                rw [dif_pos hcond, map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_v₁'']
                have hj2_eq : j = ⟨0, (B t₂).dim_pos⟩ := Fin.ext hj0
                have hj1_eq : (⟨j.val, hcond.1⟩ : Fin k₁) = ⟨0, (B t₁).dim_pos⟩ := Fin.ext hj0
                simp only [hj0, ↓reduceIte, hj2_eq, hj1_eq]
                change a₂ - (a₂ / a₁) * a₁ = 0
                rw [div_mul_cancel₀ _ ha₁, sub_self]
              · rw [if_neg hj0]
                split_ifs with hcond
                · simp [hb'_v₁'', hj0]
                · simp
            · simp only [J₂, w₂, map_sub, hv₁''_b']
              split_ifs <;> simp [hv₁''_b']
          · -- f (w₂ j) (w₁ i) = 0 and f (w₁ i) (w₂ j) = 0
            constructor
            · simp only [J₂, w₂, w₁, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
              have hA : f (b' t₂ j) (b' t₁ i) = 0 := by rw [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
              have hB : f (if h : j.val < k₁ ∧ j.val % 2 = 0 then c • b' t₁ ⟨j.val, h.1⟩ else 0)
                  (if i.val % 2 = 1 then c • b' t₂ ⟨i.val, by omega⟩ else 0) = 0 := by
                split_ifs <;> simp [hb'_bilin, hB_orth t₁ t₂ ht12]
              rw [hA, hB]; simp only [zero_add, zero_sub, add_zero, sub_zero]
              by_cases hi : i.val % 2 = 1
              · by_cases hj : j.val < k₁ ∧ j.val % 2 = 0
                · rw [if_pos hi, dif_pos hj]
                  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin,
                    (B t₂).bilin_eq, (B t₁).bilin_eq]
                  ring
                · rw [if_pos hi, dif_neg hj]
                  simp only [map_smul, map_zero, LinearMap.zero_apply, smul_eq_mul, sub_zero,
                    hb'_bilin, (B t₂).bilin_eq]
                  have : ¬ (j.val = i.val + 1) := by omega
                  simp [this]
              · rw [if_neg hi, map_zero]; simp only [zero_add, zero_sub, add_zero, sub_zero, neg_zero]
                split_ifs with hj
                · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin, (B t₁).bilin_eq]
                  have : ¬ (j.val = i.val + 1) := by omega
                  simp [this]
                · simp
            · simp only [J₂, w₂, w₁, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
              have hA : f (b' t₁ i) (b' t₂ j) = 0 := by rw [hb'_bilin, hB_orth t₁ t₂ ht12]
              have hB : f (if i.val % 2 = 1 then c • b' t₂ ⟨i.val, by omega⟩ else 0)
                  (if h : j.val < k₁ ∧ j.val % 2 = 0 then c • b' t₁ ⟨j.val, h.1⟩ else 0) = 0 := by
                split_ifs <;> simp [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
              rw [hA, hB]; simp only [zero_add, zero_sub, add_zero, sub_zero]
              by_cases hi : i.val % 2 = 1
              · by_cases hj : j.val < k₁ ∧ j.val % 2 = 0
                · rw [if_pos hi, dif_pos hj]
                  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin,
                    (B t₂).bilin_eq, (B t₁).bilin_eq]
                  ring
                · rw [if_pos hi, dif_neg hj]
                  simp only [map_smul, map_zero, LinearMap.smul_apply, smul_eq_mul, neg_zero, zero_add,
                    hb'_bilin, (B t₂).bilin_eq]
                  have : ¬ (i.val = j.val + 1) := by omega
                  simp [this]
              · rw [if_neg hi, map_zero, LinearMap.zero_apply]; simp only [zero_add, zero_sub, add_zero, sub_zero, neg_zero]
                split_ifs with hj
                · simp only [map_smul, smul_eq_mul, hb'_bilin, (B t₁).bilin_eq]
                  have : ¬ (i.val = j.val + 1) := by omega
                  simp [this]
                · simp
          · constructor
            · simp only [J₂, w₂, map_sub, LinearMap.sub_apply, hb'_bilin, hB_orth t₂ t (Ne.symm ht2)]
              split_ifs <;> simp [hb'_bilin, hB_orth t₁ t (Ne.symm ht1)]
            · simp only [J₂, w₂, map_sub, hb'_bilin, hB_orth t t₂ ht2]
              split_ifs <;> simp [hb'_bilin, hB_orth t t₁ ht1]
        · simp
        · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        · intro r x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
      · simp
      · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      · intro r x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
    have hU_lt : Module.finrank F U' < Module.finrank F V := by
      have hpos := (B t₂).dim_pos
      omega
    obtain ⟨dU⟩ := ih hU_lt (f.restrict U')
    exact ⟨gabrielDecomp_prepend_block hWU horth J₂ rfl hJ_indep dU⟩
  · -- k₁ is even: split off w₁ (of dimension k₁)
    have heven : k₁ % 2 = 0 := by omega
    let c : F := a₁ / a₂
    let w₁ : Fin k₁ → V := fun i =>
      b' t₁ i - if i.val % 2 = 0 then c • b' t₂ ⟨i.val, by omega⟩ else 0
    let w₂ : Fin k₂ → V := fun j =>
      b' t₂ j + if h : j.val < k₁ ∧ j.val % 2 = 1 then c • b' t₁ ⟨j.val, h.1⟩ else 0
    let J₁ : JordanBlock f :=
      { dim := k₁
        dim_pos := (B t₁).dim_pos
        vec := w₁
        bilin_eq := fun i₁ i₂ => by
          simp only [w₁, map_sub, LinearMap.sub_apply]
          have h12 : f (b' t₁ i₁) (if i₂.val % 2 = 0 then c • b' t₂ ⟨i₂.val, by omega⟩ else 0) = 0 := by
            split_ifs
            · simp [hb'_bilin, hB_orth t₁ t₂ ht12]
            · simp
          have h21 : f (if i₁.val % 2 = 0 then c • b' t₂ ⟨i₁.val, by omega⟩ else 0) (b' t₁ i₂) = 0 := by
            split_ifs
            · simp [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
            · simp
          have h22 : f (if i₁.val % 2 = 0 then c • b' t₂ ⟨i₁.val, by omega⟩ else 0)
              (if i₂.val % 2 = 0 then c • b' t₂ ⟨i₂.val, by omega⟩ else 0) = 0 := by
            split_ifs with h₁ h₂
            · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin, (B t₂).bilin_eq]
              have : ¬ (i₁.val = i₂.val + 1) := by omega
              simp [this]
            · simp
            · simp
            · simp
          rw [h12, h21, h22, hb'_bilin, (B t₁).bilin_eq]
          ring }
    let W' : Submodule F V := Submodule.span F (Set.range J₁.vec)
    let ιU := Option (Option (Fin k₂ ⊕ (Σ t : {t : Fin s // t ≠ t₁ ∧ t ≠ t₂}, Fin (B t.1).dim)))
    let vU : ιU → V := fun x => match x with
      | none => v₀
      | some none => v₁''
      | some (some (Sum.inl j)) => w₂ j
      | some (some (Sum.inr p)) => b' p.1.1 p.2
    let U' : Submodule F V := Submodule.span F (Set.range vU)
    have hsup : W' ⊔ U' = ⊤ := by
      rw [eq_top_iff, ← hspan', Submodule.span_le]
      have hw₁_mem : ∀ i, w₁ i ∈ W' ⊔ U' := fun i =>
        Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
      have hw₂_mem : ∀ j, w₂ j ∈ W' ⊔ U' := fun j =>
        Submodule.mem_sup_right (Submodule.subset_span ⟨some (some (Sum.inl j)), rfl⟩)
      rintro x ((rfl | rfl) | ⟨⟨t, j⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨none, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨some none, rfl⟩)
      · by_cases ht1 : t = t₁
        · subst ht1
          dsimp only
          by_cases hpar : j.val % 2 = 0
          · have hj2 : w₂ ⟨j.val, by omega⟩ = b' t₂ ⟨j.val, by omega⟩ := by
              have : ¬ (j.val < k₁ ∧ j.val % 2 = 1) := by omega
              simp [w₂, this]
            have heq : b' t₁ j = w₁ j + c • w₂ ⟨j.val, by omega⟩ := by
              simp [w₁, hpar, hj2]
            rw [heq]
            exact (W' ⊔ U').add_mem (hw₁_mem j) ((W' ⊔ U').smul_mem _ (hw₂_mem _))
          · have heq : b' t₁ j = w₁ j := by simp [w₁, hpar]
            rw [heq]; exact hw₁_mem j
        · by_cases ht2 : t = t₂
          · subst ht2
            dsimp only
            by_cases hlt : j.val < k₁ ∧ j.val % 2 = 1
            · have hj1 : w₁ ⟨j.val, hlt.1⟩ = b' t₁ ⟨j.val, hlt.1⟩ := by
                have : ¬ (j.val % 2 = 0) := by omega
                simp [w₁, this]
              have heq : b' t₂ j = w₂ j - c • w₁ ⟨j.val, hlt.1⟩ := by
                simp [w₂, hlt, hj1]
              rw [heq]
              exact (W' ⊔ U').sub_mem (hw₂_mem j) ((W' ⊔ U').smul_mem _ (hw₁_mem _))
            · have heq : b' t₂ j = w₂ j := by simp [w₂, hlt]
              rw [heq]; exact hw₂_mem j
          · exact Submodule.mem_sup_right
              (Submodule.subset_span ⟨some (some (Sum.inr ⟨⟨t, ht1, ht2⟩, j⟩)), rfl⟩)
    have hW_le : Module.finrank F W' ≤ k₁ := by
      simpa [J₁] using finrank_span_range_le J₁.vec
    have hcard_U : Fintype.card ιU = 2 + k₂ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim := by
      simp only [ιU, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      have : ∑ t : {t : Fin s // t ≠ t₁ ∧ t ≠ t₂}, (B t.1).dim =
          ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim := by
        rw [← Finset.sum_coe_sort ((Finset.univ.erase t₁).erase t₂) (fun t => (B t).dim)]
        refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2,
            Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun y _ => ⟨⟨y.1, (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1,
            (Finset.mem_erase.mp y.2).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      omega
    have hU_le : Module.finrank F U' ≤ 2 + k₂ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim :=
      hcard_U ▸ finrank_span_range_le vU
    have hsum_dim : k₁ + (2 + k₂ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim) =
        Module.finrank F V := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t => (B t).dim) (Finset.mem_univ t₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase t₁) (fun t => (B t).dim)
        (Finset.mem_erase.mpr ⟨Ne.symm ht12, Finset.mem_univ t₂⟩)
      change k₁ + ∑ t ∈ Finset.univ.erase t₁, (B t).dim = ∑ t : Fin s, (B t).dim at h1
      change k₂ + ∑ t ∈ (Finset.univ.erase t₁).erase t₂, (B t).dim =
        ∑ t ∈ Finset.univ.erase t₁, (B t).dim at h2
      omega
    obtain ⟨hWU, hW_eq, hU_eq⟩ := isCompl_of_sup_eq_top_of_finrank_le hsup hW_le hU_le hsum_dim
    have hJ_indep : LinearIndependent F J₁.vec :=
      linearIndependent_of_finrank_span_eq_card J₁.vec (by simpa [W', J₁] using hW_eq)
    have horth : ∀ w ∈ W', ∀ y ∈ U', f w y = 0 ∧ f y w = 0 := by
      intro w hw y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨q, rfl⟩
          rcases q with _ | _ | j | ⟨⟨t, ht1, ht2⟩, j⟩ <;> dsimp only [vU]
          · refine ⟨?_, hv₀ _⟩
            simp only [J₁, w₁, map_sub, LinearMap.sub_apply, hb'_v₀]
            split_ifs <;> simp [hb'_v₀]
          · refine ⟨?_, ?_⟩
            · simp only [J₁, w₁, map_sub, LinearMap.sub_apply, hb'_v₁'']
              by_cases hi0 : i.val = 0
              · have hcond : i.val % 2 = 0 := by omega
                rw [if_pos hcond, map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_v₁'']
                have hi1_eq : i = ⟨0, (B t₁).dim_pos⟩ := Fin.ext hi0
                have hi2_eq : (⟨i.val, by have := i.isLt; change i.val < k₁ at this; omega⟩ : Fin k₂) = ⟨0, (B t₂).dim_pos⟩ := Fin.ext hi0
                simp only [hi0, ↓reduceIte, hi1_eq, hi2_eq]
                change a₁ - (a₁ / a₂) * a₂ = 0
                rw [div_mul_cancel₀ _ ha₂, sub_self]
              · rw [if_neg hi0]
                split_ifs with hcond
                · simp [hb'_v₁'', hi0]
                · simp
            · simp only [J₁, w₁, map_sub, hv₁''_b']
              split_ifs <;> simp [hv₁''_b']
          · -- f (w₁ i) (w₂ j) = 0 and f (w₂ j) (w₁ i) = 0
            constructor
            · simp only [J₁, w₁, w₂, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
              have hA : f (b' t₁ i) (b' t₂ j) = 0 := by rw [hb'_bilin, hB_orth t₁ t₂ ht12]
              have hi_lt : i.val < k₁ := i.isLt
              have hB : f (if i.val % 2 = 0 then c • b' t₂ ⟨i.val, by omega⟩ else 0)
                  (if h : j.val < k₁ ∧ j.val % 2 = 1 then c • b' t₁ ⟨j.val, h.1⟩ else 0) = 0 := by
                split_ifs <;> simp [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
              rw [hA, hB]; simp only [zero_add, zero_sub, add_zero, sub_zero]
              by_cases hi : i.val % 2 = 0
              · by_cases hj : j.val < k₁ ∧ j.val % 2 = 1
                · rw [if_pos hi, dif_pos hj]
                  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin,
                    (B t₂).bilin_eq, (B t₁).bilin_eq]
                  ring
                · rw [if_pos hi, dif_neg hj]
                  simp only [map_smul, map_zero, LinearMap.smul_apply, smul_eq_mul, zero_sub,
                    hb'_bilin, (B t₂).bilin_eq]
                  have : ¬ (i.val = j.val + 1) := by omega
                  simp [this]
              · rw [if_neg hi, map_zero, LinearMap.zero_apply]; simp only [zero_add, zero_sub, add_zero, sub_zero, neg_zero]
                split_ifs with hj
                · simp only [map_smul, smul_eq_mul, hb'_bilin, (B t₁).bilin_eq]
                  have : ¬ (i.val = j.val + 1) := by omega
                  simp [this]
                · simp
            · simp only [J₁, w₁, w₂, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
              have hA : f (b' t₂ j) (b' t₁ i) = 0 := by rw [hb'_bilin, hB_orth t₂ t₁ (Ne.symm ht12)]
              have hi_lt : i.val < k₁ := i.isLt
              have hB : f (if h : j.val < k₁ ∧ j.val % 2 = 1 then c • b' t₁ ⟨j.val, h.1⟩ else 0)
                  (if i.val % 2 = 0 then c • b' t₂ ⟨i.val, by omega⟩ else 0) = 0 := by
                split_ifs <;> simp [hb'_bilin, hB_orth t₁ t₂ ht12]
              rw [hA, hB]; simp only [zero_add, zero_sub, add_zero, sub_zero]
              by_cases hi : i.val % 2 = 0
              · by_cases hj : j.val < k₁ ∧ j.val % 2 = 1
                · rw [if_pos hi, dif_pos hj]
                  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin,
                    (B t₂).bilin_eq, (B t₁).bilin_eq]
                  ring
                · rw [if_pos hi, dif_neg hj]
                  simp only [map_smul, map_zero, LinearMap.zero_apply, smul_eq_mul, add_zero,
                    hb'_bilin, (B t₂).bilin_eq]
                  have : ¬ (j.val = i.val + 1) := by omega
                  simp [this]
              · rw [if_neg hi, map_zero]; simp only [zero_add, zero_sub, add_zero, sub_zero, neg_zero]
                split_ifs with hj
                · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb'_bilin, (B t₁).bilin_eq]
                  have : ¬ (j.val = i.val + 1) := by omega
                  simp [this]
                · simp
          · constructor
            · simp only [J₁, w₁, map_sub, LinearMap.sub_apply, hb'_bilin, hB_orth t₁ t (Ne.symm ht1)]
              split_ifs <;> simp [hb'_bilin, hB_orth t₂ t (Ne.symm ht2)]
            · simp only [J₁, w₁, map_sub, hb'_bilin, hB_orth t t₁ ht1]
              split_ifs <;> simp [hb'_bilin, hB_orth t t₂ ht2]
        · simp
        · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        · intro r x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
      · simp
      · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      · intro r x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
    have hU_lt : Module.finrank F U' < Module.finrank F V := by
      have hpos := (B t₁).dim_pos
      omega
    obtain ⟨dU⟩ := ih hU_lt (f.restrict U')
    exact ⟨gabrielDecomp_prepend_block hWU horth J₁ rfl hJ_indep dU⟩

/-- Every bilinear form on a finite-dimensional vector space has a Gabriel decomposition. -/
theorem exists_gabrielDecomp_aux {F : Type*} [Field F] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V ≤ n → ∀ f : LinearMap.BilinForm F V, Nonempty (GabrielDecomp f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hfin f
    by_cases hnd : Nondegenerate f
    · exact ⟨gabrielDecomp_of_nondegenerate hnd⟩
    unfold Nondegenerate at hnd
    push Not at hnd
    obtain ⟨v₀, hv₀, hv₀_ne⟩ := hnd
    by_cases hright : ∀ x : V, f x v₀ = 0
    · -- Case 1: v₀ ∈ L ∩ R
      let L₀ : Submodule F V := Submodule.span F {v₀}
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl L₀
      have hL₀_dim : Module.finrank F L₀ = 1 := finrank_span_singleton hv₀_ne
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₀ W
      rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hL₀_dim] at hadd
      have hW_lt : Module.finrank F W < n := by omega
      obtain ⟨dW⟩ := ih (Module.finrank F W) hW_lt le_rfl (f.restrict W)
      let J₀ : JordanBlock f :=
        { dim := 1
          dim_pos := by omega
          vec := fun _ => v₀
          bilin_eq := fun i j => by
            fin_cases i; fin_cases j; simp [hv₀] }
      have hJ₀_span : Submodule.span F (Set.range J₀.vec) = L₀ := by
        congr 1; ext x; simp [J₀]
      have hJ₀_indep : LinearIndependent F J₀.vec := by
        rw [Fintype.linearIndependent_iff]
        intro g hsum i
        rw [Fin.sum_univ_one] at hsum
        have h0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₀_ne
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; exact h0
      have horth : ∀ w ∈ L₀, ∀ u ∈ W, f w u = 0 ∧ f u w = 0 := by
        intro w hw u _
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        exact ⟨by simp [hv₀], by simp [hright]⟩
      exact ⟨gabrielDecomp_prepend_block hW horth J₀ hJ₀_span hJ₀_indep dW⟩
    · -- Case 2: ∃ v₁', f v₁' v₀ ≠ 0
      push Not at hright
      obtain ⟨v₁', hv₁'⟩ := hright
      let v₁'' : V := (f v₁' v₀)⁻¹ • v₁'
      have hv₁''₀ : f v₁'' v₀ = 1 := by
        simp [v₁'', inv_mul_cancel₀ hv₁']
      let v₁ : V := v₁'' - (f v₁'' v₁'') • v₀
      have hv₁₀ : f v₁ v₀ = 1 := by
        simp [v₁, hv₁''₀, hv₀]
      have hv₁₁ : f v₁ v₁ = 0 := by
        simp [v₁, hv₁''₀, hv₀]
      let P : Submodule F V := Submodule.span F ({v₀, v₁} : Set V)
      let W : Submodule F V := (f.flip v₀).ker ⊓ (f v₁).ker
      have hPW : IsCompl P W := by
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          intro x ⟨hxP, hxW⟩
          rcases Submodule.mem_span_pair.mp hxP with ⟨a, b, rfl⟩
          have hx1 : f (a • v₀ + b • v₁) v₀ = 0 := hxW.1
          have hx2 : f v₁ (a • v₀ + b • v₁) = 0 := hxW.2
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hv₀, hv₁₀, hv₁₁, mul_zero, mul_one, zero_add, add_zero] at hx1 hx2
          simp [hx1, hx2]
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          let b : F := f x v₀
          let a : F := f v₁ x
          let w : V := x - a • v₀ - b • v₁
          have hwW : w ∈ W := by
            constructor
            · change f w v₀ = 0
              simp [w, hv₀, hv₁₀, b]
            · change f v₁ w = 0
              simp [w, hv₁₀, hv₁₁, a]
          have hpP : a • v₀ + b • v₁ ∈ P :=
            Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
          have heq : (a • v₀ + b • v₁) + w = x := by simp [w]
          rw [← heq]
          exact Submodule.add_mem_sup hpP hwW
      have hP_dim : Module.finrank F P = 2 := by
        have hind : LinearIndependent F (![v₀, v₁] : Fin 2 → V) := by
          rw [Fintype.linearIndependent_iff]
          intro g hsum i
          rw [Fin.sum_univ_two] at hsum
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
          have h1 : f (g 0 • v₀ + g 1 • v₁) v₀ = 0 := by rw [hsum]; simp
          have h2 : f v₁ (g 0 • v₀ + g 1 • v₁) = 0 := by rw [hsum]; simp
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hv₀, hv₁₀, hv₁₁, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          fin_cases i <;> assumption
        have hrange : Set.range (![v₀, v₁] : Fin 2 → V) = {v₀, v₁} := by
          ext x; simp; tauto
        have hfc := finrank_span_eq_card hind
        rw [hrange] at hfc
        simpa [P] using hfc
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P W
      rw [hPW.sup_eq_top, hPW.inf_eq_bot, finrank_top, finrank_bot, hP_dim] at hadd
      have hW_lt : Module.finrank F W < n := by omega
      obtain ⟨dW⟩ := ih (Module.finrank F W) hW_lt le_rfl (f.restrict W)
      by_cases hCbot : dW.nondeg = ⊥
      · -- Subcase 2b: dW.nondeg = ⊥
        let B : Fin dW.s → JordanBlock f := fun t => (dW.blocks t).lift
        have hW_span : Submodule.span F (Set.range (fun p : (Σ t : Fin dW.s, Fin (B t).dim) =>
            (B p.1).vec p.2)) = W := by
          have h1 := dW.compl.sup_eq_top
          rw [hCbot, sup_bot_eq] at h1
          have h2 := congrArg (Submodule.map W.subtype) h1
          rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at h2
          refine Eq.trans ?_ h2
          congr 1; ext x
          constructor
          · rintro ⟨⟨t, i⟩, rfl⟩; exact ⟨(dW.blocks t).vec i, ⟨⟨t, i⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨⟨t, i⟩, rfl⟩, rfl⟩; exact ⟨⟨t, i⟩, rfl⟩
        have hspan : Submodule.span F ({v₀, v₁} ∪ Set.range (fun p : (Σ t : Fin dW.s, Fin (B t).dim) =>
            (B p.1).vec p.2)) = ⊤ := by
          rw [Submodule.span_union, hW_span]
          exact hPW.sup_eq_top
        have hcard : 2 + ∑ t : Fin dW.s, (B t).dim = Module.finrank F V := by
          have hW_dim : Module.finrank F W = ∑ t : Fin dW.s, (B t).dim := by
            have h1 := dW.compl.sup_eq_top
            rw [hCbot, sup_bot_eq] at h1
            have := finrank_span_eq_card dW.indep
            rw [h1, finrank_top, Fintype.card_sigma] at this
            simpa [B, JordanBlock.lift] using this
          omega
        exact gabriel_case_nondeg_empty
          (fun {W'} _ _ _ hlt g => ih (Module.finrank F W') (by omega) le_rfl g)
          hv₀ hv₁₀ hv₁₁ B
          (fun t₁ t₂ hne i j => dW.orth_blocks t₁ t₂ hne i j)
          (fun t i => ((dW.blocks t).vec i).2.1)
          (fun t i => ((dW.blocks t).vec i).2.2)
          hspan hcard
      · -- Subcase 2a: dW.nondeg ≠ ⊥
        let C : Submodule F V := dW.nondeg.map W.subtype
        have hC_nd : Nondegenerate (f.restrict C) := by
          intro x hx
          rcases x with ⟨_, ⟨w, hw, rfl⟩⟩
          have hw0 : w = 0 := congrArg Subtype.val (dW.nondeg_nd ⟨w, hw⟩ fun y =>
            hx ⟨(y.1 : V), ⟨y.1, y.2, rfl⟩⟩)
          ext; simp [hw0]
        let φ : Module.Dual F C :=
          { toFun := fun c => f c.1 v₁
            map_add' := fun x y => by simp
            map_smul' := fun r x => by simp }
        obtain ⟨xC, hxC⟩ := (nondegenerate_flip_bijective hC_nd).2 φ
        have hxC_eq : ∀ c ∈ C, f c xC.1 = f c v₁ := fun c hc => by
          have := LinearMap.congr_fun hxC ⟨c, hc⟩
          exact this
        let ψ : C →ₗ[F] V :=
          { toFun := fun c => c.1 + (f xC.1 c.1) • v₀
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun r a => by simp [mul_smul] }
        let C' : Submodule F V := LinearMap.range ψ
        let U_blk : Submodule F V :=
          (Submodule.span F (Set.range (fun p : (Σ t : Fin dW.s, Fin (dW.blocks t).dim) =>
            (dW.blocks p.1).vec p.2))).map W.subtype
        let U : Submodule F V := Submodule.span F ({v₀, v₁ - xC.1} : Set V) ⊔ U_blk
        have hC_le_W : C ≤ W := Submodule.map_subtype_le W dW.nondeg
        have hxC_W : xC.1 ∈ W := hC_le_W xC.2
        have hUblk_le_W : U_blk ≤ W := Submodule.map_subtype_le W _
        have hW_sup : U_blk ⊔ C = W := by
          rw [← Submodule.map_sup, dW.compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
        have hW_inf : U_blk ⊓ C = ⊥ := by
          rw [← Submodule.map_inf _ (Submodule.injective_subtype W), dW.compl.inf_eq_bot, Submodule.map_bot]
        have hC_orth_Ublk : ∀ c ∈ C, ∀ u ∈ U_blk, f c u = 0 ∧ f u c = 0 := by
          intro c hc u hu
          rcases hc with ⟨wc, hwc, rfl⟩
          rcases hu with ⟨wu, hwu, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hwu
          · rintro _ ⟨⟨t, i⟩, rfl⟩
            exact ⟨(dW.orth_nondeg t i wc hwc).2, (dW.orth_nondeg t i wc hwc).1⟩
          · simp
          · intro a b _ _ ha hb
            exact ⟨by rw [map_add, map_add, ha.1, hb.1, add_zero],
                   by rw [map_add, map_add, LinearMap.add_apply, ha.2, hb.2, add_zero]⟩
          · intro r a _ ha
            exact ⟨by rw [map_smul, map_smul, smul_eq_mul, ha.1, mul_zero],
                   by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ha.2, mul_zero]⟩
        have hC'_orth_U : ∀ c' ∈ C', ∀ u ∈ U, f c' u = 0 ∧ f u c' = 0 := by
          rintro _ ⟨c, rfl⟩ u hu
          have hcW : c.1 ∈ W := hC_le_W c.2
          rcases Submodule.mem_sup.mp hu with ⟨p, hp, ub, hub, rfl⟩
          rcases Submodule.mem_span_pair.mp hp with ⟨a, b, rfl⟩
          have hubW : ub ∈ W := hUblk_le_W hub
          have hcW1 : f c.1 v₀ = 0 := hcW.1
          have hcW2 : f v₁ c.1 = 0 := hcW.2
          have hxW1 : f xC.1 v₀ = 0 := hxC_W.1
          have hubW1 : f ub v₀ = 0 := hubW.1
          have h1 : f (ψ c) v₀ = 0 := by simp [ψ, hcW1, hv₀]
          have h2 : f v₀ (ψ c) = 0 := hv₀ _
          have h3 : f (ψ c) (v₁ - xC.1) = 0 := by
            simp [ψ, hv₀, hxC_eq c.1 c.2]
          have h4 : f (v₁ - xC.1) (ψ c) = 0 := by
            simp [ψ, hcW2, hv₁₀, hxW1]
          have h5 : f (ψ c) ub = 0 := by
            simp [ψ, hv₀, (hC_orth_Ublk c.1 c.2 ub hub).1]
          have h6 : f ub (ψ c) = 0 := by
            simp [ψ, hubW1, (hC_orth_Ublk c.1 c.2 ub hub).2]
          exact ⟨by simp [h1, h3, h5], by
            rw [map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
              LinearMap.smul_apply, LinearMap.smul_apply, h2, h4, h6]
            simp⟩
        have hC'_nd : Nondegenerate (f.restrict C') := by
          intro y hy
          rcases y with ⟨_, ⟨c, rfl⟩⟩
          have hc0 : c = 0 := hC_nd c fun c₂ => by
            have h1 := hy ⟨ψ c₂, ⟨c₂, rfl⟩⟩
            change f (ψ c) (ψ c₂) = 0 at h1
            have hcW1 : f c.1 v₀ = 0 := (hC_le_W c.2).1
            simp [ψ, hv₀, hcW1] at h1
            exact h1
          ext; simp [hc0]
        have hC'U : IsCompl C' U := by
          constructor
          · rw [disjoint_iff, Submodule.eq_bot_iff]
            intro y ⟨hyC', hyU⟩
            have hy0 : (⟨y, hyC'⟩ : C') = 0 := hC'_nd ⟨y, hyC'⟩ fun z =>
              (hC'_orth_U z.1 z.2 y hyU).2
            exact congrArg Subtype.val hy0
          · rw [codisjoint_iff, eq_top_iff]
            intro y _
            have hyPW : y ∈ P ⊔ W := by rw [hPW.sup_eq_top]; trivial
            rcases Submodule.mem_sup.mp hyPW with ⟨p, hp, w, hw, rfl⟩
            rcases Submodule.mem_span_pair.mp hp with ⟨a, b, rfl⟩
            have hw' : w ∈ U_blk ⊔ C := by rw [hW_sup]; exact hw
            rcases Submodule.mem_sup.mp hw' with ⟨ub, hub, c, hc, rfl⟩
            have hv₀U : v₀ ∈ U := Submodule.mem_sup_left (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
            have hv₁xU : v₁ - xC.1 ∈ U :=
              Submodule.mem_sup_left (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
            have hubU : ub ∈ U := Submodule.mem_sup_right hub
            have hcbC : b • xC.1 + c ∈ C := C.add_mem (C.smul_mem b xC.2) hc
            have hpsiC' : ψ ⟨b • xC.1 + c, hcbC⟩ ∈ C' := ⟨⟨b • xC.1 + c, hcbC⟩, rfl⟩
            have heq : a • v₀ + b • v₁ + (ub + c) =
                ψ ⟨b • xC.1 + c, hcbC⟩ +
                  ((a - f xC.1 (b • xC.1 + c)) • v₀ + b • (v₁ - xC.1) + ub) := by
              change a • v₀ + b • v₁ + (ub + c) =
                ((b • xC.1 + c) + (f xC.1 (b • xC.1 + c)) • v₀) +
                  ((a - f xC.1 (b • xC.1 + c)) • v₀ + b • (v₁ - xC.1) + ub)
              simp only [sub_smul, smul_sub]
              abel
            rw [heq]
            refine Submodule.add_mem_sup hpsiC' ?_
            exact U.add_mem (U.add_mem (U.smul_mem _ hv₀U) (U.smul_mem _ hv₁xU)) hubU
        have hC'_pos : 0 < Module.finrank F C' := by
          have hC_ne : C ≠ ⊥ := by
            intro h
            apply hCbot
            rw [Submodule.eq_bot_iff]
            intro w hw
            have : (w : V) ∈ C := ⟨w, hw, rfl⟩
            rw [h] at this
            exact Subtype.ext this
          have hC_pos : 0 < Module.finrank F C := Module.finrank_pos_iff_exists_ne_zero.mpr (by
            rcases Submodule.exists_mem_ne_zero_of_ne_bot hC_ne with ⟨c, hc, hne⟩
            exact ⟨⟨c, hc⟩, by simpa using hne⟩)
          have hψ_inj : Function.Injective ψ := by
            rw [injective_iff_map_eq_zero]
            intro c hc
            have hcW : c.1 ∈ W := hC_le_W c.2
            have h0 : c.1 + (f xC.1 c.1) • v₀ = 0 := hc
            have hmemPW : c.1 ∈ P ⊓ W := by
              refine ⟨?_, hcW⟩
              have : c.1 = -(f xC.1 c.1) • v₀ := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
              rw [this]
              exact Submodule.mem_span_pair.mpr ⟨-(f xC.1 c.1), 0, by simp⟩
            rw [hPW.inf_eq_bot] at hmemPW
            exact Subtype.ext hmemPW
          have heq_dim : Module.finrank F C' = Module.finrank F C :=
            LinearMap.finrank_range_of_inj hψ_inj
          omega
        have hadd' := Submodule.finrank_sup_add_finrank_inf_eq C' U
        rw [hC'U.sup_eq_top, hC'U.inf_eq_bot, finrank_top, finrank_bot] at hadd'
        have hU_lt : Module.finrank F U < n := by omega
        obtain ⟨dU⟩ := ih (Module.finrank F U) hU_lt le_rfl (f.restrict U)
        exact ⟨gabrielDecomp_append_nondeg hC'U hC'_orth_U hC'_nd dU⟩

theorem exists_gabrielDecomp {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : LinearMap.BilinForm F V) : Nonempty (GabrielDecomp f) :=
  exists_gabrielDecomp_aux (Module.finrank F V) le_rfl f


/-! ## Module 3A: Asymmetry, Reciprocal Polynomials, and Orthogonal Splitting -/

/-- The asymmetry automorphism `σ : V ≃ₗ[F] V` of a nondegenerate bilinear form `f`,
satisfying `f x (σ y) = f y x`. -/
noncomputable def asymm {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) : V ≃ₗ[F] V :=
  (LinearEquiv.ofBijective f (nondegenerate_bijective hf)).trans
    (LinearEquiv.ofBijective f.flip (nondegenerate_flip_bijective hf)).symm

lemma asymm_spec {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) (x y : V) :
    f x (asymm hf y) = f y x := by
  have h := (LinearEquiv.ofBijective f.flip (nondegenerate_flip_bijective hf)).apply_symm_apply
    ((LinearEquiv.ofBijective f (nondegenerate_bijective hf)) y)
  have h2 := LinearMap.congr_fun h x
  exact h2

lemma asymm_isometry {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) (x y : V) :
    f (asymm hf x) (asymm hf y) = f x y := by
  rw [asymm_spec, asymm_spec]

lemma asymm_adj {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) (x y : V) :
    f (asymm hf x) y = f x ((asymm hf).symm y) := by
  conv_lhs => rw [← (asymm hf).apply_symm_apply y]
  exact asymm_isometry hf x ((asymm hf).symm y)

lemma asymm_symm_adj {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) (x y : V) :
    f ((asymm hf).symm x) y = f x (asymm hf y) := by
  have h := asymm_adj hf ((asymm hf).symm x) (asymm hf y)
  simpa using h.symm

lemma asymm_pow_adj {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    (k : ℕ) (x y : V) :
    f (((asymm hf : Module.End F V) ^ k) x) y = f x ((((asymm hf).symm : Module.End F V) ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change f (asymm hf (((asymm hf : Module.End F V) ^ k) x)) y = _
    rw [asymm_adj, ih, pow_succ, Module.End.mul_apply]; rfl

lemma asymm_aeval_adj {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    (g : F[X]) (x y : V) :
    f (Polynomial.aeval (asymm hf : Module.End F V) g x) y =
      f x (Polynomial.aeval ((asymm hf).symm : Module.End F V) g y) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
    rw [asymm_pow_adj]

lemma asymm_aeval_symm_adj {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    (g : F[X]) (x y : V) :
    f (Polynomial.aeval ((asymm hf).symm : Module.End F V) g x) y =
      f x (Polynomial.aeval (asymm hf : Module.End F V) g y) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
    have h := asymm_pow_adj hf n ((((asymm hf).symm : Module.End F V) ^ n) x)
      (((asymm hf : Module.End F V) ^ n) y)
    have hl : ∀ m (z : V), ((asymm hf : Module.End F V) ^ m)
        ((((asymm hf).symm : Module.End F V) ^ m) z) = z := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ihm =>
        intro z
        rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
        rw [ihm (((asymm hf).symm : Module.End F V) z)]
        exact (asymm hf).apply_symm_apply z
    have hr : ∀ m (z : V), ((((asymm hf).symm : Module.End F V) ^ m)
        (((asymm hf : Module.End F V) ^ m) z)) = z := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ihm =>
        intro z
        rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
        rw [ihm ((asymm hf : Module.End F V) z)]
        exact (asymm hf).symm_apply_apply z
    rw [hl, hr] at h
    rw [h]

lemma asymm_comm_symm {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) :
    Commute (asymm hf : Module.End F V) ((asymm hf).symm : Module.End F V) := by
  ext x
  simp [Module.End.mul_apply]

lemma asymm_aeval_comm {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    (g h : F[X]) (x : V) :
    Polynomial.aeval (asymm hf : Module.End F V) g
      (Polynomial.aeval ((asymm hf).symm : Module.End F V) h x) =
    Polynomial.aeval ((asymm hf).symm : Module.End F V) h
      (Polynomial.aeval (asymm hf : Module.End F V) g x) := by
  have hcomm : Commute (Polynomial.aeval (asymm hf : Module.End F V) g)
      (Polynomial.aeval ((asymm hf).symm : Module.End F V) h) := by
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]; exact hp.add_left hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hc : Commute (asymm hf : Module.End F V)
          (Polynomial.aeval ((asymm hf).symm : Module.End F V) h) := by
        induction h using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact hp.add_right hq
        | monomial m b =>
          rw [Polynomial.aeval_monomial]
          exact ((asymm_comm_symm hf).pow_right m).smul_right b
      exact (hc.pow_left n).smul_left a
  exact LinearMap.congr_fun hcomm x

/-- Key identity connecting `Polynomial.reverse` and `aeval σ⁻¹`:
`aeval σ (reverse g) = σ ^ (natDegree g) ∘ aeval σ⁻¹ g`. -/
lemma aeval_reverse {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (e : V ≃ₗ[F] V) (g : F[X]) :
    Polynomial.aeval (e : Module.End F V) g.reverse =
      ((e : Module.End F V) ^ g.natDegree) * Polynomial.aeval (e.symm : Module.End F V) g := by
  have hmul : (e : Module.End F V) * (e.symm : Module.End F V) = 1 := by
    ext x; simp [Module.End.mul_apply]
  have hcancel : ∀ k : ℕ, ((e : Module.End F V) ^ k) * ((e.symm : Module.End F V) ^ k) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (e : Module.End F V), hmul, one_mul, ihk]
  have hpow : ∀ k ≤ g.natDegree,
      ((e : Module.End F V) ^ g.natDegree) * ((e.symm : Module.End F V) ^ k) =
        (e : Module.End F V) ^ (g.natDegree - k) := by
    intro k hk
    have hsub : g.natDegree = (g.natDegree - k) + k := by omega
    conv_lhs => rw [hsub, pow_add, mul_assoc]
    rw [hcancel k, mul_one]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g.reverse]
  conv_rhs => arg 2; rw [Polynomial.as_sum_range_C_mul_X_pow g]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Finset.mul_sum]
  have hdeg_le : g.reverse.natDegree ≤ g.natDegree := Polynomial.reverse_natDegree_le g
  have hlhs_pad : ∑ i ∈ Finset.range (g.reverse.natDegree + 1),
      (algebraMap F (Module.End F V)) (g.reverse.coeff i) * (e : Module.End F V) ^ i =
      ∑ i ∈ Finset.range (g.natDegree + 1),
      (algebraMap F (Module.End F V)) (g.reverse.coeff i) * (e : Module.End F V) ^ i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) fun i _ hi => ?_
    have hgt : g.reverse.natDegree < i := by
      rw [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
  rw [hlhs_pad]
  refine Finset.sum_bij (fun i _ => g.natDegree - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨g.natDegree - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ g.natDegree := by omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi_le]
    have hcomm : ((e : Module.End F V) ^ g.natDegree) *
        ((algebraMap F (Module.End F V)) (g.coeff (g.natDegree - i)) *
          (e.symm : Module.End F V) ^ (g.natDegree - i)) =
        (algebraMap F (Module.End F V)) (g.coeff (g.natDegree - i)) *
          (((e : Module.End F V) ^ g.natDegree) * (e.symm : Module.End F V) ^ (g.natDegree - i)) := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [hcomm, hpow (g.natDegree - i) (by omega)]
    have : g.natDegree - (g.natDegree - i) = i := by omega
    rw [this]

/-- Normalized monic reciprocal polynomial `p^* = (p.coeff 0)⁻¹ • p.reverse`. -/
noncomputable def recip {F : Type*} [Field F] (g : F[X]) : F[X] :=
  (g.coeff 0)⁻¹ • g.reverse

lemma natDegree_smul_ne_zero {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (g : F[X]) :
    (c • g).natDegree = g.natDegree := by
  rw [← Polynomial.C_mul', Polynomial.natDegree_C_mul hc]

lemma reverse_natDegree_of_c0 {F : Type*} [Field F] {g : F[X]} (h0 : g.coeff 0 ≠ 0) :
    g.reverse.natDegree = g.natDegree := by
  rw [Polynomial.reverse_natDegree]
  have ht : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  rw [ht, Nat.sub_zero]

lemma recip_natDegree {F : Type*} [Field F] {g : F[X]} (h0 : g.coeff 0 ≠ 0) :
    (recip g).natDegree = g.natDegree := by
  rw [recip, natDegree_smul_ne_zero (inv_ne_zero h0), reverse_natDegree_of_c0 h0]

lemma recip_monic {F : Type*} [Field F] {g : F[X]} (h0 : g.coeff 0 ≠ 0) :
    (recip g).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, recip_natDegree h0, recip,
    Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_reverse,
    Polynomial.revAt_le le_rfl, Nat.sub_self]
  exact inv_mul_cancel₀ h0

lemma reverse_smul_ne_zero {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (g : F[X]) :
    (c • g).reverse = c • g.reverse := by
  ext n
  by_cases hn : n ≤ g.natDegree
  · rw [Polynomial.coeff_smul, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      natDegree_smul_ne_zero hc, Polynomial.revAt_le hn, Polynomial.coeff_smul]
  · have h1 : (c • g).reverse.natDegree < n := by
      have := Polynomial.reverse_natDegree_le (c • g)
      rw [natDegree_smul_ne_zero hc] at this; omega
    have h2 : g.reverse.natDegree < n := by
      have := Polynomial.reverse_natDegree_le g; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_smul,
      Polynomial.coeff_eq_zero_of_natDegree_lt h2, smul_zero]

lemma reverse_reverse_of_c0 {F : Type*} [Field F] {g : F[X]} (h0 : g.coeff 0 ≠ 0) :
    g.reverse.reverse = g := by
  have hdeg : g.reverse.natDegree = g.natDegree := reverse_natDegree_of_c0 h0
  ext n
  by_cases hn : n ≤ g.natDegree
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hn,
      Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
    have : g.natDegree - (g.natDegree - n) = n := by omega
    rw [this]
  · have h1 : g.reverse.reverse.natDegree < n := by
      have := Polynomial.reverse_natDegree_le g.reverse
      rw [hdeg] at this; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma recip_recip {F : Type*} [Field F] {g : F[X]} (hm : g.Monic) (h0 : g.coeff 0 ≠ 0) :
    recip (recip g) = g := by
  have hrev_rev : g.reverse.reverse = g := reverse_reverse_of_c0 h0
  have hrc0 : (recip g).coeff 0 = (g.coeff 0)⁻¹ := by
    rw [recip, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero_reverse,
      hm.leadingCoeff, mul_one]
  rw [recip, hrc0, inv_inv, recip, reverse_smul_ne_zero (inv_ne_zero h0), smul_smul,
    mul_inv_cancel₀ h0, one_smul, hrev_rev]

lemma recip_mul {F : Type*} [Field F] {p q : F[X]} :
    recip (p * q) = recip p * recip q := by
  simp only [recip, Polynomial.mul_coeff_zero, _root_.mul_inv_rev, Polynomial.reverse_mul_of_domain]
  rw [smul_mul_smul_comm, mul_comm (q.coeff 0)⁻¹]

lemma recip_pow {F : Type*} [Field F] (p : F[X]) (k : ℕ) :
    recip (p ^ k) = (recip p) ^ k := by
  induction k with
  | zero => simp [recip, Polynomial.reverse, Polynomial.reflect_one]
  | succ k ih => rw [pow_succ, pow_succ, recip_mul, ih]

lemma recip_irreducible {F : Type*} [Field F] {p : F[X]} (hp : Irreducible p)
    (hm : p.Monic) (h0 : p.coeff 0 ≠ 0) : Irreducible (recip p) := by
  have hdeg : (recip p).natDegree = p.natDegree := recip_natDegree h0
  have hpos : 0 < (recip p).natDegree := by rw [hdeg]; exact hp.natDegree_pos
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a.coeff 0 ≠ 0 := by
      intro h
      have hrc0 : (recip p).coeff 0 = (p.coeff 0)⁻¹ := by
        rw [recip, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero_reverse,
          hm.leadingCoeff, mul_one]
      have := congrArg (fun r => r.coeff 0) hab
      rw [hrc0, Polynomial.mul_coeff_zero, h, zero_mul] at this
      exact inv_ne_zero h0 this
    have hb0 : b.coeff 0 ≠ 0 := by
      intro h
      have hrc0 : (recip p).coeff 0 = (p.coeff 0)⁻¹ := by
        rw [recip, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero_reverse,
          hm.leadingCoeff, mul_one]
      have := congrArg (fun r => r.coeff 0) hab
      rw [hrc0, Polynomial.mul_coeff_zero, h, mul_zero] at this
      exact inv_ne_zero h0 this
    have hmul : p = recip a * recip b := by
      rw [← recip_recip hm h0, hab, recip_mul]
    rcases hp.isUnit_or_isUnit hmul with hua | hub
    · left
      have ha_deg : a.natDegree = 0 := by
        rw [← recip_natDegree ha0]
        exact Polynomial.natDegree_eq_zero_of_isUnit hua
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree (fun h => ha0 (by simp [h])), ha_deg]; rfl)
    · right
      have hb_deg : b.natDegree = 0 := by
        rw [← recip_natDegree hb0]
        exact Polynomial.natDegree_eq_zero_of_isUnit hub
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree (fun h => hb0 (by simp [h])), hb_deg]; rfl)

/-- Orthogonal complement splitting along a `σ`-invariant nondegenerate subspace. -/
lemma split_of_invariant_nondegenerate {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    {U : Submodule F V}
    (hU_inv : ∀ u ∈ U, asymm hf u ∈ U)
    (hU_nd : Nondegenerate (f.restrict U)) :
    let W : Submodule F V :=
      { carrier := { w | ∀ u ∈ U, f u w = 0 }
        add_mem' := fun ha hb u hu => by simp [ha u hu, hb u hu]
        zero_mem' := fun u _ => by simp
        smul_mem' := fun r _ hx u hu => by simp [hx u hu] }
    IsCompl U W ∧ (∀ u ∈ U, ∀ w ∈ W, f u w = 0 ∧ f w u = 0) ∧ Nondegenerate (f.restrict W) := by
  intro W
  have hσU_bij : ∀ u ∈ U, ∃ u' ∈ U, asymm hf u' = u := by
    let σU : U →ₗ[F] U :=
      { toFun := fun u => ⟨asymm hf u.1, hU_inv u.1 u.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp }
    have hinj : Function.Injective σU := fun a b h => Subtype.ext ((asymm hf).injective (congrArg Subtype.val h))
    have hsurj : Function.Surjective σU :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    intro u hu
    obtain ⟨u', hu'⟩ := hsurj ⟨u, hu⟩
    exact ⟨u'.1, u'.2, congrArg Subtype.val hu'⟩
  have horth : ∀ u ∈ U, ∀ w ∈ W, f u w = 0 ∧ f w u = 0 := by
    intro u hu w hw
    refine ⟨hw u hu, ?_⟩
    obtain ⟨u', hu', rfl⟩ := hσU_bij u hu
    rw [asymm_spec]
    exact hw u' hu'
  have hdisj : Disjoint U W := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    have hx0 : (⟨x, hxU⟩ : U) = 0 := hU_nd ⟨x, hxU⟩ fun y => (horth y.1 y.2 x hxW).2
    exact congrArg Subtype.val hx0
  have hsup : U ⊔ W = ⊤ := by
    let φ : V →ₗ[F] Module.Dual F U :=
      { toFun := fun v =>
          { toFun := fun u => f u.1 v
            map_add' := fun a b => by simp
            map_smul' := fun r a => by simp }
        map_add' := fun v₁ v₂ => by ext u; simp
        map_smul' := fun r v => by ext u; simp }
    have hker : LinearMap.ker φ = W := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
      constructor
      · intro h u hu; exact h ⟨u, hu⟩
      · intro h ⟨u, hu⟩; exact h u hu
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker] at hrn
    have hrle : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F U := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      rw [Subspace.dual_finrank_eq] at h1
      exact h1
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
    have hge : Module.finrank F V ≤ Module.finrank F ↥(U ⊔ W) := by omega
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)
  have hUW : IsCompl U W := ⟨hdisj, codisjoint_iff.mpr hsup⟩
  refine ⟨hUW, horth, ?_⟩
  intro w hw
  apply Subtype.ext
  apply hf w.1
  intro y
  have hy : y ∈ U ⊔ W := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, w', hw', rfl⟩
  rw [map_add, (horth u hu w.1 w.2).2, zero_add]
  exact hw ⟨w', hw'⟩

/-- Case B1 direct solution: if `V` is cyclic under `σ` with `g(σ) v = 0 ↔ g(σ⁻¹) v = 0`,
then `Good f` holds via `g(σ) v ↦ g(σ⁻¹) v`. -/
lemma good_of_cyclic_self {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    (v : V)
    (hgen : ∀ x : V, ∃ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = x)
    (hann : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = 0 ↔
      Polynomial.aeval ((asymm hf).symm : Module.End F V) g v = 0) :
    Good f := by
  classical
  let σ := asymm hf
  have hwd : ∀ g₁ g₂ : F[X],
      Polynomial.aeval (σ : Module.End F V) g₁ v = Polynomial.aeval (σ : Module.End F V) g₂ v →
      Polynomial.aeval (σ.symm : Module.End F V) g₁ v = Polynomial.aeval (σ.symm : Module.End F V) g₂ v := by
    intro g₁ g₂ h
    have h0 : Polynomial.aeval (σ : Module.End F V) (g₁ - g₂) v = 0 := by
      simp [h]
    have h0' := (hann (g₁ - g₂)).mp h0
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0'
    exact h0'
  let pick : V → F[X] := fun x => Classical.choose (hgen x)
  have hpick : ∀ x, Polynomial.aeval (σ : Module.End F V) (pick x) v = x :=
    fun x => Classical.choose_spec (hgen x)
  let eFun : V → V := fun x => Polynomial.aeval (σ.symm : Module.End F V) (pick x) v
  have he_eval : ∀ g : F[X], eFun (Polynomial.aeval (σ : Module.End F V) g v) =
      Polynomial.aeval (σ.symm : Module.End F V) g v := fun g =>
    hwd (pick (Polynomial.aeval (σ : Module.End F V) g v)) g (hpick _)
  let eLin : V →ₗ[F] V :=
    { toFun := eFun
      map_add' := fun x y => by
        obtain ⟨g₁, rfl⟩ := hgen x
        obtain ⟨g₂, rfl⟩ := hgen y
        have hsum : Polynomial.aeval (σ : Module.End F V) g₁ v +
            Polynomial.aeval (σ : Module.End F V) g₂ v =
            Polynomial.aeval (σ : Module.End F V) (g₁ + g₂) v := by simp
        rw [hsum, he_eval, he_eval, he_eval, map_add, LinearMap.add_apply]
      map_smul' := fun r x => by
        obtain ⟨g, rfl⟩ := hgen x
        have hsm : r • Polynomial.aeval (σ : Module.End F V) g v =
            Polynomial.aeval (σ : Module.End F V) (r • g) v := by simp
        rw [hsm, he_eval, he_eval, map_smul, LinearMap.smul_apply]
        rfl }
  have hinj : Function.Injective eLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := hgen x
    change eFun (Polynomial.aeval (σ : Module.End F V) g v) = 0 at hx
    rw [he_eval] at hx
    exact (hann g).mpr hx
  let e : V ≃ₗ[F] V := LinearEquiv.ofBijective eLin
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨e, fun x y => ?_⟩
  obtain ⟨g, rfl⟩ := hgen x
  obtain ⟨h, rfl⟩ := hgen y
  change f (eFun (Polynomial.aeval (σ : Module.End F V) g v))
    (eFun (Polynomial.aeval (σ : Module.End F V) h v)) =
    f (Polynomial.aeval (σ : Module.End F V) h v) (Polynomial.aeval (σ : Module.End F V) g v)
  rw [he_eval, he_eval, asymm_aeval_symm_adj, asymm_aeval_comm, ← asymm_aeval_adj]

/-- Case A direct solution: if `V = S ⊕ T` with `S = F[σ]v`, `T = F[σ⁻¹]w`, `f(S,S) = f(T,T) = 0`,
and `g(σ)v = 0 ↔ g(σ⁻¹)w = 0`, then `Good f` holds via `g(σ)v + h(σ⁻¹)w ↦ g(σ⁻¹)w + h(σ)v`. -/
lemma good_of_cyclic_pair {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    {S T : Submodule F V} (hST : IsCompl S T)
    (hSS : ∀ s₁ ∈ S, ∀ s₂ ∈ S, f s₁ s₂ = 0)
    (hTT : ∀ t₁ ∈ T, ∀ t₂ ∈ T, f t₁ t₂ = 0)
    (v w : V)
    (hSgen : ∀ s ∈ S, ∃ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = s)
    (hTgen : ∀ t ∈ T, ∃ h : F[X], Polynomial.aeval ((asymm hf).symm : Module.End F V) h w = t)
    (hSmem : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v ∈ S)
    (hTmem : ∀ h : F[X], Polynomial.aeval ((asymm hf).symm : Module.End F V) h w ∈ T)
    (hann : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = 0 ↔
      Polynomial.aeval ((asymm hf).symm : Module.End F V) g w = 0) :
    Good f := by
  classical
  let σ := asymm hf
  have hwd1 : ∀ g₁ g₂ : F[X],
      Polynomial.aeval (σ : Module.End F V) g₁ v = Polynomial.aeval (σ : Module.End F V) g₂ v →
      Polynomial.aeval (σ.symm : Module.End F V) g₁ w = Polynomial.aeval (σ.symm : Module.End F V) g₂ w := by
    intro g₁ g₂ h
    have h0 : Polynomial.aeval (σ : Module.End F V) (g₁ - g₂) v = 0 := by simp [h]
    have h0' := (hann (g₁ - g₂)).mp h0
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0'
    exact h0'
  have hwd2 : ∀ g₁ g₂ : F[X],
      Polynomial.aeval (σ.symm : Module.End F V) g₁ w = Polynomial.aeval (σ.symm : Module.End F V) g₂ w →
      Polynomial.aeval (σ : Module.End F V) g₁ v = Polynomial.aeval (σ : Module.End F V) g₂ v := by
    intro g₁ g₂ h
    have h0 : Polynomial.aeval (σ.symm : Module.End F V) (g₁ - g₂) w = 0 := by simp [h]
    have h0' := (hann (g₁ - g₂)).mpr h0
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0'
    exact h0'
  let e1Fun : S → T := fun s =>
    ⟨Polynomial.aeval (σ.symm : Module.End F V) (Classical.choose (hSgen s.1 s.2)) w, hTmem _⟩
  let e2Fun : T → S := fun t =>
    ⟨Polynomial.aeval (σ : Module.End F V) (Classical.choose (hTgen t.1 t.2)) v, hSmem _⟩
  have he1 : ∀ g : F[X], (e1Fun ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ : V) =
      Polynomial.aeval (σ.symm : Module.End F V) g w := fun g =>
    hwd1 _ g (Classical.choose_spec (hSgen _ (hSmem g)))
  have he2 : ∀ h : F[X], (e2Fun ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ : V) =
      Polynomial.aeval (σ : Module.End F V) h v := fun h =>
    hwd2 _ h (Classical.choose_spec (hTgen _ (hTmem h)))
  let e1 : S →ₗ[F] T :=
    { toFun := e1Fun
      map_add' := fun s₁ s₂ => by
        obtain ⟨g₁, hg₁⟩ := hSgen s₁.1 s₁.2
        obtain ⟨g₂, hg₂⟩ := hSgen s₂.1 s₂.2
        have hs₁ : s₁ = ⟨Polynomial.aeval (σ : Module.End F V) g₁ v, hSmem g₁⟩ := Subtype.ext hg₁.symm
        have hs₂ : s₂ = ⟨Polynomial.aeval (σ : Module.End F V) g₂ v, hSmem g₂⟩ := Subtype.ext hg₂.symm
        have hs12 : s₁ + s₂ = ⟨Polynomial.aeval (σ : Module.End F V) (g₁ + g₂) v, hSmem (g₁ + g₂)⟩ := by
          ext; simp [hs₁, hs₂]
        apply Subtype.ext
        rw [Submodule.coe_add, hs12, hs₁, hs₂, he1, he1, he1, map_add, LinearMap.add_apply]
      map_smul' := fun r s => by
        obtain ⟨g, hg⟩ := hSgen s.1 s.2
        have hs : s = ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ := Subtype.ext hg.symm
        have hrs : r • s = ⟨Polynomial.aeval (σ : Module.End F V) (r • g) v, hSmem (r • g)⟩ := by
          ext; simp [hs]
        apply Subtype.ext
        rw [RingHom.id_apply, Submodule.coe_smul, hrs, hs, he1, he1, map_smul, LinearMap.smul_apply] }
  let e2 : T →ₗ[F] S :=
    { toFun := e2Fun
      map_add' := fun t₁ t₂ => by
        obtain ⟨h₁, hh₁⟩ := hTgen t₁.1 t₁.2
        obtain ⟨h₂, hh₂⟩ := hTgen t₂.1 t₂.2
        have ht₁ : t₁ = ⟨Polynomial.aeval (σ.symm : Module.End F V) h₁ w, hTmem h₁⟩ := Subtype.ext hh₁.symm
        have ht₂ : t₂ = ⟨Polynomial.aeval (σ.symm : Module.End F V) h₂ w, hTmem h₂⟩ := Subtype.ext hh₂.symm
        have ht12 : t₁ + t₂ = ⟨Polynomial.aeval (σ.symm : Module.End F V) (h₁ + h₂) w, hTmem (h₁ + h₂)⟩ := by
          ext; simp [ht₁, ht₂]
        apply Subtype.ext
        rw [Submodule.coe_add, ht12, ht₁, ht₂, he2, he2, he2, map_add, LinearMap.add_apply]
      map_smul' := fun r t => by
        obtain ⟨h, hh⟩ := hTgen t.1 t.2
        have ht : t = ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ := Subtype.ext hh.symm
        have hrt : r • t = ⟨Polynomial.aeval (σ.symm : Module.End F V) (r • h) w, hTmem (r • h)⟩ := by
          ext; simp [ht]
        apply Subtype.ext
        rw [RingHom.id_apply, Submodule.coe_smul, hrt, ht, he2, he2, map_smul, LinearMap.smul_apply] }
  let φ : (S × T) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl S T hST
  let swapST : (S × T) ≃ₗ[F] (S × T) :=
    { toFun := fun p => (e2 p.2, e1 p.1)
      invFun := fun p => (e2 p.2, e1 p.1)
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp
      left_inv := fun ⟨s, t⟩ => by
        obtain ⟨g, hg⟩ := hSgen s.1 s.2
        obtain ⟨h, hh⟩ := hTgen t.1 t.2
        have hs : s = ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ := Subtype.ext hg.symm
        have ht : t = ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ := Subtype.ext hh.symm
        ext
        · change (e2Fun (e1Fun s) : V) = s.1
          rw [hs]
          have h1 : e1Fun ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ =
              ⟨Polynomial.aeval (σ.symm : Module.End F V) g w, hTmem g⟩ := Subtype.ext (he1 g)
          rw [h1, he2]
        · change (e1Fun (e2Fun t) : V) = t.1
          rw [ht]
          have h2 : e2Fun ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ =
              ⟨Polynomial.aeval (σ : Module.End F V) h v, hSmem h⟩ := Subtype.ext (he2 h)
          rw [h2, he1]
      right_inv := fun ⟨s, t⟩ => by
        obtain ⟨g, hg⟩ := hSgen s.1 s.2
        obtain ⟨h, hh⟩ := hTgen t.1 t.2
        have hs : s = ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ := Subtype.ext hg.symm
        have ht : t = ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ := Subtype.ext hh.symm
        ext
        · change (e2Fun (e1Fun s) : V) = s.1
          rw [hs]
          have h1 : e1Fun ⟨Polynomial.aeval (σ : Module.End F V) g v, hSmem g⟩ =
              ⟨Polynomial.aeval (σ.symm : Module.End F V) g w, hTmem g⟩ := Subtype.ext (he1 g)
          rw [h1, he2]
        · change (e1Fun (e2Fun t) : V) = t.1
          rw [ht]
          have h2 : e2Fun ⟨Polynomial.aeval (σ.symm : Module.End F V) h w, hTmem h⟩ =
              ⟨Polynomial.aeval (σ : Module.End F V) h v, hSmem h⟩ := Subtype.ext (he2 h)
          rw [h2, he1] }
  have hφ_apply : ∀ p : S × T, φ p = (p.1 : V) + (p.2 : V) := fun _ => rfl
  refine ⟨φ.symm.trans (swapST.trans φ), fun x y => ?_⟩
  obtain ⟨⟨sx, tx⟩, rfl⟩ := φ.surjective x
  obtain ⟨⟨sy, ty⟩, rfl⟩ := φ.surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [swapST, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hφ_apply, map_add,
    LinearMap.add_apply]
  rw [hSS (e2 tx).1 (e2 tx).2 (e2 ty).1 (e2 ty).2,
      hTT (e1 sx).1 (e1 sx).2 (e1 sy).1 (e1 sy).2,
      hSS sy.1 sy.2 sx.1 sx.2,
      hTT ty.1 ty.2 tx.1 tx.2,
      zero_add, add_zero, zero_add, add_zero]
  have hcross1 : f (e2 tx).1 (e1 sy).1 = f sy.1 tx.1 := by
    obtain ⟨gx, hgx⟩ := hTgen tx.1 tx.2
    obtain ⟨gy, hgy⟩ := hSgen sy.1 sy.2
    have htx : tx = ⟨Polynomial.aeval (σ.symm : Module.End F V) gx w, hTmem gx⟩ := Subtype.ext hgx.symm
    have hsy : sy = ⟨Polynomial.aeval (σ : Module.End F V) gy v, hSmem gy⟩ := Subtype.ext hgy.symm
    rw [htx, hsy]
    change f (e2Fun _) (e1Fun _) = _
    rw [he2, he1, asymm_aeval_adj]
    have hcomm : Polynomial.aeval (σ.symm : Module.End F V) gx
        (Polynomial.aeval (σ.symm : Module.End F V) gy w) =
        Polynomial.aeval (σ.symm : Module.End F V) gy
        (Polynomial.aeval (σ.symm : Module.End F V) gx w) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
    rw [hcomm, ← asymm_aeval_adj]
  have hcross2 : f (e1 sx).1 (e2 ty).1 = f ty.1 sx.1 := by
    obtain ⟨gx, hgx⟩ := hSgen sx.1 sx.2
    obtain ⟨gy, hgy⟩ := hTgen ty.1 ty.2
    have hsx : sx = ⟨Polynomial.aeval (σ : Module.End F V) gx v, hSmem gx⟩ := Subtype.ext hgx.symm
    have hty : ty = ⟨Polynomial.aeval (σ.symm : Module.End F V) gy w, hTmem gy⟩ := Subtype.ext hgy.symm
    rw [hsx, hty]
    change f (e1Fun _) (e2Fun _) = _
    rw [he1, he2]
    have hcomm : Polynomial.aeval (σ.symm : Module.End F V) gy
        (σ (Polynomial.aeval (σ.symm : Module.End F V) gx w)) =
        Polynomial.aeval (σ.symm : Module.End F V) gx
        (σ (Polynomial.aeval (σ.symm : Module.End F V) gy w)) := by
      have h1 := asymm_aeval_comm hf Polynomial.X gx w
      have h2 := asymm_aeval_comm hf Polynomial.X gy w
      simp only [Polynomial.aeval_X] at h1 h2
      change Polynomial.aeval (σ.symm : Module.End F V) gy
        ((asymm hf : Module.End F V) (Polynomial.aeval (σ.symm : Module.End F V) gx w)) = _
      rw [h1]
      change Polynomial.aeval (σ.symm : Module.End F V) gy
        (Polynomial.aeval (σ.symm : Module.End F V) gx ((asymm hf : Module.End F V) w)) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
      rw [← h2]; rfl
    calc
      f (Polynomial.aeval (σ.symm : Module.End F V) gx w) (Polynomial.aeval (σ : Module.End F V) gy v)
          = f (Polynomial.aeval (σ : Module.End F V) gy v)
              (σ (Polynomial.aeval (σ.symm : Module.End F V) gx w)) := (asymm_spec hf _ _).symm
      _ = f v (Polynomial.aeval (σ.symm : Module.End F V) gy
              (σ (Polynomial.aeval (σ.symm : Module.End F V) gx w))) := asymm_aeval_adj hf _ _ _
      _ = f v (Polynomial.aeval (σ.symm : Module.End F V) gx
              (σ (Polynomial.aeval (σ.symm : Module.End F V) gy w))) := by rw [hcomm]
      _ = f (Polynomial.aeval (σ : Module.End F V) gx v)
              (σ (Polynomial.aeval (σ.symm : Module.End F V) gy w)) := (asymm_aeval_adj hf _ _ _).symm
      _ = f (Polynomial.aeval (σ.symm : Module.End F V) gy w)
              (Polynomial.aeval (σ : Module.End F V) gx v) := asymm_spec hf _ _
  rw [hcross1, hcross2, add_comm]

/-! ## Module 3B: Quotient Ring Involution & Case B2 (Rank-2 Self-Reciprocal) -/

/-- Existence of a generating functional `ψ` on `R = F[X] / (p^e)` with `ψ(c * r) = ψ(X * r̄)`
and `c * c̄ = 1`, valid in every characteristic (including `char = 2` and `p = X + 1`). -/
lemma exists_good_functional {F : Type*} [Field F] {p : F[X]}
    (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hrec : recip p = p) {e : ℕ} (he : 0 < e) :
    let I : Ideal F[X] := Ideal.span {p ^ e}
    let R := F[X] ⧸ I
    let mk : F[X] →+* R := Ideal.Quotient.mk I
    ∃ (invR : R →ₐ[F] R) (c : R) (ψ : Module.Dual F R),
      (∀ r : R, invR (invR r) = r) ∧
      invR (mk Polynomial.X) * mk Polynomial.X = 1 ∧
      c * invR c = 1 ∧
      (∃ r₀ : R, ψ (mk (p ^ (e - 1)) * r₀) ≠ 0) ∧
      (∀ r : R, ψ (c * r) = ψ (mk Polynomial.X * invR r)) := by
  classical
  intro I R mk
  have hpe_mon : (p ^ e).Monic := hp_mon.pow e
  have hpe0 : (p ^ e).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero e hp0
  have hX_coprime : IsCoprime Polynomial.X (p ^ e) := by
    have hndvd : ¬ (Polynomial.X ∣ p ^ e) := by
      intro h
      have := Polynomial.X_dvd_iff.mp h
      exact hpe0 this
    exact (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hndvd
  obtain ⟨aX, bX, habX⟩ := hX_coprime
  let Xbar : R := mk Polynomial.X
  let Xinv : R := mk aX
  have hXinv_mul : Xinv * Xbar = 1 := by
    change mk aX * mk Polynomial.X = 1
    rw [← map_mul]
    have hdiff : aX * Polynomial.X - 1 = -(bX * p ^ e) := by
      linear_combination habX
    have hmem : aX * Polynomial.X - 1 ∈ I := by
      rw [hdiff]
      exact I.neg_mem (Ideal.mul_mem_left I bX (Ideal.subset_span rfl))
    have h0 : mk (aX * Polynomial.X - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hXbar_mul : Xbar * Xinv = 1 := by rw [mul_comm]; exact hXinv_mul
  -- Evaluate polynomials at Xinv in R
  have haeval_rev : ∀ g : F[X],
      mk g.reverse = Xbar ^ g.natDegree * Polynomial.aeval Xinv g := by
    intro g
    have hcancel : ∀ k : ℕ, Xbar ^ k * Xinv ^ k = 1 := fun k => by
      rw [← mul_pow, hXbar_mul, one_pow]
    have hpow : ∀ k ≤ g.natDegree, Xbar ^ g.natDegree * Xinv ^ k = Xbar ^ (g.natDegree - k) := by
      intro k hk
      have hsub : g.natDegree = (g.natDegree - k) + k := by omega
      conv_lhs => rw [hsub, pow_add, mul_assoc]
      rw [hcancel k, mul_one]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g.reverse]
    conv_rhs => arg 2; rw [Polynomial.as_sum_range_C_mul_X_pow g]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
    have hdeg_le : g.reverse.natDegree ≤ g.natDegree := Polynomial.reverse_natDegree_le g
    have hlhs_pad : ∑ i ∈ Finset.range (g.reverse.natDegree + 1),
        mk (Polynomial.C (g.reverse.coeff i)) * Xbar ^ i =
        ∑ i ∈ Finset.range (g.natDegree + 1),
        mk (Polynomial.C (g.reverse.coeff i)) * Xbar ^ i := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) fun i _ hi => ?_
      have hgt : g.reverse.natDegree < i := by rw [Finset.mem_range] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, map_zero, zero_mul]
    rw [hlhs_pad]
    refine Finset.sum_bij (fun i _ => g.natDegree - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨g.natDegree - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hi_le : i ≤ g.natDegree := by omega
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi_le]
      have hC : mk (Polynomial.C (g.coeff (g.natDegree - i))) =
          algebraMap F R (g.coeff (g.natDegree - i)) := rfl
      rw [hC]
      calc
        algebraMap F R (g.coeff (g.natDegree - i)) * Xbar ^ i
            = algebraMap F R (g.coeff (g.natDegree - i)) *
                (Xbar ^ g.natDegree * Xinv ^ (g.natDegree - i)) := by
                rw [hpow (g.natDegree - i) (by omega)]
                have : g.natDegree - (g.natDegree - i) = i := by omega
                rw [this]
        _ = Xbar ^ g.natDegree *
              (algebraMap F R (g.coeff (g.natDegree - i)) * Xinv ^ (g.natDegree - i)) := by ring
  have hpe_rev : Polynomial.aeval Xinv (p ^ e) = 0 := by
    have hrec_pe : recip (p ^ e) = p ^ e := by rw [recip_pow, hrec]
    have hrev_eq : (p ^ e).reverse = (p ^ e).coeff 0 • (p ^ e) := by
      have := congrArg (fun g => (p ^ e).coeff 0 • g) hrec_pe
      dsimp only [recip] at this
      rw [smul_smul, mul_inv_cancel₀ hpe0, one_smul] at this
      exact this
    have hmk_pe : mk (p ^ e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmk0 : mk (p ^ e).reverse = 0 := by
      rw [hrev_eq, ← Polynomial.C_mul', map_mul, hmk_pe, mul_zero]
    have h1 := haeval_rev (p ^ e)
    rw [hmk0] at h1
    have h2 := congrArg (fun z => Xinv ^ (p ^ e).natDegree * z) h1
    simp only [mul_zero, ← mul_assoc, ← mul_pow, hXinv_mul, one_pow, one_mul] at h2
    exact h2.symm
  -- Lift aeval Xinv to an F-algebra endomorphism invR : R →ₐ[F] R
  let invR : R →ₐ[F] R := Ideal.Quotient.liftₐ I (Polynomial.aeval Xinv) fun g hg => by
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨q, rfl⟩ := hg
    rw [map_mul, hpe_rev, zero_mul]
  have hinvR_mk : ∀ g : F[X], invR (mk g) = Polynomial.aeval Xinv g := fun g => rfl
  have hinvR_X : invR Xbar = Xinv := by
    change Polynomial.aeval Xinv Polynomial.X = Xinv
    simp
  have hinvR_Xinv : invR Xinv = Xbar := by
    have h1 : invR Xinv * Xinv = 1 := by
      calc
        invR Xinv * Xinv = invR Xinv * invR Xbar := by rw [hinvR_X]
        _ = invR (Xinv * Xbar) := (map_mul invR _ _).symm
        _ = invR 1 := by rw [hXinv_mul]
        _ = 1 := map_one invR
    calc
      invR Xinv = invR Xinv * (Xinv * Xbar) := by rw [hXinv_mul, mul_one]
      _ = (invR Xinv * Xinv) * Xbar := by rw [mul_assoc]
      _ = Xbar := by rw [h1, one_mul]
  have hinvR_invol : ∀ r : R, invR (invR r) = r := by
    intro r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ hg₁ hg₂ => simp [hg₁, hg₂]
    | monomial n a =>
      have hmk_m : mk (Polynomial.monomial n a) = algebraMap F R a * Xbar ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      rw [hmk_m]
      simp [hinvR_X, hinvR_Xinv]
  -- Helper: given a ≠ 0 in R, pick φ : Dual F R with φ a ≠ 0
  have exists_dual_ne : ∀ a : R, a ≠ 0 → ∃ φ : Module.Dual F R, φ a ≠ 0 := by
    intro a ha
    let b := Module.Basis.ofVectorSpace F R
    have hne : b.repr a ≠ 0 := fun h => ha (b.repr.injective (by simpa using h))
    obtain ⟨i, hi⟩ : ∃ i, b.repr a i ≠ 0 := by
      by_contra h; push Not at h; exact hne (by ext i; exact h i)
    exact ⟨b.coord i, hi⟩
  -- Check mk (p ^ (e - 1)) ≠ 0
  have hpe1_ne : mk (p ^ (e - 1)) ≠ 0 := by
    intro h0
    have hdvd : p ^ e ∣ p ^ (e - 1) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ hp_mon.ne_zero)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
    have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
    have hsub : e = (e - 1) + 1 := by omega
    have hlt : (e - 1) * p.natDegree < e * p.natDegree := by
      conv_rhs => rw [hsub, add_mul, one_mul]
      omega
    omega
  -- Case 1: ∃ r₀, mk (p^(e-1)) * r₀ + invR (mk (p^(e-1)) * r₀) ≠ 0
  by_cases hcase1 : ∃ r₀ : R, mk (p ^ (e - 1)) * r₀ + invR (mk (p ^ (e - 1)) * r₀) ≠ 0
  · obtain ⟨r₀, hr₀⟩ := hcase1
    obtain ⟨φ, hφ⟩ := exists_dual_ne _ hr₀
    let ψ : Module.Dual F R := φ + φ.comp invR.toLinearMap
    refine ⟨invR, Xinv, ψ, hinvR_invol, by rw [hinvR_X, hXinv_mul], by rw [hinvR_Xinv, hXinv_mul],
      ⟨r₀, by simpa [ψ] using hφ⟩, fun r => ?_⟩
    have hsym : ∀ z : R, ψ (invR z) = ψ z := fun z => by
      simp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hinvR_invol]
      ring
    rw [← hsym (Xinv * r), map_mul, hinvR_Xinv]
  push Not at hcase1
  -- Case 2: (2 : F) ≠ 0
  by_cases hchar2 : (2 : F) ≠ 0
  · have hne2 : mk (p ^ (e - 1)) - invR (mk (p ^ (e - 1))) ≠ 0 := by
      have hsum0 := hcase1 1
      rw [mul_one] at hsum0
      have hinv_eq : invR (mk (p ^ (e - 1))) = -mk (p ^ (e - 1)) :=
        eq_neg_of_add_eq_zero_right hsum0
      rw [hinv_eq, sub_neg_eq_add, ← two_smul F]
      intro h0
      exact hpe1_ne ((smul_eq_zero.mp h0).resolve_left hchar2)
    obtain ⟨φ, hφ⟩ := exists_dual_ne _ hne2
    let ψ : Module.Dual F R := φ - φ.comp invR.toLinearMap
    refine ⟨invR, -Xinv, ψ, hinvR_invol, by rw [hinvR_X, hXinv_mul],
      by rw [map_neg, hinvR_Xinv]; calc (-Xinv) * (-Xbar) = Xinv * Xbar := by ring
        _ = 1 := hXinv_mul,
      ⟨1, by simpa [ψ] using hφ⟩, fun r => ?_⟩
    have hskew : ∀ z : R, ψ (invR z) = -ψ z := fun z => by
      simp only [ψ, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hinvR_invol]
      ring
    have h1 : ψ (-Xinv * r) = -ψ (Xinv * r) := by
      have : (-Xinv) * r = -(Xinv * r) := by ring
      rw [this, map_neg]
    rw [h1, ← hskew (Xinv * r), map_mul, hinvR_Xinv]
  -- Case 3: char F = 2 (i.e. (2 : F) = 0)
  push Not at hchar2
  have htwoR : ∀ z : R, z + z = 0 := fun z => by
    rw [← two_smul F z, hchar2, zero_smul]
  have hnegR : ∀ z : R, -z = z := fun z =>
    (eq_neg_of_add_eq_zero_right (htwoR z)).symm
  -- Subcase 3a: ∃ r₀, a + Xbar * invR a ≠ 0
  by_cases hcase3a : ∃ r₀ : R,
      mk (p ^ (e - 1)) * r₀ + Xbar * invR (mk (p ^ (e - 1)) * r₀) ≠ 0
  · obtain ⟨r₀, hr₀⟩ := hcase3a
    obtain ⟨φ, hφ⟩ := exists_dual_ne _ hr₀
    let τ : R →ₗ[F] R :=
      { toFun := fun r => Xbar * invR r
        map_add' := fun a b => by simp [mul_add]
        map_smul' := fun s a => by simp [mul_smul_comm] }
    let ψ : Module.Dual F R := φ + φ.comp τ
    refine ⟨invR, 1, ψ, hinvR_invol, by rw [hinvR_X, hXinv_mul], by simp,
      ⟨r₀, by simpa [ψ, τ] using hφ⟩, fun r => ?_⟩
    change φ (1 * r) + φ (Xbar * invR (1 * r)) =
      φ (Xbar * invR r) + φ (Xbar * invR (Xbar * invR r))
    rw [one_mul, map_mul invR, hinvR_X, hinvR_invol, ← mul_assoc, hXbar_mul, one_mul, add_comm]
  -- Subcase 3b: p = X + 1 and char F = 2
  push Not at hcase3a
  have hp_eq : p = Polynomial.X + 1 := by
    have h1 := hcase1 1
    have h2 := hcase3a 1
    rw [mul_one] at h1 h2
    have hinv_eq : invR (mk (p ^ (e - 1))) = mk (p ^ (e - 1)) := by
      rw [eq_neg_of_add_eq_zero_right h1, hnegR]
    rw [hinv_eq] at h2
    have hmul0 : mk ((Polynomial.X + 1) * p ^ (e - 1)) = 0 := by
      rw [map_mul, map_add, map_one, add_mul, one_mul]
      simpa [add_comm] using h2
    have hdvd_e : p ^ e ∣ (Polynomial.X + 1) * p ^ (e - 1) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul0)
    have hpe_split : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    rw [hpe_split] at hdvd_e
    have hdvd_p : p ∣ Polynomial.X + 1 :=
      (mul_dvd_mul_iff_right (pow_ne_zero (e - 1) hp_mon.ne_zero)).mp hdvd_e
    have hX1_mon : (Polynomial.X + 1 : F[X]).Monic := Polynomial.monic_X_add_C 1
    have hdeg_le : p.natDegree ≤ (Polynomial.X + 1 : F[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_p hX1_mon.ne_zero
    have hdeg_X1 : (Polynomial.X + 1 : F[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hdeg_p : p.natDegree = 1 := by
      have := hp_irr.natDegree_pos; omega
    obtain ⟨q, hq⟩ := hdvd_p
    have hq_deg : q.natDegree = 0 := by
      have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hX1_mon.ne_zero hq
      have := Polynomial.natDegree_mul hp_mon.ne_zero hq_ne
      rw [← hq, hdeg_X1, hdeg_p] at this; omega
    have hq_lc : q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, hX1_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have hq0 : q.coeff 0 = 1 := by
        rw [← hq_deg]; exact hq_lc
      rw [hq0, map_one]
    rw [hq, hq1, mul_one]
  -- Now R = F[X] / ((X + 1)^e) in char 2!
  let y : R := Xbar + 1
  have hy_pow_e : y ^ e = 0 := by
    have h1 : y = mk p := by simp [y, hp_eq, Xbar]
    rw [h1, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hy_pow_e1_ne : y ^ (e - 1) ≠ 0 := by
    have h1 : y = mk p := by simp [y, hp_eq, Xbar]
    rw [h1, ← map_pow]
    exact hpe1_ne
  let t : R := Xbar + Xinv
  have ht_eq : t = Xinv * y ^ 2 := by
    have hy2 : y ^ 2 = Xbar ^ 2 + 1 := by
      have : y ^ 2 = Xbar ^ 2 + (Xbar + Xbar) + 1 := by simp [y]; ring
      rw [this, htwoR Xbar, add_zero]
    rw [hy2, mul_add, mul_one]
    calc
      Xbar + Xinv = (Xinv * Xbar) * Xbar + Xinv := by rw [hXinv_mul, one_mul]
      _ = Xinv * Xbar ^ 2 + Xinv := by ring
  have hinvR_t : invR t = t := by
    simp [t, hinvR_X, hinvR_Xinv, add_comm]
  let b : Fin e → R := fun i =>
    if i.val % 2 = 0 then t ^ (i.val / 2) else y * t ^ (i.val / 2)
  have hb_formula : ∀ i : Fin e, b i = Xinv ^ (i.val / 2) * y ^ i.val := by
    intro i
    dsimp only [b]
    split_ifs with hpar
    · rw [ht_eq, mul_pow, ← pow_mul]
      have : 2 * (i.val / 2) = i.val := by omega
      rw [this]
    · rw [ht_eq, mul_pow, ← pow_mul]
      have : 2 * (i.val / 2) + 1 = i.val := by omega
      calc
        y * (Xinv ^ (i.val / 2) * y ^ (2 * (i.val / 2)))
            = Xinv ^ (i.val / 2) * (y ^ (2 * (i.val / 2)) * y) := by ring
        _ = Xinv ^ (i.val / 2) * y ^ (2 * (i.val / 2) + 1) := by rw [pow_succ]
        _ = Xinv ^ (i.val / 2) * y ^ i.val := by rw [this]
  have hb_indep : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    by_contra hne
    push Not at hne
    have hex : ∃ m : ℕ, ∃ hm : m < e, g ⟨m, hm⟩ ≠ 0 := by
      obtain ⟨i, hi⟩ := hne; exact ⟨i.val, i.isLt, hi⟩
    let m := Nat.find hex
    obtain ⟨hm, hgm⟩ := Nat.find_spec hex
    have hzero_lt : ∀ i : Fin e, i.val < m → g i = 0 := fun i hi => by
      by_contra hgi
      exact Nat.find_min hex hi ⟨i.isLt, hgi⟩
    have hmul := congrArg (fun z => y ^ (e - 1 - m) * z) hsum
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [Finset.sum_eq_single ⟨m, hm⟩] at hmul
    · rw [mul_smul_comm, hb_formula ⟨m, hm⟩] at hmul
      have hexp : (e - 1 - m) + m = e - 1 := by omega
      have hterm : y ^ (e - 1 - m) * (Xinv ^ (m / 2) * y ^ m) = Xinv ^ (m / 2) * y ^ (e - 1) := by
        calc
          y ^ (e - 1 - m) * (Xinv ^ (m / 2) * y ^ m)
              = Xinv ^ (m / 2) * (y ^ (e - 1 - m) * y ^ m) := by ring
          _ = Xinv ^ (m / 2) * y ^ ((e - 1 - m) + m) := by rw [← pow_add]
          _ = Xinv ^ (m / 2) * y ^ (e - 1) := by rw [hexp]
      rw [hterm] at hmul
      have hmulX := congrArg (fun z => Xbar ^ (m / 2) * z) hmul
      rw [mul_zero, mul_smul_comm, ← mul_assoc, ← mul_pow, hXbar_mul, one_pow, one_mul] at hmulX
      have hye1 : y ^ (e - 1) = 0 := by
        have hinv := congrArg (fun z => (g ⟨m, hm⟩)⁻¹ • z) hmulX
        rw [smul_zero, smul_smul, inv_mul_cancel₀ hgm, one_smul] at hinv
        exact hinv
      exact hy_pow_e1_ne hye1
    · intro i _ hne_i
      by_cases hlt : i.val < m
      · rw [hzero_lt i hlt, zero_smul, mul_zero]
      · have hgt : m < i.val := by
          have : i.val ≠ m := fun heq => hne_i (Fin.ext heq)
          omega
        rw [mul_smul_comm, hb_formula i]
        have hge : e ≤ (e - 1 - m) + i.val := by omega
        have hpow0 : y ^ (e - 1 - m) * y ^ i.val = 0 := by
          rw [← pow_add, show (e - 1 - m) + i.val = e + ((e - 1 - m) + i.val - e) by omega,
            pow_add, hy_pow_e, zero_mul]
        have : y ^ (e - 1 - m) * (Xinv ^ (i.val / 2) * y ^ i.val) = 0 := by
          calc
            y ^ (e - 1 - m) * (Xinv ^ (i.val / 2) * y ^ i.val)
                = Xinv ^ (i.val / 2) * (y ^ (e - 1 - m) * y ^ i.val) := by ring
            _ = 0 := by rw [hpow0, mul_zero]
        rw [this, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Show R is spanned by {y^0, ..., y^(e-1)}, hence finrank F R ≤ e and b is a basis of R
  let ypow : Fin e → R := fun i => y ^ i.val
  have hyspan : Submodule.span F (Set.range ypow) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hy_all : ∀ k : ℕ, y ^ k ∈ Submodule.span F (Set.range ypow) := fun k => by
      by_cases hk : k < e
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · have h0 : y ^ k = 0 := by
          rw [show k = e + (k - e) by omega, pow_add, hy_pow_e, zero_mul]
        rw [h0]; exact Submodule.zero_mem _
    have hmul_y : ∀ z ∈ Submodule.span F (Set.range ypow), y * z ∈ Submodule.span F (Set.range ypow) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        dsimp only [ypow]
        rw [← pow_succ']
        exact hy_all (i.val + 1)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a₁ a₂ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    have hXbar_eq : Xbar = y + 1 := by
      simp only [y, add_assoc, htwoR 1, add_zero]
    have hXpow : ∀ n : ℕ, Xbar ^ n ∈ Submodule.span F (Set.range ypow) := by
      intro n
      induction n with
      | zero => simpa using hy_all 0
      | succ n ihn =>
        have hstep : Xbar ^ (n + 1) = y * Xbar ^ n + Xbar ^ n := by
          rw [pow_succ', hXbar_eq, add_mul, one_mul]
        rw [hstep]
        exact Submodule.add_mem _ (hmul_y _ ihn) ihn
    clear ‹_ ∈ ⊤›
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : mk (Polynomial.C a) * Xbar ^ n = a • Xbar ^ n :=
        (Algebra.smul_def a (Xbar ^ n)).symm
      rw [show mk Polynomial.X = Xbar from rfl, hC]
      exact Submodule.smul_mem _ a (hXpow n)
  have : FiniteDimensional F R := Module.Finite.of_fg_top (by
    rw [← hyspan]; exact Submodule.fg_span (Set.finite_range ypow))
  have hfin_le : Module.finrank F R ≤ e := by
    have h1 : Module.finrank F (Submodule.span F (Set.range ypow)) ≤ (Set.range ypow).toFinset.card := by
      simpa [Set.coe_toFinset] using finrank_span_le_card (R := F) (s := Set.range ypow)
    rw [hyspan, finrank_top, Set.toFinset_range] at h1
    exact le_trans h1 (by simpa using Finset.card_image_le (s := Finset.univ) (f := ypow))
  have hb_span : Submodule.span F (Set.range b) = ⊤ := by
    have hfin_b : Module.finrank F (Submodule.span F (Set.range b)) = e := by
      simpa using finrank_span_eq_card hb_indep
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  let bBasis : Module.Basis (Fin e) F R := Module.Basis.mk hb_indep (le_of_eq hb_span.symm)
  let last : Fin e := ⟨e - 1, by omega⟩
  let ψ : Module.Dual F R := bBasis.coord last
  have hψ_b : ∀ i : Fin e, ψ (b i) = if i = last then 1 else 0 := fun i => by
    have hbi : b i = bBasis i := by simp [bBasis]
    rw [hbi]
    change bBasis.repr (bBasis i) last = _
    rw [bBasis.repr_self, Finsupp.single_apply]
  have hlast_mem : ∃ r₀ : R, ψ (mk (p ^ (e - 1)) * r₀) ≠ 0 := by
    refine ⟨Xinv ^ ((e - 1) / 2), ?_⟩
    have hmkp : mk (p ^ (e - 1)) = y ^ (e - 1) := by
      rw [map_pow]; congr 1; simp [y, hp_eq, Xbar]
    rw [hmkp, mul_comm, ← hb_formula last, hψ_b last, if_pos rfl]
    exact one_ne_zero
  by_cases heven : e % 2 = 0
  · -- Even e: c = Xinv, ψ(invR r) = ψ r
    have hsym_b : ∀ i : Fin e, ψ (invR (b i)) = ψ (b i) := by
      intro i
      by_cases hpar : i.val % 2 = 0
      · have hbi : b i = t ^ (i.val / 2) := by simp [b, hpar]
        rw [hbi, map_pow, hinvR_t]
      · have hbi : b i = y * t ^ (i.val / 2) := by simp [b, hpar]
        have hinv_y : invR y = y + t := by
          simp only [y, t, map_add, map_one, hinvR_X]
          have : Xbar + 1 + (Xbar + Xinv) = (Xbar + Xbar) + (Xinv + 1) := by ring
          rw [this, htwoR Xbar, zero_add]
        rw [hbi, map_mul, map_pow, hinvR_t, hinv_y, add_mul, map_add]
        have ht_pow : t * t ^ (i.val / 2) = t ^ (i.val / 2 + 1) := by rw [pow_succ']
        rw [ht_pow]
        have hzero_t : ψ (t ^ (i.val / 2 + 1)) = 0 := by
          by_cases hlt : i.val + 1 < e
          · have heq : t ^ (i.val / 2 + 1) = b ⟨i.val + 1, hlt⟩ := by
              have hp2 : (i.val + 1) % 2 = 0 := by omega
              have hd2 : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
              simp [b, hp2, hd2]
            rw [heq, hψ_b]
            have hne : (⟨i.val + 1, hlt⟩ : Fin e) ≠ last := by
              intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
            rw [if_neg hne]
          · have hzero : t ^ (i.val / 2 + 1) = 0 := by
              rw [ht_eq, mul_pow, ← pow_mul]
              have hexp : 2 * (i.val / 2 + 1) = e := by omega
              rw [hexp, hy_pow_e, mul_zero]
            rw [hzero, map_zero]
        rw [hzero_t, add_zero]
    have hsym : ∀ r : R, ψ (invR r) = ψ r := by
      intro r
      rw [← bBasis.sum_repr r]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hbi : bBasis i = b i := by simp [bBasis]
      rw [hbi]
      exact hsym_b i
    refine ⟨invR, Xinv, ψ, hinvR_invol, by rw [hinvR_X, hXinv_mul], by rw [hinvR_Xinv, hXinv_mul],
      hlast_mem, fun r => ?_⟩
    rw [← hsym (Xinv * r), map_mul, hinvR_Xinv]
  · -- Odd e: c = 1, ψ(Xbar * invR r) = ψ r
    have hodd : e % 2 = 1 := by omega
    have hsym_b : ∀ i : Fin e, ψ (Xbar * invR (b i)) = ψ (b i) := by
      intro i
      by_cases hpar : i.val % 2 = 0
      · have hbi : b i = t ^ (i.val / 2) := by simp [b, hpar]
        have hXbar_eq : Xbar = 1 + y := by
          simp only [y]; calc Xbar = Xbar + (1 + 1) := by rw [htwoR 1, add_zero]
            _ = 1 + (Xbar + 1) := by ring
        rw [hbi, map_pow, hinvR_t, hXbar_eq, add_mul, one_mul, map_add]
        have hzero_yt : ψ (y * t ^ (i.val / 2)) = 0 := by
          by_cases hlt : i.val + 1 < e
          · have heq : y * t ^ (i.val / 2) = b ⟨i.val + 1, hlt⟩ := by
              have hp2 : (i.val + 1) % 2 ≠ 0 := by omega
              have hd2 : (i.val + 1) / 2 = i.val / 2 := by omega
              simp [b, hp2, hd2]
            rw [heq, hψ_b]
            have hne : (⟨i.val + 1, hlt⟩ : Fin e) ≠ last := by
              intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
            rw [if_neg hne]
          · have hzero : y * t ^ (i.val / 2) = 0 := by
              rw [ht_eq, mul_pow, ← pow_mul]
              have hexp : 2 * (i.val / 2) + 1 = e := by omega
              calc
                y * (Xinv ^ (i.val / 2) * y ^ (2 * (i.val / 2)))
                    = Xinv ^ (i.val / 2) * (y ^ (2 * (i.val / 2)) * y) := by ring
                _ = Xinv ^ (i.val / 2) * y ^ (2 * (i.val / 2) + 1) := by rw [pow_succ]
                _ = Xinv ^ (i.val / 2) * y ^ e := by rw [hexp]
                _ = 0 := by rw [hy_pow_e, mul_zero]
            rw [hzero, map_zero]
        rw [hzero_yt, add_zero]
      · have hbi : b i = y * t ^ (i.val / 2) := by simp [b, hpar]
        rw [hbi, map_mul invR, map_pow invR, hinvR_t, ← mul_assoc]
        have hXy : Xbar * invR y = y := by
          simp only [y, map_add, map_one, hinvR_X, mul_add, hXbar_mul, mul_one, add_comm]
        rw [hXy]
    have hsym : ∀ r : R, ψ (Xbar * invR r) = ψ r := by
      intro r
      rw [← bBasis.sum_repr r, map_sum invR, Finset.mul_sum, map_sum ψ, map_sum ψ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul invR, mul_smul_comm, map_smul ψ, map_smul ψ]
      congr 1
      have hbi : bBasis i = b i := by simp [bBasis]
      rw [hbi]
      exact hsym_b i
    refine ⟨invR, 1, ψ, hinvR_invol, by rw [hinvR_X, hXinv_mul], by simp,
      hlast_mem, fun r => ?_⟩
    rw [one_mul]
    exact (hsym r).symm

/-- Factor out the largest power of an irreducible polynomial `p` dividing `g` when `¬ (p^e ∣ g)`. -/
lemma exists_pow_mul_coprime {F : Type*} [Field F] {p g : F[X]} (hp : Irreducible p)
    {e : ℕ} (hndvd : ¬ (p ^ e ∣ g)) :
    ∃ k < e, ∃ s : F[X], g = p ^ k * s ∧ IsCoprime s (p ^ e) := by
  induction e generalizing g with
  | zero => simp at hndvd
  | succ e ih =>
    by_cases hpg : p ∣ g
    · obtain ⟨g', rfl⟩ := hpg
      have hndvd' : ¬ (p ^ e ∣ g') := by
        intro h
        apply hndvd
        rw [pow_succ']
        exact mul_dvd_mul_left p h
      obtain ⟨k, hk, s, hs, hcop⟩ := ih hndvd'
      refine ⟨k + 1, by omega, s, ?_, ?_⟩
      · rw [hs, pow_succ', mul_assoc]
      · have hcop_p : IsCoprime s p := by
          by_contra h
          have hdvd : p ∣ s := by
            rcases (hp.coprime_iff_not_dvd).not.mp (fun hc => h hc.symm) |> not_not.mp with hd
            exact hd
          have h1 : p ∣ p ^ e := dvd_pow_self p (by omega)
          exact hp.not_isUnit (hcop.isUnit_of_dvd' hdvd h1)
        exact hcop_p.pow_right
    · refine ⟨0, by omega, g, by simp, ?_⟩
      have hcop_p : IsCoprime g p := (hp.coprime_iff_not_dvd.mpr hpg).symm
      exact hcop_p.pow_right

/-- Case B2 direct solution: `V = S ⊕ T` where `S = F[σ]v`, `T = F[σ]w` both have annihilator `(p^e)`
with `p = recip p` irreducible, and `f (p^(e-1)(σ) v) w ≠ 0`. -/
lemma good_of_rank2_self {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hrec : recip p = p) {e : ℕ} (he : 0 < e)
    {S T : Submodule F V} (hST : IsCompl S T)
    (v w : V)
    (hSgen : ∀ s ∈ S, ∃ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = s)
    (hTgen : ∀ t ∈ T, ∃ h : F[X], Polynomial.aeval (asymm hf : Module.End F V) h w = t)
    (hSmem : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v ∈ S)
    (hTmem : ∀ h : F[X], Polynomial.aeval (asymm hf : Module.End F V) h w ∈ T)
    (hannS : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g v = 0 ↔ p ^ e ∣ g)
    (hannT : ∀ g : F[X], Polynomial.aeval (asymm hf : Module.End F V) g w = 0 ↔ p ^ e ∣ g)
    (hpair : f (Polynomial.aeval (asymm hf : Module.End F V) (p ^ (e - 1)) v) w ≠ 0) :
    Good f := by
  classical
  let σ := asymm hf
  let I : Ideal F[X] := Ideal.span {p ^ e}
  let R := F[X] ⧸ I
  let mk : F[X] →+* R := Ideal.Quotient.mk I
  obtain ⟨invR, c, ψ, hinv_invol, hinv_X, hc_unit, ⟨r₀, hψ_ne⟩, hψ_sym⟩ :=
    exists_good_functional hp_irr hp_mon hp0 hrec he
  -- p^e(σ) vanishes on all of V = S ⊔ T
  have hpe_vanish : Polynomial.aeval (σ : Module.End F V) (p ^ e) = 0 := by
    ext x
    have hx : x ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨s, hs, t, ht, rfl⟩
    obtain ⟨gs, rfl⟩ := hSgen s hs
    obtain ⟨gt, rfl⟩ := hTgen t ht
    simp only [map_add, LinearMap.zero_apply]
    have h1 : Polynomial.aeval (σ : Module.End F V) (p ^ e)
        (Polynomial.aeval (σ : Module.End F V) gs v) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        (hannS (p ^ e)).mpr dvd_rfl, map_zero]
    have h2 : Polynomial.aeval (σ : Module.End F V) (p ^ e)
        (Polynomial.aeval (σ : Module.End F V) gt w) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        (hannT (p ^ e)).mpr dvd_rfl, map_zero]
    rw [h1, h2, add_zero]
  let act : R →ₐ[F] Module.End F V := Ideal.Quotient.liftₐ I (Polynomial.aeval (σ : Module.End F V))
    fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      obtain ⟨q, rfl⟩ := hg
      rw [map_mul, hpe_vanish, zero_mul]
  have hact_mk : ∀ g : F[X], act (mk g) = Polynomial.aeval (σ : Module.End F V) g := fun _ => rfl
  have hact_X : act (mk Polynomial.X) = (σ : Module.End F V) := by
    rw [hact_mk, Polynomial.aeval_X]
  have hact_invX : act (invR (mk Polynomial.X)) = (σ.symm : Module.End F V) := by
    have h1 : act (invR (mk Polynomial.X)) * (σ : Module.End F V) = 1 := by
      rw [← hact_X, ← map_mul, hinv_X, map_one]
    ext x
    have := LinearMap.congr_fun h1 (σ.symm x)
    simpa [Module.End.mul_apply] using this
  have hact_inv : ∀ g : F[X], act (invR (mk g)) = Polynomial.aeval (σ.symm : Module.End F V) g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, hact_invX]
      have hC : mk (Polynomial.C a) = algebraMap F R a := rfl
      rw [hC, AlgHom.commutes, AlgHom.commutes]
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
  have hact_adj : ∀ (r : R) (x y : V), f (act r x) y = f x (act (invR r) y) := by
    intro r x y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hact_mk, hact_inv]
    exact asymm_aeval_adj hf g x y
  -- Linear equivalences φS : R ≃ₗ[F] S and φT : R ≃ₗ[F] T
  let φS_lin : R →ₗ[F] S :=
    { toFun := fun r => ⟨act r v, by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact hSmem g⟩
      map_add' := fun r₁ r₂ => by ext; simp
      map_smul' := fun a r => by ext; simp }
  have hφS_bij : Function.Bijective φS_lin := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h0 : Polynomial.aeval (σ : Module.End F V) g v = 0 := congrArg Subtype.val hr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hannS g).mp h0))
    · intro ⟨s, hs⟩
      obtain ⟨g, hg⟩ := hSgen s hs
      exact ⟨mk g, Subtype.ext hg⟩
  let φS : R ≃ₗ[F] S := LinearEquiv.ofBijective φS_lin hφS_bij
  have : FiniteDimensional F R := Module.Finite.equiv φS.symm
  -- Φ : R →ₗ[F] Dual F R given by (Φ u) r = f v (act (u * r) w)
  let Φ : R →ₗ[F] Module.Dual F R :=
    { toFun := fun u =>
        { toFun := fun r => f v (act (u * r) w)
          map_add' := fun r₁ r₂ => by
            rw [mul_add, map_add act, LinearMap.add_apply, map_add (f v)]
          map_smul' := fun a r => by
            rw [mul_smul_comm, map_smul act, LinearMap.smul_apply, map_smul (f v), RingHom.id_apply] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun r => by
        change f v (act ((u₁ + u₂) * r) w) = f v (act (u₁ * r) w) + f v (act (u₂ * r) w)
        rw [add_mul, map_add act, LinearMap.add_apply, map_add (f v)]
      map_smul' := fun a u => LinearMap.ext fun r => by
        change f v (act ((a • u) * r) w) = a • f v (act (u * r) w)
        rw [smul_mul_assoc, map_smul act, LinearMap.smul_apply, map_smul (f v)] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hndvd : ¬ (p ^ e ∣ g) := fun h =>
      hu0 (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
    obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
    obtain ⟨a, b, hab⟩ := hcop
    have ha_s : mk a * mk s = 1 := by
      rw [← map_mul]
      have hdiff : a * s - 1 = -(b * p ^ e) := by linear_combination hab
      have h0 : mk (a * s - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [hdiff]; exact I.neg_mem (Ideal.mul_mem_left I b (Ideal.subset_span rfl)))
      rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
    have hu_mul : mk (p ^ k * s) * mk (a * p ^ (e - 1 - k)) = mk (p ^ (e - 1)) := by
      calc
        mk (p ^ k * s) * mk (a * p ^ (e - 1 - k))
            = (mk a * mk s) * (mk (p ^ k) * mk (p ^ (e - 1 - k))) := by
              simp only [map_mul]; ring
        _ = mk (p ^ k * p ^ (e - 1 - k)) := by rw [ha_s, one_mul, map_mul]
        _ = mk (p ^ (e - 1)) := by rw [← pow_add, show k + (e - 1 - k) = e - 1 by omega]
    -- Also invR (mk (p^(e-1))) = c₀ * mk (p^(e-1)) for a unit c₀
    have hpe1_0 : (p ^ (e - 1)).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hp0
    have hinv_pe1 : ∃ r' : R, invR (mk (p ^ (e - 1))) = mk (p ^ (e - 1)) * r' := by
      have hrec1 : recip (p ^ (e - 1)) = p ^ (e - 1) := by rw [recip_pow, hrec]
      have hrev_eq : (p ^ (e - 1)).reverse = (p ^ (e - 1)).coeff 0 • (p ^ (e - 1)) := by
        have := congrArg (fun q => (p ^ (e - 1)).coeff 0 • q) hrec1
        dsimp only [recip] at this
        rw [smul_smul, mul_inv_cancel₀ hpe1_0, one_smul] at this
        exact this
      have haev := aeval_reverse σ (p ^ (e - 1))
      have hact_rev : act (mk (p ^ (e - 1)).reverse) =
          act (mk Polynomial.X ^ (p ^ (e - 1)).natDegree * invR (mk (p ^ (e - 1)))) := by
        rw [hact_mk, haev, map_mul act, map_pow act, hact_X, hact_inv]
      refine ⟨(p ^ (e - 1)).coeff 0 • (invR (mk Polynomial.X) ^ (p ^ (e - 1)).natDegree), ?_⟩
      -- Show mk (p^(e-1)) * r' = invR (mk (p^(e-1))) using act on v? Even simpler: directly in R!
      have hX_inv_pow : invR (mk Polynomial.X) ^ (p ^ (e - 1)).natDegree *
          mk Polynomial.X ^ (p ^ (e - 1)).natDegree = 1 := by
        rw [← mul_pow, hinv_X, one_pow]
      have hmk_rev : mk (p ^ (e - 1)).reverse =
          mk Polynomial.X ^ (p ^ (e - 1)).natDegree * invR (mk (p ^ (e - 1))) := by
        -- Use φS injectivity on v!
        apply φS.injective
        apply Subtype.ext
        change act (mk (p ^ (e - 1)).reverse) v =
          act (mk Polynomial.X ^ (p ^ (e - 1)).natDegree * invR (mk (p ^ (e - 1)))) v
        rw [hact_rev]
      have h1 : mk (p ^ (e - 1)).reverse = (p ^ (e - 1)).coeff 0 • mk (p ^ (e - 1)) := by
        have hC : mk (Polynomial.C ((p ^ (e - 1)).coeff 0)) = algebraMap F R ((p ^ (e - 1)).coeff 0) := rfl
        rw [hrev_eq, ← Polynomial.C_mul', map_mul, hC, ← Algebra.smul_def]
      rw [h1] at hmk_rev
      have h2 := congrArg (fun z => invR (mk Polynomial.X) ^ (p ^ (e - 1)).natDegree * z) hmk_rev
      rw [← mul_assoc, hX_inv_pow, one_mul] at h2
      rw [← h2, mul_smul_comm, mul_comm, mul_smul_comm]
    obtain ⟨r', hr'⟩ := hinv_pe1
    have h0' : f v (act (mk (p ^ k * s) * (mk (a * p ^ (e - 1 - k)) * r')) w) = 0 := by
      have := LinearMap.congr_fun hu (mk (a * p ^ (e - 1 - k)) * r')
      simpa [Φ] using this
    rw [← mul_assoc, hu_mul, ← hr', ← hact_adj, hact_mk] at h0'
    exact hpair h0'
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).mp hΦ_inj
  obtain ⟨u, hu⟩ := hΦ_surj ψ
  have hu_spec : ∀ r : R, f v (act (u * r) w) = ψ r := fun r =>
    LinearMap.congr_fun hu r
  -- Show u is a unit in R
  have hu_unit : ∃ uinv : R, u * uinv = 1 := by
    obtain ⟨gu, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hndvd : ¬ (p ∣ gu) := by
      intro hdvd
      obtain ⟨q, rfl⟩ := hdvd
      have hmul0 : mk (p * q) * mk (p ^ (e - 1)) = 0 := by
        rw [← map_mul]
        have heq : p * q * p ^ (e - 1) = p ^ e * q := by
          have : p * p ^ (e - 1) = p ^ e := by
            conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
          rw [← this]; ring
        rw [heq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right q I (Ideal.subset_span rfl))
      have h0 : ψ (mk (p ^ (e - 1)) * r₀) = 0 := by
        rw [← hu_spec, ← mul_assoc, hmul0, zero_mul, map_zero, LinearMap.zero_apply, map_zero]
      exact hψ_ne h0
    have hcop : IsCoprime gu (p ^ e) := ((hp_irr.coprime_iff_not_dvd).mpr hndvd).symm.pow_right
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨mk a, ?_⟩
    rw [← map_mul, mul_comm gu a]
    have hdiff : a * gu - 1 = -(b * p ^ e) := by linear_combination hab
    have h0 : mk (a * gu - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [hdiff]; exact I.neg_mem (Ideal.mul_mem_left I b (Ideal.subset_span rfl)))
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨uinv, huinv⟩ := hu_unit
  let w' : V := act u w
  have hw'_mem : ∀ r : R, act r w' ∈ T := fun r => by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (r * u)
    have : act r w' = act (r * u) w := by simp [w', map_mul, Module.End.mul_apply]
    rw [this, ← hg, hact_mk]
    exact hTmem g
  let φT_lin : R →ₗ[F] T :=
    { toFun := fun r => ⟨act r w', hw'_mem r⟩
      map_add' := fun r₁ r₂ => by ext; simp
      map_smul' := fun a r => by ext; simp }
  have hφT_bij : Function.Bijective φT_lin := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      have h0 : act (r * u) w = 0 := by
        have := congrArg Subtype.val hr
        simpa [φT_lin, w', map_mul, Module.End.mul_apply] using this
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (r * u)
      rw [← hg, hact_mk] at h0
      have hru0 : r * u = 0 := by
        rw [← hg]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hannT g).mp h0))
      calc r = r * (u * uinv) := by rw [huinv, mul_one]
        _ = (r * u) * uinv := by rw [mul_assoc]
        _ = 0 := by rw [hru0, zero_mul]
    · intro ⟨t, ht⟩
      obtain ⟨g, hg⟩ := hTgen t ht
      refine ⟨mk g * uinv, Subtype.ext ?_⟩
      change act (mk g * uinv) (act u w) = t
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_comm uinv u, huinv, mul_one, hact_mk, hg]
  let φT : R ≃ₗ[F] T := LinearEquiv.ofBijective φT_lin hφT_bij
  -- Now construct e : V ≃ₗ[F] V via R × R ≃ₗ[F] S × T ≃ₗ[F] V
  let invS : R ≃ₗ[F] R :=
    { toFun := invR
      invFun := invR
      map_add' := map_add invR
      map_smul' := fun a r => map_smul invR a r
      left_inv := hinv_invol
      right_inv := hinv_invol }
  let invT : R ≃ₗ[F] R :=
    { toFun := fun r => c * invR r
      invFun := fun r => c * invR r
      map_add' := fun a b => by simp [mul_add]
      map_smul' := fun a r => by simp [mul_smul_comm]
      left_inv := fun r => by
        dsimp only; rw [map_mul invR, hinv_invol, ← mul_assoc, hc_unit, one_mul]
      right_inv := fun r => by
        dsimp only; rw [map_mul invR, hinv_invol, ← mul_assoc, hc_unit, one_mul] }
  let ΦV : (R × R) ≃ₗ[F] V := (φS.prodCongr φT).trans (Submodule.prodEquivOfIsCompl S T hST)
  have hΦV_apply : ∀ p : R × R, ΦV p = act p.1 v + act p.2 w' := fun _ => rfl
  let eProd : (R × R) ≃ₗ[F] (R × R) := invS.prodCongr invT
  refine ⟨ΦV.symm.trans (eProd.trans ΦV), fun x y => ?_⟩
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := ΦV.surjective x
  obtain ⟨⟨s₁, s₂⟩, rfl⟩ := ΦV.surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [eProd, LinearEquiv.prodCongr_apply, invS, invT, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, hΦV_apply, map_add, LinearMap.add_apply]
  have hSS : f (act (invR r₁) v) (act (invR s₁) v) = f (act s₁ v) (act r₁ v) := by
    rw [hact_adj, hinv_invol, ← Module.End.mul_apply, ← map_mul, mul_comm r₁ (invR s₁),
      map_mul, Module.End.mul_apply, ← hact_adj]
  have hTT : f (act (c * invR r₂) w') (act (c * invR s₂) w') = f (act s₂ w') (act r₂ w') := by
    rw [hact_adj, map_mul, hinv_invol, ← Module.End.mul_apply, ← map_mul]
    have hmul : invR c * r₂ * (c * invR s₂) = invR s₂ * r₂ := by
      calc
        invR c * r₂ * (c * invR s₂) = (c * invR c) * (invR s₂ * r₂) := by ring
        _ = invR s₂ * r₂ := by rw [hc_unit, one_mul]
    rw [hmul, map_mul, Module.End.mul_apply, ← hact_adj]
  have hST_cross : f (act (invR r₁) v) (act (c * invR s₂) w') = f (act s₂ w') (act r₁ v) := by
    have hψ_w' : ∀ r : R, f v (act r w') = ψ r := fun r => by
      change f v (act r (act u w)) = ψ r
      rw [← Module.End.mul_apply, ← map_mul, mul_comm r u]
      exact hu_spec r
    calc
      f (act (invR r₁) v) (act (c * invR s₂) w')
          = f v (act (r₁ * (c * invR s₂)) w') := by
            rw [hact_adj, hinv_invol, ← Module.End.mul_apply, ← map_mul]
      _ = ψ (c * (r₁ * invR s₂)) := by rw [hψ_w']; congr 1; ring
      _ = ψ (mk Polynomial.X * invR (r₁ * invR s₂)) := hψ_sym _
      _ = ψ (invR r₁ * (mk Polynomial.X * s₂)) := by
            rw [map_mul invR, hinv_invol]; congr 1; ring
      _ = f v (act (invR r₁ * (mk Polynomial.X * s₂)) w') := (hψ_w' _).symm
      _ = f (act r₁ v) (act (mk Polynomial.X) (act s₂ w')) := by
            rw [map_mul, Module.End.mul_apply, ← hact_adj, map_mul, Module.End.mul_apply]
      _ = f (act s₂ w') (act r₁ v) := by rw [hact_X]; exact asymm_spec hf _ _
  have hTS_cross : f (act (c * invR r₂) w') (act (invR s₁) v) = f (act s₁ v) (act r₂ w') := by
    have hψ_w' : ∀ r : R, f v (act r w') = ψ r := fun r => by
      change f v (act r (act u w)) = ψ r
      rw [← Module.End.mul_apply, ← map_mul, mul_comm r u]
      exact hu_spec r
    have hsym2 : ψ (mk Polynomial.X * (c * (s₁ * invR r₂))) = ψ (invR s₁ * r₂) := by
      have h1 := hψ_sym (invR c * (invR s₁ * r₂))
      have hlhs : c * (invR c * (invR s₁ * r₂)) = invR s₁ * r₂ := by
        rw [← mul_assoc, hc_unit, one_mul]
      have hrhs : mk Polynomial.X * invR (invR c * (invR s₁ * r₂)) =
          mk Polynomial.X * (c * (s₁ * invR r₂)) := by
        rw [map_mul, map_mul, hinv_invol, hinv_invol]
      rw [hlhs, hrhs] at h1
      exact h1.symm
    calc
      f (act (c * invR r₂) w') (act (invR s₁) v)
          = f (act (invR s₁) v) (act (mk Polynomial.X) (act (c * invR r₂) w')) := by
            rw [hact_X]; exact (asymm_spec hf _ _).symm
      _ = f v (act (s₁ * (mk Polynomial.X * (c * invR r₂))) w') := by
            rw [hact_adj, hinv_invol, ← Module.End.mul_apply, ← map_mul act, ← Module.End.mul_apply, ← map_mul act, mul_assoc]
      _ = ψ (mk Polynomial.X * (c * (s₁ * invR r₂))) := by rw [hψ_w']; congr 1; ring
      _ = ψ (invR s₁ * r₂) := hsym2
      _ = f v (act (invR s₁ * r₂) w') := (hψ_w' _).symm
      _ = f (act s₁ v) (act r₂ w') := by rw [map_mul, Module.End.mul_apply, ← hact_adj]
  rw [hSS, hTT, hST_cross, hTS_cross]
  ring

/-! ## Module 3C: Main Nondegenerate Theorem -/

lemma aeval_recip_eq_zero_iff {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (e : V ≃ₗ[F] V) {g : F[X]} (h0 : g.coeff 0 ≠ 0) (x : V) :
    Polynomial.aeval (e : Module.End F V) (recip g) x = 0 ↔
      Polynomial.aeval (e.symm : Module.End F V) g x = 0 := by
  have h1 : Polynomial.aeval (e : Module.End F V) (recip g) x =
      (g.coeff 0)⁻¹ • (((e : Module.End F V) ^ g.natDegree)
        (Polynomial.aeval (e.symm : Module.End F V) g x)) := by
    rw [recip, ← Polynomial.C_mul', map_mul, Polynomial.aeval_C, aeval_reverse]
    simp [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one]
  rw [h1, smul_eq_zero]
  have hinv0 : (g.coeff 0)⁻¹ ≠ 0 := inv_ne_zero h0
  have hinj : ∀ k : ℕ, Function.Injective ((e : Module.End F V) ^ k) := by
    intro k
    induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      rw [pow_succ']
      exact e.injective.comp ih
  constructor
  · intro h
    have h2 : ((e : Module.End F V) ^ g.natDegree)
        (Polynomial.aeval (e.symm : Module.End F V) g x) = 0 := h.resolve_left hinv0
    exact hinj g.natDegree (by simpa using h2)
  · intro h
    right; simp [h]

/-- If `g(σ) x = 0`, then `f x ((recip g)(σ) y) = 0`. -/
lemma bilin_orth_recip {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f)
    {g : F[X]} (_hg0 : g.coeff 0 ≠ 0) {x : V}
    (hx : Polynomial.aeval (asymm hf : Module.End F V) g x = 0) (y : V) :
    f x (Polynomial.aeval (asymm hf : Module.End F V) (recip g) y) = 0 := by
  let σ := asymm hf
  have h1 : Polynomial.aeval (σ : Module.End F V) (recip g) y =
      (g.coeff 0)⁻¹ • (Polynomial.aeval (σ.symm : Module.End F V) g
        (((σ : Module.End F V) ^ g.natDegree) y)) := by
    rw [recip, ← Polynomial.C_mul', map_mul, Polynomial.aeval_C, aeval_reverse]
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
    congr 1
    have hc := asymm_aeval_comm hf (Polynomial.X ^ g.natDegree) g y
    simpa [Polynomial.aeval_X_pow] using hc
  rw [h1, map_smul, smul_eq_mul, ← asymm_aeval_adj hf, hx, map_zero, LinearMap.zero_apply, mul_zero]

lemma exists_max_pow_dvd {F : Type*} [Field F] {p μ : F[X]}
    (hp : Irreducible p) (hμ0 : μ ≠ 0) (hdvd : p ∣ μ) :
    ∃ e : ℕ, 0 < e ∧ p ^ e ∣ μ ∧ ¬ (p ^ (e + 1) ∣ μ) := by
  classical
  have hex : ∃ k : ℕ, ¬ (p ^ (k + 1) ∣ μ) := by
    refine ⟨μ.natDegree, fun h => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd h hμ0
    rw [Polynomial.natDegree_pow] at hle
    have hp_pos : 0 < p.natDegree := hp.natDegree_pos
    have : μ.natDegree + 1 ≤ (μ.natDegree + 1) * p.natDegree :=
      Nat.le_mul_of_pos_right _ hp_pos
    omega
  let e := Nat.find hex
  have hnot : ¬ (p ^ (e + 1) ∣ μ) := Nat.find_spec hex
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, zero_add, pow_one] at hnot
    exact hnot hdvd
  have he_dvd : p ^ e ∣ μ := by
    have hlt : e - 1 < e := by omega
    have hspec := Nat.find_min hex hlt
    push Not at hspec
    rwa [show e - 1 + 1 = e by omega] at hspec
  exact ⟨e, he_pos, he_dvd, hnot⟩

/-- A `σ`-invariant submodule is also `σ⁻¹`-invariant and `aeval σ⁻¹`-invariant. -/
lemma inv_aeval_symm_of_inv {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (σ : V ≃ₗ[F] V) {U : Submodule F V}
    (hU_inv : ∀ u ∈ U, σ u ∈ U) (h : F[X]) {u : V} (hu : u ∈ U) :
    Polynomial.aeval (σ.symm : Module.End F V) h u ∈ U := by
  have hU_symm : ∀ x ∈ U, σ.symm x ∈ U := by
    let σU : U →ₗ[F] U :=
      { toFun := fun x => ⟨σ x.1, hU_inv x.1 x.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp }
    have hinj : Function.Injective σU := fun a b hab =>
      Subtype.ext (σ.injective (congrArg Subtype.val hab))
    have hsurj : Function.Surjective σU :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    intro x hx
    obtain ⟨x', hx'⟩ := hsurj ⟨x, hx⟩
    have heq : σ.symm x = x'.1 := by
      apply σ.injective
      rw [σ.apply_symm_apply]
      exact (congrArg Subtype.val hx').symm
    rw [heq]; exact x'.2
  induction h using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact U.add_mem ha hb
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply]
    apply U.smul_mem
    induction k with
    | zero => simpa using hu
    | succ k ihk => rw [pow_succ', Module.End.mul_apply]; exact hU_symm _ ihk

/-- Cyclic submodule `{ g(T) v | g : F[X] }`. -/
noncomputable def cyclicSubmodule {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v : V) : Submodule F V :=
  LinearMap.range
    { toFun := fun g : F[X] => Polynomial.aeval T g v
      map_add' := fun a b => by simp
      map_smul' := fun c a => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }

lemma mem_cyclicSubmodule {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v x : V) :
    x ∈ cyclicSubmodule T v ↔ ∃ g : F[X], Polynomial.aeval T g v = x := Iff.rfl

/-- A Bézout identity lifts a vector in a primary cyclic submodule to its last nonzero layer. -/
private lemma aeval_bezout_step {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {T : Module.End F V} {v : V} {p s a b : F[X]} {e k : ℕ}
    (hk : k < e) (bezout : a * s + b * p ^ e = 1)
    (annihilates : Polynomial.aeval T (p ^ e) v = 0) :
    Polynomial.aeval T (a * p ^ (e - 1 - k)) (Polynomial.aeval T (p ^ k * s) v) =
      Polynomial.aeval T (p ^ (e - 1)) v := by
  rw [← Module.End.mul_apply, ← map_mul]
  have hpow : p ^ (e - 1 - k) * p ^ k = p ^ (e - 1) := by
    rw [← pow_add, show e - 1 - k + k = e - 1 by omega]
  have hpoly : a * p ^ (e - 1 - k) * (p ^ k * s) =
      p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by
    calc
      a * p ^ (e - 1 - k) * (p ^ k * s) = (a * s) * (p ^ (e - 1 - k) * p ^ k) := by ring
      _ = (1 - b * p ^ e) * p ^ (e - 1) := by
        rw [hpow]
        linear_combination bezout * p ^ (e - 1)
      _ = p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by ring
  rw [hpoly, map_sub, LinearMap.sub_apply, map_mul, Module.End.mul_apply, annihilates, map_zero,
    sub_zero]

lemma good_of_nondegenerate_aux {F : Type*} [Field F] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V ≤ n →
      ∀ {f : LinearMap.BilinForm F V}, Nondegenerate f → Good f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ _ _ hfin f hf
    by_cases hdim0 : Module.finrank F V = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim0
      exact ⟨LinearEquiv.refl F V, fun x y => by rw [Subsingleton.elim x y]; rfl⟩
    have hdim_pos : 0 < Module.finrank F V := by omega
    let σ := asymm hf
    -- Helper: if U is nonzero, proper, σ-invariant, and nondegenerate, split and finish by IH
    have split_finish : ∀ U : Submodule F V, U ≠ ⊥ → U ≠ ⊤ →
        (∀ u ∈ U, σ u ∈ U) → Nondegenerate (f.restrict U) → Good f := by
      intro U hUbot hUtop hUinv hUnd
      obtain ⟨hUW, horth, hWnd⟩ := split_of_invariant_nondegenerate hf hUinv hUnd
      set W : Submodule F V :=
        { carrier := { w | ∀ u ∈ U, f u w = 0 }
          add_mem' := fun ha hb u hu => by simp [ha u hu, hb u hu]
          zero_mem' := fun u _ => by simp
          smul_mem' := fun r _ hx u hu => by simp [hx u hu] }
      have hUpos : 0 < Module.finrank F U := Module.finrank_pos_iff_exists_ne_zero.mpr (by
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hUbot with ⟨u, hu, hne⟩
        exact ⟨⟨u, hu⟩, by simpa using hne⟩)
      have hWpos : 0 < Module.finrank F W := by
        by_contra hW0
        have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have htop := hUW.sup_eq_top
        rw [hWbot, sup_bot_eq] at htop
        exact hUtop htop
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hadd
      have hU_lt : Module.finrank F U < n := by omega
      have hW_lt : Module.finrank F W < n := by omega
      exact good_of_isCompl hUW horth
        (ih (Module.finrank F U) hU_lt le_rfl hUnd)
        (ih (Module.finrank F W) hW_lt le_rfl hWnd)
    -- Minimal polynomial of σ
    let μ : F[X] := minpoly F (σ : Module.End F V)
    have hσ_int : IsIntegral F (σ : Module.End F V) := Algebra.IsIntegral.isIntegral _
    have hμ_mon : μ.Monic := minpoly.monic hσ_int
    have hμ_ne : μ ≠ 0 := hμ_mon.ne_zero
    have hμ_aeval : Polynomial.aeval (σ : Module.End F V) μ = 0 := minpoly.aeval F _
    have hμ_deg : 0 < μ.natDegree := by
      by_contra h0
      have hd0 : μ.natDegree = 0 := by omega
      have hμ1 : μ = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        have : μ.coeff 0 = 1 := by rw [← hd0]; exact hμ_mon.leadingCoeff
        rw [this, map_one]
      rw [hμ1, map_one] at hμ_aeval
      obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.mp hdim_pos
      have := LinearMap.congr_fun hμ_aeval x
      exact hx (by simpa using this)
    have hμ_c0 : μ.coeff 0 ≠ 0 := by
      intro hc0
      have hdvd : Polynomial.X ∣ μ := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hμ_ne hq
      have hq_aeval : Polynomial.aeval (σ : Module.End F V) q = 0 := by
        ext x
        have h1 : (σ : Module.End F V) (Polynomial.aeval (σ : Module.End F V) q x) = 0 := by
          have := LinearMap.congr_fun hμ_aeval x
          rw [hq, map_mul, Polynomial.aeval_X, Module.End.mul_apply] at this
          exact this
        exact σ.injective (by simpa using h1)
      have hμ_dvd_q : μ ∣ q := minpoly.dvd F _ hq_aeval
      have hle := Polynomial.natDegree_le_of_dvd hμ_dvd_q hq_ne
      have hdeg_q : μ.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_ne]
      omega
    have hμ_rec : recip μ = μ := by
      have haev_inv : Polynomial.aeval (σ.symm : Module.End F V) μ = 0 := by
        ext y
        apply nondegenerate_flip hf
        intro x
        change f x (Polynomial.aeval (σ.symm : Module.End F V) μ y) = 0
        rw [← asymm_aeval_adj hf, hμ_aeval, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      have haev_rec : Polynomial.aeval (σ : Module.End F V) (recip μ) = 0 := by
        ext x
        exact (aeval_recip_eq_zero_iff σ hμ_c0 x).mpr (by rw [haev_inv]; rfl)
      have hdvd : μ ∣ recip μ := minpoly.dvd F _ haev_rec
      obtain ⟨q, hq⟩ := hdvd
      have hrec_mon : (recip μ).Monic := recip_monic hμ_c0
      have hrec_deg : (recip μ).natDegree = μ.natDegree := recip_natDegree hμ_c0
      have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hrec_mon.ne_zero hq
      have hq_deg : q.natDegree = 0 := by
        have := Polynomial.natDegree_mul hμ_ne hq_ne
        rw [← hq, hrec_deg] at this; omega
      have hq_lc : q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, hrec_mon.leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
        rw [this, map_one]
      rw [hq, hq1, mul_one]
    -- Pick a monic irreducible factor p of μ
    obtain ⟨p', hp'_irr, hp'_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hμ_deg
    have hp'_lc : p'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'_irr.ne_zero
    let p : F[X] := (p'.leadingCoeff)⁻¹ • p'
    have hp_mon : p.Monic := by
      dsimp only [p]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_smul_ne_zero (inv_ne_zero hp'_lc),
        Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_natDegree]
      exact inv_mul_cancel₀ hp'_lc
    have hp_irr : Irreducible p := by
      have hu : IsUnit (Polynomial.C (p'.leadingCoeff)⁻¹ : F[X]) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hp'_lc))
      have heq : p = Polynomial.C (p'.leadingCoeff)⁻¹ * p' := (Polynomial.C_mul' _ _).symm
      rw [heq]
      exact (associated_unit_mul_left p' _ hu).symm.irreducible hp'_irr
    have hp_dvd : p ∣ μ := by
      obtain ⟨r, hr⟩ := hp'_dvd
      refine ⟨p'.leadingCoeff • r, ?_⟩
      dsimp only [p]
      rw [hr, smul_mul_smul_comm, inv_mul_cancel₀ hp'_lc, one_smul]
    have hp0 : p.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨r, hr⟩ := hp_dvd
      have := congrArg (fun g => g.coeff 0) hr
      rw [Polynomial.mul_coeff_zero, h0, zero_mul] at this
      exact hμ_c0 this
    obtain ⟨e, he_pos, hpe_dvd, hpe1_ndvd⟩ := exists_max_pow_dvd hp_irr hμ_ne hp_dvd
    obtain ⟨q, hμ_eq⟩ := hpe_dvd
    have hp_ndvd_q : ¬ (p ∣ q) := by
      intro h
      obtain ⟨q', rfl⟩ := h
      apply hpe1_ndvd
      refine ⟨q', ?_⟩
      rw [hμ_eq, pow_succ, mul_assoc]
    have hcop_pq : IsCoprime (p ^ e) q :=
      ((hp_irr.coprime_iff_not_dvd).mpr hp_ndvd_q).pow_left
    have hpe0 : (p ^ e).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero e hp0
    have hpe10 : (p ^ (e - 1)).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hp0
    -- Helper: annihilator of any v with p^e(σ) v = 0 and p^(e-1)(σ) v ≠ 0 is exactly (p^e)
    have ann_iff_pe : ∀ (v : V),
        Polynomial.aeval (σ : Module.End F V) (p ^ e) v = 0 →
        Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ≠ 0 →
        ∀ g : F[X], Polynomial.aeval (σ : Module.End F V) g v = 0 ↔ p ^ e ∣ g := by
      intro v hv_e hv_e1 g
      constructor
      · intro hg0
        by_contra hndvd
        obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
        obtain ⟨a, b, hab⟩ := hcop
        have h1 : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k))
            (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v) =
            Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v := by
          exact aeval_bezout_step hk hab hv_e
        rw [hg0, map_zero] at h1
        exact hv_e1 h1.symm
      · rintro ⟨r, rfl⟩
        rw [mul_comm, map_mul, Module.End.mul_apply, hv_e, map_zero]
    -- Find v with p^e(σ) v = 0 and p^(e-1)(σ) v ≠ 0
    have hex_v : ∃ v : V, Polynomial.aeval (σ : Module.End F V) (p ^ e) v = 0 ∧
        Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ≠ 0 := by
      have hne_end : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1) * q) ≠ 0 := by
        intro h0
        have hdvd : μ ∣ p ^ (e - 1) * q := minpoly.dvd F _ h0
        have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hμ_eq; exact hμ_ne hμ_eq
        have hle := Polynomial.natDegree_le_of_dvd hdvd
          (mul_ne_zero (pow_ne_zero _ hp_mon.ne_zero) hq_ne)
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hp_mon.ne_zero) hq_ne,
          Polynomial.natDegree_pow] at hle
        rw [hμ_eq, Polynomial.natDegree_mul (pow_ne_zero _ hp_mon.ne_zero) hq_ne,
          Polynomial.natDegree_pow] at hle
        have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
        have hsub : e = (e - 1) + 1 := by omega
        have hlt : (e - 1) * p.natDegree < e * p.natDegree := by
          conv_rhs => rw [hsub, add_mul, one_mul]
          omega
        omega
      have hex0 : ∃ v₀ : V, Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1) * q) v₀ ≠ 0 := by
        by_contra h; push Not at h; exact hne_end (LinearMap.ext h)
      obtain ⟨v₀, hv₀⟩ := hex0
      refine ⟨Polynomial.aeval (σ : Module.End F V) q v₀, ?_, ?_⟩
      · rw [← Module.End.mul_apply, ← map_mul, ← hμ_eq, hμ_aeval, LinearMap.zero_apply]
      · rw [← Module.End.mul_apply, ← map_mul]; exact hv₀
    -- Now branch on whether recip p = p
    by_cases hrec : recip p = p
    · -- Case B: p = recip p
      by_cases hB1 : ∃ v : V, Polynomial.aeval (σ : Module.End F V) (p ^ e) v = 0 ∧
          ∃ r : F[X], f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v)
            (Polynomial.aeval (σ : Module.End F V) r v) ≠ 0
      · -- Subcase B1: cyclic nondegenerate subspace U = F[σ]v
        obtain ⟨v, hv_e, r, hrv⟩ := hB1
        have hv_e1 : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ≠ 0 := fun h0 => by
          rw [h0, map_zero, LinearMap.zero_apply] at hrv; exact hrv rfl
        have hann : ∀ g : F[X], Polynomial.aeval (σ : Module.End F V) g v = 0 ↔ p ^ e ∣ g :=
          ann_iff_pe v hv_e hv_e1
        let U : Submodule F V := cyclicSubmodule (σ : Module.End F V) v
        have hU_inv : ∀ u ∈ U, σ u ∈ U := by
          intro u hu
          obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hu
          exact (mem_cyclicSubmodule _ _ _).mpr ⟨Polynomial.X * g, by rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
        have hU_nd : Nondegenerate (f.restrict U) := by
          intro ⟨u, hu⟩ hux
          obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hu
          apply Subtype.ext
          change Polynomial.aeval (σ : Module.End F V) g v = 0
          by_contra hg0
          have hndvd : ¬ (p ^ e ∣ g) := fun h => hg0 ((hann g).mpr h)
          obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have hstep : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v) =
              Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v := by
            exact aeval_bezout_step hk hab hv_e
          have hmem_rhs : Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ : Module.End F V) r v) ∈ U :=
            inv_aeval_symm_of_inv σ hU_inv _ ⟨r, rfl⟩
          have h0 := hux ⟨_, hmem_rhs⟩
          change f (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v)
            (Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ : Module.End F V) r v)) = 0 at h0
          rw [← asymm_aeval_adj hf, hstep] at h0
          exact hrv h0
        have hU_ne_bot : U ≠ ⊥ := by
          intro hbot
          have hmem : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ∈ U := ⟨p ^ (e - 1), rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv_e1 hmem
        by_cases hU_top : U = ⊤
        · refine good_of_cyclic_self hf v ?_ ?_
          · intro x
            have hx : x ∈ U := by rw [hU_top]; trivial
            exact hx
          · intro g
            rw [hann g]
            have hv_inv_e : Polynomial.aeval (σ.symm : Module.End F V) (p ^ e) v = 0 := by
              rw [← aeval_recip_eq_zero_iff σ hpe0 v, recip_pow, hrec]
              exact hv_e
            have hv_inv_e1 : Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) v ≠ 0 := by
              intro h0
              have := (aeval_recip_eq_zero_iff σ hpe10 v).mpr h0
              rw [recip_pow, hrec] at this
              exact hv_e1 this
            constructor
            · rintro ⟨r, rfl⟩
              rw [mul_comm, map_mul, Module.End.mul_apply, hv_inv_e, map_zero]
            · intro hg0
              by_contra hndvd
              obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
              obtain ⟨a, b, hab⟩ := hcop
              have h1 : Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k))
                  (Polynomial.aeval (σ.symm : Module.End F V) (p ^ k * s) v) =
                  Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) v := by
                exact aeval_bezout_step hk hab hv_inv_e
              rw [hg0, map_zero] at h1
              exact hv_inv_e1 h1.symm
        · exact split_finish U hU_ne_bot hU_top hU_inv hU_nd
      · -- Subcase B2: ∀ v' ∈ ker (p^e(σ)), ∀ r, f (p^(e-1)(σ) v') (r(σ) v') = 0
        push Not at hB1
        obtain ⟨v, hv_e, hv_e1⟩ := hex_v
        have hannS : ∀ g : F[X], Polynomial.aeval (σ : Module.End F V) g v = 0 ↔ p ^ e ∣ g :=
          ann_iff_pe v hv_e hv_e1
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv_e1 (hf _ h)
        obtain ⟨aq, bq, habq⟩ := hcop_pq
        let w : V := Polynomial.aeval (σ : Module.End F V) (bq * q) w₀
        have hw_e : Polynomial.aeval (σ : Module.End F V) (p ^ e) w = 0 := by
          dsimp only [w]
          rw [← Module.End.mul_apply, ← map_mul]
          have : p ^ e * (bq * q) = bq * μ := by rw [hμ_eq]; ring
          rw [this, map_mul, Module.End.mul_apply, hμ_aeval, LinearMap.zero_apply, map_zero]
        have hpair : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w ≠ 0 := by
          have hw_diff : w₀ = Polynomial.aeval (σ : Module.End F V) (aq * p ^ e) w₀ + w := by
            dsimp only [w]
            rw [← LinearMap.add_apply, ← map_add, habq, map_one, Module.End.one_apply]
          have horth_pe : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v)
              (Polynomial.aeval (σ : Module.End F V) (aq * p ^ e) w₀) = 0 := by
            have hv_ann : Polynomial.aeval (σ : Module.End F V) (p ^ e)
                (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) = 0 := by
              rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hv_e, map_zero]
            have hrec_pe : recip (p ^ e) = p ^ e := by rw [recip_pow, hrec]
            rw [mul_comm aq (p ^ e), map_mul, Module.End.mul_apply, ← hrec_pe]
            exact bilin_orth_recip hf hpe0 hv_ann _
          rw [hw_diff, map_add, horth_pe, zero_add] at hw₀
          exact hw₀
        have hpair_w : ∃ r : F[X], f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) w)
            (Polynomial.aeval (σ : Module.End F V) r v) ≠ 0 := by
          have hrec1 : recip (p ^ (e - 1)) = p ^ (e - 1) := by rw [recip_pow, hrec]
          have hrev_eq : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) w =
              ((p ^ (e - 1)).coeff 0)⁻¹ • (((σ : Module.End F V) ^ (p ^ (e - 1)).natDegree)
                (Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w)) := by
            conv_lhs => rw [← hrec1]
            rw [recip, ← Polynomial.C_mul', map_mul, Polynomial.aeval_C, aeval_reverse]
            simp [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one]
          refine ⟨Polynomial.X ^ ((p ^ (e - 1)).natDegree + 1), ?_⟩
          intro h0
          rw [hrev_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
          have h1 : f (((σ : Module.End F V) ^ (p ^ (e - 1)).natDegree)
              (Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w))
              (Polynomial.aeval (σ : Module.End F V) (Polynomial.X ^ ((p ^ (e - 1)).natDegree + 1)) v) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hpe10)
          rw [Polynomial.aeval_X_pow, pow_succ] at h1
          -- Move σ^d from left to right and cancel via asymm_isometry!
          have hiso : ∀ k (x y : V),
              f (((σ : Module.End F V) ^ k) x) (((σ : Module.End F V) ^ k) y) = f x y := by
            intro k
            induction k with
            | zero => intro x y; simp
            | succ k ihk =>
              intro x y
              rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
              exact (asymm_isometry hf _ _).trans (ihk x y)
          rw [Module.End.mul_apply, hiso] at h1
          change f _ (asymm hf v) = 0 at h1
          rw [asymm_spec hf, ← asymm_aeval_adj hf] at h1
          exact hpair h1
        have hw_e1 : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) w ≠ 0 := by
          obtain ⟨r, hr⟩ := hpair_w
          intro h0; rw [h0, map_zero, LinearMap.zero_apply] at hr; exact hr rfl
        have hannT : ∀ g : F[X], Polynomial.aeval (σ : Module.End F V) g w = 0 ↔ p ^ e ∣ g :=
          ann_iff_pe w hw_e hw_e1
        let S : Submodule F V := cyclicSubmodule (σ : Module.End F V) v
        let T : Submodule F V := cyclicSubmodule (σ : Module.End F V) w
        have hS_inv : ∀ s ∈ S, σ s ∈ S := by
          intro s hs; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hs
          exact (mem_cyclicSubmodule _ _ _).mpr ⟨Polynomial.X * g, by rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
        have hT_inv : ∀ t ∈ T, σ t ∈ T := by
          intro t ht; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp ht
          exact (mem_cyclicSubmodule _ _ _).mpr ⟨Polynomial.X * g, by rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
        have hST_disj : Disjoint S T := by
          rw [disjoint_iff, Submodule.eq_bot_iff]
          intro x ⟨hxS, hxT⟩
          obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hxS
          by_contra hg0
          have hndvd : ¬ (p ^ e ∣ g) := fun h => hg0 ((hannS g).mpr h)
          obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have hstep : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v) =
              Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v := by
            exact aeval_bezout_step hk hab hv_e
          have hmemT : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ∈ T := by
            obtain ⟨gt, hgt⟩ := (mem_cyclicSubmodule _ _ _).mp hxT
            rw [← hstep, ← hgt, ← Module.End.mul_apply, ← map_mul]
            exact ⟨_, rfl⟩
          obtain ⟨r, hr⟩ := (mem_cyclicSubmodule _ _ _).mp hmemT
          have hpr : p ^ e ∣ p * r := by
            rw [← hannT (p * r), map_mul, Module.End.mul_apply, hr, ← Module.End.mul_apply, ← map_mul]
            rw [show p * p ^ (e - 1) = p ^ e by conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']]
            exact hv_e
          have hr_dvd : p ^ (e - 1) ∣ r := by
            have hpe_eq : p ^ e = p * p ^ (e - 1) := by
              conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
            rw [hpe_eq] at hpr
            exact (mul_dvd_mul_iff_left hp_mon.ne_zero).mp hpr
          obtain ⟨r₀, rfl⟩ := hr_dvd
          have hzero : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w = 0 := by
            rw [← hr, mul_comm (p ^ (e - 1)) r₀, map_mul, Module.End.mul_apply]
            have hr₀_w : Polynomial.aeval (σ : Module.End F V) (p ^ e)
                (Polynomial.aeval (σ : Module.End F V) r₀ w) = 0 := by
              rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hw_e, map_zero]
            have := hB1 w hw_e
            -- Move r₀(σ) to right as r₀(σ⁻¹) and express r₀(σ⁻¹) w ∈ T as s(σ) w!
            have hmemT2 : Polynomial.aeval (σ.symm : Module.End F V) r₀ w ∈ T :=
              inv_aeval_symm_of_inv σ hT_inv r₀ ⟨1, by simp⟩
            obtain ⟨r₁, hr₁⟩ := (mem_cyclicSubmodule _ _ _).mp hmemT2
            rw [asymm_aeval_adj hf, ← hr₁]
            exact hB1 w hw_e r₁
          exact hpair hzero
        let U : Submodule F V := S ⊔ T
        have hU_inv : ∀ u ∈ U, σ u ∈ U := by
          intro u hu
          rcases Submodule.mem_sup.mp hu with ⟨s, hs, t, ht, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (hS_inv s hs) (hT_inv t ht)
        have hU_nd : Nondegenerate (f.restrict U) := by
          intro ⟨u, hu⟩ hux
          rcases Submodule.mem_sup.mp hu with ⟨sx, hsx, tx, htx, rfl⟩
          obtain ⟨g₁, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hsx
          obtain ⟨g₂, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp htx
          apply Subtype.ext
          change Polynomial.aeval (σ : Module.End F V) g₁ v + Polynomial.aeval (σ : Module.End F V) g₂ w = 0
          by_contra hne0
          -- At least one of g₁, g₂ is not divisible by p^e
          have hnotboth : ¬ (p ^ e ∣ g₁ ∧ p ^ e ∣ g₂) := by
            rintro ⟨h1, h2⟩
            apply hne0
            rw [(hannS g₁).mpr h1, (hannT g₂).mpr h2, add_zero]
          -- Find minimum valuation m < e of (g₁, g₂)
          have hex_m : ∃ m < e, ¬ (p ^ (m + 1) ∣ g₁) ∨ ¬ (p ^ (m + 1) ∣ g₂) := by
            refine ⟨e - 1, by omega, ?_⟩
            rw [show e - 1 + 1 = e by omega]
            tauto
          let m := Nat.find hex_m
          have hm_spec := Nat.find_spec hex_m
          have hm_lt : m < e := hm_spec.1
          have hm_dvd1 : p ^ m ∣ g₁ := by
            by_cases hm0 : m = 0
            · rw [hm0, pow_zero]; exact one_dvd _
            · have hlt : m - 1 < m := by omega
              have hmin := Nat.find_min hex_m hlt
              push Not at hmin
              have h1 := (hmin (by omega)).1
              rwa [show m - 1 + 1 = m by omega] at h1
          have hm_dvd2 : p ^ m ∣ g₂ := by
            by_cases hm0 : m = 0
            · rw [hm0, pow_zero]; exact one_dvd _
            · have hlt : m - 1 < m := by omega
              have hmin := Nat.find_min hex_m hlt
              push Not at hmin
              have h2 := (hmin (by omega)).2
              rwa [show m - 1 + 1 = m by omega] at h2
          obtain ⟨u₁, hu₁⟩ := hm_dvd1
          obtain ⟨u₂, hu₂⟩ := hm_dvd2
          have hpm_mul : ∀ (h : F[X]) (y : V), y ∈ U →
              f (Polynomial.aeval (σ : Module.End F V) h
                (Polynomial.aeval (σ : Module.End F V) (p ^ m * u₁) v +
                 Polynomial.aeval (σ : Module.End F V) (p ^ m * u₂) w)) y = 0 := by
            intro h y hy
            rw [← hu₁, ← hu₂, asymm_aeval_adj hf]
            exact hux ⟨_, inv_aeval_symm_of_inv σ hU_inv h hy⟩
          rcases hm_spec.2 with hnd1 | hnd2
          · have hpu1 : ¬ (p ∣ u₁) := fun ⟨q₁, hq₁⟩ => hnd1 ⟨q₁, hu₁.trans (by rw [hq₁, pow_succ, mul_assoc])⟩
            have hcop1 : IsCoprime u₁ (p ^ e) := ((hp_irr.coprime_iff_not_dvd).mpr hpu1).symm.pow_right
            obtain ⟨a, b, hab⟩ := hcop1
            have h0 := hpm_mul (a * p ^ (e - 1 - m)) w (Submodule.mem_sup_right ⟨1, by simp⟩)
            rw [map_add, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
              map_add, LinearMap.add_apply] at h0
            have hterm1 : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - m) * (p ^ m * u₁)) v =
                Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v := by
              have hpoly : a * p ^ (e - 1 - m) * (p ^ m * u₁) =
                  p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by
                have hpk : p ^ (e - 1 - m) * p ^ m = p ^ (e - 1) := by
                  rw [← pow_add, show e - 1 - m + m = e - 1 by omega]
                calc
                  a * p ^ (e - 1 - m) * (p ^ m * u₁) = (a * u₁) * (p ^ (e - 1 - m) * p ^ m) := by ring
                  _ = (1 - b * p ^ e) * p ^ (e - 1) := by rw [hpk]; linear_combination hab * p ^ (e - 1)
                  _ = p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by ring
              rw [hpoly, map_sub, LinearMap.sub_apply, map_mul, Module.End.mul_apply, hv_e, map_zero, sub_zero]
            have hterm2 : f (Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - m) * (p ^ m * u₂)) w) w = 0 := by
              have hpoly : a * p ^ (e - 1 - m) * (p ^ m * u₂) = (a * u₂) * p ^ (e - 1) := by
                have hpk : p ^ (e - 1 - m) * p ^ m = p ^ (e - 1) := by
                  rw [← pow_add, show e - 1 - m + m = e - 1 by omega]
                calc a * p ^ (e - 1 - m) * (p ^ m * u₂) = (a * u₂) * (p ^ (e - 1 - m) * p ^ m) := by ring
                  _ = (a * u₂) * p ^ (e - 1) := by rw [hpk]
              rw [hpoly, map_mul, Module.End.mul_apply, asymm_aeval_adj hf]
              have hmemT : Polynomial.aeval (σ.symm : Module.End F V) (a * u₂) w ∈ T :=
                inv_aeval_symm_of_inv σ hT_inv _ ⟨1, by simp⟩
              obtain ⟨r₁, hr₁⟩ := (mem_cyclicSubmodule _ _ _).mp hmemT
              rw [← hr₁]
              exact hB1 w hw_e r₁
            rw [hterm1, hterm2, add_zero] at h0
            exact hpair h0
          · have hpu2 : ¬ (p ∣ u₂) := fun ⟨q₂, hq₂⟩ => hnd2 ⟨q₂, hu₂.trans (by rw [hq₂, pow_succ, mul_assoc])⟩
            have hcop2 : IsCoprime u₂ (p ^ e) := ((hp_irr.coprime_iff_not_dvd).mpr hpu2).symm.pow_right
            obtain ⟨a, b, hab⟩ := hcop2
            obtain ⟨rv, hrv⟩ := hpair_w
            have h0 := hpm_mul (a * p ^ (e - 1 - m)) (Polynomial.aeval (σ : Module.End F V) rv v)
              (Submodule.mem_sup_left ⟨rv, rfl⟩)
            rw [map_add, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
              map_add, LinearMap.add_apply] at h0
            have hterm2 : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - m) * (p ^ m * u₂)) w =
                Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) w := by
              have hpoly : a * p ^ (e - 1 - m) * (p ^ m * u₂) =
                  p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by
                have hpk : p ^ (e - 1 - m) * p ^ m = p ^ (e - 1) := by
                  rw [← pow_add, show e - 1 - m + m = e - 1 by omega]
                calc
                  a * p ^ (e - 1 - m) * (p ^ m * u₂) = (a * u₂) * (p ^ (e - 1 - m) * p ^ m) := by ring
                  _ = (1 - b * p ^ e) * p ^ (e - 1) := by rw [hpk]; linear_combination hab * p ^ (e - 1)
                  _ = p ^ (e - 1) - b * p ^ (e - 1) * p ^ e := by ring
              rw [hpoly, map_sub, LinearMap.sub_apply, map_mul, Module.End.mul_apply, hw_e, map_zero, sub_zero]
            have hterm1 : f (Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - m) * (p ^ m * u₁)) v)
                (Polynomial.aeval (σ : Module.End F V) rv v) = 0 := by
              have hpoly : a * p ^ (e - 1 - m) * (p ^ m * u₁) = (a * u₁) * p ^ (e - 1) := by
                have hpk : p ^ (e - 1 - m) * p ^ m = p ^ (e - 1) := by
                  rw [← pow_add, show e - 1 - m + m = e - 1 by omega]
                calc a * p ^ (e - 1 - m) * (p ^ m * u₁) = (a * u₁) * (p ^ (e - 1 - m) * p ^ m) := by ring
                  _ = (a * u₁) * p ^ (e - 1) := by rw [hpk]
              rw [hpoly, map_mul, Module.End.mul_apply, asymm_aeval_adj hf]
              have hmemS : Polynomial.aeval (σ.symm : Module.End F V) (a * u₁)
                  (Polynomial.aeval (σ : Module.End F V) rv v) ∈ S :=
                inv_aeval_symm_of_inv σ hS_inv _ ⟨rv, rfl⟩
              obtain ⟨r₁, hr₁⟩ := (mem_cyclicSubmodule _ _ _).mp hmemS
              rw [← hr₁]
              exact hB1 v hv_e r₁
            rw [hterm1, hterm2, zero_add] at h0
            exact hrv h0
        have hU_ne_bot : U ≠ ⊥ := by
          intro hbot
          have hmem : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ∈ U :=
            Submodule.mem_sup_left ⟨p ^ (e - 1), rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv_e1 hmem
        by_cases hU_top : U = ⊤
        · have hST : IsCompl S T := ⟨hST_disj, codisjoint_iff.mpr hU_top⟩
          exact good_of_rank2_self hf hp_irr hp_mon hp0 hrec he_pos hST v w
            (fun s hs => hs) (fun t ht => ht) (fun g => ⟨g, rfl⟩) (fun h => ⟨h, rfl⟩)
            hannS hannT hpair
        · exact split_finish U hU_ne_bot hU_top hU_inv hU_nd
    · -- Case A: recip p ≠ p
      let p' : F[X] := recip p
      have hp'_mon : p'.Monic := recip_monic hp0
      have hp'_irr : Irreducible p' := recip_irreducible hp_irr hp_mon hp0
      have hp'_c0 : p'.coeff 0 ≠ 0 := by
        dsimp only [p']
        rw [recip, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero_reverse,
          hp_mon.leadingCoeff, mul_one]
        exact inv_ne_zero hp0
      have hp'_rec : recip p' = p := recip_recip hp_mon hp0
      have hcop_pp' : IsCoprime p p' := by
        have hndvd : ¬ (p ∣ p') := by
          intro hdvd
          obtain ⟨r, hr⟩ := hdvd
          rcases hp'_irr.isUnit_or_isUnit hr with hup | hur
          · exact hp_irr.not_isUnit hup
          · have hr_deg : r.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hur
            have hr_lc : r.leadingCoeff = 1 := by
              have := congrArg Polynomial.leadingCoeff hr
              rw [Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, hp'_mon.leadingCoeff, one_mul] at this
              exact this.symm
            have hr1 : r = 1 := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
              have : r.coeff 0 = 1 := by rw [← hr_deg]; exact hr_lc
              rw [this, map_one]
            rw [hr1, mul_one] at hr
            exact hrec hr
        exact (hp_irr.coprime_iff_not_dvd).mpr hndvd
      have hcop_pow : IsCoprime (p ^ e) (p' ^ e) := hcop_pp'.pow
      have hp'e_dvd : p' ^ e ∣ μ := by
        refine ⟨recip q, ?_⟩
        rw [← hμ_rec, hμ_eq, recip_mul, recip_pow]
      obtain ⟨q', hμ_eq'⟩ := hp'e_dvd
      have hp'_ndvd_q' : ¬ (p' ∣ q') := by
        intro h
        obtain ⟨r, rfl⟩ := h
        have hdvd1 : p ^ (e + 1) ∣ μ := by
          refine ⟨recip r, ?_⟩
          rw [← hμ_rec, hμ_eq', recip_mul, recip_mul, recip_pow, hp'_rec, pow_succ, mul_assoc]
        exact hpe1_ndvd hdvd1
      have hcop_p'q' : IsCoprime (p' ^ e) q' :=
        ((hp'_irr.coprime_iff_not_dvd).mpr hp'_ndvd_q').pow_left
      obtain ⟨v, hv_e, hv_e1⟩ := hex_v
      have hannS : ∀ g : F[X], Polynomial.aeval (σ : Module.End F V) g v = 0 ↔ p ^ e ∣ g :=
        ann_iff_pe v hv_e hv_e1
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv_e1 (hf _ h)
      obtain ⟨aq', bq', habq'⟩ := hcop_p'q'
      let w : V := Polynomial.aeval (σ : Module.End F V) (bq' * q') w₀
      have hw_e : Polynomial.aeval (σ : Module.End F V) (p' ^ e) w = 0 := by
        dsimp only [w]
        rw [← Module.End.mul_apply, ← map_mul]
        have : p' ^ e * (bq' * q') = bq' * μ := by rw [hμ_eq']; ring
        rw [this, map_mul, Module.End.mul_apply, hμ_aeval, LinearMap.zero_apply, map_zero]
      have hw_inv_e : Polynomial.aeval (σ.symm : Module.End F V) (p ^ e) w = 0 := by
        rw [← aeval_recip_eq_zero_iff σ hpe0 w, recip_pow]
        exact hw_e
      have hpair : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w ≠ 0 := by
        have hw_diff : w₀ = Polynomial.aeval (σ : Module.End F V) (aq' * p' ^ e) w₀ + w := by
          dsimp only [w]
          rw [← LinearMap.add_apply, ← map_add, habq', map_one, Module.End.one_apply]
        have horth_p'e : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v)
            (Polynomial.aeval (σ : Module.End F V) (aq' * p' ^ e) w₀) = 0 := by
          have hv_ann : Polynomial.aeval (σ : Module.End F V) (p ^ e)
              (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) = 0 := by
            rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hv_e, map_zero]
          have hrec_pe : recip (p ^ e) = p' ^ e := recip_pow p e
          rw [mul_comm aq' (p' ^ e), map_mul, Module.End.mul_apply, ← hrec_pe]
          exact bilin_orth_recip hf hpe0 hv_ann _
        rw [hw_diff, map_add, horth_p'e, zero_add] at hw₀
        exact hw₀
      have hw_inv_e1 : Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w ≠ 0 := by
        intro h0
        have : f (Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v) w = 0 := by
          rw [asymm_aeval_adj hf, h0, map_zero]
        exact hpair this
      have hannT : ∀ g : F[X], Polynomial.aeval (σ.symm : Module.End F V) g w = 0 ↔ p ^ e ∣ g := by
        intro g
        constructor
        · intro hg0
          by_contra hndvd
          obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have h1 : Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ.symm : Module.End F V) (p ^ k * s) w) =
              Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w := by
            exact aeval_bezout_step hk hab hw_inv_e
          rw [hg0, map_zero] at h1
          exact hw_inv_e1 h1.symm
        · rintro ⟨r, rfl⟩
          rw [mul_comm, map_mul, Module.End.mul_apply, hw_inv_e, map_zero]
      let S : Submodule F V := cyclicSubmodule (σ : Module.End F V) v
      let T : Submodule F V := cyclicSubmodule (σ.symm : Module.End F V) w
      have hS_inv : ∀ s ∈ S, σ s ∈ S := by
        intro s hs; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hs
        exact (mem_cyclicSubmodule _ _ _).mpr ⟨Polynomial.X * g, by rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
      have hT_inv_symm : ∀ t ∈ T, σ.symm t ∈ T := by
        intro t ht; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp ht
        exact (mem_cyclicSubmodule _ _ _).mpr ⟨Polynomial.X * g, by rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
      have hT_inv : ∀ t ∈ T, σ t ∈ T := by
        intro t ht
        have := inv_aeval_symm_of_inv σ.symm hT_inv_symm Polynomial.X ht
        simpa [Polynomial.aeval_X] using this
      have hS_ann : ∀ s ∈ S, Polynomial.aeval (σ : Module.End F V) (p ^ e) s = 0 := by
        intro s hs; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hs
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hv_e, map_zero]
      have hT_ann : ∀ t ∈ T, Polynomial.aeval (σ : Module.End F V) (p' ^ e) t = 0 := by
        intro t ht; obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp ht
        have hc := asymm_aeval_comm hf (p' ^ e) g w
        rw [hc, hw_e, map_zero]
      have hST_disj : Disjoint S T := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        intro x ⟨hxS, hxT⟩
        obtain ⟨a, b, hab⟩ := hcop_pow
        have hx1 : Polynomial.aeval (σ : Module.End F V) (a * p ^ e + b * p' ^ e) x = x := by
          rw [hab, map_one, Module.End.one_apply]
        rw [map_add, LinearMap.add_apply, map_mul, map_mul, Module.End.mul_apply,
          Module.End.mul_apply, hS_ann x hxS, hT_ann x hxT, map_zero, map_zero, add_zero] at hx1
        exact hx1.symm
      have hSS : ∀ s₁ ∈ S, ∀ s₂ ∈ S, f s₁ s₂ = 0 := by
        intro s₁ hs₁ s₂ hs₂
        obtain ⟨a, b, hab⟩ := hcop_pow
        have hs₂_eq : s₂ = Polynomial.aeval (σ : Module.End F V) (p' ^ e)
            (Polynomial.aeval (σ : Module.End F V) b s₂) := by
          have h1 : Polynomial.aeval (σ : Module.End F V) (a * p ^ e + b * p' ^ e) s₂ = s₂ := by
            rw [hab, map_one, Module.End.one_apply]
          rw [map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hS_ann s₂ hs₂,
            map_zero, zero_add, mul_comm b (p' ^ e), map_mul, Module.End.mul_apply] at h1
          exact h1.symm
        rw [hs₂_eq, ← recip_pow p e]
        exact bilin_orth_recip hf hpe0 (hS_ann s₁ hs₁) _
      have hTT : ∀ t₁ ∈ T, ∀ t₂ ∈ T, f t₁ t₂ = 0 := by
        intro t₁ ht₁ t₂ ht₂
        obtain ⟨a, b, hab⟩ := hcop_pow
        have hp'e0 : (p' ^ e).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero]
          exact pow_ne_zero e hp'_c0
        have ht₂_eq : t₂ = Polynomial.aeval (σ : Module.End F V) (p ^ e)
            (Polynomial.aeval (σ : Module.End F V) a t₂) := by
          have h1 : Polynomial.aeval (σ : Module.End F V) (a * p ^ e + b * p' ^ e) t₂ = t₂ := by
            rw [hab, map_one, Module.End.one_apply]
          rw [map_add, LinearMap.add_apply, map_mul, map_mul, Module.End.mul_apply,
            Module.End.mul_apply, hT_ann t₂ ht₂, map_zero, add_zero] at h1
          have hcomm : Polynomial.aeval (σ : Module.End F V) a
              (Polynomial.aeval (σ : Module.End F V) (p ^ e) t₂) =
              Polynomial.aeval (σ : Module.End F V) (p ^ e)
              (Polynomial.aeval (σ : Module.End F V) a t₂) := by
            rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
          rw [← hcomm]; exact h1.symm
        have hrec_p'e : recip (p' ^ e) = p ^ e := by rw [recip_pow, hp'_rec]
        rw [ht₂_eq, ← hrec_p'e]
        exact bilin_orth_recip hf hp'e0 (hT_ann t₁ ht₁) _
      let U : Submodule F V := S ⊔ T
      have hU_inv : ∀ u ∈ U, σ u ∈ U := by
        intro u hu
        rcases Submodule.mem_sup.mp hu with ⟨s, hs, t, ht, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup (hS_inv s hs) (hT_inv t ht)
      have hU_nd : Nondegenerate (f.restrict U) := by
        intro ⟨u, hu⟩ hux
        rcases Submodule.mem_sup.mp hu with ⟨sx, hsx, tx, htx, rfl⟩
        have hsx0 : sx = 0 := by
          obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp hsx
          by_contra hg0
          have hndvd : ¬ (p ^ e ∣ g) := fun h => hg0 ((hannS g).mpr h)
          obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have hstep : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v) =
              Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v := by
            exact aeval_bezout_step hk hab hv_e
          have hmemT : Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k)) w ∈ T :=
            ⟨a * p ^ (e - 1 - k), rfl⟩
          have h0 := hux ⟨_, Submodule.mem_sup_right hmemT⟩
          change f (Polynomial.aeval (σ : Module.End F V) (p ^ k * s) v + tx)
            (Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k)) w) = 0 at h0
          rw [map_add, LinearMap.add_apply, hTT tx htx _ hmemT, add_zero, ← asymm_aeval_adj hf, hstep] at h0
          exact hpair h0
        have htx0 : tx = 0 := by
          obtain ⟨g, rfl⟩ := (mem_cyclicSubmodule _ _ _).mp htx
          by_contra hg0
          have hndvd : ¬ (p ^ e ∣ g) := fun h => hg0 ((hannT g).mpr h)
          obtain ⟨k, hk, s, rfl, hcop⟩ := exists_pow_mul_coprime hp_irr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have hstep : Polynomial.aeval (σ.symm : Module.End F V) (a * p ^ (e - 1 - k))
              (Polynomial.aeval (σ.symm : Module.End F V) (p ^ k * s) w) =
              Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w := by
            exact aeval_bezout_step hk hab hw_inv_e
          have hmemS : Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k)) (σ v) ∈ S :=
            (mem_cyclicSubmodule _ _ _).mpr ⟨a * p ^ (e - 1 - k) * Polynomial.X, by
              rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl⟩
          have h0 := hux ⟨_, Submodule.mem_sup_left hmemS⟩
          change f (sx + Polynomial.aeval (σ.symm : Module.End F V) (p ^ k * s) w)
            (Polynomial.aeval (σ : Module.End F V) (a * p ^ (e - 1 - k)) (σ v)) = 0 at h0
          rw [hsx0, zero_add, ← asymm_aeval_symm_adj hf, hstep] at h0
          have h1 : f v (Polynomial.aeval (σ.symm : Module.End F V) (p ^ (e - 1)) w) = 0 := by
            rw [← asymm_spec hf, asymm_isometry hf] at h0
            -- Wait: f (p^(e-1)(σ⁻¹) w) (σ v) = f v (p^(e-1)(σ⁻¹) w) directly by asymm_spec!
            exact h0
          rw [← asymm_aeval_adj hf] at h1
          exact hpair h1
        apply Subtype.ext
        simp [hsx0, htx0]
      have hU_ne_bot : U ≠ ⊥ := by
        intro hbot
        have hmem : Polynomial.aeval (σ : Module.End F V) (p ^ (e - 1)) v ∈ U :=
          Submodule.mem_sup_left ⟨p ^ (e - 1), rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv_e1 hmem
      by_cases hU_top : U = ⊤
      · have hST : IsCompl S T := ⟨hST_disj, codisjoint_iff.mpr hU_top⟩
        exact good_of_cyclic_pair hf hST hSS hTT v w
          (fun s hs => hs) (fun t ht => ht) (fun g => ⟨g, rfl⟩) (fun h => ⟨h, rfl⟩)
          (fun g => by rw [hannS g, hannT g])
      · exact split_finish U hU_ne_bot hU_top hU_inv hU_nd

theorem good_of_nondegenerate {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : LinearMap.BilinForm F V} (hf : Nondegenerate f) : Good f :=
  good_of_nondegenerate_aux (Module.finrank F V) le_rfl hf


/-- Every bilinear form on a finite-dimensional vector space over any field is equivalent to its transpose. -/
theorem good_all {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : LinearMap.BilinForm F V) : Good f := by
  obtain ⟨d⟩ := exists_gabrielDecomp f
  exact good_of_gabrielDecomp d (good_of_nondegenerate d.nondeg_nd)

end OMA.Mo21544

theorem OMA.solution : type_of% @OMA.S_mo_21544.main := by
  intro F _ n A
  exact OMA.Mo21544.matrix_good_of_bilin A (OMA.Mo21544.good_all (Matrix.toBilin' A))
