import OMAStatements.S_mo_36802

namespace OMA.P_mo_36802

open CategoryTheory CategoryTheory.Limits SimplexCategory
open OMA.S_mo_36802
open scoped Simplicial


noncomputable section

variable {k : Type} [CommRing k]

lemma differential_zero (X : CAlg k) (n : ℕ) : differential X n 0 = 0 := by
  simp [differential]

lemma differential_sub (X : CAlg k) (n : ℕ) (x y : X.obj ⦋n⦌) :
    differential X n (x - y) = differential X n x - differential X n y := by
  simp [differential, smul_sub, Finset.sum_sub_distrib]

lemma differential_naturality {X Y : CAlg k} (f : X ⟶ Y) (n : ℕ) (x : X.obj ⦋n⦌) :
    (f.app ⦋n + 1⦌).hom (differential X n x) =
      differential Y n ((f.app ⦋n⦌).hom x) := by
  simp only [differential, map_sum, map_zsmul]
  congr 1
  funext i
  have h := f.naturality (SimplexCategory.δ i)
  exact congrArg (fun m : X.obj ⦋n⦌ ⟶ Y.obj ⦋n + 1⦌ => (-1 : ℤ) ^ (i : ℕ) • m.hom x) h

lemma differential_squared (X : CAlg k) (n : ℕ) (x : X.obj ⦋n⦌) :
    differential X (n + 1) (differential X n x) = 0 := by
  let G := forget₂ (CommAlgCat k) CommRingCat ⋙ forget₂ CommRingCat RingCat ⋙
    forget₂ RingCat AddCommGrpCat
  let Y := X ⋙ G
  let e (m : ℕ) (z : Y.obj ⦋m⦌) : (Y.obj ⦋m⦌ ⟶ Y.obj ⦋m + 1⦌) →+ Y.obj ⦋m + 1⦌ :=
    (AddMonoidHom.eval z).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  have eval_eq (m : ℕ) (z : X.obj ⦋m⦌) :
      e m z (AlgebraicTopology.AlternatingCofaceMapComplex.objD Y m) =
        differential X m z := by
    unfold AlgebraicTopology.AlternatingCofaceMapComplex.objD differential
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    rfl
  have h := AlgebraicTopology.AlternatingCofaceMapComplex.d_squared Y n
  have hx := congrArg (fun m : Y.obj ⦋n⦌ ⟶ Y.obj ⦋n + 2⦌ => m x) h
  have hx' : e (n + 1) (e n x (AlgebraicTopology.AlternatingCofaceMapComplex.objD Y n))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD Y (n + 1)) = 0 := hx
  rwa [eval_eq, eval_eq] at hx'

lemma degree_zero_diff (X : CAlg k) (x : X.obj ⦋0⦌) :
    differential X 0 x = (X.δ (0 : Fin 2)).hom x - (X.δ (1 : Fin 2)).hom x := by
  unfold differential
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom x) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
    ← sub_eq_add_neg]

lemma degree_zero_cycle {X : CAlg k} (x : X.obj ⦋0⦌) :
    differential X 0 x = 0 ↔ (X.δ (0 : Fin 2)).hom x = (X.δ (1 : Fin 2)).hom x := by
  rw [degree_zero_diff, sub_eq_zero]

abbrev constAlg (k : Type) [CommRing k] :=
  Functor.const SimplexCategory (C := CommAlgCat.{0} k)

lemma vertex_independence {X : CAlg k} {x : X.obj ⦋0⦌}
    (hx : differential X 0 x = 0) (t : SimplexCategory) (v : Fin (t.len + 1)) :
    (X.map (SimplexCategory.const ⦋0⦌ t v)).hom x =
      (X.map (SimplexCategory.const ⦋0⦌ t 0)).hom x := by
  cases t with
  | mk n =>
    let edge := SimplexCategory.mkOfLe 0 v (Fin.zero_le v)
    have h₀ : SimplexCategory.δ (0 : Fin 2) ≫ edge = SimplexCategory.const ⦋0⦌ ⦋n⦌ v := by
      apply SimplexCategory.Hom.ext_zero_left
      rw [SimplexCategory.δ_zero_eq_const, SimplexCategory.const_comp]
      rfl
    have h₁ : SimplexCategory.δ (1 : Fin 2) ≫ edge = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
      apply SimplexCategory.Hom.ext_zero_left
      rw [SimplexCategory.δ_one_eq_const, SimplexCategory.const_comp]
      rfl
    rw [← h₀, ← h₁, X.map_comp, X.map_comp]
    exact congrArg (fun y => (X.map edge).hom y) ((degree_zero_cycle x).mp hx)

lemma const_has_llp {U V : CommAlgCat.{0} k} (i : U ⟶ V) :
    (TrivialFibration (k := k)).llp ((constAlg k).map i) := by
  intro X Y p hp
  constructor
  intro l r sq
  let y := (r.app ⦋0⦌).hom
  have hy (b : V) : differential Y 0 (y b) = 0 := by
    apply (degree_zero_cycle _).mpr
    have h₀ := congrArg (fun m : V ⟶ Y.obj ⦋1⦌ => m.hom b)
      (r.naturality (SimplexCategory.δ (0 : Fin 2)))
    have h₁ := congrArg (fun m : V ⟶ Y.obj ⦋1⦌ => m.hom b)
      (r.naturality (SimplexCategory.δ (1 : Fin 2)))
    exact h₀.symm.trans h₁
  have surj (b : V) : ∃ x : X.obj ⦋0⦌, differential X 0 x = 0 ∧
      (p.app ⦋0⦌).hom x = y b := by
    obtain ⟨x, hx, h⟩ := hp.2.1 0 _ (hy b)
    exact ⟨x, hx, sub_eq_zero.mp h⟩
  choose x hx hpx using surj
  have inj {a b : X.obj ⦋0⦌} (ha : differential X 0 a = 0)
      (hb : differential X 0 b = 0) (h : (p.app ⦋0⦌).hom a = (p.app ⦋0⦌).hom b) :
      a = b := by
    apply sub_eq_zero.mp
    exact hp.2.2 0 (a - b) (by rw [differential_sub, ha, hb, sub_zero])
      (by change (p.app ⦋0⦌).hom (a - b) = 0; rw [map_sub, h, sub_self])
  have hc (t : X.obj ⦋0⦌) (ht : differential X 0 t = 0) (b : V)
      (hb : (p.app ⦋0⦌).hom t = y b) : t = x b := inj ht (hx b) (hb.trans (hpx b).symm)
  have closed₁ (a b : X.obj ⦋0⦌) (ha : differential X 0 a = 0)
      (hb : differential X 0 b = 0) : differential X 0 (a * b) = 0 := by
    apply (degree_zero_cycle _).mpr
    simp only [map_mul, (degree_zero_cycle a).mp ha, (degree_zero_cycle b).mp hb]
  have closed₂ (a b : X.obj ⦋0⦌) (ha : differential X 0 a = 0)
      (hb : differential X 0 b = 0) : differential X 0 (a + b) = 0 := by
    apply (degree_zero_cycle _).mpr
    simp only [map_add, (degree_zero_cycle a).mp ha, (degree_zero_cycle b).mp hb]
  let lift₀ : V →ₐ[k] X.obj ⦋0⦌ :=
    { toFun := x
      map_one' := (hc 1 ((degree_zero_cycle _).mpr (by simp)) 1 (by simp [y])).symm
      map_mul' a b := (hc _ (closed₁ _ _ (hx a) (hx b)) _ (by simp [hpx, y])).symm
      map_zero' := (hc 0 (differential_zero X 0) 0 (by simp [y])).symm
      map_add' a b := (hc _ (closed₂ _ _ (hx a) (hx b)) _ (by simp [hpx, y])).symm
      commutes' a := (hc _ ((degree_zero_cycle _).mpr (by simp)) _ (by simp [y])).symm }
  let lift : (constAlg k).obj V ⟶ X :=
    { app := fun t => CommAlgCat.ofHom (((X.map (SimplexCategory.const ⦋0⦌ t 0)).hom).comp lift₀)
      naturality := by
        intro a b g
        apply CommAlgCat.hom_ext
        ext v
        change (X.map (SimplexCategory.const ⦋0⦌ b 0)).hom (x v) =
          (X.map g).hom ((X.map (SimplexCategory.const ⦋0⦌ a 0)).hom (x v))
        rw [← CommAlgCat.comp_apply, ← X.map_comp, SimplexCategory.const_comp]
        exact (vertex_independence (hx v) b _).symm }
  refine CommSq.HasLift.mk' { l := lift, fac_left := ?_, fac_right := ?_ }
  · apply CosimplicialObject.hom_ext
    intro t
    apply CommAlgCat.hom_ext
    ext a
    have e₀ : x (i.hom a) = (l.app ⦋0⦌).hom a := by
      symm
      apply hc
      · apply (degree_zero_cycle _).mpr
        have h (j : Fin 2) := congrArg (fun m : U ⟶ X.obj ⦋1⦌ => m.hom a)
          (l.naturality (SimplexCategory.δ j))
        exact (h 0).symm.trans (h 1)
      · exact congrArg (fun f : (constAlg k).obj U ⟶ Y => (f.app ⦋0⦌).hom a) sq.w
    change (X.map (SimplexCategory.const ⦋0⦌ t 0)).hom (x (i.hom a)) = (l.app t).hom a
    rw [e₀]
    exact (congrArg (fun m : U ⟶ X.obj t => m.hom a)
      (l.naturality (SimplexCategory.const ⦋0⦌ t 0))).symm
  · apply CosimplicialObject.hom_ext
    intro t
    apply CommAlgCat.hom_ext
    ext b
    change (p.app t).hom ((X.map (SimplexCategory.const ⦋0⦌ t 0)).hom (x b)) =
      (r.app t).hom b
    rw [← CommAlgCat.comp_apply, p.naturality, CommAlgCat.comp_apply, hpx]
    exact (congrArg (fun m : V ⟶ Y.obj t => m.hom b)
      (r.naturality (SimplexCategory.const ⦋0⦌ t 0))).symm

/-! The two square-zero ideals are even-sum integer vectors and zero-sum vectors
over the field with two elements. A simplex map sends a vector forward by summing
coefficients over each fiber. -/

abbrev F₂ := ZMod 2

def intUnop : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := mul_comm _ _

local instance : Module ℤᵐᵒᵖ F₂ := Module.compHom F₂ intUnop

local instance : IsCentralScalar ℤ F₂ := ⟨fun _ _ => rfl⟩
abbrev Vert (M : Type) [Zero M] (t : SimplexCategory) := Fin (t.len + 1) →₀ M

variable {M : Type} [AddCommGroup M]

def vmap {s t : SimplexCategory} (p : s ⟶ t) : Vert M s →ₗ[ℤ] Vert M t :=
  Finsupp.lmapDomain M ℤ p.toOrderHom

def total (t : SimplexCategory) : Vert M t →ₗ[ℤ] M :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

lemma total_vmap {s t : SimplexCategory} (p : s ⟶ t) (v : Vert M s) :
    total t (vmap p v) = total s v := by
  suffices (total t).comp (vmap p) = (total s : Vert M s →ₗ[ℤ] M) by
    exact LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro a b
  simp [vmap, total, Finsupp.mapDomain_single, Finsupp.lsum_single]

def cast₂ : ℤ →ₗ[ℤ] F₂ := (Int.castAddHom F₂).toIntLinearMap

def reduce (t : SimplexCategory) : Vert ℤ t →ₗ[ℤ] Vert F₂ t :=
  Finsupp.mapRange.linearMap cast₂

lemma total_reduce (t : SimplexCategory) (v : Vert ℤ t) :
    total t (reduce t v) = cast₂ (total t v) := by
  suffices (total t).comp (reduce t) = cast₂.comp (total t) by
    exact LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro a b
  simp [reduce, total]

def evenVectors (t : SimplexCategory) : Submodule ℤ (Vert ℤ t) :=
  LinearMap.ker (cast₂.comp (total t))

def zeroSum (t : SimplexCategory) : Submodule ℤ (Vert F₂ t) :=
  LinearMap.ker (total t)

def evenMap {s t : SimplexCategory} (p : s ⟶ t) : evenVectors s →ₗ[ℤ] evenVectors t :=
  ((vmap p).comp (evenVectors s).subtype).codRestrict _ fun v =>
    show cast₂ (total t (vmap p v.val)) = 0 by rw [total_vmap]; exact v.property

def zeroMap {s t : SimplexCategory} (p : s ⟶ t) : zeroSum s →ₗ[ℤ] zeroSum t :=
  ((vmap p).comp (zeroSum s).subtype).codRestrict _ fun v =>
    show total t (vmap p v.val) = 0 by rw [total_vmap]; exact v.property

def reduction (t : SimplexCategory) : evenVectors t →ₗ[ℤ] zeroSum t :=
  ((reduce t).comp (evenVectors t).subtype).codRestrict _ fun v =>
    show total t (reduce t v.val) = 0 by rw [total_reduce]; exact v.property

lemma reduction_surjective (t : SimplexCategory) : Function.Surjective (reduction t) := by
  intro v
  obtain ⟨w, hw⟩ := Finsupp.mapRange_surjective (α := Fin (t.len + 1))
    (fun z : ℤ => (z : F₂)) (by simp) ZMod.intCast_surjective v.val
  change reduce t w = v.val at hw
  have h : cast₂ (total t w) = 0 := by rw [← total_reduce, hw]; exact v.property
  exact ⟨⟨w, h⟩, Subtype.ext hw⟩

abbrev source : CAlg ℤ where
  obj t := CommAlgCat.of ℤ (TrivSqZeroExt ℤ (evenVectors t))
  map p := CommAlgCat.ofHom (TrivSqZeroExt.map (evenMap p))
  map_id t := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    simp only [CommAlgCat.hom_ofHom, TrivSqZeroExt.map_inr, CommAlgCat.hom_id]
    congr 1
    apply Subtype.ext
    exact Finsupp.mapDomain_id
  map_comp p q := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_comp, AlgHom.comp_apply,
      TrivSqZeroExt.map_inr]
    congr 1
    apply Subtype.ext
    change Finsupp.mapDomain ((q.toOrderHom : _ → _) ∘ p.toOrderHom) v.val =
      Finsupp.mapDomain q.toOrderHom (Finsupp.mapDomain p.toOrderHom v.val)
    exact Finsupp.mapDomain_comp

abbrev target : CAlg ℤ where
  obj t := CommAlgCat.of ℤ (TrivSqZeroExt ℤ (zeroSum t))
  map p := CommAlgCat.ofHom (TrivSqZeroExt.map (zeroMap p))
  map_id t := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    simp only [CommAlgCat.hom_ofHom, TrivSqZeroExt.map_inr, CommAlgCat.hom_id]
    congr 1
    apply Subtype.ext
    exact Finsupp.mapDomain_id
  map_comp p q := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_comp, AlgHom.comp_apply,
      TrivSqZeroExt.map_inr]
    congr 1
    apply Subtype.ext
    change Finsupp.mapDomain ((q.toOrderHom : _ → _) ∘ p.toOrderHom) v.val =
      Finsupp.mapDomain q.toOrderHom (Finsupp.mapDomain p.toOrderHom v.val)
    exact Finsupp.mapDomain_comp

def f : source ⟶ target where
  app t := CommAlgCat.ofHom (TrivSqZeroExt.map (reduction t))
  naturality {s t} p := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    change TrivSqZeroExt.map (reduction t) (TrivSqZeroExt.map (evenMap p)
      (TrivSqZeroExt.inr v)) =
        TrivSqZeroExt.map (zeroMap p) (TrivSqZeroExt.map (reduction s) (TrivSqZeroExt.inr v))
    simp only [TrivSqZeroExt.map_inr]
    apply congrArg (TrivSqZeroExt.inr (R := ℤ))
    apply Subtype.ext
    exact (Finsupp.mapDomain_mapRange _ _ cast₂ (map_zero cast₂) (map_add cast₂)).symm

def vd (n : ℕ) : Vert M ⦋n⦌ →ₗ[ℤ] Vert M ⦋n + 1⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • vmap (SimplexCategory.δ i)

/-- Delete the coefficient at the first vertex. This contracts the coface complex. -/
def dropVertex (n : ℕ) : Vert M ⦋n + 1⦌ →ₗ[ℤ] Vert M ⦋n⦌ :=
  Finsupp.lsum ℤ (Fin.cases 0 fun i => Finsupp.lsingle i)

@[simp] lemma drop_single_zero (n : ℕ) (x : M) :
    dropVertex n (Finsupp.single 0 x) = 0 := by
  simp [dropVertex, Finsupp.lsum_single]

@[simp] lemma drop_single_succ (n : ℕ) (i : Fin (n + 1)) (x : M) :
    dropVertex n (Finsupp.single i.succ x) = Finsupp.single i x := by
  simp [dropVertex, Finsupp.lsum_single]

lemma drop_coface_zero (n : ℕ) :
    (dropVertex n : Vert M ⦋n + 1⦌ →ₗ[ℤ] _).comp (vmap (SimplexCategory.δ 0)) =
      LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i x
  simp [vmap, Finsupp.mapDomain_single, SimplexCategory.δ]

lemma drop_coface_succ (n : ℕ) (i : Fin (n + 2)) :
    (dropVertex (n + 1) : Vert M ⦋n + 2⦌ →ₗ[ℤ] _).comp (vmap (SimplexCategory.δ i.succ)) =
      (vmap (SimplexCategory.δ i)).comp (dropVertex n) := by
  apply Finsupp.lhom_ext
  intro j x
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [vmap, Finsupp.mapDomain_single, SimplexCategory.δ]
  · simp [vmap, Finsupp.mapDomain_single, SimplexCategory.δ]

lemma drop_d_zero : (dropVertex 0 : Vert M ⦋1⦌ →ₗ[ℤ] _).comp (vd 0) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i x
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [show vd 0 = (vmap (SimplexCategory.δ (0 : Fin 2)) : Vert M ⦋0⦌ →ₗ[ℤ] _) -
      vmap (SimplexCategory.δ (1 : Fin 2)) by simp [vd, Fin.sum_univ_two, sub_eq_add_neg]]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply, vmap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, SimplexCategory.δ_zero_eq_const,
    SimplexCategory.δ_one_eq_const, SimplexCategory.const_apply, drop_single_zero, sub_zero]
  exact drop_single_succ 0 0 x

lemma drop_d_succ (n : ℕ) :
    (dropVertex (n + 1) : Vert M ⦋n + 2⦌ →ₗ[ℤ] _).comp (vd (n + 1)) =
      LinearMap.id - (vd n).comp (dropVertex n) := by
  apply LinearMap.ext
  intro x
  have hd := LinearMap.congr_fun (drop_coface_zero (M := M) (n + 1)) x
  change dropVertex (n + 1) (vmap (SimplexCategory.δ 0) x) = x at hd
  have hs (i : Fin (n + 2)) := LinearMap.congr_fun (drop_coface_succ (M := M) n i) x
  simp only [LinearMap.comp_apply] at hs
  change dropVertex (n + 1) (vd (n + 1) x) = x - vd n (dropVertex n x)
  rw [vd, LinearMap.sum_apply, Fin.sum_univ_succ]
  simp only [LinearMap.smul_apply, Fin.val_zero, pow_zero, one_smul, map_add, map_sum,
    map_zsmul, hd, hs, LinearMap.neg_apply, map_neg, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg, vd, LinearMap.sum_apply]

lemma reduce_drop (n : ℕ) (v : Vert ℤ ⦋n + 1⦌) :
    reduce ⦋n⦌ (dropVertex n v) = dropVertex n (reduce ⦋n + 1⦌ v) := by
  suffices (reduce ⦋n⦌).comp (dropVertex n) = (dropVertex n).comp (reduce ⦋n + 1⦌) by
    exact LinearMap.congr_fun this v
  apply Finsupp.lhom_ext
  intro i x
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [reduce]
  · simp [reduce]

lemma source_d_snd (n : ℕ) (x : source.obj ⦋n⦌) :
    (differential source n x).snd.val = vd n x.snd.val := by
  change TrivSqZeroExt ℤ (evenVectors ⦋n⦌) at x
  let proj := (evenVectors ⦋n + 1⦌).subtype.comp (TrivSqZeroExt.sndHom ℤ (evenVectors ⦋n + 1⦌))
  change proj (differential source n x) = _
  have h (i : Fin (n + 2)) :
      proj ((source.δ i).hom x) = vmap (SimplexCategory.δ i) x.snd.val := by
    change (TrivSqZeroExt.map (evenMap (SimplexCategory.δ i)) x).snd.val = _
    rw [TrivSqZeroExt.snd_map]
    rfl
  unfold differential
  change proj (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (TrivSqZeroExt.map (evenMap (SimplexCategory.δ i))) x) = _
  rw [map_sum]
  simp only [vd, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun z : Vert ℤ ⦋n + 1⦌ => (-1 : ℤ) ^ (i : ℕ) • z) (h i)

lemma f_surjective (n : ℕ) : Function.Surjective (f.app ⦋n⦌).hom := by
  intro y
  change TrivSqZeroExt ℤ (zeroSum ⦋n⦌) at y
  obtain ⟨v, hv⟩ := reduction_surjective ⦋n⦌ y.snd
  refine ⟨(TrivSqZeroExt.inl y.fst : TrivSqZeroExt ℤ (evenVectors ⦋n⦌)) +
    TrivSqZeroExt.inr v, ?_⟩
  change TrivSqZeroExt.map (reduction ⦋n⦌) _ = y
  rw [map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, hv,
    TrivSqZeroExt.inl_fst_add_inr_snd_eq]

def KernelBoundary {A B : CAlg k} (p : A ⟶ B) (n : ℕ) : A.obj ⦋n⦌ → Prop :=
  match n with
  | 0 => fun x => x = 0
  | n + 1 => fun x => ∃ z : A.obj ⦋n⦌, differential A n z = x ∧ (p.app ⦋n⦌).hom z = 0

lemma f_kernel_exact (n : ℕ) (x : source.obj ⦋n⦌)
    (hx : differential source n x = 0) (hf : (f.app ⦋n⦌).hom x = 0) :
    KernelBoundary f n x := by
  change TrivSqZeroExt ℤ (evenVectors ⦋n⦌) at x
  have hfst : x.fst = 0 := by
    have hh := congrArg (fun z : TrivSqZeroExt ℤ (zeroSum ⦋n⦌) => z.fst) hf
    change (TrivSqZeroExt.map (reduction ⦋n⦌) x).fst = 0 at hh
    rwa [TrivSqZeroExt.fst_map] at hh
  have hred : reduce ⦋n⦌ x.snd.val = 0 := by
    have hh := congrArg (fun z : TrivSqZeroExt ℤ (zeroSum ⦋n⦌) => z.snd.val) hf
    change (TrivSqZeroExt.map (reduction ⦋n⦌) x).snd.val = 0 at hh
    rw [TrivSqZeroExt.snd_map] at hh
    exact hh
  have hd : vd n x.snd.val = 0 := (source_d_snd n x).symm.trans
    (congrArg (fun z : TrivSqZeroExt ℤ (evenVectors ⦋n + 1⦌) => z.snd.val) hx)
  cases n with
  | zero =>
    have h := LinearMap.congr_fun (drop_d_zero (M := ℤ)) x.snd.val
    change dropVertex 0 (vd 0 x.snd.val) = x.snd.val at h
    rw [hd, map_zero] at h
    change x = 0
    exact TrivSqZeroExt.ext hfst (Subtype.ext h.symm)
  | succ n =>
    have hr : reduce ⦋n⦌ (dropVertex n x.snd.val) = 0 := by
      rw [reduce_drop, hred, map_zero]
    have he : cast₂ (total ⦋n⦌ (dropVertex n x.snd.val)) = 0 := by
      rw [← total_reduce, hr, map_zero]
    let u : evenVectors ⦋n⦌ := ⟨dropVertex n x.snd.val, he⟩
    refine ⟨TrivSqZeroExt.inr u, ?_, ?_⟩
    apply TrivSqZeroExt.ext
    · rw [hfst]
      change (TrivSqZeroExt.fstHom ℤ ℤ (evenVectors ⦋n + 1⦌))
        (differential source n (TrivSqZeroExt.inr u)) = 0
      unfold differential
      change (TrivSqZeroExt.fstHom ℤ ℤ (evenVectors ⦋n + 1⦌)) (∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • (TrivSqZeroExt.map (evenMap (SimplexCategory.δ i)))
          (TrivSqZeroExt.inr u)) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_zsmul]
      change (-1 : ℤ) ^ (j : ℕ) •
        (TrivSqZeroExt.map (evenMap (SimplexCategory.δ j)) (TrivSqZeroExt.inr u)).fst = 0
      rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inr, smul_zero]
    · apply Subtype.ext
      rw [source_d_snd n (TrivSqZeroExt.inr u)]
      have h := LinearMap.congr_fun (drop_d_succ (M := ℤ) n) x.snd.val
      change dropVertex (n + 1) (vd (n + 1) x.snd.val) =
        x.snd.val - vd n (dropVertex n x.snd.val) at h
      rw [hd, map_zero] at h
      exact (sub_eq_zero.mp h.symm).symm
    · change TrivSqZeroExt.map (reduction ⦋n⦌) (TrivSqZeroExt.inr u) = 0
      rw [TrivSqZeroExt.map_inr, show reduction ⦋n⦌ u = 0 from Subtype.ext hr,
        TrivSqZeroExt.inr_zero]

lemma weak_of_surj_exact {A B : CAlg k} (p : A ⟶ B)
    (hs : ∀ n : ℕ, Function.Surjective (p.app ⦋n⦌).hom)
    (he : ∀ n (x : A.obj ⦋n⦌), differential A n x = 0 →
      (p.app ⦋n⦌).hom x = 0 → KernelBoundary p n x) : WeakEquivalence p := by
  constructor
  · intro n y hy
    obtain ⟨x, hx⟩ := hs n y
    have hk : (p.app ⦋n + 1⦌).hom (differential A n x) = 0 := by
      rw [differential_naturality, hx, hy]
    obtain ⟨z, hz, hpz⟩ := he (n + 1) (differential A n x) (differential_squared A n x) hk
    refine ⟨x - z, by rw [differential_sub, hz, sub_self], ?_⟩
    rw [map_sub, hx, hpz, sub_zero, sub_self]
    cases n with
    | zero => rfl
    | succ n => exact ⟨0, differential_zero B n⟩
  · intro n x hx h
    cases n with
    | zero => exact he 0 x hx h
    | succ n =>
      obtain ⟨y, hy⟩ := h
      obtain ⟨z, hz⟩ := hs n y
      have hd : differential A (n + 1) (x - differential A n z) = 0 := by
        rw [differential_sub, hx, differential_squared, sub_zero]
      have hp : (p.app ⦋n + 1⦌).hom (x - differential A n z) = 0 := by
        rw [map_sub, differential_naturality, hz, hy, sub_self]
      obtain ⟨w, hw, _⟩ := he (n + 1) _ hd hp
      refine ⟨w + z, ?_⟩
      simp [differential, map_add, smul_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw, sub_add_cancel]

/-- Half the sum detects the chosen degree-zero class after reduction of scalars. -/
def halfTotal (t : SimplexCategory) : evenVectors t →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun v => total t v.val / 2
      map_zero' := by simp
      map_add' a b := by
        have ha : (2 : ℤ) ∣ total t a.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp a.property
        have hb : (2 : ℤ) ∣ total t b.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp b.property
        change total t (a.val + b.val) / 2 = total t a.val / 2 + total t b.val / 2
        rw [map_add]
        have h₁ := Int.ediv_mul_cancel ha
        have h₂ := Int.ediv_mul_cancel hb
        omega }

abbrev DetectRing := TrivSqZeroExt F₂ F₂

def detector (t : SimplexCategory) : TrivSqZeroExt ℤ (evenVectors t) →ₐ[ℤ] DetectRing :=
  let g : evenVectors t →ₗ[ℤ] DetectRing :=
    (TrivSqZeroExt.inrHom F₂ F₂).restrictScalars ℤ ∘ₗ cast₂ ∘ₗ halfTotal t
  TrivSqZeroExt.lift (Algebra.ofId ℤ DetectRing) g
    (by
      intro a b
      change (TrivSqZeroExt.inr _ : DetectRing) * TrivSqZeroExt.inr _ = 0
      exact TrivSqZeroExt.inr_mul_inr F₂ _ _)
    (by intro r v; rw [map_smul, Algebra.smul_def, Algebra.ofId_apply])
    (by
      intro r v
      rw [op_smul_eq_smul, mul_comm, map_smul, Algebra.smul_def, Algebra.ofId_apply])

def observe : source ⟶ (constAlg ℤ).obj (CommAlgCat.of ℤ DetectRing) where
  app t := CommAlgCat.ofHom (detector t)
  naturality {s t} p := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro v
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply, Functor.const_obj_map]
    change detector _ (TrivSqZeroExt.map (evenMap p) (TrivSqZeroExt.inr v)) =
      detector _ (TrivSqZeroExt.inr v)
    rw [TrivSqZeroExt.map_inr]
    simp only [detector, TrivSqZeroExt.lift_apply_inr]
    change (TrivSqZeroExt.inr (cast₂ (total t (vmap p v.val) / 2)) : DetectRing) =
      TrivSqZeroExt.inr (cast₂ (total s v.val / 2))
    rw [total_vmap]

def unitSource : (constAlg ℤ).obj (CommAlgCat.of ℤ ℤ) ⟶ source where
  app t := CommAlgCat.ofHom (Algebra.ofId ℤ _)
  naturality {s t} p := by
    apply CommAlgCat.hom_ext
    ext

def from₂ : (constAlg ℤ).obj (CommAlgCat.of ℤ F₂) ⟶
    (constAlg ℤ).obj (CommAlgCat.of ℤ DetectRing) :=
  (constAlg ℤ).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom ℤ F₂ F₂))

def mod₂ : (constAlg ℤ).obj (CommAlgCat.of ℤ ℤ) ⟶ (constAlg ℤ).obj (CommAlgCat.of ℤ F₂) :=
  (constAlg ℤ).map (CommAlgCat.ofHom (Algebra.ofId ℤ F₂))

def witnessVector : evenVectors ⦋0⦌ :=
  ⟨Finsupp.single 0 2, by
    change cast₂ (total ⦋0⦌ (Finsupp.single 0 2)) = 0
    simpa [total, Finsupp.lsum_single, cast₂] using (show (2 : F₂) = 0 by decide)⟩

def witness : source.obj ⦋0⦌ := TrivSqZeroExt.inr witnessVector

lemma witness_reduce : (f.app ⦋0⦌).hom witness = 0 := by
  change TrivSqZeroExt.map (reduction ⦋0⦌) (TrivSqZeroExt.inr witnessVector) = 0
  rw [TrivSqZeroExt.map_inr, ← TrivSqZeroExt.inr_zero]
  congr 1
  apply Subtype.ext
  change reduce ⦋0⦌ (Finsupp.single 0 2) = 0
  simp [reduce, cast₂, show (2 : F₂) = 0 by decide]

lemma witness_detect : (observe.app ⦋0⦌).hom witness ≠ 0 := by
  intro h
  have hh := congrArg TrivSqZeroExt.snd h
  change (detector ⦋0⦌ (TrivSqZeroExt.inr witnessVector)).snd = 0 at hh
  simp only [detector, TrivSqZeroExt.lift_apply_inr] at hh
  change cast₂ (total ⦋0⦌ (Finsupp.single 0 2) / 2) = 0 at hh
  have hone : cast₂ (total ⦋0⦌ (Finsupp.single 0 2) / 2) = 1 := by
    simp [total, Finsupp.lsum_single, cast₂]
  exact one_ne_zero (hone.symm.trans hh)

def gapVector : evenVectors ⦋1⦌ :=
  ⟨Finsupp.single 1 1 - Finsupp.single 0 1, by
    change cast₂ (total ⦋1⦌ (Finsupp.single 1 1 - Finsupp.single 0 1)) = 0
    rw [map_sub]; simp [total, Finsupp.lsum_single]⟩

lemma witness_diff :
    differential source 0 witness = (2 : source.obj ⦋1⦌) *
      (show source.obj ⦋1⦌ from TrivSqZeroExt.inr gapVector) := by
  have h₀ : (source.δ (0 : Fin 2)).hom witness =
      TrivSqZeroExt.inr (evenMap (SimplexCategory.δ (0 : Fin 2)) witnessVector) :=
    TrivSqZeroExt.map_inr _ _
  have h₁ : (source.δ (1 : Fin 2)).hom witness =
      TrivSqZeroExt.inr (evenMap (SimplexCategory.δ (1 : Fin 2)) witnessVector) :=
    TrivSqZeroExt.map_inr _ _
  rw [degree_zero_diff, h₀, h₁, ← TrivSqZeroExt.inr_sub]
  change TrivSqZeroExt.inr _ = TrivSqZeroExt.inl (2 : ℤ) * TrivSqZeroExt.inr gapVector
  rw [TrivSqZeroExt.inl_mul_inr]
  congr 1
  apply Subtype.ext
  simp [evenMap, vmap, witnessVector, gapVector, Finsupp.mapDomain_single, smul_sub,
    SimplexCategory.δ_zero_eq_const, SimplexCategory.δ_one_eq_const]

lemma not_left_proper :
    ¬ (type_of% @OMA.S_mo_36802.main) := by
  intro h
  let A : CAlg ℤ := pushout (C := CAlg ℤ) mod₂ unitSource
  let B : CAlg ℤ := pushout (C := CAlg ℤ) mod₂ (unitSource ≫ f)
  let a : source ⟶ A := pushout.inr (C := CAlg ℤ) mod₂ unitSource
  let b : target ⟶ B := pushout.inr (C := CAlg ℤ) mod₂ (unitSource ≫ f)
  let lS := pushout.inl (C := CAlg ℤ) mod₂ unitSource
  let lT := pushout.inl (C := CAlg ℤ) mod₂ (unitSource ≫ f)
  have ds : mod₂ ≫ from₂ = unitSource ≫ observe := by
    apply CosimplicialObject.hom_ext
    intro t
    apply CommAlgCat.hom_ext
    ext
  have hs : IsPushout mod₂ unitSource lS a :=
    IsPushout.of_hasPushout (C := CAlg ℤ) mod₂ unitSource
  have ht : IsPushout mod₂ (unitSource ≫ f) lT b :=
    IsPushout.of_hasPushout (C := CAlg ℤ) mod₂ (unitSource ≫ f)
  let o : A ⟶ (constAlg ℤ).obj (CommAlgCat.of ℤ DetectRing) := hs.desc from₂ observe ds
  have dp : mod₂ ≫ lT = unitSource ≫ (f ≫ b) :=
    ht.w.trans (Category.assoc _ _ _)
  let j : A ⟶ B := hs.desc lT (f ≫ b) dp
  have hj : a ≫ j = f ≫ b := hs.inr_desc _ _ _
  have hl : lS ≫ j = lT := hs.inl_desc _ _ _
  have htop : IsPushout (C := CAlg ℤ) mod₂ (unitSource ≫ f) (lS ≫ j) b :=
    hl.symm ▸ ht
  have hpo : IsPushout a f j b := htop.of_top hj hs
  have hc : (TrivialFibration (k := ℤ)).llp a :=
    MorphismProperty.of_isPushout hs.flip (const_has_llp _)
  have hw : WeakEquivalence f := weak_of_surj_exact f f_surjective f_kernel_exact
  have hwj := h ℤ a f b j hc hw hpo
  let w : A.obj ⦋0⦌ := (a.app ⦋0⦌).hom witness
  have ha₂ : (a.app ⦋1⦌).hom (2 : source.obj ⦋1⦌) = 0 := by
    have e := congrArg
      (fun m : (constAlg ℤ).obj (CommAlgCat.of ℤ ℤ) ⟶ A => (m.app ⦋1⦌).hom (2 : ℤ)) hs.w
    change (lS.app ⦋1⦌).hom (2 : F₂) =
      (a.app ⦋1⦌).hom (2 : source.obj ⦋1⦌) at e
    rw [show (2 : F₂) = 0 by decide, map_zero] at e
    exact e.symm
  have hcycle : differential A 0 w = 0 := by
    change differential A 0 ((a.app ⦋0⦌).hom witness) = 0
    rw [← differential_naturality, witness_diff, map_mul, ha₂, zero_mul]
  have himage : (j.app ⦋0⦌).hom w = 0 := by
    have e := congrArg (fun m : source ⟶ B => (m.app ⦋0⦌).hom witness) hj
    change (j.app ⦋0⦌).hom w = (b.app ⦋0⦌).hom ((f.app ⦋0⦌).hom witness) at e
    rwa [witness_reduce, map_zero] at e
  have hz : w = 0 := hwj.2 0 w hcycle himage
  have ho : a ≫ o = observe := hs.inr_desc _ _ _
  have e := congrArg (fun m : source ⟶ _ => (m.app ⦋0⦌).hom witness) ho
  change (o.app ⦋0⦌).hom w = (observe.app ⦋0⦌).hom witness at e
  rw [hz, map_zero] at e
  exact witness_detect e.symm

end

end OMA.P_mo_36802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_36802.main) :=
  OMA.P_mo_36802.not_left_proper
