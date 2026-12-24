import OMAStatements.S_mo_503914

/-!
Source: https://mathoverflow.net/questions/503914
Credit: @Cameron-Lyons (Codex)

For a component generic point, the corresponding prime in the tensor
product of the two residue fields over the third is minimal. Use a transcendence
basis on one side, then flat base change and algebraicity to compute
dimension on every minimal prime. Compare the residue fields on Spec
and the pullback using the two maps in opposite directions. Finally
eliminate the matching equations in the weighted example without
dividing by the radial parameter, and test minimality in its chart.
-/

namespace OMA.S_mo_503914
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme

/-- No proper generization, i.e. the generic point of an irreducible component. -/
def generic {X : Scheme.{0}} (x : X) := ∀ y : X, y ⤳ x → y = x

section
variable {m e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

def Forms.chart (b : Forms m e) (a : R) (x : Fin (m+1) → R)
    (y : Fin (e+2) → R) (t : R) : Prop := ∀ i, t * b.factor i a x y t = 0

/-- A nonvanishing condition and a solvability condition at the chosen y-axis. The second requires the
normalized linear system there to have a solution. -/
def Forms.axes (b : Forms m e) : Prop :=
  b.L 0 none none ≠ 0 ∧
    ∃ x : Fin (m+1) → ℂ, ∀ i, b.lin i (unitChart x) (unitChart (0 : Fin (e+2) → ℂ)) = 0

end

/-- A minimal prime of a flat algebra over a domain contracts to zero. -/
lemma flat_min (B C : Type) [CommRing B] [IsDomain B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (p : Ideal C) (hp : p ∈ minimalPrimes C) :
    Function.Injective (algebraMap B (C ⧸ p)) := by
  have : p.IsPrime := hp.1.1
  have h : p.under B = ⊥ := by
    obtain ⟨q,hq,hq',hl⟩ := Ideal.exists_ideal_le_liesOver_of_le p (bot_le : (⊥ : Ideal B) ≤ p.under B)
    have he : p = q := le_antisymm (hp.2 ⟨hq',bot_le⟩ hq) hq
    rw [he, ← hl.over]
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [IsScalarTower.algebraMap_apply B C, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact (show x ∈ (⊥ : Ideal B) from h ▸ (show x ∈ p.under B from hx))

lemma field_flat (A V : Type) [CommRing A] [IsDomain A] [Field V] [Algebra A V]
    [FaithfulSMul A V] : Module.Flat A V := by
  let := FractionRing.liftAlgebra A V
  have := FractionRing.isScalarTower_liftAlgebra A V
  exact Module.Flat.trans A (FractionRing A) V

lemma dim_flat_algebraic (k B C : Type) [Field k] [CommRing B] [IsDomain B]
    [CommRing C] [Algebra k B] [Algebra B C] [Algebra k C] [IsScalarTower k B C]
    [Module.Flat B C] [Algebra.IsAlgebraic B C] (p : Ideal C) (hp : p ∈ minimalPrimes C) :
    Algebra.trdeg k (C ⧸ p) = Algebra.trdeg k B := by
  have : p.IsPrime := hp.1.1
  have : FaithfulSMul B (C ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective B (C ⧸ p)).mpr (flat_min B C p hp)
  have : Algebra.IsAlgebraic B (C ⧸ p) := by
    constructor
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Algebra.IsAlgebraic.isAlgebraic (R := B) x).algebraMap
  rw [← trdeg_add_eq k B, trdeg_eq_zero (R := B), add_zero]

lemma transfer_min {k W T : Type} [Field k] [CommRing W] [CommRing T]
    [Algebra k W] [Algebra k T] (e : W ≃ₐ[k] T) (p : Ideal T) (hp : p ∈ minimalPrimes T) :
    ∃ q ∈ minimalPrimes W, Algebra.trdeg k (T ⧸ p) = Algebra.trdeg k (W ⧸ q) := by
  refine ⟨p.comap e.toRingEquiv.toRingHom, ?_, ?_⟩
  · have h := Ideal.minimalPrimes_comap_of_surjective (f := e.toRingEquiv.toRingHom)
      e.surjective (I := ⊥) hp
    rw [Ideal.comap_bot_of_injective e.toRingEquiv.toRingHom e.injective] at h
    exact h
  · exact (Ideal.quotientEquivAlg (R₁ := k) _ _ e
      (Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective p).symm).trdeg_eq.symm

section

/-- Over the left field, every component has the dimension of the right field
over the original field. There is no assumption of geometric integrality. -/
lemma tensor_dim (F U V : Type) [Field F] [Field U] [Field V]
    [Algebra F U] [Algebra F V] (p : Ideal (U ⊗[F] V)) (hp : p ∈ minimalPrimes _) :
    Algebra.trdeg U ((U ⊗[F] V) ⧸ p) = Algebra.trdeg F V := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F V
  let A := Algebra.adjoin F (Set.range ((↑) : t → V))
  let B := U ⊗[F] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[U] MvPolynomial t U :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) ht.1.aevalEquiv.symm).trans
      MvPolynomial.scalarRTensorAlgEquiv
  have : IsDomain B := Function.Injective.isDomain e e.injective
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Algebra.TensorProduct.includeRight_injective (algebraMap F U).injective)
  have : Module.Flat A V := field_flat A V
  have : Algebra.IsAlgebraic A V := ht.isAlgebraic
  let d := Algebra.IsPushout.cancelBaseChangeAlg F U A B V
  obtain ⟨q,hq,h⟩ := transfer_min d p hp
  rw [h, dim_flat_algebraic U B _ q hq, e.trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id, ht.cardinalMk_eq_trdeg]

end

lemma degree_add {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hA : IsField A) (hB : IsField B) [IsDomain C] :
    degree (f ≫ g) = degree f + degree g := by
  let : Field A := hA.toField
  let : Field B := hB.toField
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq fun _ => rfl
  exact (trdeg_add_eq A B (A := C)).symm

lemma degree_le {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (h : Function.Injective g.hom) :
    degree f ≤ degree (f ≫ g) := by
  let := f.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  let u : B →ₐ[A] C := { g.hom with commutes' := fun _ => rfl }
  exact trdeg_le_of_injective u h

lemma dimAt_comp {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    dimAt (f ≫ g) x = dimAt g (f x) + dimAt f x := by
  unfold dimAt
  rw [Scheme.residueFieldMap_comp]
  exact degree_add _ _ (Field.toIsField _) (Field.toIsField _)

lemma field_push_dim {F U V T : CommRingCat.{0}}
    (f : F ⟶ U) (g : F ⟶ V) (u : U ⟶ T) (v : V ⟶ T)
    (hF : IsField F) (hU : IsField U) (hV : IsField V)
    (h : CategoryTheory.IsPushout f g u v) (p : Ideal T) (hp : p ∈ minimalPrimes T) :
    degree (u ≫ CommRingCat.ofHom (Ideal.Quotient.mk p)) = degree g := by
  let : Field F := hF.toField
  let : Field U := hU.toField
  let : Field V := hV.toField
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := u.hom.toAlgebra
  let c := CommRingCat.isPushout_tensorProduct F U V
  let i := c.isoIsPushout U V h
  let e : U ⊗[F] V ≃ₐ[U] T :=
    { i.commRingCatIsoToRingEquiv with
      commutes' := fun a => congr($(c.inl_isoIsPushout_hom U V h) a) }
  obtain ⟨q,hq,hq'⟩ := transfer_min e p hp
  exact hq'.trans (tensor_dim F U V q hq)

lemma degree_ker {A T L : CommRingCat.{0}} (u : A ⟶ T) (v : T ⟶ L) :
    degree (u ≫ CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker v.hom))) ≤ degree (u ≫ v) := by
  exact degree_le (u ≫ CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker v.hom)))
    (CommRingCat.ofHom v.hom.kerLift) v.hom.kerLift_injective

lemma degree_res {A T : CommRingCat.{0}} (u : A ⟶ T) (hA : IsField A)
    (p : Ideal T) [p.IsPrime] :
    degree (u ≫ CommRingCat.ofHom (algebraMap T p.ResidueField)) =
      degree (u ≫ CommRingCat.ofHom (Ideal.Quotient.mk p)) := by
  let : Field A := hA.toField
  let := u.hom.toAlgebra
  change Algebra.trdeg A p.ResidueField = Algebra.trdeg A (T ⧸ p)
  have : FaithfulSMul (T ⧸ p) p.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic (T ⧸ p) p.ResidueField := by
    constructor
    intro x
    exact (IsFractionRing.isAlgebraic_iff _ p.ResidueField p.ResidueField).mpr
      (Algebra.IsAlgebraic.isAlgebraic _)
  rw [← trdeg_add_eq A (T ⧸ p), trdeg_eq_zero (R := T ⧸ p), add_zero]

section
open Scheme.Pullback
variable {X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}

lemma minimal_above (t : ↑(pullback f g)) (ht : generic t) :
    (SpecOfPoint t).asIdeal ∈ minimalPrimes (Triplet.ofPoint t).tensor := by
  let T := Triplet.ofPoint t
  let p := SpecOfPoint t
  refine ⟨⟨p.isPrime, bot_le⟩, ?_⟩
  intro q hq h
  let v : Spec T.tensor := ⟨q,hq.1⟩
  have hs : v ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).mp h
  have he : T.SpecTensorTo v = T.SpecTensorTo p := by
    apply (ht _ ?_).trans (SpecTensorTo_SpecOfPoint t).symm
    exact (hs.map T.SpecTensorTo.continuous).trans
      (specializes_of_eq (SpecTensorTo_SpecOfPoint t))
  have hpair : (⟨T,v⟩ : Σ s : Triplet f g, Spec s.tensor) = ⟨T,p⟩ :=
    carrierEquiv.symm.injective he
  exact (show p.asIdeal = v.asIdeal by rw [eq_of_heq (Sigma.mk.inj hpair).2]).le

end

section
open Scheme.Pullback
variable {X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}

lemma via_spec {T : CommRingCat.{0}} {r : Y ⟶ X} {t : Y}
    (a : Spec T ⟶ Y) (u : X.residueField (r t) ⟶ T)
    (p : PrimeSpectrum T) (he : a p = t)
    (hc : a ≫ r = Spec.map u ≫ X.fromSpecResidueField (r t)) :
    dimAt r t ≤ degree (u ≫ CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal)) := by
  subst t
  let l := a.residueFieldMap p ≫ (Spec.residueFieldIso T p).hom
  have eq : r.residueFieldMap (a p) ≫ l = u ≫ CommRingCat.ofHom (algebraMap T p.asIdeal.ResidueField) := by
    apply Spec.map_inj.mp
    apply (cancel_mono (X.fromSpecResidueField (r (a p)))).mp
    dsimp only [l]
    simp only [Spec.map_comp, Category.assoc, Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    erw [Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc a p r, hc,
      ← Spec.map_residueFieldIso_inv_eq_fromSpecResidueField T p]
    simp only [Category.assoc, ← Spec.map_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  have h := degree_le (r.residueFieldMap (a p)) l l.hom.injective
  rw [eq] at h
  exact h.trans_eq (degree_res u (Field.toIsField _) p.asIdeal)

/-- The residue field at the tensor prime and that at the point of the
fiber product give identical transcendence degrees. -/
lemma projection_degree (t : ↑(pullback f g)) :
    dimAt (pullback.fst f g) t =
      degree ((Triplet.ofPoint t).tensorInl ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (SpecOfPoint t).asIdeal)) := by
  let T := Triplet.ofPoint t
  let p := SpecOfPoint t
  let k := (pullback.fst f g).residueFieldMap t
  have hk : T.tensorInl ≫ ofPointTensor t = k := by
    exact pushout.inl_desc _ _ _
  apply le_antisymm
  · exact via_spec T.SpecTensorTo T.tensorInl p (SpecTensorTo_SpecOfPoint t)
      T.specTensorTo_fst
  · have h := degree_ker T.tensorInl (ofPointTensor t)
    rw [hk] at h
    exact h

end

section
open Scheme.Pullback
variable {X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}

lemma degree_reindex {a b : S} (h : a = b) {T : CommRingCat.{0}} (u : S.residueField a ⟶ T) :
    degree ((S.residueFieldCongr h).inv ≫ u) = degree u := by
  subst b
  rw [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp]

lemma relative_formula (t : ↑(pullback f g)) (ht : generic t) :
    dimAt (pullback.fst f g) t = dimAt g (pullback.snd f g t) := by
  let T := Triplet.ofPoint t
  have h := field_push_dim
    ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
    ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)
    T.tensorInl T.tensorInr (Field.toIsField _) (Field.toIsField _)
    (Field.toIsField _) (.of_hasPushout _ _) _ (minimal_above t ht)
  exact (projection_degree t).trans (h.trans (degree_reindex _ _))

lemma dimension_formula {Z : Scheme.{0}} (π : S ⟶ Z) (t : ↑(pullback f g)) (ht : generic t) :
    dimAt (pullback.fst f g ≫ (f ≫ π)) t + dimAt π (f (pullback.fst f g t)) =
      dimAt (f ≫ π) (pullback.fst f g t) + dimAt (g ≫ π) (pullback.snd f g t) := by
  have e : f (pullback.fst f g t) = g (pullback.snd f g t) :=
    congr($(pullback.condition (f := f) (g := g)) t)
  rw [dimAt_comp, relative_formula t ht, dimAt_comp g, e, add_assoc, add_comm (dimAt g _)]
end

section
variable {P : Scheme.{0}}

lemma no_generization (t : P) {C : Set P} (ht : IsGenericPoint t C)
    (hc : C ∈ irreducibleComponents P) : generic t := by
  intro u hu
  have htc := ht.def
  have hsub : C ⊆ closure {u} := htc ▸ specializes_iff_closure_subset.mp hu
  have hu' : IsGenericPoint u C := Set.Subset.antisymm
    (hc.2 isIrreducible_singleton.closure hsub) hsub
  exact hu'.eq ht

lemma graph_component {W : Set P} (ho : IsOpen W) (hw : IsIrreducible W) :
    closure W ∈ irreducibleComponents P := by
  obtain ⟨C,hc,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible W hw
  have ht := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  obtain ⟨x,hx⟩ := hw.nonempty
  have htc := (ht.mem_open_set_iff ho).mpr ⟨x,hsub hx,hx⟩
  have hle : C ⊆ closure W := ht.def ▸ closure_mono (Set.singleton_subset_iff.mpr htc)
  rw [Set.Subset.antisymm hle (hc.2 hw.closure hle)] at hc
  exact hc

lemma dense_projection {C W : Set P} {X : Scheme.{0}} (f : P ⟶ X)
    (h : W ⊆ C) (hd : Dense (f '' W)) {t : P} (ht : IsGenericPoint t C) :
    IsGenericPoint (f t) Set.univ := by
  have hh : Dense (f '' C) := hd.mono (Set.image_mono h)
  exact hh.closure_eq ▸ ht.image f.continuous

end

section
variable {X Y S Z : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (π : S ⟶ Z)

/-- Use a common open set of isomorphism. The hypotheses on the open
part just record irreducibility and dominance of its three projections.
On the complement each side has codimension at least two. -/
lemma small_case (n : ℕ) (U : Set S) (ho : IsOpen U)
    (hir : IsIrreducible ((pullback.fst f g ≫ f) ⁻¹' U))
    (hx : Dense (pullback.fst f g '' ((pullback.fst f g ≫ f) ⁻¹' U)))
    (hy : Dense (pullback.snd f g '' ((pullback.fst f g ≫ f) ⁻¹' U)))
    (hs : Dense ((pullback.fst f g ≫ f) '' ((pullback.fst f g ≫ f) ⁻¹' U)))
    (dx : ∀ x, IsGenericPoint x Set.univ → dimAt (f ≫ π) x = n)
    (dy : ∀ y, IsGenericPoint y Set.univ → dimAt (g ≫ π) y = n)
    (ds : ∀ s, IsGenericPoint s Set.univ → dimAt π s = n)
    (cx : ∀ x, f x ∉ U → dimAt (f ≫ π) x ≤ ↑(n-2))
    (cy : ∀ y, g y ∉ U → dimAt (g ≫ π) y ≤ ↑(n-2))
    (C : Set ↑(pullback f g)) (hc : C ∈ irreducibleComponents ↑(pullback f g))
    (t : ↑(pullback f g)) (ht : IsGenericPoint t C) :
    let W := ((pullback.fst f g ≫ f) ⁻¹' U)
    let D := dimAt (pullback.fst f g ≫ (f ≫ π)) t
    closure W ∈ irreducibleComponents ↑(pullback f g) ∧
      ((C = closure W ∧ D = n) ∨
        (Disjoint C W ∧ D + dimAt π (f (pullback.fst f g t)) ≤ ↑(2*(n-2)))) := by
  intro W D
  have hw : IsOpen W := ho.preimage (pullback.fst f g ≫ f).continuous
  have hdim := dimension_formula π t (no_generization t ht hc)
  refine ⟨graph_component hw hir, ?_⟩
  by_cases h : t ∈ W
  · have hsub : C ⊆ closure W := ht.def ▸ closure_mono (Set.singleton_subset_iff.mpr h)
    have he := Set.Subset.antisymm hsub (hc.2 hir.closure hsub)
    have ht' : W ⊆ C := he.symm ▸ subset_closure
    have d₁ := dx _ (dense_projection _ ht' hx ht)
    have d₂ := dy _ (dense_projection _ ht' hy ht)
    have d₃ : dimAt π (f (pullback.fst f g t)) = n := ds _ (dense_projection _ ht' hs ht)
    rw [d₁,d₂,d₃] at hdim
    exact .inl ⟨he, (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.natCast_lt_aleph0).mp hdim⟩
  · have h' : f (pullback.fst f g t) ∉ U := h
    have hy' : g (pullback.snd f g t) ∉ U := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition]
      exact h
    right
    refine ⟨Set.disjoint_left.mpr (fun x hx' hw' => h ((ht.mem_open_set_iff hw).mpr
      ⟨x,hx',hw'⟩)), hdim.le.trans ?_⟩
    rw [two_mul, Nat.cast_add]
    exact add_le_add (cx _ h') (cy _ hy')
end

section
variable {m e : ℕ} (b : Forms m e) {R : Type} [CommRing R] [Algebra ℂ R]

lemma normalize (a : R) (x : Fin (m+1) → R) (w : Col e → R)
    (c : R) (u : Row m → R) (y : Fin (e+2) → R) :
    b.pair a x w c u y ↔
      ∃! t : R, w = (fun k => t * unitChart y k) ∧
        u = (fun j => t * unitChart x j) ∧ c = t^2 * a ∧ b.chart a x y t := by
  have right (t : R) (i : Fin (e+1)) :
      b.lin i (fun j => t * unitChart x j) (unitChart y) +
        t^2 * a * b.quad i (unitChart y) = t * b.factor i a x y t := by
    have hl : b.lin i (fun j => t * unitChart x j) (unitChart y) =
        t * b.lin i (unitChart x) (unitChart y) := by
      simp only [Forms.lin, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hl, Forms.factor]
    ring
  constructor
  · rintro ⟨_,hy,h1,h2⟩
    let t := w none
    have hu : u = (fun j => t * unitChart x j) := by
      funext j
      simpa [unitChart,t,mul_comm] using (h1 j none).symm
    have hw : w = (fun k => t * unitChart y k) := by
      have hh := h1 none
      rw [hu] at hh
      simpa [unitChart,funext_iff] using hh
    have hc : c = t^2 * a := by
      simpa [unitChart,t,pow_two,mul_assoc,mul_left_comm,mul_comm] using (h2 none none).symm
    refine ⟨t, ⟨hw,hu,hc,?_⟩, ?_⟩
    · intro i
      rw [hu,hc] at hy
      exact (right t i).symm.trans (hy i)
    · intro s hs
      simpa [t,unitChart] using (congrFun hs.1 none).symm
  · rintro ⟨t, ⟨rfl,rfl,rfl,h⟩,_⟩
    refine ⟨?_,fun i => (right t i).trans (h i),fun _ _ => by ring,fun _ _ => by ring⟩
    intro i
    have hl : b.lin i (unitChart x) (fun k => t * unitChart y k) =
        t * b.lin i (unitChart x) (unitChart y) := by
      simp only [Forms.lin, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hq : b.quad i (fun k => t * unitChart y k) = t^2 * b.quad i (unitChart y) := by
      simp only [Forms.quad, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hl,hq]
    have h0 := h i
    rw [Forms.factor] at h0
    linear_combination h0
end

section
variable {m e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (a : R)
    (x : Fin (m+1) → R) (y : Fin (e+2) → R) (t : R)

lemma chart_var (j : Row m ⊕ Fin (e+2)) :
    chartEval a x y t (variableOfChart j) = Sum.elim (fun j : Row m => j.elim a x) y j := by
  let v := Sum.elim (fun j : Row m => j.elim a x) y
  change Polynomial.eval₂ (MvPolynomial.aeval v).toRingHom t (Polynomial.C (MvPolynomial.X j)) = v j
  rw [Polynomial.eval₂_C]
  exact MvPolynomial.aeval_X v j

lemma chart_X : chartEval a x y t Polynomial.X = t := by
  exact Polynomial.eval₂_X (MvPolynomial.aeval (Sum.elim
    (fun j : Row m => j.elim a x) y)).toRingHom t

lemma chart_factor (b : Forms m e) (i : Fin (e+1)) :
    chartEval a x y t (b.factors i) = b.factor i a x y t := by
  simp only [Forms.factors, Forms.factor, Forms.lin, Forms.quad, map_add, map_mul,
    map_sum, chart_X, chart_var, AlgHom.commutes, Sum.elim_inl, Option.elim_none]
  have hx (j : Row m) : chartEval a x y t (unitChart
      (fun j => variableOfChart (.inl (some j))) j) = unitChart x j := by
    cases j <;> simp [unitChart,chart_var]
  have hy (j : Col e) : chartEval a x y t (unitChart
      (fun j => variableOfChart (.inr j)) j) = unitChart y j := by
    cases j <;> simp [unitChart,chart_var]
  simp only [hx,hy]

lemma chart_iff (b : Forms m e) :
    b.equations ≤ RingHom.ker (chartEval a x y t) ↔ b.chart a x y t := by
  rw [Forms.equations, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul, chart_X, chart_factor, Forms.chart]
end

section
variable {m e : ℕ} (b : Forms m e)

lemma special_eq :
    special m e = Ideal.span ({Polynomial.X} : Set (Ambient m e)) :=
  Polynomial.ker_constantCoeff

lemma has_scale : Polynomial.X ∈ special m e := by
  rw [special_eq]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma off_axis (hb : b.L 0 none none ≠ 0) : b.factors 0 ∉ special m e := by
  let ev := chartEval (0 : ℂ) (0 : Fin (m+1) → ℂ) (0 : Fin (e+2) → ℂ) 0
  have h : special m e ≤ RingHom.ker ev := by
    rw [special_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact chart_X _ _ _ _
  intro he
  have eq := RingHom.mem_ker.mp (h he)
  apply hb
  simpa [ev,chart_factor, Forms.factor, Forms.lin, Row, Col, Fintype.sum_option, unitChart] using eq

lemma special_min (hb : b.L 0 none none ≠ 0) :
    special m e ∈ b.equations.minimalPrimes := by
  have hle : b.equations ≤ special m e := by
    rw [Forms.equations,Ideal.span_le,Set.range_subset_iff]
    intro i
    exact Ideal.mul_mem_right _ _ has_scale
  refine ⟨⟨RingHom.ker_isPrime _,hle⟩, ?_⟩
  intro p hp h
  have h0 : Polynomial.X * b.factors 0 ∈ p :=
    hp.2 (Ideal.subset_span ⟨0,rfl⟩)
  rw [special_eq, Ideal.span_singleton_le_iff_mem]
  exact (hp.1.mem_or_mem h0).resolve_right (fun hh => off_axis b hb (h hh))

lemma another_min (hb : b.axes) :
    ∃ p ∈ b.equations.minimalPrimes, Polynomial.X ∉ p ∧ p ≠ special m e := by
  obtain ⟨x,hx⟩ := hb.2
  let ev := chartEval (0 : ℂ) x (0 : Fin (e+2) → ℂ) 1
  have h : b.equations ≤ RingHom.ker ev := by
    apply (chart_iff _ _ _ _ b).mpr
    intro i
    simp [Forms.factor,hx]
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p,hp,he⟩ := Ideal.exists_minimalPrimes_le h
  have hn : Polynomial.X ∉ p := by
    intro hh
    have hh' := RingHom.mem_ker.mp (he hh)
    simp [ev,chart_X] at hh'
  exact ⟨p,hp,hn,fun eq => hn (eq.symm ▸ has_scale)⟩

lemma dim_special (m e : ℕ) :
    ringKrullDim (Ambient m e ⧸ special m e) = ↑((m+4)+e) := by
  have eq : (Ambient m e ⧸ special m e) ≃+* Params m e :=
    RingHom.quotientKerEquivOfSurjective Polynomial.constantCoeff_surjective
  rw [ringKrullDim_eq_of_ringEquiv eq]
  simp only [Params,MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add]
  congr 1
  simp [Row,Nat.card_eq_fintype_card]
  omega

end

section
variable {m e : ℕ}

lemma axes_of_rank (b : Forms m e) (hb : b.L 0 none none ≠ 0)
    (hs : Function.Surjective b.axisMap) : b.axes := by
  obtain ⟨x,hx⟩ := hs (fun i => -b.L i none none)
  refine ⟨hb,x,fun i => ?_⟩
  have he := congrFun hx i
  simp only [Forms.axisMap] at he
  simp [Forms.lin,Row,Col,Fintype.sum_option,unitChart,he]

lemma rank_open_nonempty (h : e ≤ m) :
    ∃ b : Forms m e, b.L 0 none none ≠ 0 ∧ Function.Surjective b.axisMap := by
  let J := Fin.castLE (Nat.succ_le_succ h)
  have hJ : Function.Injective J := Fin.castLE_injective _
  let b : Forms m e :=
    ⟨fun i j _ => j.elim 1 (fun a => if J i = a then 1 else 0),fun _ _ _ => 0⟩
  refine ⟨b,one_ne_zero,fun y => ?_⟩
  refine ⟨Function.extend J y 0,?_⟩
  funext i
  simp [Forms.axisMap,b,hJ.extend_apply]
end

theorem component_law :
    (∀ {X Y S Z : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (π : S ⟶ Z)
        (C : Set ↑(pullback f g)), C ∈ irreducibleComponents ↑(pullback f g) →
      ∃ t : ↑(pullback f g), IsGenericPoint t C ∧
        let x := pullback.fst f g t
        let y := pullback.snd f g t
        let D := dimAt (pullback.fst f g ≫ (f ≫ π)) t
        D + dimAt π (f x) = dimAt (f ≫ π) x + dimAt (g ≫ π) y ∧
        ∀ (n : ℕ) (U : Set S), IsOpen U →
          let W := (pullback.fst f g ≫ f) ⁻¹' U
          IsIrreducible W →
          Dense (pullback.fst f g '' W) → Dense (pullback.snd f g '' W) →
          Dense ((pullback.fst f g ≫ f) '' W) →
          (∀ a, IsGenericPoint a Set.univ → dimAt (f ≫ π) a = n) →
          (∀ a, IsGenericPoint a Set.univ → dimAt (g ≫ π) a = n) →
          (∀ a, IsGenericPoint a Set.univ → dimAt π a = n) →
          (∀ a, f a ∉ U → dimAt (f ≫ π) a ≤ ↑(n-2)) →
          (∀ a, g a ∉ U → dimAt (g ≫ π) a ≤ ↑(n-2)) →
          closure W ∈ irreducibleComponents ↑(pullback f g) ∧
            ((C = closure W ∧ D = n) ∨
              (Disjoint C W ∧ D + dimAt π (f x) ≤ ↑(2*(n-2))))) ∧
    (∀ (n d : ℕ), 4 ≤ n → n ≤ d → d ≤ 2*n-4 →
      ∃ m e : ℕ, e ≤ m ∧ m+4 = n ∧ n+e = d ∧
        (∃ b : Forms m e, b.L 0 none none ≠ 0 ∧ Function.Surjective b.axisMap) ∧
        ∀ b : Forms m e, b.L 0 none none ≠ 0 → Function.Surjective b.axisMap →
          special m e ∈ b.equations.minimalPrimes ∧
          ringKrullDim (Ambient m e ⧸ special m e) = ↑d ∧
          (∃ p ∈ b.equations.minimalPrimes, Polynomial.X ∉ p ∧ p ≠ special m e) ∧
          ∀ (R : Type) [CommRing R] [Algebra ℂ R] (a : R) (x : Fin (m+1) → R)
            (w : Col e → R) (c : R) (u : Row m → R) (y : Fin (e+2) → R),
            b.pair a x w c u y ↔
              ∃! t : R, w = (fun k => t * unitChart y k) ∧
                u = (fun j => t * unitChart x j) ∧ c = t^2 * a ∧
                b.equations ≤ RingHom.ker (chartEval a x y t)) := by
  constructor
  · intro X Y S Z f g π C hc
    let t := hc.1.genericPoint
    have ht : IsGenericPoint t C :=
      hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hc)
    refine ⟨t,ht,dimension_formula π t (no_generization t ht hc),?_⟩
    intro n U ho W hir hx hy hs dx dy ds cx cy
    exact small_case f g π n U ho hir hx hy hs dx dy ds cx cy C hc t ht
  · intro n d hn hd htop
    let m := n-4
    let e := d-n
    have hme : e ≤ m := by unfold e m; omega
    refine ⟨m,e,hme,by unfold m; omega,by unfold e; omega,rank_open_nonempty hme,?_⟩
    intro b hb hs
    refine ⟨special_min b hb, ?_, another_min b (axes_of_rank b hb hs),?_⟩
    · rw [dim_special,show m+4+e = d by unfold m e; omega]
    · intro R _ _ a x w c u y
      simp only [normalize,chart_iff]

end
end OMA.S_mo_503914

open OMA.S_mo_503914

theorem OMA.solution : type_of% @OMA.S_mo_503914.main := by
  exact component_law
