import OMAReductions.R_mo_130401_R1


open scoped TensorProduct

namespace MO130401Tensor

/-- Separation by scalar-valued points on one factor detects zero divisors. -/
theorem tensor_mul_ne_zero {k A B : Type} [Field k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B]
    (points : ∀ b : B, b ≠ 0 → ∃ e : B →ₐ[k] k, e b ≠ 0)
    {x y : A ⊗[k] B} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  classical
  let β := Module.Basis.ofVectorSpace k A
  let L : (A ⊗[k] B) ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k A →₀ B) :=
    TensorProduct.equivFinsuppOfBasisLeft β
  let L' : (A ⊗[k] k) ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k A →₀ k) :=
    TensorProduct.equivFinsuppOfBasisLeft β
  let s (e : B →ₐ[k] k) : A ⊗[k] B →ₐ[k] A ⊗[k] k :=
    Algebra.TensorProduct.map (AlgHom.id k A) e
  have natural (e : B →ₐ[k] k) (z : A ⊗[k] B) (i : Module.Basis.ofVectorSpaceIndex k A) :
      L' (s e z) i = e (L z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [L, L', s, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact (e.toLinearMap.map_smul _ _).symm
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  have get_coeff {z : A ⊗[k] B} (hz : z ≠ 0) : ∃ i, L z i ≠ 0 := by
    by_contra! h
    apply hz
    apply L.injective
    exact Finsupp.ext fun i => by simpa using h i
  obtain ⟨i, hi⟩ := get_coeff hx
  obtain ⟨j, hj⟩ := get_coeff hy
  obtain ⟨e, he⟩ := points (L x i * L y j) (mul_ne_zero hi hj)
  have eprod : e (L x i) * e (L y j) ≠ 0 := by simpa only [map_mul] using he
  have nonzero_spec {z : A ⊗[k] B} {i : Module.Basis.ofVectorSpaceIndex k A}
      (hn : e (L z i) ≠ 0) : s e z ≠ 0 := by
    intro hz
    apply hn
    rw [← natural, hz, map_zero, Finsupp.zero_apply]
  have hxs : s e x ≠ 0 := nonzero_spec (left_ne_zero_of_mul eprod)
  have hys : s e y ≠ 0 := nonzero_spec (right_ne_zero_of_mul eprod)
  let r := Algebra.TensorProduct.rid k k A
  have hr {z : A ⊗[k] k} (hn : z ≠ 0) : r z ≠ 0 := fun h => hn (r.injective (h.trans r.map_zero.symm))
  intro hz
  have hs : s e x * s e y = 0 := by simpa only [map_mul, map_zero] using congrArg (s e) hz
  have hrs : r (s e x) * r (s e y) = 0 := by simpa only [map_mul, map_zero] using congrArg r hs
  exact mul_ne_zero (hr hxs) (hr hys) hrs

end MO130401Tensor

namespace MO130401Points

open MvPolynomial

/-- An affine domain over an algebraically closed field has enough scalar-valued points. -/
theorem exists_point_ne_zero {k B σ : Type} [Field k] [IsAlgClosed k] [CommRing B]
    [IsDomain B] [Algebra k B] [Finite σ] (f : MvPolynomial σ k →ₐ[k] B)
    (hf : Function.Surjective f) {b : B} (hb : b ≠ 0) :
    ∃ e : B →ₐ[k] k, e b ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := hf b
  let I := RingHom.ker f.toRingHom
  letI : I.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hnot : p ∉ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact fun h => hb (hp.symm.trans (RingHom.mem_ker.mp h))
  simp only [MvPolynomial.mem_vanishingIdeal_iff, not_forall] at hnot
  obtain ⟨x, hx, hpx⟩ := hnot
  have hker : I ≤ RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom :=
    fun q hq => RingHom.mem_ker.mpr (hx q hq)
  refine ⟨AlgHom.liftOfSurjective f hf (MvPolynomial.aeval x) hker, ?_⟩
  rw [← hp, AlgHom.liftOfSurjective_apply]
  exact hpx

end MO130401Points

namespace MO130401Alg

/-- A nonzero kernel element in an algebraic domain would kill a nonzero scalar. -/
theorem injective_of_algebraic {R S T : Type} [CommRing R] [CommRing S] [IsDomain S]
    [CommRing T] [Algebra R S] [Algebra.IsAlgebraic R S] (f : S →+* T)
    (hf : Function.Injective (f.comp (algebraMap R S))) : Function.Injective f := by
  refine (RingHom.injective_iff_ker_eq_bot f).2 (eq_bot_iff.mpr ?_)
  intro x hx
  change x = 0
  by_contra hn
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz : f x = 0 := RingHom.mem_ker.mp hx
  apply hr (hf (a₂ := 0) ?_)
  simp [RingHom.comp_apply, hd, hz]

end MO130401Alg

open scoped TensorProduct

namespace MO130401Glue

theorem exists_point {k B : Type} [Field k] [IsAlgClosed k] [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] {b : B} (hb : b ≠ 0) :
    ∃ e : B →ₐ[k] k, e b ≠ 0 := by
  obtain ⟨s, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := k) (S := B)).mp inferInstance
  exact MO130401Points.exists_point_ne_zero f hf hb

theorem domain_of_finiteType {k A B T : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k B] [CommRing T] [Nontrivial T] (f : A ⊗[k] B →+* T) :
    IsDomain (A ⊗[k] B) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, ⟨0, 1, ?_⟩⟩
  · intro x y he
    by_contra! h
    exact MO130401Tensor.tensor_mul_ne_zero (fun b hb => exists_point (k := k) hb) h.1 h.2 he
  · intro e
    exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg f e)

theorem injective_on_aeval_range {k S T ι : Type} [CommRing k] [CommRing S] [CommRing T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) (x : ι → S)
    (hi : AlgebraicIndependent k (f ∘ x)) :
    Function.Injective (f.toRingHom.comp (algebraMap (MvPolynomial.aeval (R := k) x).range S)) := by
  intro a b hab
  obtain ⟨p, hp⟩ := a.property
  obtain ⟨q, hq⟩ := b.property
  have hn : (MvPolynomial.aeval (R := k) (f ∘ x)) p = MvPolynomial.aeval (R := k) (f ∘ x) q := by
    change (MvPolynomial.aeval (R := k) (fun i => f (x i))) p =
      (MvPolynomial.aeval (R := k) (fun i => f (x i))) q
    rw [← MvPolynomial.comp_aeval_apply x f p, ← MvPolynomial.comp_aeval_apply x f q]
    change (MvPolynomial.aeval (R := k) x) p = (a : S) at hp
    change (MvPolynomial.aeval (R := k) x) q = (b : S) at hq
    rw [hp, hq]
    exact hab
  exact Subtype.ext (hp.symm.trans ((congrArg (fun r : MvPolynomial ι k =>
    MvPolynomial.aeval (R := k) x r) (hi hn)).trans hq))

end MO130401Glue

open scoped TensorProduct
open Algebra.TensorProduct
namespace MO130401TensorAlg

theorem transfer {k A S : Type} [Field k] [CommRing A] [CommRing S]
    [Algebra k A] [Algebra k S] (f : A →ₐ[k] S) (hf : Function.Injective f)
    (C : Subalgebra k A) (D : Subalgebra k S) (hCD : C.map f ≤ D)
    {a : A} (ha : IsAlgebraic C a) : IsAlgebraic D (f a) := by
  let j : C →ₐ[k] D := (f.comp C.val).codRestrict D (fun c => hCD ⟨c, c.property, rfl⟩)
  have hj : Function.Injective j := fun c d h => Subtype.ext (hf (congrArg Subtype.val h))
  exact IsAlgebraic.ringHom_of_comp_eq j f ha hj rfl

theorem tensor_of_factors {k A B : Type} [Field k] [CommRing A] [Nontrivial A]
    [CommRing B] [Nontrivial B] [Algebra k A] [Algebra k B]
    (CA : Subalgebra k A) (CB : Subalgebra k B)
    [Algebra.IsAlgebraic CA A] [Algebra.IsAlgebraic CB B]
    (D : Subalgebra k (A ⊗[k] B)) [IsDomain D]
    (hA : CA.map (includeLeft : A →ₐ[k] A ⊗[k] B) ≤ D)
    (hB : CB.map (includeRight : B →ₐ[k] A ⊗[k] B) ≤ D) :
    Algebra.IsAlgebraic D (A ⊗[k] B) := by
  let U := Subalgebra.algebraicClosure D (A ⊗[k] B)
  have hU : (⊤ : Subalgebra k (A ⊗[k] B)) ≤ U.restrictScalars k := by
    rw [← adjoin_tmul_eq_top, Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    have ha := transfer (includeLeft : A →ₐ[k] A ⊗[k] B)
      (includeLeft_injective (algebraMap k B).injective) CA D hA
      (Algebra.IsAlgebraic.isAlgebraic (R := CA) a)
    have hb := transfer (includeRight : B →ₐ[k] A ⊗[k] B)
      (includeRight_injective (algebraMap k A).injective) CB D hB
      (Algebra.IsAlgebraic.isAlgebraic (R := CB) b)
    have ha' : (includeLeft : A →ₐ[k] A ⊗[k] B) a ∈ U := ha
    have hb' : (includeRight : B →ₐ[k] A ⊗[k] B) b ∈ U := hb
    have hm := U.mul_mem ha' hb'
    change a ⊗ₜ[k] b ∈ U
    simpa only [includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul] using hm
  refine ⟨fun z => ?_⟩
  show z ∈ U
  exact hU (show z ∈ (⊤ : Subalgebra k (A ⊗[k] B)) from Set.mem_univ z)

end MO130401TensorAlg
namespace MO130401Mul

open Algebra.TensorProduct

theorem mulMap_injective {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (A B : Subalgebra k K) [Algebra.FiniteType k B] (a : A) (b : B)
    [Algebra.IsAlgebraic (Algebra.adjoin k ({a} : Set A)) A]
    [Algebra.IsAlgebraic (Algebra.adjoin k ({b} : Set B)) B]
    (hi : AlgebraicIndependent k ![(a : K), (b : K)]) : Function.Injective (A.mulMap B) := by
  let x : Fin 2 → A ⊗[k] B := ![a ⊗ₜ[k] (1 : B), (1 : A) ⊗ₜ[k] b]
  let C := (MvPolynomial.aeval (R := k) x).range
  letI : IsDomain (A ⊗[k] B) := MO130401Glue.domain_of_finiteType (A.mulMap B).toRingHom
  have ha : (Algebra.adjoin k ({a} : Set A)).map
      (includeLeft : A →ₐ[k] A ⊗[k] B) ≤ C := by
    rw [AlgHom.map_adjoin_singleton]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact ⟨MvPolynomial.X 0, MvPolynomial.aeval_X x 0⟩
  have hb : (Algebra.adjoin k ({b} : Set B)).map
      (includeRight : B →ₐ[k] A ⊗[k] B) ≤ C := by
    rw [AlgHom.map_adjoin_singleton]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact ⟨MvPolynomial.X 1, MvPolynomial.aeval_X x 1⟩
  letI : Algebra.IsAlgebraic C (A ⊗[k] B) := MO130401TensorAlg.tensor_of_factors _ _ C ha hb
  have hcomp : A.mulMap B ∘ x = ![(a : K), (b : K)] := by
    funext i
    fin_cases i <;> simp [Function.comp_def, x]
  exact MO130401Alg.injective_of_algebraic (R := C) (A.mulMap B).toRingHom
    (MO130401Glue.injective_on_aeval_range (A.mulMap B) x (hcomp ▸ hi))

end MO130401Mul

namespace MO130401Factor

open Set

abbrev factor {k K : Type} [Field k] [Field K] [Algebra k K] (x y : K) :=
  Algebra.adjoin k ({x, y} : Set K)

def first {k K : Type} [Field k] [Field K] [Algebra k K] (x y : K) :
    factor (k := k) x y := ⟨x, Algebra.subset_adjoin (by simp)⟩

def second {k K : Type} [Field k] [Field K] [Algebra k K] (x y : K) :
    factor (k := k) x y := ⟨y, Algebra.subset_adjoin (by simp)⟩

theorem ordinate_algebraic {k K : Type} [Field k] [Field K] [Algebra k K]
    {x y : K} (hx : Transcendental k x) (h : ¬ AlgebraicIndependent k ![x, y]) :
    IsAlgebraic (Algebra.adjoin k ({x} : Set K)) y := by
  classical
  let v : Fin 2 → K := ![x, y]
  letI : Unique {i : Fin 2 // i ≠ (1 : Fin 2)} :=
    ⟨⟨⟨0, by decide⟩⟩, fun i => Subtype.ext (by
      have only_zero (j : Fin 2) (hj : j ≠ 1) : j = 0 := by
        fin_cases j <;> simp_all
      exact only_zero i.val i.property)⟩
  have hv : v '' ({1} : Set (Fin 2))ᶜ = {x} := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hn : i ≠ 1 := hi
      fin_cases i <;> simp_all [v]
    · intro hz
      have he := Set.mem_singleton_iff.mp hz
      exact ⟨0, by decide, he.symm⟩
  by_contra halg
  apply h
  change AlgebraicIndependent k v
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image (x := v) (1 : Fin 2)).mpr
  refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ?_⟩
  rw [hv]
  exact halg

theorem factor_algebraic {k K : Type} [Field k] [Field K] [Algebra k K]
    {x y : K} (hx : Transcendental k x) (h : ¬ AlgebraicIndependent k ![x, y]) :
    Algebra.IsAlgebraic (Algebra.adjoin k ({first (k := k) x y} : Set (factor (k := k) x y)))
      (factor (k := k) x y) := by
  let A := factor (k := k) x y
  let a := first (k := k) x y
  let b := second (k := k) x y
  let C := Algebra.adjoin k ({a} : Set A)
  let D := Algebra.adjoin k ({x} : Set K)
  have hem : C.map A.val = D := AlgHom.map_adjoin_singleton A.val a
  let e := (C.equivMapOfInjective A.val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ hem)
  have hb : IsAlgebraic C b := (ordinate_algebraic hx h).of_ringHom_of_comp_eq
    e A.val e.surjective Subtype.val_injective rfl
  let U := Subalgebra.algebraicClosure C A
  have hU : (⊤ : Subalgebra k A) ≤ U.restrictScalars k := by
    have hgen : Algebra.adjoin k (((↑) : A → K) ⁻¹' ({x,y} : Set K)) = ⊤ :=
      Algebra.adjoin_adjoin_coe_preimage
    rw [← hgen]
    apply Algebra.adjoin_le
    intro z hz
    change (z : K) ∈ ({x,y} : Set K) at hz
    change z ∈ U
    rcases Set.mem_insert_iff.mp hz with he | he
    · have hza : z = a := Subtype.ext he
      rw [hza]
      exact isAlgebraic_algebraMap (A := A) (⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩ : C)
    · have hzb : z = b := Subtype.ext (Set.mem_singleton_iff.mp he)
      exact hzb ▸ hb
  refine ⟨fun z => ?_⟩
  show z ∈ U
  exact hU (show z ∈ (⊤ : Subalgebra k A) from Set.mem_univ z)

end MO130401Factor
namespace MO130401Specialize

open Algebra.TensorProduct MO130401Factor MvPolynomial

theorem shift_relation {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {x y u v : K} (hi : AlgebraicIndependent k ![x, u])
    (hxy : ¬ AlgebraicIndependent k ![x, y]) (huv : ¬ AlgebraicIndependent k ![u, v])
    (e : factor (k := k) u v →ₐ[k] k) (c : k) (P : MvPolynomial (Fin 2) k)
    (hP : aeval (R := k) ![x + algebraMap k K c * u, y + algebraMap k K c * v] P = 0) :
    aeval (R := k) ![x + algebraMap k K (c * e (first u v)),
      y + algebraMap k K (c * e (second u v))] P = 0 := by
  let A := factor (k := k) x y
  let B := factor (k := k) u v
  letI : Algebra.FiniteType k B := .adjoin_of_finite (by simp : ({u, v} : Set K).Finite)
  letI : Algebra.IsAlgebraic (Algebra.adjoin k ({first x y} : Set A)) A :=
    factor_algebraic (by simpa using hi.transcendental 0) hxy
  letI : Algebra.IsAlgebraic (Algebra.adjoin k ({first u v} : Set B)) B :=
    factor_algebraic (by simpa using hi.transcendental 1) huv
  let m := A.mulMap B
  have hm : Function.Injective m := MO130401Mul.mulMap_injective A B (first x y) (first u v) hi
  let s : A ⊗[k] B →ₐ[k] K := productMap A.val ((Algebra.ofId k K).comp e)
  let l : A →ₐ[k] A ⊗[k] B := includeLeft
  let r : B →ₐ[k] A ⊗[k] B := includeRight
  let U : Fin 2 → A := ![first x y, second x y]
  let V : Fin 2 → B := ![first u v, second u v]
  let w : Fin 2 → A ⊗[k] B := fun i => l (U i) + algebraMap k (A ⊗[k] B) c * r (V i)
  have em : (fun i => m (w i)) = ![x + algebraMap k K c * u, y + algebraMap k K c * v] := by
    funext i
    fin_cases i <;> simp [m, w, l, r, U, V, includeLeft_apply, includeRight_apply, first, second]
  have hs : (fun i => s (w i)) = ![x + algebraMap k K (c * e (first u v)),
      y + algebraMap k K (c * e (second u v))] := by
    funext i
    fin_cases i <;> simp [s, w, l, r, U, V, includeLeft_apply, includeRight_apply, first, second]
  have hW : aeval (R := k) w P = 0 := hm (by rw [comp_aeval_apply, em, hP, map_zero])
  rw [← hs, ← comp_aeval_apply, hW, map_zero]

end MO130401Specialize
namespace MO130401Rel

open Polynomial

theorem irreducible_relation_dvd {R L : Type} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [Field L] (f : R →+* L) (hf : Function.Injective f)
    (y : L) {p q : Polynomial R} (hp : Irreducible p)
    (hp0 : p.eval₂ f y = 0) (hq0 : q.eval₂ f y = 0) : p ∣ q := by
  have hdeg : p.natDegree ≠ 0 := by
    intro h
    have he := eq_C_of_natDegree_eq_zero h
    rw [he, eval₂_C] at hp0
    exact hp.ne_zero (he.trans (by simp [hf (hp0.trans (map_zero f).symm)]))
  let F := FractionRing R
  let g : F →+* L := IsFractionRing.lift hf
  have hg : g.comp (algebraMap R F) = f := by
    ext x
    exact IsFractionRing.lift_algebraMap hf x
  let P := p.map (algebraMap R F)
  let Q := q.map (algebraMap R F)
  have hprim := hp.isPrimitive hdeg
  have hi : Irreducible P := hprim.irreducible_iff_irreducible_map_fraction_map.mp hp
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F)
  rcases dvd_or_isCoprime P Q hi with h | ⟨a, b, hab⟩
  · exact h
  · let e := eval₂RingHom g y
    have hP : e P = 0 := by change (p.map _).eval₂ g y = 0; rw [eval₂_map, hg, hp0]
    have hQ : e Q = 0 := by change (q.map _).eval₂ g y = 0; rw [eval₂_map, hg, hq0]
    have hh := congrArg e hab
    simp only [map_add, map_mul, hP, hQ, mul_zero, add_zero, map_one] at hh
    exact (zero_ne_one hh).elim

end MO130401Rel

namespace MO130401Bivar
open MvPolynomial
noncomputable def bivar (D : Type) [Field D] :
    MvPolynomial (Fin 2) D ≃ₐ[D] Polynomial (Polynomial D) :=
  ((renameEquiv D (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv D 1)).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv D (Fin 1)))

@[simp] theorem bivar_X_zero (D : Type) [Field D] :
    bivar D (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  simp only [bivar, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left,
    h, finSuccEquiv_X_succ, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  simp [uniqueAlgEquiv]

@[simp] theorem bivar_X_one (D : Type) [Field D] :
    bivar D (X 1) = Polynomial.X := by
  simp [bivar, renameEquiv_apply, finSuccEquiv_X_zero]

noncomputable def ev {D K : Type} [Field D] [Field K] [Algebra D K] (x y : K) :
    Polynomial (Polynomial D) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.aeval x).toRingHom y

theorem ev_bivar {D K : Type} [Field D] [Field K] [Algebra D K]
    (x y : K) (P : MvPolynomial (Fin 2) D) : ev (D := D) x y (bivar D P) = aeval ![x, y] P := by
  have h : (ev (D := D) x y).comp (bivar D).toRingEquiv.toRingHom = (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ev x y (bivar D (C r)) = aeval ![x, y] (C r)
      rw [← algebraMap_eq, AlgEquiv.commutes]
      simp [ev, Polynomial.algebraMap_apply]
    · intro i
      change ev x y (bivar D (X i)) = aeval ![x, y] (X i)
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;> simp [ev]
  exact RingHom.congr_fun h P

theorem relation_dvd {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K}
    (hx : Transcendental D x) {P Q : MvPolynomial (Fin 2) D} (hP : Irreducible P)
    (hP0 : aeval ![x, y] P = 0) (hQ0 : aeval ![x, y] Q = 0) : P ∣ Q := by
  apply (map_dvd_iff (bivar D)).mp
  apply MO130401Rel.irreducible_relation_dvd (Polynomial.aeval x).toRingHom
    (transcendental_iff_injective.mp hx) y ((MulEquiv.irreducible_iff (bivar D)).mpr hP)
  · exact (ev_bivar x y P).trans hP0
  · exact (ev_bivar x y Q).trans hQ0

theorem exists_irreducible_relation {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K}
    (h : ¬ AlgebraicIndependent D ![x, y]) :
    ∃ P : MvPolynomial (Fin 2) D, Irreducible P ∧ aeval ![x, y] P = 0 := by
  let e : MvPolynomial (Fin 2) D →ₐ[D] K := aeval ![x, y]
  have he : ¬ Function.Injective e := by simpa only [algebraicIndependent_iff_injective_aeval] using h
  rw [injective_iff_map_eq_zero] at he
  push Not at he
  obtain ⟨P, hP0, hP⟩ := he
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit P hu => exact ((hu.map e).ne_zero hP0).elim
  | mul P I hPn hI ih =>
    rw [map_mul, mul_eq_zero] at hP0
    exact hP0.elim (fun hI0 => ⟨I, hI, hI0⟩) (fun hP0 => ih hP0 hPn)

end MO130401Bivar

namespace MO130401Translate
open MvPolynomial
noncomputable def translateHom {D : Type} [Field D] (d : Fin 2 → D) :
    MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D := aeval fun i => X i + C (d i)

theorem translateHom_comp_neg {D : Type} [Field D] (d : Fin 2 → D) :
    (translateHom d).comp (translateHom (-d)) = AlgHom.id D _ := by
  ext i
  simp [translateHom, add_assoc]

noncomputable def translate {D : Type} [Field D] (d : Fin 2 → D) :
    MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D :=
  AlgEquiv.ofAlgHom (translateHom d) (translateHom (-d)) (translateHom_comp_neg d)
    (by simpa only [neg_neg] using translateHom_comp_neg (-d))

theorem aeval_translate {D K : Type} [Field D] [Field K] [Algebra D K]
    (u : Fin 2 → K) (d : Fin 2 → D) (Q : MvPolynomial (Fin 2) D) :
    aeval u (translate d Q) = aeval (fun i => u i + algebraMap D K (d i)) Q := by
  change aeval u (aeval (fun i => X i + C (d i)) Q) = _
  rw [comp_aeval_apply]
  simp only [map_add, aeval_X, aeval_C]

theorem aeval_zero_of_dvd {D K : Type} [Field D] [Field K] [Algebra D K]
    (u : Fin 2 → K) {P Q : MvPolynomial (Fin 2) D} (h : P ∣ Q) (hP : aeval u P = 0) :
    aeval u Q = 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [map_mul, hP, zero_mul]

theorem compare_translates {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K}
    (hx : Transcendental D x) {P Q : MvPolynomial (Fin 2) D} (hP : Irreducible P)
    (hQ : Irreducible Q) (hP0 : aeval ![x, y] P = 0) (d : Fin 2 → D)
    (hd : aeval (fun i => (![x, y] : Fin 2 → K) i + algebraMap D K (d i)) Q = 0)
    (a : Fin 2 → D) : eval a P = 0 ↔ eval (a + d) Q = 0 := by
  have h0 : aeval ![x, y] (translate d Q) = 0 := (aeval_translate _ _ _).trans hd
  have h := MO130401Bivar.relation_dvd hx hP hP0 h0
  have hinv := hP.dvd_symm ((MulEquiv.irreducible_iff (translate d)).mpr hQ) h
  have he : aeval a (translate d Q) = eval (a + d) Q := by
    exact aeval_translate a d Q
  change aeval a P = 0 ↔ _
  rw [← he]
  exact ⟨aeval_zero_of_dvd a h, aeval_zero_of_dvd a hinv⟩

end MO130401Translate

namespace MO130401Graph
open MO130401Bivar
open Polynomial

theorem affine_of_graph {D K : Type} [Field D] [Infinite D] [Field K] [Algebra D K]
    {x y : K} {P : MvPolynomial (Fin 2) D} (hP : Irreducible P)
    (hP0 : MvPolynomial.aeval ![x, y] P = 0) {b m : D}
    (hgraph : ∀ t : D, MvPolynomial.eval ![t, b + m * t] P = 0) :
    y = algebraMap D K b + algebraMap D K m * x := by
  let G : Polynomial D := C b + C m * X
  let H := bivar D P
  have hzero : H.eval G = 0 := by
    apply zero_of_eval_zero
    intro t
    change (evalRingHom t) (H.eval₂ (RingHom.id _) G) = 0
    rw [hom_eval₂, RingHom.comp_id]
    have he : (evalRingHom t) G = b + m * t := by simp [G]
    rw [he]
    have hz := (ev_bivar (D := D) t (b + m * t) P).trans (hgraph t)
    exact hz
  have hL : Irreducible (X - C G) := irreducible_X_sub_C G
  have hd : X - C G ∣ H := dvd_iff_isRoot.mpr hzero
  have hi : Irreducible H := (MulEquiv.irreducible_iff (bivar D)).mpr hP
  have hz : ev x y (X - C G) = 0 := by
    obtain ⟨Q, hQ⟩ := hL.dvd_symm hi hd
    rw [hQ, map_mul, show ev x y H = 0 from (ev_bivar x y P).trans hP0, zero_mul]
  have he : ev x y (X - C G) = y - (algebraMap D K b + algebraMap D K m * x) := by
    simp [ev, G]
  exact sub_eq_zero.mp (he.symm.trans hz)

theorem affine_of_parametric {D K : Type} [Field D] [Infinite D] [Field K] [Algebra D K]
    {x y : K} {P : MvPolynomial (Fin 2) D} (hP : Irreducible P)
    (hP0 : MvPolynomial.aeval ![x, y] P = 0) (a v : Fin 2 → D) (hv : v 0 ≠ 0)
    (ha : ∀ t : D, MvPolynomial.eval (fun i => a i + t * v i) P = 0) :
    ∃ b : D, y = algebraMap D K b + algebraMap D K (v 1 / v 0) * x := by
  let m := v 1 / v 0
  let b := a 1 - m * a 0
  refine ⟨b, affine_of_graph hP hP0 ?_⟩
  intro t
  have ht := ha ((t - a 0) / v 0)
  have he : (fun i => a i + (t - a 0) / v 0 * v i) = ![t, b + m * t] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change a 0 + (t - a 0) / v 0 * v 0 = t
      field_simp
      <;> ring
    · change a 1 + (t - a 0) / v 0 * v 1 = b + m * t
      dsimp [b, m]
      field_simp
      <;> ring
  rwa [he] at ht

end MO130401Graph

namespace MO130401Line

open MvPolynomial

/-- Infinite scalar samples on an affine line suffice to test a polynomial
restriction. The samples need not exhaust the coefficient field. -/
theorem eval_affine_of_infinite {F : Type*} [Field F] {ι : Type*}
    (P : MvPolynomial ι F) (a v : ι → F) (s : Set F) (hs : s.Infinite)
    (h : ∀ t ∈ s, MvPolynomial.eval (fun i => a i + t * v i) P = 0) :
    ∀ t : F, MvPolynomial.eval (fun i => a i + t * v i) P = 0 := by
  let Q : Polynomial F := aeval
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) P
  have hQ (t : F) : Polynomial.eval t Q = MvPolynomial.eval (fun i => a i + t * v i) P := by
    change (Polynomial.aeval t) Q = _
    let L : MvPolynomial ι F →ₐ[F] F := (Polynomial.aeval t).comp
      (aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)))
    have heq : L = aeval (fun i => a i + t * v i) := by
      ext i
      simp [L]
      exact mul_comm (v i) t
    change L P = _
    rw [heq]
    rfl
  have hz : Q = 0 := by
    by_contra hn
    exact (Polynomial.finite_setOfPred_isRoot hn).not_infinite
      (hs.mono fun t ht => by change Polynomial.eval t Q = 0; rw [hQ, h t ht])
  intro t
  rw [← hQ, hz, Polynomial.eval_zero]

end MO130401Line


namespace MO130401Force
open MvPolynomial MO130401Factor MO130401Bivar MO130401Translate

noncomputable def point {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K}
    (e : factor (k := D) x y →ₐ[D] D) : Fin 2 → D := ![e (first x y), e (second x y)]

theorem point_zero {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K}
    (e : factor (k := D) x y →ₐ[D] D) (P : MvPolynomial (Fin 2) D)
    (h : aeval ![x, y] P = 0) : eval (point e) P = 0 := by
  let w : Fin 2 → factor (k := D) x y := ![first x y, second x y]
  let A := factor (k := D) x y
  have hw : (fun i => A.val (w i)) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  have h0 : aeval w P = 0 := Subtype.val_injective (by
    change A.val (aeval w P) = A.val 0
    rw [comp_aeval_apply, hw, h, map_zero])
  have he : (fun i => e (w i)) = point e := by
    funext i
    fin_cases i <;> rfl
  change aeval (point e) P = 0
  rw [← he, ← comp_aeval_apply, h0, map_zero]

theorem exists_point {D K : Type} [Field D] [IsAlgClosed D] [Field K] [Algebra D K]
    (x y : K) : Nonempty (factor (k := D) x y →ₐ[D] D) := by
  letI : Algebra.FiniteType D (factor (k := D) x y) :=
    .adjoin_of_finite (by simp : ({x, y} : Set K).Finite)
  obtain ⟨e, _⟩ := MO130401Glue.exists_point (k := D)
    (B := factor (k := D) x y) (b := 1) one_ne_zero
  exact ⟨e⟩

theorem exists_distinct_points {D K : Type} [Field D] [IsAlgClosed D] [Field K] [Algebra D K]
    {x y : K} (hx : Transcendental D x) :
    ∃ e₀ e₁ : factor (k := D) x y →ₐ[D] D, (point e₁ - point e₀) 0 ≠ 0 := by
  let A := factor (k := D) x y
  letI : Algebra.FiniteType D A := .adjoin_of_finite (by simp : ({x, y} : Set K).Finite)
  obtain ⟨e₀⟩ := exists_point (D := D) x y
  have hn : (first x y : A) - algebraMap D A (e₀ (first x y)) ≠ 0 := by
    intro h
    have he := congrArg A.val (sub_eq_zero.mp h)
    change x = algebraMap D K (e₀ (first x y)) at he
    exact hx (he.symm ▸ isAlgebraic_algebraMap (A := K) (e₀ (first x y)))
  obtain ⟨e₁, h₁⟩ := MO130401Glue.exists_point (k := D) hn
  refine ⟨e₀, e₁, ?_⟩
  change e₁ (first x y) - e₀ (first x y) ≠ 0
  rw [map_sub, e₁.commutes] at h₁
  exact h₁

theorem force_affine {D K : Type} [Field D] [IsAlgClosed D] [Infinite D] [Field K] [Algebra D K]
    {x y u v : K} (hi : AlgebraicIndependent D ![x, u])
    (hxy : ¬ AlgebraicIndependent D ![x, y]) (huv : ¬ AlgebraicIndependent D ![u, v])
    (s : Set D) (hs : s.Infinite)
    (hdep : ∀ t ∈ s, ¬ AlgebraicIndependent D
      ![x + algebraMap D K t * u, y + algebraMap D K t * v])
    (e₀ e₁ : factor (k := D) u v →ₐ[D] D) (hd : (point e₁ - point e₀) 0 ≠ 0) :
    ∃ b : D, y = algebraMap D K b +
      algebraMap D K ((point e₁ - point e₀) 1 / (point e₁ - point e₀) 0) * x := by
  obtain ⟨P, hP, hP0⟩ := exists_irreducible_relation hxy
  obtain ⟨e⟩ := exists_point (D := D) x y
  let a := point e
  let d := point e₁ - point e₀
  apply MO130401Graph.affine_of_parametric hP hP0 a d hd
  apply MO130401Line.eval_affine_of_infinite P a d s hs
  intro t ht
  obtain ⟨Q, hQ, hQ0⟩ := exists_irreducible_relation (hdep t ht)
  have compare (f : factor (k := D) u v →ₐ[D] D) (p : Fin 2 → D) :
      eval p P = 0 ↔ eval (p + t • point f) Q = 0 := by
    have h := MO130401Specialize.shift_relation hi hxy huv f t Q hQ0
    have hh : (fun i => (![x, y] : Fin 2 → K) i + algebraMap D K ((t • point f) i)) =
        ![x + algebraMap D K (t * f (first u v)),
          y + algebraMap D K (t * f (second u v))] := by
      funext i
      fin_cases i <;> rfl
    exact compare_translates (by simpa using hi.transcendental 0) hP hQ hP0 (t • point f)
      (by rw [hh]; exact h) p
  have h := (compare e₁ a).mp (point_zero e P hP0)
  have hh : (fun i => a i + t * d i) + t • point e₀ = a + t • point e₁ := by
    funext i
    change (a i + t * ((point e₁) i - (point e₀) i)) + t * (point e₀) i =
      a i + t * (point e₁) i
    ring
  exact (compare e₀ _).mpr (by rwa [hh])

end MO130401Force

namespace MO130401Bridge
open Set Cardinal

theorem pair_independent {D K : Type} [Field D] [Field K] [Algebra D K]
    {x y : K} (hx : Transcendental D x)
    (hy : Transcendental (IntermediateField.adjoin D {x}) y) :
    AlgebraicIndependent D ![x, y] := by
  classical
  let v : Fin 2 → K := ![x, y]
  letI : Unique {i : Fin 2 // i ≠ (1 : Fin 2)} :=
    ⟨⟨⟨0, by decide⟩⟩, fun i => Subtype.ext (by
      have only_zero (j : Fin 2) (hj : j ≠ 1) : j = 0 := by
        fin_cases j <;> simp_all
      exact only_zero i.val i.property)⟩
  have hv : v '' ({1} : Set (Fin 2))ᶜ = {x} := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hn : i ≠ 1 := hi
      fin_cases i <;> simp_all [v]
    · intro hz
      exact ⟨0, by decide, (Set.mem_singleton_iff.mp hz).symm⟩
  change AlgebraicIndependent D v
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image (x := v) (1 : Fin 2)).mpr
  refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ?_⟩
  rw [hv]
  exact hy.of_tower_top_of_subalgebra_le (Algebra.adjoin_le (S := (IntermediateField.adjoin D {x}).toSubalgebra)
    (by simpa using IntermediateField.mem_adjoin_of_mem D (show x ∈ ({x} : Set K) by simp)))

theorem exists_bridge {D K : Type} [Field D] [Field K] [Algebra D K]
    (h : ℵ₀ ≤ Algebra.trdeg D K) {x u : K}
    (hx : Transcendental D x) (hu : Transcendental D u) :
    ∃ z : K, AlgebraicIndependent D ![x, z] ∧ AlgebraicIndependent D ![u, z] := by
  classical
  let E := IntermediateField.adjoin D ({x, u} : Set K)
  haveI : Algebra.EssFiniteType D E :=
    IntermediateField.essFiniteType_iff.mpr ⟨{x, u}, by simp [E]⟩
  have hsmall : Algebra.trdeg D E < ℵ₀ := (finTrdeg_iff_trdeg (K := D) (L := E)).mp inferInstance
  have hafter : ℵ₀ ≤ Algebra.trdeg E K := by
    by_contra! hafter
    rw [← trdeg_add_eq (A := K) D E] at h
    exact (Cardinal.add_lt_aleph0 hsmall hafter).not_ge h
  have := trdeg_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hafter).ne'
  obtain ⟨z, hz⟩ : ∃ z : K, Transcendental E z := Algebra.Transcendental.transcendental
  have hsingle (a : K) (ha : a ∈ ({x,u} : Set K)) :
      Transcendental (IntermediateField.adjoin D {a}) z := by
    let F := IntermediateField.adjoin D ({a} : Set K)
    have hincl : F ≤ E := IntermediateField.adjoin.mono D _ _ (by simpa using ha)
    exact hz.of_tower_top_of_subalgebra_le (show F.toSubalgebra ≤ E.toSubalgebra from hincl)
  exact ⟨z, pair_independent hx (hsingle x (by simp)), pair_independent hu (hsingle u (by simp))⟩

end MO130401Bridge

namespace MO130401Common
open Set Cardinal MO130401Factor MO130401Force

theorem point_affine {D K : Type} [Field D] [Field K] [Algebra D K] {x y : K} {b m : D}
    (h : y = algebraMap D K b + algebraMap D K m * x)
    (e : factor (k := D) x y →ₐ[D] D) : point e 1 = b + m * point e 0 := by
  let A := factor (k := D) x y
  have hA : (second x y : A) = algebraMap D A b + algebraMap D A m * first x y := by
    apply Subtype.val_injective
    exact h
  change e (second x y) = b + m * e (first x y)
  rw [hA, map_add, map_mul, e.commutes, e.commutes]
  rfl

theorem swap_independent {D K : Type} [Field D] [Field K] [Algebra D K] {x u : K}
    (hi : AlgebraicIndependent D ![x, u]) : AlgebraicIndependent D ![u, x] := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have h : (![x,u] : Fin 2 → K) ∘ σ = ![u,x] := by
    funext j
    fin_cases j <;> simp [σ, Function.comp_def, Equiv.swap_apply_def]
  rw [← h]
  exact hi.comp σ σ.injective

theorem common_pair {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (D : IntermediateField k K) [IsAlgClosed D] (g : K ≃ₐ[k] K)
    (hd : ∀ a : K, ¬ AlgebraicIndependent D ![a, g a]) {x u : K}
    (hi : AlgebraicIndependent D ![x, u]) :
    ∃ b c m : D, g x = (b : K) + (m : K) * x ∧ g u = (c : K) + (m : K) * u := by
  let s := Set.range (algebraMap k D)
  have hs : s.Infinite := Set.infinite_range_of_injective (algebraMap k D).injective
  have hsum (a w : K) (t : D) (ht : t ∈ s) : ¬ AlgebraicIndependent D
      ![a + algebraMap D K t * w, g a + algebraMap D K t * g w] := by
    obtain ⟨q, rfl⟩ := ht
    have hh := hd (a + algebraMap k K q * w)
    rw [map_add, map_mul, g.commutes] at hh
    exact hh
  obtain ⟨f₀, f₁, hf⟩ := exists_distinct_points (y := g u) (by simpa using hi.transcendental 1)
  let m := (point f₁ - point f₀) 1 / (point f₁ - point f₀) 0
  obtain ⟨b, hb⟩ := force_affine hi (hd x) (hd u) s hs (hsum x u) f₀ f₁ hf
  obtain ⟨e₀, e₁, he⟩ := exists_distinct_points (y := g x) (by simpa using hi.transcendental 0)
  have hr : (point e₁ - point e₀) 1 / (point e₁ - point e₀) 0 = m := by
    change (point e₁ 1 - point e₀ 1) / (point e₁ 0 - point e₀ 0) = m
    have he' : point e₁ 0 - point e₀ 0 ≠ 0 := he
    rw [point_affine hb e₁, point_affine hb e₀, div_eq_iff he']
    change (b + m * point e₁ 0) - (b + m * point e₀ 0) = m * (point e₁ 0 - point e₀ 0)
    ring
  obtain ⟨c, hc⟩ := force_affine (swap_independent hi) (hd u) (hd x) s hs (hsum u x) e₀ e₁ he
  rw [hr] at hc
  exact ⟨b, c, m, hb, hc⟩

theorem affine_slope_unique {D K : Type} [Field D] [Field K] [Algebra D K]
    {x y : K} (hx : Transcendental D x) {b c m n : D}
    (h : y = algebraMap D K b + algebraMap D K m * x)
    (h' : y = algebraMap D K c + algebraMap D K n * x) : m = n := by
  by_contra hn
  have he : x = algebraMap D K ((c - b) / (m - n)) := by
    rw [map_div₀, map_sub, map_sub, eq_div_iff]
    · linear_combination h' - h
    · exact sub_ne_zero.mpr ((algebraMap D K).injective.ne hn)
  exact hx (he.symm ▸ isAlgebraic_algebraMap (A := K) ((c - b) / (m - n)))

theorem common_slope {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (D : IntermediateField k K) [IsAlgClosed D] (g : K ≃ₐ[k] K)
    (hD : ℵ₀ ≤ Algebra.trdeg D K) (hd : ∀ a : K, ¬ AlgebraicIndependent D ![a, g a]) :
    ∃ m : D, ∀ a : K, Transcendental D a → g a - (m : K) * a ∈ D := by
  have := trdeg_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hD).ne'
  obtain ⟨x, hx⟩ : ∃ x : K, Transcendental D x := Algebra.Transcendental.transcendental
  obtain ⟨u, hi, _⟩ := MO130401Bridge.exists_bridge hD hx hx
  obtain ⟨b, _, m, hb, _⟩ := common_pair D g hd hi
  refine ⟨m, fun a ha => ?_⟩
  obtain ⟨z, hix, hia⟩ := MO130401Bridge.exists_bridge hD hx ha
  obtain ⟨b', d, m', hb', hz⟩ := common_pair D g hd hix
  obtain ⟨c, d', n, hc, hz'⟩ := common_pair D g hd hia
  have h₁ : m = m' := affine_slope_unique hx hb hb'
  have h₂ : m' = n := affine_slope_unique (by simpa using hix.transcendental 1) hz hz'
  rw [← h₂, ← h₁] at hc
  rw [hc, add_sub_cancel_right]
  exact c.property

end MO130401Common


/-- The common slope is forced by comparing affine lines across independent inputs. -/
theorem OMA.solution : OMA.R_mo_130401_R1.H1 := by
  intro k K _ _ _ _ _ D hDc hD g hd
  letI : IsAlgClosed D := hDc
  exact MO130401Common.common_slope D g hD hd
