import OMAStatements.S_mo_477448
import Mathlib

namespace MO477448

open MvPolynomial
open scoped BigOperators

/-- Curry a polynomial in two sets of variables, then evaluate its coefficient polynomials. -/
theorem eval_curried {S T K : Type*} [CommSemiring K] (p : MvPolynomial (S ⊕ T) K)
    (x : S → K) (y : T → K) :
    (sumAlgEquiv K S T p).eval₂ (eval y) x = eval (Sum.elim x y) p := by
  let f : MvPolynomial (S ⊕ T) K →+* K :=
    (eval₂Hom (eval y) x).comp (sumAlgEquiv K S T).toRingHom
  have h : f = eval (Sum.elim x y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f]
    · rintro (i | j) <;> simp [f]
  exact DFunLike.congr_fun h p

/-- All right specializations are linear combinations of a fixed finite family of monomials. -/
theorem finite_separation {S T K : Type*} [CommSemiring K] (p : MvPolynomial (S ⊕ T) K) :
    ∃ support : Finset (S →₀ ℕ), ∃ coeffs : (S →₀ ℕ) → MvPolynomial T K,
      ∀ (x : S → K) (y : T → K),
        eval (Sum.elim x y) p =
          ∑ d ∈ support, eval y (coeffs d) * ∏ i ∈ d.support, x i ^ d i := by
  exact ⟨_, _, fun x y => (eval_curried p x y).symm.trans (eval₂_eq _ _ _)⟩

/-- Applying any fixed linear functional to a slice gives a polynomial in the remaining input. -/
theorem linear_functional_on_slice {S T K : Type*} [Field K]
    (p : MvPolynomial (S ⊕ T) K) (l : ((S → K) → K) →ₗ[K] K) :
    ∃ q : MvPolynomial T K, ∀ y, eval y q = l (fun x => eval (Sum.elim x y) p) := by
  obtain ⟨ds, coeffs, h⟩ := finite_separation p
  let monomialFunction (d : S →₀ ℕ) (x : S → K) := ∏ i ∈ d.support, x i ^ d i
  refine ⟨∑ d ∈ ds, coeffs d * C (l (monomialFunction d)), fun y => ?_⟩
  have heq : (fun x => eval (Sum.elim x y) p) =
      ∑ d ∈ ds, eval y (coeffs d) • monomialFunction d := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFunction]
    exact h x y
  simp only [heq, map_sum, map_mul, eval_C, map_smul, smul_eq_mul]

/-- A polynomial function with a polynomial reciprocal is constant. -/
theorem constant_of_polynomial_inverse {S K : Type*} [Field K] [Infinite K]
    (p q : MvPolynomial S K) (h : ∀ x : S → K, eval x p * eval x q = 1)
    (e : S → K) (he : eval e p = 1) : p = 1 := by
  have hpq : p * q = 1 := by
    apply MvPolynomial.funext
    intro x
    simpa only [map_mul, map_one] using h x
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_iff_exists_inv.mpr ⟨q, hpq⟩)
  rw [hc, eval_C] at he
  simp [hc, he]

/-- The span of all slices of a finite indexed family of polynomials is finite dimensional. -/
theorem finite_slice_span {S T I K : Type*} [Field K] [Fintype I]
    (p : I → MvPolynomial (S ⊕ T) K) :
    FiniteDimensional K (Submodule.span K
      (Set.range fun iy : I × (T → K) => fun x : S → K => eval (Sum.elim x iy.2) (p iy.1))) := by
  classical
  choose support coeffs h using fun i => finite_separation (p i)
  let monomialFunction (d : S →₀ ℕ) (x : S → K) := ∏ i ∈ d.support, x i ^ d i
  let exponents := Finset.univ.biUnion support
  let ambient := Submodule.span K (monomialFunction '' (exponents : Set (S →₀ ℕ)))
  let : FiniteDimensional K ambient :=
    Module.Finite.span_of_finite K (exponents.finite_toSet.image _)
  apply Submodule.finiteDimensional_of_le (S₂ := ambient)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨idx, y⟩, rfl⟩
  have heq : (fun x => eval (Sum.elim x y) (p idx)) =
      ∑ d ∈ support idx, eval y (coeffs idx d) • monomialFunction d := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFunction]
    exact h idx x y
  change (fun x => eval (Sum.elim x y) (p idx)) ∈ ambient
  rw [heq]
  refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨d, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hd⟩, rfl⟩

/-- The submodule spanned by the right translates of the given functions. -/
def translateSpan {G I K : Type*} [Group G] [Field K] (coord : I → G → K) :
    Submodule K (G → K) :=
  Submodule.span K (Set.range fun ig : I × G => fun x => coord ig.1 (x * ig.2))

private def translate {G K : Type*} [Group G] [Field K] (g : G) :
    (G → K) →ₗ[K] (G → K) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_mem {G I K : Type*} [Group G] [Field K] (coord : I → G → K)
    (g : G) {f : G → K} (hf : f ∈ translateSpan coord) :
    translate g f ∈ translateSpan coord := by
  have h : translateSpan coord ≤ (translateSpan coord).comap (translate g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, h⟩, rfl⟩
    change (fun x => coord i (x * g * h)) ∈ translateSpan coord
    rw [show (fun x => coord i (x * g * h)) = (fun x => coord i (x * (g * h))) by
      simp only [mul_assoc]]
    exact Submodule.subset_span ⟨(i, g * h), rfl⟩
  exact h hf

/-- The right translation action on the translate span, with composition in group order. -/
def translateRepresentation {G I K : Type*} [Group G] [Field K] (coord : I → G → K) :
    G →* Module.End K (translateSpan coord) where
  toFun g :=
    { toFun := fun f => ⟨translate g f, translate_mem coord g f.property⟩
      map_add' := fun f h => Subtype.ext (map_add (translate g) f.val h.val)
      map_smul' := fun r f => Subtype.ext (map_smul (translate g) r f.val) }
  map_one' := by
    ext f x
    change f.val (x * 1) = f.val x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f.val (x * (g * h)) = f.val (x * g * h)
    rw [mul_assoc]

/-- The original functions can be recovered from any matrix of the translate action. -/
theorem recover_from_matrix {G I J K : Type*} [Group G] [Field K] [Fintype J]
    (coord : I → G → K) (b : Module.Basis J K (translateSpan coord)) (i : I) :
    ∃ q : MvPolynomial (J × J) K, ∀ g : G,
      eval (fun jk => b.repr (translateRepresentation coord g (b jk.2)) jk.1) q = coord i g := by
  classical
  let v : translateSpan coord := ⟨coord i, Submodule.subset_span
    ⟨(i, 1), by funext x; simp⟩⟩
  let atOne : translateSpan coord →ₗ[K] K :=
    { toFun := fun f => f.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨∑ j, ∑ k, C (b.repr v j) * (C (atOne (b k)) * X (k, j)), fun g => ?_⟩
  let T := translateRepresentation coord g
  have h (j : J) : atOne (T (b j)) = ∑ k, atOne (b k) * b.repr (T (b j)) k := by
    conv_lhs => rw [← b.sum_repr (T (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc
    _ = ∑ j, b.repr v j * ∑ k, atOne (b k) * b.repr (T (b j)) k := by
      simp only [map_sum, map_mul, eval_C, eval_X, Finset.mul_sum, T]
    _ = atOne (T v) := by
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, h]
    _ = coord i g := by
      change coord i (1 * g) = coord i g
      rw [one_mul]

section CoordinateAction

variable {S K : Type*} [Field K] [law : Group (S → K)]

abbrev coordinateSpan (S K : Type*) [Field K] [Group (S → K)] :=
  translateSpan (fun i (x : S → K) => x i)

theorem finite_coordinateSpan [Fintype S] (p : S → MvPolynomial (S ⊕ S) K)
    (hp : ∀ (x y : S → K) i, eval (Sum.elim x y) (p i) = (law.mul x y) i) :
    FiniteDimensional K (coordinateSpan S K) := by
  have heq : (fun iy : S × (S → K) => fun x : S → K => eval (Sum.elim x iy.2) (p iy.1)) =
      (fun iy : S × (S → K) => fun x : S → K => (law.mul x iy.2) iy.1) := by
    funext iy x
    exact hp x iy.2 iy.1
  change FiniteDimensional K (Submodule.span K (Set.range (fun iy : S × (S → K) =>
    fun x => (law.mul x iy.2) iy.1)))
  rw [← heq]
  exact finite_slice_span p

/-- All matrix coefficients of right translation are polynomial in the group element. -/
theorem polynomial_coefficient (p : S → MvPolynomial (S ⊕ S) K)
    (hp : ∀ (x y : S → K) i, eval (Sum.elim x y) (p i) = (law.mul x y) i)
    (l : coordinateSpan S K →ₗ[K] K) (f : coordinateSpan S K) :
    ∃ q : MvPolynomial S K, ∀ g : S → K,
      eval g q = l (translateRepresentation (fun i (x : S → K) => x i) g f) := by
  obtain ⟨L, hL⟩ := l.exists_extend
  have hext (g : S → K) :
      l (translateRepresentation (fun i (x : S → K) => x i) g f) = L (translate g f.val) :=
    (DFunLike.congr_fun hL (translateRepresentation (fun i (x : S → K) => x i) g f)).symm
  simp only [hext]
  obtain ⟨f, hf⟩ := f
  change ∃ q : MvPolynomial S K, ∀ g : S → K, eval g q = L (translate g f)
  refine Submodule.span_induction (p := fun f _ => ∃ q : MvPolynomial S K,
    ∀ g : S → K, eval g q = L (translate g f)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨i, a⟩, rfl⟩
    let r := bind₁ (Sum.elim p fun j => C (a j)) (p i)
    obtain ⟨q, hq⟩ := linear_functional_on_slice r L
    refine ⟨q, fun g => (hq g).trans (congrArg L ?_)⟩
    funext x
    change eval (Sum.elim x g) r = (law.mul (law.mul x g) a) i
    have hh : (fun j => eval (Sum.elim x g) (Sum.elim p (fun j => C (a j)) j)) =
        Sum.elim (law.mul x g) a := by
      funext j
      cases j with
      | inl j => exact hp x g j
      | inr j => simp
    rw [show eval (Sum.elim x g) r = eval (Sum.elim (law.mul x g) a) (p i) by
      change eval₂Hom (RingHom.id K) (Sum.elim x g) (bind₁ _ _) = _
      rw [eval₂Hom_bind₁]
      change eval (fun j => eval (Sum.elim x g) (Sum.elim p (fun j => C (a j)) j)) (p i) = _
      rw [hh]]
    exact hp (law.mul x g) a i
  · exact ⟨0, fun g => by simp⟩
  · rintro f h _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun g => by simp [ha, hb]⟩
  · rintro c f _ ⟨a, ha⟩
    exact ⟨C c * a, fun g => by simp [ha, smul_eq_mul]⟩

end CoordinateAction

end MO477448

namespace MO477448

open scoped commutatorElement Matrix

private theorem eq_one_of_continuous_pow {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℂ) (hf : Continuous f) {n : ℕ} (hn : 0 < n)
    (hpow : ∀ x, f x ^ n = 1) (e : X) (he : f e = 1) :
    ∀ x, f x = 1 := by
  let p : Polynomial ℂ := Polynomial.X ^ n - 1
  have hp : p ≠ 0 := by
    intro hz
    have hh := congrArg (fun q : Polynomial ℂ => q.eval 0) hz
    simp [p, zero_pow hn.ne'] at hh
  have hs : (Set.range f).Finite := by
    refine p.roots.toFinset.finite_toSet.subset ?_
    rintro z ⟨x, rfl⟩
    change f x ∈ p.roots.toFinset
    simp [Polynomial.mem_roots hp, p, hpow]
  have hc : IsPreconnected (Set.range f) := isPreconnected_range hf
  have hsub : (Set.range f).Subsingleton :=
    Set.not_nontrivial_iff.mp (fun h => (hc.infinite_of_nontrivial h) hs)
  intro x
  exact (hsub ⟨x, rfl⟩ ⟨e, rfl⟩).trans he

private theorem det_commutator {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (x y : G) :
    LinearMap.det (ρ ⁅x, y⁆) = 1 := by
  let d : G →* ℂ := LinearMap.det.comp ρ
  have hi (g : G) : d g * d g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  change d ⁅x, y⁆ = 1
  rw [commutatorElement_def]
  simp only [map_mul]
  calc
    d x * d y * d x⁻¹ * d y⁻¹ = (d x * d x⁻¹) * (d y * d y⁻¹) := by ring
    _ = 1 := by rw [hi, hi, mul_one]

/-- On an irreducible complex representation of a connected nilpotent group,
each element acts by a scalar, provided that every matrix coefficient is continuous. -/
theorem scalar_of_irreducible {G V : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hcont : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => l (ρ g v)) :
    ∀ g : G, ∃ c : ℂ, ρ g = c • 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, _, hl⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℂ V) →ₗ[ℂ] ℂ) (by simpa using hv) 1
  have scalar_value (a : G) (c : ℂ) (h : ρ a = c • 1) : l (ρ a v) = c := by
    simp [h, hl]
  have allScalar (n : ℕ) : ∀ g ∈ Subgroup.upperCentralSeries G n,
      ∃ c : ℂ, ρ g = c • 1 := by
    induction n with
    | zero =>
      intro g hg
      have he : g = 1 := by simpa [Subgroup.upperCentralSeries_zero] using hg
      exact ⟨1, by simp [he]⟩
    | succ n ih =>
      intro g hg
      have hs (h : G) := ih ⁅g, h⁆ (Subgroup.mem_upperCentralSeries_succ_iff.mp hg h)
      let f (h : G) := l (ρ ⁅g, h⁆ v)
      have hcg : Continuous (fun h : G => ⁅g, h⁆) := by
        simp only [commutatorElement_def]
        fun_prop
      have hf : Continuous f := (hcont l v).comp hcg
      have hpow (h : G) : f h ^ Module.finrank ℂ V = 1 := by
        obtain ⟨c, hc⟩ := hs h
        have hd := det_commutator ρ g h
        rw [hc, LinearMap.det_smul, map_one, mul_one] at hd
        rw [show f h = c from scalar_value _ _ hc]
        exact hd
      have hone := eq_one_of_continuous_pow f hf Module.finrank_pos hpow 1 (by
        change l (ρ ⁅g, (1 : G)⁆ v) = 1
        simp [hl])
      have hcomm (h : G) : ρ g * ρ h = ρ h * ρ g := by
        obtain ⟨c, hc⟩ := hs h
        have he : c = 1 := (scalar_value _ _ hc).symm.trans (hone h)
        have hgh : ⁅g, h⁆ * (h * g) = g * h := by simp [commutatorElement_def, mul_assoc]
        have hh := congrArg ρ hgh
        simpa [map_mul, hc, he] using hh.symm
      let F : Representation.IntertwiningMap ρ ρ :=
        { toLinearMap := ρ g
          isIntertwining' := fun h => hcomm h }
      have hb : Function.Bijective (algebraMap ℂ (Representation.IntertwiningMap ρ ρ)) :=
        Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      obtain ⟨c, hc⟩ := hb.2 F
      exact ⟨c, congrArg Representation.IntertwiningMap.toLinearMap hc.symm⟩
  have ht : Subgroup.upperCentralSeries G (Group.nilpotencyClass G) = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr le_rfl
  exact fun g => allScalar _ g (ht ▸ Subgroup.mem_top g)

/-- Restricting to a nonzero invariant subspace of smallest dimension gives
an irreducible representation. -/
private theorem exists_irreducible_subrepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ P : Subrepresentation ρ, Nontrivial P.toSubmodule ∧ P.toRepresentation.IsIrreducible := by
  let rank (P : Subrepresentation ρ) := Module.finrank ℂ P.toSubmodule
  have hwf : WellFounded (InvImage (· < ·) rank) := InvImage.wf rank Nat.lt_wfRel.wf
  have hne : {P : Subrepresentation ρ | P.toSubmodule ≠ ⊥}.Nonempty :=
    ⟨⊤, top_ne_bot⟩
  obtain ⟨P, hP, hmin⟩ := hwf.has_min _ hne
  have hP' : P.toSubmodule ≠ ⊥ := hP
  let : Nontrivial P.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hP'
  refine ⟨P, inferInstance, isSimpleOrder_iff_isAtom_top.mpr ?_⟩
  refine isAtom_iff_le_of_ge.mpr ⟨?_, ?_⟩
  · intro h
    have hh := congrArg Subrepresentation.toSubmodule h
    exact (top_ne_bot : (⊤ : Submodule ℂ P.toSubmodule) ≠ ⊥) hh
  · intro Q hQ _
    let Q' : Subrepresentation ρ :=
      { toSubmodule := Q.toSubmodule.map P.toSubmodule.subtype
        apply_mem_toSubmodule := fun g w hw => by
          change w ∈ Q.toSubmodule.map P.toSubmodule.subtype at hw
          obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hw
          exact Submodule.mem_map.mpr ⟨P.toRepresentation g z, Q.apply_mem_toSubmodule g hz, rfl⟩ }
    have hmap := Submodule.map_injective_of_injective (f := P.toSubmodule.subtype) Subtype.val_injective
    have hQ' : Q'.toSubmodule ≠ ⊥ := by
      intro he
      apply hQ
      apply Subrepresentation.toSubmodule_injective
      apply hmap
      change Q.toSubmodule.map P.toSubmodule.subtype = (⊥ : Submodule ℂ P.toSubmodule).map _
      rw [Submodule.map_bot]
      exact he
    have hle : Q'.toSubmodule ≤ P.toSubmodule := by
      rw [← Submodule.map_subtype_top P.toSubmodule]
      exact Submodule.map_mono le_top
    have heq : Q'.toSubmodule = P.toSubmodule := by
      by_contra hne
      exact hmin Q' hQ' (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne))
    have hQtop : Q = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      apply hmap
      change Q.toSubmodule.map P.toSubmodule.subtype = (⊤ : Submodule ℂ P.toSubmodule).map _
      rw [Submodule.map_subtype_top]
      exact heq
    exact hQtop.ge

/-- A common fixed vector exists if the representation has continuous
coefficients and every normalized coefficient with a reciprocal is constant. -/
theorem exists_complex_fixed_vector {G V : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V)
    (hcont : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => l (ρ g v))
    (hunit : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), l v = 1 →
      (∀ g, l (ρ g v) * l (ρ g⁻¹ v) = 1) → ∀ g, l (ρ g v) = 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  obtain ⟨P, hP, hI⟩ := exists_irreducible_subrepresentation ρ
  let := hP
  let := hI
  have hPcont (l : P.toSubmodule →ₗ[ℂ] ℂ) (v : P.toSubmodule) :
      Continuous fun g => l (P.toRepresentation g v) := by
    obtain ⟨L, hL⟩ := l.exists_extend
    convert hcont L v.val using 1
    funext g
    exact (DFunLike.congr_fun hL (P.toRepresentation g v)).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : P.toSubmodule)
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨l, _, hl⟩ := LinearMap.exists_extend_of_notMem
    (v := v.val) (0 : (⊥ : Submodule ℂ V) →ₗ[ℂ] ℂ) (by simpa using hv') 1
  have hs (g : G) : ρ g v.val = l (ρ g v.val) • v.val := by
    obtain ⟨c, hc⟩ := scalar_of_irreducible P.toRepresentation hPcont g
    have hEq : ρ g v.val = c • v.val := congrArg Subtype.val (DFunLike.congr_fun hc v)
    rw [hEq]
    simp [hl]
  have hu (g : G) : l (ρ g v.val) * l (ρ g⁻¹ v.val) = 1 := by
    calc
      _ = l (ρ g (ρ g⁻¹ v.val)) := by
        conv_rhs => rw [hs g⁻¹]
        simp [smul_eq_mul, mul_comm]
      _ = 1 := by
        change l ((ρ g * ρ g⁻¹) v.val) = 1
        rw [← map_mul, mul_inv_cancel, map_one]
        exact hl
  exact ⟨v.val, hv', fun g => by rw [hs g, hunit _ _ hl hu g, one_smul]⟩

/-- A complex polynomial with a polynomial reciprocal on real inputs is constant.
Real inputs are an infinite set in each coordinate, so this is a polynomial identity. -/
theorem constant_of_inverse_on_real_inputs {S : Type*}
    (p q : MvPolynomial S ℂ)
    (h : ∀ x : S → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) p *
      MvPolynomial.eval (fun i => (x i : ℂ)) q = 1)
    (e : S → ℝ) (he : MvPolynomial.eval (fun i => (e i : ℂ)) p = 1) :
    p = 1 := by
  have hpq : p * q = 1 := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    choose y hy using fun i => hx i (Set.mem_univ i)
    have hxy : (fun i => (y i : ℂ)) = x := funext hy
    simpa only [map_mul, map_one, hxy] using h y
  obtain ⟨c, _, hc⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_iff_exists_inv.mpr ⟨q, hpq⟩)
  rw [hc, MvPolynomial.eval_C] at he
  simp [hc, he]

/-- A complex representation with polynomial coefficients and polynomial inverse
coefficients in real affine coordinates has a common fixed vector. -/
theorem exists_complex_fixed_vector_of_polynomial {G V S : Type*}
    [Group G] [Group.IsNilpotent G] [TopologicalSpace G] [PreconnectedSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (point : G ≃ (S → ℝ)) (hpoint : Continuous point)
    (ρ : Representation ℂ G V)
    (hpoly : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), ∃ p : MvPolynomial S ℂ, ∀ g,
      MvPolynomial.eval (fun i => ((point g) i : ℂ)) p = l (ρ g v))
    (hinv : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), ∃ q : MvPolynomial S ℂ, ∀ g,
      MvPolynomial.eval (fun i => ((point g) i : ℂ)) q = l (ρ g⁻¹ v)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  apply exists_complex_fixed_vector ρ
  · intro l v
    obtain ⟨p, hp⟩ := hpoly l v
    simp_rw [← hp]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hpoint))
  · intro l v hl hu g
    obtain ⟨p, hp⟩ := hpoly l v
    obtain ⟨q, hq⟩ := hinv l v
    have hc : p = 1 := constant_of_inverse_on_real_inputs p q (fun x => by
      obtain ⟨a, rfl⟩ := point.surjective x
      rw [hp, hq]
      exact hu a) (point 1) (by simp [hp, hl])
    simpa [hc] using (hp g).symm

private theorem coefficient_of_complex_matrix {G S J : Type*} [Fintype J]
    (point : G → S → ℝ) (M : G → Matrix J J ℝ)
    (hM : ∀ i j, ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g i j)
    (l : (J → ℂ) →ₗ[ℂ] ℂ) (v : J → ℂ) :
    ∃ p : MvPolynomial S ℂ, ∀ g,
      MvPolynomial.eval (fun i => ((point g) i : ℂ)) p =
        l (((M g).map Complex.ofReal) *ᵥ v) := by
  classical
  choose p hp using hM
  refine ⟨∑ i, ∑ j, MvPolynomial.C (l (Pi.single i 1) * v j) *
    MvPolynomial.map Complex.ofRealHom (p i j), fun g => ?_⟩
  have he (i j : J) :
      MvPolynomial.eval (fun k => ((point g) k : ℂ))
        (MvPolynomial.map Complex.ofRealHom (p i j)) = (M g i j : ℂ) := by
    rw [← MvPolynomial.eval₂_eq_eval_map]
    calc
      _ = Complex.ofRealHom (MvPolynomial.eval (point g) (p i j)) := by
        change _ = Complex.ofRealHom ((p i j).eval₂ (RingHom.id ℝ) (point g))
        rw [MvPolynomial.eval₂_comp_left]
        rfl
      _ = _ := congrArg Complex.ofRealHom (hp i j g)
  let w := ((M g).map Complex.ofReal) *ᵥ v
  have hw : w = ∑ i, w i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply]
  calc
    _ = ∑ i, ∑ j, l (Pi.single i 1) * v j * (M g i j : ℂ) := by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, he]
    _ = l w := by
      conv_rhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, w, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A real matrix representation with polynomial entries and polynomial inverse
entries has a real fixed vector whenever the dimension is positive. -/
theorem exists_real_matrix_fixed_vector {G S J : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [Fintype J]
    [DecidableEq J] [Nonempty J] (point : G ≃ (S → ℝ)) (hpoint : Continuous point)
    (M : G →* Matrix J J ℝ)
    (hM : ∀ i j, ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g i j)
    (hInv : ∀ i j, ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g⁻¹ i j) :
    ∃ v : J → ℝ, v ≠ 0 ∧ ∀ g, M g *ᵥ v = v := by
  let ρ : Representation ℂ G (J → ℂ) :=
    Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
      ((Complex.ofRealHom.mapMatrix : Matrix J J ℝ →+* Matrix J J ℂ).toMonoidHom.comp M)
  obtain ⟨v, hv, hfix⟩ := exists_complex_fixed_vector_of_polynomial point hpoint ρ
    (coefficient_of_complex_matrix point M hM)
    (coefficient_of_complex_matrix point (fun g => M g⁻¹) hInv)
  have he (g : G) : ((M g).map Complex.ofReal) *ᵥ v = v := hfix g
  have hr (g : G) : M g *ᵥ (fun j => (v j).re) = fun j => (v j).re := by
    funext i
    have hh := congrArg (fun z : J → ℂ => (z i).re) (he g)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using hh
  have hi (g : G) : M g *ᵥ (fun j => (v j).im) = fun j => (v j).im := by
    funext i
    have hh := congrArg (fun z : J → ℂ => (z i).im) (he g)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_im] using hh
  by_cases hn : (fun j => (v j).re) = 0
  · refine ⟨_, ?_, hi⟩
    intro hz
    apply hv
    funext j
    exact Complex.ext (congrFun hn j) (congrFun hz j)
  · exact ⟨_, hn, hr⟩

/-- The dual action on real row vectors gives a nonzero invariant functional. -/
theorem exists_real_matrix_fixed_covector {G S J : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [Fintype J]
    [DecidableEq J] [Nonempty J] (point : G ≃ (S → ℝ)) (hpoint : Continuous point)
    (M : G →* Matrix J J ℝ)
    (hM : ∀ i j, ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g i j)
    (hInv : ∀ i j, ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g⁻¹ i j) :
    ∃ l : (J → ℝ) →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ g v, l (M g *ᵥ v) = l v := by
  let D : G →* Matrix J J ℝ :=
    { toFun := fun g => (M g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := by intro g h; simp [mul_inv_rev, Matrix.transpose_mul] }
  have hd i j : ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = D g i j := hInv j i
  have hdi i j : ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = D g⁻¹ i j := by
    simpa [D] using hM j i
  obtain ⟨w, hw, hfix⟩ := exists_real_matrix_fixed_vector point hpoint D hd hdi
  let l : (J → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => w ⬝ᵥ v
      map_add' := fun x y => dotProduct_add w x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  refine ⟨l, ?_, ?_⟩
  · intro hn
    apply hw
    funext j
    have hh := DFunLike.congr_fun hn (Pi.single j 1)
    simpa [l] using hh
  · intro g v
    have hh : (M g)ᵀ *ᵥ w = w := by simpa [D] using hfix g⁻¹
    change w ⬝ᵥ (M g *ᵥ v) = w ⬝ᵥ v
    rw [← Matrix.dotProduct_transpose_mulVec, hh, dotProduct_comm]

/-- The basis-free form of the fixed covector theorem. -/
theorem exists_fixed_covector {G S V : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (point : G ≃ (S → ℝ)) (hpoint : Continuous point) (ρ : Representation ℝ G V)
    (hpoly : ∀ (l : V →ₗ[ℝ] ℝ) (v : V), ∃ p : MvPolynomial S ℝ, ∀ g,
      MvPolynomial.eval (point g) p = l (ρ g v))
    (hinv : ∀ (l : V →ₗ[ℝ] ℝ) (v : V), ∃ q : MvPolynomial S ℝ, ∀ g,
      MvPolynomial.eval (point g) q = l (ρ g⁻¹ v)) :
    ∃ l : V →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ g v, l (ρ g v) = l v := by
  let b := Module.finBasis ℝ V
  have : Nonempty (Fin (Module.finrank ℝ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let M := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ
  have hp i j : ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g i j := by
    simpa [M, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
      using hpoly (b.coord i) (b j)
  have hi i j : ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = M g⁻¹ i j := by
    simpa [M, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
      using hinv (b.coord i) (b j)
  obtain ⟨l, hl, hfix⟩ := exists_real_matrix_fixed_covector point hpoint M hp hi
  refine ⟨l.comp b.equivFun.toLinearMap, ?_, ?_⟩
  · intro hn
    apply hl
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := b.equivFun.surjective x
    exact DFunLike.congr_fun hn v
  · intro g v
    change l (b.repr (ρ g v)) = l (b.repr v)
    rw [← LinearMap.toMatrix_mulVec_repr b b]
    exact hfix g (b.equivFun v)

/-- Splitting off one vector with functional value one realizes a hyperplane
and a one-dimensional quotient as an explicit product. -/
def splitCovector {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l : V →ₗ[ℝ] ℝ) (v : V) (hv : l v = 1) :
    V ≃ₗ[ℝ] (LinearMap.ker l × ℝ) where
  toFun x := (⟨x - l x • v, by simp [hv]⟩, l x)
  invFun x := x.1.val + x.2 • v
  left_inv x := sub_add_cancel x (l x • v)
  right_inv x := by
    obtain ⟨⟨x, hx⟩, r⟩ := x
    change l x = 0 at hx
    apply Prod.ext
    · apply Subtype.ext
      change x + r • v - l (x + r • v) • v = x
      simp [hx, hv]
    · change l (x + r • v) = r
      simp [hx, hv]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - l (x + y) • v = (x - l x • v) + (y - l y • v)
      rw [map_add, add_smul]
      abel
    · exact map_add l x y
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - l (c • x) • v = c • (x - l x • v)
      rw [map_smul, smul_sub, smul_assoc]
    · exact map_smul l c x

/-- Appending a lift of the quotient basis preserves the unitriangular equations. -/
private theorem extend_unitriangular_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {l : V →ₗ[ℝ] ℝ} {v : V} (hv : l v = 1) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ l.ker) :
    ∃ B : Module.Basis (Fin (n + 1)) ℝ V,
      ∀ T : V →ₗ[ℝ] V, ∀ hT : ∀ x, l (T x) = l x,
        (∀ i j : Fin n, j < i →
          b.repr ⟨T (b j).val, by rw [LinearMap.mem_ker, hT]; exact (b j).property⟩ i = 0) →
        (∀ i : Fin n,
          b.repr ⟨T (b i).val, by rw [LinearMap.mem_ker, hT]; exact (b i).property⟩ i = 1) →
        (∀ i j, j < i → B.repr (T (B j)) i = 0) ∧ (∀ i, B.repr (T (B i)) i = 1) := by
  let split := splitCovector l v hv
  let P := b.prod (Module.Basis.singleton (Fin 1) ℝ)
  let B := (P.map split.symm).reindex finSumFinEquiv
  refine ⟨B, fun T hT hzero hone => ?_⟩
  have bi (i : Fin n) : B (finSumFinEquiv (Sum.inl i)) = (b i).val := by
    simp [B, P, split, splitCovector]
  have bj (i : Fin 1) : B (finSumFinEquiv (Sum.inr i)) = v := by
    simp [B, P, split, splitCovector]
  have bri (x : V) (i : Fin n) :
      B.repr x (finSumFinEquiv (Sum.inl i)) = b.repr (split x).1 i := by
    simp [B, P]
  have brj (x : V) (i : Fin 1) :
      B.repr x (finSumFinEquiv (Sum.inr i)) = l x := by
    simp [B, P, split, splitCovector]
  have hk (j : Fin n) :
      (split (T (b j).val)).1 =
        ⟨T (b j).val, by rw [LinearMap.mem_ker, hT]; exact (b j).property⟩ := by
    apply Subtype.ext
    have hz : l (b j).val = 0 := (b j).property
    simp [split, splitCovector, hT, hz]
  constructor
  · intro i j hij
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [bi, bri, hk]
        exact hzero i j (by simpa only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hij)
      | inr j =>
        exfalso
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
        omega
    | inr i =>
      cases j with
      | inl j => rw [bi, brj, hT]; exact (b j).property
      | inr j => exact (hij.ne (congrArg finSumFinEquiv (congrArg Sum.inr (Subsingleton.elim j i)))).elim
  · intro i
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective i
    cases i with
    | inl i => rw [bi, bri, hk]; exact hone i
    | inr i => rw [bj, brj, hT, hv]

/-- A polynomial real representation of a connected nilpotent group admits
a basis with upper unitriangular action in real affine coordinates. -/
theorem exists_unitriangular_basis {G S V : Type*} [Group G] [Group.IsNilpotent G]
    [TopologicalSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (point : G ≃ (S → ℝ)) (hpoint : Continuous point) (ρ : Representation ℝ G V)
    (hpoly : ∀ (l : V →ₗ[ℝ] ℝ) (v : V), ∃ p : MvPolynomial S ℝ, ∀ g,
      MvPolynomial.eval (point g) p = l (ρ g v))
    (hinv : ∀ (l : V →ₗ[ℝ] ℝ) (v : V), ∃ q : MvPolynomial S ℝ, ∀ g,
      MvPolynomial.eval (point g) q = l (ρ g⁻¹ v)) :
    ∃ n : ℕ, ∃ b : Module.Basis (Fin n) ℝ V,
      ∀ g, (∀ i j, j < i → b.repr (ρ g (b j)) i = 0) ∧ (∀ i, b.repr (ρ g (b i)) i = 1) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Module.finrank ℝ V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hz : d = 0
    · have hdim : Module.finrank ℝ V = 0 := hd.trans hz
      let b := (Module.finBasis ℝ V).reindex (finCongr hdim)
      exact ⟨0, b, fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
      obtain ⟨l, hl, hfix⟩ := exists_fixed_covector point hpoint ρ hpoly hinv
      obtain ⟨v, hv⟩ := (Module.Dual.range_eq_top_of_ne_zero hl ▸
        (Submodule.mem_top : (1 : ℝ) ∈ (⊤ : Submodule ℝ ℝ)) : (1 : ℝ) ∈ LinearMap.range l)
      let τ : Representation ℝ G l.ker := ρ.subrepresentation l.ker (fun g x hx => by
        change l (ρ g x) = 0
        rw [hfix]
        exact hx)
      have hp (f : l.ker →ₗ[ℝ] ℝ) (x : l.ker) :
          ∃ p : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) p = f (τ g x) := by
        obtain ⟨F, hF⟩ := f.exists_extend
        obtain ⟨p, hp⟩ := hpoly F x.val
        exact ⟨p, fun g => (hp g).trans (DFunLike.congr_fun hF (τ g x))⟩
      have hi (f : l.ker →ₗ[ℝ] ℝ) (x : l.ker) :
          ∃ q : MvPolynomial S ℝ, ∀ g, MvPolynomial.eval (point g) q = f (τ g⁻¹ x) := by
        obtain ⟨F, hF⟩ := f.exists_extend
        obtain ⟨q, hq⟩ := hinv F x.val
        exact ⟨q, fun g => (hq g).trans (DFunLike.congr_fun hF (τ g⁻¹ x))⟩
      have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hl
      have hlt : Module.finrank ℝ l.ker < d := by omega
      obtain ⟨n, b, hb⟩ := ih _ hlt τ hp hi rfl
      obtain ⟨B, hB⟩ := extend_unitriangular_basis hv b
      exact ⟨n + 1, B, fun g => hB (ρ g) (hfix g) (hb g).1 (hb g).2⟩

end MO477448
namespace MO477448

open MvPolynomial
open OMA.S_mo_477448

private theorem actionMatrix_one {G V : Type*} [mon : Monoid G]
    [AddCommGroup V] [Module ℝ V] {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (ρ : Representation ℝ G V) :
    LinearMap.toMatrixAlgEquiv b (ρ 1) = 1 :=
  ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ).map_one

private theorem actionMatrix_mul {G V : Type*} [mon : Monoid G]
    [AddCommGroup V] [Module ℝ V] {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (ρ : Representation ℝ G V) (x y : G) :
    LinearMap.toMatrixAlgEquiv b (ρ (x * y)) =
      LinearMap.toMatrixAlgEquiv b (ρ x) * LinearMap.toMatrixAlgEquiv b (ρ y) :=
  ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ).map_mul x y

theorem solve (n : ℕ) (law : Group (Fin n → ℝ)) (h : PolynomialGroupLaw n law)
    (hnil : @Group.IsNilpotent (Fin n → ℝ) law) :
    ∃ m : ℕ, 0 < m ∧ HasUnitriangularEmbedding n m law := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by decide, (fun _ _ => 1), Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro i j hij
        exact (hij.ne (Subsingleton.elim j i)).elim
      · intro i
        simp [matrixMap]
    · ext i j
      have he : i = j := Subsingleton.elim _ _
      simp [matrixMap, Matrix.one_apply, he]
    · intro x y
      ext i j
      simp [matrixMap, Matrix.mul_apply]
    · exact fun _ i => Fin.elim0 i
  obtain ⟨p, q, hp, hq⟩ := h
  let : Group (Fin n → ℝ) := law
  let : Monoid (Fin n → ℝ) := law.toMonoid
  let : Group.IsNilpotent (Fin n → ℝ) := hnil
  let : IsTopologicalGroup (Fin n → ℝ) :=
    { continuous_mul := by
        change Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => law.mul z.1 z.2)
        apply continuous_pi
        intro i
        simp_rw [← hp]
        refine (MvPolynomial.continuous_eval (p i)).comp (continuous_pi ?_)
        rintro (j | j)
        · exact (continuous_apply j).comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      continuous_inv := by
        change Continuous (fun x : Fin n → ℝ => law.inv x)
        apply continuous_pi
        intro i
        simp_rw [← hq]
        exact MvPolynomial.continuous_eval (q i) }
  let W := coordinateSpan (Fin n) ℝ
  let : FiniteDimensional ℝ W := finite_coordinateSpan p hp
  let ρ : Representation ℝ (Fin n → ℝ) W :=
    translateRepresentation (fun i (x : Fin n → ℝ) => x i)
  have hc (l : W →ₗ[ℝ] ℝ) (v : W) : ∃ f : MvPolynomial (Fin n) ℝ, ∀ g, eval g f = l (ρ g v) :=
    polynomial_coefficient p hp l v
  have hi (l : W →ₗ[ℝ] ℝ) (v : W) :
      ∃ f : MvPolynomial (Fin n) ℝ, ∀ g, eval g f = l (ρ (law.inv g) v) := by
    obtain ⟨f, hf⟩ := hc l v
    refine ⟨bind₁ q f, fun g => ?_⟩
    change eval₂Hom (RingHom.id ℝ) g (bind₁ q f) = _
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval g (q i)) f = _
    simp_rw [hq]
    exact hf (law.inv g)
  obtain ⟨m, b, hb⟩ := exists_unitriangular_basis (Equiv.refl (Fin n → ℝ)) continuous_id ρ hc hi
  have hpos : 0 < m := by
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hw : (fun x : Fin n → ℝ => x i) ∈ W := by
      apply Submodule.subset_span
      refine ⟨(i, law.one), ?_⟩
      funext x
      exact congrFun (@mul_one _ law.toMulOneClass x) i
    have hne : (⟨fun x : Fin n → ℝ => x i, hw⟩ : W) ≠ 0 := by
      intro hz
      have he := congrArg (fun w : W => w.val (fun _ => 1)) hz
      exact one_ne_zero he
    have : Nontrivial W := ⟨⟨_, 0, hne⟩⟩
    have hd := Module.finrank_pos (R := ℝ) (M := W)
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at hd
  classical
  choose entry hentry using fun i j => hc (b.coord i) (b j)
  choose recover hrec using fun i : Fin n => recover_from_matrix (fun i (x : Fin n → ℝ) => x i) b i
  have hmat (g : Fin n → ℝ) : matrixMap entry g = LinearMap.toMatrixAlgEquiv b (ρ g) := by
    ext i j
    simpa [matrixMap, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
      using hentry i j g
  refine ⟨m, hpos, entry, recover, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hmat]
    constructor
    · intro i j hlt
      simpa [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply] using (hb g).1 i j hlt
    · intro i
      simpa [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply] using (hb g).2 i
  · rw [hmat]
    change LinearMap.toMatrixAlgEquiv b (ρ law.one) = 1
    exact actionMatrix_one (mon := law.toMonoid) b ρ
  · intro x y
    rw [hmat, hmat, hmat]
    change LinearMap.toMatrixAlgEquiv b (ρ (law.mul x y)) = _
    exact actionMatrix_mul (mon := law.toMonoid) b ρ x y
  · intro g i
    rw [hmat]
    simpa [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply] using hrec i g

end MO477448

theorem OMA.solution : type_of% @OMA.S_mo_477448.main := MO477448.solve
