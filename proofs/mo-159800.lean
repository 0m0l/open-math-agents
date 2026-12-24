import OMAStatements.S_mo_159800

/-!
# MO 159800. A double cover with nonvanishing in degree one

The question is from https://mathoverflow.net/questions/159800 (local source.txt).
The resolution and cohomology conventions in OMAStatements.S_mo_159800
are those attributed there to Schwede, arXiv:0903.4125, Theorem 4.6,
and the Stacks Project, Lemma 30.2.6. We verify the chart conditions and
the Čech obstruction directly.
The surface is a double cover of a blown-up plane. The obstruction is represented
by a function on a Cartier divisor. The coordinate table and the geometry
behind the construction are described above GeometricData.

## Guide to the checked implications

* obstruction constructs the Čech class directly, using the global functions
  theorem in Mathlib.AlgebraicGeometry.Morphisms.Proper.
* integral_of_rings and cohen_macaulay use Mathlib's quadratic algebra, the
  incomparability theorem (Ideal.GoingUp), Krull's principal ideal theorem
  (Ideal.KrullsHeightTheorem) and flat base change for weakly regular sequences
  (RingTheory.Regular.Flat).
* from_charts constructs the two bundles and proves the failure in degree one.
  These arguments use exactly the transition and cochain conventions in the
  imported statement.
* Two gives the two-open Čech contraction. Resolution.direct_image and
  Resolution.iso_off prove the statement's global function condition using
  Mathlib's theory of closed immersions, proper morphisms and function fields.
  Crossing.at_of_two completes the local equations to systems of parameters.
  Resolution.chart assembles the affine resolution test from the question.
* Cone builds projective models from explicit homogeneous coordinates using
  Mathlib's properness theorem for Proj. Surface applies it to the double
  cover and Space to the two affine charts of an embedded blowup. The
  normal crossings checks use first derivatives computed with dual numbers.
* suffices_geometry combines the implications. All citations to external
  mathematical results in the formal part refer to the imported Mathlib lemmas
  invoked in the proofs.
-/

open OMA.S_mo_159800
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

namespace DivisorObstruction

variable {X : Scheme.{0}} {r : ℕ} {U : Fin r → X.Opens}
variable {L : Glue U} {s : Family U}

private lemma restrict_twice {V W Z : X.Opens} (h : V ≤ W) (k : W ≤ Z) (x : Γ(X, Z)) :
    res h (res k x) = res (h.trans k) x :=
  TopCat.Presheaf.restrict_restrict (F := X.presheaf) h k x

private lemma r_mul {V W : X.Opens} (h : V ≤ W) (x y : Γ(X, W)) :
    res h (x * y) = res h x * res h y :=
  map_mul (X.presheaf.map (homOfLE h).op).hom _ _

private lemma r_sub {V W : X.Opens} (h : V ≤ W) (x y : Γ(X, W)) :
    res h (x - y) = res h x - res h y :=
  map_sub (X.presheaf.map (homOfLE h).op).hom _ _

private lemma inverse_frame (hs : Compatible L s) {V : X.Opens} (i j : Fin r)
    (hi : V ≤ U i) (hj : V ≤ U j) :
    res hi (s i) * tr (U := U) (fun a b => (L a b)⁻¹) i j hi hj = res hj (s j) := by
  rw [hs i j V hi hj, mul_right_comm]
  unfold tr
  rw [← r_mul, Units.mul_inv]
  exact (congrArg (· * res hj (s j)) (map_one (X.presheaf.map (homOfLE (le_inf hi hj)).op).hom)).trans
    (one_mul _)

private lemma cancel_res [AlgebraicGeometry.IsIntegral X]
    {V W : X.Opens} (h : V ≤ W) {a : Γ(X, W)} (ha : a ≠ 0)
    {b : Γ(X, V)} (hab : res h a * b = 0) : b = 0 := by
  by_cases hn : Nonempty V
  · have hne : res h a ≠ 0 := by
      intro he
      exact ha (map_injective_of_isIntegral X (homOfLE h) (he.trans
        (map_zero (X.presheaf.map (homOfLE h).op).hom).symm))
    exact (mul_eq_zero.mp hab).resolve_left hne
  · have he : V = ⊥ := by
      ext x
      exact iff_of_false (fun hx => hn ⟨⟨x,hx⟩⟩) (by simp)
    subst V
    exact Subsingleton.elim _ _

private lemma below {n : ℕ} (a : Fin n → Fin r) (i : Fin n) :
    overlap U a ≤ U (a i) := iInf_le _ _

private lemma face {n : ℕ} (a : Fin (n+1) → Fin r) (j : Fin (n + 1)) :
    overlap U a ≤ overlap U (a ∘ j.succAbove) :=
  le_iInf fun t => below a (j.succAbove t)

-- Multiplication by the defining section in the first frame removes the twist.
private lemma multiply_cob (hs : Compatible L s) (k : ℕ) (c : Cochain U k)
    (a : Fin (k + 2) → Fin r) :
    res (below (U := U) a 0) (s (a 0)) *
        cob (U := U) (fun i j => (L i j)⁻¹) k c a =
      ∑ j : Fin (k + 2),
        let b := a ∘ j.succAbove
        let h := face (U := U) a j
        (-1 : Γ(X, overlap U a)) ^ j.val *
          res h (res (below (U := U) b 0) (s (b 0)) * c b) := by
  unfold cob
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  erw [r_mul, restrict_twice, ← mul_assoc, mul_left_comm _ _ (tr _ _ _ _ _),
    inverse_frame hs, mul_assoc]

private lemma closed [AlgebraicGeometry.IsIntegral X]
    (hs : Compatible L s) (hs0 : ∀ i, s i ≠ 0)
    (f : Family U) (c : Cochain U 1)
    (hc : ∀ a : Fin 2 → Fin r,
      res (below (U := U) a 0) (s (a 0)) * c a =
      res (below (U := U) a 1) (f (a 1)) - res (below (U := U) a 0) (f (a 0))) :
    cob (U := U) (fun a b => (L a b)⁻¹) 1 c = 0 := by
  funext a
  apply cancel_res (below (U := U) a 0) (hs0 _)
  rw [multiply_cob hs]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, hc,
    r_sub, restrict_twice, Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero]
  let v := fun i : Fin 3 => res (below (U := U) a i) (f (a i))
  change (v 2 - v 1) + ((-1 : Γ(X, overlap U a)) ^ 1 * (v 2 - v 0) +
    (-1 : Γ(X, overlap U a)) ^ 2 * (v 1 - v 0)) = 0
  ring

private def values (t : Cochain U 0) : Family U := fun i =>
  res (V := U i) (W := overlap U (fun _ : Fin 1 => i))
    (le_iInf fun _ => le_rfl) (t (fun _ => i))

private lemma vertex (t : Cochain U 0) (b : Fin 1 → Fin r) {V : X.Opens}
    (h : V ≤ overlap U b) :
    res h (res (below (U := U) b 0) (s (b 0)) * t b) =
      res (h.trans (below b 0)) (s (b 0) * values t (b 0)) := by
  obtain ⟨i, rfl⟩ : ∃ i, b = fun _ => i := ⟨b 0, funext fun j => congrArg b (Subsingleton.elim j 0)⟩
  unfold values
  erw [r_mul, r_mul, restrict_twice, restrict_twice]

private lemma multiply_boundary (hs : Compatible L s) (t : Cochain U 0) (a : Fin 2 → Fin r) :
    res (below (U := U) a 0) (s (a 0)) * cob (U := U) (fun i j => (L i j)⁻¹) 0 t a =
      res (below (U := U) a 1) (s (a 1) * values t (a 1)) -
      res (below (U := U) a 0) (s (a 0) * values t (a 0)) := by
  rw [multiply_cob hs]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, vertex,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero, zero_add, pow_one, neg_one_mul,
    sub_eq_add_neg]
  rfl

/-- The functions agree modulo the local equations of the divisor. -/
private def Agree (s f : Family U) : Prop :=
  ∀ (i j : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
    res hi (s i) ∣ res hj (f j) - res hi (f i)

private lemma glue (hU : Cover U) (f : Family U)
    (hf : ∀ i j, res (inf_le_left (a := U i) (b := U j)) (f i) =
      res (inf_le_right (a := U i) (b := U j)) (f j)) :
    ∃ g : Γ(X, ⊤), ∀ i, res (show U i ≤ ⊤ from le_top) g = f i := by
  have hcover : (⊤ : X.Opens) ≤ iSup U := by
    intro x _
    obtain ⟨i, hi⟩ := hU.2 x
    exact (le_iSup U i : U i ≤ iSup U) hi
  exact (X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE (le_top : U i ≤ ⊤))
    hcover f hf).exists

/-- Divide f_j - f_i by the local defining equation s_i. Multiplication by s
identifies the resulting twisted differential with the ordinary differential
of differences. If the twisted class vanishes, subtracting s times a primitive
makes the f_i agree exactly. -/
private lemma global_lift [AlgebraicGeometry.IsIntegral X] (hU : Cover U)
    (hs : Compatible L s) (hs0 : ∀ i, s i ≠ 0) {f : Family U} (hf : Agree s f)
    (hv : Vanishes (U := U) (fun i j => (L i j)⁻¹) 1) :
    ∃ g : Γ(X, ⊤), ∀ i, s i ∣ f i - res (show U i ≤ ⊤ from le_top) g := by
  choose c hc using fun a : Fin 2 → Fin r =>
    hf (a 0) (a 1) (overlap U a) (below a 0) (below a 1)
  obtain ⟨t, ht⟩ := hv c (closed hs hs0 f c (fun a => (hc a).symm))
  let v : Family U := fun i => f i - s i * values t i
  have he : ∀ i j, res (inf_le_left (a := U i) (b := U j)) (v i) =
      res (inf_le_right (a := U i) (b := U j)) (v j) := by
    intro i j
    let a : Fin 2 → Fin r := ![i,j]
    have h : U i ⊓ U j ≤ overlap U a := by
      apply le_iInf
      intro k
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
    have eq := multiply_boundary hs t a
    rw [ht, ← hc] at eq
    have e := congrArg (res h) eq
    simp only [r_sub, restrict_twice] at e
    dsimp only [v]
    rw [r_sub, r_sub]
    have swap (x y z w : Γ(X, U i ⊓ U j)) (hxy : x - y = z - w) : y - w = x - z := by
      linear_combination -hxy
    exact swap _ _ _ _ e
  obtain ⟨g, hg⟩ := glue hU v he
  refine ⟨g, fun i => ?_⟩
  rw [hg]
  exact ⟨values t i, sub_sub_cancel _ _⟩

private lemma impossible_mod_unit {R : Type*} [CommRing R] {d x u : R}
    (hu : IsUnit u) (hx : d ∣ x ^ 2) (he : d ∣ x - u) : d ∣ x := by
  have hd : d ∣ u ^ 2 := by
    have ha := dvd_mul_of_dvd_left he (x + u)
    have hh : d ∣ x ^ 2 - (x - u) * (x + u) := dvd_sub hx ha
    rwa [show x ^ 2 - (x - u) * (x + u) = u ^ 2 by ring] at hh
  exact (isUnit_of_dvd_unit hd (hu.pow 2)).dvd

/-- A function on the divisor that is nonzero and square-zero on one chart
obstructs vanishing. The proof uses the global functions theorem for an integral
scheme universally closed over a field (Mathlib, Morphisms/Proper.lean). -/
private lemma obstruction [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Ground) [IsProper p]
    (hU : Cover U) (hs : Compatible L s) (hs0 : ∀ i, s i ≠ 0)
    {f : Family U} (hf : Agree s f) (i : Fin r)
    (hnil : s i ∣ f i ^ 2) (hne : ¬ s i ∣ f i) :
    ¬ Vanishes (U := U) (fun a b => (L a b)⁻¹) 1 := by
  intro hv
  obtain ⟨g,hg⟩ := global_lift hU hs hs0 hf hv
  apply hne
  by_cases hg0 : g = 0
  · have hh := hg i
    rw [hg0, res, map_zero, sub_zero] at hh
    exact hh
  · obtain ⟨g', he⟩ := (isField_of_universallyClosed ℂ p).mul_inv_cancel hg0
    have hu : IsUnit g := IsUnit.of_mul_eq_one g' he
    exact impossible_mod_unit (hu.map (X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom)
      hnil (hg i)

/- Local model on the chart Z = a = 1 of the blowup Xb = Ya.
   The coordinates are u = X, v = b, Y = uv. -/
private abbrev Plane := Polynomial (Polynomial ℂ)
private abbrev u : Plane := Polynomial.X
private abbrev v : Plane := Polynomial.C Polynomial.X
private def innerRad : Plane := u ^ 2 * (1 + u ^ 2 * v)
private def outerRad : Plane := u ^ 2 + v

private lemma norm_ne_zero {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a : R} (ha : ∀ z : R, z ^ 2 ≠ a)
    {x : QuadraticAlgebra R a 0} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro he
  rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, sub_eq_zero,
    mul_assoc, ← sq, ← sq] at he
  by_cases h : x.im = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact hx (QuadraticAlgebra.ext (sq_eq_zero_iff.mp he) h)
  have hd : x.im ^ 2 ∣ x.re ^ 2 := he.symm ▸ dvd_mul_left _ _
  obtain ⟨b, hb⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2 ≠ 0)).mp hd
  rw [hb, mul_pow, mul_comm a] at he
  exact ha b (mul_left_cancel₀ (pow_ne_zero 2 h) he)

private lemma quad_domain {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a : R} (ha : ∀ z : R, z ^ 2 ≠ a) :
    IsDomain (QuadraticAlgebra R a 0) := by
  have : NoZeroDivisors (QuadraticAlgebra R a 0) := by
    constructor
    intro x y h
    by_contra! hne
    apply mul_ne_zero (norm_ne_zero ha hne.1) (norm_ne_zero ha hne.2)
    rw [← map_mul, h, QuadraticAlgebra.norm_zero]
  exact NoZeroDivisors.to_isDomain _

private lemma not_square {a : Plane} (ha : a = innerRad ∨ a = outerRad) (z : Plane) :
    z ^ 2 ≠ a := by
  intro hz
  have he := congrArg (Polynomial.evalRingHom (1 : Polynomial ℂ)) hz
  have h : (Polynomial.eval (1 : Polynomial ℂ) z) ^ 2 = 1 + Polynomial.X := by
    rcases ha with rfl | rfl <;> simpa [innerRad, outerRad, u, v] using he
  have hdeg := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, add_comm (1 : Polynomial ℂ), ← Polynomial.C_1 (R := ℂ),
    Polynomial.natDegree_X_add_C] at hdeg
  omega

private def Rings (U : Fin r → X.Opens) : Prop :=
  ∀ i, ∃ a : Plane, (a = innerRad ∨ a = outerRad) ∧
    Nonempty (Γ(X, U i) ≃+* QuadraticAlgebra Plane a 0)

private lemma domain_of_rings (hr : Rings U) (i : Fin r) : IsDomain Γ(X, U i) := by
  obtain ⟨a,ha,⟨e⟩⟩ := hr i
  exact e.toMulEquiv.isDomain_iff.mpr (quad_domain (not_square ha))

private lemma reduced_of_rings (hU : Cover U) (hr : ∀ i, IsDomain Γ(X,U i)) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    obtain ⟨i,hi⟩ := hU.2 x
    have := hr i
    let y : U i := ⟨x,hi⟩
    let := X.presheaf.algebra_section_stalk y
    have := (hU.1 i).isLocalization_stalk y
    have := IsLocalization.isDomain_of_atPrime (X.presheaf.stalk y)
      ((hU.1 i).primeIdealOf y).asIdeal
    change _root_.IsReduced (X.presheaf.stalk y)
    infer_instance
  exact isReduced_of_isReduced_stalk X

private lemma integral_of_rings (hU : Cover U) (hr : ∀ i, IsDomain Γ(X,U i)) (k : Fin r)
    (hk : ∀ i, ((U i : Set X) ∩ (U k : Set X)).Nonempty) : AlgebraicGeometry.IsIntegral X := by
  have := reduced_of_rings hU hr
  have hi : ∀ i, IsIrreducible (U i : Set X) := by
    intro i
    have := hr i
    apply isIrreducible_iff_irreducibleSpace.mpr
    exact (hU.1 i).isoSpec.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  have hd : Dense (U k : Set X) := by
    intro x
    obtain ⟨i,hx⟩ := hU.2 x
    apply closure_mono Set.inter_subset_right
    exact (isPreirreducible_iff_subset_closure_inter_open _).mp (hi i).2 (U k)
      (U k).isOpen (hk i) hx
  have h := (hi k).closure
  rw [hd.closure_eq] at h
  have : IrreducibleSpace X := (irreducibleSpace_def _).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced X

section Depth
open RingTheory.Sequence
variable {R S : Type} [CommRing R] [CommRing S]

private lemma weakPair [IsDomain R] {x y : R} (hx : Prime x) (hy : ¬ x ∣ y) :
    IsWeaklyRegular R [x, y] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨fun _ _ h => mul_left_cancel₀ hx.ne_zero h, ?_⟩
  apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
    rintro ⟨a, -, ha⟩
    obtain ⟨b, hb⟩ := (hx.dvd_or_dvd (show x ∣ y * z from ⟨a,ha.symm⟩)).resolve_left hy
    exact ⟨b, Submodule.mem_top, hb.symm⟩

/-- In a unique factorization domain, choose a prime element x in P. At height
at least two, choose y in P outside (x) by the principal ideal theorem. -/
private lemma short_sequence [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]
    (P : Ideal R) [hp : P.IsPrime] (n : ℕ∞) (hn : n ≤ P.height) (hn2 : n ≤ 2) :
    ∃ l : List R, IsWeaklyRegular R l ∧ (∀ z ∈ l, z ∈ P) ∧ (l.length : ℕ∞) = n := by
  by_cases h0 : n = 0
  · exact ⟨[], .nil _ _, by simp, by simp [h0]⟩
  have hP : P ≠ ⊥ := fun he => h0 (nonpos_iff_eq_zero.mp (by simpa [he] using hn))
  obtain ⟨x, hx, hx'⟩ := hp.exists_mem_prime_of_ne_bot hP
  by_cases h1 : n = 1
  · refine ⟨[x], (isWeaklyRegular_singleton_iff R x).mpr ?_, by simpa using hx, by simp [h1]⟩
    exact fun _ _ h => mul_left_cancel₀ hx'.ne_zero h
  have h2 : n = 2 := by
    have h : 1 ≤ n := Order.one_le_iff_ne_zero.mpr h0
    exact le_antisymm hn2 (Order.add_one_le_of_lt (lt_of_le_of_ne h (Ne.symm h1)))
  have hnot : ¬ P ≤ Ideal.span {x} := by
    intro h
    have hn1 := hn.trans ((Ideal.height_mono h).trans (Ideal.height_span_singleton_le_one hx'.not_isUnit))
    rw [h2] at hn1
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hn1
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.mp hnot
  refine ⟨[x,y], weakPair hx' (fun h => hy' (Ideal.mem_span_singleton.mpr h)), ?_, ?_⟩
  · simp [hx, hy]
  · simp [h2]

private lemma height_le [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) [P.IsPrime] :
    P.height ≤ (P.comap (algebraMap R S)).height := by
  let f : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S)
  have hf : StrictMono f := fun I J h =>
    Ideal.IsIntegral.comap_lt_comap (show I.asIdeal < J.asIdeal from h)
  simpa only [← PrimeSpectrum.height_eq_orderHeight] using!
    Order.height_le_height_apply_of_strictMono f hf ⟨P, inferInstance⟩

private lemma local_depth (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] (hd : ringKrullDim R ≤ 2)
    [Algebra R S] [Algebra.IsIntegral R S] [Module.Flat R S] (P : Ideal S) [P.IsPrime]
    (T : Type) [CommRing T] [Algebra S T] [IsLocalization.AtPrime T P] :
    ∃ l : List T, RingTheory.Sequence.IsRegular T l ∧
      (l.length : WithBot ℕ∞) = ringKrullDim T := by
  let Q := P.comap (algebraMap R S)
  have h : P.height ≤ Q.height := height_le P
  have hQ : Q.height ≤ 2 := by
    apply WithBot.coe_le_coe.mp
    exact (Ideal.height_le_ringKrullDim_of_isPrime (I := Q)).trans hd
  obtain ⟨l, hl, hm, hn⟩ := short_sequence Q P.height h (h.trans hQ)
  have hr : IsWeaklyRegular S (l.map (algebraMap R S)) := hl.of_flat
  have hp : ∀ z ∈ l.map (algebraMap R S), z ∈ P := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hm x hx
  refine ⟨_, hr.isRegular_of_isLocalization_of_mem T P hp, ?_⟩
  rw [List.length_map, List.length_map, IsLocalization.AtPrime.ringKrullDim_eq_height P T, ← hn]
  simp

end Depth

private lemma plane_dim : ringKrullDim Plane ≤ 2 := by
  unfold Plane
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, one_add_one_eq_two]

private lemma cohen_macaulay (hU : Cover U)
    (h : ∀ i, ∃ a : Plane, Nonempty (Γ(X, U i) ≃+* QuadraticAlgebra Plane a 0)) :
    CohenMacaulay X := by
  intro x
  obtain ⟨i,hi⟩ := hU.2 x
  obtain ⟨a,⟨e⟩⟩ := h i
  let : Algebra Plane Γ(X, U i) :=
    (e.symm.toRingHom.comp (algebraMap Plane (QuadraticAlgebra Plane a 0))).toAlgebra
  let E : Γ(X, U i) ≃ₐ[Plane] QuadraticAlgebra Plane a 0 :=
    AlgEquiv.ofRingEquiv (f := e) (fun y => e.apply_symm_apply _)
  have : Module.Finite Plane Γ(X, U i) := Module.Finite.equiv E.symm.toLinearEquiv
  have : Module.Flat Plane Γ(X, U i) := Module.Flat.of_linearEquiv E.toLinearEquiv
  let y : U i := ⟨x,hi⟩
  let := X.presheaf.algebra_section_stalk y
  let P := ((hU.1 i).primeIdealOf y).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk y) P := (hU.1 i).isLocalization_stalk y
  exact local_depth Plane plane_dim P (X.presheaf.stalk y)

private abbrev Node := QuadraticAlgebra Plane innerRad 0
private abbrev parameter : Node := algebraMap Plane Node u
private abbrev branch : Node := QuadraticAlgebra.omega

private lemma square_aux {R : Type} [CommRing R] (x y : R) :
    algebraMap R (QuadraticAlgebra R (x ^ 2 * y) 0) x ∣ QuadraticAlgebra.omega ^ 2 := by
  apply QuadraticAlgebra.algebraMap_dvd_iff.mpr
  rw [pow_two (QuadraticAlgebra.omega : QuadraticAlgebra R (x ^ 2 * y) 0),
    QuadraticAlgebra.omega_mul_omega_eq_mk]
  exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _, dvd_zero _⟩

private lemma square : parameter ∣ branch ^ 2 := square_aux u (1 + u ^ 2 * v)

private lemma not_divisible : ¬ parameter ∣ branch := by
  unfold parameter branch
  rw [QuadraticAlgebra.algebraMap_dvd_iff, QuadraticAlgebra.omega_im]
  intro h
  have hh := map_dvd (Polynomial.constantCoeff : Plane →+* Polynomial ℂ) h.2
  simp [u] at hh

private def cut : Node →+* Polynomial ℂ where
  toFun t := Polynomial.constantCoeff t.re
  map_zero' := by simp
  map_one' := map_one (Polynomial.constantCoeff : Plane →+* Polynomial ℂ)
  map_add' _ _ := by simp
  map_mul' x y := by simp [innerRad, u]

private lemma node_dim : (1 : WithBot ℕ∞) < ringKrullDim Node := by
  have surj : Function.Surjective cut := fun f => ⟨⟨Polynomial.C f, 0⟩, by simp [cut]⟩
  have nonzero : parameter ∈ nonZeroDivisors Node :=
    QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  have dim := ringKrullDim_succ_le_of_surjective cut surj nonzero (by simp [cut,parameter,u])
  apply lt_of_lt_of_le _ dim
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  exact_mod_cast (by decide : 1 < (1 : ℕ) + 1)

private lemma dim_of_node {V : X.Opens} (hV : IsAffineOpen V)
    (e : Γ(X, V) ≃+* Node) : (1 : WithBot ℕ∞) < topologicalKrullDim X := by
  have he := node_dim
  rw [← ringKrullDim_eq_of_ringEquiv e,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at he
  change (1 : WithBot ℕ∞) < topologicalKrullDim (Spec Γ(X, V)) at he
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at he
  exact lt_of_lt_of_le he (topologicalKrullDim_subspace_le X V)

/-- A row lists one homogeneous coordinate in each of the normalized affine frames.
Repeated rows are allowed, since the same coordinate can be used on several charts. -/
private structure Coordinates (U : Fin r → X.Opens) where
  row : Fin r → Family U
  diag : ∀ i, row i i = 1
  changeFrame : ∀ (i j k : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
    res hi (row k i) = res hi (row j i) * res hj (row k j)

private lemma r_one {V W : X.Opens} (h : V ≤ W) : res h 1 = 1 :=
  map_one (X.presheaf.map (homOfLE h).op).hom

private lemma r_pow {V W : X.Opens} (h : V ≤ W) (x : Γ(X, W)) (n : ℕ) :
    res h (x ^ n) = res h x ^ n :=
  map_pow (X.presheaf.map (homOfLE h).op).hom _ _

namespace Coordinates

variable (H B : Coordinates U)

private def transitions : Glue U := fun i j =>
  let x := res (inf_le_left : U i ⊓ U j ≤ U i) (H.row j i)
  let y := res (inf_le_right : U i ⊓ U j ≤ U j) (H.row i j)
  have hxy : x * y = 1 := by
    have h := H.changeFrame i j i (U i ⊓ U j) inf_le_left inf_le_right
    rw [H.diag, r_one] at h
    exact h.symm
  ⟨x, y, hxy, (mul_comm _ _).trans hxy⟩

private lemma transport {V : X.Opens} {i j : Fin r} (hi : V ≤ U i) (hj : V ≤ U j) :
    tr H.transitions i j hi hj = res hi (H.row j i) := by
  unfold tr transitions
  exact restrict_twice _ _ _

private lemma section_row (i : Fin r) : Compatible H.transitions (H.row i) := by
  intro j k V hj hk
  rw [H.transport]
  exact H.changeFrame j k i V hj hk

private lemma line : Line H.transitions := by
  intro i j k V hi hj hk
  rw [H.transport, H.transport, H.transport]
  exact (H.changeFrame i j k V hi hj).symm

private def joint : Glue U := fun i j => H.transitions i j * B.transitions i j

private lemma joint_transport {V : X.Opens} {i j : Fin r} (hi : V ≤ U i) (hj : V ≤ U j) :
    tr (H.joint B) i j hi hj = res hi (H.row j i) * res hi (B.row j i) := by
  rw [← H.transport hi hj, ← B.transport hi hj]
  exact r_mul _ _ _

private lemma joint_line : Line (H.joint B) := by
  intro i j k V hi hj hk
  rw [H.joint_transport, H.joint_transport, H.joint_transport,
    H.changeFrame i j k V hi hj, B.changeFrame i j k V hi hj]
  ring

private lemma pow_section (k : Fin r) (m : ℕ) :
    Compatible (U := U) (fun i j => H.joint B i j * H.transitions i j ^ m)
      (fun i => H.row k i * B.row k i * H.row k i ^ m) := by
  intro i j V hi hj
  have htr : tr (U := U) (fun a b => H.joint B a b * H.transitions a b ^ m) i j hi hj =
      tr (H.joint B) i j hi hj * tr H.transitions i j hi hj ^ m := by
    unfold tr
    rw [Units.val_mul, Units.val_pow_eq_pow_val, r_mul, r_pow]
  rw [htr, H.joint_transport, H.transport]
  simp only [r_mul, r_pow]
  rw [H.changeFrame i j k V hi hj, B.changeFrame i j k V hi hj, mul_pow]
  ring

/-- On the chart indexed by i, inverting the two homogeneous coordinates
indexed by k suffices to land in the chart indexed by k. -/
private def loci : Prop := ∀ i k, X.basicOpen (H.row k i * B.row k i) ≤ U k

private lemma ample_twist (hU : Cover U) (hl : H.loci B) (m : ℕ) :
    Ample (U := U) (fun i j => H.joint B i j * H.transitions i j ^ m) := by
  intro x
  obtain ⟨k, hx⟩ := hU.2 x
  let t : Family U := fun i => H.row k i * B.row k i * H.row k i ^ m
  refine ⟨1, t, U k, Nat.one_pos, ?_, hx, hU.1 k, ?_⟩
  · simpa only [pow_one] using H.pow_section B k m
  intro y
  constructor
  · intro hy
    refine ⟨k, hy, ?_⟩
    have ht : t k = 1 := by simp [t, H.diag, B.diag]
    rw [ht]
    exact isUnit_one.map (X.presheaf.germ (U k) y hy).hom
  · rintro ⟨i, hi, h⟩
    have hm : y ∈ X.basicOpen (t i) := (X.mem_basicOpen _ y hi).mpr h
    unfold t at hm
    rw [Scheme.basicOpen_mul] at hm
    exact hl i k hm.1

private lemma ample_joint (hU : Cover U) (hl : H.loci B) : Ample (H.joint B) := by
  simpa only [pow_zero, mul_one] using H.ample_twist B hU hl 0

/-- A family e with X = ea, Y = eb is a section of 2H - (H + B). -/
private lemma exceptional {e : Family U}
    (he : ∀ (i j : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
      res hi (e i) * res hi (B.row j i) = res hi (H.row j i) * res hj (e j)) :
    Compatible (U := U) (fun i j => H.transitions i j ^ 2 * (H.joint B i j)⁻¹) e := by
  intro i j V hi hj
  let z := (Units.map (X.presheaf.map (homOfLE (le_inf hi hj)).op).hom.toMonoidHom)
    (H.joint B i j)
  apply z.isUnit.mul_left_inj.mp
  have htr : tr (U := U) (fun a b => H.transitions a b ^ 2 * (H.joint B a b)⁻¹) i j hi hj *
      z.val = tr H.transitions i j hi hj ^ 2 := by
    change res (le_inf hi hj) _ * res (le_inf hi hj) _ = _
    unfold tr
    rw [← r_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, r_pow]
  rw [mul_right_comm _ (res hj (e j)), htr, H.transport]
  change res hi (e i) * tr (H.joint B) i j hi hj = _
  rw [H.joint_transport, ← mul_assoc, mul_right_comm, he i j V hi hj]
  ring

private lemma ratio_unit {V : X.Opens} {i j : Fin r} (hi : V ≤ U i) (hj : V ≤ U j) :
    IsUnit (res hi (H.row j i)) := by
  rw [← H.transport hi hj]
  exact (H.transitions i j).isUnit.map (X.presheaf.map (homOfLE (le_inf hi hj)).op).hom

private lemma ne_zero [AlgebraicGeometry.IsIntegral X] (hn : ∀ i, Nonempty (U i))
    (k i : Fin r) : H.row k i ≠ 0 := by
  obtain ⟨x,hx⟩ := hn i
  obtain ⟨y,hy⟩ := hn k
  obtain ⟨z,hz⟩ := nonempty_preirreducible_inter (U i).isOpen (U k).isOpen ⟨x,hx⟩ ⟨y,hy⟩
  have : Nonempty (U i ⊓ U k : X.Opens) := ⟨⟨z,hz⟩⟩
  have hu := H.ratio_unit (inf_le_left : U i ⊓ U k ≤ U i) inf_le_right
  intro h
  apply hu.ne_zero
  rw [h]
  exact map_zero (X.presheaf.map (homOfLE inf_le_left).op).hom

end Coordinates

/- Write [X:Y:Z] for plane coordinates, [a:b] for directions.
The four chart labels are (Z,a), (Z,b), (X,a), (Y,b).
The index dir j selects X or Y according to the direction of j.
The first two charts are called inner. On these charts w changes
by the ratio of the directions. No value of w on the outer charts
is used. -/
private structure Atlas (U : Fin r → X.Opens) where
  H : Coordinates U
  B : Coordinates U
  cover : Cover U
  inhabited : ∀ i, Nonempty (U i)
  loci : H.loci B
  e : Family U
  dir : Fin r → Fin r
  incidence : ∀ i j, H.row (dir j) i = e i * B.row j i
  inner : Finset (Fin r)
  outer : ∀ i, i ∉ inner → e i = 1
  w : Family U
  transition : ∀ i ∈ inner, ∀ j ∈ inner, ∀ (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
    res hi (w i) * res hi (B.row j i) = res hj (w j)
  first : Fin r
  inside : first ∈ inner
  chart : Γ(X, U first) ≃+* Node
  parameter_eq : chart (e first) = parameter
  branch_eq : chart (w first) = branch

namespace Atlas

variable (D : Atlas U)

private lemma on_diagonal (i : Fin r) : D.H.row (D.dir i) i = D.e i := by
  rw [D.incidence, D.B.diag, mul_one]

private lemma change_e (i j : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) :
    res hi (D.e i) * res hi (D.B.row j i) =
    res hi (D.H.row j i) * res hj (D.e j) := by
  rw [← r_mul, ← D.incidence, D.H.changeFrame i j (D.dir j) V hi hj, D.on_diagonal]

private lemma big_nef [AlgebraicGeometry.IsIntegral X] :
    BigNef D.H.transitions (D.H.joint D.B) := by
  refine ⟨D.H.ample_twist D.B D.cover D.loci, 2, D.e, by decide,
    D.H.exceptional D.B D.change_e, D.first, ?_⟩
  rw [← D.on_diagonal]
  exact D.H.ne_zero D.inhabited _ _

private def defining : Family U := D.H.row (D.dir D.first)

private def liftFun : Family U := fun i =>
  if i ∈ D.inner then D.w i * D.B.row D.first i else 0

private lemma vanishes_outside {i j : Fin r} {V : X.Opens}
    (hi : V ≤ U i) (hj : V ≤ U j) (hout : j ∉ D.inner) :
    res hi (D.defining i) ∣ res hi (D.liftFun i) := by
  have he : IsUnit (res hi (D.e i)) := by
    have eq := D.change_e i j V hi hj
    rw [D.outer j hout, r_one, mul_one] at eq
    exact isUnit_of_dvd_unit ⟨_, eq.symm⟩ (D.H.ratio_unit hi hj)
  unfold liftFun
  split
  · unfold defining
    rw [D.incidence, r_mul, r_mul]
    exact mul_dvd_mul_right he.dvd _
  · unfold res
    rw [map_zero]
    exact dvd_zero _

private lemma agree : Agree D.defining D.liftFun := by
  intro i j V hi hj
  by_cases h : i ∈ D.inner
  · by_cases k : j ∈ D.inner
    · have he : res hi (D.liftFun i) = res hj (D.liftFun j) := by
        unfold liftFun
        rw [if_pos h, if_pos k, r_mul, r_mul, D.B.changeFrame i j D.first V hi hj,
          ← mul_assoc, D.transition i h j k V hi hj]
      rw [he, sub_self]
      exact dvd_zero _
    · have eq : res hj (D.liftFun j) = 0 := by rw [liftFun, if_neg k, res, map_zero]
      rw [eq, zero_sub]
      exact dvd_neg.mpr (D.vanishes_outside hi hj k)
  · have eq : res hi (D.liftFun i) = 0 := by rw [liftFun, if_neg h, res, map_zero]
    rw [eq, sub_zero]
    apply dvd_trans _ (D.vanishes_outside hj hi h)
    unfold defining
    rw [D.H.changeFrame i j (D.dir D.first) V hi hj]
    have hd : res hi (D.H.row j i) ∣ 1 := (D.H.ratio_unit hi hj).dvd
    simpa only [one_mul] using mul_dvd_mul_right hd (res hj (D.H.row (D.dir D.first) j))

private lemma nonvanishing [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Ground) [IsProper p]
    (D : Atlas U) : ¬ Vanishes (U := U) (fun i j => (D.H.transitions i j)⁻¹) 1 := by
  have fd : D.chart (D.defining D.first) = parameter := by
    rw [defining, D.on_diagonal, D.parameter_eq]
  have fl : D.chart (D.liftFun D.first) = branch := by
    rw [liftFun, if_pos D.inside, D.B.diag, mul_one, D.branch_eq]
  apply obstruction p D.cover (D.H.section_row (D.dir D.first))
    (D.H.ne_zero D.inhabited _) D.agree D.first
  · change D.defining D.first ∣ D.liftFun D.first ^ 2
    have hh := square
    rw [← fd, ← fl, ← map_pow] at hh
    simpa only [RingEquiv.symm_apply_apply] using map_dvd D.chart.symm hh
  · change ¬ D.defining D.first ∣ D.liftFun D.first
    intro hd
    apply not_divisible
    rw [← fd, ← fl]
    exact map_dvd D.chart hd

/-- Reduces the disproof to the construction of the surface with this atlas. -/
private theorem refute (p : X ⟶ Ground) [IsProper p] [AlgebraicGeometry.IsIntegral X]
    (hCM : CohenMacaulay X) (hDB : DuBois p) (D : Atlas U) :
    ¬ (type_of% @OMA.S_mo_159800.main) := by
  intro h
  apply D.nonvanishing p
  apply h X p inferInstance inferInstance hCM hDB r U D.cover (D.H.joint D.B)
    D.H.transitions (D.H.joint_line D.B) (D.H.ample_joint D.B D.cover D.loci)
    D.H.line D.big_nef 1
  rw [Nat.cast_one]
  exact dim_of_node (D.cover.1 D.first) D.chart

end Atlas

section Four
variable {V : Fin 4 → X.Opens}

private def inner : Finset (Fin 4) := {0, 1}
private def rad (i : Fin 4) : Plane := if i ∈ inner then innerRad else outerRad
private abbrev Chart (i : Fin 4) := QuadraticAlgebra Plane (rad i) 0
private abbrev Charts (V : Fin 4 → X.Opens) := ∀ i, Γ(X, V i) ≃+* Chart i

private def dir (i : Fin 4) : Fin 4 := if i.val % 2 = 0 then 2 else 3

variable (C : Charts V)

private def coord (p : Plane) : Family V := fun i =>
  (C i).symm (algebraMap Plane (Chart i) p)
private def w : Family V := fun i => (C i).symm QuadraticAlgebra.omega
private def exc : Family V := fun i => if i ∈ inner then coord C u i else 1
private def direction (k : Fin 4) : Family V := fun i =>
  if dir i = dir k then 1 else coord C v i
private def plane (k : Fin 4) : Family V := fun i =>
  if k ∈ inner then (if i ∈ inner then 1 else coord C u i)
  else exc C i * direction C k i

private lemma dir_outer (k : Fin 4) : dir k ∉ inner := by
  fin_cases k <;> decide

private lemma dir_idem (k : Fin 4) : dir (dir k) = dir k := by
  fin_cases k <;> rfl

private lemma incidence (i j : Fin 4) : plane C (dir j) i = exc C i * direction C j i := by
  simp only [plane, dir_outer, if_false, direction, dir_idem]

private lemma plane_diag (i : Fin 4) : plane C i i = 1 := by
  by_cases hi : i ∈ inner <;> simp [plane, direction, exc, hi]

private def Ratios (c : Fin 4 → Family V) : Prop :=
  ∀ i j k, res (inf_le_left : V i ⊓ V j ≤ V i) (c k i) =
    res (inf_le_left : V i ⊓ V j ≤ V i) (c j i) *
    res (inf_le_right : V i ⊓ V j ≤ V j) (c k j)

private def normalize (c : Fin 4 → Family V) (diag : ∀ i, c i i = 1) (h : Ratios c) :
    Coordinates V where
  row := c
  diag := diag
  changeFrame i j k W hi hj := by
    have hr := congrArg (res (le_inf hi hj)) (h i j k)
    simpa only [r_mul, restrict_twice] using hr

private lemma chart_rings (C : Charts V) : Rings V := by
  intro i
  refine ⟨rad i, ?_, ⟨C i⟩⟩
  unfold rad
  split <;> simp

private lemma coord_nonzero {p : Plane} (hp : p ≠ 0) (i : Fin 4) : coord C p i ≠ 0 := by
  intro h
  have hh := congrArg (C i) h
  rw [coord, RingEquiv.apply_symm_apply, map_zero, ← (algebraMap Plane (Chart i)).map_zero] at hh
  exact hp (QuadraticAlgebra.algebraMap_injective hh)

private lemma direction_nonzero (k i : Fin 4) : direction C k i ≠ 0 := by
  have := domain_of_rings (chart_rings C) i
  unfold direction
  split
  · exact one_ne_zero
  · exact coord_nonzero C (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) i

private lemma plane_nonzero (k i : Fin 4) : plane C k i ≠ 0 := by
  have := domain_of_rings (chart_rings C) i
  have hu := coord_nonzero C (p := u) Polynomial.X_ne_zero i
  unfold plane exc
  split
  · split
    · exact one_ne_zero
    · exact hu
  · refine mul_ne_zero ?_ (direction_nonzero C k i)
    split
    · exact hu
    · exact one_ne_zero

/-- Chart changes on the double cover. The first two equalities are the usual
projective changes of frame in the plane and on the line. The covering
coordinate is needed only on the intersection of the two inner charts. -/
private structure Glued (C : Charts V) : Prop where
  cover : Cover V
  planeRatios : Ratios (plane C)
  dirRatios : Ratios (direction C)
  opens : ∀ i j, X.basicOpen (plane C j i * direction C j i) ≤ V j
  coordinate : ∀ i ∈ inner, ∀ j ∈ inner,
    res (inf_le_left : V i ⊓ V j ≤ V i) (w C i) *
      res (inf_le_left : V i ⊓ V j ≤ V i) (direction C j i) =
    res (inf_le_right : V i ⊓ V j ≤ V j) (w C j)

private lemma overlap_nonempty (h : Glued C) (i k : Fin 4) :
    ((V i : Set X) ∩ (V k : Set X)).Nonempty := by
  have := reduced_of_rings h.cover (domain_of_rings (chart_rings C))
  have := domain_of_rings (chart_rings C) i
  have hn := mul_ne_zero (plane_nonzero C k i) (direction_nonzero C k i)
  rw [Ne, ← basicOpen_eq_bot_iff, ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot,
    Classical.not_not] at hn
  obtain ⟨x,hx⟩ := hn
  exact ⟨x, X.basicOpen_le _ hx, h.opens i k hx⟩

private def atlas (h : Glued C) : Atlas V where
  H := normalize _ (plane_diag C) h.planeRatios
  B := normalize _ (by intro i; simp [direction]) h.dirRatios
  cover := h.cover
  inhabited i := by
    obtain ⟨x,hx,_⟩ := overlap_nonempty C h i i
    exact ⟨⟨x,hx⟩⟩
  loci := h.opens
  e := exc C
  dir := dir
  incidence := incidence C
  inner := inner
  outer i hi := if_neg hi
  w := w C
  transition i hi j hj W hwi hwj := by
    have he := congrArg (res (le_inf hwi hwj)) (h.coordinate i hi j hj)
    simpa only [r_mul, restrict_twice] using! he
  first := 0
  inside := by decide
  chart := C 0
  parameter_eq := by
    change C 0 (exc C 0) = parameter
    rw [exc, if_pos (by decide : (0 : Fin 4) ∈ inner), coord, RingEquiv.apply_symm_apply]
    rfl
  branch_eq := by
    change C 0 (w C 0) = branch
    rw [w, RingEquiv.apply_symm_apply]
    rfl

private lemma from_charts (p : X ⟶ Ground) [IsProper p] (hDB : DuBois p) (h : Glued C) :
    ¬ (type_of% @OMA.S_mo_159800.main) := by
  have hi := integral_of_rings h.cover (domain_of_rings (chart_rings C)) 0
    (fun i => overlap_nonempty C h i 0)
  have hc : CohenMacaulay X := by
    apply cohen_macaulay h.cover
    intro i
    exact ⟨rad i, ⟨C i⟩⟩
  exact Atlas.refute p hc hDB (atlas C h)

end Four

namespace Two

private lemma r_sum {A B : X.Opens} (h : A ≤ B) {n : ℕ} (f : Fin n → Γ(X, B)) :
    res h (∑ i, f i) = ∑ i, res h (f i) :=
  map_sum (X.presheaf.map (homOfLE h).op).hom _ _

private lemma sign_map {R S : Type} [CommRing R] [CommRing S] (f : R →+ S)
    (n : ℕ) (x : R) : f ((-1) ^ n * x) = (-1) ^ n * f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', ih]

variable {k : ℕ}
open Classical in
private def atOpen (s : Cochain U k) (a : Fin (k+1) → Fin r) (W : X.Opens) : Γ(X, W) :=
  if h : W ≤ overlap U a then res h (s a) else 0

private lemma restrict_at (s : Cochain U k) (a : Fin (k+1) → Fin r)
    {W Z : X.Opens} (h : W ≤ Z) (hz : Z ≤ overlap U a) :
    res h (atOpen s a Z) = atOpen s a W := by
  rw [atOpen, dif_pos hz, restrict_twice, atOpen, dif_pos (h.trans hz)]

private lemma at_cob (s : Cochain U k) (a : Fin (k+2) → Fin r)
    {W : X.Opens} (h : W ≤ overlap U a) :
    atOpen (cob (U := U) (fun _ _ => 1) k s) a W =
      ∑ j : Fin (k+2), (-1 : Γ(X, W)) ^ j.val * atOpen s (a ∘ j.succAbove) W := by
  rw [atOpen, dif_pos h, cob, r_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  have e {i l : Fin r} (hi : overlap U a ≤ U i) (hl : overlap U a ≤ U l) :
      tr (U := U) (fun _ _ => 1) i l hi hl = 1 := r_one _
  erw [e, mul_one, atOpen, dif_pos (h.trans (face a j)), ← restrict_twice h (face a j)]
  exact sign_map (X.presheaf.map (homOfLE h).op).hom.toAddMonoidHom _ _

private lemma insert {n : ℕ} (a : Fin n → Fin r) {W : X.Opens}
    {i : Fin r} (hi : W ≤ U i) (ha : W ≤ overlap U a) :
    W ≤ overlap U (Fin.cons i a) := by
  apply le_iInf
  intro j
  cases j using Fin.cases with
  | zero => simpa using hi
  | succ j => simpa using ha.trans (below a j)

private lemma contract (s : Cochain U (k+1))
    (hc : cob (U := U) (fun _ _ => 1) (k+1) s = 0)
    (a : Fin (k+2) → Fin r) {W : X.Opens}
    {i : Fin r} (hi : W ≤ U i) (ha : W ≤ overlap U a) :
    (∑ j : Fin (k+2), (-1 : Γ(X, W)) ^ j.val *
        atOpen s (Fin.cons i (a ∘ j.succAbove)) W) = atOpen s a W := by
  have he := at_cob s (Fin.cons i a) (insert a hi ha)
  have hz : atOpen (0 : Cochain U (k+2)) (Fin.cons i a) W = 0 := by
    rw [atOpen, dif_pos (insert a hi ha)]
    exact map_zero (X.presheaf.map (homOfLE (insert a hi ha)).op).hom
  rw [hc, hz, Fin.sum_univ_succ, Fin.succAbove_zero, Fin.cons_comp_succ] at he
  have hf (j : Fin (k+2)) :
      Fin.cons i a ∘ j.succ.succAbove = Fin.cons i (a ∘ j.succAbove) :=
    Fin.cons_comp_succ_succAbove i a j
  simp only [Fin.val_zero, Fin.val_succ, hf, pow_zero, one_mul, pow_succ',
    neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at he
  exact (sub_eq_zero.mp he.symm).symm

variable {V : Fin 2 → X.Opens}

private abbrev meet (V : Fin 2 → X.Opens) := V 0 ⊓ V 1

private lemma lower (V : Fin 2 → X.Opens) (i : Fin 2) : meet V ≤ V i := by
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

private lemma lower_all {n : ℕ} (V : Fin 2 → X.Opens) (a : Fin n → Fin 2) :
    meet V ≤ overlap V a := le_iInf fun _ => lower V _

private structure Split (V : Fin 2 → X.Opens) where
  lift : ∀ i, Γ(X, meet V) →+ Γ(X, V i)
  eq : ∀ t, res (lower V 0) (lift 0 t) + res (lower V 1) (lift 1 t) = t

private lemma r_add {A B : X.Opens} (h : A ≤ B) (x y : Γ(X, B)) :
    res h (x + y) = res h x + res h y :=
  map_add (X.presheaf.map (homOfLE h).op).hom _ _

variable (d : Split V) (s : Cochain V (k+1))

/-- In frame i start by inserting i into the tuple. Correct this by the i-th
lift of the difference between the two insertions on the intersection. The
two corrections force agreement there and the difference is closed. -/
private def attempt (a : Fin (k+1) → Fin 2) (i : Fin 2)
    (W : X.Opens) (hi : W ≤ V i) : Γ(X, W) :=
  atOpen s (Fin.cons i a) W + res hi (d.lift i
    (atOpen s (Fin.cons i.rev a) (meet V) - atOpen s (Fin.cons i a) (meet V)))

private lemma attempt_res (a : Fin (k+1) → Fin 2) (i : Fin 2)
    {W Z : X.Opens} (h : W ≤ Z) (ha : Z ≤ overlap V a) (hi : Z ≤ V i) :
    res h (attempt d s a i Z hi) = attempt d s a i W (h.trans hi) := by
  unfold attempt
  rw [r_add, restrict_at _ _ h (insert _ hi ha), restrict_twice]

private lemma attempts_agree (a : Fin (k+1) → Fin 2) :
    attempt d s a 0 (meet V) (lower V 0) = attempt d s a 1 (meet V) (lower V 1) := by
  let x := atOpen s (Fin.cons 0 a) (meet V)
  let y := atOpen s (Fin.cons 1 a) (meet V)
  change x + res (lower V 0) (d.lift 0 (y - x)) =
    y + res (lower V 1) (d.lift 1 (x - y))
  rw [← neg_sub y x, map_neg]
  have eq : res (lower V 1) (-(d.lift 1 (y-x))) = -res (lower V 1) (d.lift 1 (y-x)) :=
    map_neg (X.presheaf.map (homOfLE (lower V 1)).op).hom _
  rw [eq]
  linear_combination d.eq (y-x)

private def primitive : Cochain V k :=
  fun a => attempt d s a (a 0) (overlap V a) (below a 0)

private lemma primitive_at (a : Fin (k+1) → Fin 2) (i : Fin 2)
    {W : X.Opens} (hi : W ≤ V i) (ha : W ≤ overlap V a) :
    atOpen (primitive d s) a W = attempt d s a i W hi := by
  rw [atOpen, dif_pos ha, primitive, attempt_res _ _ _ _ ha le_rfl]
  suffices ∀ (j : Fin 2) (hj : W ≤ V j),
      attempt d s a j W hj = attempt d s a i W hi from this (a 0) _
  intro j hj
  have cross (h₀ : W ≤ V 0) (h₁ : W ≤ V 1) :
      attempt d s a 0 W h₀ = attempt d s a 1 W h₁ := by
    have he := congrArg (res (le_inf h₀ h₁)) (attempts_agree d s a)
    rw [attempt_res _ _ _ _ _ (lower_all V a), attempt_res _ _ _ _ _ (lower_all V a)] at he
    exact he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (cross hi hj).symm
  · exact cross hj hi
  · rfl

private lemma boundary (hc : cob (U := V) (fun _ _ => 1) (k+1) s = 0) :
    cob (U := V) (fun _ _ => 1) k (primitive d s) = s := by
  funext a
  let W := overlap V a
  let i := a 0
  have hi : W ≤ V i := below a 0
  let f := (X.presheaf.map (homOfLE hi).op).hom.toAddMonoidHom.comp (d.lift i)
  have eq : (∑ j : Fin (k+2), (-1 : Γ(X, W)) ^ j.val *
      f (atOpen s (Fin.cons i.rev (a ∘ j.succAbove)) (meet V) -
         atOpen s (Fin.cons i (a ∘ j.succAbove)) (meet V))) = 0 := by
    simp only [← sign_map f, ← map_sum, mul_sub, Finset.sum_sub_distrib,
      contract s hc a (lower V i.rev) (lower_all V a), contract s hc a (lower V i) (lower_all V a),
      sub_self, map_zero]
  have hself (t : Cochain V (k+1)) : atOpen t a W = t a := by
    rw [atOpen, dif_pos (le_refl W)]
    exact TopCat.Presheaf.restrict_self (F := X.presheaf) _
  rw [← hself (cob _ _ _), ← hself s, at_cob _ _ (le_refl W)]
  have he (j : Fin (k+2)) := primitive_at d s _ i hi (face a j)
  simp only [he, attempt, mul_add, Finset.sum_add_distrib]
  rw [contract s hc a hi (le_refl W)]
  exact (congrArg (atOpen s a W + ·) eq).trans (add_zero _)

private lemma acyclic_of_split (d : Split V) (h : Cover V) : AcyclicStructure X :=
  ⟨2, V, h, fun _ t ht => ⟨primitive d t, boundary d t ht⟩⟩

private lemma acyclic (p : X ⟶ Ground) (h : Cover V)
    (hs : ∀ t : Γ(X, meet V), ∃ a : Γ(X, V 0), ∃ b : Γ(X, V 1),
      res (lower V 0) a + res (lower V 1) b = t) :
    AcyclicStructure X := by
  let base : ℂ →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom
  let alg (W : X.Opens) : Algebra ℂ Γ(X, W) :=
    ((X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp base).toAlgebra
  let r (i : Fin 2) : Γ(X, V i) →ₗ[ℂ] Γ(X, meet V) :=
    { toFun := res (lower V i)
      map_add' := r_add _
      map_smul' := by
        intro c x
        change res (lower V i) (res (le_top : V i ≤ ⊤) (base c) * x) =
          res (le_top : meet V ≤ ⊤) (base c) * res (lower V i) x
        rw [r_mul, restrict_twice] }
  let f := (r 0).coprod (r 1)
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨a,b,he⟩ := hs t
    exact ⟨(a,b),he⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let l : ∀ i, Γ(X, meet V) →+ Γ(X, V i) := Fin.cases
    ((LinearMap.fst ℂ _ _).comp g).toAddMonoidHom
    (Fin.cases ((LinearMap.snd ℂ _ _).comp g).toAddMonoidHom (fun i => Fin.elim0 i))
  exact acyclic_of_split ⟨l, fun t => LinearMap.congr_fun hg t⟩ h

/-- Splitting a fraction on the intersection with an extra factor y in the
second summand is what allows the two different equations of the reduced
divisor to be used in lift_global. -/
private lemma split_fractions {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    (f : A →+* R) (g : B →+* R) (t : A) (y : B) (hy : f t * g y = 1)
    (hl : ∀ a, ∃ b c, f a = g b + f t * f c) (n : ℕ) (a : A) :
    ∃ u v, f u + g y * g v = f a * (g y) ^ n := by
  induction n generalizing a with
  | zero => exact ⟨a,0, by simp⟩
  | succ n ih =>
    obtain ⟨b,c,he⟩ := hl a
    obtain ⟨u,v,h⟩ := ih c
    refine ⟨u, v + b * y ^ n, ?_⟩
    rw [map_add, map_mul, map_pow, mul_add, ← add_assoc, h, he, pow_succ']
    linear_combination -(f c * (g y) ^ n) * hy

private lemma split_sections (hV : Cover V) (t : Γ(X, V 0)) (y : Γ(X, V 1))
    (hop : meet V = X.basicOpen t) (hy : res (lower V 0) t * res (lower V 1) y = 1)
    (hl : ∀ a : Γ(X, V 0), ∃ g : Γ(X, ⊤), t ∣ a - res (show V 0 ≤ ⊤ from le_top) g)
    (z : Γ(X, meet V)) :
    ∃ u v, res (lower V 0) u + res (lower V 1) y * res (lower V 1) v = z := by
  let f := (X.presheaf.map (homOfLE (lower V 0)).op).hom
  let g := (X.presheaf.map (homOfLE (lower V 1)).op).hom
  let := f.toAlgebra
  have : IsLocalization.Away t Γ(X, meet V) :=
    (hV.1 0).isLocalization_of_eq_basicOpen t (homOfLE (lower V 0)) hop
  obtain ⟨n,a,he⟩ := IsLocalization.Away.surj t z
  change z * f t ^ n = f a at he
  have h : ∀ a, ∃ b c, f a = g b + f t * f c := by
    intro a
    obtain ⟨m,c,hc⟩ := hl a
    refine ⟨res (le_top : V 1 ≤ ⊤) m, c, ?_⟩
    have h' := congrArg (res (lower V 0)) hc
    rw [r_sub, restrict_twice, r_mul, sub_eq_iff_eq_add'] at h'
    change res (lower V 0) a = res (lower V 1) (res _ m) + _
    rw [restrict_twice]
    exact h'
  obtain ⟨u,v,hf⟩ := split_fractions f g t y hy h n a
  refine ⟨u,v,hf.trans ?_⟩
  rw [← he, mul_assoc, ← mul_pow, show f t * g y = 1 from hy, one_pow, mul_one]

variable {E : Scheme.{0}} (ι : E ⟶ X)

private lemma pull_res {A B : X.Opens} (h : A ≤ B) {z : Γ(X, B)}
    (h' : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B) :
    res h' ((ι.app B).hom z) = (ι.app A).hom (res h z) :=
  ConcreteCategory.congr_hom (ι.naturality (homOfLE h).op).symm _

private def pre (V : Fin 2 → X.Opens) : Fin 2 → E.Opens := fun i => ι ⁻¹ᵁ V i

private lemma pull_at (i : Fin 2) (z : Γ(X, V i)) :
    res (lower (pre ι V) i) ((ι.app (V i)).hom z) =
      (ι.app (meet V)).hom (res (lower V i) z) :=
  pull_res ι (lower V i) _

private lemma cover_pre [IsClosedImmersion ι] (hV : Cover V) : Cover (pre ι V) :=
  ⟨fun i => (hV.1 i).preimage ι, fun x => hV.2 (ι x)⟩

private lemma acyclic_divisor [IsClosedImmersion ι] (p : E ⟶ Ground) (hV : Cover V)
    (t : Γ(X, V 0)) (y : Γ(X, V 1))
    (hop : meet V = X.basicOpen t) (hy : res (lower V 0) t * res (lower V 1) y = 1)
    (hl : ∀ a : Γ(X, V 0), ∃ g : Γ(X, ⊤), t ∣ a - res (show V 0 ≤ ⊤ from le_top) g) :
    AcyclicStructure E := by
  apply acyclic p (cover_pre ι hV)
  intro z
  have ha : IsAffineOpen (meet V) := hop.symm ▸ (hV.1 0).basicOpen t
  obtain ⟨a,ha⟩ := ι.app_surjective (meet V) ha z
  obtain ⟨u,v,he⟩ := split_sections hV t y hop hy hl a
  refine ⟨(ι.app _).hom u, (ι.app _).hom (y*v), ?_⟩
  rw [pull_at, pull_at, r_mul]
  exact (map_add (ι.app (meet V)).hom _ _).symm.trans
    ((congrArg (ι.app (meet V)).hom he).trans ha)

private lemma pair_glue (hV : Cover V) (a : Γ(X, V 0)) (b : Γ(X, V 1))
    (hab : res (lower V 0) a = res (lower V 1) b) :
    ∃ g : Γ(X, ⊤), res (show V 0 ≤ ⊤ from le_top) g = a ∧
      res (show V 1 ≤ ⊤ from le_top) g = b := by
  let z : Family V := Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))
  have hall : ∀ i j, res (inf_le_left (a := V i) (b := V j)) (z i) =
      res (inf_le_right (a := V i) (b := V j)) (z j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hab
    · have he := congrArg (res (show V 1 ⊓ V 0 ≤ meet V from le_inf inf_le_right inf_le_left)) hab
      rw [restrict_twice, restrict_twice] at he
      exact he.symm
    · rfl
  obtain ⟨g,hg⟩ := glue hV z hall
  exact ⟨g,hg 0,hg 1⟩

private lemma global_ext (hV : Cover V) (a b : Γ(X, ⊤))
    (h0 : res (show V 0 ≤ ⊤ from le_top) a = res (show V 0 ≤ ⊤ from le_top) b)
    (h1 : res (show V 1 ≤ ⊤ from le_top) a = res (show V 1 ≤ ⊤ from le_top) b) : a = b := by
  have hu : (⊤ : X.Opens) ≤ V 0 ⊔ V 1 := by
    intro x _
    obtain ⟨i,hx⟩ := hV.2 x
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  exact X.sheaf.eq_of_locally_eq₂ (homOfLE le_top) (homOfLE le_top) hu a b h0 h1

private abbrev topRes (W : X.Opens) (x : Γ(X, ⊤)) := res (show W ≤ ⊤ from le_top) x

private lemma pull_top (W : X.Opens) (z : Γ(X, ⊤)) :
    topRes (ι ⁻¹ᵁ W) (ι.appTop.hom z) = (ι.app W).hom (topRes W z) :=
  pull_res ι le_top _

private lemma lift_global [IsClosedImmersion ι] (hV : Cover V)
    (t : Γ(X, V 0)) (y : Γ(X, V 1))
    (hop : meet V = X.basicOpen t) (hy : res (lower V 0) t * res (lower V 1) y = 1)
    (hl : ∀ a : Γ(X, V 0), ∃ g : Γ(X, ⊤), t ∣ a - topRes (V 0) g)
    (d₀ : Γ(X, V 0)) (d₁ : Γ(X, V 1))
    (h₀ : (ι.app (V 0)).hom d₀ = 0) (h₁ : (ι.app (V 1)).hom d₁ = 0)
    (hd : res (lower V 0) d₀ * res (lower V 1) y = res (lower V 1) d₁)
    (hk : ∀ z, (ι.app (meet V)).hom z = 0 → res (lower V 0) d₀ ∣ z) :
    Function.Surjective ι.appTop.hom := by
  intro z
  obtain ⟨a,ha⟩ := ι.app_surjective (V 0) (hV.1 0) (topRes _ z)
  obtain ⟨b,hb⟩ := ι.app_surjective (V 1) (hV.1 1) (topRes _ z)
  change (ι.app (V 0)).hom a = topRes _ z at ha
  change (ι.app (V 1)).hom b = topRes _ z at hb
  have he : (ι.app (meet V)).hom (res (lower V 0) a - res (lower V 1) b) = 0 := by
    erw [map_sub, ← pull_at, ← pull_at, ha, hb]
    unfold topRes
    erw [restrict_twice, restrict_twice, sub_self]
  obtain ⟨r,hr⟩ := hk _ he
  obtain ⟨u,v,heq⟩ := split_sections hV t y hop hy hl r
  have hab : res (lower V 0) (a - d₀*u) = res (lower V 1) (b + d₁*v) := by
    rw [r_sub, r_add, r_mul, r_mul, ← hd]
    rw [← heq] at hr
    linear_combination hr
  obtain ⟨g,hg₀,hg₁⟩ := pair_glue hV _ _ hab
  refine ⟨g, global_ext (cover_pre ι hV) _ _ ?_ ?_⟩
  · change topRes (ι ⁻¹ᵁ V 0) (ι.appTop.hom g) = topRes _ z
    rw [pull_top, topRes, hg₀, map_sub, map_mul, h₀, zero_mul, sub_zero, ha]
  · change topRes (ι ⁻¹ᵁ V 1) (ι.appTop.hom g) = topRes _ z
    rw [pull_top, topRes, hg₁, map_add, map_mul, h₁, zero_mul, add_zero, hb]

/-- Local equations on the two charts of the ambient blowup. The reduced
divisor has equations d₀ and d₁, with d₁ = y d₀ on the intersection. -/
private def Equations : Prop :=
  ∃ (V : Fin 2 → X.Opens) (t : Γ(X, V 0)) (y : Γ(X, V 1))
    (d₀ : Γ(X, V 0)) (d₁ : Γ(X, V 1)), Cover V ∧
    meet V = X.basicOpen t ∧ res (lower V 0) t * res (lower V 1) y = 1 ∧
    (∀ a : Γ(X, V 0), ∃ g : Γ(X, ⊤), t ∣ a - topRes (V 0) g) ∧
    (ι.app (V 0)).hom d₀ = 0 ∧ (ι.app (V 1)).hom d₁ = 0 ∧
    res (lower V 0) d₀ * res (lower V 1) y = res (lower V 1) d₁ ∧
    ∀ z, (ι.app (meet V)).hom z = 0 → res (lower V 0) d₀ ∣ z

private lemma equations_result [IsClosedImmersion ι] (p : E ⟶ Ground) (h : Equations ι) :
    Function.Surjective ι.appTop.hom ∧ AcyclicStructure E := by
  obtain ⟨V,t,y,d₀,d₁,hV,hop,hy,hl,h₀,h₁,hd,hk⟩ := h
  exact ⟨lift_global ι hV t y hop hy hl d₀ d₁ h₀ h₁ hd hk,
    acyclic_divisor ι p hV t y hop hy hl⟩

/-- Equations of the full pullback before giving its support the reduced
scheme structure. A factor of multiplicity two may be a unit. -/
private def TotalTransform (J : X.IdealSheafData) : Prop :=
  ∃ (V : Fin 2 → X.Opens) (hV : Cover V) (t : Γ(X, V 0)) (y : Γ(X, V 1))
    (u f : Γ(X, V 0)) (w g : Γ(X, V 1)),
    meet V = X.basicOpen t ∧ res (lower V 0) t * res (lower V 1) y = 1 ∧
    (∀ a : Γ(X, V 0), ∃ b : Γ(X, ⊤), t ∣ a - topRes (V 0) b) ∧
    J.ideal ⟨V 0,hV.1 0⟩ = Ideal.span {u ^ 2 * f} ∧
    J.ideal ⟨V 1,hV.1 1⟩ = Ideal.span {w ^ 2 * g} ∧
    (Ideal.span {u*f}).IsRadical ∧
    res (lower V 0) (u*f) * res (lower V 1) y = res (lower V 1) (w*g)

private lemma reduced_eq {R : Type} [CommRing R] (u f : R)
    (hr : (Ideal.span {u*f}).IsRadical) :
    (Ideal.span {u ^ 2 * f}).radical = Ideal.span {u*f} := by
  apply le_antisymm
  · rw [← Ideal.radical_eq_iff.mpr hr]
    apply Ideal.radical_mono
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact mul_dvd_mul_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = u*f)
    exact ⟨2, Ideal.mem_span_singleton.mpr ⟨f, by ring⟩⟩

private lemma to_equations {J : X.IdealSheafData} (h : TotalTransform J) :
    Equations (Scheme.IdealSheafData.vanishingIdeal J.support).subschemeι := by
  obtain ⟨V,hV,t,y,u,f,w,g,ho,hy,hl,h₀,h₁,hr,he⟩ := h
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  have hi : J.radical.ideal ⟨V 0,hV.1 0⟩ = Ideal.span {u*f} := by
    rw [Scheme.IdealSheafData.radical_ideal, h₀, reduced_eq _ _ hr]
  refine ⟨V,t,y,u*f,w*g,hV,ho,hy,hl,?_,?_,he,?_⟩
  · change u*f ∈ RingHom.ker (J.radical.subschemeι.app (V 0)).hom
    rw [J.radical.ker_subschemeι_app ⟨V 0,hV.1 0⟩, hi]
    exact Ideal.subset_span rfl
  · change w*g ∈ RingHom.ker (J.radical.subschemeι.app (V 1)).hom
    rw [J.radical.ker_subschemeι_app ⟨V 1,hV.1 1⟩, Scheme.IdealSheafData.radical_ideal, h₁]
    exact ⟨2, Ideal.mem_span_singleton.mpr ⟨g, by ring⟩⟩
  · intro z hz
    have hw : IsAffineOpen (meet V) := ho.symm ▸ (hV.1 0).basicOpen t
    change z ∈ RingHom.ker (J.radical.subschemeι.app (meet V)).hom at hz
    rw [J.radical.ker_subschemeι_app ⟨meet V,hw⟩,
      ← J.radical.map_ideal (U := ⟨meet V,hw⟩) (V := ⟨V 0,hV.1 0⟩) (lower V 0),
      hi, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz
    exact hz

end Two

namespace Resolution

variable {Z Y T : Scheme.{0}} (j : Z ⟶ Y) (π : T ⟶ Y)

private abbrev red := Scheme.IdealSheafData.vanishingIdeal (j.ker.comap π).support

private lemma factor [IsClosedImmersion j] [Surjective π] :
    ∃ h : (red j π).subscheme ⟶ Z,
      h ≫ j = (red j π).subschemeι ≫ π ∧ Function.Surjective h := by
  have hle : j.ker ≤ ((red j π).subschemeι ≫ π).ker :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr
      (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl)
  let h := IsClosedImmersion.lift j ((red j π).subschemeι ≫ π) hle
  have hf : h ≫ j = (red j π).subschemeι ≫ π := IsClosedImmersion.lift_fac _ _ _
  refine ⟨h, hf, fun z => ?_⟩
  obtain ⟨t, ht⟩ := π.surjective (j z)
  have hm : t ∈ Set.range (red j π).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, red,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Scheme.IdealSheafData.support_comap]
    exact j.range_subset_ker_support ⟨z,ht.symm⟩
  obtain ⟨x, rfl⟩ := hm
  refine ⟨x,j.isClosedEmbedding.injective ?_⟩
  change (h ≫ j) x = _
  rw [hf]
  exact ht

private lemma direct_image [AlgebraicGeometry.IsReduced Z] [IsClosedImmersion j]
    [IsProper π] [Surjective π] (q : Y ⟶ Ground)
    (hp : Function.Surjective π.appTop.hom) (he : Two.Equations (red j π).subschemeι) :
    ∃ h : (red j π).subscheme ⟶ Z, h ≫ j = (red j π).subschemeι ≫ π ∧
      Function.Bijective h.appTop.hom ∧ AcyclicStructure (red j π).subscheme := by
  obtain ⟨h, hf, hs⟩ := factor j π
  have : IsProper (h ≫ j) := hf.symm ▸ (inferInstance : IsProper ((red j π).subschemeι ≫ π))
  have := IsProper.of_comp h j
  have : Surjective h := ⟨hs⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant h
  obtain ⟨hl,ha⟩ := Two.equations_result _ (h ≫ j ≫ q) he
  refine ⟨h,hf,⟨h.app_injective ⊤, ?_⟩,ha⟩
  intro a
  obtain ⟨b,hb⟩ := hl a
  obtain ⟨c,hc⟩ := hp b
  refine ⟨j.appTop.hom c, ?_⟩
  change (h ≫ j).appTop.hom c = _
  rw [hf]
  exact (congrArg (red j π).subschemeι.appTop.hom hc).trans hb

end Resolution

namespace Resolution
variable {Z Y T : Scheme.{0}}

private lemma onto {R S K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R →+* S) (hf : f.IsIntegral) (g : S →+* K) (hg : Function.Injective g)
    (he : ∀ x, g (f x) = algebraMap R K x) : Function.Surjective f := by
  let := f.toAlgebra
  let e : S →ₐ[R] K := { g with commutes' := he }
  intro y
  have h : _root_.IsIntegral R (e y) := (_root_.IsIntegral.map e (hf y))
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨x,hg ((he x).trans hx)⟩

private lemma restriction_inj [AlgebraicGeometry.IsIntegral T] (W : T.Opens) [Nonempty W] :
    Function.Injective W.ι.appTop.hom := by
  have : Nonempty (W.ι ''ᵁ ⊤) := W.ι_image_top.symm ▸ (inferInstance : Nonempty W)
  exact map_injective_of_isIntegral T (homOfLE (le_top : W.ι ''ᵁ ⊤ ≤ ⊤))

private lemma iso_off [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral T]
    [IsAffine Y] [IsIntegrallyClosed Γ(Y, ⊤)] (π : T ⟶ Y) [IsProper π]
    (V : Y.Opens) (hd : Dense (V : Set Y)) [IsIso (π ∣_ V)] :
    Surjective π ∧ Function.Surjective π.appTop.hom := by
  have in_range : (V : Set Y) ⊆ Set.range π := by
    intro y hy
    obtain ⟨x,hx⟩ := (π ∣_ V).surjective ⟨y,hy⟩
    exact ⟨x.val, (morphismRestrict_base_coe π V x).symm.trans (congrArg Subtype.val hx)⟩
  have surj : Surjective π := by
    refine ⟨fun y => ?_⟩
    exact (closure_minimal in_range π.isClosedMap.isClosed_range) (hd y)
  refine ⟨surj, ?_⟩
  have : Nonempty V := hd.nonempty.to_subtype
  have : Nonempty (π ⁻¹ᵁ V) := Nonempty.map (inv (π ∣_ V)) (inferInstance : Nonempty V)
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top Y)
  let i := inv (π ∣_ V) ≫ (π ⁻¹ᵁ V).ι
  have fac : i ≫ π = V.ι := by
    unfold i
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let f := i.appTop ≫ V.topIso.hom ≫ Y.germToFunctionField V
  apply onto π.appTop.hom (isIntegral_appTop_of_universallyClosed π) f.hom
  · have hinj : Function.Injective i.appTop.hom := by
      have hl : Function.LeftInverse (π ∣_ V).appTop.hom (inv (π ∣_ V)).appTop.hom := by
        intro x
        change ((π ∣_ V) ≫ inv (π ∣_ V)).appTop.hom x = x
        rw [IsIso.hom_inv_id]
        rfl
      exact hl.injective.comp (restriction_inj _)
    exact (Y.germToFunctionField_injective V).comp
      (V.topIso.commRingCatIsoToRingEquiv.injective.comp hinj)
  · intro z
    have eq : π.appTop ≫ f = Y.germToFunctionField ⊤ := by
      dsimp only [f]
      erw [← Category.assoc, ← Scheme.Hom.comp_appTop, fac, Scheme.Opens.ι_appTop,
        Scheme.Opens.topIso_hom, ← Category.assoc, ← Functor.map_comp]
      exact Y.presheaf.germ_res (homOfLE (le_top : V ≤ ⊤)) _ _
    exact ConcreteCategory.congr_hom eq z

end Resolution

namespace Crossing
open IsLocalRing

private lemma generators (R : Type) [CommRing R] [IsRegularLocalRing R] :
    ∃ (m : ℕ) (y : Fin m → R), (m : WithBot ℕ∞) = ringKrullDim R ∧
      Ideal.span (Set.range y) = maximalIdeal R := by
  obtain ⟨s, hs, he⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i).val, ?_, ?_⟩
  · rw [hs]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  · have eq : Set.range (fun i => (s.equivFin.symm i).val) = (s : Set R) := by
      ext z
      exact ⟨fun ⟨i,hi⟩ => hi ▸ (s.equivFin.symm i).property, fun hz =>
        ⟨s.equivFin ⟨z,hz⟩, by simp⟩⟩
    rw [eq]
    exact he

private lemma numerators {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] {m : ℕ} (y : Fin m → S) :
    ∃ z : Fin m → R,
      Ideal.span (Set.range (algebraMap R S ∘ z)) = Ideal.span (Set.range y) := by
  choose a ha using fun i => IsLocalization.surj P.primeCompl (y i)
  refine ⟨fun i => (a i).1, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i,rfl⟩
    change algebraMap R S (a i).1 ∈ _
    rw [← ha i, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i,rfl⟩
    have h := IsLocalization.map_units S (a i).2
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    have he : y i = b * algebraMap R S (a i).1 := by
      rw [← ha i, mul_left_comm, mul_comm b, hb, mul_one]
    rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

end Crossing

namespace Resolution

/-- A two-chart embedded resolution with a normal affine ambient scheme. -/
private def Presentation {Z : Scheme.{0}} (p : Z ⟶ Ground) : Prop :=
  ∃ (Y T : Scheme.{0}) (q : Y ⟶ Ground) (j : Z ⟶ Y) (π : T ⟶ Y),
    AlgebraicGeometry.IsIntegral Y ∧ IsAffine Y ∧ IsIntegrallyClosed Γ(Y, ⊤) ∧
    IsSeparated q ∧ Smooth q ∧ QuasiCompact q ∧
    AlgebraicGeometry.IsIntegral T ∧ Smooth (π ≫ q) ∧ IsProper π ∧
    IsClosedImmersion j ∧ j ≫ q = p ∧
    (∃ W : Y.Opens, (W : Set Y) = (Set.range j)ᶜ ∧ Dense (W : Set Y) ∧ IsIso (π ∣_ W)) ∧
    NormalCrossingIdeal (j.ker.comap π) ∧ Two.TotalTransform (j.ker.comap π)

private lemma chart {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z] {p : Z ⟶ Ground}
    (h : Presentation p) : DuBoisChart p := by
  obtain ⟨Y,T,q,j,π,hY,hAf,hIc,hsep,hq,hqc,hT,hs,hp,hj,hjp,hW,hn,he⟩ := h
  refine ⟨Y,T,q,j,π,hY,hsep,hq,hqc,hT,hs,hp,hj,hjp,hW,hn,?_⟩
  obtain ⟨W,_,hd,hiso⟩ := hW
  obtain ⟨hsur,honto⟩ := iso_off π W hd
  exact direct_image j π q honto (Two.to_equations he)

end Resolution
end DivisorObstruction

namespace DivisorObstruction

/- A graded coordinate ring over R inside K[T]. We use Mathlib's
DirectSum.IsInternal.gradedAlgebra, the properness theorem for Proj,
and the comparison of basic opens with homogeneous localizations. -/
namespace Cone
open Polynomial
variable (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K] {α : Type} (d : α → K)

private def B := Algebra.adjoin R (Set.range (fun a => monomial 1 (d a)))
private def z (a : α) : B R d := ⟨monomial 1 (d a), Algebra.subset_adjoin ⟨a,rfl⟩⟩
private def M := Submodule.span R (Set.range (z R d))

private lemma gen : Algebra.adjoin R (Set.range (z R d)) = ⊤ := by
  apply (Subalgebra.map_injective (f := (B R d).val) Subtype.val_injective)
  rw [Algebra.map_top, Subalgebra.range_val, ← Algebra.adjoin_image, ← Set.range_comp]
  rfl

private lemma mono {n : ℕ} {x : B R d} (hx : x ∈ M R d ^ n) :
    ∃ k : K, (x : K[X]) = monomial n k := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨algebraMap R K r, rfl⟩
  | add x y i hx hy h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q, by rw [Subalgebra.coe_add, hp,hq,map_add]⟩
  | mem_mul m hm i y hy h =>
    obtain ⟨k,hk⟩ := h
    have he : ∃ b : K, (m : K[X]) = monomial 1 b := by
      induction hm using Submodule.span_induction with
      | mem x h => obtain ⟨a,rfl⟩ := h; exact ⟨_,rfl⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ h k =>
        obtain ⟨p,hp⟩ := h
        obtain ⟨q,hq⟩ := k
        exact ⟨p+q, by rw [Subalgebra.coe_add, hp,hq,map_add]⟩
      | smul r x _ h =>
        obtain ⟨b,hb⟩ := h
        exact ⟨algebraMap R K r*b, by
          change (r • (x : K[X])) = _
          rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply, C_mul_monomial]⟩
    obtain ⟨b,hb⟩ := he
    exact ⟨b*k, by rw [Subalgebra.coe_mul, hb,hk,monomial_mul_monomial, add_comm 1]⟩

private lemma indep : iSupIndep fun n : ℕ => M R d ^ n := by
  refine iSupIndep_def.mpr fun i => Submodule.disjoint_def.mpr fun x hx hx' => ?_
  let F : B R d →ₗ[R] K :=
    ((lcoeff K i).restrictScalars R).comp (B R d).val.toLinearMap
  have le : (⨆ j : ℕ, ⨆ _ : j ≠ i, M R d ^ j) ≤ LinearMap.ker F := by
    refine iSup₂_le fun j hji y hy => ?_
    obtain ⟨a,ha⟩ := mono R d hy
    change (y : K[X]).coeff i = 0
    simp [ha,coeff_monomial,hji]
  have e : (x : K[X]).coeff i = 0 := le hx'
  obtain ⟨a,ha⟩ := mono R d hx
  simp [ha] at e
  exact Subtype.ext (by simp [ha,e])

private lemma full : (⨆ n : ℕ, M R d ^ n) = ⊤ := by
  apply top_unique
  intro x ht
  clear ht
  have hx : x ∈ Algebra.adjoin R (Set.range (z R d)) := by rw [gen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact (le_iSup (fun n : ℕ => M R d ^ n) 1)
      (by rw [pow_one]; exact Submodule.subset_span hy)
  | algebraMap r =>
    exact (le_iSup (fun n : ℕ => M R d ^ n) 0)
      (Submodule.mem_one.mpr ⟨_,rfl⟩)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have h : (⨆ n : ℕ, M R d ^ n) * (⨆ n : ℕ, M R d ^ n) ≤ ⨆ n : ℕ, M R d ^ n := by
      rw [Submodule.iSup_mul]
      refine iSup_le fun i => ?_
      rw [Submodule.mul_iSup]
      exact iSup_le fun j => by rw [← pow_add]; apply le_iSup
    exact h (Submodule.mul_mem_mul hx hy)

private abbrev gr (n : ℕ) := M R d ^ n
private instance grad : GradedAlgebra (gr R d) :=
  DirectSum.IsInternal.gradedAlgebra (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (indep R d) (full R d))

private lemma deg (a : α) : z R d a ∈ gr R d 1 := by
  rw [gr,pow_one]
  exact Submodule.subset_span (Set.mem_range_self _)

private def ev : B R d →+* K := (evalRingHom (1 : K)).comp (B R d).val.toRingHom

private lemma ev_base (r : R) : ev R d (algebraMap R (B R d) r) = algebraMap R K r := by
  change eval 1 (C _) = _
  exact eval_C

private lemma ev_z (a : α) : ev R d (z R d a) = d a := by
  change eval 1 (monomial 1 (d a)) = _
  simp

private lemma ev_zero {n : ℕ} {x : B R d} (hx : x ∈ gr R d n) (h : ev R d x = 0) :
    x = 0 := by
  obtain ⟨k,hk⟩ := mono R d hx
  change eval 1 (x : K[X]) = 0 at h
  simp [hk] at h
  exact Subtype.ext (by simp [hk,h])

open HomogeneousLocalization
variable {R d}
private def valAt {x : B R d} (h : ev R d x ≠ 0) : Away (gr R d) x →+* K :=
  (IsLocalization.lift (M := Submonoid.powers x) (S := Localization.Away x)
    (g := ev R d) (by
      rintro ⟨_,n,rfl⟩
      exact (show IsUnit (ev R d (x ^ n)) by rw [map_pow]; exact (isUnit_iff_ne_zero.mpr h).pow _))).comp
    (algebraMap _ _)

private lemma valAt_mk {x : B R d} (h : ev R d x ≠ 0) {m : ℕ} (hx : x ∈ gr R d m)
    (n : ℕ) (b : B R d) (hb : b ∈ gr R d (n • m)) :
    valAt h (Away.mk (gr R d) hx n b hb) = ev R d b / ev R d x ^ n := by
  unfold valAt
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change _ = ev R d (x ^ n) * _
  rw [map_pow, mul_div_cancel₀ _ (pow_ne_zero _ h)]

private lemma valAt_inj {x : B R d} (h : ev R d x ≠ 0) {m : ℕ} (hx : x ∈ gr R d m) :
    Function.Injective (valAt h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective (gr R d) hx y
  rw [valAt_mk] at hy
  have eq := ev_zero R d hb ((div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero n h))
  subst b
  exact mk_eq_zero_of_num _ (Subtype.ext rfl)

variable (R d)
private lemma injZ (a : α) (h : d a ≠ 0) : ev R d (z R d a) ≠ 0 := by rwa [ev_z]

private lemma in_range (a : α) (h : d a ≠ 0) {S : Subring K}
    (hR : ∀ r, algebraMap R K r ∈ S) (hd : ∀ i, d i / d a ∈ S)
    (x : Away (gr R d) (z R d a)) : valAt (injZ R d a h) x ∈ S := by
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective (gr R d) (deg R d a) x
  rw [valAt_mk,ev_z]
  rw [smul_eq_mul,mul_one] at hb
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap r => simpa [ev_base] using hR r
  | add x y i _ _ h k => rw [map_add,add_div]; exact S.add_mem h k
  | mem_mul m hm i y _ hy =>
    rw [map_mul,pow_succ', mul_div_mul_comm]
    refine S.mul_mem ?_ hy
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; rw [ev_z]; exact hd j
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,add_div]; exact S.add_mem h k
    | smul r x _ h => rw [Algebra.smul_def,map_mul,ev_base,mul_div_assoc]; exact S.mul_mem (hR r) h

private lemma irr (P : Ideal (B R d)) (h : ∀ a, z R d a ∈ P) :
    (HomogeneousIdeal.irrelevant (gr R d)).toIdeal ≤ P := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  rintro (_|n) hn
  · exact (lt_irrefl _ hn).elim
  have hh : M R d ≤ P.restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  change M R d ^ (n+1) ≤ P.restrictScalars R
  rw [pow_succ]
  exact Submodule.mul_le.mpr fun x _ y hy => Ideal.mul_mem_left P _ (hh hy)

private lemma cover (t : Set α)
    (H : ∀ (P : Ideal (B R d)), P.IsPrime → (∀ i ∈ t, z R d i ∈ P) → ∀ i, z R d i ∈ P)
    (x : Proj (gr R d)) : ∃ i ∈ t, x ∈ Proj.basicOpen (gr R d) (z R d i) := by
  by_contra! bad
  exact x.not_irrelevant_le (irr R d _ (H _ x.isPrime (fun i hi => by
    exact not_not.mp (bad i hi))))

private instance ft [Finite α] : Algebra.FiniteType (gr R d 0) (B R d) := by
  have : Algebra.FiniteType R (B R d) := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have : IsScalarTower R (gr R d 0) (B R d) := 
    IsScalarTower.of_algebraMap_eq (R := R) (S := gr R d 0) (A := B R d) fun _ => rfl
  exact Algebra.FiniteType.of_restrictScalars_finiteType R _ _

private def base [FaithfulSMul R K] : R ≃+* (gr R d 0) :=
  RingEquiv.ofBijective (algebraMap R (gr R d 0)) (by
    constructor
    · intro x y h
      apply FaithfulSMul.algebraMap_injective R K
      rw [← ev_base R d x, ← ev_base R d y]
      exact congrArg (fun a : gr R d 0 => ev R d a) h
    · rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hx
      exact ⟨r,rfl⟩)

private def proj [FaithfulSMul R K] : Proj (gr R d) ⟶ Spec (.of R) :=
  Proj.toSpecZero _ ≫ Spec.map ((base R d).toCommRingCatIso.hom)

private instance proper [Finite α] [FaithfulSMul R K] : IsProper (proj R d) := by
  unfold proj
  infer_instance

section
variable {A : Type} [CommRing A] {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] {a : A}
private lemma principal (y : NumDenSameDeg G (.powers a)) :
    (Proj G).basicOpen (Proj.awayToSection G a (mk y)) =
      Proj.basicOpen G a ⊓ Proj.basicOpen G y.num.1 := by
  let U := Proj.basicOpen G a
  have he : Proj.basicOpenToSpec G a ⁻¹ᵁ PrimeSpectrum.basicOpen (mk y) =
      U.ι ⁻¹ᵁ Proj.basicOpen G y.num.1 :=
    ProjectiveSpectrum.Proj.toSpec_preimage_basicOpen G y
  rw [← basicOpen_eq_of_affine (R := .of (Away G a)), Scheme.preimage_basicOpen,
    Proj.basicOpenToSpec_app_top] at he
  let e := Scheme.ΓSpecIso (.of (Away G a))
  change U.toScheme.basicOpen
    (U.topIso.inv (Proj.awayToSection G a (e.hom (e.inv (mk y))))) = _ at he
  rw [Iso.inv_hom_id_apply] at he
  rw [← U.ι_image_basicOpen_topIso_inv]
  erw [he, Scheme.Hom.image_preimage_eq_opensRange_inf]
  simp [U]

end

variable {R d}
private def chartVal {x : B R d} {m : ℕ} (hx : x ∈ gr R d m) (hm : 0 < m)
    (hn : ev R d x ≠ 0) :
    Γ(Proj (gr R d), Proj.basicOpen (gr R d) x) →+* K :=
  (valAt hn).comp (Proj.basicOpenIsoAway (gr R d) x hx hm).inv.hom

private lemma chartVal_away {x : B R d} {m : ℕ} (hx : x ∈ gr R d m) (hm : 0 < m)
    (hn : ev R d x ≠ 0) (y : Away (gr R d) x) :
    chartVal hx hm hn (Proj.awayToSection (gr R d) x y) = valAt hn y := by
  let e := Proj.basicOpenIsoAway (gr R d) x hx hm
  change valAt hn (e.inv (e.hom y)) = _
  rw [Iso.hom_inv_id_apply]

private lemma chartVal_inj {x : B R d} {m : ℕ} (hx : x ∈ gr R d m) (hm : 0 < m)
    (hn : ev R d x ≠ 0) : Function.Injective (chartVal hx hm hn) :=
  (valAt_inj hn hx).comp
    (Proj.basicOpenIsoAway (gr R d) x hx hm).symm.commRingCatIsoToRingEquiv.injective

private lemma changeChart {x y w : B R d} (hx : x ∈ gr R d 1) (hy : y ∈ gr R d 1)
    (hw : w ∈ gr R d 2) (e : w = x * y) (hn : ev R d x ≠ 0) (hn' : ev R d w ≠ 0)
    (s : Γ(Proj (gr R d), Proj.basicOpen (gr R d) x)) :
    chartVal hw (by decide) hn' (res (Proj.basicOpen_mono _ _ _ ⟨y,e⟩) s) =
      chartVal hx (by decide) hn s := by
  have hny : ev R d y ≠ 0 := by
    rw [e,map_mul] at hn'
    exact right_ne_zero_of_mul hn'
  obtain ⟨u,rfl⟩ := (Proj.basicOpenIsoAway _ x hx (by decide)).commRingCatIsoToRingEquiv.surjective s
  change chartVal _ _ _ (res _ (Proj.awayToSection _ x u)) =
    chartVal _ _ _ (Proj.awayToSection _ x u)
  have h := ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (gr R d) hy e) u
  change Proj.awayToSection _ w (awayMap _ hy e u) = res _ (Proj.awayToSection _ x u) at h
  rw [← h, chartVal_away, chartVal_away]
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective _ hx u
  rw [awayMap_mk, valAt_mk, valAt_mk, map_mul, e, map_mul, map_pow, mul_pow]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hny)

private lemma pullAux {A : Type} [CommRing A] {σ : Type} [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] {x : A}
    (hx : x ∈ G 1) (b : CommRingCat.of R ⟶ CommRingCat.of (G 0)) :
    (Proj.basicOpen G x).ι ≫ Proj.toSpecZero G ≫ Spec.map b =
    (Proj.basicOpen G x).toSpecΓ ≫ Spec.map
       (b ≫ CommRingCat.ofHom (fromZeroRingHom G (.powers x)) ≫ Proj.awayToSection G x) := by
  rw [← cancel_epi (Proj.basicOpenIsoSpec G x hx (by decide)).inv]
  rw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, Proj.awayι_toSpecZero,
    Spec.map_comp b, Spec.map_comp, Category.assoc (Spec.map (Proj.awayToSection G x)), ← Category.assoc _ (Spec.map (Proj.awayToSection G x)),
    ← Proj.basicOpenToSpec, ← Proj.basicOpenIsoSpec_hom G x hx (by decide), Iso.inv_hom_id_assoc]

private lemma valBase [FaithfulSMul R K] {x : B R d} (hn : ev R d x ≠ 0) (r : R) :
    valAt hn (fromZeroRingHom _ _ (base R d r)) = algebraMap R K r := by
  unfold valAt
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  change IsLocalization.lift _ (Localization.mk (algebraMap R (B R d) r)
    (1 : Submonoid.powers x)) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, ev_base, Submonoid.coe_one, map_one, one_mul]

private lemma pull [FaithfulSMul R K] {x : B R d} (hx : x ∈ gr R d 1)
    (hn : ev R d x ≠ 0) :
    let U := Proj.basicOpen (gr R d) x
    ∃ f : CommRingCat.of R ⟶ Γ(Proj (gr R d), U),
      U.ι ≫ proj R d = U.toSpecΓ ≫ Spec.map f ∧
      ∀ r : R, chartVal hx (by decide) hn (f r) = algebraMap R K r := by
  let e : CommRingCat.of R ⟶ CommRingCat.of (gr R d 0) := (base R d).toCommRingCatIso.hom
  let v : CommRingCat.of (gr R d 0) ⟶ CommRingCat.of (Away (gr R d) x) :=
    CommRingCat.ofHom (fromZeroRingHom (gr R d) (.powers x))
  let t := Proj.awayToSection (gr R d) x
  refine ⟨e ≫ v ≫ t, pullAux (gr R d) hx e, ?_⟩
  intro r
  change chartVal hx _ hn (Proj.awayToSection (gr R d) x (v (e r))) = _
  rw [chartVal_away]
  exact valBase hn r
variable {n : ℕ}

/-- A projective model whose sections on each chart embed into K.
The indices a select a subcover of the standard opens. The fields coord,
base and gen identify the image on chart i as the ring generated over R
by the ratios d j / d (a i). The field eq compares both restrictions. -/
private structure Model (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K]
    {α : Type} (d : α → K) (a : Fin n → α) where
  X : Scheme.{0}
  p : X ⟶ Spec (.of R)
  proper : IsProper p
  U : Fin n → X.Opens
  cover : Cover U
  value : ∀ i, Γ(X, U i) →+* K
  inj : ∀ i, Function.Injective (value i)
  coord : ∀ i j, ∃ x, value i x = d j / d (a i)
  base : ∀ i, ∃ f : CommRingCat.of R ⟶ Γ(X, U i),
    (U i).ι ≫ p = (U i).toSpecΓ ≫ Spec.map f ∧
    ∀ r : R, value i (f r) = algebraMap R K r
  gen : ∀ i (S : Subring K), (∀ r, algebraMap R K r ∈ S) →
    (∀ j, d j / d (a i) ∈ S) → ∀ x, value i x ∈ S
  overlap : ∀ i j x, value i x = d (a j) / d (a i) → X.basicOpen x = U i ⊓ U j
  eq : ∀ i j, ∃ v : Γ(X, U i ⊓ U j) →+* K, Function.Injective v ∧
    (∀ x, v (res inf_le_left x) = value i x) ∧ ∀ x, v (res inf_le_right x) = value j x


private lemma movePair {X : Scheme.{0}} {U V W : X.Opens} {K : Type} [Field K]
    {f : Γ(X, U) →+* K} {g : Γ(X, V) →+* K} (e : W = U ⊓ V)
    (h : ∃ v : Γ(X, W) →+* K, Function.Injective v ∧
      (∀ x, v (res (e.le.trans inf_le_left) x) = f x) ∧
      ∀ x, v (res (e.le.trans inf_le_right) x) = g x) :
    ∃ v : Γ(X, U ⊓ V) →+* K, Function.Injective v ∧
      (∀ x, v (res inf_le_left x) = f x) ∧ ∀ x, v (res inf_le_right x) = g x := by
  subst W
  exact h

private def build [Finite α] [FaithfulSMul R K] (a : Fin n → α)
    (ha : ∀ i, d (a i) ≠ 0)
    (H : ∀ (P : Ideal (B R d)), P.IsPrime → (∀ i, z R d (a i) ∈ P) → ∀ i, z R d i ∈ P) :
    Model R d a where
  X := Proj (gr R d)
  p := proj R d
  proper := proper R d
  U i := Proj.basicOpen (gr R d) (z R d (a i))
  cover := by
    refine ⟨fun i => Proj.isAffineOpen_basicOpen _ _ (deg R d (a i)) (by decide), fun x => ?_⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := cover R d (Set.range a)
      (fun P hp h => H P hp fun i => h _ (Set.mem_range_self i)) x
    exact ⟨i,hi⟩
  value i := chartVal (deg R d (a i)) (by decide) (injZ R d _ (ha i))
  inj i := chartVal_inj _ _ _
  base i := pull _ _
  coord i j := by
    let y := Away.mk (gr R d) (deg R d (a i)) 1 (z R d j) (by simpa using deg R d j)
    refine ⟨Proj.awayToSection _ _ y, ?_⟩
    rw [chartVal_away]
    unfold y
    rw [valAt_mk,ev_z,ev_z,pow_one]
  gen i S hR hd x := in_range R d _ (ha i) hR hd _
  overlap i j y h := by
    let w := Away.mk (gr R d) (deg R d (a i)) 1 (z R d (a j)) (by simpa using deg R d (a j))
    have he : y = Proj.awayToSection (gr R d) _ w := by
      apply chartVal_inj (deg R d (a i)) (by decide) (injZ R d _ (ha i))
      rw [h, chartVal_away]
      unfold w
      rw [valAt_mk, ev_z, ev_z, pow_one]
    rw [he]
    exact principal _ _
  eq i j := by
    apply movePair (Proj.basicOpen_mul _ _ _)

    have hi := deg R d (a i)
    have hj := deg R d (a j)
    have hn : ev R d (z R d (a i) * z R d (a j)) ≠ 0 := by
      rw [map_mul,ev_z,ev_z]
      exact mul_ne_zero (ha i) (ha j)
    have hw := SetLike.mul_mem_graded hi hj
    exact ⟨chartVal hw (by decide) hn, chartVal_inj _ _ _,
      changeChart hi hj hw rfl (injZ R d _ (ha i)) hn,
      changeChart hj hi hw (mul_comm _ _) (injZ R d _ (ha j)) hn⟩

private lemma affineModel {A : Type} [CommRing A] [IsDomain A]
    (d : Fin 2 → A) (h : ∀ i, d i ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra A K) (f : A →+* K),
      Function.Injective f ∧ (∀ r, algebraMap A K r = f r) ∧ Nonempty (Model A (f ∘ d) id) := by
  let K := FractionRing A
  let f := algebraMap A K
  have hi : Function.Injective f := IsFractionRing.injective A K
  have hn : ∀ i, f (d i) ≠ 0 := fun i he => h i (hi (he.trans f.map_zero.symm))
  exact ⟨K, inferInstance, inferInstance, f, hi, fun _ => rfl,
    ⟨build (R := A) (d := f ∘ d) id hn (fun _ _ h => h)⟩⟩

end Cone


namespace Surface

open Polynomial

private def cst : ℂ →+* Plane := C.comp C

private lemma poly_mem {R S : Type} [CommRing R] [CommRing S]
    (B : Subring S) (f : R[X] →+* S) (hc : ∀ r, f (C r) ∈ B)
    (hx : f Polynomial.X ∈ B) (p : R[X]) : f p ∈ B := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add]; exact B.add_mem h k
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact B.mul_mem (hc r) (B.pow_mem hx n)

private lemma plane_mem {S : Type} [CommRing S] (B : Subring S) (f : Plane →+* S)
    (hc : ∀ r, f (cst r) ∈ B) (hu : f u ∈ B) (hv : f v ∈ B) (p : Plane) :
    f p ∈ B :=
  poly_mem B f (poly_mem B (f.comp C) hc hv) hu p

private lemma chart_mem {S : Type} [CommRing S] (B : Subring S) {i : Fin 4}
    (f : Chart i →+* S)
    (hc : ∀ r, f (algebraMap Plane (Chart i) (cst r)) ∈ B)
    (hu : f (algebraMap Plane (Chart i) u) ∈ B) (hv : f (algebraMap Plane (Chart i) v) ∈ B)
    (hw : f QuadraticAlgebra.omega ∈ B) (p : Chart i) : f p ∈ B := by
  have h := plane_mem B (f.comp (algebraMap Plane (Chart i))) hc hu hv
  obtain ⟨x,y⟩ := p
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, ← QuadraticAlgebra.C_mul_eq_smul, QuadraticAlgebra.C_eq_algebraMap, map_add, map_mul]
  exact B.add_mem (h x) (B.mul_mem (h y) hw)

variable {K : Type} [Field K]

/-- Pairs obtained by evaluating a single fraction at two substitutions.
Keeping a common denominator makes it possible to check an inverse on
generators and deduce injectivity on the entire coordinate ring. -/
private def pairs {R : Type} [CommRing R] (f g : R →+* K) : Subring (K × K) where
  carrier := {p | ∃ a b : R, f b ≠ 0 ∧ g b ≠ 0 ∧ p.1 * f b = f a ∧ p.2 * g b = g a}
  zero_mem' := ⟨0,1,by simp⟩
  one_mem' := ⟨1,1,by simp⟩
  neg_mem' := by
    rintro x ⟨a,b,h,k,m,n⟩
    exact ⟨-a,b,h,k,by simp [m,n]⟩
  add_mem' := by
    rintro x y ⟨a,b,h,k,m,n⟩ ⟨c,e,l,o,p,q⟩
    refine ⟨a*e+c*b,b*e,by rw [map_mul]; exact mul_ne_zero h l,
      by rw [map_mul]; exact mul_ne_zero k o,?_,?_⟩
    · simp only [Prod.fst_add, map_add, map_mul, ← m, ← p]; ring
    · simp only [Prod.snd_add, map_add, map_mul, ← n, ← q]; ring
  mul_mem' := by
    rintro x y ⟨a,b,h,k,m,n⟩ ⟨c,e,l,o,p,q⟩
    refine ⟨a*c,b*e,by rw [map_mul]; exact mul_ne_zero h l,
      by rw [map_mul]; exact mul_ne_zero k o,?_,?_⟩
    · simp only [Prod.fst_mul, map_mul, ← m, ← p]; ring
    · simp only [Prod.snd_mul, map_mul, ← n, ← q]; ring

private lemma reversible {R : Type} [CommRing R] {f g t : R →+* K}
    (hf : Function.Injective f) (h : ∀ p, (t p, f p) ∈ pairs f g) : Function.Injective t := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨a,b,hb,kb,ha,ka⟩ := h p
  change t p * f b = f a at ha
  rw [hp,zero_mul,← f.map_zero] at ha
  have he : a = 0 := (hf ha).symm
  change f p * g b = g a at ka
  rw [he,map_zero] at ka
  exact hf ((mul_eq_zero.mp ka).resolve_right kb |>.trans f.map_zero.symm)

private def sub (c : ℂ →+* K) (x y : K) : Plane →+* K :=
  eval₂RingHom (eval₂RingHom c y) x

@[simp] private lemma su (c : ℂ →+* K) (x y : K) : sub c x y u = x := by simp [sub,u]
@[simp] private lemma sv (c : ℂ →+* K) (x y : K) : sub c x y v = y := by simp [sub,v]
@[simp] private lemma sc (c : ℂ →+* K) (x y : K) (r : ℂ) : sub c x y (cst r) = c r := by
  simp [sub,cst]

private def xu (x y : K) (i : Fin 4) : K := ![x,x*y,1/x,1/(x*y)] i
private def yv (y : K) (i : Fin 4) : K := if dir i = 2 then y else 1/y
private def zw (x y w : K) (i : Fin 4) : K := ![w,w*y,w/x^2,w*y/(x*y)^2] i

private lemma new_inj {f : Plane →+* K} (hf : Function.Injective f) (i : Fin 4) :
    Function.Injective (sub (f.comp cst) (xu (f u) (f v) i) (yv (f v) i)) := by
  let x := f u
  let y := f v
  have hx : f u ≠ 0 := fun h => X_ne_zero (hf (h.trans f.map_zero.symm))
  have hy : f v ≠ 0 := fun h => (C_ne_zero.mpr X_ne_zero) (hf (h.trans f.map_zero.symm))
  let g := sub (f.comp cst) (![x,x*y,1/x, y/x] i) (yv y i)
  let t := sub (f.comp cst) (xu x y i) (yv y i)
  apply reversible (g := g) hf
  apply plane_mem (pairs f g) (t.prod f)
  · intro r
    exact ⟨cst r,1,by simp [t,g]⟩
  · change (t u, f u) ∈ pairs f g
    fin_cases i
    · exact ⟨u,1,by simp [g,t,x,xu]⟩
    · exact ⟨u*v,1,by simp [g,t,x,y,xu,yv,dir]; field_simp; simp⟩
    · exact ⟨1,u,by simp [g,t,x,y,xu,hx]⟩
    · exact ⟨1,u*v,by simp [g,t,x,y,xu,yv,dir,hx,hy]; field_simp; simp⟩
  · change (t v, f v) ∈ pairs f g
    by_cases e : dir i = 2
    · exact ⟨v,1,by simp [g,t,y,yv,e]⟩
    · exact ⟨1,v,by simp [g,t,y,yv,e,hy]⟩

private lemma map_chart {f : Plane →+* K} (hf : Function.Injective f) {w : K}
    (hw : w^2 = f u ^ 2 * (1 + f u ^ 2 * f v)) (i : Fin 4) :
    ∃ g : Chart i →+* K, Function.Injective g ∧
    (∀ r, g (algebraMap Plane (Chart i) (cst r)) = f (cst r)) ∧
    g (algebraMap Plane (Chart i) u) = xu (f u) (f v) i ∧
    g (algebraMap Plane (Chart i) v) = yv (f v) i ∧
    g QuadraticAlgebra.omega = zw (f u) (f v) w i := by
  have hx : f u ≠ 0 := fun h => X_ne_zero (hf (h.trans f.map_zero.symm))
  have hy : f v ≠ 0 := fun h => (C_ne_zero.mpr X_ne_zero) (hf (h.trans f.map_zero.symm))
  let g := sub (f.comp cst) (xu (f u) (f v) i) (yv (f v) i)
  let b := zw (f u) (f v) w i
  have he : b ^ 2 = g (rad i) := by
    fin_cases i <;> simp [g,b,rad,inner,innerRad,outerRad,zw,xu,yv,dir,div_pow,mul_pow,hw] <;>
      field_simp
    exact Or.inl trivial
  let := g.toAlgebra
  let φ : Chart i →ₐ[Plane] K :=
    QuadraticAlgebra.lift ⟨b,by
      change b * b = g (rad i) * 1 + g 0 * b
      rw [map_zero,zero_mul,add_zero,mul_one,← sq,he]⟩
  refine ⟨φ.toRingHom, ?_, ?_, ?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx'
    by_contra hh
    have he' : φ (algebraMap Plane (Chart i) (QuadraticAlgebra.norm x)) = 0 := by
      rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, show φ x = 0 from hx',zero_mul]
    rw [φ.commutes] at he'
    apply norm_ne_zero (not_square (a := rad i) (by unfold rad; split <;> simp)) hh
    exact new_inj hf i (he'.trans g.map_zero.symm)
  · intro r
    exact (φ.commutes _).trans (sc _ _ _ _)
  · exact (φ.commutes _).trans (su _ _ _)
  · exact (φ.commutes _).trans (sv _ _ _)
  · change φ QuadraticAlgebra.omega = b
    simp [φ]
    change g 0 * 1 + g 1 * b = b
    simp

/-- The ten sections of 2H+B in the frame with a = 1, where y = b/a
and the second plane coordinate is xy. The first four give our cover.
The last two come from w times a² and b². -/
private def cols {S : Type} [CommRing S] (z x y w : S) : Fin 10 → S :=
  ![z^2,z^2*y,x^2,x^2*y^3,x*z,x*z*y^2,x^2*y,x^2*y^2,w,w*y^2]

private def idx (i : Fin 4) : Fin 10 := i.castLE (by decide)
private def flipCol : Fin 10 → Fin 10 := ![1,0,3,2,5,4,7,6,9,8]
private def lc {S : Type} [CommRing S] (i : Fin 4) (a b c : S) (j : Fin 10) : S :=
  cols (if i ∈ inner then 1 else a) (if i ∈ inner then a else 1) b c
    (if dir i = 2 then j else flipCol j)

private def ds (x y w : K) := cols 1 x y w

private lemma den {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (w : K) (i : Fin 4) :
    ds x y w (idx i) ≠ 0 := by
  fin_cases i <;> simp [ds,cols,idx,Fin.castLE,hx,hy]

private lemma map_lc {S : Type} [CommRing S] (f : S →+* K) (i : Fin 4) (a b c : S) (j : Fin 10) :
    f (lc i a b c j) = lc i (f a) (f b) (f c) j := by
  unfold lc
  generalize (if dir i = 2 then j else flipCol j) = k
  fin_cases k <;> simp [cols,apply_ite f]

set_option maxHeartbeats 800000 in
private lemma formulas {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (w : K) (i : Fin 4) (j : Fin 10) :
    lc i (xu x y i) (yv y i) (zw x y w i) j = ds x y w j / ds x y w (idx i) := by
  apply (eq_div_iff (den hx hy w i)).mpr
  fin_cases i <;> fin_cases j <;>
    simp [ds,cols,idx,Fin.castLE,lc,inner,dir,flipCol,xu,yv,zw,hy] <;> field_simp

private lemma gens (x y w : K) (i : Fin 4) :
    (∃ j, lc i x y w j = x) ∧ (∃ j, lc i x y w j = y) ∧ (∃ j, lc i x y w j = w) := by
  fin_cases i
  · exact ⟨⟨4, by simp [lc,cols,dir,inner]⟩,⟨1, by simp [lc,cols,dir,inner]⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨5, by simp [lc,cols,dir,inner,flipCol]⟩,⟨0, by simp [lc,cols,dir,inner,flipCol]⟩,⟨9,rfl⟩⟩
  · exact ⟨⟨4, by simp [lc,cols,dir,inner]⟩,⟨6, by simp [lc,cols,dir,inner]⟩,⟨8,rfl⟩⟩
  · exact ⟨⟨5, by simp [lc,cols,dir,inner,flipCol]⟩,⟨7, by simp [lc,cols,dir,inner,flipCol]⟩,⟨9,rfl⟩⟩

private def ph (x y : K) : Fin 4 → K := ![1,1,x,x*y]
private def di (y : K) (i : Fin 4) := if dir i = 2 then 1 else y

private lemma ph_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (i : Fin 4) : ph x y i ≠ 0 := by
  fin_cases i <;> simp [ph,hx,hy]
private lemma di_ne {y : K} (hy : y ≠ 0) (i : Fin 4) : di y i ≠ 0 := by
  unfold di; split <;> simp [hy]

private lemma ph_di (x y w : K) (i : Fin 4) :
    ds x y w (idx i) = ph x y i ^ 2 * di y i := by
  fin_cases i <;> simp [ph,di,dir,ds,idx,Fin.castLE,cols]
  ring

private lemma di_eval {y : K} (hy : y ≠ 0) (i k : Fin 4) :
    (if dir i = dir k then 1 else yv y i) = di y k / di y i := by
  fin_cases i <;> fin_cases k <;> simp [dir,di,yv,hy]

private lemma ph_eval {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (i k : Fin 4) :
    (if k ∈ inner then (if i ∈ inner then 1 else xu x y i)
     else (if i ∈ inner then xu x y i else 1) * (di y k / di y i)) = ph x y k / ph x y i := by
  fin_cases i <;> fin_cases k <;> simp [dir,inner,ph,di,xu,hx,hy]
  field_simp

private lemma w_eval (x y w : K) (i : Fin 4) (hi : i ∈ inner) :
    zw x y w i = w * di y i := by
  fin_cases i <;> simp_all [zw,inner,di,dir]

end Surface

private lemma match_ranges {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
    (f : A →+* K) (g : B →+* K) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a, f a ∈ g.range) (k : ∀ b, g b ∈ f.range) :
    ∃ e : A ≃+* B, ∀ b, f (e.symm b) = g b := by
  choose p hp using (show ∀ a, ∃ b, g b = f a from h)
  choose q hq using (show ∀ b, ∃ a, f a = g b from k)
  let e : A ≃+* B :=
    { toFun := p
      invFun := q
      left_inv := fun a => hf (by rw [hq,hp])
      right_inv := fun b => hg (by rw [hp,hq])
      map_mul' := fun a b => hg (by rw [hp,map_mul,map_mul,hp,hp])
      map_add' := fun a b => hg (by rw [hp,map_add,map_add,hp,hp]) }
  exact ⟨e,hq⟩

namespace Surface

private def constants (i : Fin 4) : ℂ →+* Chart i :=
  (algebraMap Plane (Chart i)).comp cst

private def BaseOK {X : Scheme.{0}} (p : X ⟶ Ground) {V : Fin 4 → X.Opens}
    (C : Charts V) : Prop :=
  ∀ i, (V i).ι ≫ p = (V i).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom ((C i).symm.toRingHom.comp (constants i)))

variable {K : Type} [Field K] [Algebra ℂ K] {f : Plane →+* K} {w₀ : K}

private lemma identify (hf : Function.Injective f) (hb : ∀ r, f (cst r) = algebraMap ℂ K r)
    (hw : w₀^2 = f u ^ 2 * (1 + f u ^ 2 * f v))
    (D : Cone.Model ℂ (ds (f u) (f v) w₀) idx) (i : Fin 4) :
    ∃ e : Γ(D.X, D.U i) ≃+* Chart i,
      (∀ r, D.value i (e.symm (constants i r)) = algebraMap ℂ K r) ∧
      D.value i (e.symm (algebraMap Plane (Chart i) u)) = xu (f u) (f v) i ∧
      D.value i (e.symm (algebraMap Plane (Chart i) v)) = yv (f v) i ∧
      D.value i (e.symm QuadraticAlgebra.omega) = zw (f u) (f v) w₀ i := by
  have hx : f u ≠ 0 := fun h => Polynomial.X_ne_zero (hf (h.trans f.map_zero.symm))
  have hy : f v ≠ 0 := fun h => (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero)
    (hf (h.trans f.map_zero.symm))
  obtain ⟨g,hg,hc,h1,h2,h3⟩ := map_chart hf hw i
  have hc' (r) : g (algebraMap Plane (Chart i) (cst r)) = algebraMap ℂ K r :=
    (hc r).trans (hb r)
  have h (a) : D.value i a ∈ g.range := by
    apply D.gen i
    · exact fun r => ⟨_,hc' r⟩
    · intro j
      refine ⟨lc i (algebraMap Plane (Chart i) u) (algebraMap Plane (Chart i) v)
        QuadraticAlgebra.omega j, ?_⟩
      rw [map_lc,h1,h2,h3, formulas hx hy]
  have k (b) : g b ∈ (D.value i).range := by
    have hcol (j) : lc i (xu (f u) (f v) i) (yv (f v) i) (zw (f u) (f v) w₀ i) j ∈
        (D.value i).range := by
      rw [formulas hx hy]
      exact D.coord i j
    obtain ⟨⟨a,ha⟩,⟨c,hc⟩,⟨e,he⟩⟩ := gens (xu (f u) (f v) i) (yv (f v) i)
      (zw (f u) (f v) w₀ i) i
    apply chart_mem _ g
    · obtain ⟨t,_,ht⟩ := D.base i
      exact fun r => ⟨t r,(ht r).trans (hc' r).symm⟩
    · rw [h1,← ha]; exact hcol a
    · rw [h2,← hc]; exact hcol c
    · rw [h3,← he]; exact hcol e
  obtain ⟨e,he⟩ := match_ranges _ _ (D.inj i) hg h k
  exact ⟨e,fun r => (he _).trans (hc' r),(he _).trans h1,(he _).trans h2,(he _).trans h3⟩

private lemma frames {d : Fin 10 → K} (D : Cone.Model ℂ d idx) (c : Fin 4 → Family D.U)
    (b : Fin 4 → K) (hn : ∀ i, b i ≠ 0)
    (h : ∀ i j, D.value i (c j i) = b j / b i) : Ratios c := by
  intro i j k
  obtain ⟨t,ht,h1,h2⟩ := D.eq i j
  apply ht
  rw [map_mul,h1,h1,h2,h,h,h]
  field_simp [hn]

private lemma glued (hf : Function.Injective f) (hb : ∀ r, f (cst r) = algebraMap ℂ K r)
    (hw : w₀^2 = f u ^ 2 * (1 + f u ^ 2 * f v))
    (D : Cone.Model ℂ (ds (f u) (f v) w₀) idx) :
    ∃ C : Charts D.U, Glued C ∧ BaseOK D.p C := by
  choose C hc hu hv hw' using identify hf hb hw D
  have hx : f u ≠ 0 := fun h => Polynomial.X_ne_zero (hf (h.trans f.map_zero.symm))
  have hy : f v ≠ 0 := fun h => (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero)
    (hf (h.trans f.map_zero.symm))
  have hd (i j) : D.value i (direction C j i) = di (f v) j / di (f v) i := by
    unfold direction coord
    rw [apply_ite (D.value i), map_one,hv,di_eval hy]
  have hp (i j) : D.value i (plane C j i) = ph (f u) (f v) j / ph (f u) (f v) i := by
    unfold plane exc coord
    rw [apply_ite (D.value i), map_mul, hd, apply_ite (D.value i),
      apply_ite (D.value i), map_one,hu, ph_eval hx hy]
  refine ⟨C,⟨D.cover,frames D _ _ (ph_ne hx hy) hp,frames D _ _ (di_ne hy) hd,?_,?_⟩,?_⟩
  · intro i j
    have he : D.X.basicOpen (plane C j i ^ 2 * direction C j i) = D.U i ⊓ D.U j := by
      apply D.overlap i j
      rw [map_mul,map_pow,hp,hd,ph_di,ph_di,div_pow,div_mul_div_comm]
    rw [Scheme.basicOpen_mul,Scheme.basicOpen_pow _ _ (by decide),← Scheme.basicOpen_mul] at he
    exact he.le.trans inf_le_right
  · intro i hi j hj
    obtain ⟨t,ht,h1,h2⟩ := D.eq i j
    apply ht
    unfold w
    rw [map_mul,h1,h1,h2,hd,hw',hw',w_eval _ _ _ i hi,w_eval _ _ _ j hj]
    have := di_ne hy i
    field_simp
  · intro i
    obtain ⟨t,ht,hval⟩ := D.base i
    rw [ht]
    congr 2
    ext r
    exact D.inj i ((hval r).trans (hc i r).symm)

end Surface

namespace Surface

variable {K : Type} [Field K] [Algebra ℂ K]

private lemma covered {x y w : K} (hw : w^2 = x ^ 2 * (1 + x ^ 2 * y))
    (P : Ideal (Cone.B ℂ (ds x y w))) (hp : P.IsPrime)
    (h : ∀ i, Cone.z ℂ (ds x y w) (idx i) ∈ P) :
    ∀ j, Cone.z ℂ (ds x y w) j ∈ P := by
  let d := ds x y w
  let Z := Cone.z ℂ d
  have step (a b c : Fin 10) (he : d a * d a = d b * d c) (hb : Z b ∈ P) : Z a ∈ P := by
    have H : Z a * Z a = Z b * Z c := by
      apply Subtype.ext
      change Polynomial.monomial 1 (d a) * Polynomial.monomial 1 (d a) =
        Polynomial.monomial 1 (d b) * Polynomial.monomial 1 (d c)
      rw [Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,he]
    exact or_self_iff.mp (hp.mem_or_mem (H.symm ▸ P.mul_mem_right (Z c) hb))
  have step' (a b c e : Fin 10) (he : d a * d a = d b * d c + d b * d e)
      (hb : Z b ∈ P) : Z a ∈ P := by
    have H : Z a * Z a = Z b * Z c + Z b * Z e := by
      apply Subtype.ext
      change Polynomial.monomial 1 (d a) * Polynomial.monomial 1 (d a) =
        Polynomial.monomial 1 (d b) * Polynomial.monomial 1 (d c) +
        Polynomial.monomial 1 (d b) * Polynomial.monomial 1 (d e)
      rw [Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,
        Polynomial.monomial_mul_monomial,he,map_add]
    exact or_self_iff.mp (hp.mem_or_mem (H.symm ▸
      P.add_mem (P.mul_mem_right (Z c) hb) (P.mul_mem_right (Z e) hb)))
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact step 4 0 2 (by simp [d,ds,cols,pow_two]) (h 0)
  · exact step 5 1 3 (by simp [d,ds,cols]; ring) (h 1)
  · exact step 6 2 7 (by simp [d,ds,cols]; ring) (h 2)
  · exact step 7 3 6 (by simp [d,ds,cols]; ring) (h 3)
  · exact step' 8 2 0 6 (by simp [d,ds,cols,← sq,hw]; ring) (h 2)
  · exact step' 9 3 1 7 (by simp [d,ds,cols,← sq,mul_pow,hw]; ring) (h 3)

private lemma exists_surface :
    ∃ (X : Scheme.{0}) (p : X ⟶ Ground) (V : Fin 4 → X.Opens) (C : Charts V),
      IsProper p ∧ Glued C ∧ BaseOK p C := by
  have : IsDomain Node := quad_domain (not_square (Or.inl rfl))
  let F := FractionRing Node
  let φ := algebraMap Node F
  let f := φ.comp (algebraMap Plane Node)
  have hf : Function.Injective f := (IsFractionRing.injective Node F).comp
    QuadraticAlgebra.algebraMap_injective
  have hx : f u ≠ 0 := fun h => Polynomial.X_ne_zero (hf (h.trans f.map_zero.symm))
  have hy : f v ≠ 0 := fun h => (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero)
    (hf (h.trans f.map_zero.symm))
  let w₀ := φ branch
  have hw : w₀ ^ 2 = f u ^ 2 * (1 + f u ^ 2 * f v) := by
    have e : w₀ ^ 2 = f innerRad := by
      unfold w₀ branch
      rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
        map_zero,zero_mul,add_zero]
      rfl
    refine e.trans ?_
    change f (u ^ 2 * (1 + u ^ 2 * v)) = _
    rw [map_mul,map_pow,map_add,map_one,map_mul,map_pow]
  let : Algebra ℂ F := (f.comp cst).toAlgebra
  have : FaithfulSMul ℂ F := (faithfulSMul_iff_algebraMap_injective ℂ F).mpr
    (f.comp cst).injective
  let D := Cone.build idx (den hx hy w₀) (covered hw)
  obtain ⟨C,h,hb⟩ := glued hf (fun _ => rfl) hw D
  exact ⟨D.X,D.p,D.U,C,D.proper,h,hb⟩

end Surface


namespace Crossing
open IsLocalRing

variable {S : Type} [CommRing S] [IsLocalRing S]

private def Supplement (J : Ideal S) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (y : Fin m → S), ((m+k : ℕ) : WithBot ℕ∞) = ringKrullDim S ∧
    J ⊔ Ideal.span (Set.range y) = maximalIdeal S

private lemma start {S : Type} [CommRing S] [IsRegularLocalRing S] : Supplement (⊥ : Ideal S) 0 := by
  obtain ⟨m,y,h,e⟩ := generators S
  exact ⟨m,y,h,by simp [e]⟩

/-- If x is independent of the parameters already in J modulo the square
of the maximal ideal, some coefficient of a remaining generator is a unit.
Replace that generator by x without changing the number of parameters. -/
private lemma exchange {J : Ideal S} {k : ℕ} (h : Supplement J k)
    {x : S} (hx : x ∈ maximalIdeal S) (hn : x ∉ J ⊔ maximalIdeal S ^ 2) :
    Supplement (Ideal.span {x} ⊔ J) (k+1) := by
  obtain ⟨m,y,hd,hy⟩ := h
  have hy' (i) : y i ∈ maximalIdeal S :=
    hy ▸ (show y i ∈ J ⊔ Ideal.span (Set.range y) from
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp (hy.symm ▸ hx : x ∈ J ⊔ Ideal.span (Set.range y))
  obtain ⟨t,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
  obtain ⟨i,hi⟩ : ∃ i, IsUnit (t i) := by
    by_contra! h
    apply hn
    rw [← e]
    exact Submodule.add_mem_sup hb (by
      rw [sq]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (h j) (hy' j))
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let z := y ∘ i.succAbove
    let L := Ideal.span {x} ⊔ J ⊔ Ideal.span (Set.range z)
    have hJ : J ≤ L := le_sup_right.trans le_sup_left
    have hz (j) : z j ∈ L := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self j))
    have hxi : x ∈ L := Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl))
    have hi' : y i ∈ L := by
      rw [Fin.sum_univ_succAbove _ i] at e
      apply (L.unit_mul_mem_iff_mem hi).mp
      have hs : ∑ j, t (i.succAbove j) * z j ∈ L :=
        Ideal.sum_mem _ fun j _ => L.mul_mem_left _ (hz j)
      have hsum : b + (t i * y i + ∑ j, t (i.succAbove j) * z j) ∈ L := e.symm ▸ hxi
      exact (L.add_mem_iff_left hs).mp ((L.add_mem_iff_right (hJ hb)).mp hsum)
    refine ⟨n,z,by rwa [show n + (k + 1) = n.succ + k by omega],le_antisymm ?_ ?_⟩
    · refine sup_le (sup_le ((maximalIdeal S).span_singleton_le_iff_mem.mpr hx)
        (le_sup_left.trans hy.le)) (Ideal.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      exact hy' _
    · rw [← hy]
      refine sup_le hJ (Ideal.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      by_cases he : j = i
      · exact he.symm ▸ hi'
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
        exact hz k

variable {R : Type} [CommRing R] [Algebra R S] (P : Ideal R) [P.IsPrime]
    [IsLocalization.AtPrime S P]

private def LinearAt (J : Ideal R) (x : R) : Prop :=
  ∀ r ∉ P, r * x ∉ J ⊔ P ^ 2

private lemma step {J : Ideal R} {k : ℕ} (h : Supplement (J.map (algebraMap R S)) k)
    {x : R} (hx : x ∈ P) (hn : LinearAt P J x) :
    Supplement ((Ideal.span {x} ⊔ J).map (algebraMap R S)) (k+1) := by
  have hm : P.map (algebraMap R S) = maximalIdeal S := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal S P, IsLocalization.map_under P.primeCompl]
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  apply exchange h
  · rw [← hm]
    exact Ideal.mem_map_of_mem _ hx
  · rw [← hm, ← Ideal.map_pow, ← Ideal.map_sup,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
    exact fun ⟨r,hr,he⟩ => hn r hr he
private def Good (S : Type) [CommRing S] [IsLocalRing S] [Algebra R S] (x : R) : Prop :=
  ∃ (n : ℕ) (v : Fin n → R) (e : Fin n → ℕ),
    (n : WithBot ℕ∞) = ringKrullDim S ∧
    Ideal.span (Set.range (algebraMap R S ∘ v)) = maximalIdeal S ∧
    ∃ b ∉ P, x = b * ∏ j, v j ^ e j

include P in
private lemma pack {k : ℕ} (v : Fin k → R) (e : Fin k → ℕ)
    (h : Supplement ((Ideal.span (Set.range v)).map (algebraMap R S)) k)
    {x b₀ : R} (hb₀ : b₀ ∉ P) (he : x = b₀ * ∏ j, v j ^ e j) :
    Good P S x := by
  obtain ⟨m,y,hm,hy⟩ := h
  rw [Ideal.map_span,← Set.range_comp] at hy
  obtain ⟨z,hz⟩ := numerators P y
  let b : Fin (k + m) ≃ Fin k ⊕ Fin m := finSumFinEquiv.symm
  let f : Fin (k+m) → R := Sum.elim v z ∘ b
  let p : Fin (k+m) → ℕ := Sum.elim e (fun _ => 0) ∘ b
  refine ⟨k+m,f,p,?_,?_,?_⟩
  · rwa [Nat.add_comm]
  · have he : Set.range (algebraMap R S ∘ f) =
        Set.range (algebraMap R S ∘ v) ∪ Set.range (algebraMap R S ∘ z) := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        unfold f
        simp only [Function.comp_apply]
        cases b i with
        | inl j => exact Or.inl ⟨j,rfl⟩
        | inr j => exact Or.inr ⟨j,rfl⟩
      · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
        · exact ⟨b.symm (.inl i), by simp [f]⟩
        · exact ⟨b.symm (.inr j), by simp [f]⟩
    rw [he, Ideal.span_union, hz, hy]
  · refine ⟨b₀,hb₀,he.trans (congrArg (b₀ * ·) ?_)⟩
    let g : Fin k ⊕ Fin m → R := fun i => Sum.elim v z i ^ Sum.elim e (fun _ => 0) i
    change _ = ∏ j, g (b j)
    rw [Equiv.prod_comp b g, Fintype.prod_sum_type]
    simp [g]

open scoped Classical in
private def Transverse (a b : R) : Prop :=
  ∀ (Q : Ideal R), Q.IsPrime →
    (a ∈ Q → LinearAt Q ⊥ a) ∧
    (b ∈ Q → LinearAt Q (if a ∈ Q then Ideal.span {a} else ⊥) b)

omit [IsLocalRing S] in
include P in
private lemma regular [IsRegularRing R] : IsRegularLocalRing S := by
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S).toRingEquiv

private lemma two [IsRegularRing R] {a b : R} (h : Transverse a b) :
    Good P S (a^2*b) := by
  have hs : IsRegularLocalRing S := regular (S := S) P
  have h₀ : Supplement ((⊥ : Ideal R).map (algebraMap R S)) 0 := by
    rw [Ideal.map_bot]; exact start
  obtain ⟨h₁,h₂⟩ := h P inferInstance
  by_cases ha : a ∈ P
  · have hu := step P h₀ ha (h₁ ha)
    rw [sup_bot_eq] at hu
    rw [if_pos ha] at h₂
    by_cases hb : b ∈ P
    · have hF := step P hu hb (h₂ hb)
      apply pack P ![b,a] ![1,2] _ (show (1 : R) ∉ P from Ideal.IsPrime.one_notMem inferInstance)
      · simp [Fin.prod_univ_succ,mul_comm]
      · simpa [Fin.range_cons, Ideal.span_insert,sup_comm] using hF
    · apply pack P ![a] ![2] _ hb
      · simp [mul_comm]
      · simpa [Fin.range_cons] using hu
  · rw [if_neg ha] at h₂
    by_cases hb : b ∈ P
    · have hF := step P h₀ hb (h₂ hb)
      apply pack P ![b] ![1] _ (show a^2 ∉ P from fun h =>
        ha ((inferInstance : P.IsPrime).mem_of_pow_mem 2 h))
      · simp
      · simpa [Fin.range_cons] using hF
    · have hn : a^2*b ∉ P := fun he => ((inferInstance : P.IsPrime).mem_or_mem he).elim
        (fun h => ha ((inferInstance : P.IsPrime).mem_of_pow_mem 2 h)) hb
      apply pack P (![] : Fin 0 → R) ![] _ hn
      · simp
      · simpa using h₀

private def At {T : Scheme.{0}} (J : T.IdealSheafData) (t : T) : Prop :=
  ∃ (W : T.affineOpens) (h : t ∈ W.1) (n : ℕ) (v : Fin n → Γ(T,W.1)) (e : Fin n → ℕ),
    (n : WithBot ℕ∞) = ringKrullDim (T.presheaf.stalk t) ∧
    Ideal.span (Set.range (fun j => T.presheaf.germ W.1 t h (v j))) =
      maximalIdeal (T.presheaf.stalk t) ∧
    J.ideal W = Ideal.span {∏ j, v j ^ e j}

private lemma at_of_two [IsRegularRing R] {T : Scheme.{0}} (J : T.IdealSheafData)
    {t : T} {U : T.Opens} (ht : t ∈ U) (hU : IsAffineOpen U)
    (e : R ≃+* Γ(T,U)) {a b : R} (h : Transverse a b)
    (hJ : J.ideal ⟨U,hU⟩ = Ideal.span {e (a^2*b)}) :
    At J t := by
  let y : U := ⟨t,ht⟩
  let S := T.presheaf.stalk t
  let Q := (hU.primeIdealOf y).asIdeal
  let P := Q.comap e.toRingHom
  let := T.presheaf.algebra_section_stalk y
  have hl : IsLocalization.AtPrime S Q := hU.isLocalization_stalk y
  let : Algebra R S := ((algebraMap Γ(T,U) S).comp e.toRingHom).toAlgebra
  have : IsLocalization.AtPrime S P := by
    refine IsLocalization.of_ringEquiv_left e (M₁ := Q.primeCompl) ?_ (fun _ => rfl)
    ext x
    obtain ⟨r,rfl⟩ := e.surjective x
    exact ⟨fun ⟨z,hz,he⟩ => e.injective he ▸ hz, fun hx => ⟨_,hx,rfl⟩⟩
  obtain ⟨n,v,p,hd,hv,r,hr,he⟩ := two (S := S) P h
  let W := T.basicOpen (e r)
  have hW : IsAffineOpen W := hU.basicOpen _
  have hw : t ∈ W := (T.mem_basicOpen _ t ht).mpr
    ((IsLocalization.AtPrime.isUnit_to_map_iff S P _).mpr hr)
  let j := (T.presheaf.map (homOfLE (show W ≤ U from T.basicOpen_le _)).op).hom
  refine ⟨⟨W,hW⟩,hw,n,fun i => j (e (v i)),p,hd,?_,?_⟩
  · have heq : (fun i => T.presheaf.germ W t hw (j (e (v i)))) =
        algebraMap R S ∘ v := by
      funext i
      exact T.presheaf.germ_res_apply (homOfLE (show W ≤ U from T.basicOpen_le _)) t hw _
    change Ideal.span (Set.range (fun i => T.presheaf.germ W t hw (j (e (v i))))) = _
    rw [heq]
    exact hv
  · have hu : IsUnit (j (e r)) := RingedSpace.isUnit_res_basicOpen T.toRingedSpace _
    rw [← J.map_ideal (U := ⟨W,hW⟩) (V := ⟨U,hU⟩) (T.basicOpen_le _),
      hJ,Ideal.map_span,Set.image_singleton,he]
    change Ideal.span {j (e (r * ∏ i, v i ^ p i))} = _
    simp only [map_mul,map_prod,map_pow,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr hu,Ideal.top_mul]

end Crossing


namespace Space
open Polynomial

private abbrev R := Polynomial Plane
private def U : R := C u
private def V : R := C v
private def W : R := Polynomial.X
private def cc : ℂ →+* R := C.comp Surface.cst

private def subst {S : Type} [CommRing S] (k : ℂ →+* S) (x y z : S) : R →+* S :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom k y) x) z

@[simp] private lemma subst_U {S : Type} [CommRing S] (k : ℂ →+* S) (x y z : S) :
    subst k x y z U = x := by simp [subst,U,u]
@[simp] private lemma subst_V {S : Type} [CommRing S] (k : ℂ →+* S) (x y z : S) :
    subst k x y z V = y := by simp [subst,V,v]
@[simp] private lemma subst_W {S : Type} [CommRing S] (k : ℂ →+* S) (x y z : S) :
    subst k x y z W = z := by simp [subst,W]
@[simp] private lemma subst_cc {S : Type} [CommRing S] (k : ℂ →+* S) (x y z : S) (r) :
    subst k x y z (cc r) = k r := by simp [subst,cc,Surface.cst]

private lemma ext {S : Type} [CommRing S] {f g : R →+* S}
    (k : ∀ r, f (cc r) = g (cc r)) (x : f U = g U) (y : f V = g V) (z : f W = g W) : f = g := by
  apply Polynomial.ringHom_ext
  · refine DFunLike.congr_fun (show f.comp C = g.comp C from ?_)
    apply Polynomial.ringHom_ext
    · refine DFunLike.congr_fun (show (f.comp C).comp C = (g.comp C).comp C from ?_)
      exact Polynomial.ringHom_ext k y
    · exact x
  · exact z

private def F : R := W^2 - (1 + U^2 * V)
private def G : R := 1 - W^2 * (1 + (U*W)^2 * V)
private def H : R := W^2 - (U^2 + V)
open TrivSqZeroExt

section Jets
variable {S : Type} [CommRing S] (e : R ≃+* S)

/-- Translate the three coordinates by ε times (a,b,c), with ε² = 0.
The coefficient of ε gives the directional derivative used below. -/
private def jet (a b c : S) : S →+* DualNumber S :=
  (subst (S := DualNumber S) ((inlHom S S).comp (e.toRingHom.comp cc))
    (e U,a) (e V,b) (e W,c)).comp e.symm.toRingHom

private lemma jet_apply (a b c : S) (x : R) :
    jet e a b c (e x) = subst (S := DualNumber S)
      ((inlHom S S).comp (e.toRingHom.comp cc)) (e U,a) (e V,b) (e W,c) x := by
  simp [jet]

private lemma jet_U (a b c : S) : jet e a b c (e U) = (e U,a) :=
  (jet_apply e a b c U).trans (subst_U (S := DualNumber S) _ _ _ _)
private lemma jet_V (a b c : S) : jet e a b c (e V) = (e V,b) :=
  (jet_apply e a b c V).trans (subst_V (S := DualNumber S) _ _ _ _)
private lemma jet_W (a b c : S) : jet e a b c (e W) = (e W,c) :=
  (jet_apply e a b c W).trans (subst_W (S := DualNumber S) _ _ _ _)
private lemma jet_cc (a b c : S) (r : ℂ) : jet e a b c (e (cc r)) = (e (cc r),0) :=
  (jet_apply e a b c (cc r)).trans (subst_cc (S := DualNumber S) _ _ _ _ r)

private lemma origin (a b c r : S) : (jet e a b c r).fst = r := by
  have h : (fstHom S S S).toRingHom.comp ((jet e a b c).comp e.toRingHom) = e.toRingHom := by
    apply ext
    · intro x
      exact congrArg fst (jet_cc e a b c x)
    · exact congrArg fst (jet_U e a b c)
    · exact congrArg fst (jet_V e a b c)
    · exact congrArg fst (jet_W e a b c)
  obtain ⟨r,rfl⟩ := e.surjective r
  exact DFunLike.congr_fun h r

private def D (a b c r : S) : S := (jet e a b c r).snd
private lemma D_U (a b c : S) : D e a b c (e U) = a := congrArg snd (jet_U e a b c)
private lemma D_V (a b c : S) : D e a b c (e V) = b := congrArg snd (jet_V e a b c)
private lemma D_W (a b c : S) : D e a b c (e W) = c := congrArg snd (jet_W e a b c)

private lemma prod_D (a b c x y : S) :
    D e a b c (x*y) = x * D e a b c y + D e a b c x * y := by
  simp only [D,map_mul,DualNumber.snd_mul,origin]

private lemma linear {P : Ideal S} (hP : P.IsPrime) {a b c x : S} (hx : x ∈ P)
    (hn : D e a b c x ∉ P) {J : Ideal S} (hJ : ∀ r ∈ J, D e a b c r ∈ P) :
    Crossing.LinearAt P J x := by
  intro r hr he
  rw [sq] at he
  obtain ⟨s,hs,t,ht,h⟩ := Submodule.mem_sup.mp he
  have ht' : D e a b c t ∈ P := by
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro y hy z hz
      rw [prod_D]
      exact P.add_mem (by rw [mul_comm y]; exact P.mul_mem_left _ hy) (P.mul_mem_left _ hz)
    · intro y z hy hz
      simpa only [D,map_add,snd_add] using P.add_mem hy hz
  have hsum : D e a b c (r*x) ∈ P := by
    rw [← h]
    simpa only [D,map_add,snd_add] using P.add_mem (hJ s hs) ht'
  rw [prod_D] at hsum
  have hm : r * D e a b c x ∈ P := by
    convert P.sub_mem hsum (P.mul_mem_left (D e a b c r) hx) using 1
    rw [add_sub_cancel_right]
  exact hn ((hP.mem_or_mem hm).resolve_left hr)

private lemma regular_U {P : Ideal S} (hP : P.IsPrime) (h : (e U) ∈ P) :
    Crossing.LinearAt P ⊥ (e U) := by
  apply linear e hP h (a := 1) (b := 0) (c := 0)
  · rw [D_U]
    exact hP.one_notMem
  · simp [D]

open scoped Classical in
private lemma regular_with {P : Ideal S} (hP : P.IsPrime) {x b c : S} (hx : x ∈ P)
    (hn : D e 0 b c x ∉ P) :
    Crossing.LinearAt P (if (e U) ∈ P then Ideal.span {(e U)} else ⊥) x := by
  apply linear e hP hx hn
  split
  · next h =>
    intro r hr
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [prod_D,D_U,zero_mul,add_zero]
    rw [mul_comm (e U)]; exact P.mul_mem_left _ h
  · simp [D]

private lemma D_one (a b c : S) : D e a b c 1 = 0 := by simp [D]
private lemma D_plus (a b c x y : S) : D e a b c (x+y) = D e a b c x + D e a b c y := by
  simp [D]
private lemma D_minus (a b c x y : S) : D e a b c (x-y) = D e a b c x - D e a b c y := by
  simp [D]

private lemma mapF : e F = e W ^ 2 - (1 + e U ^ 2 * e V) := by
  have all {A : Type} [CommRing A] (f : A ≃+* S) (x y z : A) :
      f (z^2 - (1 + x^2*y)) = f z ^ 2 - (1 + f x ^ 2 * f y) := by simp
  exact all e U V W

private lemma mapG : e G = 1 - e W ^ 2 * (1 + (e U * e W) ^ 2 * e V) := by
  have all {A : Type} [CommRing A] (f : A ≃+* S) (x y z : A) :
      f (1-z^2*(1+(x*z)^2*y)) = 1 - f z ^ 2 * (1 + (f x * f z) ^ 2 * f y) := by simp
  exact all e U V W

private lemma mapH : e H = e W ^ 2 - (e U ^ 2 + e V) := by
  have all {A : Type} [CommRing A] (f : A ≃+* S) (x y z : A) :
      f (z^2 - (x^2+y)) = f z ^ 2 - (f x ^ 2 + f y) := by simp
  exact all e U V W

private lemma testF : Crossing.Transverse (e U) (e F) := by
  intro P hP
  refine ⟨regular_U e hP,fun h => ?_⟩
  have h2 : (2 : S) ∉ P := by
    have ht := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map (e.toRingHom.comp cc)
    rw [map_ofNat] at ht
    exact fun h => hP.ne_top (P.eq_top_of_isUnit_mem h ht)
  by_cases hu : e U ∈ P
  · have hw : e W ∉ P := by
      intro hw
      apply hP.one_notMem
      rw [mapF] at h
      rw [sq,sq] at h
      convert P.sub_mem (P.sub_mem (P.mul_mem_left (e W) hw) h)
        (P.mul_mem_right (e V) (P.mul_mem_left (e U) hu)) using 1
      ring
    apply regular_with e hP h (b := 0) (c := 1)
    have he : D e 0 0 1 (e F) = 2 * e W := by
      simp only [mapF,sq,D_minus,D_plus,prod_D,D_one,D_U,D_V,D_W]
      ring
    rw [he]
    exact hP.mul_notMem h2 hw
  · apply regular_with e hP h (b := 1) (c := 0)
    have he : D e 0 1 0 (e F) = -(e U * e U) := by
      simp only [mapF,sq,D_minus,D_plus,prod_D,D_one,D_U,D_V,D_W]
      ring
    rw [he, neg_mem_iff]
    exact hP.mul_notMem hu hu

private lemma testG : Crossing.Transverse (e U) (e G) := by
  intro P hP
  refine ⟨regular_U e hP,fun h => ?_⟩
  have h2 : (2 : S) ∉ P := by
    have ht := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map (e.toRingHom.comp cc)
    rw [map_ofNat] at ht
    exact fun h => hP.ne_top (P.eq_top_of_isUnit_mem h ht)
  have hw : e W ∉ P := by
    intro hw
    apply hP.one_notMem
    rw [mapG,sq] at h
    have hd := P.mul_mem_right (1 + (e U * e W)^2 * e V) (P.mul_mem_left (e W) hw)
    simpa using P.add_mem h hd
  by_cases hu : e U ∈ P
  · apply regular_with e hP h (b := 0) (c := 1)
    have he : D e 0 0 1 (e G) = -(2 * e W) - e U * (4 * e U * e W^3 * e V) := by
      simp only [mapG,sq,D_minus,D_plus,prod_D,D_one,D_U,D_V,D_W]
      ring
    rw [he]
    intro hd
    have hc : -(2 * e W) ∈ P := by
      convert P.add_mem hd (P.mul_mem_right (4 * e U * e W^3 * e V) hu) using 1
      ring
    exact hP.mul_notMem h2 hw (neg_mem_iff.mp hc)
  · apply regular_with e hP h (b := 1) (c := 0)
    have he : D e 0 1 0 (e G) = -(e W^2 * (e U * e W)^2) := by
      simp only [mapG,sq,D_minus,D_plus,prod_D,D_one,D_U,D_V,D_W]
      ring
    rw [he,neg_mem_iff,sq,sq]
    exact hP.mul_notMem (hP.mul_notMem hw hw)
      (hP.mul_notMem (hP.mul_notMem hu hw) (hP.mul_notMem hu hw))

private lemma testH : Crossing.Transverse 1 (e H) := by
  intro P hP
  refine ⟨fun h => (hP.one_notMem h).elim,fun h => ?_⟩
  rw [if_neg hP.one_notMem]
  apply linear e hP h (a := 0) (b := 1) (c := 0)
  · have he : D e 0 1 0 (e H) = -1 := by
      simp only [mapH,sq,D_minus,D_plus,prod_D,D_U,D_V,D_W]
      ring
    rw [he,neg_mem_iff]
    exact hP.one_notMem
  · simp [D]
end Jets
end Space



namespace Space
open Polynomial

private def quad {A : Type} [CommRing A] (a : A) :
    A[X] →+* QuadraticAlgebra A a 0 :=
  eval₂RingHom (algebraMap A _) QuadraticAlgebra.omega

private lemma surj {A : Type} [CommRing A] (a : A) : Function.Surjective (quad a) := by
  rintro ⟨x,y⟩
  refine ⟨C x + C y * Polynomial.X,?_⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,← QuadraticAlgebra.C_mul_eq_smul,
    QuadraticAlgebra.C_eq_algebraMap]
  simp [quad]

private lemma qker {A : Type} [CommRing A] (a : A) :
    RingHom.ker (quad a) = Ideal.span {Polynomial.X ^ 2 - C a} := by
  let p := Polynomial.X ^ 2 - C a
  have hp : quad a p = 0 := by
    simp [quad,p,sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have h (y : A[X]) : ∃ x z q, y = C x + C z * Polynomial.X + p * q := by
    induction y using Polynomial.induction_on with
    | C r => exact ⟨r,0,0,by simp⟩
    | add r s hr hs =>
      obtain ⟨x,y,q,rfl⟩ := hr
      obtain ⟨z,w,t,rfl⟩ := hs
      exact ⟨x+z,y+w,q+t,by rw [map_add,map_add]; ring⟩
    | monomial n r hr =>
      obtain ⟨x,y,q,he⟩ := hr
      refine ⟨y*a,x,C y + q*Polynomial.X,?_⟩
      rw [pow_succ,← mul_assoc,he,map_mul]
      unfold p
      ring
  apply le_antisymm
  · intro y hy
    obtain ⟨x,z,q,rfl⟩ := h y
    rw [RingHom.mem_ker,map_add,map_mul,hp,zero_mul,add_zero] at hy
    have he : (⟨x,z⟩ : QuadraticAlgebra A a 0) = 0 := by
      rw [QuadraticAlgebra.mk_eq_add_smul_omega,← QuadraticAlgebra.C_mul_eq_smul,
        QuadraticAlgebra.C_eq_algebraMap]
      simpa [quad] using hy
    have hx : x = 0 := congrArg QuadraticAlgebra.re he
    have hz : z = 0 := congrArg QuadraticAlgebra.im he
    rw [hx,hz,map_zero,zero_mul,add_zero,zero_add]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact (RingHom.ker (quad a)).span_singleton_le_iff_mem.mpr hp

private lemma qprime {a : Plane} (ha : ∀ z, z ^ 2 ≠ a) :
    (Ideal.span {Polynomial.X ^ 2 - C a}).IsPrime := by
  have := quad_domain ha
  rw [← qker]
  exact RingHom.ker_isPrime _

private lemma fprime : (Ideal.span {F}).IsPrime := by
  have hn : ∀ z : Plane, z ^ 2 ≠ 1 + u ^ 2 * v := by
    intro z hz
    exact not_square (Or.inl rfl) (u * z) (by rw [mul_pow,hz]; rfl)
  have he : F = W^2 - C (1 + u^2*v) := by
    unfold F U V
    rw [map_add,map_one,map_mul,map_pow]
  rw [he]
  exact qprime hn

private lemma hprime : (Ideal.span {H}).IsPrime := by
  have he : H = W^2 - C outerRad := by
    unfold H U V outerRad
    rw [map_add,map_pow]
  rw [he]
  exact qprime (not_square (Or.inr rfl))

private lemma radical_aux {A : Type} [CommRing A] [IsDomain A] {x y : A}
    (hx : Prime x) (hy : (Ideal.span {y}).IsPrime) (hn : ¬ x ∣ y) :
    (Ideal.span {x*y}).IsRadical := by
  have h : Ideal.span {x*y} = Ideal.span {x} ⊓ Ideal.span {y} := by
    ext z
    rw [Ideal.mem_inf,Ideal.mem_span_singleton,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    constructor
    · exact fun h => ⟨(dvd_mul_right x y).trans h, (dvd_mul_left y x).trans h⟩
    · rintro ⟨h,a,rfl⟩
      simpa only [mul_comm x y] using mul_dvd_mul_left y ((hx.dvd_or_dvd h).resolve_left hn)
  rw [h]
  exact ((Ideal.span_singleton_prime hx.ne_zero).mpr hx).isRadical.inf hy.isRadical

private lemma radical : Ideal.IsRadical (R := R) (Ideal.span {U*F}) := by
  apply radical_aux (Polynomial.prime_C_iff.mpr Polynomial.prime_X) fprime
  intro h
  have hv := map_dvd (Polynomial.constantCoeff : R →+* Plane) h
  have ht := map_dvd (Polynomial.constantCoeff : Plane →+* Polynomial ℂ) hv
  simp [U,F,V,W,u,sq] at ht
end Space

-- Use the semiring structures inherited from the chart's commutative ring
-- throughout the construction of the blowup and its local resolutions.
local instance canonicalSemiring : Semiring Space.R :=
  (inferInstance : CommRing Space.R).toSemiring
local instance canonicalCS : CommSemiring Space.R :=
  (inferInstance : CommRing Space.R).toCommSemiring

namespace Space
open Polynomial

private lemma generate {S : Type} [CommRing S] (B : Subring S) (g : R →+* S)
    (hc : ∀ r, g (cc r) ∈ B) (hu : g U ∈ B) (hv : g V ∈ B)
    (hw : g W ∈ B) (p : R) : g p ∈ B :=
  Surface.poly_mem B g (Surface.plane_mem B (g.comp C) hc hu hv) hw p

private lemma u0 : U ≠ 0 := C_ne_zero.mpr X_ne_zero
private lemma w0 : W ≠ 0 := X_ne_zero

private def d : Fin 2 → R := ![U,W]
private def opp (i : Fin 2) := (1 : Fin 2) - i
private lemma dne (i) : d i ≠ 0 := by fin_cases i; exact u0; exact w0
private def blow (i : Fin 2) : R →+* R :=
  subst cc (if i = 0 then U else U*W) V (if i = 0 then U*W else U)

private lemma blow_d (i : Fin 2) : blow i (d i) = U := by
  fin_cases i <;> simp [blow,d]
private lemma blow_other (i : Fin 2) : blow i (d (opp i)) = U*W := by
  fin_cases i <;> simp [blow,d,opp]
private lemma blow_v (i) : blow i V = V := by simp [blow]
private lemma blow_c (i r) : blow i (cc r) = cc r := by simp [blow]

variable {K : Type} [Field K] {f : R →+* K}
private def incl (f : R →+* K) (i : Fin 2) : R →+* K :=
  subst (f.comp cc) (f (d i)) (f V) (f (d (opp i)) / f (d i))

private lemma incl_ne (hf : Function.Injective f) (i) : f (d i) ≠ 0 :=
  fun h => dne i (hf (h.trans f.map_zero.symm))

private lemma incl_comp (hf : Function.Injective f) (i) : (incl f i).comp (blow i) = f := by
  have hu : f U ≠ 0 := incl_ne hf 0
  have hw : f W ≠ 0 := incl_ne hf 1
  apply ext
  · simp [blow,incl]
  · fin_cases i <;> simp [blow,incl,d,opp]
    field_simp
  · simp [blow,incl]
  · fin_cases i <;> simp [blow,incl,d,opp]
    field_simp

private lemma incl_inj (hf : Function.Injective f) (i) : Function.Injective (incl f i) := by
  let g := f.comp (blow i)
  apply Surface.reversible (R := R) (g := g) (t := incl f i) hf
  apply generate (Surface.pairs (R := R) f g) ((incl f i).prod f)
  · intro r
    exact ⟨cc r,1,by simp [incl,g,blow_c]⟩
  · exact ⟨d i,1,by simp [incl,g,blow_d]⟩
  · exact ⟨V,1,by simp [incl,g,blow_v]⟩
  · refine ⟨d (opp i),d i,incl_ne hf i,?_,?_,?_⟩
    · rw [show g (d i) = f U by simp [g,blow_d]]
      exact incl_ne hf 0
    · simp [incl,div_mul_cancel₀ _ (incl_ne hf i)]
    · simp [g,blow_d,blow_other,mul_comm]

private lemma identify [Algebra R K] (hf : Function.Injective f) (hb : ∀ r, algebraMap R K r = f r)
    (D : Cone.Model R (f ∘ d) id) (i : Fin 2) :
    ∃ e : R ≃+* Γ(D.X,D.U i), ∀ r, D.value i (e r) = incl f i r := by
  let g := incl f i
  obtain ⟨t,_,ht⟩ := D.base i
  have ht' (r) : f r ∈ (D.value i).range := ⟨t r,(ht r).trans (hb r)⟩
  have h (r) : g r ∈ (D.value i).range := by
    apply generate _ g
    · intro r; simpa [g,incl] using ht' (cc r)
    · simpa [g,incl] using ht' (d i)
    · simpa [g,incl] using ht' V
    · simpa [g,incl] using D.coord i (opp i)
  have k (x) : D.value i x ∈ RingHom.range (R := R) (S := K) g := by
    apply D.gen i
    · exact fun r => ⟨blow i r,(DFunLike.congr_fun (incl_comp hf i) r).trans (hb r).symm⟩
    · intro j
      by_cases he : j = i
      · subst j
        simp [incl_ne hf]
      · have e : j = opp i := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
        exact ⟨W,by simp [g,incl,e]⟩
  obtain ⟨e,he⟩ := match_ranges (B := R) (D.value i) g (D.inj i) (incl_inj hf i) k h
  exact ⟨e.symm,he⟩

private abbrev Y := Spec (CommRingCat.of R)

private structure Data where
  T : Scheme.{0}
  π : T ⟶ Y
  proper : IsProper π
  A : Fin 2 → T.Opens
  cover : Cover A
  e : ∀ i, R ≃+* Γ(T,A i)
  chart : ∀ i, (A i).ι ≫ π =
    (A i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((e i).toRingHom.comp (blow i)))
  meet : ∀ i, T.basicOpen (e i W) = A 0 ⊓ A 1
  co : let L := fun x => res (inf_le_left : A 0 ⊓ A 1 ≤ A 0) (e 0 x)
       let M := fun x => res (inf_le_right : A 0 ⊓ A 1 ≤ A 1) (e 1 x)
       L W * M W = 1 ∧ L V = M V ∧ L U * L W = M U

private def build [Algebra R K] (hf : Function.Injective f) (hb : ∀ r, algebraMap R K r = f r)
    (D : Cone.Model R (f ∘ d) id) : Data := by
  choose e he using identify hf hb D
  refine ⟨D.X,D.p,D.proper,D.U,D.cover,e,?_,?_,?_⟩
  · intro i
    obtain ⟨t,ht,he'⟩ := D.base i
    rw [ht]
    congr 2
    ext : 1
    apply RingHom.ext
    intro r
    apply D.inj i
    change D.value i (t r) = D.value i (e i (blow i r))
    rw [he,he',hb]
    exact (DFunLike.congr_fun (incl_comp hf i) r).symm
  · intro i
    have h := D.overlap i (opp i) (e i W) (by rw [he]; simp [incl])
    rw [h]
    fin_cases i
    · rfl
    · exact inf_comm _ _
  · obtain ⟨v,hv,h0,h1⟩ := D.eq 0 1
    have hu : f U ≠ 0 := incl_ne hf 0
    have hw : f W ≠ 0 := incl_ne hf 1
    refine ⟨hv ?_,hv ?_,hv ?_⟩ <;> simp only [map_mul,map_one,h0,h1,he] <;>
      simp [incl,d,opp] <;> field_simp

private lemma exists_blowup : Nonempty Data := by
  obtain ⟨K,_,_,f,hf,hb,⟨D⟩⟩ := Cone.affineModel (A := R) d dne
  exact ⟨build hf hb D⟩

end Space

namespace Pull
open Scheme.IdealSheafData

private lemma top {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (p : X ⟶ Y) (I : Y.IdealSheafData) :
    (I.comap p).ideal ⟨⊤,isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤,isAffineOpen_top Y⟩).map p.appTop.hom := by
  apply eq_of_forall_ge_iff
  intro L
  obtain ⟨J,hJ⟩ := (equivOfIsAffine (X := X)).surjective L
  rw [← hJ, Ideal.map_le_iff_le_comap]
  refine Iff.trans (show _ ↔ I.comap p ≤ J from ⟨le_of_isAffine,fun h => h _⟩) ?_
  rw [← le_map_iff_comap_le]
  exact ⟨fun h => by simpa only [ideal_map_of_isAffineHom] using! h ⟨⊤,isAffineOpen_top Y⟩,
    fun h => le_of_isAffine (by rw [ideal_map_of_isAffineHom]; exact h)⟩

private lemma opened {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (J : X.IdealSheafData) :
    J.ideal ⟨U,hU⟩ =
    ((J.comap U.ι).ideal ⟨⊤,@isAffineOpen_top U.toScheme hU⟩).map U.topIso.hom.hom := by
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  exact (J.map_ideal (U := ⟨U,hU⟩) (V := ⟨U.ι ''ᵁ ⊤,by rw [U.ι_image_top]; exact hU⟩)
    U.ι_image_top.ge).symm

private lemma chartTop {R : CommRingCat} {X : Scheme.{0}} (U : X.Opens) (t : R ⟶ Γ(X,U)) :
    (U.toSpecΓ ≫ Spec.map t).appTop ≫ U.topIso.hom = (Scheme.ΓSpecIso R).hom ≫ t := by
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id,Scheme.ΓSpecIso_naturality]

private lemma chart {R : CommRingCat} {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : X ⟶ Spec R) (t : R ⟶ Γ(X,U)) (h : U.ι ≫ p = U.toSpecΓ ≫ Spec.map t)
    (J : (Spec R).IdealSheafData) :
    (J.comap p).ideal ⟨U,hU⟩ = (J.ideal ⟨⊤,isAffineOpen_top _⟩).map
      ((Scheme.ΓSpecIso R).hom ≫ t).hom := by
  have : IsAffine U.toScheme := hU
  rw [opened hU, ← comap_comp, h,top,Ideal.map_map,← CommRingCat.hom_comp,chartTop]

private lemma cut {R : CommRingCat} {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (t : R ⟶ Γ(X,U)) (hs : Function.Surjective t) {b : R}
    (hker : RingHom.ker t.hom = Ideal.span {b}) :
    let j := U.toSpecΓ ≫ Spec.map t
    IsClosedImmersion j ∧
    j.ker.ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso R).inv b} := by
  have : IsIso U.toSpecΓ := hU.isoSpec.isIso_hom
  have := IsClosedImmersion.spec_of_surjective t hs
  refine ⟨inferInstance,?_⟩
  rw [Scheme.Hom.ker_apply]
  let j := U.toSpecΓ ≫ Spec.map t
  ext x
  change j.appTop x = 0 ↔ _
  have eq := ConcreteCategory.congr_hom (chartTop U t) x
  change U.topIso.hom (j.appTop x) = t ((Scheme.ΓSpecIso R).hom x) at eq
  rw [← U.topIso.commRingCatIsoToRingEquiv.injective.eq_iff, map_zero]
  change U.topIso.hom (j.appTop x) = 0 ↔ _
  rw [eq]
  change (Scheme.ΓSpecIso R).hom x ∈ RingHom.ker t.hom ↔ _
  rw [hker,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · intro h
    have he := map_dvd (Scheme.ΓSpecIso R).inv.hom h
    change (Scheme.ΓSpecIso R).inv b ∣ (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom x) at he
    rwa [Iso.hom_inv_id_apply] at he
  · intro h
    have he := map_dvd (Scheme.ΓSpecIso R).hom.hom h
    change (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv b) ∣ (Scheme.ΓSpecIso R).hom x at he
    rwa [Iso.inv_hom_id_apply] at he

private lemma outside {R : CommRingCat} {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (t : R ⟶ Γ(X,U)) (hs : Function.Surjective t) {b : R}
    (hker : RingHom.ker t.hom = Ideal.span {b}) :
    (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) = (Set.range (U.toSpecΓ ≫ Spec.map t))ᶜ := by
  have : IsIso U.toSpecΓ := hU.isoSpec.isIso_hom
  change _ = (Set.range (PrimeSpectrum.comap t.hom ∘ U.toSpecΓ))ᶜ
  erw [Set.range_comp,Set.range_eq_univ.mpr U.toSpecΓ.surjective,Set.image_univ,
    range_comap_of_surjective _ _ hs,hker,PrimeSpectrum.zeroLocus_span]
  exact PrimeSpectrum.basicOpen_eq_zeroLocus_compl _

end Pull

namespace Pull

private lemma local_iso {X Y : Scheme.{0}} (p : X ⟶ Y) {U V : Y.Opens}
    (h : IsIso (p ∣_ V)) (he : U ≤ V) : IsIso (p ∣_ U) := by
  let P := MorphismProperty.isomorphisms Scheme.{0}
  have hr : P (p ∣_ V ∣_ V.ι ⁻¹ᵁ U) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _
  rw [P.arrow_mk_iso_iff (morphismRestrictRestrict p _ _),
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr he] at hr
  exact hr

private lemma union_iso {X Y : Scheme.{0}} (p : X ⟶ Y) (U : Y.Opens)
    (h : ∀ y ∈ U, ∃ V : Y.Opens, y ∈ V ∧ IsIso (p ∣_ V)) : IsIso (p ∣_ U) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) (f := p ∣_ U) fun y => ?_
  obtain ⟨V,hy,hV⟩ := h y.1 y.2
  refine ⟨U.ι ⁻¹ᵁ V,hy,?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict p _ _),
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact local_iso p hV inf_le_right

private lemma iso_app {X Y : Scheme.{0}} (p : X ⟶ Y) (U : Y.Opens)
    (hu : IsAffineOpen U) (hv : IsAffineOpen (p ⁻¹ᵁ U)) (h : IsIso (p.app U)) :
    IsIso (p ∣_ U) := by
  have : IsIso U.toSpecΓ := hu.isoSpec.isIso_hom
  have : IsIso (p ⁻¹ᵁ U).toSpecΓ := hv.isoSpec.isIso_hom
  have : IsIso (p ∣_ U ≫ U.toSpecΓ) := by
    rw [← Scheme.Opens.toSpecΓ_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (p ∣_ U) U.toSpecΓ

private lemma iso_basic {X Y : Scheme.{0}} [IsAffine Y] (p : X ⟶ Y)
    {V : X.Opens} (hv : IsAffineOpen V) (r : Γ(Y,⊤))
    (he : p ⁻¹ᵁ Y.basicOpen r ≤ V)
    (hi : Function.Injective (p.appLE ⊤ V le_top).hom)
    (hs : ∀ a, ∃ b n, (p.appLE ⊤ V le_top).hom b =
      (p.appLE ⊤ V le_top).hom r ^ (n : ℕ) * a) : IsIso (p ∣_ Y.basicOpen r) := by
  have eq : X.basicOpen (p.appLE ⊤ V le_top r) = p ⁻¹ᵁ Y.basicOpen r := by
    erw [Scheme.basicOpen_appLE,inf_eq_right.mpr he]
  apply iso_app p _ ((isAffineOpen_top Y).basicOpen r) (eq ▸ hv.basicOpen _)
  have ht := isAffineOpen_top Y
  let := ht.isLocalization_basicOpen r
  let := hv.isLocalization_basicOpen (p.appLE ⊤ V le_top r)
  have h := IsAffineOpen.appLE_eq_away_map p ht hv le_top r
  have hi' : IsIso (p.appLE (Y.basicOpen r) (X.basicOpen (p.appLE ⊤ V le_top r)) eq.le) := by
    rw [h,ConcreteCategory.isIso_iff_bijective]
    constructor
    · apply (IsLocalization.Away.map_injective_iff ..).mpr
      intro x hx
      exact ⟨0,by rw [hi (hx.trans (p.appLE ⊤ V le_top).hom.map_zero.symm),mul_zero]⟩
    · exact (IsLocalization.Away.map_surjective_iff ..).mpr hs
  rw [Scheme.Hom.app_eq_appLE]
  exact (p.appLE_congr _ rfl eq (fun g => IsIso g)).mp hi'

end Pull

namespace Pull
private lemma appLE {X : Scheme.{0}} {R : CommRingCat} {U : X.Opens} {p : X ⟶ Spec R}
    (t : R ⟶ Γ(X,U)) (h : U.ι ≫ p = U.toSpecΓ ≫ Spec.map t) :
    p.appLE ⊤ U le_top = (Scheme.ΓSpecIso R).hom ≫ t := by
  rw [← chartTop, ← h, Scheme.Hom.comp_appTop, Category.assoc]
  have hres : U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op :=
    (X.presheaf.map_comp (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op
      (eqToHom U.ι_image_top.symm).op).symm
  rw [hres]
  rfl

private lemma basic {X : Scheme.{0}} {R : CommRingCat} {U : X.Opens} {p : X ⟶ Spec R}
    (t : R ⟶ Γ(X,U)) (h : U.ι ≫ p = U.toSpecΓ ≫ Spec.map t) (a : R) :
    X.basicOpen (t a) = U ⊓ p ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
  have e := Scheme.basicOpen_appLE p U ⊤ le_top ((Scheme.ΓSpecIso R).inv a)
  erw [appLE t h, CommRingCat.comp_apply, Iso.inv_hom_id_apply, basicOpen_eq_of_affine] at e
  exact e

private lemma localize {X : Scheme.{0}} {R : CommRingCat} {U : X.Opens} {p : X ⟶ Spec R}
    (hU : IsAffineOpen U) (t : R ⟶ Γ(X,U)) (h : U.ι ≫ p = U.toSpecΓ ≫ Spec.map t)
    (a : R) (le : p ⁻¹ᵁ PrimeSpectrum.basicOpen a ≤ U)
    (hi : Function.Injective t.hom)
    (hs : ∀ x, ∃ (b : R) (n : ℕ), t.hom b = t.hom a ^ n * x) :
    IsIso (p ∣_ PrimeSpectrum.basicOpen a) := by
  rw [← basicOpen_eq_of_affine]
  apply iso_basic p hU
  · rwa [basicOpen_eq_of_affine]
  · rw [appLE t h]
    exact hi.comp (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  · intro x
    obtain ⟨b,n,hb⟩ := hs x
    refine ⟨(Scheme.ΓSpecIso R).inv b,n,?_⟩
    rw [appLE t h]
    change t ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv b)) =
      t ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv a)) ^ n * x
    rwa [Iso.inv_hom_id_apply,Iso.inv_hom_id_apply]
end Pull

namespace Space

private def powers {A : Type} [CommRing A] (p : A →+* A) (x : A) : Subring A where
  carrier := {r | ∃ (b : A) (n : ℕ), p b = (p x)^n*r}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨b,n,h⟩
    exact ⟨-b,n,by simp [h]⟩
  mul_mem' := by
    rintro _ _ ⟨b,n,h⟩ ⟨c,m,k⟩
    exact ⟨b*c,n+m,by rw [map_mul,h,k,pow_add]; ring⟩
  add_mem' := by
    rintro r s ⟨b,n,h⟩ ⟨c,m,k⟩
    exact ⟨x^m*b+x^n*c,n+m,by rw [map_add,map_mul,map_mul,map_pow,map_pow,h,k,pow_add]; ring⟩

private lemma blow_surj (i : Fin 2) (x : R) :
    ∃ (b : R) (n : ℕ), blow i b = blow i (d i) ^ n * x := by
  let B := powers (A := R) (blow i) (d i)
  change (RingHom.id R) x ∈ B
  apply generate
  · intro r
    exact ⟨cc r,0,by rw [blow_c,pow_zero,one_mul]; rfl⟩
  · exact ⟨d i,0,by rw [blow_d,pow_zero,one_mul]; rfl⟩
  · exact ⟨V,0,by rw [blow_v,pow_zero,one_mul]; rfl⟩
  · exact ⟨d (opp i),1,by rw [blow_other,blow_d,pow_one]; rfl⟩

private lemma blow_inj (i : Fin 2) : Function.Injective (blow i) := by
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have hi : Function.Injective ((incl f i).comp (blow i)) := (incl_comp hf i).symm ▸ hf
  exact Function.Injective.of_comp hi

private def t (B : Data) (i) : CommRingCat.of R ⟶ Γ(B.T,B.A i) :=
  CommRingCat.ofHom ((B.e i).toRingHom.comp (blow i))

private lemma preimage (B : Data) (i : Fin 2) :
    B.π ⁻¹ᵁ PrimeSpectrum.basicOpen (d i) ≤ B.A i := by
  intro x hx
  obtain ⟨j,hj⟩ := B.cover.2 x
  by_cases e : j = i
  · exact e ▸ hj
  have hi : i = opp j := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have hb : x ∈ B.T.basicOpen (t B j (d i)) :=
    (Pull.basic (t B j) (B.chart j) (d i)).ge ⟨hj,hx⟩
  change x ∈ B.T.basicOpen (B.e j (blow j (d i))) at hb
  rw [hi,blow_other,map_mul,Scheme.basicOpen_mul,B.meet] at hb
  fin_cases i
  · exact hb.2.1
  · exact hb.2.2

private lemma iso_d (B : Data) (i : Fin 2) :
    IsIso (B.π ∣_ PrimeSpectrum.basicOpen (d i)) := by
  apply Pull.localize (B.cover.1 i) (t B i) (B.chart i) _ (preimage B i)
  · exact (B.e i).injective.comp (blow_inj i)
  · intro x
    obtain ⟨a,rfl⟩ := (B.e i).surjective x
    obtain ⟨b,n,hb⟩ := blow_surj i a
    refine ⟨b,n,?_⟩
    change B.e i (blow i b) = B.e i (blow i (d i)) ^ n * B.e i a
    rw [hb,map_mul,map_pow]

private def equation : R := W^2 - U^2*(1+U^2*V)

private lemma iso_out (B : Data) : IsIso (B.π ∣_ PrimeSpectrum.basicOpen equation) := by
  apply Pull.union_iso
  intro y hy
  let P : Ideal R := (show PrimeSpectrum R from y).asIdeal
  by_cases hu : U ∈ P
  · refine ⟨_,?_,iso_d B 1⟩
    change W ∉ P
    intro hw
    apply (show equation ∉ P from hy)
    have aux {A : Type} [CommRing A] (I : Ideal A) (a b c : A) (h : a ∈ I) (k : b ∈ I) :
        b^2 - a^2*(1+a^2*c) ∈ I := by
      rw [sq,sq]
      exact I.sub_mem (I.mul_mem_left b k) (I.mul_mem_right _ (I.mul_mem_left a h))
    exact aux P U W V hu hw
  · exact ⟨_,hu,iso_d B 0⟩

end Space

namespace Space
open Polynomial

private def q : Y ⟶ Ground := Spec.map (CommRingCat.ofHom cc)

private lemma poly_smooth (A : Type) [CommRing A] :
    RingHom.Smooth (R := A) (S := Polynomial A) Polynomial.C := by
  change RingHom.Smooth (algebraMap A (Polynomial A))
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance,inferInstance⟩

private lemma q_smooth : Smooth q := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact ((poly_smooth ℂ).comp (poly_smooth (Polynomial ℂ))).comp (poly_smooth Plane)

private lemma q_normal : IsIntegrallyClosed Γ(Y,⊤) :=
  IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv

private lemma integral (B : Data) : AlgebraicGeometry.IsIntegral B.T := by
  have h (i) : IsDomain Γ(B.T,B.A i) := (B.e i).toMulEquiv.isDomain_iff.mp inferInstance
  have := reduced_of_rings B.cover h
  have hn : B.e 0 W ≠ 0 := fun he => w0 ((B.e 0).injective (he.trans (map_zero _).symm))
  rw [Ne, ← basicOpen_eq_bot_iff, ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot,
    Classical.not_not, B.meet] at hn
  obtain ⟨x,h0,h1⟩ := hn
  apply integral_of_rings B.cover h 0
  intro i
  fin_cases i
  · exact ⟨x,h0,h0⟩
  · exact ⟨x,h1,h0⟩

private lemma smooth (B : Data) : Smooth (B.π ≫ q) := by
  have := q_smooth
  have he : iSup B.A = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := B.cover.2 x
    exact le_iSup B.A i hi
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (f := B.π ≫ q)
    (fun i => ⟨B.A i,B.cover.1 i⟩) he ?_
  intro i
  let t : CommRingCat.of ℂ ⟶ Γ(B.T,B.A i) :=
    CommRingCat.ofHom ((B.e i).toRingHom.comp cc)
  have eq : (B.A i).ι ≫ B.π ≫ q = (B.A i).toSpecΓ ≫ Spec.map t := by
    rw [← Category.assoc,B.chart,Category.assoc]
    unfold q
    rw [← Spec.map_comp]
    congr 2
    ext r
    change B.e i (blow i (cc r)) = B.e i (cc r)
    rw [blow_c]
  have heq := Pull.appLE t eq
  rw [heq, CommRingCat.hom_comp]
  refine RingHom.Smooth.comp (.of_bijective (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.bijective) ?_
  exact RingHom.Smooth.comp (S := R) (((poly_smooth ℂ).comp (poly_smooth (Polynomial ℂ))).comp
    (poly_smooth Plane)) (RingHom.Smooth.of_bijective (f := (B.e i).toRingHom) (B.e i).bijective)
end Space

namespace Space

private lemma transfer {A S : Type} [CommRing A] [CommRing S] (e : A ≃+* S)
    {a : A} (h : (Ideal.span {a}).IsRadical) : (Ideal.span {e a}).IsRadical := by
  have he : Ideal.span {e a} = (Ideal.span {a}).comap e.symm.toRingHom := by
    ext x
    rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    constructor
    · intro hd
      simpa using map_dvd e.symm hd
    · intro hd
      simpa using map_dvd e hd
  rw [he]
  exact h.comap _

private lemma map_eqn (p : R →+* R) :
    p equation = p W ^ 2 - p U ^ 2 * (1 + p U ^ 2 * p V) := by
  have aux {A : Type} [CommRing A] (f : A →+* A) (x y z : A) :
      f (z^2-x^2*(1+x^2*y)) = f z^2-f x^2*(1+f x^2*f y) := by simp
  exact aux p U V W

private lemma transform0 : blow 0 equation = U^2 * F := by
  rw [map_eqn]
  simp only [blow,F,subst_U,subst_V,subst_W,if_true]
  ring
private lemma transform1 : blow 1 equation = U^2 * G := by
  rw [map_eqn]
  simp only [blow,G,subst_U,subst_V,subst_W,one_ne_zero,if_false]
  ring

private lemma congr_w {S : Type} [CommRing S] (L M : R →+* S)
    (h : L W * M W = 1) (hv : L V = M V) (hu : L U * L W = M U) :
    L (U*F) * M W = M (U*G) := by
  have he : M U * M W = L U := by rw [← hu,mul_assoc,h,mul_one]
  have aux {A : Type} [CommRing A] (f g : A →+* S) (x y z : A) :
      f (x * (z^2 - (1+x^2*y))) = f x * (f z^2 - (1+f x^2*f y)) ∧
      g (x * (1 - z^2*(1+(x*z)^2*y))) = g x * (1 - g z^2*(1+(g x*g z)^2*g y)) := by simp
  have el : L (U*F) = _ := (aux L M U V W).1
  have em : M (U*G) = _ := (aux L M U V W).2
  rw [el,em,he,← hv,← hu]
  linear_combination (L U * (L W + M W * (1 + L U ^ 2 * L V))) * h

private lemma blowC (a : Plane) : blow 0 (Polynomial.C a) = Polynomial.C a := by
  have he : (blow 0).comp (Polynomial.C : Plane →+* R) = Polynomial.C := by
    apply Polynomial.ringHom_ext
    · refine DFunLike.congr_fun (show ((blow 0).comp Polynomial.C).comp Polynomial.C =
        (Polynomial.C : Plane →+* R).comp Polynomial.C from ?_)
      exact Polynomial.ringHom_ext (blow_c 0) (blow_v 0)
    · exact blow_d 0
  exact DFunLike.congr_fun he a

private lemma mod_t (B : Data) (a : Γ(B.T,B.A 0)) :
    ∃ b : Γ(B.T,⊤), B.e 0 W ∣ a - Two.topRes (B.A 0) b := by
  obtain ⟨x,rfl⟩ := (B.e 0).surjective a
  let r : R := Polynomial.C (x.coeff 0)
  let t := CommRingCat.ofHom ((B.e 0).toRingHom.comp (blow 0))
  refine ⟨B.π.appTop ((Scheme.ΓSpecIso (.of R)).inv r),?_⟩
  have he := ConcreteCategory.congr_hom (Pull.appLE t (B.chart 0))
    ((Scheme.ΓSpecIso (.of R)).inv r)
  rw [CommRingCat.comp_apply,Iso.inv_hom_id_apply] at he
  change Two.topRes (B.A 0) (B.π.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
    B.e 0 (blow 0 (Polynomial.C (x.coeff 0))) at he
  rw [he,blowC,← map_sub]
  exact map_dvd (B.e 0) (Polynomial.X_dvd_sub_C (p := x))

private lemma total (B : Data) (J : B.T.IdealSheafData)
    (h₀ : J.ideal ⟨B.A 0,B.cover.1 0⟩ = Ideal.span {B.e 0 (U^2*F)})
    (h₁ : J.ideal ⟨B.A 1,B.cover.1 1⟩ = Ideal.span {B.e 1 (U^2*G)}) :
    Two.TotalTransform J := by
  refine ⟨B.A,B.cover,B.e 0 W,B.e 1 W,B.e 0 U,B.e 0 F,B.e 1 U,B.e 1 G,
    (B.meet 0).symm,B.co.1,mod_t B,?_,?_,?_,?_⟩
  · rw [h₀,map_mul,map_pow]
  · rw [h₁,map_mul,map_pow]
  · rw [← map_mul]; exact transfer (A := R) _ radical
  · let L := (B.T.presheaf.map (homOfLE (Two.lower B.A 0)).op).hom.comp (B.e 0).toRingHom
    let M := (B.T.presheaf.map (homOfLE (Two.lower B.A 1)).op).hom.comp (B.e 1).toRingHom
    rw [← map_mul, ← map_mul (B.e 1)]
    exact congr_w L M B.co.1 B.co.2.1 B.co.2.2
end Space

namespace Space

private def rootIso : R ≃+* Γ(Y,⊤) :=
  (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv

private lemma dense {A : CommRingCat.{0}} [IsDomain A] (b : A) (hb : b ≠ 0) :
    Dense (X := Spec A) (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)) := by
  apply (PrimeSpectrum.basicOpen b).isOpen.dense
  exact ⟨⟨⊥,Ideal.isPrime_bot⟩,hb⟩

private lemma Ftra : Crossing.Transverse (R := R) U F := testF (S := R) (RingEquiv.refl R)
private lemma Gtra : Crossing.Transverse (R := R) U G := testG (S := R) (RingEquiv.refl R)
private lemma Htra : Crossing.Transverse (R := R) 1 H := testH (S := R) (RingEquiv.refl R)

private lemma tn {B : Data} (J : B.T.IdealSheafData)
    (h₀ : J.ideal ⟨B.A 0,B.cover.1 0⟩ = Ideal.span {B.e 0 (U^2*F)})
    (h₁ : J.ideal ⟨B.A 1,B.cover.1 1⟩ = Ideal.span {B.e 1 (U^2*G)}) :
    NormalCrossingIdeal J := by
  intro x
  obtain ⟨i,hi⟩ := B.cover.2 x
  fin_cases i
  · exact Crossing.at_of_two (R := R) J hi (B.cover.1 0) (B.e 0)
      (a := U) (b := F) Ftra h₀
  · exact Crossing.at_of_two (R := R) J hi (B.cover.1 1) (B.e 1)
      (a := U) (b := G) Gtra h₁

private lemma on_charts (B : Data) (J : Y.IdealSheafData)
    (h : J.ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {rootIso equation}) (i : Fin 2) :
    (J.comap B.π).ideal ⟨B.A i,B.cover.1 i⟩ = Ideal.span {B.e i (blow i equation)} := by
  rw [Pull.chart (B.cover.1 i) B.π _ (B.chart i),h,Ideal.map_span,Set.image_singleton]
  have he : (Scheme.ΓSpecIso (.of R)).hom (rootIso equation) = equation :=
    Iso.inv_hom_id_apply _ _
  simp only [CommRingCat.hom_comp,RingHom.comp_apply]
  change Ideal.span {B.e i (blow i ((Scheme.ΓSpecIso (.of R)).hom (rootIso equation)))} = _
  rw [he]

private lemma inner_presentation (B : Data)
    (ho : IsIso (B.π ∣_ PrimeSpectrum.basicOpen equation))
    {Z : Scheme.{0}} {p : Z ⟶ Ground} (j : Z ⟶ Y) [IsClosedImmersion j]
    (hp : j ≫ q = p)
    (hk : j.ker.ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {rootIso equation})
    (he : (PrimeSpectrum.basicOpen equation : Set (PrimeSpectrum R)) = (Set.range j)ᶜ)
    (hn : equation ≠ 0) : Resolution.Presentation p := by
  have h0 := on_charts B _ hk 0
  have h1 := on_charts B _ hk 1
  rw [transform0] at h0
  rw [transform1] at h1
  exact ⟨Y,B.T,q,j,B.π,inferInstance,inferInstance,q_normal,
    by unfold q; infer_instance,q_smooth,by unfold q; infer_instance,integral B,smooth B,
    B.proper,inferInstance,hp,⟨PrimeSpectrum.basicOpen equation,he,dense (A := .of R) _ hn,ho⟩,
    tn _ h0 h1,total B _ h0 h1⟩

private lemma trivial_total {X : Scheme.{0}} [IsAffine X] (J : X.IdealSheafData)
    (a : Γ(X,⊤)) (ha : J.ideal ⟨⊤,isAffineOpen_top X⟩ = Ideal.span {a})
    (hr : (Ideal.span {a}).IsRadical) : Two.TotalTransform J := by
  refine ⟨fun _ => ⊤,⟨fun _ => isAffineOpen_top X, fun _ => ⟨0,trivial⟩⟩,
    1,1,1,a,1,a,?_,?_,fun _ => ⟨0,one_dvd _⟩,?_,?_,?_,?_⟩
  · simp [Two.meet]
  · rw [show ∀ {V W : X.Opens} (h : V ≤ W), res h 1 = 1 from
      fun h => map_one (X.presheaf.map (homOfLE h).op).hom]
    simp
  · simpa using ha
  · simpa using ha
  · simpa using hr
  · simp [res]

private lemma idIso {X : Scheme.{0}} (A : X.Opens) : IsIso (𝟙 X ∣_ A) := by
  exact IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
    (f := 𝟙 X) (by change IsIso (𝟙 X); infer_instance) A

private lemma rp {A S : Type} [CommRing A] [CommRing S] (e : A ≃+* S)
    (a : A) (h : (Ideal.span {a}).IsPrime) : (Ideal.span {e a}).IsRadical :=
  transfer e h.isRadical

private lemma rh : (Ideal.span {rootIso H}).IsRadical := by
  apply rp (A := R) (S := Γ(Y,⊤)) rootIso H
  exact hprime

private lemma outer_presentation {Z : Scheme.{0}} {p : Z ⟶ Ground} (j : Z ⟶ Y)
    [IsClosedImmersion j] (hp : j ≫ q = p)
    (hk : j.ker.ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {rootIso H})
    (he : (PrimeSpectrum.basicOpen H : Set (PrimeSpectrum R)) = (Set.range j)ᶜ)
    (hn : H ≠ 0) : Resolution.Presentation p := by
  refine ⟨Y,Y,q,j,𝟙 Y,inferInstance,inferInstance,q_normal,
    by unfold q; infer_instance,q_smooth,by unfold q; infer_instance,inferInstance,
    by rw [Category.id_comp]; exact q_smooth,inferInstance,inferInstance,hp,
    ⟨PrimeSpectrum.basicOpen H,he,dense (A := .of R) _ hn,by exact idIso _⟩,?_⟩
  rw [Scheme.IdealSheafData.comap_id]
  refine ⟨?_,trivial_total j.ker (rootIso H) hk rh⟩
  intro x
  refine Crossing.at_of_two (R := R) (a := 1) (b := H) j.ker (show x ∈ (⊤ : Y.Opens) from trivial)
    (isAffineOpen_top Y) rootIso Htra ?_
  simpa using hk

end Space

namespace Space

private def graph (i : Fin 4) : R := Polynomial.X ^ 2 - Polynomial.C (rad i)

private lemma graph_ne (i : Fin 4) : graph i ≠ 0 :=
  (Polynomial.monic_X_pow_sub_C (rad i) (by decide : (2 : ℕ) ≠ 0)).ne_zero

private lemma graph_inner {i} (hi : i ∈ inner) : graph i = equation := by
  unfold graph rad
  rw [if_pos hi]
  simp only [innerRad, equation,U,V,W,map_mul,map_pow,map_add,map_one]

private lemma graph_outer {i} (hi : i ∉ inner) : graph i = H := by
  unfold graph rad
  rw [if_neg hi]
  simp only [outerRad,H,U,V,W,map_add,map_pow]

private lemma embedding {X : Scheme.{0}} {A : X.Opens} (hA : IsAffineOpen A)
    (i : Fin 4) (e : Γ(X,A) ≃+* Chart i) {p : A.toScheme ⟶ Ground}
    (hb : p = A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (e.symm.toRingHom.comp (Surface.constants i)))) :
    ∃ j : A.toScheme ⟶ Y, IsClosedImmersion j ∧ j ≫ q = p ∧
      j.ker.ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {rootIso (graph i)} ∧
      (PrimeSpectrum.basicOpen (graph i) : Set (PrimeSpectrum R)) = (Set.range j)ᶜ := by
  let t : CommRingCat.of R ⟶ Γ(X,A) :=
    CommRingCat.ofHom (quad (rad i)) ≫ e.symm.toCommRingCatIso.hom
  have hs : Function.Surjective t := e.symm.surjective.comp (surj (rad i))
  have hk : RingHom.ker t.hom = Ideal.span {graph i} := by
    have he : RingHom.ker t.hom = RingHom.ker (quad (rad i)) := by
      ext a
      change e.symm (quad (rad i) a) = 0 ↔ quad (rad i) a = 0
      rw [← e.symm.map_zero, e.symm.injective.eq_iff]
    exact he.trans (qker _)
  obtain ⟨hj,he⟩ := Pull.cut hA t hs hk
  refine ⟨_,hj,?_,he,Pull.outside hA t hs hk⟩
  rw [hb,Category.assoc]
  unfold q
  rw [← Spec.map_comp]
  congr 2
  ext r
  change e.symm (quad (rad i) (Polynomial.C (Surface.cst r))) =
    e.symm (algebraMap Plane (Chart i) (Surface.cst r))
  simp [quad]
end Space

namespace Space

private lemma all_charts {X : Scheme.{0}} (p : X ⟶ Ground)
    {A : Fin 4 → X.Opens} (C : Charts A) (hA : Cover A) (hb : Surface.BaseOK p C)
    (i : Fin 4) : Resolution.Presentation ((A i).ι ≫ p) := by
  obtain ⟨j,hj,hp,hk,he⟩ := embedding (hA.1 i) i (C i) (hb i)
  have hn := graph_ne i
  by_cases hi : i ∈ inner
  · rw [graph_inner hi] at hk he hn
    obtain ⟨B⟩ := exists_blowup
    exact inner_presentation B (iso_out B) j hp hk he hn
  · rw [graph_outer hi] at hk he hn
    exact outer_presentation j hp hk he hn

end Space


/-
## Geometry of the construction

Use plane coordinates [X:Y:Z] and direction coordinates [a:b]. Let S be the
closed surface Xb = Ya in P² × P¹, the blowup at [0:0:1]. Denote the two
hyperplane classes by H and B. The formulas e = X/a and e = Y/b agree where
both are defined and give a section of H − B. Put M = 2H − B. In the total
space of M take the double cover

                       w² = e² (Z² + XY).

The right side is a section of 2M. The cover is finite free of rank two
locally on S by the monic equation. Thus its structure map to the ground
field is proper since S is projective. The four affine charts of S used here
normalize the respective pairs (Z,a), (Z,b), (X,a), (Y,b) to (1,1). In order
the remaining coordinates are

      (X,Y,Z)       (a,b)    e        w²
      (u,uv,1)      (1,v)    u        u²(1+u²v)
      (uv,u,1)      (v,1)    u        u²(1+u²v)
      (1,v,u)       (1,v)    1        u²+v
      (v,1,u)       (v,1)    1        u²+v.

These give the four rings Chart i. On the i-th chart, the j-th chart is
where the two normalizing coordinates for j are both units. Changing frames
divides each coordinate by the appropriate normalizing coordinate. For the
two inner charts the plane frame Z is fixed, so w_j = w_i times the j-th
direction coordinate in frame i, since the B coefficient of M is −1.

For each inner chart take the ambient Y₀ = A³ with coordinates u,v,w and
blow up the line u = w = 0. The incidence equation wA = uB' in Y₀ × P¹
with coordinates [A:B'] gives a proper morphism which is an isomorphism
off that line. In particular it is an isomorphism off the hypersurface.
The two charts are affine three-spaces. Their intersection has t y = 1.

  w = ut       F = t² − 1 − u²v       full transform u²F
  u = wy       G = 1 − y² − w²y⁴v    full transform w²G

The strict transform F = 0 is smooth since its v and t derivatives cannot
both vanish there. At u = 0 one has t = ±1 and the intersection is transverse.
On G = 0 the coordinate y is a unit, so this adds no further cases.
For the local parameters retain the factors vanishing at the given point
and invert the others. The differentials allow the retained factors to
replace part of a minimal generating set of the maximal ideal, also at
nonclosed points. The ideal (uF) is radical since (F) is radical, u is prime
and u does not divide F. The two equations satisfy wG = y uF. Every polynomial
on the first chart reduces modulo t to a polynomial in u,v, which pulls back
from Y₀. These are the tests in Two.TotalTransform.

For each outer chart the graph w² − u² − v = 0 is smooth. Use the identity
on A³ as resolution and take the same affine chart twice, t = y = 1,
both exceptional factors 1 and both strict factors w² − u² − v.

Finally take L = H and A = H + B on the double cover. The section X of H
cuts out the divisor. The local lifts on the four charts are w, vw, 0, 0.
On the inner overlap the first two agree, and away from the exceptional
locus they are multiples of X in the local frames. On the first chart w
is nonzero modulo u and has square zero there. The checked reduction
constructs the corresponding nontrivial degree-one class.
-/

/-- The geometric data consist of a proper scheme with the four specified
quadratic charts, their coordinate changes and the indicated resolutions. -/
private def GeometricData : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Ground) (V : Fin 4 → X.Opens) (C : Charts V),
    IsProper p ∧ Glued C ∧ ∀ i, Resolution.Presentation ((V i).ι ≫ p)

private theorem suffices_geometry (h : GeometricData) :
    ¬ (type_of% @OMA.S_mo_159800.main) := by
  obtain ⟨X,p,V,C,hp,hg,hr⟩ := h
  have := reduced_of_rings hg.cover (domain_of_rings (chart_rings C))
  apply from_charts C p _ hg
  intro x
  obtain ⟨i,hx⟩ := hg.cover.2 x
  exact ⟨V i,hg.cover.1 i,hx,Resolution.chart (hr i)⟩

private theorem by_local_resolutions (h : ∀ {X : Scheme.{0}} (p : X ⟶ Ground)
    {V : Fin 4 → X.Opens} (C : Charts V), Cover V → Surface.BaseOK p C →
    ∀ i, Resolution.Presentation ((V i).ι ≫ p)) : GeometricData := by
  obtain ⟨X,p,V,C,hp,hg,hb⟩ := Surface.exists_surface
  exact ⟨X,p,V,C,hp,hg,h p C hg.cover hb⟩

end DivisorObstruction

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159800.main) := by
  apply DivisorObstruction.suffices_geometry
  apply DivisorObstruction.by_local_resolutions
  exact DivisorObstruction.Space.all_charts
