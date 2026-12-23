import OMAStatements.S_mo_140239
import Mathlib.Analysis.Analytic.Order
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/- Crux. For every natural number n, every subgroup G of GL_n(ℂ) cut out by
rational regular functions, and every rational n by n matrix A, if for every
t ∈ ℂ the matrix exp(t A) belongs to G, then for every t ∈ ℂ and every rational
regular function f on GL_n, if f vanishes on every member of GL_n(ℚ) whose
complex image belongs to G, then f(exp(t A)) = 0. -/

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Algebra.MonoidAlgebra.Lift

namespace OMA
open S_mo_140239
open scoped Matrix Matrix.Norms.Operator
open MvPolynomial

noncomputable section

private abbrev Slots (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

private def coordinates {n : ℕ} {R : Type*} [CommRing R] (g : GLn n R) :
    Slots n → R :=
  Sum.elim (fun ij => g.val ij.1 ij.2) (fun ij => g.inv ij.1 ij.2)

private abbrev extendGL {n : ℕ} : GLn n ℚ →* GLn n ℂ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ)

private theorem coordinates_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : GLn n R) :
    coordinates (Matrix.GeneralLinearGroup.map f g) = f ∘ coordinates g := by
  funext i
  cases i <;> rfl

private def genericGL (n : ℕ) : GLn n (CoordinateRing n) :=
  let M := Matrix.of fun i j : Fin n =>
    algebraMap (MatrixCoordinates n) (CoordinateRing n) (X (i, j))
  Matrix.GeneralLinearGroup.mk'' M (by
    change IsUnit ((RingHom.mapMatrix (algebraMap (MatrixCoordinates n)
      (CoordinateRing n))) (Matrix.of fun i j : Fin n => X (i, j))).det
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (determinantPolynomial n))

private lemma evalAt_poly {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : GLn n R) (p : MatrixCoordinates n) :
    evalAt g (algebraMap (MatrixCoordinates n) (CoordinateRing n) p) =
      aeval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) p := by
  simp [evalAt]

private lemma evalAt_genericGL {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : GLn n R) :
    Matrix.GeneralLinearGroup.map (evalAt g).toRingHom (genericGL n) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change evalAt g ((genericGL n).val i j) = g.val i j
  change evalAt g (algebraMap (MatrixCoordinates n) (CoordinateRing n) (X (i,j))) =
    g.val i j
  exact (evalAt_poly g (X (i,j))).trans (aeval_X _ _)

private lemma evalAt_pair {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : GLn n R) (p : MvPolynomial (Slots n) ℚ) :
    evalAt g (aeval (coordinates (genericGL n)) p) = aeval (coordinates g) p := by
  change ((evalAt g).comp (aeval (coordinates (genericGL n)))) p = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X]
  exact ((congrFun (coordinates_map (evalAt g).toRingHom (genericGL n)) i).symm).trans
    (congrArg (fun a => coordinates a i) (evalAt_genericGL g))

private lemma evalAt_extends {n : ℕ} (g : GLn n ℚ) (f : CoordinateRing n) :
    evalAt (extendGL g) f = algebraMap ℚ ℂ (evalAt g f) := by
  change _ = ((Algebra.ofId ℚ ℂ).comp (evalAt g)) f
  congr 1
  apply IsLocalization.algHom_ext (Submonoid.powers (determinantPolynomial n))
  apply MvPolynomial.algHom_ext
  intro i
  change evalAt (extendGL g) (algebraMap (MatrixCoordinates n) (CoordinateRing n) (X i)) =
    algebraMap ℚ ℂ (evalAt g (algebraMap (MatrixCoordinates n) (CoordinateRing n) (X i)))
  simp only [evalAt_poly, aeval_X]
  rfl

private lemma mem_vanishing {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set (GLn n R)) (f : CoordinateRing n) :
    f ∈ vanishingIdeal S ↔ ∀ g ∈ S, evalAt g f = 0 := by
  simp [S_mo_140239.vanishingIdeal, Ideal.mem_iInf]

private lemma pairZeros_iff {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    (S : Set (GLn n K)) (g : GLn n ℂ) :
    (∀ p : MvPolynomial (Slots n) ℚ,
      (∀ a ∈ S, aeval (coordinates a) p = 0) → aeval (coordinates g) p = 0) ↔
    ∀ f ∈ vanishingIdeal S, evalAt g f = 0 := by
  constructor
  · intro h f hf
    obtain ⟨⟨p, d⟩, rfl⟩ := IsLocalization.mk'_surjective
      (M := Submonoid.powers (determinantPolynomial n)) (S := CoordinateRing n) f
    have hm (R : Type) [Field R] [Algebra ℚ R] (a : GLn n R) :
        evalAt a (IsLocalization.mk' (CoordinateRing n) p d) = 0 ↔
          aeval (fun ij : Fin n × Fin n => a.val ij.1 ij.2) p = 0 := by
      have he := congrArg (evalAt a) (IsLocalization.mk'_spec (CoordinateRing n) p d)
      change evalAt a (IsLocalization.mk' (CoordinateRing n) p d *
        algebraMap (MatrixCoordinates n) (CoordinateRing n) d) =
          evalAt a (algebraMap (MatrixCoordinates n) (CoordinateRing n) p) at he
      rw [map_mul, evalAt_poly a p] at he
      have hu : IsUnit (evalAt a (algebraMap (MatrixCoordinates n) (CoordinateRing n) d)) :=
        (IsLocalization.map_units (CoordinateRing n) d).map (evalAt a)
      constructor
      · intro hh
        exact (by simpa only [hh, zero_mul] using he.symm)
      · intro hh
        exact (mul_eq_zero.mp (he.trans hh)).resolve_right hu.ne_zero
    apply (hm ℂ g).2
    have h' := h (rename Sum.inl p) (fun a ha => by
      rw [aeval_rename]
      exact (hm K a).1 ((mem_vanishing S _).1 hf a ha))
    rw [aeval_rename] at h'
    exact h' 
  · intro h p hp
    rw [← evalAt_pair]
    exact h _ ((mem_vanishing S _).2 fun a ha => by rw [evalAt_pair]; exact hp a ha)

private theorem retract_eval {ι : Type*} (L : ℂ →ₗ[ℚ] ℚ)
    (p : MvPolynomial ι ℂ) (x : ι → ℚ) :
    let q := ∑ d ∈ p.support, monomial d (L (p.coeff d))
    eval x q = L (eval (fun i => algebraMap ℚ ℂ (x i)) p) := by
  classical
  dsimp only
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [eval_monomial]
  have hm : algebraMap ℚ ℂ (d.prod fun i e => x i ^ e) =
      d.prod (fun i e => algebraMap ℚ ℂ (x i) ^ e) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [mul_comm (p.coeff d), ← hm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

private theorem complexZeros_of_pairZeros {n : ℕ} {S : Set (GLn n ℚ)} {g : GLn n ℂ}
    (h : ∀ p : MvPolynomial (Slots n) ℚ,
        (∀ a ∈ S, aeval (coordinates a) p = 0) → aeval (coordinates g) p = 0)
    (p : MvPolynomial (Slots n) ℂ)
    (hp : ∀ a ∈ S, eval (coordinates (extendGL a)) p = 0) :
    eval (coordinates g) p = 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let s := p.support.biUnion fun d => (b.repr (p.coeff d)).support
  let q j := ∑ d ∈ p.support, monomial d (b.repr (p.coeff d) j)
  have hq j : aeval (coordinates g) (q j) = 0 := by
    apply h
    intro a ha
    change eval (coordinates a) (q j) = 0
    have he := retract_eval (b.coord j) p (coordinates a)
    change eval (coordinates a) (q j) = b.coord j (eval _ p) at he
    change eval (coordinates a) (q j) = b.coord j (eval ((algebraMap ℚ ℂ) ∘ coordinates a) p) at he
    rw [he, ← coordinates_map (algebraMap ℚ ℂ) a, hp a ha, map_zero]
  have hc (d : Slots n →₀ ℕ) (hd : d ∈ p.support) :
      ∑ j ∈ s, (b.repr (p.coeff d) j) • b j = p.coeff d := by
    conv_rhs => rw [← b.linearCombination_repr (p.coeff d)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    symm
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_biUnion.mpr ⟨d, hd, hj⟩
    · intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
  have hp' : p = ∑ j ∈ s, C (b j) * map (algebraMap ℚ ℂ) (q j) := by
    conv_lhs => rw [p.as_sum]
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← map_sum]
    congr 1
    simpa only [Algebra.smul_def, mul_comm] using (hc d hd).symm
  rw [hp']
  simp [hq, ← eval₂_eq_eval_map, ← aeval_def]

private lemma eval_subst {ι R : Type*} [CommSemiring R] (x : ι → R)
    (q : ι → MvPolynomial ι R) (p : MvPolynomial ι R) :
    eval x (eval₂ C q p) = eval (fun i => eval x (q i)) p :=
  (eval₂_assoc (RingHom.id R) x q p).symm

private def leftCoordinates {n : ℕ} (a : GLn n ℂ) : Slots n → MvPolynomial (Slots n) ℂ
  | Sum.inl (i, j) => ∑ k, C (a.val i k) * X (Sum.inl (k, j))
  | Sum.inr (i, j) => ∑ k, X (Sum.inr (i, k)) * C (a.inv k j)

private def rightCoordinates {n : ℕ} (b : GLn n ℂ) : Slots n → MvPolynomial (Slots n) ℂ
  | Sum.inl (i, j) => ∑ k, X (Sum.inl (i, k)) * C (b.val k j)
  | Sum.inr (i, j) => ∑ k, C (b.inv i k) * X (Sum.inr (k, j))

private def invCoordinates {n : ℕ} : Slots n → MvPolynomial (Slots n) ℂ
  | Sum.inl ij => X (Sum.inr ij)
  | Sum.inr ij => X (Sum.inl ij)

private lemma eval_left {n : ℕ} (a b : GLn n ℂ) (p : MvPolynomial (Slots n) ℂ) :
    eval (coordinates b) (eval₂ C (leftCoordinates a) p) = eval (coordinates (a * b)) p := by
  rw [eval_subst]
  apply congrArg (fun x => eval x p)
  funext i
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [leftCoordinates, coordinates, Matrix.mul_apply]

private lemma eval_right {n : ℕ} (a b : GLn n ℂ) (p : MvPolynomial (Slots n) ℂ) :
    eval (coordinates a) (eval₂ C (rightCoordinates b) p) = eval (coordinates (a * b)) p := by
  rw [eval_subst]
  apply congrArg (fun x => eval x p)
  funext i
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [rightCoordinates, coordinates, Matrix.mul_apply]

private lemma eval_inv {n : ℕ} (a : GLn n ℂ) (p : MvPolynomial (Slots n) ℂ) :
    eval (coordinates a) (eval₂ C invCoordinates p) = eval (coordinates a⁻¹) p := by
  rw [eval_subst]
  apply congrArg (fun x => eval x p)
  funext i
  cases i <;> simp [invCoordinates, coordinates]

private def rationalClosure {n : ℕ} (A : Subgroup (GLn n ℚ)) : Subgroup (GLn n ℂ) where
  carrier := {g | ∀ p : MvPolynomial (Slots n) ℂ,
    (∀ a ∈ A, eval (coordinates (extendGL a)) p = 0) → eval (coordinates g) p = 0}
  one_mem' := by
    intro p h
    simpa only [map_one] using h 1 A.one_mem
  mul_mem' := by
    intro a b ha hb p hp
    rw [← eval_right]
    apply ha
    intro x hx
    rw [eval_right, ← eval_left]
    apply hb
    intro y hy
    rw [eval_left, ← map_mul]
    exact hp _ (A.mul_mem hx hy)
  inv_mem' := by
    intro a ha p hp
    rw [← eval_inv]
    apply ha
    intro x hx
    rw [eval_inv, ← map_inv]
    exact hp _ (A.inv_mem hx)

private lemma mem_rationalClosure {n : ℕ} (A : Subgroup (GLn n ℚ)) (g : GLn n ℂ) :
    g ∈ rationalClosure A ↔
      ∀ f ∈ S_mo_140239.vanishingIdeal (A : Set (GLn n ℚ)), evalAt g f = 0 := by
  rw [← pairZeros_iff]
  constructor
  · intro hg p hp
    change ∀ p : MvPolynomial (Slots n) ℂ,
      (∀ a ∈ A, eval (coordinates (extendGL a)) p = 0) → eval (coordinates g) p = 0 at hg
    rw [aeval_def, eval₂_eq_eval_map]
    apply hg
    intro a ha
    rw [← eval₂_eq_eval_map, coordinates_map, ← eval₂_comp]
    change algebraMap ℚ ℂ (aeval (coordinates a) p) = 0
    rw [hp a ha, map_zero]
  · exact fun h p hp => complexZeros_of_pairZeros h p hp

private lemma extend_mem_rationalClosure {n : ℕ} (A : Subgroup (GLn n ℚ)) {a : GLn n ℚ}
    (ha : a ∈ A) : extendGL a ∈ rationalClosure A :=
  fun _ h => h a ha

private lemma rationalClosure_closed {n : ℕ} (A : Subgroup (GLn n ℚ)) :
    isQClosed (rationalClosure A) := by
  intro g
  refine ⟨fun hg f hf => (mem_vanishing _ _).1 hf g hg, fun hg => ?_⟩
  apply (mem_rationalClosure A g).2
  intro f hf
  apply hg f
  exact (mem_vanishing _ _).2 fun x hx => (mem_rationalClosure A x).1 hx f hf

private lemma hodge_subset_MT {n : ℕ} (V : RationalHodgeStructure n) :
    hodgeImage V ⊆ mumfordTate V := by
  intro g hg
  exact Subgroup.mem_iInf.mpr fun G => G.property.2 hg

private lemma MT_closed {n : ℕ} (V : RationalHodgeStructure n) : isQClosed (mumfordTate V) := by
  intro g
  refine ⟨fun hg f hf => (mem_vanishing _ _).1 hf g hg, fun hg => ?_⟩
  apply Subgroup.mem_iInf.mpr
  intro G
  apply (G.property.1 g).2
  intro f hf
  apply hg f
  exact (mem_vanishing _ _).2 fun x hx =>
    (mem_vanishing _ _).1 hf x ((Subgroup.mem_iInf.mp hx) G)


private def expGL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : GLn n ℂ :=
  (Matrix.isUnit_exp A).unit

private lemma expGL_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (expGL A).val = NormedSpace.exp A :=
  (Matrix.isUnit_exp A).unit_spec

private lemma expGL_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (expGL A).inv = NormedSpace.exp (-A) := by
  calc
    (expGL A).inv = (expGL A).inv * ((expGL A).val * NormedSpace.exp (-A)) := by
      rw [expGL_val, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
        add_neg_cancel, NormedSpace.exp_zero, mul_one]
    _ = NormedSpace.exp (-A) := by rw [← mul_assoc, (expGL A).inv_val, one_mul]

private lemma aeval_under_algHom {ι k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] (f : K →ₐ[k] L) (x : ι → K) (p : MvPolynomial ι k) :
    f (aeval x p) = aeval (f ∘ x) p := by
  change (f.comp (aeval x)) p = _
  congr 1
  ext i
  simp

private lemma rational_of_unique_solution {ι k L : Type*} [Finite ι] [Field k] [CharZero k] [Field L]
    [IsAlgClosed L] [Algebra k L]
    (P : Set (MvPolynomial ι k)) (x : ι → L)
    (hx : ∀ p ∈ P, aeval x p = 0)
    (hu : ∀ y : ι → L, (∀ p ∈ P, aeval y p = 0) → y = x) :
    ∃ z : ι → k, (algebraMap k L) ∘ z = x := by
  have hp : Ideal.span P ≤ RingHom.ker (aeval x).toRingHom :=
    Ideal.span_le.mpr hx
  have hproper : Ideal.span P ≠ ⊤ := by
    intro h
    have h₁ := hp (h ▸ (show (1 : MvPolynomial ι k) ∈ (⊤ : Ideal _) from trivial))
    exact one_ne_zero (by simpa using h₁ : (1 : L) = 0)
  obtain ⟨J, hJ, hPJ⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure k) hJ
  have hPy : ∀ p ∈ P, aeval y p = 0 := by
    intro p hp
    have hh : p ∈ MvPolynomial.vanishingIdeal k ({y} : Set (ι → AlgebraicClosure k)) :=
      hy ▸ hPJ (Ideal.subset_span hp)
    exact hh y rfl
  let f : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  have hfx : f ∘ y = x :=
    hu _ fun p hp => by rw [← aeval_under_algHom, hPy p hp, map_zero]
  have hfixed (i : ι) (g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : g (y i) = y i := by
    have hh : f ∘ (g ∘ y) = x := hu _ fun p hp => by
      change aeval (f ∘ (g.toAlgHom ∘ y)) p = 0
      rw [← aeval_under_algHom, ← aeval_under_algHom, hPy p hp, map_zero, map_zero]
    exact f.injective (congrFun (hh.trans hfx.symm) i)
  choose z hz using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (y i)).mpr (hfixed i)
  refine ⟨z, funext fun i => ?_⟩
  exact (f.commutes (z i)).symm.trans ((congrArg f (hz i)).trans (congrFun hfx i))

private lemma linear_subspace_descends {ι : Type*} [Fintype ι]
    (E F : Submodule ℂ (ι → ℂ)) (P : Set (MvPolynomial ι ℚ))
    (hE : ∀ x : ι → ℂ, x ∈ E ↔ ∀ p ∈ P, aeval x p = 0)
    (hF : ∀ z : ι → ℚ, (algebraMap ℚ ℂ) ∘ z ∈ E → (algebraMap ℚ ℂ) ∘ z ∈ F) :
    E ≤ F := by
  classical
  let s (x : ι → ℂ) := Finset.univ.filter (fun i => x i ≠ 0)
  have hs (x : ι → ℂ) (i : ι) : i ∈ s x ↔ x i ≠ 0 := by simp [s]
  have key : ∀ k : ℕ, ∀ x : ι → ℂ, (s x).card = k → x ∈ E → x ∈ F := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk hx
      by_cases hxzero : x = 0
      · exact hxzero ▸ F.zero_mem
      by_cases hsmall : ∃ y : ι → ℂ, y ∈ E ∧ y ≠ 0 ∧ s y ⊂ s x
      · obtain ⟨y, hy, hyzero, hyx⟩ := hsmall
        have hsy : (s y).Nonempty := by
          by_contra he
          apply hyzero
          funext j
          by_contra hj
          exact he ⟨j, (hs y j).2 hj⟩
        obtain ⟨i, hi⟩ := hsy
        let a := x i / y i
        let w := x - a • y
        have hss : s w ⊂ s x := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro j hj
            by_contra hjx
            have hxj : x j = 0 := not_ne_iff.mp (fun h => hjx ((hs x j).2 h))
            have hyj : y j = 0 := not_ne_iff.mp (fun h => hjx (hyx.subset ((hs y j).2 h)))
            exact (hs w j).1 hj (by simp [w, hxj, hyj])
          · intro he
            have hiw : i ∈ s w := he ▸ hyx.subset hi
            apply (hs w i).1 hiw
            have hyi := (hs y i).1 hi
            simp [w, a, div_mul_cancel₀ _ hyi]
        have hFy := ih _ (hk ▸ Finset.card_lt_card hyx) y rfl hy
        have hFw := ih _ (hk ▸ Finset.card_lt_card hss) w rfl (E.sub_mem hx (E.smul_mem a hy))
        simpa [w] using F.add_mem hFw (F.smul_mem a hFy)
      · obtain ⟨i, hi⟩ : (s x).Nonempty := by
          by_contra he
          apply hxzero
          funext j
          by_contra hj
          exact he ⟨j, (hs x j).2 hj⟩
        have hxi := (hs x i).1 hi
        let y : ι → ℂ := (x i)⁻¹ • x
        have hy : y ∈ E := E.smul_mem _ hx
        have hyi : y i = 1 := inv_mul_cancel₀ hxi
        let Q : Set (MvPolynomial ι ℚ) :=
          P ∪ ((X : ι → MvPolynomial ι ℚ) '' {j | j ∉ s x}) ∪ {X i - 1}
        have hyQ : ∀ p ∈ Q, aeval y p = 0 := by
          intro p hp
          rcases hp with (hp | ⟨j, hj, rfl⟩) | hp
          · exact (hE _).mp hy p hp
          · rw [aeval_X]
            have hxj : x j = 0 := not_ne_iff.mp (fun h => hj ((hs x j).2 h))
            simp [y, hxj]
          · obtain rfl : p = X i - 1 := hp
            simp [hyi]
        have huniq (z : ι → ℂ) (hz : ∀ p ∈ Q, aeval z p = 0) : z = y := by
          by_contra hn
          apply hsmall
          refine ⟨z - y, E.sub_mem ((hE _).mpr fun p hp => hz p (Or.inl (Or.inl hp))) hy,
            sub_ne_zero.mpr hn, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
          · intro j hj
            by_contra hjx
            have hZj : z j = 0 := by simpa using hz (X j) (Or.inl (Or.inr ⟨j,hjx,rfl⟩))
            have hYj : y j = 0 := by simpa using hyQ (X j) (Or.inl (Or.inr ⟨j,hjx,rfl⟩))
            exact (hs _ j).1 hj (by simp [hZj, hYj])
          · intro he
            have hZi : z i = 1 := by
              simpa [sub_eq_zero] using hz (X i - 1) (Or.inr rfl)
            exact (hs (z-y) i).1 (he ▸ hi) (by simp [hZi, hyi])
        obtain ⟨q, hq⟩ := rational_of_unique_solution Q y hyQ huniq
        have hyF : y ∈ F := hq ▸ hF q (hq.symm ▸ hy)
        simpa [y, smul_smul, mul_inv_cancel₀ hxi] using F.smul_mem (x i) hyF
  exact fun x hx => key _ x rfl hx

private lemma expGL_zero {n : ℕ} : expGL (0 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Units.ext (by rw [expGL_val, NormedSpace.exp_zero]; rfl)

private def flowAt {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    GLn n ℂ := g * expGL (t • A)

private lemma flowAt_zero {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    flowAt g A 0 = g := by simp [flowAt, expGL_zero]

private def entryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

private def fieldPolynomial {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Slots n → MvPolynomial (Slots n) R
  | Sum.inl (i,j) => ∑ k, X (Sum.inl (i,k)) * C (A k j)
  | Sum.inr (i,j) => ∑ k, C (-A i k) * X (Sum.inr (k,j))

private def flowDifferential {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Slots n) R) :
    MvPolynomial (Slots n) R := ∑ i, pderiv i p * fieldPolynomial A i

private lemma flowDifferential_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (r : ℂ) :
    flowDifferential A (C r) = 0 := by simp [flowDifferential, pderiv_C]

private lemma flowDifferential_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p q : MvPolynomial (Slots n) ℂ) :
    flowDifferential A (p + q) = flowDifferential A p + flowDifferential A q := by
  simp only [flowDifferential, map_add, add_mul, Finset.sum_add_distrib]

private lemma flowDifferential_X {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Slots n) :
    flowDifferential A (X i) = fieldPolynomial A i := by
  classical
  unfold flowDifferential
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    rw [pderiv_X_of_ne hji.symm, zero_mul]
  · simp

private lemma flowDifferential_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p q : MvPolynomial (Slots n) ℂ) :
    flowDifferential A (p * q) = flowDifferential A p * q + p * flowDifferential A q := by
  simp only [flowDifferential, pderiv_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm q, mul_comm q]

private lemma eval_field_first {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    eval (coordinates g) (fieldPolynomial A (Sum.inl (i,j))) = (g.val * A) i j := by
  simp [fieldPolynomial, coordinates, Matrix.mul_apply]

private lemma eval_field_second {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    eval (coordinates g) (fieldPolynomial A (Sum.inr (i,j))) = (-A * g.inv) i j := by
  simp [fieldPolynomial, coordinates, Matrix.mul_apply]

private lemma coordinates_flow_derivative {n : ℕ} (g : GLn n ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (i : Slots n) (t : ℂ) :
    HasDerivAt (fun u => coordinates (flowAt g A u) i)
      (eval (coordinates (flowAt g A t)) (fieldPolynomial A i)) t := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · rw [eval_field_first]
    change HasDerivAt (fun u => (g.val * (expGL (u • A)).val) i j)
      ((g.val * (expGL (t • A)).val * A) i j) t
    simp only [expGL_val, mul_assoc]
    exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const A t).const_mul g.val)
  · rw [eval_field_second]
    change HasDerivAt (fun u => ((expGL (u • A)).inv * g.inv) i j)
      ((-A * ((expGL (t • A)).inv * g.inv)) i j) t
    simp only [expGL_inv, ← smul_neg, ← mul_assoc (-A)]
    exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const' (-A) t).mul_const g.inv)

private lemma eval_flow_derivative {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (Slots n) ℂ) (t : ℂ) :
    HasDerivAt (fun u => eval (coordinates (flowAt g A u)) p)
      (eval (coordinates (flowAt g A t)) (flowDifferential A p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [flowDifferential_const] using (hasDerivAt_const t c)
  | add p q hp hq =>
      simpa only [map_add, flowDifferential_add] using (hp.add hq : HasDerivAt (fun u => _ + _) _ t)
  | mul_X p i hp =>
      simpa only [map_mul, flowDifferential_mul, flowDifferential_X, eval_X, map_add] using
        (hp.mul (coordinates_flow_derivative g A i t) : HasDerivAt (fun u => _ * _) _ t)

private lemma eval_flow_analytic {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (Slots n) ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (coordinates (flowAt g A t)) p) Set.univ := by
  intro t _
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const (v := c) (x := t))
  | add p q hp hq => simpa only [map_add] using (hp.add hq : AnalyticAt ℂ (fun u => _ + _) t)
  | mul_X p i hp =>
      simp only [map_mul, eval_X]
      apply hp.mul
      have he (B : Matrix (Fin n) (Fin n) ℂ) :
          AnalyticAt ℂ (fun u : ℂ => NormedSpace.exp (u • B)) t :=
        by
        have hh : AnalyticAt ℂ (fun u : ℂ => u • B) t := by fun_prop
        exact AnalyticAt.comp (f := fun u : ℂ => u • B)
          (NormedSpace.exp_analytic (𝕂 := ℂ) (t • B)) hh
      rcases i with ⟨i,j⟩ | ⟨i,j⟩
      · change AnalyticAt ℂ (fun u => (g.val * (expGL (u • A)).val) i j) t
        simp only [expGL_val]
        exact (((entryCLM i j).analyticOnNhd Set.univ) _ (Set.mem_univ _)).comp
          ((analyticAt_const (v := g.val)).mul (he A))
      · change AnalyticAt ℂ (fun u => ((expGL (u • A)).inv * g.inv) i j) t
        simp only [expGL_inv, ← smul_neg]
        exact (((entryCLM i j).analyticOnNhd Set.univ) _ (Set.mem_univ _)).comp
          ((he (-A)).mul (analyticAt_const (v := g.inv)))

private lemma eval_flow_iteratedDeriv {n : ℕ} (g : GLn n ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (Slots n) ℂ) (k : ℕ) :
    iteratedDeriv k (fun u => eval (coordinates (flowAt g A u)) p) =
      fun t => eval (coordinates (flowAt g A t)) ((flowDifferential A)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [Function.iterate_succ_apply']
      exact (eval_flow_derivative g A _ t).deriv
private lemma entire_eq_zero_of_iteratedDeriv {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (h : ∀ k, iteratedDeriv k f 0 = 0) : f = 0 := by
  apply (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun z => hf z trivial)).mp
  exact ENat.eq_top_iff_forall_ge.mpr fun k =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 trivial)).mpr (fun j _ => h j)

private lemma complex_closed {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (g : GLn n ℂ) : g ∈ G ↔ ∀ p : MvPolynomial (Slots n) ℂ,
      (∀ h ∈ G, eval (coordinates h) p = 0) → eval (coordinates g) p = 0 := by
  refine ⟨fun hg p hp => hp g hg, fun hg => (hG g).2 ((pairZeros_iff _ g).1 ?_)⟩
  intro p hp
  rw [aeval_def, eval₂_eq_eval_map]
  apply hg
  intro x hx
  rw [← eval₂_eq_eval_map, ← aeval_def]
  exact hp x hx

private lemma fieldPolynomial_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (i : Slots n) :
    fieldPolynomial (A+B) i = fieldPolynomial A i + fieldPolynomial B i := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [fieldPolynomial, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, add_comm]

private lemma fieldPolynomial_smul {n : ℕ} (r : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Slots n) : fieldPolynomial (r • A) i = C r * fieldPolynomial A i := by
  have h₁ (i j : Fin n) :
      (C ((r • A) i j) : MvPolynomial (Slots n) ℂ) = C r * C (A i j) := by
    change C (r * A i j) = _
    exact map_mul _ _ _
  have h₂ (i j : Fin n) :
      (C (-(r • A) i j) : MvPolynomial (Slots n) ℂ) = C r * C (-A i j) := by
    change C (-(r * A i j)) = _
    rw [← mul_neg, map_mul]
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · simp only [fieldPolynomial, h₁, Finset.mul_sum, mul_left_comm]
  · simp only [fieldPolynomial, h₂, Finset.mul_sum, mul_assoc]

private def lieSubspace {n : ℕ} (G : Subgroup (GLn n ℂ)) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ p : MvPolynomial (Slots n) ℂ, (∀ g ∈ G, eval (coordinates g) p = 0) →
    ∀ g ∈ G, eval (coordinates g) (flowDifferential A p) = 0}
  zero_mem' := by
    intro p hp g hg
    simp [flowDifferential, fieldPolynomial, show ∀ i : Slots n, fieldPolynomial (0 : Matrix (Fin n) (Fin n) ℂ) i = 0 from
      fun i => by rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [fieldPolynomial]]
  add_mem' := by
    intro A B hA hB p hp g hg
    simpa only [flowDifferential, fieldPolynomial_add, mul_add, Finset.sum_add_distrib,
      map_add, add_zero] using congrArg₂ (· + ·) (hA p hp g hg) (hB p hp g hg)
  smul_mem' := by
    intro r A hA p hp g hg
    simp only [flowDifferential, fieldPolynomial_smul, mul_left_comm _ (C r), ← Finset.mul_sum, map_mul, eval_C]
    rw [show eval (coordinates g) (∑ i, pderiv i p * fieldPolynomial A i) = 0 from hA p hp g hg, mul_zero]

set_option maxHeartbeats 500000 in
private lemma mem_lieSubspace {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ lieSubspace G ↔ ∀ t : ℂ, expGL (t • A) ∈ G := by
  constructor
  · intro hA t
    apply (complex_closed G hG _).2
    intro p hp
    have hp' (k : ℕ) : ∀ g ∈ G, eval (coordinates g) ((flowDifferential A)^[k] p) = 0 := by
      induction k with
      | zero => exact hp
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hA _ ih
    have hzero := entire_eq_zero_of_iteratedDeriv (eval_flow_analytic 1 A p) fun k => by
      rw [eval_flow_iteratedDeriv]
      dsimp only
      rw [flowAt_zero]
      exact hp' k 1 G.one_mem
    simpa [flowAt] using congrFun hzero t
  · intro hA
    change ∀ p : MvPolynomial (Slots n) ℂ, (∀ g ∈ G, eval (coordinates g) p = 0) →
      ∀ g ∈ G, eval (coordinates g) (flowDifferential A p) = 0
    intro p hp g hg
    have he : (fun u => eval (coordinates (flowAt g A u)) p) = fun _ => 0 := by
      funext u
      exact hp _ (G.mul_mem hg (hA u))
    have hd := (eval_flow_derivative g A p 0).deriv
    rw [he, deriv_const, flowAt_zero] at hd
    exact hd.symm

private lemma flowDifferential_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Slots n) R) :
    map f (flowDifferential A p) = flowDifferential (A.map f) (map f p) := by
  have hf (i : Slots n) : map f (fieldPolynomial A i) = fieldPolynomial (A.map f) i := by
    rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [fieldPolynomial, Matrix.map_apply]
  simp only [flowDifferential, map_sum, map_mul, pderiv_map, hf]

private def flowEquation {n : ℕ} (p : MvPolynomial (Slots n) ℚ) (k : ℕ) :
    MatrixCoordinates n :=
  let R := MatrixCoordinates n
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => X (i,j)
  eval (coordinates (1 : GLn n R)) ((flowDifferential U)^[k] (map C p))

private lemma eval_flowEquation {n : ℕ} (p : MvPolynomial (Slots n) ℚ) (k : ℕ)
    (x : (Fin n × Fin n) → ℂ) :
    aeval x (flowEquation p k) =
      eval (coordinates (1 : GLn n ℂ))
        ((flowDifferential (Matrix.of fun i j => x (i,j)))^[k] (map (algebraMap ℚ ℂ) p)) := by
  let R := MatrixCoordinates n
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => X (i,j)
  let f : R →+* ℂ := (aeval x).toRingHom
  have hU : U.map f = Matrix.of (fun i j => x (i,j)) := by
    ext i j
    exact aeval_X _ _
  have hc : f.comp C = algebraMap ℚ ℂ := by
    ext q
    exact aeval_C _ _
  have h1 : f ∘ coordinates (1 : GLn n R) = coordinates (1 : GLn n ℂ) := by
    rw [← coordinates_map f, map_one]
  have hmap : map f ((flowDifferential U)^[k] (map C p)) =
      (flowDifferential (U.map f))^[k] (map (algebraMap ℚ ℂ) p) := by
    induction k with
    | zero => simp only [Function.iterate_zero_apply, map_map, hc]
    | succ k ih => simp only [Function.iterate_succ_apply', flowDifferential_map, ih]
  change f (eval (coordinates (1 : GLn n R)) ((flowDifferential U)^[k] (map C p))) = _
  rw [eval₂_comp, eval₂_eq_eval_map, h1, hmap, hU]

private def flowEquations {n : ℕ} (G : Subgroup (GLn n ℂ)) :
    Set (MatrixCoordinates n) :=
  {q | ∃ (p : MvPolynomial (Slots n) ℚ) (k : ℕ),
    (∀ g ∈ G, aeval (coordinates g) p = 0) ∧ q = flowEquation p k}

private lemma lieSubspace_equations {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (x : (Fin n × Fin n) → ℂ) :
    (Matrix.of fun i j => x (i,j)) ∈ lieSubspace G ↔
      ∀ p ∈ flowEquations G, aeval x p = 0 := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i,j)
  change A ∈ lieSubspace G ↔ _
  rw [mem_lieSubspace G hG]
  constructor
  · intro hx q hq
    obtain ⟨p,k,hp,rfl⟩ := hq
    rw [eval_flowEquation]
    have hzero : (fun u => eval (coordinates (flowAt 1 A u)) (map (algebraMap ℚ ℂ) p)) = fun _ => 0 := by
      funext u
      rw [← eval₂_eq_eval_map, ← aeval_def]
      exact hp _ (G.mul_mem G.one_mem (hx u))
    have h := congrFun (eval_flow_iteratedDeriv 1 A (map (algebraMap ℚ ℂ) p) k) 0
    rw [hzero, flowAt_zero, iteratedDeriv_const] at h
    simpa using h.symm
  · intro hx t
    apply (hG _).2 ((pairZeros_iff _ _).1 ?_)
    intro p hp
    have hzero := entire_eq_zero_of_iteratedDeriv
      (eval_flow_analytic 1 A (map (algebraMap ℚ ℂ) p)) fun k => by
        rw [eval_flow_iteratedDeriv]
        dsimp only
        rw [flowAt_zero]
        exact (eval_flowEquation p k x).symm.trans (hx _ ⟨p,k,hp,rfl⟩)
    change aeval (coordinates (expGL (t • A))) p = 0
    rw [aeval_def, eval₂_eq_eval_map]
    simpa only [flowAt, one_mul, Pi.zero_apply] using congrFun hzero t

private def matrixOfCoordinates (n : ℕ) :
    ((Fin n × Fin n) → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := Matrix.of fun i j => x (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matrixOfCoordinates_apply {n : ℕ} (x : (Fin n × Fin n) → ℂ) :
    matrixOfCoordinates n x = Matrix.of fun i j => x (i,j) := rfl

private lemma rational_mem_lieComap {n : ℕ} (G : Subgroup (GLn n ℂ))
    (x : (Fin n × Fin n) → ℚ) :
    (fun i => algebraMap ℚ ℂ (x i)) ∈ (lieSubspace G).comap (matrixOfCoordinates n) ↔
      (Matrix.of fun i j => x (i,j)).map (algebraMap ℚ ℂ) ∈ lieSubspace G := by
  rw [Submodule.mem_comap, matrixOfCoordinates_apply]
  rfl

private lemma complex_mem_lieComap {n : ℕ} (G : Subgroup (GLn n ℂ))
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (fun ij : Fin n × Fin n => B ij.1 ij.2) ∈
      (lieSubspace G).comap (matrixOfCoordinates n) ↔ B ∈ lieSubspace G := by
  rw [Submodule.mem_comap, matrixOfCoordinates_apply]
  rfl

set_option maxHeartbeats 500000 in
private lemma flow_descends {n : ℕ} (G H : Subgroup (GLn n ℂ))
    (hG : isQClosed G) (hH : isQClosed H)
    (hr : ∀ A : Matrix (Fin n) (Fin n) ℚ,
      (∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ G) →
      ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ H)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ t : ℂ, expGL (t • B) ∈ G) :
    ∀ t : ℂ, expGL (t • B) ∈ H := by
  let E : Submodule ℂ ((Fin n × Fin n) → ℂ) := (lieSubspace G).comap (matrixOfCoordinates n)
  let F : Submodule ℂ ((Fin n × Fin n) → ℂ) := (lieSubspace H).comap (matrixOfCoordinates n)
  have hE (x : (Fin n × Fin n) → ℂ) :
      x ∈ E ↔ ∀ p ∈ flowEquations G, aeval x p = 0 := by
    change x ∈ (lieSubspace G).comap (matrixOfCoordinates n) ↔ _
    rw [Submodule.mem_comap, matrixOfCoordinates_apply]
    exact lieSubspace_equations G hG x
  have hQ (q : (Fin n × Fin n) → ℚ) :
      (fun i => algebraMap ℚ ℂ (q i)) ∈ E →
      (fun i => algebraMap ℚ ℂ (q i)) ∈ F := by
    intro hq
    have ha := (rational_mem_lieComap G q).mp hq
    apply (rational_mem_lieComap H q).mpr
    exact (mem_lieSubspace H hH _).mpr (hr _ ((mem_lieSubspace G hG _).mp ha))
  have hEF : E ≤ F := linear_subspace_descends E F (flowEquations G) hE hQ
  have hmemG : B ∈ lieSubspace G := (mem_lieSubspace G hG B).mpr hB
  have hcompG := (complex_mem_lieComap G B).mpr hmemG
  have hcompH : (fun ij : Fin n × Fin n => B ij.1 ij.2) ∈ F := hEF hcompG
  have hmemH := (complex_mem_lieComap H B).mp hcompH
  exact (mem_lieSubspace H hH B).mp hmemH

private def actOnVector {n : ℕ} (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.mulVec v
      map_add' := fun A B => Matrix.add_mulVec A B v
      map_smul' := fun c A => Matrix.smul_mulVec c A v }

private lemma exp_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (z : ℂ)
    (h : A.mulVec v = z • v) :
    (NormedSpace.exp A).mulVec v = Complex.exp z • v := by
  let L := actOnVector v
  have hpow (k : ℕ) : (A ^ k).mulVec v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]
  have ha := NormedSpace.expSeries_summable' (𝕂 := ℚ) A
  have hz := NormedSpace.expSeries_summable' (𝕂 := ℚ) z
  have hL : ∀ M, L M = Matrix.mulVec M v := fun _ => rfl
  change L (NormedSpace.exp A) = _
  rw [Complex.exp_eq_exp_ℂ, congrFun NormedSpace.exp_eq_tsum_rat A,
    congrFun NormedSpace.exp_eq_tsum_rat z]
  let R : ℂ →L[ℂ] (Fin n → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  change (L.restrictScalars ℚ) (∑' k, ((k.factorial : ℚ)⁻¹) • A ^ k) =
    (R.restrictScalars ℚ) (∑' k, ((k.factorial : ℚ)⁻¹) • z ^ k)
  rw [(L.restrictScalars ℚ).map_tsum ha]
  rw [(R.restrictScalars ℚ).map_tsum hz]
  apply tsum_congr
  intro k
  rw [map_smul, map_smul]
  change ((k.factorial : ℚ)⁻¹) • L (A ^ k) = ((k.factorial : ℚ)⁻¹) • R (z ^ k)
  rw [hL, hpow]
  rfl

private def hodgeGenerator {n : ℕ} (V : RationalHodgeStructure n) (w : ℤ × ℤ → ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toLinAlgEquiv'.symm
    ((DirectSum.toModule ℂ (ℤ × ℤ) (Fin n → ℂ)
        (fun i => (w i : ℂ) • (V.piece i).subtype)).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.piece) V.decomposition).symm.toLinearMap)

private lemma hodgeGenerator_eigen {n : ℕ} (V : RationalHodgeStructure n) (w : ℤ × ℤ → ℤ)
    (i : ℤ × ℤ) (v : Fin n → ℂ) (hv : v ∈ V.piece i) :
    (hodgeGenerator V w).mulVec v = (w i : ℂ) • v := by
  rw [← Matrix.toLinAlgEquiv'_apply, hodgeGenerator, AlgEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h :
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.piece) V.decomposition).symm v =
        DirectSum.lof ℂ (ℤ × ℤ) (fun i => V.piece i) i ⟨v, hv⟩ := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change v = DirectSum.coeLinearMap V.piece (DirectSum.lof ℂ _ _ i ⟨v, hv⟩)
    simp [DirectSum.coeLinearMap, DirectSum.toModule_lof]
  rw [h, DirectSum.toModule_lof]
  rfl

private lemma hodge_exp_eigen {n : ℕ} (V : RationalHodgeStructure n) (w : ℤ × ℤ → ℤ)
    (i : ℤ × ℤ) (v : Fin n → ℂ) (hv : v ∈ V.piece i) (t : ℂ) :
    (expGL (t • hodgeGenerator V w)).val.mulVec v = (Complex.exp t ^ w i) • v := by
  rw [expGL_val, ← Complex.exp_int_mul]
  apply exp_eigen
  rw [Matrix.smul_mulVec, hodgeGenerator_eigen V w i v hv, smul_smul, mul_comm]

private lemma hodgeImage_exp_first {n : ℕ} (V : RationalHodgeStructure n) (t : ℂ) :
    expGL (t • hodgeGenerator V (fun i => -i.1)) ∈ hodgeImage V := by
  refine ⟨Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t), 1, fun p q v hv => ?_⟩
  simpa using hodge_exp_eigen V (fun i => -i.1) (p,q) v hv t

private lemma hodgeImage_exp_second {n : ℕ} (V : RationalHodgeStructure n) (t : ℂ) :
    expGL (t • hodgeGenerator V (fun i => -i.2)) ∈ hodgeImage V := by
  refine ⟨1, Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t), fun p q v hv => ?_⟩
  simpa using hodge_exp_eigen V (fun i => -i.2) (p,q) v hv t

private lemma hodgeImage_factor {n : ℕ} (V : RationalHodgeStructure n) (g : GLn n ℂ)
    (hg : g ∈ hodgeImage V) :
    ∃ t s : ℂ, g = expGL (t • hodgeGenerator V (fun i => -i.1)) *
      expGL (s • hodgeGenerator V (fun i => -i.2)) := by
  obtain ⟨x, y, hxy⟩ := hg
  let t := Complex.log (x : ℂ)
  let s := Complex.log (y : ℂ)
  have ht : Complex.exp t = (x : ℂ) := Complex.exp_log x.ne_zero
  have hs : Complex.exp s = (y : ℂ) := Complex.exp_log y.ne_zero
  refine ⟨t, s, Units.ext (Matrix.mulVec_injective (funext fun v => ?_))⟩
  have hv : v ∈ ⨆ i, V.piece i := by rw [V.decomposition.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction V.piece
    (motive := fun u => g.val.mulVec u =
      ((expGL (t • hodgeGenerator V (fun i => -i.1))).val *
        (expGL (s • hodgeGenerator V (fun i => -i.2))).val).mulVec u)
    hv (fun i v hv => ?_) (by simp)
    (fun u w ihu ihw => by simp only [Matrix.mulVec_add, ihu, ihw])
  ·
      change g.val.mulVec v = ((expGL (t • hodgeGenerator V (fun i => -i.1))).val *
        (expGL (s • hodgeGenerator V (fun i => -i.2))).val).mulVec v
      rw [hxy i.1 i.2 v hv, ← Matrix.mulVec_mulVec, hodge_exp_eigen V _ i v hv,
        Matrix.mulVec_smul, hodge_exp_eigen V _ i v hv, ht, hs, smul_smul, mul_comm]
      simp



private def truncatedExp {n : ℕ} {R : Type*} [Field R]
    (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (t : R) : Matrix (Fin n) (Fin n) R :=
  ∑ i ∈ Finset.range k, ((i.factorial : R)⁻¹ * t ^ i) • A ^ i

private lemma exp_eq_truncatedExp {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A ^ k = 0) (t : ℂ) :
    NormedSpace.exp (t • A) = truncatedExp k A t := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (t • A)]
  simp only [smul_pow, smul_smul]
  apply tsum_eq_sum
  intro i hi
  have hi' : k ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  rw [pow_eq_zero_of_le hi' hA, smul_zero]

private lemma truncatedExp_map {n : ℕ} {R S : Type*} [Field R] [Field S]
    (f : R →+* S) (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (t : R) :
    (truncatedExp k A t).map f = truncatedExp k (A.map f) (f t) := by
  change f.mapMatrix (truncatedExp k A t) = _
  rw [truncatedExp, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, map_inv₀, map_natCast, map_pow]
  rw [← Matrix.map_pow]
  rfl

private lemma exp_nilpotent_rat {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A ^ k = 0) (t : ℚ) :
    ∃ a : GLn n ℚ, extendGL a = expGL ((algebraMap ℚ ℂ t) • A.map (algebraMap ℚ ℂ)) := by
  let f := algebraMap ℚ ℂ
  let B := A.map f
  have hB : B ^ k = 0 := by
    change (f.mapMatrix A) ^ k = 0
    rw [← map_pow, hA, map_zero]
  have hmap (u : ℚ) : f.mapMatrix (truncatedExp k A u) =
      (expGL (f u • B)).val := by
    rw [expGL_val, exp_eq_truncatedExp B hB]
    exact truncatedExp_map _ _ _ _
  have hmap' (u : ℚ) : f.mapMatrix (truncatedExp k A (-u)) =
      (expGL (f u • B)).inv := by
    rw [hmap, map_neg, neg_smul, expGL_inv, expGL_val]
  have hf : Function.Injective (f.mapMatrix :
      Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℂ) := by
    intro M N hMN
    ext i j
    exact f.injective (congrArg (fun P : Matrix (Fin n) (Fin n) ℂ => P i j) hMN)
  let a : GLn n ℚ :=
    ⟨truncatedExp k A t, truncatedExp k A (-t),
      hf (by rw [map_mul, hmap, hmap', map_one, Units.val_inv]),
      hf (by rw [map_mul, hmap' t, hmap t, map_one, Units.inv_val])⟩
  exact ⟨a, Units.ext (hmap t)⟩

private lemma analytic_eq_zero_of_rat_samples {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (h0 : 0 ∈ U)
    (h : ∀ᶠ k : ℕ in Filter.atTop, f (algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)) = 0) :
    Set.EqOn f 0 U := by
  let s (k : ℕ) : ℂ := algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)
  have hs : Filter.Tendsto s Filter.atTop (nhdsWithin 0 ({0}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [s, one_div, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    · exact Filter.Eventually.of_forall fun k => by
        simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff, map_inv₀, map_add,
          map_one, map_natCast, inv_eq_zero]
        simpa only [Nat.cast_succ, add_comm] using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ((k + 1 : ℕ) : ℂ) ≠ 0)
  apply hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU h0
  exact hs.frequently ((Filter.Eventually.frequently h) : ∃ᶠ k in Filter.atTop, f (s k) = 0)

private lemma nilpotent_rational_flow {n : ℕ} (G : Subgroup (GLn n ℂ))
    (A : Matrix (Fin n) (Fin n) ℚ) (hnil : IsNilpotent A)
    (hA : ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ G) :
    ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ rationalClosure (G.comap extendGL) := by
  obtain ⟨k, hk⟩ := hnil
  intro t p hp
  let B := A.map (algebraMap ℚ ℂ)
  have h := analytic_eq_zero_of_rat_samples (eval_flow_analytic 1 B p)
    isPreconnected_univ (Set.mem_univ 0) (Filter.Eventually.of_forall fun j => by
      obtain ⟨a, ha⟩ := exp_nilpotent_rat A hk ((1 + j : ℚ)⁻¹)
      rw [flowAt, one_mul, ← ha]
      exact hp a (by change extendGL a ∈ G; rw [ha]; apply hA))
  simpa [flowAt] using h (Set.mem_univ t)



section
open scoped Polynomial

private lemma tendsto_rat_samples :
    Filter.Tendsto (fun k : ℕ => algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)) Filter.atTop
      (nhdsWithin 0 ({0}ᶜ : Set ℂ)) := by
  let s (k : ℕ) : ℂ := algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)
  change Filter.Tendsto s _ _
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa [s, one_div, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  · exact Filter.Eventually.of_forall fun k => by
      simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff, map_inv₀, map_add,
        map_one, map_natCast, inv_eq_zero]
      simpa only [Nat.cast_succ, add_comm] using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ((k + 1 : ℕ) : ℂ) ≠ 0)

private lemma eval_deriv_eq_of_coordinates {n : ℕ} {a b : ℂ → GLn n ℂ}
    (h0 : a 0 = b 0)
    (h : ∀ i : Slots n, ∃ z : ℂ,
      HasDerivAt (fun u => coordinates (a u) i) z 0 ∧
      HasDerivAt (fun u => coordinates (b u) i) z 0)
    (p : MvPolynomial (Slots n) ℂ) :
    ∃ z : ℂ, HasDerivAt (fun u => eval (coordinates (a u)) p) z 0 ∧
      HasDerivAt (fun u => eval (coordinates (b u)) p) z 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨0, by simpa only [eval_C] using (hasDerivAt_const (0 : ℂ) c),
        by simpa only [eval_C] using (hasDerivAt_const (0 : ℂ) c)⟩
  | add p q hp hq =>
      obtain ⟨r, ha, hb⟩ := hp
      obtain ⟨s, hc, hd⟩ := hq
      exact ⟨r + s, by simpa only [map_add] using (ha.add hc : HasDerivAt (fun u => _ + _) _ (0 : ℂ)),
        by simpa only [map_add] using (hb.add hd : HasDerivAt (fun u => _ + _) _ (0 : ℂ))⟩
  | mul_X p i hp =>
      obtain ⟨r, ha, hb⟩ := hp
      obtain ⟨s, hc, hd⟩ := h i
      refine ⟨r * coordinates (b 0) i + eval (coordinates (b 0)) p * s, ?_, ?_⟩
      · have hmul := ha.mul hc
        rw [h0] at hmul
        change HasDerivAt (fun u => eval (coordinates (a u)) p * coordinates (a u) i)
          (r * coordinates (b 0) i + eval (coordinates (b 0)) p * s) 0 at hmul
        simpa only [map_mul, eval_X] using hmul
      · simpa only [map_mul, eval_X] using (hb.mul hd : HasDerivAt (fun u => _ * _) _ (0 : ℂ))

/- A curve through the identity gives a tangent to the rational closure if its
values at the rational samples lie in that closure. Translate the curve by
each point of the closure and compare derivatives with the exponential. -/
set_option maxHeartbeats 600000 in
private lemma lieSubspace_of_rat_curve {n : ℕ} (Q : Subgroup (GLn n ℚ))
    (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ → GLn n ℂ) (hc : c 0 = 1)
    (hp : HasDerivAt (fun t => (c t).val) A 0)
    (hq : HasDerivAt (fun t => (c t).inv) (-A) 0)
    (hs : ∀ᶠ k : ℕ in Filter.atTop,
      ∃ q ∈ Q, c (algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)) = extendGL q) :
    A ∈ lieSubspace (rationalClosure Q) := by
  intro p hp' g hg
  let a : ℂ → GLn n ℂ := fun u => g * c u
  have ha0 : a 0 = g := by simp [a, hc]
  have he : ∃ d : ℂ, HasDerivAt (fun u => eval (coordinates (a u)) p) d 0 ∧
      HasDerivAt (fun u => eval (coordinates (flowAt g A u)) p) d 0 := by
    apply eval_deriv_eq_of_coordinates (ha0.trans (flowAt_zero g A).symm) _ p
    intro i
    refine ⟨eval (coordinates g) (fieldPolynomial A i), ?_, ?_⟩
    · rcases i with ⟨i,j⟩ | ⟨i,j⟩
      · rw [eval_field_first]
        exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 (hp.const_mul g.val)
      · rw [eval_field_second]
        exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 (hq.mul_const g.inv)
    · simpa only [flowAt_zero] using coordinates_flow_derivative g A i 0
  obtain ⟨d, hda, hdb⟩ := he
  let q (k : ℕ) : ℂ := algebraMap ℚ ℂ ((1 + k : ℚ)⁻¹)
  have hslope := hda.tendsto_slope.comp tendsto_rat_samples
  have hzero : ∀ᶠ k in Filter.atTop, slope (fun u => eval (coordinates (a u)) p) 0 (q k) = 0 :=
    hs.mono fun k hk => by
      obtain ⟨r, hrQ, heq⟩ := hk
      have hr : extendGL r ∈ rationalClosure Q := extend_mem_rationalClosure Q hrQ
      have hmem : a (q k) ∈ rationalClosure Q := by
        change g * c (q k) ∈ rationalClosure Q
        rw [heq]
        exact (rationalClosure Q).mul_mem hg hr
      simp [slope, hp' _ hmem, ha0, hp' _ hg]
  have hd : d = 0 := tendsto_nhds_unique hslope
    (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
  have hder := hdb.unique (eval_flow_derivative g A p 0)
  rw [flowAt_zero] at hder
  exact hder.symm.trans hd


private lemma map_GL_fixed {K : Type*} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    {n : ℕ} (c : GLn n K)
    (hc : ∀ σ : K ≃ₐ[ℚ] K, Matrix.GeneralLinearGroup.map σ.toRingHom c = c) :
    ∃ q : GLn n ℚ, Matrix.GeneralLinearGroup.map (algebraMap ℚ K) q = c := by
  let f := algebraMap ℚ K
  have he (a : Slots n) : ∃ x : ℚ, f x = coordinates c a := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (coordinates c a)).mpr
    intro σ
    exact (congrFun (coordinates_map σ.toRingHom c) a).symm.trans
      (congrArg (fun g : GLn n K => coordinates g a) (hc σ))
  choose x hx using he
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => x (.inl (i,j))
  let N : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => x (.inr (i,j))
  have hM : f.mapMatrix M = c.val := Matrix.ext fun i j => hx _
  have hN : f.mapMatrix N = c.inv := Matrix.ext fun i j => hx _
  have hf : Function.Injective (f.mapMatrix :
    Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) K) := by
    intro P Q h
    exact Matrix.ext fun i j => f.injective (congrArg (fun R : Matrix (Fin n) (Fin n) K => R i j) h)
  let q : GLn n ℚ := ⟨M, N,
    hf (by rw [map_mul, hM, hN, map_one, c.val_inv]),
    hf (by rw [map_mul, hM, hN, map_one, c.inv_val])⟩
  exact ⟨q, Units.ext hM⟩

private lemma map_GL_comp {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]
    {n : ℕ} (e : K →+* L) (f : L →+* M) (g : GLn n K) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map e g) =
      Matrix.GeneralLinearGroup.map (f.comp e) g := by
  apply Units.ext
  rfl

private lemma map_GL_mem_of_aut {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    (G : Subgroup (GLn n ℂ)) (hG : isQClosed G) (e : K →ₐ[ℚ] ℂ)
    (g : GLn n K) (hg : Matrix.GeneralLinearGroup.map e.toRingHom g ∈ G)
    (σ : K ≃ₐ[ℚ] K) :
    Matrix.GeneralLinearGroup.map e.toRingHom (Matrix.GeneralLinearGroup.map σ.toRingHom g) ∈ G := by
  apply (hG _).2 ((pairZeros_iff _ _).1 ?_)
  intro p hp
  have hz : aeval (coordinates g) p = 0 := by
    apply e.injective
    change e (aeval (coordinates g) p) = e 0
    rw [map_zero]
    rw [aeval_under_algHom e (coordinates g) p]
    change aeval (e.toRingHom ∘ coordinates g) p = 0
    rw [← coordinates_map]
    exact hp _ hg
  rw [coordinates_map, coordinates_map]
  change aeval (e ∘ (σ.toAlgHom ∘ coordinates g)) p = 0
  rw [← aeval_under_algHom e, ← aeval_under_algHom σ.toAlgHom, hz, map_zero, map_zero]

private lemma clear_rat_denominators {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ m : ι → ℤ, ∀ a, d * f a = m a := by
  classical
  let D := ∏ a, (f a).den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => (f a).den_ne_zero
  have h (a : ι) : ∃ m : ℤ, (D : ℚ) * f a = m := by
    obtain ⟨v, hv⟩ : (f a).den ∣ D :=
      Finset.dvd_prod_of_mem (fun b => (f b).den) (Finset.mem_univ a)
    refine ⟨(f a).num * (v : ℤ), ?_⟩
    rw [hv, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hp : (↑(f a).den : ℚ) * f a = (f a).num := by
      rw [mul_comm]
      exact (eq_div_iff (Nat.cast_ne_zero.mpr (f a).den_ne_zero)).mp (f a).num_div_den.symm
    rw [mul_right_comm, hp]
  choose m hm using h
  exact ⟨D, Nat.cast_ne_zero.mpr hd, m, hm⟩


/- Linear independence of polynomial multiples of exponentials permits
independent evaluation of the polynomial parameter and the frequencies. -/
namespace ExponentialPolynomial
open Polynomial
private noncomputable def shiftedDerivative (c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p.derivative + Polynomial.C c * p

private lemma shiftedDerivative_eq_zero {c : ℂ} (hc : c ≠ 0) {p : ℂ[X]}
    (h : shiftedDerivative c p = 0) : p = 0 := by
  by_contra hp
  have he := congrArg (fun q : ℂ[X] => q.coeff p.natDegree) h
  have hz : p.coeff (p.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  simp only [shiftedDerivative, Polynomial.coeff_add, coeff_derivative, hz, zero_mul, zero_add, Polynomial.coeff_C_mul,
    coeff_natDegree, Polynomial.coeff_zero] at he
  exact (mul_ne_zero hc (leadingCoeff_ne_zero.mpr hp)) he

private lemma expPoly_deriv (s : Finset ℂ) (p : ℂ → ℂ[X]) (a : ℂ)
    (hz : ∀ t : ℂ, ∑ b ∈ s, (p b).eval t * Complex.exp (b * t) = 0) (t : ℂ) :
    ∑ b ∈ s, (shiftedDerivative (b-a) (p b)).eval t * Complex.exp (b*t) = 0 := by
  have hd : HasDerivAt (fun u : ℂ => ∑ b ∈ s, (p b).eval u * Complex.exp (b*u))
      (∑ b ∈ s, ((p b).derivative.eval t + b * (p b).eval t) * Complex.exp (b*t)) t := by
    apply HasDerivAt.fun_sum
    intro b hb
    have h := ((p b).hasDerivAt t).mul
      ((Complex.hasDerivAt_exp (b*t)).comp t ((hasDerivAt_id t).const_mul b))
    change HasDerivAt (fun u => (p b).eval u * Complex.exp (b*u))
      ((p b).derivative.eval t * Complex.exp (b*t) +
        (p b).eval t * (Complex.exp (b*t) * (b * 1))) t at h
    have he : (p b).derivative.eval t * Complex.exp (b*t) +
        (p b).eval t * (Complex.exp (b*t) * (b * 1)) =
        ((p b).derivative.eval t + b * (p b).eval t) * Complex.exp (b*t) := by ring
    rw [he] at h
    exact h
  have hd0 := hd.deriv
  rw [show (fun u : ℂ => ∑ b ∈ s, (p b).eval u * Complex.exp (b*u)) = fun _ => 0 from
    funext hz, deriv_const] at hd0
  calc
    _ = (∑ b ∈ s, ((p b).derivative.eval t + b * (p b).eval t) * Complex.exp (b*t)) -
        a * (∑ b ∈ s, (p b).eval t * Complex.exp (b*t)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [shiftedDerivative, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    _ = 0 := by rw [← hd0, hz t]; ring

private lemma shiftedDerivative_iterate_eq_zero {c : ℂ} (hc : c ≠ 0) (k : ℕ)
    {p : ℂ[X]} (h : ((shiftedDerivative c)^[k]) p = 0) : p = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at h
      exact ih (shiftedDerivative_eq_zero hc h)

set_option maxHeartbeats 400000 in
private lemma expPoly_independent (s : Finset ℂ) (p : ℂ → ℂ[X])
    (hz : ∀ t : ℂ, ∑ b ∈ s, (p b).eval t * Complex.exp (b*t) = 0) :
    ∀ b ∈ s, p b = 0 := by
  classical
  induction s using Finset.induction generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have hi (k : ℕ) : ∀ t : ℂ, ∑ b ∈ insert a s,
        (((shiftedDerivative (b-a))^[k]) (p b)).eval t * Complex.exp (b*t) = 0 := by
      induction k with
      | zero => exact hz
      | succ k hk =>
        intro t
        simpa only [Function.iterate_succ_apply'] using
          (expPoly_deriv _ _ a hk t)
    let k := (p a).natDegree + 1
    have hkill : ((shiftedDerivative (a-a))^[k]) (p a) = 0 := by
      have h : shiftedDerivative 0 = (derivative : ℂ[X] → ℂ[X]) := by
        funext f
        simp [shiftedDerivative]
      rw [sub_self, h]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have hr : ∀ b ∈ s, p b = 0 := by
      intro b hb
      have heb := ih (fun b => ((shiftedDerivative (b-a))^[k]) (p b))
        (fun t => by simpa only [Finset.sum_insert ha, hkill, Polynomial.eval_zero, zero_mul, zero_add] using hi k t) b hb
      have hn : b - a ≠ 0 := sub_ne_zero.mpr (fun e => ha (e ▸ hb))
      exact shiftedDerivative_iterate_eq_zero hn k heb
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero]
      have h := hz t
      have hsum : ∑ b ∈ s, (p b).eval t * Complex.exp (b*t) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        rw [hr b hb, Polynomial.eval_zero, zero_mul]
      rw [Finset.sum_insert ha, hsum, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    · exact hr b hb

private noncomputable def expFrequency {K : Type*} [AddMonoid K] (h : K →+ ℂ) (t : ℂ) :
    Multiplicative K →* ℂ where
  toFun a := Complex.exp (h a.toAdd * t)
  map_one' := by change Complex.exp (h 0 * t) = 1; simp
  map_mul' a b := by
    change Complex.exp (h (a.toAdd + b.toAdd) * t) = _
    rw [map_add, add_mul, Complex.exp_add]

private noncomputable def expEvaluate {K : Type*} [AddMonoid K] (h : K →+ ℂ) (u t : ℂ) :
    AddMonoidAlgebra ℂ[X] K →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom u) (expFrequency h t)
    (fun _ _ => mul_comm _ _)

private lemma expEvaluate_single {K : Type*} [AddMonoid K] (h : K →+ ℂ) (u t : ℂ)
    (a : K) (p : ℂ[X]) :
    expEvaluate h u t (AddMonoidAlgebra.single a p) = p.eval u * Complex.exp (h a * t) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

private lemma expEvaluate_diagonal_injective {K : Type*} [AddMonoid K]
    (h : K →+ ℂ) (hh : Function.Injective h) (p : AddMonoidAlgebra ℂ[X] K)
    (hp : ∀ t : ℂ, expEvaluate h t t p = 0) : p = 0 := by
  classical
  let s := p.coeff.support
  let q : ℂ → ℂ[X] := fun b => p.coeff (Function.invFun h b)
  have hq (a : K) : q (h a) = p.coeff a := by
    simp only [q, Function.leftInverse_invFun hh a]
  have hz t : ∑ b ∈ s.image h, (q b).eval t * Complex.exp (b*t) = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ e => hh e)]
    simp only [hq]
    have he := hp t
    conv at he =>
      lhs
      rw [← AddMonoidAlgebra.sum_coeff_single p]
    simpa only [Finsupp.sum, map_sum, expEvaluate_single, s] using he
  have he := expPoly_independent (s.image h) q hz
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro a
  change p.coeff a = 0
  by_cases ha : a ∈ s
  · rw [← hq]
    exact he _ (Finset.mem_image_of_mem h ha)
  · exact Finsupp.notMem_support_iff.mp ha

private noncomputable def expCoefficient {K : Type*} [AddMonoid K] :
    ℂ →+* AddMonoidAlgebra ℂ[X] K :=
  AddMonoidAlgebra.singleZeroRingHom.comp Polynomial.C

private lemma expEvaluate_coefficient {K : Type*} [AddMonoid K]
    (h : K →+ ℂ) (u t : ℂ) :
    (expEvaluate h u t).comp expCoefficient = RingHom.id ℂ := by
  ext c
  change expEvaluate h u t (AddMonoidAlgebra.single 0 (Polynomial.C c)) = c
  rw [expEvaluate_single]
  simp

private lemma expPolynomial_separate {σ K : Type*} [AddCommMonoid K]
    (h : K →+ ℂ) (hh : Function.Injective h)
    (v : σ → AddMonoidAlgebra ℂ[X] K) (p : MvPolynomial σ ℂ)
    (hp : ∀ t : ℂ, MvPolynomial.eval (fun i => expEvaluate h t t (v i)) p = 0) :
    ∀ (ψ : K →+ ℂ) (s t : ℂ), MvPolynomial.eval (fun i => expEvaluate ψ s t (v i)) p = 0 := by
  have he (ψ : K →+ ℂ) (s t : ℂ) :
      expEvaluate ψ s t (MvPolynomial.eval₂ expCoefficient v p) =
      MvPolynomial.eval (fun i => expEvaluate ψ s t (v i)) p := by
    rw [MvPolynomial.eval₂_comp_left, expEvaluate_coefficient]
    rfl
  have hn := expEvaluate_diagonal_injective h hh (MvPolynomial.eval₂ expCoefficient v p)
    (fun t => (he h t t).trans (hp t))
  intro ψ s t
  rw [← he, hn, map_zero]


end ExponentialPolynomial
open ExponentialPolynomial

private def pointwiseUnit {ι K : Type*} [CommMonoid K] (f : ι → Kˣ) : (ι → K)ˣ :=
  ⟨fun a => ↑(f a), fun a => ↑((f a)⁻¹),
    funext fun a => (f a).val_inv, funext fun a => (f a).inv_val⟩

private def reparamExp {ι K : Type*} [AddMonoid K] {n : ℕ}
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (ψ : K →+ ℂ) (t : ℂ) : GLn n ℂ :=
  Units.map F.toRingHom (pointwiseUnit fun a =>
    Units.mk0 (Complex.exp (ψ (r a) * t)) (Complex.exp_ne_zero _))

private lemma reparamExp_val {ι K : Type*} [AddMonoid K] {n : ℕ}
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (ψ : K →+ ℂ) (t : ℂ) :
    (reparamExp F r ψ t).val = F (fun a => Complex.exp (ψ (r a) * t)) := rfl

private lemma reparamExp_inv {ι K : Type*} [AddGroup K] {n : ℕ}
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (ψ : K →+ ℂ) (t : ℂ) :
    (reparamExp F r ψ t).inv = F (fun a => Complex.exp (ψ (-r a) * t)) := by
  change F (fun a => (Complex.exp (ψ (r a) * t))⁻¹) = _
  congr 1
  funext a
  rw [map_neg, neg_mul, Complex.exp_neg]

private lemma reparamExp_zero {ι K : Type*} [AddMonoid K] {n : ℕ}
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K) (t : ℂ) :
    reparamExp F r 0 t = 1 := by
  apply Units.ext
  rw [reparamExp_val]
  simp only [AddMonoidHom.zero_apply, zero_mul, Complex.exp_zero]
  exact map_one F

private def nilEncoded {K : Type*} [AddMonoid K] {n : ℕ} (k : ℕ)
    (N : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra (Polynomial ℂ) K) :=
  ∑ j ∈ Finset.range k, (AddMonoidAlgebra.single (0 : K)
    (Polynomial.C ((j.factorial : ℂ)⁻¹) * (Polynomial.C b * Polynomial.X) ^ j)) •
      (N ^ j).map (expCoefficient (K := K))

set_option maxHeartbeats 600000 in
private lemma expEvaluate_nilEncoded {K : Type*} [AddMonoid K] {n : ℕ}
    (k : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (b : ℂ)
    (ψ : K →+ ℂ) (s t : ℂ) :
    (expEvaluate ψ s t).mapMatrix (nilEncoded k N b) = truncatedExp k N (b * s) := by
  rw [nilEncoded, truncatedExp, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ext a c
  have h (x : ℂ) : expEvaluate ψ s t (expCoefficient (K := K) x) = x :=
    DFunLike.congr_fun (expEvaluate_coefficient ψ s t) x
  change expEvaluate ψ s t (AddMonoidAlgebra.single (0 : K)
    (Polynomial.C ((j.factorial : ℂ)⁻¹) * (Polynomial.C b * Polynomial.X) ^ j) *
    expCoefficient ((N ^ j) a c)) = _
  rw [map_mul, expEvaluate_single, h]
  simp only [map_zero, zero_mul, Complex.exp_zero, mul_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]

private def spectralEncoded {ι K : Type*} [AddMonoid K] [Fintype ι] {n : ℕ}
    (E : ι → Matrix (Fin n) (Fin n) ℂ) (r : ι → K) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra (Polynomial ℂ) K) :=
  Matrix.of fun i j => ∑ a, AddMonoidAlgebra.single (r a) (Polynomial.C (E a i j))

private lemma expEvaluate_spectralEncoded {ι K : Type*} [AddMonoid K] [Fintype ι]
    {n : ℕ} (E : ι → Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (ψ : K →+ ℂ) (s t : ℂ) :
    (expEvaluate ψ s t).mapMatrix (spectralEncoded E r) =
      ∑ a, Complex.exp (ψ (r a) * t) • E a := by
  ext i j
  simp [spectralEncoded, expEvaluate_single, Matrix.sum_apply, Matrix.smul_apply, mul_comm]

/- Encode both matrix coordinate functions in the exponential polynomial algebra.
Every equation defining the subgroup remains valid after independently
evaluating the nilpotent parameter and changing the spectral frequencies. -/
set_option maxHeartbeats 600000 in
private lemma flow_separation {ι K : Type*} [AddCommGroup K] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (N : Matrix (Fin n) (Fin n) ℂ) (hn : IsNilpotent N)
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (h : K →+ ℂ) (hh : Function.Injective h)
    (hA : ∀ t, expGL (t • N) * reparamExp F r h t ∈ G) :
    ∀ (ψ : K →+ ℂ) (s t : ℂ), expGL (s • N) * reparamExp F r ψ t ∈ G := by
  obtain ⟨k, hk⟩ := hn
  let E (a : ι) := F (Pi.single a 1)
  have hF (f : ι → ℂ) : F f = ∑ a, f a • E a := by
    have hsum : ∑ a, f a • Pi.single a (1 : ℂ) = f := by
      funext a
      simp [Pi.single_apply, apply_ite, Finset.sum_ite_eq']
    conv_lhs => rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul F (f a) _
  let U := nilEncoded (K := K) k N 1 * spectralEncoded E r
  let W := spectralEncoded E (fun a => -r a) * nilEncoded (K := K) k N (-1)
  let v : Slots n → AddMonoidAlgebra (Polynomial ℂ) K :=
    Sum.elim (fun ij => U ij.1 ij.2) (fun ij => W ij.1 ij.2)
  have hv (ψ : K →+ ℂ) (s t : ℂ) :
      (fun i => expEvaluate ψ s t (v i)) = coordinates (expGL (s • N) * reparamExp F r ψ t) := by
    have hU : (expEvaluate ψ s t).mapMatrix U = (expGL (s • N)).val * (reparamExp F r ψ t).val := by
      dsimp only [U]
      rw [map_mul, expEvaluate_nilEncoded, expEvaluate_spectralEncoded,
        reparamExp_val, hF, expGL_val, exp_eq_truncatedExp N hk, one_mul]
    have hW : (expEvaluate ψ s t).mapMatrix W = (reparamExp F r ψ t).inv * (expGL (s • N)).inv := by
      dsimp only [W]
      rw [map_mul, expEvaluate_nilEncoded, expEvaluate_spectralEncoded,
        reparamExp_inv, hF, expGL_inv, ← neg_smul, exp_eq_truncatedExp N hk, neg_one_mul]
    funext i
    rcases i with ⟨a,b⟩ | ⟨a,b⟩
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) hU
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) hW
  intro ψ s t
  apply (complex_closed G hG _).2
  intro p hp
  rw [← hv]
  apply expPolynomial_separate h hh v p _ ψ s t
  intro u
  rw [hv]
  exact hp _ (hA u)


/- Extend the unit-valued map across zero. The norm curve uses it near one,
where its value is the given field element. -/
private def nonzeroUnit {K : Type*} [Field K] (z : K) : Kˣ := by
  classical
  exact if h : z = 0 then 1 else Units.mk0 z h

private lemma nonzeroUnit_map {K L : Type*} [Field K] [Field L] (e : K →+* L) (z : K) :
    Units.map e (nonzeroUnit z) = nonzeroUnit (e z) := by
  by_cases hz : z = 0
  · simp [hz, nonzeroUnit]
  · have he : e z ≠ 0 := fun h => hz (e.injective (h.trans (map_zero e).symm))
    apply Units.ext
    simp [nonzeroUnit, hz, he]

private def cocharacter {ι K : Type*} [Field K] {n : ℕ}
    (F : (ι → K) →ₐ[K] Matrix (Fin n) (Fin n) K) (m : ι → ℤ) (z : Kˣ) : GLn n K :=
  Units.map F.toRingHom (pointwiseUnit fun a => z ^ m a)

private lemma cocharacter_mem {ι K : Type*} [AddGroup K] {n : ℕ}
    (G : Subgroup (GLn n ℂ))
    (F : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (r : ι → K)
    (ψ : K →+ ℂ) (m : ι → ℤ) (hm : ∀ a, ψ (r a) = m a)
    (h : ∀ t, reparamExp F r ψ t ∈ G) (z : ℂˣ) :
    cocharacter F m z ∈ G := by
  have he : cocharacter F m z = reparamExp F r ψ (Complex.log z) := by
    apply Units.ext
    rw [reparamExp_val]
    change F (fun a => ↑(z ^ m a)) = _
    congr 1
    funext a
    rw [Units.val_zpow_eq_zpow_val, hm, Complex.exp_int_mul, Complex.exp_log z.ne_zero]
  rw [he]
  exact h _

private def normFunctions {Γ ι L : Type*} [Fintype Γ] [Field L]
    (π : Γ → Equiv.Perm ι) (m : ι → ℤ) (z : Γ → Lˣ) : (ι → L)ˣ :=
  ∏ σ, pointwiseUnit fun a => z σ ^ m ((π σ).symm a)

private lemma normFunctions_val {Γ ι L : Type*} [Fintype Γ] [Field L]
    (π : Γ → Equiv.Perm ι) (m : ι → ℤ) (z : Γ → Lˣ) (a : ι) :
    (normFunctions π m z).val a = ∏ σ, (z σ : L) ^ m ((π σ).symm a) := by
  change ((Pi.evalRingHom (fun _ : ι => L) a).toMonoidHom.comp (Units.coeHom _)) _ = _
  rw [normFunctions, map_prod]
  apply Finset.prod_congr rfl
  intro σ hσ
  exact Units.val_zpow_eq_zpow_val _ _

private lemma normFunctions_inv {Γ ι L : Type*} [Fintype Γ] [Field L]
    (π : Γ → Equiv.Perm ι) (m : ι → ℤ) (z : Γ → Lˣ) (a : ι) :
    (normFunctions π m z).inv a = ∏ σ, (z σ : L) ^ (-m ((π σ).symm a)) := by
  change ((normFunctions π m z)⁻¹).val a = _
  rw [show (normFunctions π m z)⁻¹ = normFunctions π (fun a => -m a) z from ?_, normFunctions_val]
  simp only [normFunctions, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro σ hσ
  apply Units.ext
  funext a
  exact congrArg (fun u : Lˣ => (u : L)) (zpow_neg (z σ) (m ((π σ).symm a))).symm

private lemma normScalar_derivative {Γ : Type*} [Fintype Γ]
    (w : Γ → ℂ) (m : Γ → ℤ) :
    HasDerivAt (fun t : ℂ => ∏ σ, (nonzeroUnit (1 + w σ * t) : ℂ) ^ m σ)
      (∑ σ, (m σ : ℂ) * w σ) 0 := by
  classical
  have hd (σ : Γ) :
      HasDerivAt (fun t : ℂ => (nonzeroUnit (1 + w σ * t) : ℂ) ^ m σ)
        ((m σ : ℂ) * w σ) 0 := by
    have ha : HasDerivAt (fun t : ℂ => 1 + w σ * t) (w σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (w σ)).const_add 1
    have hne : ∀ᶠ t in nhds (0 : ℂ), 1 + w σ * t ≠ 0 :=
      ha.continuousAt.eventually_ne (by simp)
    have ht : 1 + w σ * (0 : ℂ) ≠ 0 := by simp
    have hpow := (hasDerivAt_zpow (m σ) (1 + w σ * (0 : ℂ)) (Or.inl ht)).comp 0 ha
    apply HasDerivAt.congr_of_eventuallyEq (f := fun t : ℂ => (1 + w σ * t) ^ m σ)
    · simpa [Function.comp_def] using hpow
    · exact hne.mono fun t ht => by simp [nonzeroUnit, ht]
  simpa [nonzeroUnit] using HasDerivAt.fun_finsetProd (u := Finset.univ) (fun σ _ => hd σ)

/- Multiply all Galois conjugates of one cocharacter evaluated at 1 + b * t.
The conjugates commute in the algebra of functions on the roots, so their
product at a rational parameter descends to a rational point. -/
set_option maxHeartbeats 600000 in
private lemma normCurve_lie {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Algebra ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] {n : ℕ}
    (G : Subgroup (GLn n ℂ)) (hG : isQClosed G) (e : K →ₐ[ℚ] ℂ)
    (F : (ι → K) →ₐ[K] Matrix (Fin n) (Fin n) K)
    (E : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (r : ι → K) (hr : Function.Injective r)
    (π : (K ≃ₐ[ℚ] K) → Equiv.Perm ι) (hπ : ∀ σ a, r (π σ a) = σ (r a))
    (hF : ∀ (σ : K ≃ₐ[ℚ] K) (f : ι → K),
      (F f).map σ.toRingHom = F (fun a => σ (f ((π σ).symm a))))
    (hE : ∀ f : ι → K, (F f).map e.toRingHom = E (fun a => e (f a)))
    (b : K) (m : ι → ℤ) (hm : ∀ z : ℂˣ, cocharacter E m z ∈ G) :
    E (fun a => ∑ σ : K ≃ₐ[ℚ] K, (m ((π σ).symm a) : ℂ) * e (σ b)) ∈
      lieSubspace (rationalClosure (G.comap extendGL)) := by
  classical
  let zC (t : ℂ) (σ : K ≃ₐ[ℚ] K) := nonzeroUnit (1 + e (σ b) * t)
  let c (t : ℂ) : GLn n ℂ := Units.map E.toRingHom (normFunctions π m (zC t))
  let A := fun a => ∑ σ : K ≃ₐ[ℚ] K, (m ((π σ).symm a) : ℂ) * e (σ b)
  have hc : c 0 = 1 := by
    apply Units.ext
    change E (normFunctions π m (zC 0)).val = 1
    have h : (normFunctions π m (zC 0)).val = 1 := by
      funext a
      simp [normFunctions_val, zC, nonzeroUnit]
    rw [h, map_one]
  have hd : HasDerivAt (fun t => (normFunctions π m (zC t)).val) A 0 := by
    apply hasDerivAt_pi.mpr
    intro a
    simpa only [normFunctions_val, A, zC] using
      normScalar_derivative (fun σ : K ≃ₐ[ℚ] K => e (σ b)) (fun σ => m ((π σ).symm a))
  have hdi : HasDerivAt (fun t => (normFunctions π m (zC t)).inv) (-A) 0 := by
    apply hasDerivAt_pi.mpr
    intro a
    simpa only [normFunctions_inv, A, zC, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      using normScalar_derivative (fun σ : K ≃ₐ[ℚ] K => e (σ b)) (fun σ => -m ((π σ).symm a))
  let EL := E.toLinearMap.toContinuousLinearMap
  refine lieSubspace_of_rat_curve (G.comap extendGL) (E A) c hc
    (EL.hasFDerivAt.comp_hasDerivAt 0 hd) ?_ ?_
  · have hder := EL.hasFDerivAt.comp_hasDerivAt 0 hdi
    change HasDerivAt (fun t => E (normFunctions π m (zC t)).inv) (E (-A)) 0 at hder
    rwa [map_neg] at hder
  · apply Filter.Eventually.of_forall
    intro j
    let q : ℚ := ((1 + j : ℚ)⁻¹)
    let zK (σ : K ≃ₐ[ℚ] K) := nonzeroUnit (1 + σ b * algebraMap ℚ K q)
    let u : GLn n K := Units.map F.toRingHom (normFunctions π m zK)
    have hz (σ : K ≃ₐ[ℚ] K) :
        Units.map e.toRingHom (zK σ) = zC (algebraMap ℚ ℂ q) σ := by
      dsimp only [zK]
      rw [nonzeroUnit_map]
      simp [zC]
    have hu : Matrix.GeneralLinearGroup.map e.toRingHom u = c (algebraMap ℚ ℂ q) := by
      apply Units.ext
      change (F (normFunctions π m zK).val).map e.toRingHom =
        E (normFunctions π m (zC (algebraMap ℚ ℂ q))).val
      rw [hE]
      congr 1
      funext a
      simp only [normFunctions_val, map_prod]
      apply Finset.prod_congr rfl
      intro σ _
      rw [← hz]
      exact map_zpow₀ e.toRingHom _ _
    have hf (τ : K ≃ₐ[ℚ] K) : Matrix.GeneralLinearGroup.map τ.toRingHom u = u := by
      apply Units.ext
      change (F (normFunctions π m zK).val).map τ.toRingHom = F (normFunctions π m zK).val
      rw [hF]
      congr 1
      funext a
      simp only [normFunctions_val, map_prod]
      apply Fintype.prod_equiv (Equiv.mulLeft τ)
      intro σ
      have hp : (π σ).symm ((π τ).symm a) = (π (τ * σ)).symm a := by
        apply (π (τ * σ)).injective
        apply hr
        rw [hπ, Equiv.apply_symm_apply, AlgEquiv.mul_apply,
          ← hπ σ, Equiv.apply_symm_apply, ← hπ τ, Equiv.apply_symm_apply]
      have hz' : Units.map τ.toRingHom (zK σ) = zK (τ * σ) := by
        dsimp only [zK]
        rw [nonzeroUnit_map]
        simp [AlgEquiv.mul_apply]
      rw [hp]
      change τ ((zK σ : K) ^ m ((π (τ * σ)).symm a)) =
        (zK (τ * σ) : K) ^ m ((π (τ * σ)).symm a)
      rw [← hz']
      exact map_zpow₀ τ.toRingHom _ _
    obtain ⟨g, hg⟩ := map_GL_fixed u hf
    have hgc : extendGL g = c (algebraMap ℚ ℂ q) := by
      rw [← hu, ← hg, map_GL_comp]
      exact congrArg (fun f : ℚ →+* ℂ => Matrix.GeneralLinearGroup.map f g)
        e.comp_algebraMap.symm
    refine ⟨g, ?_, hgc.symm⟩
    change extendGL g ∈ G
    rw [hgc, ← hu]
    let v := cocharacter F m (nonzeroUnit (1 + b * algebraMap ℚ K q))
    have hv : Matrix.GeneralLinearGroup.map e.toRingHom v ∈ G := by
      have hv' : Matrix.GeneralLinearGroup.map e.toRingHom v =
          cocharacter E m (Units.map e.toRingHom (nonzeroUnit (1 + b * algebraMap ℚ K q))) := by
        apply Units.ext
        change (F (fun a => ↑(nonzeroUnit (1 + b * algebraMap ℚ K q) ^ m a))).map e.toRingHom =
          E (fun a => ((Units.map e.toRingHom
            (nonzeroUnit (1 + b * algebraMap ℚ K q)) : ℂˣ) ^ m a).val)
        rw [hE]
        apply congrArg E
        funext a
        simp only [Units.val_zpow_eq_zpow_val]
        exact map_zpow₀ e.toRingHom _ _
      rw [hv']
      exact hm _
    have hfac (σ : K ≃ₐ[ℚ] K) :
        Units.map F.toRingHom (pointwiseUnit (fun a => zK σ ^ m ((π σ).symm a))) =
          Matrix.GeneralLinearGroup.map σ.toRingHom v := by
      apply Units.ext
      change F (fun a => ↑(zK σ ^ m ((π σ).symm a))) =
        (F (fun a => ↑(nonzeroUnit (1 + b * algebraMap ℚ K q) ^ m a))).map σ.toRingHom
      rw [hF]
      apply congrArg F
      funext a
      simp only [Units.val_zpow_eq_zpow_val]
      have hz' : Units.map σ.toRingHom (nonzeroUnit (1 + b * algebraMap ℚ K q)) = zK σ := by
        rw [nonzeroUnit_map]
        simp [zK]
      rw [← hz']
      exact (map_zpow₀ σ.toRingHom _ _).symm
    let M : (ι → K)ˣ →* GLn n ℂ :=
      (Matrix.GeneralLinearGroup.map e.toRingHom).comp (Units.map F.toRingHom)
    change normFunctions π m zK ∈ G.comap M
    rw [normFunctions]
    apply (G.comap M).prod_mem
    intro σ _
    change Matrix.GeneralLinearGroup.map e.toRingHom (Units.map F.toRingHom
      (pointwiseUnit fun a => zK σ ^ m ((π σ).symm a))) ∈ G
    rw [hfac]
    exact map_GL_mem_of_aut G hG e v hv σ


section
open Polynomial
private lemma aeval_eq_of_eval_eq_on {ι K T : Type*} [Field K] [Ring T] [Algebra K T]
    (S : T) (s : Finset ι) (r : ι → K) (hr : Function.Injective r)
    (hS : aeval S (Lagrange.nodal s r) = 0)
    (p q : K[X]) (h : ∀ a ∈ s, p.eval (r a) = q.eval (r a)) :
    aeval S p = aeval S q := by
  have hd : Lagrange.nodal s r ∣ p - q := by
    rw [Lagrange.nodal_eq]
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      exact pairwise_coprime_X_sub_C (s := r) hr hab
    · intro a ha
      exact dvd_iff_isRoot.mpr (by simp [IsRoot, h a ha])
  obtain ⟨u, hu⟩ := hd
  have hm := congrArg (aeval S : K[X] →ₐ[K] T) hu
  simpa [hS, sub_eq_zero] using hm

/- Functional calculus on the simple roots of an annihilating polynomial. -/
private def spectralAlg {ι K T : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [Ring T] [Algebra K T] (S : T) (r : ι → K) (hr : Function.Injective r)
    (hS : aeval S (Lagrange.nodal Finset.univ r) = 0) :
    (ι → K) →ₐ[K] T where
  toFun f := aeval S (Lagrange.interpolate Finset.univ r f)
  map_zero' := by simp
  map_add' f g := by rw [LinearMap.map_add, map_add]
  map_one' := by
    conv_rhs => rw [← map_one (aeval S : K[X] →ₐ[K] T)]
    apply aeval_eq_of_eval_eq_on S _ r hr hS
    intro a ha
    rw [Lagrange.eval_interpolate_at_node _ hr.injOn ha, eval_one, Pi.one_apply]
  map_mul' f g := by
    rw [← map_mul]
    apply aeval_eq_of_eval_eq_on S _ r hr hS
    intro a ha
    simp only [Polynomial.eval_mul, Lagrange.eval_interpolate_at_node _ hr.injOn ha, Pi.mul_apply]
  commutes' k := by
    change aeval S (Lagrange.interpolate Finset.univ r (fun _ => k)) = algebraMap K T k
    rw [← aeval_C S k]
    apply aeval_eq_of_eval_eq_on S _ r hr hS
    intro a ha
    rw [Lagrange.eval_interpolate_at_node _ hr.injOn ha, Polynomial.eval_C]

private lemma spectralAlg_roots {ι K T : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [Ring T] [Algebra K T] (S : T) (r : ι → K) (hr : Function.Injective r)
    (hS : aeval S (Lagrange.nodal Finset.univ r) = 0) : spectralAlg S r hr hS r = S := by
  change aeval S (Lagrange.interpolate Finset.univ r r) = S
  conv_rhs => rw [← aeval_X (R := K) S]
  apply aeval_eq_of_eval_eq_on S _ r hr hS
  intro a ha
  rw [Lagrange.eval_interpolate_at_node _ hr.injOn ha, Polynomial.eval_X]

private lemma nodal_map {ι K L : Type*} [Field K] [Field L]
    (e : K →+* L) (s : Finset ι) (r : ι → K) :
    (Lagrange.nodal s r).map e = Lagrange.nodal s (e ∘ r) := by
  simp [Lagrange.nodal_eq, Polynomial.map_prod]

private lemma nodal_eq_of_split {K : Type*} [Field K] [DecidableEq K]
    (p : K[X]) (hm : p.Monic) (hs : p.Splits) (hsep : p.Separable) :
    Lagrange.nodal (Finset.univ : Finset p.roots.toFinset) Subtype.val = p := by
  rw [Lagrange.nodal_eq]
  change (∏ a : p.roots.toFinset, (Polynomial.X - Polynomial.C a.val)) = _
  rw [Finset.prod_coe_sort p.roots.toFinset (fun a => Polynomial.X - Polynomial.C a)]
  conv_rhs => rw [hs.eq_prod_roots_of_monic hm]
  change (p.roots.dedup.map (fun a => Polynomial.X - Polynomial.C a)).prod = _
  rw [Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]

private lemma spectralAlg_map {ι K L : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] {n : ℕ}
    (e : K →+* L) (S : Matrix (Fin n) (Fin n) K)
    (r : ι → K) (s : ι → L) (hr : Function.Injective r) (hs : Function.Injective s)
    (π : ι ≃ ι) (hπ : ∀ a, s (π a) = e (r a))
    (hS : aeval S (Lagrange.nodal Finset.univ r) = 0)
    (hSe : aeval (S.map e) (Lagrange.nodal Finset.univ s) = 0) (f : ι → K) :
    (spectralAlg S r hr hS f).map e =
      spectralAlg (S.map e) s hs hSe (fun a => e (f (π.symm a))) := by
  change e.mapMatrix (aeval S (Lagrange.interpolate Finset.univ r f)) =
    aeval (S.map e) (Lagrange.interpolate Finset.univ s (fun a => e (f (π.symm a))))
  have he := map_aeval_eq_aeval_map (φ := e)
    (ψ := (e.mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) L))
    (by ext k i j; by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h])
    (Lagrange.interpolate Finset.univ r f) S
  rw [he]
  apply aeval_eq_of_eval_eq_on (S.map e) _ s hs hSe
  intro a ha
  rw [Lagrange.eval_interpolate_at_node _ hs.injOn ha]
  conv_lhs => rw [← π.apply_symm_apply a, hπ, eval_map_apply,
    Lagrange.eval_interpolate_at_node _ hr.injOn (Finset.mem_univ _)]

private lemma nodal_annihilates_map {ι K L : Type*} [Fintype ι] [Field K] [Field L]
    {n : ℕ} (e : K →+* L) (S : Matrix (Fin n) (Fin n) K) (r : ι → K)
    (hS : aeval S (Lagrange.nodal Finset.univ r) = 0) :
    aeval (S.map e) (Lagrange.nodal Finset.univ (e ∘ r)) = 0 := by
  have he := map_aeval_eq_aeval_map (φ := e)
    (ψ := (e.mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) L))
    (by ext k i j; by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h])
    (Lagrange.nodal Finset.univ r) S
  rw [hS, map_zero, nodal_map] at he
  exact he.symm

private lemma spectralAlg_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (r : ι → ℂ) (hr : Function.Injective r)
    (hS : aeval S (Lagrange.nodal Finset.univ r) = 0) (t : ℂ) :
    spectralAlg S r hr hS (fun a => Complex.exp (t * r a)) = NormedSpace.exp (t • S) := by
  let F := spectralAlg S r hr hS
  have hF : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have ht : F (t • r) = t • S := by rw [map_smul, spectralAlg_roots]
  have he := NormedSpace.map_exp F hF (t • r)
  change F (fun a => Complex.exp (t * r a)) = _
  have hpoint : (fun a => Complex.exp (t * r a)) = NormedSpace.exp (t • r) := by
    funext a
    let E : (ι → ℂ) →+* ℂ := Pi.evalRingHom _ a
    have hE : Continuous E := continuous_apply a
    exact ((NormedSpace.map_exp E hE (t • r)).trans
      (congrFun Complex.exp_eq_exp_ℂ (t * r a)).symm).symm
  exact (congrArg F hpoint).trans (he.trans (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
    NormedSpace.exp M) ht))

private lemma minpoly_annihilates_map {K : Type*} [Field K] [Algebra ℚ K]
    {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) :
    aeval (S.map (algebraMap ℚ K)) ((minpoly ℚ S).map (algebraMap ℚ K)) = 0 := by
  have he := map_aeval_eq_aeval_map (φ := algebraMap ℚ K)
    (ψ := ((algebraMap ℚ K).mapMatrix :
      Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) K))
    (by ext k i j; by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h])
    (minpoly ℚ S) S
  rw [minpoly.aeval, map_zero] at he
  exact he.symm


end

section
open Polynomial
private lemma rational_jordan_decomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    ∃ N S : Matrix (Fin n) (Fin n) ℚ, IsNilpotent N ∧ Commute N S ∧ A = N + S ∧
      (minpoly ℚ S).Separable := by
  let e : Matrix (Fin n) (Fin n) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin n → ℚ) :=
    Matrix.toLinAlgEquiv'
  obtain ⟨N, hN, S, hS, hn, hs, ha⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := e A)
  have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hS
    (Algebra.commute_of_mem_adjoin_self hN).symm
  refine ⟨e.symm N, e.symm S, hn.map e.symm, hc.map e.symm, ?_, ?_⟩
  · apply e.injective
    rwa [map_add, e.apply_symm_apply, e.apply_symm_apply]
  · rw [← minpoly.algHom_eq e.toAlgHom e.injective, AlgEquiv.coe_algHom, e.apply_symm_apply]
    exact PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree


end

/- Scale each rational basis coordinate to take integer values on the roots.
The associated cocharacters give norm-curve tangents. Summing those
tangents with the scaling undone recovers the spectrum times the Galois degree. -/
set_option maxHeartbeats 700000 in
private lemma spectral_lie_of_reparam {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Algebra ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] {n : ℕ}
    (G : Subgroup (GLn n ℂ)) (hG : isQClosed G) (e : K →ₐ[ℚ] ℂ)
    (F : (ι → K) →ₐ[K] Matrix (Fin n) (Fin n) K)
    (E : (ι → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (r : ι → K) (hr : Function.Injective r)
    (π : (K ≃ₐ[ℚ] K) → Equiv.Perm ι) (hπ : ∀ σ a, r (π σ a) = σ (r a))
    (hF : ∀ (σ : K ≃ₐ[ℚ] K) (f : ι → K),
      (F f).map σ.toRingHom = F (fun a => σ (f ((π σ).symm a))))
    (hE : ∀ f : ι → K, (F f).map e.toRingHom = E (fun a => e (f a)))
    (h : ∀ (ψ : K →+ ℂ) t, reparamExp E r ψ t ∈ G) :
    E (e ∘ r) ∈ lieSubspace (rationalClosure (G.comap extendGL)) := by
  classical
  let J := Fin (Module.finrank ℚ K)
  let b : Module.Basis J ℚ K := Module.finBasis ℚ K
  choose d hd m hm using (fun j : J => clear_rat_denominators (fun a => b.coord j (r a)))
  let ψ (j : J) : K →+ ℂ :=
    { toFun := fun x => algebraMap ℚ ℂ (d j * b.coord j x)
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add] }
  have hψ (j : J) (a : ι) : ψ j (r a) = m j a := by
    change algebraMap ℚ ℂ (d j * b.coord j (r a)) = _
    rw [hm j a, map_intCast]
  let L := lieSubspace (rationalClosure (G.comap extendGL))
  let A (j : J) (a : ι) :=
    ∑ σ : K ≃ₐ[ℚ] K, (m j ((π σ).symm a) : ℂ) * e (σ (b j))
  have hA (j : J) : E (A j) ∈ L :=
    normCurve_lie G hG e F E r hr π hπ hF hE (b j) (m j)
      (fun z => cocharacter_mem G E r (ψ j) (m j) (hψ j) (h (ψ j)) z)
  let f := algebraMap ℚ ℂ
  let c : ℂ := Fintype.card (K ≃ₐ[ℚ] K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (∑ j : J, (f (d j))⁻¹ • A j) = c • (e ∘ r) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A, Finset.mul_sum,
      Function.comp_apply]
    rw [Finset.sum_comm]
    have hsum (σ : K ≃ₐ[ℚ] K) :
        (∑ j : J, (f (d j))⁻¹ * ((m j ((π σ).symm a) : ℂ) * e (σ (b j)))) =
          e (r a) := by
      have hroot : σ (r ((π σ).symm a)) = r a := by rw [← hπ, Equiv.apply_symm_apply]
      have hb := congrArg (fun x : K => e (σ x)) (b.sum_repr (r ((π σ).symm a)))
      simp only [Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes, AlgHom.commutes, hroot] at hb
      rw [← hb]
      apply Finset.sum_congr rfl
      intro j hj
      have hh := hψ j ((π σ).symm a)
      change f (d j * b.coord j (r ((π σ).symm a))) = _ at hh
      rw [map_mul] at hh
      have hne : f (d j) ≠ 0 := by simpa using f.injective.ne (hd j)
      rw [← hh, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rfl
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
  have hsum : E (∑ j : J, (f (d j))⁻¹ • A j) ∈ L := by
    rw [map_sum]
    exact L.sum_mem fun j _ => by rw [map_smul]; exact L.smul_mem _ (hA j)
  rw [heq, map_smul] at hsum
  have hx := L.smul_mem c⁻¹ hsum
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hx

section
open Polynomial

private def rootsPerm {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq K]
    (p : ℚ[X]) (hp : p ≠ 0) (σ : K ≃ₐ[ℚ] K) :
    Equiv.Perm (p.map (algebraMap ℚ K)).roots.toFinset :=
  σ.toEquiv.subtypeEquiv (fun a => by
    have hp' := (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).2 hp
    have hm : ((p.map (algebraMap ℚ K)).map σ.toRingHom) = p.map (algebraMap ℚ K) := by
      rw [Polynomial.map_map]
      congr 1
      exact σ.toAlgHom.comp_algebraMap
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp', Polynomial.IsRoot]
    change (p.map (algebraMap ℚ K)).eval a = 0 ↔
      (p.map (algebraMap ℚ K)).eval (σ.toRingHom a) = 0
    conv_rhs => rw [← hm, Polynomial.eval_map_apply]
    exact (map_eq_zero_iff σ σ.injective).symm)

private lemma expGL_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : Commute A B) :
    expGL (A + B) = expGL A * expGL B := by
  apply Units.ext
  change (expGL (A + B)).val = (expGL A).val * (expGL B).val
  simp only [expGL_val, Matrix.exp_add_of_commute A B h]

set_option maxHeartbeats 1000000 in
private lemma jordan_rational_flow {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (N S : Matrix (Fin n) (Fin n) ℚ) (hn : IsNilpotent N) (hc : Commute N S)
    (hs : (minpoly ℚ S).Separable)
    (hA : ∀ t : ℂ, expGL (t • (N + S).map (algebraMap ℚ ℂ)) ∈ G) :
    ∀ t : ℂ, expGL (t • (N + S).map (algebraMap ℚ ℂ)) ∈ rationalClosure (G.comap extendGL) := by
  classical
  let p := minpoly ℚ S
  let K := p.SplittingField
  letI : IsSplittingField ℚ K p := Polynomial.IsSplittingField.splittingField p
  letI : IsGalois ℚ K := IsGalois.of_separable_splitting_field (E := K) (p := p) hs
  letI : FiniteDimensional ℚ K := inferInstanceAs (FiniteDimensional ℚ p.SplittingField)
  let _ : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let pK := p.map (algebraMap ℚ K)
  let ι := pK.roots.toFinset
  let r : ι → K := Subtype.val
  let SK := S.map (algebraMap ℚ K)
  let SC := SK.map e.toRingHom
  let NC := N.map (algebraMap ℚ ℂ)
  have hSC : SC = S.map (algebraMap ℚ ℂ) := by
    ext i j
    exact e.commutes (S i j)
  have hp : p.Monic := minpoly.monic (IsIntegral.of_finite ℚ S)
  have hnodal : Lagrange.nodal Finset.univ r = pK :=
    nodal_eq_of_split pK (hp.map _) (Polynomial.SplittingField.splits p) (hs.map)
  have hSK : aeval SK (Lagrange.nodal Finset.univ r) = 0 := by
    rw [hnodal]
    exact minpoly_annihilates_map S
  have hSc : aeval SC (Lagrange.nodal Finset.univ (e ∘ r)) = 0 :=
    nodal_annihilates_map e.toRingHom SK r hSK
  have hr : Function.Injective r := Subtype.val_injective
  let F := spectralAlg SK r hr hSK
  let E := spectralAlg SC (e ∘ r) (e.injective.comp hr) hSc
  let π (σ : K ≃ₐ[ℚ] K) : Equiv.Perm ι := rootsPerm p hp.ne_zero σ
  have hπ (σ : K ≃ₐ[ℚ] K) (a : ι) : r (π σ a) = σ (r a) := rfl
  have hF (σ : K ≃ₐ[ℚ] K) (f : ι → K) :
      (F f).map σ.toRingHom = F (fun a => σ (f ((π σ).symm a))) := by
    have hfix : SK.map σ.toRingHom = SK := by
      ext i j
      exact σ.commutes (S i j)
    have hSK' : aeval (SK.map σ.toRingHom) (Lagrange.nodal Finset.univ r) = 0 := by
      rw [hfix]
      exact hSK
    refine (spectralAlg_map σ.toRingHom SK r r hr hr (π σ) (hπ σ) hSK hSK' f).trans ?_
    change aeval (SK.map σ.toRingHom)
        (Lagrange.interpolate Finset.univ r (fun a => σ (f ((π σ).symm a)))) =
      aeval SK (Lagrange.interpolate Finset.univ r (fun a => σ (f ((π σ).symm a))))
    rw [hfix]
  have hE (f : ι → K) : (F f).map e.toRingHom = E (fun a => e (f a)) :=
    spectralAlg_map e.toRingHom SK r (e ∘ r) hr (e.injective.comp hr)
      (.refl _) (fun _ => rfl) hSK hSc f
  have he (t : ℂ) : reparamExp E r e.toAddMonoidHom t = expGL (t • SC) := by
    apply Units.ext
    rw [reparamExp_val, expGL_val]
    change E (fun a => Complex.exp (e (r a) * t)) = NormedSpace.exp (t • SC)
    simpa only [Function.comp_apply, mul_comm t] using
      spectralAlg_exp SC (e ∘ r) (e.injective.comp hr) hSc t
  have hA' (t : ℂ) : expGL (t • NC) * reparamExp E r e.toAddMonoidHom t =
      expGL (t • (N + S).map (algebraMap ℚ ℂ)) := by
    rw [he, hSC, ← expGL_add, ← smul_add]
    · congr 1
      apply congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => t • M)
      exact (map_add (algebraMap ℚ ℂ).mapMatrix N S).symm
    · exact ((hc.map (algebraMap ℚ ℂ).mapMatrix).smul_left t).smul_right t
  have hsep := flow_separation G hG NC (hn.map (algebraMap ℚ ℂ).mapMatrix) E r
    e.toAddMonoidHom e.injective fun t => by rw [hA']; exact hA t
  have hN (t : ℂ) : expGL (t • NC) ∈ G := by
    simpa only [reparamExp_zero, mul_one] using hsep 0 t 0
  have hT (ψ : K →+ ℂ) (t : ℂ) : reparamExp E r ψ t ∈ G := by
    simpa only [zero_smul, expGL_zero, one_mul] using hsep ψ 0 t
  have hLie := spectral_lie_of_reparam G hG e F E r hr π hπ hF hE hT
  have hSLie : SC ∈ lieSubspace (rationalClosure (G.comap extendGL)) :=
    spectralAlg_roots SC (e ∘ r) (e.injective.comp hr) hSc ▸ hLie
  intro t
  rw [← hA' t]
  apply (rationalClosure (G.comap extendGL)).mul_mem (nilpotent_rational_flow G N hn hN t)
  rw [he]
  exact (mem_lieSubspace _ (rationalClosure_closed (G.comap extendGL)) SC).mp hSLie t

end


end

private lemma rational_flow {n : ℕ} (G : Subgroup (GLn n ℂ)) (hG : isQClosed G)
    (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ G) :
    ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ rationalClosure (G.comap extendGL) := by
  obtain ⟨N, S, hn, hc, ha, hs⟩ := rational_jordan_decomposition A
  rw [ha] at hA ⊢
  exact jordan_rational_flow G hG N S hn hc hs hA

end
end OMA

open OMA OMA.S_mo_140239 in
theorem OMA.solution : type_of% @OMA.S_mo_140239.main := by
  intro n V
  let G := mumfordTate V
  let Q := mumfordTateQPoints V
  let H := rationalClosure Q
  have hH : isQClosed H := rationalClosure_closed Q
  have hG : isQClosed G := MT_closed V
  have hr (A : Matrix (Fin n) (Fin n) ℚ)
      (hA : ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ G) :
      ∀ t : ℂ, expGL (t • A.map (algebraMap ℚ ℂ)) ∈ H :=
    rational_flow G hG A hA
  have hh : hodgeImage V ⊆ H := by
    intro g hg
    obtain ⟨t, s, rfl⟩ := hodgeImage_factor V g hg
    exact H.mul_mem
      (flow_descends G H hG hH hr _ (fun u => hodge_subset_MT V (hodgeImage_exp_first V u)) t)
      (flow_descends G H hG hH hr _ (fun u => hodge_subset_MT V (hodgeImage_exp_second V u)) s)
  have hGH : G ≤ H := iInf_le (fun K : {K : Subgroup (GLn n ℂ) // isQClosed K ∧ hodgeImage V ⊆ K} =>
      K.val) ⟨H, hH, hh⟩
  apply le_antisymm
  · intro f hf
    exact (mem_vanishing _ _).2 fun g hg => (mem_rationalClosure Q g).1 (hGH hg) f hf
  · intro f hf
    apply (mem_vanishing _ _).2
    intro g hg
    apply (algebraMap ℚ ℂ).injective
    rw [← evalAt_extends, map_zero]
    exact (mem_vanishing _ _).1 hf (extendGL g) hg
