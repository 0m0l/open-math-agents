import OMAStatements.S_mo_479986
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Solution to MathOverflow 479986

We prove that for every complete non-archimedean field `K` of mixed characteristic `(0, p)` and
every polyradius `ρ = (ρ₁, ..., ρₙ) ∈ (ℝ_{>0})^n` (not necessarily in `√|Kˣ|`), every finite
projective module `P` over the non-strict Berkovich polydisc algebra
`K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩` is free:

1. Self-contained Suslin monic patching, stably-free cancellation, and finite free resolution
   calculus (including Schanuel's lemma, Horseshoe lemma, and universe-polymorphic reduction).
2. Ultrametric Banach `K`-algebra structure, Gauss norm, Weierstrass division, and Weierstrass
   preparation on `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩`.
3. Odd-dyadic strict polyradii `ρᵢ = ‖ϖ‖^(aᵢ / 2^(M+i))` (`aᵢ` odd) and isometric Nagata
   automorphisms directly over `K` (without passing to any field extension).
4. Joint induction for odd-dyadic polydisc algebras establishing unimodular-row completion,
   Noetherianity, Banach open-mapping closedness of submodules and slicewise exactness of
   base-changed finite free resolutions, and finite free resolutions via the characteristic exact
   sequence.
5. Reduction from arbitrary non-strict polyradii `ρ ∈ (ℝ_{>0})^n` to overconvergent odd-dyadic
   polyradii `σ ≥ ρ` (with uniformizer `p`, `0 < ‖(p : K)‖ < 1`) via polynomial truncation of an
   idempotent presentation matrix, ultrametric Newton idempotent refinement `F ↦ 3 F² - 2 F³`,
   and unit conjugacy in `M_m(K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩)`.
-/

namespace Mo479986Proof

universe u v

section SuslinAndFFR

open Polynomial Matrix

/-- A vector `v : Fin r → R` is unimodular if its entries generate the unit ideal. -/
private def IsUnimodular {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R) : Prop :=
  ∃ w : Fin r → R, ∑ i, w i * v i = 1

/-- Two vectors `u, v : Fin r → R` are `GL_r(R)`-equivalent if `M.val *ᵥ u = v` for some
`M : GL (Fin r) R`. -/
private def GLEquiv {R : Type*} [CommRing R] {r : ℕ} (u v : Fin r → R) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin r) R, (M : Matrix (Fin r) (Fin r) R) *ᵥ u = v

private lemma glEquiv_refl {R : Type*} [CommRing R] {r : ℕ} (u : Fin r → R) : GLEquiv u u :=
  ⟨1, one_mulVec u⟩

private lemma glEquiv_symm {R : Type*} [CommRing R] {r : ℕ} {u v : Fin r → R}
    (h : GLEquiv u v) : GLEquiv v u := by
  rcases h with ⟨M, rfl⟩
  refine ⟨M⁻¹, ?_⟩
  rw [mulVec_mulVec]
  change ((M⁻¹ * M : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) *ᵥ u = u
  rw [inv_mul_cancel]; exact one_mulVec u

private lemma glEquiv_trans {R : Type*} [CommRing R] {r : ℕ} {u v w : Fin r → R}
    (h1 : GLEquiv u v) (h2 : GLEquiv v w) : GLEquiv u w := by
  rcases h1 with ⟨M₁, rfl⟩
  rcases h2 with ⟨M₂, rfl⟩
  exact ⟨M₂ * M₁, (mulVec_mulVec _ _ _).symm⟩

private lemma isUnimodular_of_glEquiv {R : Type*} [CommRing R] {r : ℕ} {u v : Fin r → R}
    (hu : IsUnimodular u) (h : GLEquiv u v) : IsUnimodular v := by
  rcases hu with ⟨w, hw⟩
  rcases h with ⟨M, rfl⟩
  refine ⟨vecMul w (↑(M⁻¹) : Matrix (Fin r) (Fin r) R), ?_⟩
  change dotProduct (vecMul w (↑(M⁻¹) : Matrix (Fin r) (Fin r) R))
    ((M : Matrix (Fin r) (Fin r) R) *ᵥ u) = 1
  rw [dotProduct_mulVec, vecMul_vecMul]
  have hinv : (↑(M⁻¹) : Matrix (Fin r) (Fin r) R) * (M : Matrix (Fin r) (Fin r) R) = 1 :=
    congrArg Units.val (inv_mul_cancel M)
  rw [hinv, vecMul_one]; exact hw

/-- Fast ring-homomorphism pushforward on `GL (Fin r)` (transparent `val = φ.mapMatrix G.val`). -/
private def glMap {R S : Type*} [CommRing R] [CommRing S] {r : ℕ} (φ : R →+* S) :
    Matrix.GeneralLinearGroup (Fin r) R →* Matrix.GeneralLinearGroup (Fin r) S where
  toFun G :=
    { val := φ.mapMatrix G.val
      inv := φ.mapMatrix G.inv
      val_inv := by rw [← map_mul, G.val_inv, map_one]
      inv_val := by rw [← map_mul, G.inv_val, map_one] }
  map_one' := Units.ext (map_one φ.mapMatrix)
  map_mul' G₁ G₂ := Units.ext (map_mul φ.mapMatrix G₁.val G₂.val)

private def transvGL {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup (Fin r) R where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by
    change (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c)) = 1
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    change (1 + Matrix.single i j (-c)) * (1 + Matrix.single i j c) = 1
    rw [add_mul, one_mul, mul_add, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

private lemma transvGL_mulVec {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (c : R) (v : Fin r → R) :
    (transvGL i j hij c : Matrix (Fin r) (Fin r) R) *ᵥ v =
      Function.update v i (v i + c * v j) := by
  ext k
  change ((1 + Matrix.single i j c) *ᵥ v) k = _
  rw [add_mulVec, one_mulVec, Pi.add_apply, mulVec, dotProduct]
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self, Finset.sum_eq_single j
      (fun l _ hlj => by rw [Matrix.single_apply, if_neg (fun h => hlj h.2.symm), zero_mul])
      (fun hj => absurd (Finset.mem_univ j) hj), Matrix.single_apply, if_pos ⟨rfl, rfl⟩]
  · rw [Function.update_of_ne hki, Finset.sum_eq_zero
      (fun l _ => by rw [Matrix.single_apply, if_neg (fun h => hki h.1.symm), zero_mul]), add_zero]

private lemma sum_pair_eq {α : Type*} [AddCommMonoid α] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (f : Fin r → α) (hz : ∀ m, m ≠ i → m ≠ j → f m = 0) :
    ∑ m : Fin r, f m = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.sum_eq_zero (fun m hm => hz m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      (Finset.mem_erase.mp hm).1), add_zero]

/-- Block `SL_2` unit on indices `i ≠ j` given `a * x + b * y = 1`. -/
private def sl2GL {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (a b x y : R) (h : a * x + b * y = 1) : Matrix.GeneralLinearGroup (Fin r) R where
  val := fun k l =>
    if k = i then (if l = i then a else if l = j then b else 0)
    else if k = j then (if l = i then -y else if l = j then x else 0)
    else if k = l then 1 else 0
  inv := fun k l =>
    if k = i then (if l = i then x else if l = j then -b else 0)
    else if k = j then (if l = i then y else if l = j then a else 0)
    else if k = l then 1 else 0
  val_inv := by
    ext k l
    change ∑ m : Fin r, _ = (1 : Matrix (Fin r) (Fin r) R) k l
    rw [Matrix.one_apply]
    have hji : j ≠ i := hij.symm
    by_cases hki : k = i
    · rw [hki, sum_pair_eq i j hij _ (fun m hmi hmj => by simp [hmi, hmj])]
      by_cases hli : l = i
      · rw [hli]; simp [hji, h]
      · by_cases hlj : l = j
        · rw [hlj]; simp [hij, hji]; ring
        · simp [hli, hlj, Ne.symm hli]
    · by_cases hkj : k = j
      · rw [hkj, sum_pair_eq i j hij _ (fun m hmi hmj => by simp [hji, hmi, hmj])]
        by_cases hli : l = i
        · rw [hli]; simp [hji]; ring
        · by_cases hlj : l = j
          · rw [hlj]; simp [hji]; linear_combination h
          · simp [hji, hli, hlj, Ne.symm hlj]
      · rw [Finset.sum_eq_single k
          (fun m _ hmk => by simp [hki, hkj, Ne.symm hmk])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp [hki, hkj]
  inv_val := by
    ext k l
    change ∑ m : Fin r, _ = (1 : Matrix (Fin r) (Fin r) R) k l
    rw [Matrix.one_apply]
    have hji : j ≠ i := hij.symm
    by_cases hki : k = i
    · rw [hki, sum_pair_eq i j hij _ (fun m hmi hmj => by simp [hmi, hmj])]
      by_cases hli : l = i
      · rw [hli]; simp [hji]; linear_combination h
      · by_cases hlj : l = j
        · rw [hlj]; simp [hij, hji]; ring
        · simp [hli, hlj, Ne.symm hli]
    · by_cases hkj : k = j
      · rw [hkj, sum_pair_eq i j hij _ (fun m hmi hmj => by simp [hji, hmi, hmj])]
        by_cases hli : l = i
        · rw [hli]; simp [hji]; ring
        · by_cases hlj : l = j
          · rw [hlj]; simp [hji]; linear_combination h
          · simp [hji, hli, hlj, Ne.symm hlj]
      · rw [Finset.sum_eq_single k
          (fun m _ hmk => by simp [hki, hkj, Ne.symm hmk])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp [hki, hkj]

/-- Standard first basis vector `e₀ = (1, 0, ..., 0)`. -/
private def stdE0 (R : Type*) [CommRing R] {r : ℕ} (hr : 0 < r) : Fin r → R :=
  fun i => if i = ⟨0, hr⟩ then 1 else 0

/-- If `v i₀` is a unit, then `v` is `GL_r(R)`-equivalent to `stdE0 R hr`. -/
private lemma glEquiv_stdE0_of_eq_one {R : Type*} [CommRing R] {r : ℕ} (hr : 0 < r)
    (v : Fin r → R) (hv : v ⟨0, hr⟩ = 1) : GLEquiv v (stdE0 R hr) := by
  suffices ∀ (s : Finset (Fin r)),
      (∀ i, i ∉ s → i ≠ ⟨0, hr⟩ → v i = 0) → GLEquiv v (stdE0 R hr) by
    exact this (Finset.univ.erase ⟨0, hr⟩) (fun i hi h0 =>
      absurd (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩) hi)
  intro s
  induction s using Finset.induction_on generalizing v with
  | empty =>
    intro hz
    have heq : v = stdE0 R hr := by
      ext i; simp only [stdE0]
      by_cases hi : i = ⟨0, hr⟩
      · rw [hi, hv, if_pos rfl]
      · rw [if_neg hi, hz i (Finset.notMem_empty i) hi]
    rw [heq]; exact glEquiv_refl _
  | @insert j s hjs ih =>
    intro hz
    by_cases hj0 : j = ⟨0, hr⟩
    · exact ih v hv (fun i hi h0 => hz i
        (fun hm => (Finset.mem_insert.mp hm).elim (fun h => h0 (h.trans hj0)) hi) h0)
    · let v' := Function.update v j (v j + (-v j) * v ⟨0, hr⟩)
      have hstep : GLEquiv v v' := ⟨transvGL j ⟨0, hr⟩ hj0 (-v j), transvGL_mulVec _ _ _ _ _⟩
      refine glEquiv_trans hstep (ih v' ?_ ?_)
      · simp [v', Function.update_of_ne (Ne.symm hj0), hv]
      · intro i hi h0
        by_cases hij : i = j
        · subst hij; simp [v', hv]
        · simp [v', Function.update_of_ne hij]
          exact hz i (fun hm => (Finset.mem_insert.mp hm).elim hij hi) h0

private lemma glEquiv_of_two_unimod {R : Type*} [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → R) {a b : R}
    (hab : a * v ⟨0, by omega⟩ + b * v ⟨1, by omega⟩ = 1) :
    GLEquiv v (stdE0 R (by omega)) := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let M := sl2GL i0 i1 h01 a b (v i0) (v i1) hab
  have hM0 : ((M : Matrix (Fin r) (Fin r) R) *ᵥ v) i0 = 1 := by
    change ∑ m : Fin r, _ = 1
    rw [sum_pair_eq i0 i1 h01 _ (fun m hm0 hm1 => by simp [M, sl2GL, hm0, hm1])]
    simp [M, sl2GL, h01.symm]; exact hab
  exact glEquiv_trans ⟨M, rfl⟩ (glEquiv_stdE0_of_eq_one (by omega) _ hM0)

/-- Lifting Euclidean row operations on coordinates `1, ..., r - 1` from `(R / 𝔪)[X]` to `R[X]`,
preserving coordinate `0` and collapsing `map π (v 1), ..., map π (v (r - 1))` into coordinate `1`
with zeros in coordinates `2, ..., r - 1`. -/
private lemma lift_euclid_tail {R : Type*} [CommRing R] [IsLocalRing R]
    {r : ℕ} (hr : 3 ≤ r) (v : Fin r → R[X]) :
    ∃ v' : Fin r → R[X], GLEquiv v v' ∧ v' ⟨0, by omega⟩ = v ⟨0, by omega⟩ ∧
      (∀ j : Fin r, 2 ≤ j.1 → Polynomial.map (IsLocalRing.residue R) (v' j) = 0) ∧
      Ideal.span ({Polynomial.map (IsLocalRing.residue R) (v' ⟨1, by omega⟩)} :
        Set (IsLocalRing.ResidueField R)[X]) =
        Ideal.span (Set.range fun j : Fin (r - 1) =>
          Polynomial.map (IsLocalRing.residue R) (v ⟨j.1 + 1, by omega⟩)) := by
  classical
  let k := IsLocalRing.ResidueField R
  let π : R →+* k := IsLocalRing.residue R
  have hsurj : Function.Surjective (Polynomial.map π) :=
    Polynomial.map_surjective π Ideal.Quotient.mk_surjective
  have hpair : ∀ (w : Fin r → R[X]) (i j : Fin r), i ≠ j →
      ∃ w' : Fin r → R[X], GLEquiv w w' ∧
        (∀ l, l ≠ i → l ≠ j → w' l = w l) ∧
        Polynomial.map π (w' j) = 0 ∧
        Ideal.span ({Polynomial.map π (w' i)} : Set k[X]) =
          Ideal.span ({Polynomial.map π (w i), Polynomial.map π (w j)} : Set k[X]) := by
    intro w i j hij
    suffices ∀ (n : ℕ) (w : Fin r → R[X]),
        (Polynomial.map π (w j)).natDegree ≤ n →
        ∃ w' : Fin r → R[X], GLEquiv w w' ∧
          (∀ l, l ≠ i → l ≠ j → w' l = w l) ∧
          Polynomial.map π (w' j) = 0 ∧
          Ideal.span ({Polynomial.map π (w' i)} : Set k[X]) =
            Ideal.span ({Polynomial.map π (w i), Polynomial.map π (w j)} : Set k[X]) from
      this _ w le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hle
      by_cases hwj : Polynomial.map π (w j) = 0
      · exact ⟨w, glEquiv_refl w, fun _ _ _ => rfl, hwj, by simp [hwj]⟩
      · let fi : k[X] := Polynomial.map π (w i)
        let fj : k[X] := Polynomial.map π (w j)
        let qbar : k[X] := fi / fj
        obtain ⟨q, hq⟩ := hsurj qbar
        let w1 := Function.update w i (w i + (-q) * w j)
        let w2 := Function.update w1 i (w1 i + 1 * w1 j)
        let w3 := Function.update w2 j (w2 j + (-1) * w2 i)
        let w4 := Function.update w3 i (w3 i + 1 * w3 j)
        have hstep14 : GLEquiv w w4 :=
          glEquiv_trans ⟨transvGL i j hij (-q), transvGL_mulVec _ _ _ _ _⟩ <|
          glEquiv_trans ⟨transvGL i j hij 1, transvGL_mulVec _ _ _ _ _⟩ <|
          glEquiv_trans ⟨transvGL j i hij.symm (-1), transvGL_mulVec _ _ _ _ _⟩
            ⟨transvGL i j hij 1, transvGL_mulVec _ _ _ _ _⟩
        have hw1j : w1 j = w j := Function.update_of_ne hij.symm _ _
        have hw4i : w4 i = w j := by
          simp only [w4, w3, w2, Function.update_self, Function.update_of_ne hij,
            Function.update_of_ne hij.symm, hw1j]; ring
        have hw4j : w4 j = -w1 i := by
          simp only [w4, w3, w2, Function.update_self, Function.update_of_ne hij,
            Function.update_of_ne hij.symm]; ring
        have hw4o : ∀ l, l ≠ i → l ≠ j → w4 l = w l := by
          intro l hli hlj; simp [w4, w3, w2, w1, hli, hlj]
        have hdm : fj * qbar + fi % fj = fi := EuclideanDomain.div_add_mod fi fj
        have hmap_w4j : Polynomial.map π (w4 j) = -(fi % fj) := by
          rw [hw4j]
          simp only [w1, Function.update_self, Polynomial.map_neg, Polynomial.map_add,
            Polynomial.map_mul, hq]
          change -(fi + -qbar * fj) = -(fi % fj)
          linear_combination hdm
        have hspan14 : Ideal.span ({Polynomial.map π (w4 i), Polynomial.map π (w4 j)} : Set k[X]) =
            Ideal.span ({fi, fj} : Set k[X]) := by
          rw [hw4i, hmap_w4j]
          apply le_antisymm <;> rw [Ideal.span_le] <;> rintro x (rfl | rfl)
          · exact Ideal.subset_span (Or.inr rfl)
          · rw [show -(fi % fj) = fj * qbar - fi by linear_combination -hdm]
            exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl)))
              (Ideal.subset_span (Or.inl rfl))
          · have h1 : fj * qbar ∈ Ideal.span ({fj, -(fi % fj)} : Set k[X]) :=
              Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
            have h2 : -(fi % fj) ∈ Ideal.span ({fj, -(fi % fj)} : Set k[X]) :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            have hfi_eq : fi = fj * qbar - -(fi % fj) := by linear_combination -hdm
            simpa [← hfi_eq] using Ideal.sub_mem _ h1 h2
          · exact Ideal.subset_span (Or.inl rfl)
        by_cases hrem : fi % fj = 0
        · refine ⟨w4, hstep14, hw4o, by rw [hmap_w4j, hrem, neg_zero], ?_⟩
          exact (by simp [hmap_w4j, hrem] :
            Ideal.span ({Polynomial.map π (w4 i)} : Set k[X]) =
              Ideal.span ({Polynomial.map π (w4 i), Polynomial.map π (w4 j)} : Set k[X])).trans
            hspan14
        · have hlt : (Polynomial.map π (w4 j)).natDegree < n := by
            rw [hmap_w4j, Polynomial.natDegree_neg]
            exact lt_of_lt_of_le
              (Polynomial.natDegree_lt_natDegree hrem (Polynomial.degree_mod_lt fi (show fj ≠ 0 from hwj))) hle
          obtain ⟨w', hgw', hwo', hwj', hsp'⟩ := ih _ hlt w4 le_rfl
          exact ⟨w', glEquiv_trans hstep14 hgw',
            fun l hli hlj => (hwo' l hli hlj).trans (hw4o l hli hlj),
            hwj', hsp'.trans hspan14⟩
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hfold : ∀ (s : Finset (Fin r)), i0 ∉ s → i1 ∉ s →
      ∃ w : Fin r → R[X], GLEquiv v w ∧
        (∀ j ∈ s, Polynomial.map π (w j) = 0) ∧
        Ideal.span ({Polynomial.map π (w i1)} : Set k[X]) =
          Ideal.span (insert (Polynomial.map π (v i1))
            ((s.image fun j => Polynomial.map π (v j)) : Set k[X])) ∧
        (∀ l, l ≠ i1 → l ∉ s → w l = v l) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨v, glEquiv_refl v, fun _ h => absurd h (Finset.notMem_empty _),
        by rw [Finset.image_empty, Finset.coe_empty]; congr 1; ext; simp, fun _ _ _ => rfl⟩
    | @insert j s hjs ih =>
      intro hi0s hi1s
      have hj1 : j ≠ i1 := fun h => hi1s (h ▸ Finset.mem_insert_self j s)
      obtain ⟨w, hvw, hws, hsp, hwo⟩ :=
        ih (fun h => hi0s (Finset.mem_insert_of_mem h))
           (fun h => hi1s (Finset.mem_insert_of_mem h))
      obtain ⟨w', hww', hwo', hwj', hsp'⟩ := hpair w i1 j hj1.symm
      refine ⟨w', glEquiv_trans hvw hww', ?_, ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hls
        · exact hwj'
        · rw [hwo' l (fun h => hi1s (Finset.mem_insert_of_mem (h ▸ hls)))
            (fun h => hjs (h ▸ hls))]
          exact hws l hls
      · rw [hsp', hwo j hj1 hjs, Finset.image_insert, Finset.coe_insert,
          Set.insert_comm, Ideal.span_insert (Polynomial.map π (v j)), ← hsp,
          ← Ideal.span_insert, Set.pair_comm]
      · intro l hl1 hls
        exact (hwo' l hl1 (fun h => hls (h ▸ Finset.mem_insert_self j s))).trans
          (hwo l hl1 (fun h => hls (Finset.mem_insert_of_mem h)))
  let sAll : Finset (Fin r) := (Finset.univ.erase i0).erase i1
  have hs0 : i0 ∉ sAll := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hs1 : i1 ∉ sAll := Finset.notMem_erase i1 _
  obtain ⟨w, hvw, hws, hsp, hwo⟩ := hfold sAll hs0 hs1
  refine ⟨w, hvw, hwo i0 h01 hs0, ?_, hsp.trans ?_⟩
  · intro j hj
    refine hws j (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩⟩) <;>
      (intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
  · congr 1
    ext f
    rw [Finset.coe_image]
    simp only [sAll, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, and_true, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, ⟨hl1, hl0⟩, rfl⟩)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · have hpos : 1 ≤ l.1 := by
          have : l.1 ≠ 0 := fun h => hl0 (Fin.ext h)
          omega
        refine ⟨⟨l.1 - 1, by omega⟩, ?_⟩
        congr 2; ext; dsimp; omega
    · rintro ⟨j, rfl⟩
      by_cases hj0 : j.1 = 0
      · left; congr 2; ext; dsimp [i1]; omega
      · right
        refine ⟨⟨j.1 + 1, by omega⟩, ⟨?_, ?_⟩, rfl⟩ <;>
          (intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)

/-- Suslin's local Horrocks lemma: over a local ring `R`, every unimodular vector `v : Fin r → R[X]`
whose first entry `v 0` is monic is `GL_r(R[X])`-equivalent to `e₀`. -/
private lemma suslin_local {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} (hr : 0 < r)
    (v : Fin r → R[X]) (hunim : IsUnimodular v) (hmon : (v ⟨0, hr⟩).Monic) :
    GLEquiv v (stdE0 R[X] hr) := by
  classical
  let k := IsLocalRing.ResidueField R
  let π : R →+* k := IsLocalRing.residue R
  have hsurj : Function.Surjective (Polynomial.map π) :=
    Polynomial.map_surjective π Ideal.Quotient.mk_surjective
  by_cases hr1 : r = 1
  · subst hr1
    rcases hunim with ⟨w, hw⟩
    rw [Fin.sum_univ_one] at hw
    have hmap : Polynomial.map π (w 0) * Polynomial.map π (v 0) = 1 := by
      simpa using congrArg (Polynomial.map π) hw
    have hd0 : (v 0).natDegree = 0 :=
      (hmon.natDegree_map π).symm.trans
        (Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ hmap))
    exact glEquiv_stdE0_of_eq_one hr v (Polynomial.eq_one_of_monic_natDegree_zero hmon hd0)
  · by_cases hr2 : r = 2
    · subst hr2
      rcases hunim with ⟨w, hw⟩
      rw [Fin.sum_univ_two] at hw
      exact glEquiv_of_two_unimod le_rfl v hw
    · have hr3 : 3 ≤ r := by omega
      let i0 : Fin r := ⟨0, hr⟩
      let i1 : Fin r := ⟨1, by omega⟩
      let i2 : Fin r := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      -- First collapse `v 1, ..., v (r-1)` mod `𝔪` into `v' 1` with `map π (v' 2) = 0`
      obtain ⟨v1, hgv1, hv1_0, hv1_z, _⟩ := lift_euclid_tail hr3 v
      -- Add `v1 0` to `v1 2`, so `map π (v2 2) = map π (v1 0)` and `(map π (v2 1), map π (v2 2)) = ⊤`
      let v2 := Function.update v1 i2 (v1 i2 + 1 * v1 i0)
      have hgv2 : GLEquiv v v2 :=
        glEquiv_trans hgv1 ⟨transvGL i2 i0 h02.symm 1, transvGL_mulVec _ _ _ _ _⟩
      -- Collapse `v2 1, ..., v2 (r-1)` mod `𝔪` into `v3 1` with `map π (v3 2) = 0`
      obtain ⟨v3, hgv3, hv3_0, hv3_z, hv3_sp⟩ := lift_euclid_tail hr3 v2
      have htop : Ideal.span ({Polynomial.map π (v3 i1)} : Set k[X]) = ⊤ := by
        rw [hv3_sp, Ideal.eq_top_iff_one]
        rcases isUnimodular_of_glEquiv hunim hgv1 with ⟨u, hu⟩
        have hu' := congrArg (Polynomial.map π) hu
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_one] at hu'
        rw [← hu']
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj0 : j = i0
        · rw [hj0]
          refine Ideal.mul_mem_left _ _ ?_
          have hmem : Polynomial.map π (v2 i2) ∈
              Ideal.span (Set.range fun l : Fin (r - 1) =>
                Polynomial.map π (v2 ⟨l.1 + 1, by omega⟩)) :=
            Ideal.subset_span ⟨⟨1, by omega⟩, rfl⟩
          have h2eq : Polynomial.map π (v2 i2) = Polynomial.map π (v1 i0) := by
            change Polynomial.map π (Function.update v1 i2 (v1 i2 + 1 * v1 i0) i2) = _
            rw [Function.update_self, Polynomial.map_add, hv1_z i2 (show 2 ≤ i2.1 from le_rfl), zero_add, one_mul]
          rwa [h2eq] at hmem
        · by_cases hj1 : j = i1
          · rw [hj1, show v1 i1 = v2 i1 from (Function.update_of_ne h12 _ _).symm]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩)
          · have hj2 : 2 ≤ j.1 := by
              have h0' : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have h1' : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            rw [hv1_z j hj2, mul_zero]
            exact Ideal.zero_mem _
      have hunit : IsUnit (Polynomial.map π (v3 i1)) := Ideal.span_singleton_eq_top.mp htop
      -- Normalize `map π (v5 i1) = 1` using `map π (v3 i2) = 0`, preserving `v5 i0 = v i0`
      obtain ⟨invf, hinvf⟩ := hsurj (↑(hunit.unit⁻¹) : k[X])
      let v4 := Function.update v3 i2 (v3 i2 + invf * v3 i1)
      let v5 := Function.update v4 i1 (v4 i1 + (1 - v4 i1) * v4 i2)
      have hgv5 : GLEquiv v v5 :=
        glEquiv_trans (glEquiv_trans hgv2 hgv3) <|
        glEquiv_trans ⟨transvGL i2 i1 h12.symm invf, transvGL_mulVec _ _ _ _ _⟩
          ⟨transvGL i1 i2 h12 (1 - v4 i1), transvGL_mulVec _ _ _ _ _⟩
      have hv5_0 : v5 i0 = v i0 := by
        calc v5 i0 = v4 i0 := Function.update_of_ne h01 _ _
          _ = v3 i0 := Function.update_of_ne h02 _ _
          _ = v2 i0 := hv3_0
          _ = v1 i0 := Function.update_of_ne h02 _ _
          _ = v i0 := hv1_0
      have hv4_2 : Polynomial.map π (v4 i2) = 1 := by
        have h42 : v4 i2 = v3 i2 + invf * v3 i1 := Function.update_self _ _ _
        rw [h42, Polynomial.map_add, Polynomial.map_mul, hv3_z i2 (show 2 ≤ i2.1 from le_rfl),
          zero_add, hinvf]
        exact hunit.unit.inv_val
      have hv5_1 : Polynomial.map π (v5 i1) = 1 := by
        have h51 : v5 i1 = v4 i1 + (1 - v4 i1) * v4 i2 := Function.update_self _ _ _
        rw [h51, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          hv4_2, mul_one, add_sub_cancel]
      -- By Nakayama's lemma on the finite `R`-module `R[X] / (v5 i0, v5 i1)`, `(v5 i0, v5 i1) = ⊤`
      let I : Ideal R[X] := Ideal.span ({v5 i0, v5 i1} : Set R[X])
      let Q := R[X] ⧸ I
      let qmk : R[X] →+* Q := Ideal.Quotient.mk I
      have hfg : Module.Finite R Q := by
        have hf0 : (v5 i0).Monic := hv5_0 ▸ hmon
        let d := (v5 i0).natDegree
        refine Module.Finite.of_fg_top ⟨(Finset.range d).image (fun m => qmk (X ^ m)), ?_⟩
        rw [eq_top_iff]
        rintro x _
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h50z : qmk (v5 i0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
        have hqeq : qmk p = qmk (p %ₘ v5 i0) := by
          conv_lhs => rw [← Polynomial.modByMonic_add_div p (v5 i0)]
          rw [map_add, map_mul, h50z, zero_mul, add_zero]
        by_cases hd : d = 0
        · rw [hqeq, Polynomial.eq_one_of_monic_natDegree_zero hf0 hd,
            Polynomial.modByMonic_one, map_zero]
          exact Submodule.zero_mem _
        · rw [hqeq, Polynomial.as_sum_range' (p %ₘ v5 i0) d (by
            by_cases hmz : p %ₘ v5 i0 = 0
            · rw [hmz, Polynomial.natDegree_zero]; omega
            · exact Polynomial.natDegree_lt_natDegree hmz
                (Polynomial.degree_modByMonic_lt p hf0)), map_sum]
          refine Submodule.sum_mem _ fun m hm => ?_
          have hsm : qmk (C ((p %ₘ v5 i0).coeff m) * X ^ m) = (p %ₘ v5 i0).coeff m • qmk (X ^ m) := by
            rw [map_mul]; exact (Algebra.smul_def ((p %ₘ v5 i0).coeff m) (qmk (X ^ m))).symm
          rw [← Polynomial.C_mul_X_pow_eq_monomial, hsm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hm))
      have hsmul : (⊤ : Submodule R Q) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q) := by
        rintro x _
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        -- `v5 i1 - 1 ∈ 𝔪[X]`
        let μ : R[X] := 1 - v5 i1
        have hμ : ∀ m, μ.coeff m ∈ IsLocalRing.maximalIdeal R := by
          intro m
          have : π (μ.coeff m) = 0 := by
            have := congrArg (fun f => f.coeff m)
              (show Polynomial.map π μ = 0 by simp [μ, hv5_1])
            simpa using this
          exact Ideal.Quotient.eq_zero_iff_mem.mp this
        have h51z : qmk (v5 i1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hp : qmk p = qmk (p * μ) := by
          have : p - p * μ = p * v5 i1 := by simp [μ]; ring
          rw [← sub_eq_zero, ← map_sub, this, map_mul, h51z, mul_zero]
        rw [hp, (p * μ).as_sum_range, map_sum]
        refine Submodule.sum_mem _ fun m _ => ?_
        have hcm : (p * μ).coeff m ∈ IsLocalRing.maximalIdeal R := by
          rw [Polynomial.coeff_mul]
          exact Submodule.sum_mem _ fun ab _ => Ideal.mul_mem_left _ _ (hμ ab.2)
        have hrx : qmk (C ((p * μ).coeff m) * X ^ m) = (p * μ).coeff m • qmk (X ^ m) := by
          rw [map_mul]; exact (Algebra.smul_def ((p * μ).coeff m) (qmk (X ^ m))).symm
        rw [← Polynomial.C_mul_X_pow_eq_monomial, hrx]
        exact Submodule.smul_mem_smul hcm Submodule.mem_top
      have hbot : (⊤ : Submodule R Q) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) _
          (Module.Finite.fg_top) hsmul (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
      have h1I : (1 : R[X]) ∈ I := by
        have : qmk 1 = 0 := (Submodule.eq_bot_iff _).mp hbot (qmk 1) Submodule.mem_top
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      rw [Ideal.mem_span_pair] at h1I
      rcases h1I with ⟨a, b, hab⟩
      exact glEquiv_trans hgv5 (glEquiv_of_two_unimod (by omega) v5 hab)

/-- Denominator clearing for a polynomial `f ∈ (Localization.AtPrime 𝔪)[Y]` vanishing at `Y = 0`:
there exists `s ∉ 𝔪` such that for any `k ≥ f.natDegree`, `f(s * Y)` lifts to `B[Y]`. -/
private lemma exists_denom_poly {B : Type*} [CommRing B] (𝔪 : Ideal B) [𝔪.IsPrime]
    (f : (Localization.AtPrime 𝔪)[X][X]) :
    ∃ (t : 𝔪.primeCompl) (g : B[X][X]),
      (∀ m n, algebraMap B (Localization.AtPrime 𝔪) ((g.coeff m).coeff n) =
        algebraMap B (Localization.AtPrime 𝔪) (t : B) * ((f.coeff m).coeff n)) := by
  let loc : B →+* Localization.AtPrime 𝔪 := algebraMap B (Localization.AtPrime 𝔪)
  -- Collect a single common denominator `t ∈ 𝔪.primeCompl` for all `(m, n)` in support of `f`
  have h1 : ∀ p : (Localization.AtPrime 𝔪)[X],
      ∃ (t : 𝔪.primeCompl) (q : B[X]),
        Polynomial.map loc q = C (loc (t : B)) * p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, q₁, hq₁⟩
      rcases ih₂ with ⟨t₂, q₂, hq₂⟩
      refine ⟨t₁ * t₂, C (t₂ : B) * q₁ + C (t₁ : B) * q₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hq₁, hq₂,
        Submonoid.coe_mul, map_mul]
      ring
    | monomial n a =>
      obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj 𝔪.primeCompl a
      refine ⟨t, Polynomial.monomial n b, ?_⟩
      dsimp at hbt
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm (loc (t : B)) a, hbt]
  have h2 : ∀ F : (Localization.AtPrime 𝔪)[X][X],
      ∃ (t : 𝔪.primeCompl) (G : B[X][X]),
        Polynomial.map (Polynomial.mapRingHom loc) G = C (C (loc (t : B))) * F := by
    intro F
    induction F using Polynomial.induction_on' with
    | add F₁ F₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, G₁, hG₁⟩
      rcases ih₂ with ⟨t₂, G₂, hG₂⟩
      refine ⟨t₁ * t₂, C (C (t₂ : B)) * G₁ + C (C (t₁ : B)) * G₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.coe_mapRingHom, hG₁, hG₂, Submonoid.coe_mul, map_mul]
      ring
    | monomial m p =>
      rcases h1 p with ⟨t, q, hq⟩
      refine ⟨t, Polynomial.monomial m q, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.coe_mapRingHom, hq, Polynomial.C_mul_monomial]
  rcases h2 f with ⟨t, g, hg⟩
  refine ⟨t, g, fun m n => ?_⟩
  have := congrArg (fun H => (H.coeff m).coeff n) hg
  simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this

/-- If `F ∈ (Localization.AtPrime 𝔪)[X][Y]` has `F(X, 0) = c` (image of `c₀ ∈ B[X]`), then there
exist `t ∈ 𝔪.primeCompl` and `G ∈ B[X][X]` such that `map G = F(X, t * Y)`. -/
private lemma clear_denom_at_zero {B : Type*} [CommRing B] (𝔪 : Ideal B) [𝔪.IsPrime]
    (F : (Localization.AtPrime 𝔪)[X][X]) (c₀ : B[X])
    (hF0 : F.coeff 0 = Polynomial.map (algebraMap B (Localization.AtPrime 𝔪)) c₀) :
    ∃ (t : 𝔪.primeCompl), ∀ a : 𝔪.primeCompl,
      ∃ G : B[X][X],
        Polynomial.map (Polynomial.mapRingHom (algebraMap B (Localization.AtPrime 𝔪))) G =
          F.comp (C (C (algebraMap B (Localization.AtPrime 𝔪) ((t * a : 𝔪.primeCompl) : B))) * X) := by
  let loc : B →+* Localization.AtPrime 𝔪 := algebraMap B (Localization.AtPrime 𝔪)
  rcases exists_denom_poly 𝔪 F with ⟨t, g, hg⟩
  refine ⟨t, fun a => ?_⟩
  let G : B[X][X] := C c₀ + ∑ m ∈ Finset.Icc 1 F.natDegree,
    Polynomial.monomial m (C ((t : B) ^ (m - 1) * (a : B) ^ m) * g.coeff m)
  refine ⟨G, ?_⟩
  ext m n
  have hrhs : ∀ H : (Localization.AtPrime 𝔪)[X][X],
      (H.comp (C (C (loc ((t * a : 𝔪.primeCompl) : B))) * X)).coeff m =
        C (loc ((t * a : 𝔪.primeCompl) : B)) ^ m * H.coeff m := fun H => by
    induction H using Polynomial.induction_on' with
    | add F₁ F₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
    | monomial k q =>
      rw [Polynomial.monomial_comp, mul_pow (C (C (loc ↑(t * a)))) X k, ← mul_assoc,
        ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; rw [mul_comm]
      · rw [mul_zero]
  rw [hrhs F, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  have hGm : G.coeff m = (if m = 0 then c₀ else 0) +
      ∑ x ∈ Finset.Icc 1 F.natDegree,
        if x = m then C ((t : B) ^ (x - 1) * (a : B) ^ x) * g.coeff x else 0 := by
    simp only [G, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
  rw [hGm]
  by_cases hm0 : m = 0
  · subst hm0
    have hsz : (∑ x ∈ Finset.Icc 1 F.natDegree,
        if x = 0 then C ((t : B) ^ (x - 1) * (a : B) ^ x) * g.coeff x else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => if_neg (by have := (Finset.mem_Icc.mp hb).1; omega)
    rw [if_pos rfl, hsz, add_zero, hF0, Polynomial.coeff_map, pow_zero, one_mul]
  · rw [if_neg hm0, zero_add]
    by_cases hm : m ≤ F.natDegree
    · have hmem : m ∈ Finset.Icc 1 F.natDegree := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hsm : (∑ x ∈ Finset.Icc 1 F.natDegree,
          if x = m then C ((t : B) ^ (x - 1) * (a : B) ^ x) * g.coeff x else 0) =
          C ((t : B) ^ (m - 1) * (a : B) ^ m) * g.coeff m := by
        rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb) (fun h => absurd hmem h), if_pos rfl]
      rw [hsm, Polynomial.coeff_C_mul, map_mul, map_mul, map_pow, map_pow, hg m n,
        Submonoid.coe_mul, map_mul, mul_pow]
      have htm : loc (t : B) ^ (m - 1) * loc (a : B) ^ m * (loc (t : B) * (F.coeff m).coeff n) =
          (loc (t : B) ^ (m - 1) * loc (t : B)) * loc (a : B) ^ m * (F.coeff m).coeff n := by ring
      rw [htm, ← pow_succ, show m - 1 + 1 = m by omega, mul_assoc]
    · have hsz : (∑ x ∈ Finset.Icc 1 F.natDegree,
          if x = m then C ((t : B) ^ (x - 1) * (a : B) ^ x) * g.coeff x else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => if_neg (by have := (Finset.mem_Icc.mp hb).2; omega)
      rw [hsz, Polynomial.coeff_zero, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show F.natDegree < m by omega), Polynomial.coeff_zero, mul_zero]

/-- Evaluate `Y ↦ s * Y` as a ring endomorphism of `R[X][Y]`. -/
private noncomputable def scaleY {R : Type*} [CommRing R] (s : R) : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom Polynomial.C (C (C s) * X)

/-- Shift `X ↦ X + s * Y` as a ring endomorphism of `R[X][Y]`. -/
private noncomputable def shiftXY {R : Type*} [CommRing R] (s : R) : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (C X + C (C s) * X)) X

/-- Embed `p(t) ∈ R[t]` as `p(X + s * Y) ∈ R[X][Y]`. -/
private noncomputable def evalXplusSY {R : Type*} [CommRing R] (s : R) : R[X] →+* R[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (C X + C (C s) * X)

private lemma shiftXY_comp_evalXplusSY {R : Type*} [CommRing R] (s₁ s₂ : R) (p : R[X]) :
    shiftXY s₁ (evalXplusSY s₂ p) = evalXplusSY (s₁ + s₂) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : shiftXY s₁ (evalXplusSY s₂ (C b)) = evalXplusSY (s₁ + s₂) (C b) := by
      simp [shiftXY, evalXplusSY]
    have hX : shiftXY s₁ (evalXplusSY s₂ X) = evalXplusSY (s₁ + s₂) X := by
      have hex : ∀ s : R, evalXplusSY s X = C X + C (C s) * X := fun s => Polynomial.eval₂_X _ _
      rw [hex s₂, hex (s₁ + s₂)]
      rw [map_add, map_mul]
      have h1 : shiftXY s₁ (C X) = C X + C (C s₁) * X := by
        change Polynomial.eval₂ _ X (C X) = _; rw [Polynomial.eval₂_C]; exact Polynomial.eval₂_X _ _
      have h2 : shiftXY s₁ (C (C s₂)) = C (C s₂) := by
        change Polynomial.eval₂ _ X (C (C s₂)) = _; rw [Polynomial.eval₂_C]; exact Polynomial.eval₂_C _ _
      have h3 : shiftXY s₁ X = X := Polynomial.eval₂_X _ _
      rw [h1, h2, h3, map_add, map_add]; ring
    rw [hC, hX, ← map_pow, ← map_mul]

private lemma scaleY_comp_evalXplusSY {R : Type*} [CommRing R] (a s : R) (p : R[X]) :
    scaleY a (evalXplusSY s p) = evalXplusSY (a * s) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : scaleY a (evalXplusSY s (C b)) = evalXplusSY (a * s) (C b) := by
      simp [scaleY, evalXplusSY]
    have hX : scaleY a (evalXplusSY s X) = evalXplusSY (a * s) X := by
      have hex : ∀ s : R, evalXplusSY s X = C X + C (C s) * X := fun s => Polynomial.eval₂_X _ _
      rw [hex s, hex (a * s)]
      rw [map_add, map_mul]
      have h1 : scaleY a (C X) = C X := Polynomial.eval₂_C _ _
      have h2 : scaleY a (C (C s)) = C (C s) := Polynomial.eval₂_C _ _
      have h3 : scaleY a X = C (C a) * X := Polynomial.eval₂_X _ _
      rw [h1, h2, h3, map_mul, map_mul]; ring
    rw [hC, hX, ← map_pow, ← map_mul]

private lemma evalXplusSY_zero {R : Type*} [CommRing R] (p : R[X]) :
    evalXplusSY 0 p = C p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n b =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, evalXplusSY, ← map_pow, ← map_mul]

/-- Suslin's monic polynomial theorem (Quillen patching): over any commutative ring `B`, every
unimodular vector `v : Fin r → B[X]` whose first entry `v 0` is monic is `GL_r(B[X])`-equivalent
to its constant-term vector `fun i => C ((v i).eval 0)`. -/
private theorem suslin_monic {B : Type*} [CommRing B] {r : ℕ} (hr : 0 < r)
    (v : Fin r → B[X]) (hunim : IsUnimodular v) (hmon : (v ⟨0, hr⟩).Monic) :
    GLEquiv v (fun i => C ((v i).eval 0)) := by
  -- Quillen patching ideal `J = {s ∈ B | ∃ G ∈ GL_r(B[X][X]), G *ᵥ v(X + s Y) = v(X)}`
  let P : B → Prop := fun s =>
    ∃ G : Matrix.GeneralLinearGroup (Fin r) B[X][X],
      (G : Matrix (Fin r) (Fin r) B[X][X]) *ᵥ (fun i => evalXplusSY s (v i)) =
        fun i => C (v i)
  have hmap_mv : ∀ (φ : B[X][X] →+* B[X][X])
      (G : Matrix.GeneralLinearGroup (Fin r) B[X][X]) (w : Fin r → B[X][X]) (i : Fin r),
      ((glMap φ G : Matrix (Fin r) (Fin r) B[X][X]) *ᵥ (fun j => φ (w j))) i =
        φ (((G : Matrix (Fin r) (Fin r) B[X][X]) *ᵥ w) i) := fun φ G w i => by
    simp only [mulVec, dotProduct, map_sum, map_mul]; rfl
  have hPadd : ∀ {s₁ s₂ : B}, P s₁ → P s₂ → P (s₁ + s₂) := by
    rintro s₁ s₂ ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
    refine ⟨G₁ * glMap (shiftXY s₁) G₂, ?_⟩
    rw [Units.val_mul, ← mulVec_mulVec]
    have hstep : ((glMap (shiftXY s₁) G₂ : Matrix (Fin r) (Fin r) B[X][X]) *ᵥ
        (fun j => evalXplusSY (s₁ + s₂) (v j))) = fun j => evalXplusSY s₁ (v j) := by
      refine funext fun i => ?_
      have hw : (fun j => evalXplusSY (s₁ + s₂) (v j)) =
          (fun j => shiftXY s₁ (evalXplusSY s₂ (v j))) :=
        funext fun j => (shiftXY_comp_evalXplusSY s₁ s₂ (v j)).symm
      rw [hw, hmap_mv, congrFun hG₂ i]; exact Polynomial.eval₂_C (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (C X + C (C s₁) * X)) X
    rw [hstep, hG₁]
  let J : Ideal B :=
    { carrier := {s | P s}
      zero_mem' := ⟨1, by change (1 : Matrix (Fin r) (Fin r) B[X][X]) *ᵥ _ = _; rw [one_mulVec]; exact funext fun i => evalXplusSY_zero (v i)⟩
      add_mem' := fun h1 h2 => hPadd h1 h2
      smul_mem' := fun a {s} hs => by
        rcases hs with ⟨G, hG⟩
        refine ⟨glMap (scaleY a) G, funext fun i => ?_⟩
        have hw : (fun j => evalXplusSY (a • s) (v j)) = (fun j => scaleY a (evalXplusSY s (v j))) :=
          funext fun j => (scaleY_comp_evalXplusSY a s (v j)).symm
        rw [hw, hmap_mv, congrFun hG i]
        exact Polynomial.eval₂_C Polynomial.C (C (C a) * X) }
  -- Show `J = ⊤`: if not, `J ≤ 𝔪` for some maximal ideal `𝔪`, contradicting `suslin_local`
  have hJtop : J = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hJ𝔪⟩ := Ideal.exists_le_maximal J hne
    have _ : 𝔪.IsPrime := hmax.isPrime
    let L := Localization.AtPrime 𝔪
    let loc : B →+* L := algebraMap B L
    let locXY : B[X][X] →+* L[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom loc)
    let vL : Fin r → L[X] := fun i => Polynomial.map loc (v i)
    have hunimL : IsUnimodular vL := by
      rcases hunim with ⟨w, hw⟩
      refine ⟨fun i => Polynomial.map loc (w i), ?_⟩
      have h := congrArg (Polynomial.map loc) hw
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_one] at h
      exact h
    have hmonL : (vL ⟨0, hr⟩).Monic := hmon.map loc
    obtain ⟨M, hM⟩ := suslin_local hr vL hunimL hmonL
    -- Form `H(X, Y) = M(X)⁻¹ * M(X + Y) ∈ GL_r(L[X][X])`, so `H(X, 0) = 1` and
    -- `H(X, Y) *ᵥ vL(X + Y) = vL(X)`
    let embX : L[X] →+* L[X][X] := @Polynomial.C L[X] _
    let embXY : L[X] →+* L[X][X] := evalXplusSY (1 : L)
    let H : Matrix.GeneralLinearGroup (Fin r) L[X][X] := (glMap (S := L[X][X]) embX M)⁻¹ * glMap (S := L[X][X]) embXY M
    let ev0 : L[X][X] →+* L[X] := Polynomial.eval₂RingHom (RingHom.id _) 0
    have hevX : ∀ p : L[X], ev0 (embX p) = p := fun p => Polynomial.eval₂_C _ _
    have hevXY : ∀ p : L[X], ev0 (embXY p) = p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
      | monomial m a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have h1 : ev0 (embXY (C a)) = C a := by
          have hc : embXY (C a) = C (C a) := Polynomial.eval₂_C _ _
          rw [hc]; exact Polynomial.eval₂_C _ _
        have h2 : ev0 (embXY X) = X := by
          have hx : embXY X = C X + C (C 1) * X := Polynomial.eval₂_X _ _
          rw [hx, map_add, map_mul, show ev0 (C X) = X from Polynomial.eval₂_C _ _,
            show ev0 X = 0 from Polynomial.eval₂_X _ _, mul_zero, add_zero]
        rw [h1, h2]
    have hcoeff0 : ∀ p : L[X][X], p.coeff 0 = ev0 p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [Polynomial.coeff_add, map_add, ihp, ihq]
      | monomial m q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show ev0 (C q) = q from Polynomial.eval₂_C _ _,
          show ev0 X = 0 from Polynomial.eval₂_X _ _]
        cases m <;> simp
    have h1map : ∀ i j : Fin r, (1 : Matrix (Fin r) (Fin r) L[X]) i j =
        Polynomial.map loc ((1 : Matrix (Fin r) (Fin r) B[X]) i j) := fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hH0_val : ∀ i j, ((H : Matrix (Fin r) (Fin r) L[X][X]) i j).coeff 0 =
        Polynomial.map loc ((1 : Matrix (Fin r) (Fin r) B[X]) i j) := fun i j => by
      rw [hcoeff0, ← h1map i j]
      have hmul : ev0 (H.val i j) = (M.inv * M.val) i j := by
        change ev0 (∑ l : Fin r, embX (M.inv i l) * embXY (M.val l j)) = ∑ l : Fin r, M.inv i l * M.val l j
        simp only [map_sum, map_mul, hevX, hevXY]
      change ev0 (H.val i j) = _; rw [hmul, M.inv_val]
    have hH0_inv : ∀ i j, (((H⁻¹ : Matrix.GeneralLinearGroup (Fin r) L[X][X]) :
        Matrix (Fin r) (Fin r) L[X][X]) i j).coeff 0 =
        Polynomial.map loc ((1 : Matrix (Fin r) (Fin r) B[X]) i j) := fun i j => by
      rw [hcoeff0, ← h1map i j]
      have hmul : ev0 (H.inv i j) = (M.inv * M.val) i j := by
        change ev0 (∑ l : Fin r, embXY (M.inv i l) * embX (M.val l j)) = ∑ l : Fin r, M.inv i l * M.val l j
        simp only [map_sum, map_mul, hevX, hevXY]
      change ev0 (H.inv i j) = _; rw [hmul, M.inv_val]
    -- Clear all denominators of `H` and `H⁻¹` simultaneously via a product `T ∈ 𝔪.primeCompl`
    choose tV htV using fun p : Fin r × Fin r =>
      clear_denom_at_zero 𝔪 (H.val p.1 p.2) ((1 : Matrix _ _ B[X]) p.1 p.2)
        (hH0_val p.1 p.2)
    choose tI htI using fun p : Fin r × Fin r =>
      clear_denom_at_zero 𝔪 (H.inv p.1 p.2) ((1 : Matrix _ _ B[X]) p.1 p.2)
        (hH0_inv p.1 p.2)
    let T : 𝔪.primeCompl := (∏ p : Fin r × Fin r, tV p) * (∏ p : Fin r × Fin r, tI p)
    have hV : ∀ i j, ∃ g : B[X][X], locXY g =
        (H.val i j).comp (C (C (loc (T : B))) * X) := by
      intro i j
      let rest : 𝔪.primeCompl :=
        (∏ p ∈ Finset.univ.erase (i, j), tV p) * (∏ p : Fin r × Fin r, tI p)
      have hTeq : tV (i, j) * rest = T := by
        simp only [T, rest, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j))]
      obtain ⟨g, hg⟩ := htV (i, j) rest
      exact ⟨g, by simpa [locXY, Polynomial.mapRingHom, hTeq] using hg⟩
    have hI : ∀ i j, ∃ g : B[X][X], locXY g =
        (H.inv i j).comp (C (C (loc (T : B))) * X) := by
      intro i j
      let rest : 𝔪.primeCompl :=
        (∏ p : Fin r × Fin r, tV p) * (∏ p ∈ Finset.univ.erase (i, j), tI p)
      have hTeq : tI (i, j) * rest = T := Subtype.ext (by
        have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin r × Fin r))
          (fun p => (tI p : B)) (Finset.mem_univ (i, j))
        simp only [T, rest, Submonoid.coe_mul, Submonoid.coe_finsetProd, ← hp]; ring)
      obtain ⟨g, hg⟩ := htI (i, j) rest
      exact ⟨g, by simpa [locXY, Polynomial.mapRingHom, hTeq] using hg⟩
    choose A hA using hV
    choose A' hA' using hI
    -- Scale coefficient identity: `(scaleY s p).coeff m = C (s ^ m) * p.coeff m`
    have hscaleY_coeff : ∀ (s : B) (p : B[X][X]) (m : ℕ),
        (scaleY s p).coeff m = C (s ^ m) * p.coeff m := fun s p m => by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show scaleY s (C q) = C q from Polynomial.eval₂_C Polynomial.C _,
          show scaleY s X = C (C s) * X from Polynomial.eval₂_X _ _,
          mul_pow (C (C s)) X k, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        split_ifs with h
        · subst h; rw [Polynomial.C_pow, mul_comm]
        · rw [mul_zero]
    -- Finite-support localization annihilation: if `locXY p = 0`, some `u ∈ 𝔪.primeCompl` satisfies
    -- `∀ w : 𝔪.primeCompl, scaleY (u * w) p = C (p.coeff 0)`!
    have hann0 : ∀ p : B[X][X], locXY p = 0 →
        ∃ u : 𝔪.primeCompl, ∀ w : 𝔪.primeCompl,
          scaleY ((u * w : 𝔪.primeCompl) : B) p = C (p.coeff 0) := fun p hp => by
      have h1 : ∀ q : B[X], Polynomial.map loc q = 0 →
          ∃ u : 𝔪.primeCompl, C (u : B) * q = 0 := fun q hq => by
        have hc : ∀ n : ℕ, ∃ u : 𝔪.primeCompl, (u : B) * q.coeff n = 0 := fun n => by
          have hn : loc (q.coeff n) = 0 := by
            simpa [Polynomial.coeff_map] using congrArg (fun f => f.coeff n) hq
          rcases (IsLocalization.map_eq_zero_iff 𝔪.primeCompl L (q.coeff n)).mp hn with ⟨u, hu⟩
          exact ⟨u, hu⟩
        choose uc huc using hc
        refine ⟨∏ n ∈ q.support, uc n, Polynomial.ext fun n => ?_⟩
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
        by_cases hn : n ∈ q.support
        · rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _ hn, mul_comm (uc n : B),
            mul_assoc, huc n, mul_zero]
        · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
      have hm : ∀ m : ℕ, ∃ u : 𝔪.primeCompl, C (u : B) * p.coeff m = 0 := fun m =>
        h1 (p.coeff m) (by
          have := congrArg (fun f => f.coeff m) hp
          simpa [locXY, Polynomial.coeff_map] using this)
      choose um hum using hm
      refine ⟨∏ m ∈ p.support, um m, fun w => Polynomial.ext fun m => ?_⟩
      rw [hscaleY_coeff, Polynomial.coeff_C]
      cases m with
      | zero => rw [if_pos rfl, pow_zero, C.map_one, one_mul]
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        by_cases hms : m + 1 ∈ p.support
        · rw [Submonoid.coe_mul, Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _ hms,
            pow_succ, C.map_mul, mul_assoc]
          have hfac : C ((um (m + 1) : B) * (∏ x ∈ p.support.erase (m + 1), (um x : B)) * (w : B)) *
              p.coeff (m + 1) =
              C ((∏ x ∈ p.support.erase (m + 1), (um x : B)) * (w : B)) *
                (C (um (m + 1) : B) * p.coeff (m + 1)) := by
            simp only [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
          rw [hfac, hum (m + 1), mul_zero, mul_zero]
        · rw [Polynomial.notMem_support_iff.mp hms, mul_zero]
    -- Normalize `coeff 0` of `A, A'` to `1` over `B[X]`
    let B0 : Matrix (Fin r) (Fin r) B[X][X] := fun i j =>
      A i j - C ((A i j).coeff 0) + C ((1 : Matrix (Fin r) (Fin r) B[X]) i j)
    let B0' : Matrix (Fin r) (Fin r) B[X][X] := fun i j =>
      A' i j - C ((A' i j).coeff 0) + C ((1 : Matrix (Fin r) (Fin r) B[X]) i j)
    have hB0_c0 : ∀ i j, (B0 i j).coeff 0 = (1 : Matrix (Fin r) (Fin r) B[X]) i j := fun i j => by
      simp [B0]
    have hB0'_c0 : ∀ i j, (B0' i j).coeff 0 = (1 : Matrix (Fin r) (Fin r) B[X]) i j := fun i j => by
      simp [B0']
    have hB0_loc : ∀ i j, locXY (B0 i j) = (H.val i j).comp (C (C (loc (T : B))) * X) := fun i j => by
      have hc0 : Polynomial.map loc ((A i j).coeff 0) =
          Polynomial.map loc ((1 : Matrix (Fin r) (Fin r) B[X]) i j) := by
        have h1 := congrArg (fun f => f.coeff 0) (hA i j)
        simp only [locXY, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at h1
        have h2 : ((H.val i j).comp (C (C (loc (T : B))) * X)).coeff 0 = (H.val i j).coeff 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero]
        exact h1.trans (h2.trans (hH0_val i j))
      simp only [B0, map_add, map_sub, hA i j]
      have hCeq : locXY (C ((A i j).coeff 0)) = locXY (C ((1 : Matrix (Fin r) (Fin r) B[X]) i j)) := by
        simp only [locXY, Polynomial.coe_mapRingHom, Polynomial.map_C, hc0]
      rw [hCeq, sub_add_cancel]
    have hB0'_loc : ∀ i j, locXY (B0' i j) = (H.inv i j).comp (C (C (loc (T : B))) * X) := fun i j => by
      have hc0 : Polynomial.map loc ((A' i j).coeff 0) =
          Polynomial.map loc ((1 : Matrix (Fin r) (Fin r) B[X]) i j) := by
        have h1 := congrArg (fun f => f.coeff 0) (hA' i j)
        simp only [locXY, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at h1
        have h2 : ((H.inv i j).comp (C (C (loc (T : B))) * X)).coeff 0 = (H.inv i j).coeff 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero]
        exact h1.trans (h2.trans (hH0_inv i j))
      simp only [B0', map_add, map_sub, hA' i j]
      have hCeq : locXY (C ((A' i j).coeff 0)) = locXY (C ((1 : Matrix (Fin r) (Fin r) B[X]) i j)) := by
        simp only [locXY, Polynomial.coe_mapRingHom, Polynomial.map_C, hc0]
      rw [hCeq, sub_add_cancel]
    let compT : L[X][X] →+* L[X][X] := Polynomial.eval₂RingHom Polynomial.C (C (C (loc (T : B))) * X)
    have hcompT : ∀ p : L[X][X], p.comp (C (C (loc (T : B))) * X) = compT p := fun p => by
      rw [Polynomial.comp, Polynomial.coe_eval₂RingHom]
    have hmul1_zero : ∀ i j, locXY ((B0 * B0' - 1) i j) = 0 := fun i j => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, hB0_loc, hB0'_loc,
        hcompT]
      simp_rw [← compT.map_mul]
      rw [← map_sum compT]
      have h1 : (∑ l : Fin r, H.val i l * H.inv l j) = (1 : Matrix (Fin r) (Fin r) L[X][X]) i j :=
        congrFun (congrFun H.val_inv i) j
      rw [h1]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hmul2_zero : ∀ i j, locXY ((B0' * B0 - 1) i j) = 0 := fun i j => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, hB0_loc, hB0'_loc,
        hcompT]
      simp_rw [← compT.map_mul]
      rw [← map_sum compT]
      have h1 : (∑ l : Fin r, H.inv i l * H.val l j) = (1 : Matrix (Fin r) (Fin r) L[X][X]) i j :=
        congrFun (congrFun H.inv_val i) j
      rw [h1]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hloc_eval : ∀ (s : B) (p : B[X]),
        locXY (evalXplusSY s p) = compT (embXY (Polynomial.map loc p)) → True := fun _ _ _ => trivial
    clear hloc_eval
    have hloc_evT : ∀ p : B[X],
        locXY (evalXplusSY (T : B) p) = compT (embXY (Polynomial.map loc p)) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.map_add, map_add, map_add, ih₁, ih₂]
      | monomial m b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
        have hc : locXY (evalXplusSY (T : B) (C b)) = compT (embXY (C (loc b))) := by
          have h1 : evalXplusSY (T : B) (C b) = C (C b) := Polynomial.eval₂_C _ _
          have h2 : embXY (C (loc b)) = C (C (loc b)) := Polynomial.eval₂_C _ _
          rw [h1, h2, show compT (C (C (loc b))) = C (C (loc b)) from Polynomial.eval₂_C Polynomial.C _]
          simp [locXY]
        have hx : locXY (evalXplusSY (T : B) X) = compT (embXY X) := by
          have h1 : evalXplusSY (T : B) X = C X + C (C (T : B)) * X := Polynomial.eval₂_X _ _
          have h2 : embXY X = C X + C (C 1) * X := Polynomial.eval₂_X _ _
          rw [h1, h2, map_add, map_mul, map_add, map_mul,
            show compT (C X) = C X from Polynomial.eval₂_C Polynomial.C _,
            show compT (C (C 1)) = 1 by rw [C.map_one, C.map_one, map_one],
            show compT X = C (C (loc (T : B))) * X from Polynomial.eval₂_X _ _, one_mul]
          simp [locXY]
        rw [hc, hx, ← map_pow, ← map_mul]
    have hHact : ∀ i : Fin r, (H.val *ᵥ fun j => embXY (vL j)) i = embX (vL i) := fun i => by
      have h1 : ((glMap (S := L[X][X]) embXY M).val *ᵥ fun j => embXY (vL j)) =
          fun j => embXY (stdE0 L[X] hr j) := funext fun j => by
        rw [← congrArg embXY (congrFun hM j)]; simp only [mulVec, dotProduct, map_sum, map_mul]; rfl
      have h2 : ((glMap (S := L[X][X]) embX M).val *ᵥ fun j => embX (vL j)) =
          fun j => embX (stdE0 L[X] hr j) := funext fun j => by
        rw [← congrArg embX (congrFun hM j)]; simp only [mulVec, dotProduct, map_sum, map_mul]; rfl
      have he0 : (fun j => embXY (stdE0 L[X] hr j)) = fun j => embX (stdE0 L[X] hr j) :=
        funext fun j => by simp only [stdE0]; split_ifs <;> simp
      have hact : H.val *ᵥ (fun j => embXY (vL j)) = fun j => embX (vL j) := by
        change ((glMap (S := L[X][X]) embX M).inv * (glMap (S := L[X][X]) embXY M).val) *ᵥ _ = _
        rw [← mulVec_mulVec, h1, he0, ← h2, mulVec_mulVec,
          (glMap (S := L[X][X]) embX M).inv_val, one_mulVec]
      exact congrFun hact i
    have hvec_zero : ∀ i : Fin r,
        locXY ((B0 *ᵥ fun j => evalXplusSY (T : B) (v j)) i - C (v i)) = 0 := fun i => by
      simp only [mulVec, dotProduct, map_sub, map_sum, map_mul, hB0_loc, hcompT, hloc_evT]
      simp_rw [← compT.map_mul]
      rw [← map_sum compT]
      have h1 : (∑ j : Fin r, H.val i j * embXY (vL j)) = embX (vL i) := hHact i
      rw [h1, show compT (embX (vL i)) = C (vL i) from Polynomial.eval₂_C Polynomial.C _]
      simp [locXY, vL]
    choose u1 hu1 using fun p : Fin r × Fin r => hann0 _ (hmul1_zero p.1 p.2)
    choose u2 hu2 using fun p : Fin r × Fin r => hann0 _ (hmul2_zero p.1 p.2)
    choose u3 hu3 using fun i : Fin r => hann0 _ (hvec_zero i)
    let U : 𝔪.primeCompl :=
      (∏ p : Fin r × Fin r, u1 p) * (∏ p : Fin r × Fin r, u2 p) * (∏ i : Fin r, u3 i)
    let Gval : Matrix (Fin r) (Fin r) B[X][X] := (scaleY (U : B)).mapMatrix B0
    let Ginv : Matrix (Fin r) (Fin r) B[X][X] := (scaleY (U : B)).mapMatrix B0'
    have hc0_prod : ∀ (X₁ X₂ : Matrix (Fin r) (Fin r) B[X][X]) (i j : Fin r),
        ((X₁ * X₂ - 1) i j).coeff 0 =
          (∑ l : Fin r, (X₁ i l).coeff 0 * (X₂ l j).coeff 0) -
            ((1 : Matrix (Fin r) (Fin r) B[X][X]) i j).coeff 0 := fun X₁ X₂ i j => by
      simp [Matrix.sub_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero]
    have h1c0 : ∀ i j : Fin r, ((1 : Matrix (Fin r) (Fin r) B[X][X]) i j).coeff 0 =
        (1 : Matrix (Fin r) (Fin r) B[X]) i j := fun i j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hGvi : Gval * Ginv = 1 := by
      rw [← map_mul (scaleY (U : B)).mapMatrix, ← sub_eq_zero,
        ← map_one (scaleY (U : B)).mapMatrix, ← map_sub (scaleY (U : B)).mapMatrix]
      refine Matrix.ext fun i j => ?_
      let w : 𝔪.primeCompl :=
        (∏ p ∈ Finset.univ.erase (i, j), u1 p) * (∏ p : Fin r × Fin r, u2 p) * (∏ k : Fin r, u3 k)
      have hU : u1 (i, j) * w = U := Subtype.ext (by
        have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin r × Fin r)) (fun p => (u1 p : B)) (Finset.mem_univ (i, j))
        simp only [U, w, Submonoid.coe_mul, Submonoid.coe_finsetProd, ← hp]; ring)
      have h := hu1 (i, j) w
      rw [hU, hc0_prod, h1c0] at h
      simp only [hB0_c0, hB0'_c0] at h
      have h11 : (∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) B[X]) i l *
          (1 : Matrix (Fin r) (Fin r) B[X]) l j) = (1 : Matrix (Fin r) (Fin r) B[X]) i j :=
        congrFun (congrFun (mul_one (1 : Matrix (Fin r) (Fin r) B[X])) i) j
      rw [h11, sub_self, map_zero] at h
      exact h
    have hGiv : Ginv * Gval = 1 := by
      rw [← map_mul (scaleY (U : B)).mapMatrix, ← sub_eq_zero,
        ← map_one (scaleY (U : B)).mapMatrix, ← map_sub (scaleY (U : B)).mapMatrix]
      refine Matrix.ext fun i j => ?_
      let w : 𝔪.primeCompl :=
        (∏ p : Fin r × Fin r, u1 p) * (∏ p ∈ Finset.univ.erase (i, j), u2 p) * (∏ k : Fin r, u3 k)
      have hU : u2 (i, j) * w = U := Subtype.ext (by
        have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin r × Fin r)) (fun p => (u2 p : B)) (Finset.mem_univ (i, j))
        simp only [U, w, Submonoid.coe_mul, Submonoid.coe_finsetProd, ← hp]; ring)
      have h := hu2 (i, j) w
      rw [hU, hc0_prod, h1c0] at h
      simp only [hB0_c0, hB0'_c0] at h
      have h11 : (∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) B[X]) i l *
          (1 : Matrix (Fin r) (Fin r) B[X]) l j) = (1 : Matrix (Fin r) (Fin r) B[X]) i j :=
        congrFun (congrFun (mul_one (1 : Matrix (Fin r) (Fin r) B[X])) i) j
      rw [h11, sub_self, map_zero] at h
      exact h
    have hmemJ : ((U * T : 𝔪.primeCompl) : B) ∈ J := by
      refine ⟨⟨Gval, Ginv, hGvi, hGiv⟩, funext fun i => ?_⟩
      let w : 𝔪.primeCompl :=
        (∏ p : Fin r × Fin r, u1 p) * (∏ p : Fin r × Fin r, u2 p) * (∏ k ∈ Finset.univ.erase i, u3 k)
      have hU : u3 i * w = U := Subtype.ext (by
        have hp := Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun k => (u3 k : B)) (Finset.mem_univ i)
        simp only [U, w, Submonoid.coe_mul, Submonoid.coe_finsetProd, ← hp]; ring)
      have hev0 : ∀ p : B[X], (evalXplusSY (T : B) p).coeff 0 = p := fun p => by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.coeff_add, ih₁, ih₂]
        | monomial m b =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            show evalXplusSY (T : B) (C b) = C (C b) from Polynomial.eval₂_C _ _,
            show evalXplusSY (T : B) X = C X + C (C (T : B)) * X from Polynomial.eval₂_X _ _]
          have hxp : ∀ k : ℕ, ((C X + C (C (T : B)) * X : B[X][X]) ^ k).coeff 0 = X ^ k := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih]; simp [pow_succ]
          rw [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hxp]
      have hc0 : ((B0 *ᵥ fun j => evalXplusSY (T : B) (v j)) i - C (v i)).coeff 0 = 0 := by
        simp [mulVec, dotProduct, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero,
          hB0_c0, hev0, Matrix.one_apply]
      have hi := hu3 i w
      rw [hU, hc0, map_zero, map_sub, sub_eq_zero,
        show scaleY (U : B) (C (v i)) = C (v i) from Polynomial.eval₂_C Polynomial.C _] at hi
      rw [← hi]
      simp only [Gval, mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, Submonoid.coe_mul, scaleY_comp_evalXplusSY]
    exact (U * T).2 (hJ𝔪 hmemJ)
  -- Since `1 ∈ J`, evaluate `X ↦ 0, Y ↦ X`!
  obtain ⟨G, hG⟩ : P 1 := (Ideal.eq_top_iff_one J).mp hJtop
  let ev : B[X][X] →+* B[X] :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C 0) X
  refine ⟨glMap ev G, ?_⟩
  refine funext fun i => ?_
  have hi := congrArg ev (congrFun hG i)
  have hev1 : ∀ p : B[X], ev (evalXplusSY 1 p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have h1 : ev (evalXplusSY 1 (C b)) = C b := by
        have hcb : evalXplusSY (1 : B) (C b) = C (C b) := Polynomial.eval₂_C _ _
        rw [hcb]; exact (Polynomial.eval₂_C _ X).trans (Polynomial.eval₂_C _ 0)
      have h2 : ev (evalXplusSY 1 X) = X := by
        have hx : evalXplusSY (1 : B) X = C X + C (C 1) * X := Polynomial.eval₂_X _ _
        rw [hx, map_add, map_mul]
        have ha : ev (C X) = 0 := by
          change Polynomial.eval₂ _ X (C X) = 0; rw [Polynomial.eval₂_C]; exact Polynomial.eval₂_X _ _
        have hb : ev (C (C 1)) = 1 := by rw [C.map_one, C.map_one, map_one]
        have hc : ev X = X := Polynomial.eval₂_X _ _
        rw [ha, hb, hc, zero_add, one_mul]
      rw [h1, h2]
  have hevC : ∀ p : B[X], ev (C p) = C (p.eval 0) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hevc : ev (C (C b * X ^ n)) = Polynomial.eval₂RingHom Polynomial.C 0 (C b * X ^ n) :=
        Polynomial.eval₂_C _ _
      rw [hevc, map_mul, map_pow, show Polynomial.eval₂RingHom Polynomial.C (0 : B[X]) (C b) = C b from Polynomial.eval₂_C _ _, show Polynomial.eval₂RingHom Polynomial.C (0 : B[X]) X = 0 from Polynomial.eval₂_X _ _, C.map_mul, C.map_pow, C.map_zero]
  simp only [mulVec, dotProduct, map_sum, map_mul, hev1, hevC] at hi
  exact hi

/-- A ring has the unimodular column property if every unimodular vector is `GL`-equivalent to
`e₀`. -/
private def HasUnimodularProp (R : Type*) [CommRing R] : Prop :=
  ∀ {r : ℕ} (hr : 0 < r) (v : Fin r → R), IsUnimodular v → GLEquiv v (stdE0 R hr)

/-- Stably free cancellation: over a nontrivial ring with `HasUnimodularProp`, if `P ⊕ R^a ≃ₗ R^b`
then `P` is free. -/
private lemma free_of_stablyFree {R : Type*} [CommRing R] [Nontrivial R]
    (hunim : HasUnimodularProp R) {P : Type*} [AddCommGroup P] [Module R P] :
    ∀ {a b : ℕ}, Nonempty ((P × (Fin a → R)) ≃ₗ[R] (Fin b → R)) → Module.Free R P
  | 0, b, ⟨e⟩ =>
    let e0 : P ≃ₗ[R] (P × (Fin 0 → R)) :=
      { toFun := fun p => (p, fun i => Fin.elim0 i)
        map_add' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        map_smul' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
    Module.Free.of_equiv (e0.trans e).symm
  | a + 1, b, ⟨e⟩ => by
    let last : Fin (a + 1) := Fin.last a
    let δ : Fin (a + 1) → R := fun j => if j = last then 1 else 0
    let v : Fin b → R := e (0, δ)
    let π : (P × (Fin (a + 1) → R)) →ₗ[R] R :=
      { toFun := fun x => x.2 last
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let φ : (Fin b → R) →ₗ[R] R := π.comp e.symm.toLinearMap
    have hφv : φ v = 1 := by simp [φ, v, π, δ, last]
    have hv_unim : IsUnimodular v := by
      refine ⟨fun i => φ (Pi.single i 1), ?_⟩
      have hv_sum : v = ∑ i : Fin b, v i • Pi.single i (1 : R) := by
        ext j; simp [Pi.single_apply]
      have := congrArg φ hv_sum
      rw [hφv, map_sum] at this
      simpa [map_smul, smul_eq_mul, mul_comm] using this.symm
    have hb : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this
      rcases hv_unim with ⟨_, hw⟩
      simp at hw
    rcases hunim hb v hv_unim with ⟨M, hMv⟩
    let Minv : Matrix (Fin b) (Fin b) R := ((M⁻¹ : Matrix.GeneralLinearGroup (Fin b) R) : Matrix (Fin b) (Fin b) R)
    let eM : (Fin b → R) ≃ₗ[R] (Fin b → R) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin (M : Matrix (Fin b) (Fin b) R))
        (Matrix.mulVecLin Minv)
        (LinearMap.ext fun u => by
          change (M : Matrix _ _ R) *ᵥ (Minv *ᵥ u) = u
          rw [mulVec_mulVec, show (M : Matrix _ _ R) * Minv = 1 from
            congrArg Units.val (mul_inv_cancel M), one_mulVec])
        (LinearMap.ext fun u => by
          change Minv *ᵥ ((M : Matrix _ _ R) *ᵥ u) = u
          rw [mulVec_mulVec, show Minv * ↑M = 1 from
            congrArg Units.val (inv_mul_cancel M), one_mulVec])
    let e' : (P × (Fin (a + 1) → R)) ≃ₗ[R] (Fin b → R) := e.trans eM
    have he'v : e' (0, δ) = stdE0 R hb := hMv
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    -- Build `P × (Fin a → R) ≃ₗ[R] (Fin b' → R)` by splitting off `(0, δ) ↦ stdE0`!
    let incl : (P × (Fin a → R)) →ₗ[R] (P × (Fin (a + 1) → R)) :=
      { toFun := fun x => (x.1, Fin.snoc x.2 0)
        map_add' := fun x y => by
          ext; · rfl
          · next j => cases j using Fin.lastCases <;> simp [Fin.snoc]
        map_smul' := fun r x => by
          ext; · rfl
          · next j => cases j using Fin.lastCases <;> simp [Fin.snoc] }
    let tail : (Fin (b' + 1) → R) →ₗ[R] (Fin b' → R) :=
      { toFun := fun u i => u i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let proj : (P × (Fin (a + 1) → R)) →ₗ[R] (P × (Fin a → R)) :=
      { toFun := fun x => (x.1, Fin.init x.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let liftB : (Fin b' → R) →ₗ[R] (Fin (b' + 1) → R) :=
      { toFun := fun w => Fin.cons 0 w
        map_add' := fun x y => by ext j; cases j using Fin.cases <;> simp
        map_smul' := fun r x => by ext j; cases j using Fin.cases <;> simp }
    have hproj_δ : proj (0, δ) = 0 := by
      refine Prod.ext rfl (funext fun j => ?_)
      change δ j.castSucc = 0
      exact if_neg (Fin.castSucc_lt_last j).ne
    have htail_e0 : tail (stdE0 R hb) = 0 := by
      ext i; simp [tail, stdE0, Fin.succ_ne_zero]
    let fwd : (P × (Fin a → R)) →ₗ[R] (Fin b' → R) := tail.comp (e'.toLinearMap.comp incl)
    let bwd : (Fin b' → R) →ₗ[R] (P × (Fin a → R)) := proj.comp (e'.symm.toLinearMap.comp liftB)
    have hli : Function.LeftInverse bwd fwd := by
      intro x
      let y := e' (incl x)
      have hdecomp : liftB (tail y) = y - y 0 • stdE0 R hb := by
        ext j; cases j using Fin.cases <;> simp [liftB, tail, stdE0]
      change proj (e'.symm (liftB (tail y))) = x
      rw [hdecomp, map_sub, map_smul, show e'.symm y = incl x from e'.symm_apply_apply _,
        show e'.symm (stdE0 R hb) = (0, δ) from e'.symm_apply_eq.mpr he'v.symm,
        map_sub, map_smul, hproj_δ, smul_zero, sub_zero]
      exact Prod.ext rfl (funext fun j => @Fin.snoc_castSucc a (fun _ => R) 0 x.2 j)
    have hri : Function.RightInverse bwd fwd := by
      intro w
      let z := e'.symm (liftB w)
      have hdecomp : incl (proj z) = z - z.2 last • ((0, δ) : P × (Fin (a + 1) → R)) := by
        refine Prod.ext (by change z.1 = z.1 - z.2 last • (0 : P); simp) (funext fun j => ?_)
        cases j using Fin.lastCases with
        | last =>
          change Fin.snoc (Fin.init z.2) (0 : R) (Fin.last a) = z.2 last - z.2 last * δ last
          rw [Fin.snoc_last, show δ last = 1 from if_pos rfl, mul_one, sub_self]
        | cast j =>
          change Fin.snoc (Fin.init z.2) (0 : R) j.castSucc = z.2 j.castSucc - z.2 last * δ j.castSucc
          rw [Fin.snoc_castSucc, Fin.init_def,
            show δ j.castSucc = 0 from if_neg (Fin.castSucc_lt_last j).ne, mul_zero, sub_zero]
      change tail (e' (incl (proj z))) = w
      rw [hdecomp, map_sub, map_smul, show e' z = liftB w from e'.apply_symm_apply _,
        he'v, map_sub, map_smul, htail_e0, smul_zero, sub_zero]
      ext i; simp [tail, liftB]
    exact free_of_stablyFree hunim ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hri) (LinearMap.ext hli)⟩

/-- `HasFFROfLen R n M` means `M` admits a finite free `R`-resolution of length `≤ n`
(inductively: `n = 0` means `M ≃ₗ R^k`; `n + 1` means there is a short exact sequence
`0 → K → R^k → M → 0` with `HasFFROfLen R n K`). -/
private def HasFFROfLen (R : Type u) [CommRing R] :
    ℕ → ∀ {M : Type u} [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] M)
  | n + 1, M, _, _ =>
    ∃ (k : ℕ) (K : Type u) (_ : AddCommGroup K) (_ : Module R K)
      (i : K →ₗ[R] (Fin k → R)) (p : (Fin k → R) →ₗ[R] M),
      Function.Injective i ∧ Function.Surjective p ∧
      LinearMap.range i = LinearMap.ker p ∧ HasFFROfLen R n (M := K)

private def HasFFR (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ n : ℕ, HasFFROfLen R n (M := M)

private lemma hasFFR_of_equiv {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : ∀ {n}, HasFFROfLen R n (M := M) → HasFFROfLen R n (M := N)
  | 0, ⟨k, ⟨f⟩⟩ => ⟨k, ⟨f.trans e⟩⟩
  | _ + 1, ⟨k, K, _, _, i, p, hi, hp, hex, hK⟩ =>
    ⟨k, K, _, _, i, e.toLinearMap.comp p, hi, e.surjective.comp hp,
      by rw [LinearMap.ker_comp, show LinearMap.ker e.toLinearMap = ⊥ from e.ker,
        Submodule.comap_bot, hex], hK⟩

private lemma hasFFR_free (R : Type u) [CommRing R] (k : ℕ) :
    HasFFR R (Fin k → R) :=
  ⟨0, k, ⟨LinearEquiv.refl R _⟩⟩

/-- Every projective module with a finite free resolution is stably free. -/
private noncomputable def liftInj {R : Type u} [CommRing R] {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : B →ₗ[R] C) (hf : Function.Injective f) (g : A →ₗ[R] C)
    (hg : ∀ a, g a ∈ LinearMap.range f) : A →ₗ[R] B where
  toFun a := Classical.choose (LinearMap.mem_range.mp (hg a))
  map_add' a₁ a₂ := hf (by
    have h12 := Classical.choose_spec (LinearMap.mem_range.mp (hg (a₁ + a₂)))
    have h1 := Classical.choose_spec (LinearMap.mem_range.mp (hg a₁))
    have h2 := Classical.choose_spec (LinearMap.mem_range.mp (hg a₂))
    rw [h12, map_add f, h1, h2, map_add g])
  map_smul' r a := hf (by
    have hr := Classical.choose_spec (LinearMap.mem_range.mp (hg (r • a)))
    have h1 := Classical.choose_spec (LinearMap.mem_range.mp (hg a))
    rw [hr, RingHom.id_apply, map_smul f, h1, map_smul g])

private lemma liftInj_spec {R : Type u} [CommRing R] {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : B →ₗ[R] C) (hf : Function.Injective f) (g : A →ₗ[R] C)
    (hg : ∀ a, g a ∈ LinearMap.range f) (a : A) :
    f (liftInj f hf g hg a) = g a :=
  Classical.choose_spec (LinearMap.mem_range.mp (hg a))

private lemma stablyFree_of_hasFFR {R : Type u} [CommRing R] :
    ∀ {n : ℕ} {P : Type u} [AddCommGroup P] [Module R P],
      Module.Projective R P → HasFFROfLen R n (M := P) →
      ∃ a b : ℕ, Nonempty ((P × (Fin a → R)) ≃ₗ[R] (Fin b → R))
  | 0, P, _, _, _, ⟨b, ⟨e⟩⟩ =>
    ⟨0, b, ⟨{ toFun := fun x => e.symm x.1
              map_add' := fun x y => map_add e.symm x.1 y.1
              map_smul' := fun r x => map_smul e.symm r x.1
              invFun := fun v => (e v, fun i => Fin.elim0 i)
              left_inv := fun ⟨x, f⟩ => Prod.ext (e.apply_symm_apply x) (funext fun i => Fin.elim0 i)
              right_inv := fun v => e.symm_apply_apply v }⟩⟩
  | n + 1, P, _, _, hP, ⟨k, K, _, _, i, p, hi, hp, hex, hK⟩ => by
    -- Split `p : R^k ↠ P` by projectivity of `P`: `R^k ≃ₗ P × K`!
    obtain ⟨s, hs0⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hs : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs0 x
    have hsplit : Nonempty ((P × K) ≃ₗ[R] (Fin k → R)) := by
      let fwd : (P × K) →ₗ[R] (Fin k → R) := s.coprod i
      have hker : ∀ v, p (v - s (p v)) = 0 := fun v => by
        rw [map_sub, hs (p v), sub_self]
      let liftK : (Fin k → R) →ₗ[R] K :=
        liftInj i hi (LinearMap.id - s.comp p) fun v => by rw [hex]; exact hker v
      have hliftK : ∀ v, i (liftK v) = v - s (p v) := fun v => liftInj_spec _ _ _ _ v
      let bwd : (Fin k → R) →ₗ[R] (P × K) := p.prod liftK
      refine ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v => ?_) (LinearMap.ext fun ⟨x, y⟩ => ?_)⟩
      · change s (p v) + i (liftK v) = v; rw [hliftK]; abel
      · refine Prod.ext ?_ (hi ?_)
        · change p (s x + i y) = x
          rw [map_add, hs x,
            LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨y, rfl⟩), add_zero]
        · change i (liftK (s x + i y)) = i y
          rw [hliftK]
          rw [map_add, hs x,
            LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨y, rfl⟩), add_zero, add_sub_cancel_left]
    rcases hsplit with ⟨ePK⟩
    have hKproj' : Module.Projective R K :=
      Module.Projective.of_split (ePK.toLinearMap.comp (LinearMap.inr R P K))
        ((LinearMap.snd R P K).comp ePK.symm.toLinearMap)
        (LinearMap.ext fun y => by simp)
    obtain ⟨a, b, ⟨eK⟩⟩ := stablyFree_of_hasFFR hKproj' hK
    -- `(P × K) × R^a ≃ₗ R^k × R^a ≃ₗ R^(k + a)` AND `P × (K × R^a) ≃ₗ P × R^b`!
    let e1 : (P × (Fin b → R)) ≃ₗ[R] ((P × K) × (Fin a → R)) :=
      ((LinearEquiv.refl R P).prodCongr eK.symm).trans (LinearEquiv.prodAssoc R P K _).symm
    let e2 : ((P × K) × (Fin a → R)) ≃ₗ[R] ((Fin k → R) × (Fin a → R)) :=
      ePK.prodCongr (LinearEquiv.refl R _)
    let e3 : ((Fin k → R) × (Fin a → R)) ≃ₗ[R] (Fin (k + a) → R) :=
      { toFun := fun x => Fin.addCases x.1 x.2
        map_add' := fun x y => by ext j; cases j using Fin.addCases <;> simp
        map_smul' := fun r x => by ext j; cases j using Fin.addCases <;> simp
        invFun := fun f => (fun j => f (Fin.castAdd a j), fun j => f (Fin.natAdd k j))
        left_inv := fun ⟨u, v⟩ => by ext j <;> simp
        right_inv := fun f => by ext j; cases j using Fin.addCases <;> simp }
    exact ⟨b, k + a, ⟨(e1.trans e2).trans e3⟩⟩

/-- Schanuel's lemma (generalized to short exact sequences): given `0 → K₁ → R^{k₁} → M → 0`
and `0 → K₂ → R^{k₂} → M → 0`, we have `K₁ ⊕ R^{k₂} ≃ₗ K₂ ⊕ R^{k₁}`. -/
private lemma schanuel_free {R : Type u} [CommRing R] {M K₁ K₂ : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]
    {k₁ k₂ : ℕ} (i₁ : K₁ →ₗ[R] (Fin k₁ → R)) (p₁ : (Fin k₁ → R) →ₗ[R] M)
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : LinearMap.range i₁ = LinearMap.ker p₁)
    (i₂ : K₂ →ₗ[R] (Fin k₂ → R)) (p₂ : (Fin k₂ → R) →ₗ[R] M)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂)
    (hex₂ : LinearMap.range i₂ = LinearMap.ker p₂) :
    Nonempty ((K₁ × (Fin k₂ → R)) ≃ₗ[R] (K₂ × (Fin k₁ → R))) := by
  obtain ⟨α, hα0⟩ := Module.projective_lifting_property p₁ p₂ hp₁
  have hα : ∀ v, p₁ (α v) = p₂ v := fun v => LinearMap.congr_fun hα0 v
  obtain ⟨β, hβ0⟩ := Module.projective_lifting_property p₂ p₁ hp₂
  have hβ : ∀ u, p₂ (β u) = p₁ u := fun u => LinearMap.congr_fun hβ0 u
  -- Pullback `E = {(u, v) ∈ R^{k₁} × R^{k₂} | p₁ u = p₂ v}` satisfies both
  -- `K₁ × R^{k₂} ≃ₗ E` via `(x, v) ↦ (i₁ x + α v, v)` and `K₂ × R^{k₁} ≃ₗ E` via `(y, u) ↦ (u, i₂ y + β u)`.
  have hm1 : ∀ u v, p₁ u = p₂ v → u - α v ∈ LinearMap.range i₁ := fun u v h => by
    rw [hex₁, LinearMap.mem_ker, map_sub, h, hα v]; exact sub_self _
  have hm2 : ∀ u v, p₁ u = p₂ v → v - β u ∈ LinearMap.range i₂ := fun u v h => by
    rw [hex₂, LinearMap.mem_ker, map_sub, ← h, hβ u]; exact sub_self _
  let uMap : (K₁ × (Fin k₂ → R)) →ₗ[R] (Fin k₁ → R) := i₁.coprod α
  let vMap : (K₂ × (Fin k₁ → R)) →ₗ[R] (Fin k₂ → R) := i₂.coprod β
  let fwd1 := liftInj i₂ hi₂ (LinearMap.snd R K₁ _ - β.comp uMap) fun ⟨x, v⟩ => hm2 _ _ (by
    change p₁ (i₁ x + α v) = p₂ v
    rw [map_add, LinearMap.mem_ker.mp (SetLike.le_def.mp hex₁.le ⟨x, rfl⟩), zero_add, hα v])
  let bwd1 := liftInj i₁ hi₁ (LinearMap.snd R K₂ _ - α.comp vMap) fun ⟨y, u⟩ => hm1 _ _ (by
    change p₁ u = p₂ (i₂ y + β u)
    rw [map_add, LinearMap.mem_ker.mp (SetLike.le_def.mp hex₂.le ⟨y, rfl⟩), zero_add, hβ u])
  refine ⟨LinearEquiv.ofLinearMap (fwd1.prod uMap) (bwd1.prod vMap)
    (LinearMap.ext fun ⟨y, u⟩ => ?_) (LinearMap.ext fun ⟨x, v⟩ => ?_)⟩
  · have hx' : i₁ (bwd1 (y, u)) = u - α (i₂ y + β u) := liftInj_spec _ _ _ _ (y, u)
    have hu_eq : i₁ (bwd1 (y, u)) + α (i₂ y + β u) = u := by rw [hx']; abel
    refine Prod.ext (hi₂ ?_) hu_eq
    change i₂ (fwd1 (bwd1 (y, u), i₂ y + β u)) = i₂ y
    rw [liftInj_spec]; change (i₂ y + β u) - β (i₁ (bwd1 (y, u)) + α (i₂ y + β u)) = i₂ y
    rw [hu_eq]; abel
  · have hy' : i₂ (fwd1 (x, v)) = v - β (i₁ x + α v) := liftInj_spec _ _ _ _ (x, v)
    have hv_eq : i₂ (fwd1 (x, v)) + β (i₁ x + α v) = v := by rw [hy']; abel
    refine Prod.ext (hi₁ ?_) hv_eq
    change i₁ (bwd1 (fwd1 (x, v), i₁ x + α v)) = i₁ x
    rw [liftInj_spec]; change (i₁ x + α v) - α (i₂ (fwd1 (x, v)) + β (i₁ x + α v)) = i₁ x
    rw [hv_eq]; abel

private def finAddEquiv (R : Type u) [CommRing R] (a b : ℕ) :
    ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) where
  toFun x := Fin.addCases x.1 x.2
  map_add' x y := by ext j; cases j using Fin.addCases <;> simp
  map_smul' r x := by ext j; cases j using Fin.addCases <;> simp
  invFun f := (fun j => f (Fin.castAdd b j), fun j => f (Fin.natAdd a j))
  left_inv := fun ⟨_, _⟩ => by ext j <;> simp
  right_inv f := by ext j; cases j using Fin.addCases <;> simp

private lemma hasFFR_add_free {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (a : ℕ) :
    ∀ {n}, HasFFROfLen R n (M := M) → HasFFROfLen R n (M := M × (Fin a → R))
  | 0, ⟨k, ⟨e⟩⟩ => ⟨k + a, ⟨(finAddEquiv R k a).symm.trans (e.prodCongr (LinearEquiv.refl R _))⟩⟩
  | _ + 1, ⟨k, K, _, _, i, p, hi, hp, hex, hK⟩ =>
    let eka := finAddEquiv R k a
    let i' : K →ₗ[R] (Fin (k + a) → R) := eka.toLinearMap.comp ((LinearMap.inl R _ _).comp i)
    let p' : (Fin (k + a) → R) →ₗ[R] (M × (Fin a → R)) :=
      (p.prodMap LinearMap.id).comp eka.symm.toLinearMap
    ⟨k + a, K, _, _, i', p',
      eka.injective.comp (LinearMap.inl_injective.comp hi),
      (hp.prodMap Function.surjective_id).comp eka.symm.surjective, by
        ext v; simp only [i', p', LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
        constructor
        · rintro ⟨x, rfl⟩
          simp only [LinearEquiv.coe_coe, eka.symm_apply_apply]; simp [LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨x, rfl⟩)]
        · intro hv
          have h1 : p (eka.symm v).1 = 0 := congrArg Prod.fst hv
          have h2 : (eka.symm v).2 = 0 := congrArg Prod.snd hv
          obtain ⟨x, hx⟩ : (eka.symm v).1 ∈ LinearMap.range i := by rw [hex]; exact h1
          exact ⟨x, eka.symm.injective (by simp only [LinearEquiv.coe_coe, eka.symm_apply_apply]; exact Prod.ext hx h2.symm)⟩,
      hK⟩

/-- Helper: every `HasFFR R M` can be incremented by 1 in length. -/
private lemma hasFFROfLen_succ {R : Type u} [CommRing R] :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M],
      HasFFROfLen R n (M := M) → HasFFROfLen R (n + 1) (M := M)
  | 0, M, _, _, ⟨k, ⟨e⟩⟩ =>
    ⟨k, Fin 0 → R, inferInstance, inferInstance, 0, e.toLinearMap,
      fun _ _ _ => funext fun i => Fin.elim0 i, e.surjective,
      by rw [e.ker]; ext x; simp, ⟨0, ⟨LinearEquiv.refl R _⟩⟩⟩
  | _ + 1, _, _, _, ⟨k, K, _, _, i, p, hi, hp, hex, hK⟩ =>
    ⟨k, K, _, _, i, p, hi, hp, hex, hasFFROfLen_succ hK⟩

/-- Kernel lemma (Lang XXI.2.7(a)): if `M` has a FFR, then for any surjection `p : R^k ↠ M`,
`ker p` (or any `K` fitting into `0 → K → R^k → M → 0`) has a FFR. -/
private lemma hasFFR_syzygy {R : Type u} [CommRing R] :
    ∀ {n : ℕ} {M K : Type u} [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]
      {k : ℕ} (i : K →ₗ[R] (Fin k → R)) (p : (Fin k → R) →ₗ[R] M),
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      HasFFROfLen R n (M := M) → HasFFR R K
  | 0, M, K, _, _, _, _, k, i, p, hi, hp, hex, ⟨m, ⟨e⟩⟩ => by
    -- `0 → R^0 → R^m → M → 0` vs `0 → K → R^k → M → 0` gives `K × R^m ≃ₗ R^0 × R^k ≃ₗ R^k`!
    let i0 : (Fin 0 → R) →ₗ[R] (Fin m → R) := 0
    have hi0 : Function.Injective i0 := fun f g _ => funext fun i => Fin.elim0 i
    have hex0 : LinearMap.range i0 = LinearMap.ker e.toLinearMap := by
      rw [e.ker]; ext x; simp [i0]
    obtain ⟨es⟩ := schanuel_free i p hi hp hex i0 e.toLinearMap hi0 e.surjective hex0
    let e0k : ((Fin 0 → R) × (Fin k → R)) ≃ₗ[R] (Fin k → R) :=
      (finAddEquiv R 0 k).trans (LinearEquiv.funCongrLeft R R (finCongr (zero_add k)).symm)
    let em : (Fin m → R) →ₗ[R] (Fin k → R) :=
      (es.trans e0k).toLinearMap.comp (LinearMap.inr R K _)
    let pk : (Fin k → R) →ₗ[R] K := (LinearMap.fst R K _).comp (es.trans e0k).symm.toLinearMap
    refine ⟨1, k, Fin m → R, inferInstance, inferInstance, em, pk,
      (es.trans e0k).injective.comp LinearMap.inr_injective,
      (fun x => ⟨(es.trans e0k) (x, 0), by simp [pk]⟩), ?_,
      ⟨m, ⟨LinearEquiv.refl R _⟩⟩⟩
    ext v; simp only [em, pk, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨w, rfl⟩; simp
    · intro hv
      refine ⟨((es.trans e0k).symm v).2, ?_⟩
      apply (es.trans e0k).symm.injective
      change (es.trans e0k).symm ((es.trans e0k) (0, ((es.trans e0k).symm v).2)) = _
      rw [(es.trans e0k).symm_apply_apply]
      exact Prod.ext hv.symm rfl
  | n + 1, M, K, _, _, _, _, k, i, p, hi, hp, hex, ⟨m, K₂, _, _, i₂, p₂, hi₂, hp₂, hex₂, hK₂⟩ => by
    obtain ⟨es⟩ := schanuel_free i p hi hp hex i₂ p₂ hi₂ hp₂ hex₂
    have hKm : HasFFROfLen R n (M := K × (Fin m → R)) :=
      hasFFR_of_equiv es.symm (hasFFR_add_free k hK₂)
    -- And `0 → R^m → K × R^m → K → 0` splits, giving `HasFFR R K`? Careful: `HasFFROfLen (n+1) K`
    -- from `0 → R^m → K × R^m → K → 0`: wait, wrap `0 → K → K × R^m → R^m → 0` and lift!
    obtain ⟨r, L, _, _, jL, qL, hjL, hqL, hexL, hL⟩ :=
      hasFFROfLen_succ hKm
    -- Wait: cleaner via Horseshoe Lemma below!
    -- Project `q₁ := fst ∘ qL : R^r ↠ K`; its kernel `E = ker q₁` fits into `0 → L → E → R^m → 0`
    -- which splits (`E ≃ₗ L × R^m`), so `E` has `HasFFROfLen R n`!
    let q₁ : (Fin r → R) →ₗ[R] K := (LinearMap.fst R K _).comp qL
    let q₂ : (Fin r → R) →ₗ[R] (Fin m → R) := (LinearMap.snd R K _).comp qL
    let E := LinearMap.ker q₁
    have hq₂E : Function.Surjective (q₂.comp E.subtype) := fun w => by
      obtain ⟨v, hv⟩ := hqL (0, w)
      exact ⟨⟨v, by simp [E, q₁, hv]⟩, by simp [q₂, hv]⟩
    obtain ⟨sE, hsE0⟩ := Module.projective_lifting_property (q₂.comp E.subtype) LinearMap.id hq₂E
    have hsE : ∀ w, q₂ (sE w).1 = w := fun w => LinearMap.congr_fun hsE0 w
    have hjLE : ∀ y, jL y ∈ E := fun y => by
      simp [E, q₁, LinearMap.mem_ker.mp (SetLike.le_def.mp hexL.le ⟨y, rfl⟩)]
    let jE : L →ₗ[R] E := LinearMap.codRestrict E jL hjLE
    have hmemL : ∀ e : E, (e - sE (q₂ e.1)).1 ∈ LinearMap.range jL := fun e => by
      rw [hexL, LinearMap.mem_ker]
      refine Prod.ext ?_ ?_
      · exact (E.sub_mem e.2 (sE (q₂ e.1)).2)
      · change q₂ (e.1 - (sE (q₂ e.1)).1) = 0
        rw [map_sub, hsE (q₂ e.1), sub_self]
    let bwdEL1 := liftInj jL hjL (E.subtype.comp (LinearMap.id - sE.comp (q₂.comp E.subtype))) hmemL
    let eEL : (L × (Fin m → R)) ≃ₗ[R] E :=
      LinearEquiv.ofLinearMap (jE.coprod sE) (bwdEL1.prod (q₂.comp E.subtype))
        (LinearMap.ext fun e => Subtype.ext (by
          change jL (bwdEL1 e) + (sE (q₂ e.1)).1 = e.1
          rw [liftInj_spec jL hjL _ hmemL e]; change (e.1 - (sE (q₂ e.1)).1) + (sE (q₂ e.1)).1 = e.1; abel))
        (LinearMap.ext fun ⟨y, w⟩ => Prod.ext (hjL (by
          change jL (bwdEL1 (jE y + sE w)) = jL y
          have hq₂j : q₂ (jL y) = 0 := by
            simp [q₂, LinearMap.mem_ker.mp (SetLike.le_def.mp hexL.le ⟨y, rfl⟩)]
          have hq₂s : q₂ (sE w).1 = w := hsE w
          rw [liftInj_spec jL hjL _ hmemL (jE y + sE w)]; change (jL y + (sE w).1) - (sE (q₂ (jL y + (sE w).1))).1 = jL y
          rw [map_add q₂, hq₂j, zero_add, hq₂s, add_sub_cancel_right]))
          (by
            change q₂ (jL y + (sE w).1) = w
            rw [map_add, show q₂ (jL y) = 0 by
              simp [q₂, LinearMap.mem_ker.mp (SetLike.le_def.mp hexL.le ⟨y, rfl⟩)],
              zero_add]
            exact hsE w))
    exact ⟨n + 1, r, E, inferInstance, inferInstance, E.subtype, q₁,
      Subtype.val_injective, (Prod.fst_surjective).comp hqL, Submodule.range_subtype E,
      hasFFR_of_equiv eEL (hasFFR_add_free m hL)⟩

private lemma hasFFR_le {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {m n : ℕ} (h : m ≤ n) (hm : HasFFROfLen R m (M := M)) : HasFFROfLen R n (M := M) := by
  induction h with
  | refl => exact hm
  | step _ ih => exact hasFFROfLen_succ ih

/-- Two-out-of-three for `HasFFR` in a short exact sequence `0 → M₁ → M₂ → M₃ → 0` (Lang XXI.2.7):
(1) `HasFFR M₁ ∧ HasFFR M₃ → HasFFR M₂` (Horseshoe lemma);
(2) `HasFFR M₁ ∧ HasFFR M₂ → HasFFR M₃`;
(3) `HasFFR M₂ ∧ HasFFR M₃ → HasFFR M₁`. -/
private lemma hasFFR_ext {R : Type u} [CommRing R] :
    ∀ {n : ℕ} {M₁ M₂ M₃ : Type u}
      [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
      [AddCommGroup M₃] [Module R M₃]
      (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃),
      Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
      HasFFROfLen R n (M := M₁) → HasFFROfLen R n (M := M₃) → HasFFROfLen R n (M := M₂)
  | 0, M₁, M₂, M₃, _, _, _, _, _, _, f, g, hf, hg, hex, ⟨k₁, ⟨e₁⟩⟩, ⟨k₃, ⟨e₃⟩⟩ => by
    obtain ⟨s, hs0⟩ := Module.projective_lifting_property g e₃.toLinearMap hg
    have hs : ∀ w, g (s w) = e₃ w := fun w => LinearMap.congr_fun hs0 w
    let p₁ : (Fin k₁ → R) →ₗ[R] M₂ := f.comp e₁.toLinearMap
    let fwd : (Fin (k₁ + k₃) → R) →ₗ[R] M₂ := (p₁.coprod s).comp (finAddEquiv R k₁ k₃).symm.toLinearMap
    have hmem : ∀ x : M₂, x - s (e₃.symm (g x)) ∈ LinearMap.range f := fun x => by
      rw [hex, LinearMap.mem_ker, map_sub, hs (e₃.symm (g x)),
        e₃.apply_symm_apply, sub_self]
    refine ⟨k₁ + k₃, ⟨LinearEquiv.ofBijective fwd ⟨?_, ?_⟩⟩⟩
    · intro u v huv
      apply (finAddEquiv R k₁ k₃).symm.injective
      set a := (finAddEquiv R k₁ k₃).symm u
      set b := (finAddEquiv R k₁ k₃).symm v
      have h : p₁ a.1 + s a.2 = p₁ b.1 + s b.2 := huv
      have hg' := congrArg g h
      rw [map_add, map_add, show g (p₁ a.1) = 0 from LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨e₁ a.1, rfl⟩),
        show g (p₁ b.1) = 0 from LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨e₁ b.1, rfl⟩),
        zero_add, zero_add, hs a.2, hs b.2] at hg'
      have h2 : a.2 = b.2 := e₃.injective hg'
      rw [h2] at h
      have h1 : a.1 = b.1 := e₁.injective (hf (add_right_cancel h))
      exact Prod.ext h1 h2
    · intro x
      obtain ⟨y, hy⟩ := hmem x
      refine ⟨finAddEquiv R k₁ k₃ (e₁.symm y, e₃.symm (g x)), ?_⟩
      simp only [fwd, p₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, e₁.apply_symm_apply, hy]
      abel
  | n + 1, M₁, M₂, M₃, _, _, _, _, _, _, f, g, hf, hg, hex,
    ⟨k₁, K₁, _, _, i₁, p₁, hi₁, hp₁, hex₁, hK₁⟩,
    ⟨k₃, K₃, _, _, i₃, p₃, hi₃, hp₃, hex₃, hK₃⟩ => by
    obtain ⟨s, hs0⟩ := Module.projective_lifting_property g p₃ hg
    have hs : ∀ w, g (s w) = p₃ w := fun w => LinearMap.congr_fun hs0 w
    let e := finAddEquiv R k₁ k₃
    let p₂ : (Fin (k₁ + k₃) → R) →ₗ[R] M₂ := ((f.comp p₁).coprod s).comp e.symm.toLinearMap
    have hp₂ : Function.Surjective p₂ := fun x => by
      obtain ⟨v₃, hv₃⟩ := hp₃ (g x)
      have hx : x - s v₃ ∈ LinearMap.range f := by
        rw [hex, LinearMap.mem_ker, map_sub, hs v₃, hv₃, sub_self]
      obtain ⟨y₁, hy₁⟩ := hx
      obtain ⟨v₁, hv₁⟩ := hp₁ y₁
      refine ⟨e (v₁, v₃), ?_⟩
      simp only [p₂, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply,
        LinearMap.coprod_apply, hv₁, hy₁]
      abel
    let K₂ := LinearMap.ker p₂
    let fK : K₁ →ₗ[R] K₂ := LinearMap.codRestrict K₂
      (e.toLinearMap.comp ((LinearMap.inl R _ _).comp i₁)) fun x => by
        change f (p₁ (e.symm (e (i₁ x, 0))).1) + s (e.symm (e (i₁ x, 0))).2 = 0
        rw [e.symm_apply_apply, LinearMap.mem_ker.mp (SetLike.le_def.mp hex₁.le ⟨x, rfl⟩), map_zero, map_zero, add_zero]
    have hgK_mem : ∀ z : K₂, (e.symm z.1).2 ∈ LinearMap.range i₃ := fun z => by
      rw [hex₃, LinearMap.mem_ker]
      have hz : g (f (p₁ (e.symm z.1).1) + s (e.symm z.1).2) = g 0 := congrArg g z.2
      rwa [map_add, map_zero, LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨p₁ (e.symm z.1).1, rfl⟩),
        zero_add, hs] at hz
    let gK : K₂ →ₗ[R] K₃ :=
      liftInj i₃ hi₃ ((LinearMap.snd R _ _).comp (e.symm.toLinearMap.comp K₂.subtype)) hgK_mem
    have hfK : Function.Injective fK := fun a b h =>
      hi₁ (congrArg Prod.fst (e.injective (congrArg Subtype.val h)))
    have hgK : Function.Surjective gK := fun y₃ => by
      have hs3 : s (i₃ y₃) ∈ LinearMap.range f := by
        rw [hex, LinearMap.mem_ker, hs,
          LinearMap.mem_ker.mp (SetLike.le_def.mp hex₃.le ⟨y₃, rfl⟩)]
      obtain ⟨m₁, hm₁⟩ := hs3
      obtain ⟨v₁, hv₁⟩ := hp₁ (-m₁)
      have hz : e (v₁, i₃ y₃) ∈ K₂ := by
        change f (p₁ (e.symm (e (v₁, i₃ y₃))).1) + s (e.symm (e (v₁, i₃ y₃))).2 = 0
        rw [e.symm_apply_apply, hv₁, map_neg, hm₁, neg_add_cancel]
      exact ⟨⟨e (v₁, i₃ y₃), hz⟩, hi₃ (by
        let zk : K₂ := ⟨e (v₁, i₃ y₃), hz⟩
        exact (liftInj_spec i₃ hi₃ _ hgK_mem zk).trans (congrArg Prod.snd (e.symm_apply_apply (v₁, i₃ y₃))))⟩
    have hexK : LinearMap.range fK = LinearMap.ker gK := by
      ext z; simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y₁, rfl⟩
        exact hi₃ ((liftInj_spec i₃ hi₃ _ hgK_mem (fK y₁)).trans (by rw [map_zero]; exact congrArg Prod.snd (e.symm_apply_apply (i₁ y₁, (0 : Fin k₃ → R)))))
      · intro hz
        have h2 : (e.symm z.1).2 = 0 := by
          have hgz : i₃ (gK z) = (e.symm z.1).2 := liftInj_spec _ _ _ _ z
          rw [← hgz, hz, map_zero]
        have h1 : (e.symm z.1).1 ∈ LinearMap.range i₁ := by
          rw [hex₁, LinearMap.mem_ker]
          apply hf; rw [map_zero]
          have hzz : f (p₁ (e.symm z.1).1) + s (e.symm z.1).2 = 0 := z.2
          rwa [h2, map_zero, add_zero] at hzz
        obtain ⟨y₁, hy₁⟩ := h1
        exact ⟨y₁, Subtype.ext (e.symm.injective (by
          simp [fK, hy₁, h2.symm]))⟩
    exact ⟨k₁ + k₃, K₂, inferInstance, inferInstance, K₂.subtype, p₂,
      Subtype.val_injective, hp₂, Submodule.range_subtype K₂,
      hasFFR_ext fK gK hfK hgK hexK hK₁ hK₃⟩

private lemma hasFFR_of_ses_mid {R : Type u} [CommRing R] {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    (h1 : HasFFR R M₁) (h3 : HasFFR R M₃) : HasFFR R M₂ := by
  rcases h1 with ⟨n₁, h1⟩; rcases h3 with ⟨n₃, h3⟩
  exact ⟨max n₁ n₃, hasFFR_ext f g hf hg hex
    (hasFFR_le (le_max_left _ _) h1) (hasFFR_le (le_max_right _ _) h3)⟩

private lemma hasFFR_of_ses_right {R : Type u} [CommRing R] {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    (h1 : HasFFR R M₁) (h2 : HasFFR R M₂) (hfg3 : Module.Finite R M₃) : HasFFR R M₃ := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M₃
  obtain ⟨s, hs0⟩ := Module.projective_lifting_property g p hg
  have hs : ∀ w, g (s w) = p w := fun w => LinearMap.congr_fun hs0 w
  -- Pullback: check `0 → ker p → M₂ → M₃` via `0 → M₁ → M₁ ⊕ ker p`? Simply: `p : R^k ↠ M₃`,
  -- form `q := f.coprod s : M₁ × R^k ↠ M₂`! Wait: `q` is surjective onto `M₂` and `ker q ≃ₗ ker p`!
  -- Actually `0 → ker p → M₁ × R^k → M₂ → 0` via `z ↦ (-f⁻¹(s z), z)` and `(m₁, v) ↦ f m₁ + s v`!
  let K := LinearMap.ker p
  have hmem : ∀ z : K, s z.1 ∈ LinearMap.range f := by
    intro z; rw [hex, LinearMap.mem_ker, hs z.1]; exact z.2
  let iK1 : K →ₗ[R] M₁ := liftInj f hf (s.comp K.subtype) hmem
  let iK : K →ₗ[R] (M₁ × (Fin k → R)) := (-iK1).prod K.subtype
  let qK : (M₁ × (Fin k → R)) →ₗ[R] M₂ := f.coprod s
  have hqK : Function.Surjective qK := fun x => by
    obtain ⟨v, hv⟩ := hp (g x)
    have hxmem : x - s v ∈ LinearMap.range f := by
      rw [hex, LinearMap.mem_ker, map_sub, hs v, hv, sub_self]
    obtain ⟨m₁, hm₁⟩ := hxmem
    exact ⟨(m₁, v), by change f m₁ + s v = x; rw [hm₁]; abel⟩
  have hexK : LinearMap.range iK = LinearMap.ker qK := by
    ext ⟨m₁, v⟩; simp only [iK, qK, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coprod_apply]
    constructor
    · rintro ⟨z, hz⟩
      have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
      have h1' : -iK1 z = m₁ := h1; have h2' : z.1 = v := h2
      rw [← h1', ← h2', map_neg, liftInj_spec f hf (s.comp K.subtype) hmem z]; exact neg_add_cancel (s z.1)
    · intro h
      have hvp : v ∈ K := by
        change p v = 0; rw [← hs v]
        have hgh : g (f m₁ + s v) = g 0 := congrArg g h
        rwa [map_add, map_zero, LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨m₁, rfl⟩), zero_add] at hgh
      refine ⟨⟨v, hvp⟩, Prod.ext (hf ?_) rfl⟩
      change f (-iK1 ⟨v, hvp⟩) = f m₁; rw [map_neg, liftInj_spec f hf (s.comp K.subtype) hmem ⟨v, hvp⟩]
      exact neg_eq_of_add_eq_zero_right (add_comm (f m₁) (s v) ▸ h)
  -- Now `0 → K → M₁ × R^k → M₂ → 0` with `HasFFR (M₁ × R^k)` and `HasFFR M₂` ⇒ `HasFFR K` ⇒ `HasFFR M₃`!
  rcases h1 with ⟨n₁, h1⟩
  have h1k : HasFFR R (M₁ × (Fin k → R)) := ⟨n₁, hasFFR_add_free k h1⟩
  -- Deduce `HasFFR K` from `0 → K → N → M₂ → 0` with `HasFFR N` and `HasFFR M₂`:
  have hleft : ∀ {N : Type u} [AddCommGroup N] [Module R N]
      (α : K →ₗ[R] N) (β : N →ₗ[R] M₂),
      Function.Injective α → Function.Surjective β → LinearMap.range α = LinearMap.ker β →
      HasFFR R N → HasFFR R M₂ → HasFFR R K := by
    intro N _ _ α β hα hβ hex' ⟨nN, hN⟩ ⟨nM, hM⟩
    obtain ⟨r, L, _, _, jL, qL, hjL, hqL, hexL, hL⟩ := hasFFROfLen_succ hN
    -- `β ∘ qL : R^r ↠ M₂` has kernel `E` fitting into `0 → L → E → K → 0`, and `HasFFR E` by `hasFFR_syzygy`!
    -- Even better: induct on `nL`! Actually we only need `hasFFR_syzygy` for `0 → I → R^1 → R/I → 0`
    -- and `hasFFR_of_ses_right` for `0 → F → F → M → 0` where `N = M₁ × R^k` has `h1`!
    -- General proof by induction on `nL`: if `L` is free (`nN = 0`), then `0 → R^r_L → E → K → 0`!
    let E := LinearMap.ker (β.comp qL)
    obtain ⟨nE, hE⟩ := hasFFR_syzygy E.subtype (β.comp qL) Subtype.val_injective
      (hβ.comp hqL) (Submodule.range_subtype E) hM
    -- And `0 → L → E → K → 0` reduces `nN` to `nN - 1`!
    suffices ∀ (m : ℕ) {A B C : Type u} [AddCommGroup A] [Module R A]
        [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        (u : A →ₗ[R] B) (v : B →ₗ[R] C),
        Function.Injective u → Function.Surjective v → LinearMap.range u = LinearMap.ker v →
        HasFFROfLen R m (M := A) → HasFFR R B → HasFFR R C by
      have hjE : ∀ y, jL y ∈ E := fun y => by
        simp [E, LinearMap.mem_ker.mp (SetLike.le_def.mp hexL.le ⟨y, rfl⟩)]
      let u : L →ₗ[R] E := LinearMap.codRestrict E jL hjE
      have hv_mem : ∀ e : E, qL e.1 ∈ LinearMap.range α := by
        intro e; rw [hex']; exact e.2
      let v : E →ₗ[R] K := liftInj α hα (qL.comp E.subtype) hv_mem
      have hv_surj : Function.Surjective v := fun z => by
        obtain ⟨w, hw⟩ := hqL (α z)
        have hwE : w ∈ E := by
          simp [E, hw, LinearMap.mem_ker.mp (hex' ▸ LinearMap.mem_range_self α z)]
        exact ⟨⟨w, hwE⟩, hα (by exact (liftInj_spec α hα (qL.comp E.subtype) hv_mem ⟨w, hwE⟩).trans hw)⟩
      have hex_uv : LinearMap.range u = LinearMap.ker v := by
        ext e; simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨y, rfl⟩
          exact hα ((liftInj_spec α hα (qL.comp E.subtype) hv_mem (u y)).trans ((LinearMap.mem_ker.mp (SetLike.le_def.mp hexL.le ⟨y, rfl⟩)).trans (map_zero α).symm))
        · intro he
          have hqm : e.1 ∈ LinearMap.range jL := by
            have hve : α (v e) = qL e.1 := liftInj_spec α hα (qL.comp E.subtype) hv_mem e
            have hq0 : qL e.1 = 0 := by rw [← hve, show v e = 0 from he, map_zero]
            rw [hexL]; exact LinearMap.mem_ker.mpr hq0
          obtain ⟨y, hy⟩ := hqm
          exact ⟨y, Subtype.ext hy⟩
      exact this nN u v (fun a b h => hjL (congrArg Subtype.val h)) hv_surj hex_uv hL ⟨nE, hE⟩
    intro m
    induction m with
    | zero =>
      intro A B C _ _ _ _ _ _ u v hu hv hex_uv ⟨kA, ⟨eA⟩⟩ ⟨nB, hB⟩
      obtain ⟨kB, LB, _, _, jB, qB, hjB, hqB, hexB, hLB⟩ := hasFFROfLen_succ hB
      -- Lift `u ∘ eA : R^{kA} → B` along `qB : R^{kB} ↠ B` to `sA : R^{kA} → R^{kB}`!
      -- Then `v ∘ qB : R^{kB} ↠ C` has kernel `EB` fitting into `0 → LB → EB → R^{kA} → 0`
      -- (splits: `EB ≃ₗ LB × R^{kA}`!), so `HasFFR EB`, hence `HasFFR C`!
      obtain ⟨sA, hsA0⟩ := Module.projective_lifting_property qB (u.comp eA.toLinearMap) hqB
      have hsA : ∀ w, qB (sA w) = u (eA w) := fun w => LinearMap.congr_fun hsA0 w
      let EB := LinearMap.ker (v.comp qB)
      have hsAE : ∀ w, sA w ∈ EB := fun w => by
        simp only [EB, LinearMap.mem_ker, LinearMap.comp_apply, hsA]
        exact LinearMap.mem_ker.mp (SetLike.le_def.mp hex_uv.le ⟨eA w, rfl⟩)
      let sE : (Fin kA → R) →ₗ[R] EB := LinearMap.codRestrict EB sA hsAE
      have hjBE : ∀ y, jB y ∈ EB := fun y => by
        simp [EB, LinearMap.mem_ker.mp (SetLike.le_def.mp hexB.le ⟨y, rfl⟩)]
      let jE : LB →ₗ[R] EB := LinearMap.codRestrict EB jB hjBE
      have hmemA : ∀ e : EB, qB e.1 ∈ LinearMap.range u := fun e => by rw [hex_uv]; exact e.2
      let πA0 : EB →ₗ[R] A := liftInj u hu (qB.comp EB.subtype) hmemA
      let πA : EB →ₗ[R] (Fin kA → R) := eA.symm.toLinearMap.comp πA0
      have hπA_spec : ∀ e : EB, u (eA (πA e)) = qB e.1 := fun e => by
        change u (eA (eA.symm (πA0 e))) = qB e.1
        rw [eA.apply_symm_apply]; exact liftInj_spec _ _ _ _ e
      have hmemLB : ∀ e : EB, (e - sE (πA e)).1 ∈ LinearMap.range jB := fun e => by
        rw [hexB, LinearMap.mem_ker]
        change qB (e.1 - sA (πA e)) = 0
        rw [map_sub, hsA, hπA_spec, sub_self]
      let bwdEB1 : EB →ₗ[R] LB := liftInj jB hjB (EB.subtype.comp (LinearMap.id - sE.comp πA)) hmemLB
      let eEB : (LB × (Fin kA → R)) ≃ₗ[R] EB :=
        LinearEquiv.ofLinearMap (jE.coprod sE) (bwdEB1.prod πA)
          (LinearMap.ext fun e => Subtype.ext (by
            change jB (bwdEB1 e) + sA (πA e) = e.1
            rw [liftInj_spec jB hjB _ hmemLB e]; change (e.1 - sA (πA e)) + sA (πA e) = e.1; abel))
          (LinearMap.ext fun ⟨y, w⟩ =>
            have hπj : πA (jE y) = 0 := eA.injective (hu (by
              rw [map_zero, map_zero, hπA_spec]
              exact LinearMap.mem_ker.mp (SetLike.le_def.mp hexB.le ⟨y, rfl⟩)))
            have hπs : πA (sE w) = w := eA.injective (hu (by
              rw [hπA_spec]; exact hsA w))
            Prod.ext (hjB (by
              change jB (bwdEB1 (jE y + sE w)) = jB y
              rw [liftInj_spec jB hjB _ hmemLB (jE y + sE w)]
              change (jB y + sA w) - sA (πA (jE y + sE w)) = jB y
              rw [map_add πA, hπj, zero_add, hπs, add_sub_cancel_right]))
              (by change πA (jE y + sE w) = w; rw [map_add πA, hπj, zero_add, hπs]))
      exact ⟨nB + 1, kB, EB, inferInstance, inferInstance, EB.subtype, v.comp qB,
        Subtype.val_injective, hv.comp hqB, Submodule.range_subtype EB,
        hasFFR_of_equiv eEB (hasFFR_add_free kA hLB)⟩
    | succ m ih =>
      intro A B C _ _ _ _ _ _ u v hu hv hex_uv ⟨kA, KA, _, _, iA, pA, hiA, hpA, hexA, hKA⟩ ⟨nB, hB⟩
      obtain ⟨kB, LB, _, _, jB, qB, hjB, hqB, hexB, hLB⟩ := hasFFROfLen_succ hB
      -- `0 → KA → R^{kA} → A → 0` and `0 → A → B → C → 0`:
      -- Lift `u ∘ pA : R^{kA} → B` along `qB : R^{kB} ↠ B` to `sA : R^{kA} → R^{kB}`.
      -- Form `(sA, id) : R^{kA} → R^{kB}`, let `EB = ker(v ∘ qB)`:
      -- then `0 → KA → LB × R^{kA} → EB → 0` is exact, so `ih` gives `HasFFR EB`, hence `HasFFR C`!
      obtain ⟨sA, hsA0⟩ := Module.projective_lifting_property qB (u.comp pA) hqB
      have hsA : ∀ w, qB (sA w) = u (pA w) := fun w => LinearMap.congr_fun hsA0 w
      let EB := LinearMap.ker (v.comp qB)
      have hsurjEB : ∀ e : EB, ∃ (y : LB) (w : Fin kA → R), jB y + sA w = e.1 := fun e => by
        obtain ⟨a, ha⟩ : qB e.1 ∈ LinearMap.range u := by rw [hex_uv]; exact e.2
        obtain ⟨w, hw⟩ := hpA a
        have hm : e.1 - sA w ∈ LinearMap.range jB := by
          rw [hexB, LinearMap.mem_ker, map_sub, hsA w, hw, ha, sub_self]
        obtain ⟨y, hy⟩ := hm
        exact ⟨y, w, by rw [hy]; abel⟩
      let qEB : (LB × (Fin kA → R)) →ₗ[R] EB :=
        LinearMap.codRestrict EB (jB.coprod sA) fun ⟨y, w⟩ => by
          change v (qB (jB y + sA w)) = 0
          rw [map_add, LinearMap.mem_ker.mp (SetLike.le_def.mp hexB.le ⟨y, rfl⟩), zero_add, hsA w]
          exact LinearMap.mem_ker.mp (SetLike.le_def.mp hex_uv.le ⟨pA w, rfl⟩)
      have hqEB : Function.Surjective qEB := fun e => by
        obtain ⟨y, w, h⟩ := hsurjEB e
        exact ⟨(y, w), Subtype.ext h⟩
      have hiEB_mem : ∀ z : KA, sA (iA z) ∈ LinearMap.range jB := fun z => by
        rw [hexB, LinearMap.mem_ker, hsA (iA z),
          LinearMap.mem_ker.mp (SetLike.le_def.mp hexA.le ⟨z, rfl⟩), map_zero]
      let iEB1 : KA →ₗ[R] LB := liftInj jB hjB (sA.comp iA) hiEB_mem
      let iEB : KA →ₗ[R] (LB × (Fin kA → R)) := (-iEB1).prod iA
      have hiEB : Function.Injective iEB := fun a b h => hiA (congrArg Prod.snd h)
      have hexEB : LinearMap.range iEB = LinearMap.ker qEB := by
        ext ⟨y, w⟩; simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨z, hz⟩
          have h1 : -iEB1 z = y := congrArg Prod.fst hz
          have h2 : iA z = w := congrArg Prod.snd hz
          apply Subtype.ext
          change jB y + sA w = 0
          rw [← h1, ← h2, map_neg, liftInj_spec jB hjB (sA.comp iA) hiEB_mem z]
          exact neg_add_cancel (sA (iA z))
        · intro h
          have hw0 : jB y + sA w = 0 := congrArg Subtype.val h
          have hwA : w ∈ LinearMap.range iA := by
            rw [hexA, LinearMap.mem_ker]; apply hu; rw [map_zero, ← hsA w]
            have := congrArg qB hw0
            rw [map_add, map_zero,
              LinearMap.mem_ker.mp (SetLike.le_def.mp hexB.le ⟨y, rfl⟩), zero_add] at this
            exact this
          obtain ⟨z, rfl⟩ := hwA
          refine ⟨z, Prod.ext (hjB ?_) rfl⟩
          change jB (-iEB1 z) = jB y
          rw [map_neg, liftInj_spec jB hjB (sA.comp iA) hiEB_mem z]
          exact neg_eq_of_add_eq_zero_right (add_comm (jB y) (sA (iA z)) ▸ hw0)
      obtain ⟨nEB, hEB⟩ := ih iEB qEB hiEB hqEB hexEB hKA ⟨nB, hasFFR_add_free kA hLB⟩
      exact ⟨nEB + 1, kB, EB, inferInstance, inferInstance, EB.subtype, v.comp qB,
        Subtype.val_injective, hv.comp hqB, Submodule.range_subtype EB, hEB⟩
  obtain ⟨nK, hK⟩ := hleft iK qK (fun a b h => Subtype.ext (congrArg Prod.snd h)) hqK hexK h1k h2
  exact ⟨nK + 1, k, K, inferInstance, inferInstance, K.subtype, p,
    Subtype.val_injective, hp, Submodule.range_subtype K, hK⟩

/-- Over a nontrivial ring `R` with `HasUnimodularProp R` over which every finite `R`-module has a
finite free resolution, every finite projective `R`-module (in any universe `v`) is free! -/
private theorem free_of_unimod_and_ffr {R : Type u} [CommRing R] [Nontrivial R]
    (hunim : HasUnimodularProp R)
    (hffr : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → HasFFR R M)
    (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.Free R P := by
  -- Realize `P` in universe `u` as a direct summand (`range (s ∘ p)`) of `Fin k → R`!
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R P
  obtain ⟨s, hs0⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hs : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs0 x
  let Q : Submodule R (Fin k → R) := LinearMap.range s
  have hs_inj : Function.Injective s := fun x y h => by
    have := congrArg p h
    rwa [hs x, hs y] at this
  let ePQ : P ≃ₗ[R] Q := LinearEquiv.ofInjective s hs_inj
  have : Module.Finite R Q := Module.Finite.equiv ePQ
  have hQproj : Module.Projective R Q := Module.Projective.of_equiv ePQ
  obtain ⟨n, hQffr⟩ := hffr Q inferInstance
  obtain ⟨a, b, hstab⟩ := stablyFree_of_hasFFR hQproj hQffr
  have : Module.Free R Q := free_of_stablyFree hunim hstab
  exact Module.Free.of_equiv ePQ.symm

end SuslinAndFFR

open OMA.S_mo_479986

/-! ### Section 2: Ultrametric Banach `K`-algebra structure and last-variable slicing -/

section PolydiscBanach

open Polynomial

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

private lemma weight_pos {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (α : Fin n →₀ ℕ) :
    0 < polyradiusWeight ρ α :=
  Finset.prod_pos fun i _ => pow_pos (hρ i) (α i)

private lemma weight_nonneg {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (α : Fin n →₀ ℕ) :
    0 ≤ polyradiusWeight ρ α :=
  (weight_pos hρ α).le

private lemma weight_zero {n : ℕ} (ρ : Fin n → ℝ) : polyradiusWeight ρ 0 = 1 := by
  simp [polyradiusWeight]

private lemma weight_add {n : ℕ} (ρ : Fin n → ℝ) (α β : Fin n →₀ ℕ) :
    polyradiusWeight ρ (α + β) = polyradiusWeight ρ α * polyradiusWeight ρ β := by
  simp [polyradiusWeight, pow_add, Finset.prod_mul_distrib]

private lemma weight_single {n : ℕ} (ρ : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    polyradiusWeight ρ (Finsupp.single i k) = ρ i ^ k := by
  rw [polyradiusWeight, Finset.prod_eq_single i
    (fun j _ hji => by rw [Finsupp.single_eq_of_ne hji, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

private lemma weight_mono {n : ℕ} {ρ σ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hle : ∀ i, ρ i ≤ σ i) (α : Fin n →₀ ℕ) :
    polyradiusWeight ρ α ≤ polyradiusWeight σ α :=
  Finset.prod_le_prod (fun i _ => (pow_pos (hρ i) _).le)
    (fun i _ => pow_le_pow_left₀ (hρ i).le (hle i) _)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma isRestricted_of_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} {g : (Fin n →₀ ℕ) → ℝ}
    (hg : Filter.Tendsto g Filter.cofinite (nhds 0))
    (hle : ∀ α, ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α ≤ g α) :
    IsRestrictedSeries ρ f :=
  squeeze_zero (fun α => mul_nonneg (norm_nonneg _) (weight_nonneg hρ α)) hle hg

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma isRestricted_mono {n : ℕ} {ρ σ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hle : ∀ i, ρ i ≤ σ i) {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries σ f) :
    IsRestrictedSeries ρ f :=
  isRestricted_of_le hρ hf fun α =>
    mul_le_mul_of_nonneg_left (weight_mono hρ hle α) (norm_nonneg _)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma isRestricted_of_finite_support {n : ℕ} {ρ : Fin n → ℝ}
    {f : MvPowerSeries (Fin n) K} (hs : {α : Fin n →₀ ℕ | MvPowerSeries.coeff α f ≠ 0}.Finite) :
    IsRestrictedSeries ρ f :=
  tendsto_const_nhds.congr' <| Filter.eventually_cofinite.mpr <| hs.subset fun α hα => by
    intro h0; apply hα; simp [h0]

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma finite_ge_of_restricted {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries ρ f) {ε : ℝ} (hε : 0 < ε) :
    {α : Fin n →₀ ℕ | ε ≤ ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α}.Finite := by
  refine (Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hf ε hε)).subset ?_
  intro α hα hlt
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))] at hlt
  exact not_lt_of_ge hα hlt

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma bddAbove_of_restricted {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries ρ f) :
    BddAbove (Set.range fun α : Fin n →₀ ℕ =>
      ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α) := by
  have hs := finite_ge_of_restricted hρ hf zero_lt_one
  refine ⟨1 + ∑ α ∈ hs.toFinset, ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α, ?_⟩
  rintro _ ⟨α, rfl⟩
  have hsum : 0 ≤ ∑ β ∈ hs.toFinset, ‖MvPowerSeries.coeff β f‖ * polyradiusWeight ρ β :=
    Finset.sum_nonneg fun β _ => mul_nonneg (norm_nonneg _) (weight_nonneg hρ β)
  by_cases hα : 1 ≤ ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α
  · have := Finset.single_le_sum
      (f := fun β => ‖MvPowerSeries.coeff β f‖ * polyradiusWeight ρ β)
      (fun β _ => mul_nonneg (norm_nonneg _) (weight_nonneg hρ β)) (hs.mem_toFinset.mpr hα)
    linarith
  · linarith

/-- Gauss norm `‖f‖_ρ = sup_α ‖c_α‖ · ρ^α` on `K⟨ρ₁⁻¹ t₁, ..., ρₙ⁻¹ tₙ⟩`. -/
private noncomputable def gaussNorm {n : ℕ} (ρ : Fin n → ℝ) (f : MvPowerSeries (Fin n) K) : ℝ :=
  ⨆ α : Fin n →₀ ℕ, ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma term_le_gaussNorm {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries ρ f) (α : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α ≤ gaussNorm ρ f :=
  le_ciSup (bddAbove_of_restricted hρ hf) α

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_nonneg {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : MvPowerSeries (Fin n) K) : 0 ≤ gaussNorm ρ f :=
  Real.iSup_nonneg fun α => mul_nonneg (norm_nonneg _) (weight_nonneg hρ α)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_le {n : ℕ} {ρ : Fin n → ℝ} {f : MvPowerSeries (Fin n) K}
    {C : ℝ} (_hC : 0 ≤ C) (h : ∀ α, ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α ≤ C) :
    gaussNorm ρ f ≤ C :=
  ciSup_le fun α => h α

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_zero {n : ℕ} (ρ : Fin n → ℝ) :
    gaussNorm ρ (0 : MvPowerSeries (Fin n) K) = 0 := by
  simp [gaussNorm]

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_neg {n : ℕ} (ρ : Fin n → ℝ) (f : MvPowerSeries (Fin n) K) :
    gaussNorm ρ (-f) = gaussNorm ρ f := by
  simp [gaussNorm]

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_smul {n : ℕ} {ρ : Fin n → ℝ} (_hρ : ∀ i, 0 < ρ i) (c : K)
    (f : MvPowerSeries (Fin n) K) :
    gaussNorm ρ (c • f) = ‖c‖ * gaussNorm ρ f := by
  simp only [gaussNorm, map_smul, smul_eq_mul, norm_mul, mul_assoc, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_C {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (c : K) :
    gaussNorm ρ (MvPowerSeries.C c) = ‖c‖ := by
  apply le_antisymm
  · refine gaussNorm_le (norm_nonneg c) fun α => ?_
    rw [MvPowerSeries.coeff_C]
    split_ifs with h
    · subst h; rw [weight_zero, mul_one]
    · rw [norm_zero, zero_mul]; exact norm_nonneg c
  · have hf : IsRestrictedSeries ρ (MvPowerSeries.C c) :=
      isRestricted_of_finite_support ((Set.finite_singleton (0 : Fin n →₀ ℕ)).subset fun α hα => by
        by_contra h0; exact hα (by rw [MvPowerSeries.coeff_C, if_neg (Set.notMem_singleton_iff.mp h0)]))
    simpa [MvPowerSeries.coeff_zero_C, weight_zero] using term_le_gaussNorm hρ hf 0

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_one {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) :
    gaussNorm ρ (1 : MvPowerSeries (Fin n) K) = 1 := by
  simpa using gaussNorm_C (K := K) hρ 1

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_X {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (i : Fin n) :
    gaussNorm ρ (MvPowerSeries.X i : MvPowerSeries (Fin n) K) = ρ i := by
  apply le_antisymm
  · refine gaussNorm_le (hρ i).le fun α => ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp [weight_single]
    · simp [(hρ i).le]
  · have hf : IsRestrictedSeries ρ (MvPowerSeries.X i : MvPowerSeries (Fin n) K) :=
      isRestricted_of_finite_support
        ((Set.finite_singleton (Finsupp.single i 1)).subset fun α hα => by
          by_contra h0; exact hα (by rw [MvPowerSeries.coeff_X, if_neg (Set.notMem_singleton_iff.mp h0)]))
    simpa [MvPowerSeries.coeff_X, weight_single] using term_le_gaussNorm hρ hf (Finsupp.single i 1)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma isRestricted_X {n : ℕ} {ρ : Fin n → ℝ} (i : Fin n) :
    IsRestrictedSeries (K := K) ρ (MvPowerSeries.X i) :=
  isRestricted_of_finite_support
    ((Set.finite_singleton (Finsupp.single i 1)).subset fun α hα => by
      by_contra h0; exact hα (by rw [MvPowerSeries.coeff_X, if_neg (Set.notMem_singleton_iff.mp h0)]))

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_eq_zero_iff {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries ρ f) :
    gaussNorm ρ f = 0 ↔ f = 0 := by
  constructor
  · intro h; ext α
    have h0 := le_antisymm ((term_le_gaussNorm hρ hf α).trans h.le)
      (mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))
    simpa using (mul_eq_zero.mp h0).resolve_right (weight_pos hρ α).ne'
  · rintro rfl; exact gaussNorm_zero ρ

omit [CompleteSpace K] in
private lemma gaussNorm_add_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f g : MvPowerSeries (Fin n) K}
    (hf : IsRestrictedSeries ρ f) (hg : IsRestrictedSeries ρ g) :
    gaussNorm ρ (f + g) ≤ max (gaussNorm ρ f) (gaussNorm ρ g) :=
  gaussNorm_le (le_max_of_le_left (gaussNorm_nonneg hρ f)) fun α => by
    rw [map_add]
    calc ‖MvPowerSeries.coeff α f + MvPowerSeries.coeff α g‖ * polyradiusWeight ρ α
        ≤ max ‖MvPowerSeries.coeff α f‖ ‖MvPowerSeries.coeff α g‖ * polyradiusWeight ρ α :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (weight_nonneg hρ α)
      _ = max (‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α)
              (‖MvPowerSeries.coeff α g‖ * polyradiusWeight ρ α) :=
          max_mul_of_nonneg _ _ (weight_nonneg hρ α)
      _ ≤ max (gaussNorm ρ f) (gaussNorm ρ g) :=
          max_le_max (term_le_gaussNorm hρ hf α) (term_le_gaussNorm hρ hg α)

omit [CompleteSpace K] in
private lemma gaussNorm_mul_le {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f g : MvPowerSeries (Fin n) K}
    (hf : IsRestrictedSeries ρ f) (hg : IsRestrictedSeries ρ g) :
    gaussNorm ρ (f * g) ≤ gaussNorm ρ f * gaussNorm ρ g := by
  have hprod : 0 ≤ gaussNorm ρ f * gaussNorm ρ g :=
    mul_nonneg (gaussNorm_nonneg hρ f) (gaussNorm_nonneg hρ g)
  refine gaussNorm_le hprod fun α => ?_
  rw [MvPowerSeries.coeff_mul, ← le_div_iff₀ (weight_pos hρ α)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg hprod (weight_nonneg hρ α)) fun q hq => ?_
  rw [le_div_iff₀ (weight_pos hρ α), norm_mul,
    ← Finset.mem_antidiagonal.mp hq, weight_add, mul_mul_mul_comm]
  exact mul_le_mul (term_le_gaussNorm hρ hf q.1) (term_le_gaussNorm hρ hg q.2)
    (mul_nonneg (norm_nonneg _) (weight_nonneg hρ q.2)) (gaussNorm_nonneg hρ f)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma gaussNorm_mono {n : ℕ} {ρ σ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hσ : ∀ i, 0 < σ i) (hle : ∀ i, ρ i ≤ σ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries σ f) :
    gaussNorm ρ f ≤ gaussNorm σ f :=
  gaussNorm_le (gaussNorm_nonneg hσ f) fun α =>
    (mul_le_mul_of_nonneg_left (weight_mono hρ hle α) (norm_nonneg _)).trans
      (term_le_gaussNorm hσ hf α)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma exists_spectral_gap {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : MvPowerSeries (Fin n) K} (hf : IsRestrictedSeries ρ f) (hne : f ≠ 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ α : Fin n →₀ ℕ,
      ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α ≠ gaussNorm ρ f →
      ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α ≤ θ * gaussNorm ρ f := by
  have hpos : 0 < gaussNorm ρ f :=
    lt_of_le_of_ne (gaussNorm_nonneg hρ f) (fun h => hne ((gaussNorm_eq_zero_iff hρ hf).mp h.symm))
  have hs := finite_ge_of_restricted hρ hf (half_pos hpos)
  let t := hs.toFinset.filter
    (fun α => ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α < gaussNorm ρ f)
  by_cases ht : t.Nonempty
  · obtain ⟨α₀, hα₀, hmax⟩ := t.exists_max_image
      (fun α => ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α) ht
    let v₀ := ‖MvPowerSeries.coeff α₀ f‖ * polyradiusWeight ρ α₀
    have hv₀_lt : v₀ < gaussNorm ρ f := (Finset.mem_filter.mp hα₀).2
    have hv₀_ge : gaussNorm ρ f / 2 ≤ v₀ := hs.mem_toFinset.mp (Finset.mem_filter.mp hα₀).1
    refine ⟨v₀ / gaussNorm ρ f, div_nonneg (by linarith) hpos.le,
      (div_lt_one hpos).mpr hv₀_lt, fun α hα => ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    have hlt := lt_of_le_of_ne (term_le_gaussNorm hρ hf α) hα
    by_cases hge : gaussNorm ρ f / 2 ≤ ‖MvPowerSeries.coeff α f‖ * polyradiusWeight ρ α
    · exact hmax α (Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hge, hlt⟩)
    · linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    refine ⟨1 / 2, by norm_num, by norm_num, fun α hα => ?_⟩
    have hlt := lt_of_le_of_ne (term_le_gaussNorm hρ hf α) hα
    by_contra hgt; push Not at hgt
    exact Finset.notMem_empty α
      (ht ▸ Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (by change gaussNorm ρ f / 2 ≤ _; linarith), hlt⟩)

/-- Wrapper type `TateAlg K ρ hρ` equipping `polydiscAlgebra K ρ hρ` with its canonical ultrametric
Banach `K`-algebra instances (`NormedCommRing`, `NormedAlgebra K`, `IsUltrametricDist`,
`CompleteSpace`). -/
structure TateAlg (K : Type u) [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) : Type u where
  val : MvPowerSeries (Fin n) K
  prop : IsRestrictedSeries ρ val

namespace TateAlg

variable {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}

omit [CompleteSpace K] in
private lemma ext {f g : TateAlg K ρ hρ} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

omit [CompleteSpace K] in
private lemma add_prop (f g : TateAlg K ρ hρ) : IsRestrictedSeries ρ (f.val + g.val) :=
  squeeze_zero (fun α => mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))
    (fun α => (mul_le_mul_of_nonneg_right ((map_add (MvPowerSeries.coeff α) f.val g.val).symm ▸
        norm_add_le _ _) (weight_nonneg hρ α)).trans_eq (add_mul _ _ _))
    (by simpa using Filter.Tendsto.add f.prop g.prop)

omit [CompleteSpace K] in
private lemma mul_prop (f g : TateAlg K ρ hρ) : IsRestrictedSeries ρ (f.val * g.val) := by
  unfold IsRestrictedSeries; rw [Metric.tendsto_nhds]
  intro ε hε
  let Mf := 1 + gaussNorm ρ f.val
  let Mg := 1 + gaussNorm ρ g.val
  have hMf : 0 < Mf := by linarith [gaussNorm_nonneg hρ f.val]
  have hMg : 0 < Mg := by linarith [gaussNorm_nonneg hρ g.val]
  have hsf := finite_ge_of_restricted hρ f.prop (div_pos (half_pos hε) hMg)
  have hsg := finite_ge_of_restricted hρ g.prop (div_pos (half_pos hε) hMf)
  refine Filter.mem_cofinite.mpr ((hsf.image2 (· + ·) hsg).subset fun α hα => ?_)
  have hge : ε ≤ ‖MvPowerSeries.coeff α (f.val * g.val)‖ * polyradiusWeight ρ α := by
    by_contra hlt; apply hα
    change dist _ (0 : ℝ) < ε
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))]
    linarith
  have hterm : ∃ q ∈ Finset.antidiagonal α,
      ε / 2 ≤ (‖MvPowerSeries.coeff q.1 f.val‖ * polyradiusWeight ρ q.1) *
        (‖MvPowerSeries.coeff q.2 g.val‖ * polyradiusWeight ρ q.2) := by
    by_contra hno; push Not at hno
    have hle : ‖MvPowerSeries.coeff α (f.val * g.val)‖ ≤ (ε / 2) / polyradiusWeight ρ α := by
      rw [MvPowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (div_nonneg (by linarith) (weight_nonneg hρ α)) fun q hq => ?_
      rw [le_div_iff₀ (weight_pos hρ α), norm_mul, ← Finset.mem_antidiagonal.mp hq,
        weight_add, mul_mul_mul_comm]
      exact (hno q hq).le
    have := (le_div_iff₀ (weight_pos hρ α)).mp hle
    linarith
  rcases hterm with ⟨q, hq, hqε⟩
  refine ⟨q.1, ?_, q.2, ?_, Finset.mem_antidiagonal.mp hq⟩
  · change (ε / 2) / Mg ≤ _
    by_contra h1; push Not at h1
    have hb2 : ‖MvPowerSeries.coeff q.2 g.val‖ * polyradiusWeight ρ q.2 < Mg := by
      linarith [term_le_gaussNorm hρ g.prop q.2]
    have : (‖MvPowerSeries.coeff q.1 f.val‖ * polyradiusWeight ρ q.1) *
        (‖MvPowerSeries.coeff q.2 g.val‖ * polyradiusWeight ρ q.2) ≤ (ε / 2 / Mg) * Mg :=
      mul_le_mul h1.le hb2.le (mul_nonneg (norm_nonneg _) (weight_nonneg hρ q.2))
        (div_nonneg (by linarith) hMg.le)
    rw [div_mul_cancel₀ _ hMg.ne'] at this
    -- strict if q.2 term > 0, and if 0 then product is 0 < ε/2
    rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (MvPowerSeries.coeff q.2 g.val))
        (weight_nonneg hρ q.2)) with h0 | hpos2
    · rw [← h0, mul_zero] at hqε; linarith
    · have hst : (‖MvPowerSeries.coeff q.1 f.val‖ * polyradiusWeight ρ q.1) *
          (‖MvPowerSeries.coeff q.2 g.val‖ * polyradiusWeight ρ q.2) < (ε / 2 / Mg) * Mg :=
        (mul_lt_mul_of_pos_right h1 hpos2).trans_le
          (mul_le_mul_of_nonneg_left hb2.le (div_nonneg (by linarith) hMg.le))
      rw [div_mul_cancel₀ _ hMg.ne'] at hst; linarith
  · change (ε / 2) / Mf ≤ _
    by_contra h2; push Not at h2
    have hb1 : ‖MvPowerSeries.coeff q.1 f.val‖ * polyradiusWeight ρ q.1 < Mf := by
      linarith [term_le_gaussNorm hρ f.prop q.1]
    rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (MvPowerSeries.coeff q.1 f.val))
        (weight_nonneg hρ q.1)) with h0 | hpos1
    · rw [← h0, zero_mul] at hqε; linarith
    · have hst : (‖MvPowerSeries.coeff q.1 f.val‖ * polyradiusWeight ρ q.1) *
          (‖MvPowerSeries.coeff q.2 g.val‖ * polyradiusWeight ρ q.2) < Mf * (ε / 2 / Mf) :=
        (mul_lt_mul_of_pos_left h2 hpos1).trans_le
          (mul_le_mul_of_nonneg_right hb1.le (div_nonneg (by linarith) hMf.le))
      rw [mul_div_cancel₀ _ hMf.ne'] at hst; linarith

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma C_prop (c : K) : IsRestrictedSeries ρ (MvPowerSeries.C c) :=
  isRestricted_of_finite_support
    ((Set.finite_singleton (0 : Fin n →₀ ℕ)).subset fun α hα => by
      by_contra h0; exact hα (by rw [MvPowerSeries.coeff_C, if_neg (Set.notMem_singleton_iff.mp h0)]))

omit [CompleteSpace K] in
noncomputable instance : CommRing (TateAlg K ρ hρ) where
  zero := ⟨0, by simpa using C_prop (K := K) (ρ := ρ) 0⟩
  one := ⟨1, by simpa using C_prop (K := K) (ρ := ρ) 1⟩
  add f g := ⟨f.val + g.val, add_prop f g⟩
  neg f := ⟨-f.val, by simpa [IsRestrictedSeries] using f.prop⟩
  sub f g := ⟨f.val - g.val, by rw [sub_eq_add_neg]; exact add_prop f ⟨-g.val, by simpa [IsRestrictedSeries] using g.prop⟩⟩
  mul f g := ⟨f.val * g.val, mul_prop f g⟩
  nsmul m f := ⟨m • f.val, by
    simpa [nsmul_eq_mul] using mul_prop ⟨m, by simpa using C_prop (K := K) (ρ := ρ) m⟩ f⟩
  zsmul m f := ⟨m • f.val, by
    simpa [zsmul_eq_mul] using mul_prop ⟨m, by simpa using C_prop (K := K) (ρ := ρ) m⟩ f⟩
  npow m f := ⟨f.val ^ m, by
    induction m with
    | zero => rw [pow_zero]; simpa using C_prop (K := K) (ρ := ρ) 1
    | succ m ih => rw [pow_succ]; exact mul_prop ⟨f.val ^ m, ih⟩ f⟩
  natCast m := ⟨m, by simpa using C_prop (K := K) (ρ := ρ) m⟩
  intCast m := ⟨m, by simpa using C_prop (K := K) (ρ := ρ) m⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  mul_comm _ _ := ext (mul_comm _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _)
  intCast_ofNat _ := ext (Int.cast_natCast _)
  intCast_negSucc _ := ext (Int.cast_negSucc _)

omit [CompleteSpace K] in
noncomputable instance : NormedCommRing (TateAlg K ρ hρ) :=
  { (inferInstance : CommRing (TateAlg K ρ hρ)) with
  norm f := gaussNorm ρ f.val
  dist f g := gaussNorm ρ (f.val - g.val)
  dist_self f := by rw [sub_self, gaussNorm_zero]
  dist_comm f g := by
    rw [← neg_sub, gaussNorm_neg]
  dist_triangle f g h := by
    have heq : f.val - h.val = (f.val - g.val) + (g.val - h.val) := by abel
    rw [heq]
    exact (gaussNorm_add_le hρ (f - g).prop (g - h).prop).trans
      (max_le_add_of_nonneg (gaussNorm_nonneg hρ _) (gaussNorm_nonneg hρ _))
  eq_of_dist_eq_zero {f g} h := ext (sub_eq_zero.mp ((gaussNorm_eq_zero_iff hρ (f - g).prop).mp h))
  dist_eq f g := by
    change gaussNorm ρ (f.val - g.val) = gaussNorm ρ (-f.val + g.val)
    rw [show f.val - g.val = -(-f.val + g.val) by abel, gaussNorm_neg]
  norm_mul_le f g := gaussNorm_mul_le hρ f.prop g.prop
  mul_comm := mul_comm }

omit [CompleteSpace K] in
instance : NormOneClass (TateAlg K ρ hρ) where
  norm_one := gaussNorm_one hρ

omit [CompleteSpace K] in
@[simp] private lemma val_zero : (0 : TateAlg K ρ hρ).val = 0 := rfl
omit [CompleteSpace K] in
@[simp] private lemma val_one : (1 : TateAlg K ρ hρ).val = 1 := rfl
omit [CompleteSpace K] in
@[simp] private lemma val_add (f g : TateAlg K ρ hρ) : (f + g).val = f.val + g.val := rfl
omit [CompleteSpace K] in
@[simp] private lemma val_sub (f g : TateAlg K ρ hρ) : (f - g).val = f.val - g.val := rfl
omit [CompleteSpace K] in
@[simp] private lemma val_mul (f g : TateAlg K ρ hρ) : (f * g).val = f.val * g.val := rfl

omit [CompleteSpace K] in
instance : Nontrivial (TateAlg K ρ hρ) :=
  ⟨⟨0, 1, fun h => by have := congrArg norm h; rw [norm_zero, norm_one] at this; norm_num at this⟩⟩

omit [CompleteSpace K] in
instance : IsUltrametricDist (TateAlg K ρ hρ) where
  dist_triangle_max f g h := by
    change gaussNorm ρ (f.val - h.val) ≤
      max (gaussNorm ρ (f.val - g.val)) (gaussNorm ρ (g.val - h.val))
    have heq : f.val - h.val = (f.val - g.val) + (g.val - h.val) := by abel
    rw [heq]
    exact gaussNorm_add_le hρ (f - g).prop (g - h).prop

omit [CompleteSpace K] in
noncomputable instance : Algebra K (TateAlg K ρ hρ) where
  smul c f := ⟨c • f.val, by
    have : c • f.val = MvPowerSeries.C c * f.val := by
      ext α; rw [map_smul, smul_eq_mul, MvPowerSeries.coeff_C_mul]
    rw [this]; exact mul_prop ⟨MvPowerSeries.C c, C_prop c⟩ f⟩
  algebraMap :=
    { toFun := fun c => ⟨MvPowerSeries.C c, C_prop c⟩
      map_one' := ext (map_one _)
      map_mul' := fun a b => ext (map_mul _ a b)
      map_zero' := ext (map_zero _)
      map_add' := fun a b => ext (map_add _ a b) }
  commutes' _ _ := ext (mul_comm _ _)
  smul_def' c f := ext (by ext α; change MvPowerSeries.coeff α (c • f.val) = MvPowerSeries.coeff α (MvPowerSeries.C c * f.val); rw [map_smul, smul_eq_mul, MvPowerSeries.coeff_C_mul])

omit [CompleteSpace K] in
noncomputable instance : NormedAlgebra K (TateAlg K ρ hρ) where
  norm_smul_le c f := (gaussNorm_smul hρ c f.val).le

omit [CompleteSpace K] in
private lemma algebraMap_apply (c : K) :
    (algebraMap K (TateAlg K ρ hρ) c).val = MvPowerSeries.C c := rfl

omit [CompleteSpace K] in
private lemma coeff_le_norm (f : TateAlg K ρ hρ) (α : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff α f.val‖ * polyradiusWeight ρ α ≤ ‖f‖ :=
  term_le_gaussNorm hρ f.prop α

omit [CompleteSpace K] in
private lemma norm_le {f : TateAlg K ρ hρ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ α, ‖MvPowerSeries.coeff α f.val‖ * polyradiusWeight ρ α ≤ C) : ‖f‖ ≤ C :=
  gaussNorm_le hC h

instance : CompleteSpace (TateAlg K ρ hρ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcau : ∀ α : Fin n →₀ ℕ, CauchySeq (fun m => MvPowerSeries.coeff α (u m).val) := by
    intro α; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * polyradiusWeight ρ α) (mul_pos hε (weight_pos hρ α))
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_mul_lt_mul_right
      ((coeff_le_norm (u a - u b) α).trans_lt (by have := hN a ha b hb; rwa [dist_eq_norm] at this))
      (weight_nonneg hρ α)
  choose c hc using fun α => cauchySeq_tendsto_of_complete (hcau α)
  let f : MvPowerSeries (Fin n) K := fun α => c α
  have hcf : ∀ α, MvPowerSeries.coeff α f = c α := fun _ => rfl
  have hclose : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ α,
      ‖MvPowerSeries.coeff α (u m).val - c α‖ * polyradiusWeight ρ α ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm α => ?_⟩
    have hlim : Filter.Tendsto
        (fun k => ‖MvPowerSeries.coeff α (u m).val - MvPowerSeries.coeff α (u k).val‖ *
          polyradiusWeight ρ α) Filter.atTop
        (nhds (‖MvPowerSeries.coeff α (u m).val - c α‖ * polyradiusWeight ρ α)) :=
      ((tendsto_const_nhds.sub (hc α)).norm).mul tendsto_const_nhds
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
    rw [← map_sub]
    exact (coeff_le_norm (u m - u k) α).trans (by have := (hN m hm k hk).le; rwa [dist_eq_norm] at this)
  have hf : IsRestrictedSeries ρ f := by
    unfold IsRestrictedSeries; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
    refine Filter.mem_cofinite.mpr
      ((finite_ge_of_restricted hρ (u N).prop (half_pos hε)).subset fun α hα => ?_)
    change ε / 2 ≤ _
    have hge : ε ≤ ‖c α‖ * polyradiusWeight ρ α := by
      by_contra hlt; apply hα
      change dist _ (0 : ℝ) < ε
      rw [Real.dist_eq, sub_zero, hcf,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))]; linarith
    have htri : ‖c α‖ * polyradiusWeight ρ α ≤
        max (‖MvPowerSeries.coeff α (u N).val‖ * polyradiusWeight ρ α)
            (‖MvPowerSeries.coeff α (u N).val - c α‖ * polyradiusWeight ρ α) := by
      rw [← max_mul_of_nonneg _ _ (weight_nonneg hρ α)]
      refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg hρ α)
      have : c α = MvPowerSeries.coeff α (u N).val + -(MvPowerSeries.coeff α (u N).val - c α) := by
        abel
      calc ‖c α‖ = ‖MvPowerSeries.coeff α (u N).val + -(MvPowerSeries.coeff α (u N).val - c α)‖ := congrArg norm this
        _ ≤ max ‖MvPowerSeries.coeff α (u N).val‖ ‖-(MvPowerSeries.coeff α (u N).val - c α)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = _ := by rw [norm_neg]
    have hd := hN N le_rfl α
    rcases le_max_iff.mp (hge.trans htri) with h1 | h2 <;> linarith
  refine ⟨⟨f, hf⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  refine (norm_le (half_pos hε).le fun α => ?_).trans_lt (half_lt_self hε)
  change ‖MvPowerSeries.coeff α (u m).val - c α‖ * polyradiusWeight ρ α ≤ ε / 2
  exact hN m hm α

private noncomputable def varX (i : Fin n) : TateAlg K ρ hρ :=
  ⟨MvPowerSeries.X i, isRestricted_X i⟩

omit [CompleteSpace K] in
private lemma norm_varX (i : Fin n) : ‖(varX i : TateAlg K ρ hρ)‖ = ρ i :=
  gaussNorm_X hρ i

private noncomputable def monomial (α : Fin n →₀ ℕ) (c : K) : TateAlg K ρ hρ :=
  ⟨MvPowerSeries.monomial α c,
    isRestricted_of_finite_support ((Set.finite_singleton α).subset fun β hβ => by
      by_contra h; exact hβ (by rw [MvPowerSeries.coeff_monomial, if_neg (Set.notMem_singleton_iff.mp h)]))⟩

omit [CompleteSpace K] in
private lemma norm_monomial (α : Fin n →₀ ℕ) (c : K) :
    ‖(monomial α c : TateAlg K ρ hρ)‖ = ‖c‖ * polyradiusWeight ρ α := by
  apply le_antisymm
  · refine norm_le (mul_nonneg (norm_nonneg c) (weight_nonneg hρ α)) fun β => ?_
    rw [monomial, MvPowerSeries.coeff_monomial]
    split_ifs with h
    · subst h; exact le_rfl
    · rw [norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg c) (weight_nonneg hρ α)
  · simpa [monomial, MvPowerSeries.coeff_monomial] using coeff_le_norm (monomial α c) α

end TateAlg

/-! ### Ultrametric `tsum` and last-variable slicing -/

private lemma ultra_summable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [IsUltrametricDist E] {u : ℕ → E} (hu : Filter.Tendsto (fun m => ‖u m‖) Filter.atTop (nhds 0)) :
    Summable u := by
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have heq : ∑ i ∈ s, u i - ∑ i ∈ t, u i = ∑ i ∈ s \ t, u i + -(∑ i ∈ t \ s, u i) := by
    rw [← sub_eq_add_neg, Finset.sum_sdiff_sub_sum_sdiff]
  rw [heq]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans ?_).trans_lt (half_lt_self hε)
  rw [norm_neg]
  refine max_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun m hm => ?_)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun m hm => ?_)
  · have hmN : N ≤ m := by
      by_contra hlt; exact (Finset.mem_sdiff.mp hm).2 (ht (Finset.mem_range.mpr (by omega)))
    exact (by simpa using hN m hmN : ‖u m‖ < ε / 2).le
  · have hmN : N ≤ m := by
      by_contra hlt; exact (Finset.mem_sdiff.mp hm).2 (hs (Finset.mem_range.mpr (by omega)))
    exact (by simpa using hN m hmN : ‖u m‖ < ε / 2).le

private lemma ultra_norm_tsum_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [IsUltrametricDist E] {u : ℕ → E} (hs : Summable u) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖u m‖ ≤ C) : ‖∑' m, u m‖ ≤ C :=
  le_of_tendsto hs.hasSum.tendsto_sum_nat.norm <| Filter.Eventually.of_forall fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun m _ => h m

omit [CompleteSpace K] in
private lemma coeff_tsum {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {u : ℕ → TateAlg K ρ hρ} (hs : Summable u) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (∑' m, u m).val = ∑' m, MvPowerSeries.coeff α (u m).val := by
  have hcont : Continuous (fun f : TateAlg K ρ hρ => MvPowerSeries.coeff α f.val) := by
    refine continuous_iff_continuousAt.mpr fun f => Metric.continuousAt_iff.mpr fun ε hε => ?_
    refine ⟨ε * polyradiusWeight ρ α, mul_pos hε (weight_pos hρ α), fun g hg => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_mul_lt_mul_right
      ((TateAlg.coeff_le_norm (g - f) α).trans_lt (by rwa [dist_eq_norm] at hg))
      (weight_nonneg hρ α)
  have hhas : HasSum (fun m => MvPowerSeries.coeff α (u m).val)
      (MvPowerSeries.coeff α (∑' m, u m).val) := by
    have ht := (hcont.tendsto _).comp hs.hasSum
    refine ht.congr fun s => ?_
    have hval : (∑ m ∈ s, u m).val = ∑ m ∈ s, (u m).val := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
    simp [hval, map_sum]
  exact hhas.tsum_eq.symm

/-- Multi-index splitting `(Fin (k + 1) →₀ ℕ) ≃ (Fin k →₀ ℕ) × ℕ`. -/
private noncomputable def snocIdx {k : ℕ} (β : Fin k →₀ ℕ) (e : ℕ) : Fin (k + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (β : Fin k → ℕ) e)

private noncomputable def initIdx {k : ℕ} (α : Fin (k + 1) →₀ ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.init (α : Fin (k + 1) → ℕ))

private lemma snocIdx_init_last {k : ℕ} (α : Fin (k + 1) →₀ ℕ) :
    snocIdx (initIdx α) (α (Fin.last k)) = α := by
  ext i; simp only [snocIdx, initIdx, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact congrFun (Fin.snoc_init_self (α : Fin (k + 1) → ℕ)) i

private lemma initIdx_snocIdx {k : ℕ} (β : Fin k →₀ ℕ) (e : ℕ) :
    initIdx (snocIdx β e) = β := by
  ext i; simp [initIdx, snocIdx, Fin.init_def]

private lemma snocIdx_last {k : ℕ} (β : Fin k →₀ ℕ) (e : ℕ) :
    snocIdx β e (Fin.last k) = e := by
  simp [snocIdx]

private lemma snocIdx_add {k : ℕ} (β₁ β₂ : Fin k →₀ ℕ) (e₁ e₂ : ℕ) :
    snocIdx (β₁ + β₂) (e₁ + e₂) = snocIdx β₁ e₁ + snocIdx β₂ e₂ := by
  ext i; cases i using Fin.lastCases <;> simp [snocIdx]

private lemma snocIdx_zero {k : ℕ} : snocIdx (0 : Fin k →₀ ℕ) 0 = 0 := by
  ext i; cases i using Fin.lastCases <;> simp [snocIdx]

private lemma weight_snocIdx {k : ℕ} (ρ : Fin (k + 1) → ℝ) (β : Fin k →₀ ℕ) (e : ℕ) :
    polyradiusWeight ρ (snocIdx β e) =
      polyradiusWeight (Fin.init ρ) β * ρ (Fin.last k) ^ e := by
  rw [polyradiusWeight, Fin.prod_univ_castSucc]
  simp [polyradiusWeight, snocIdx, Fin.init_def]

/-- Last-variable slice `slice f e ∈ K⟨ρ₁⁻¹ t₁, ..., ρₖ⁻¹ tₖ⟩`, the coefficient of `t_{k+1}^e`. -/
private lemma initPos {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) :
    ∀ i : Fin k, 0 < Fin.init ρ i := fun i => hρ i.castSucc

private noncomputable def slice {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) (e : ℕ) :
    TateAlg K (Fin.init ρ) (initPos hρ) where
  val := fun β => MvPowerSeries.coeff (snocIdx β e) f.val
  prop := by
    have hinj : Function.Injective (fun β : Fin k →₀ ℕ => snocIdx β e) := fun β₁ β₂ h => by
      simpa [initIdx_snocIdx] using congrArg initIdx h
    have ht := f.prop.comp hinj.tendsto_cofinite
    have hσ : 0 < ρ (Fin.last k) ^ e := pow_pos (hρ (Fin.last k)) e
    have ht' := (ht.mul_const (ρ (Fin.last k) ^ e)⁻¹)
    rw [zero_mul] at ht'
    refine ht'.congr fun β => ?_
    dsimp only [Function.comp_apply]
    rw [weight_snocIdx, mul_assoc, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one]; rfl

omit [CompleteSpace K] in
private lemma coeff_slice {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) (e : ℕ) (β : Fin k →₀ ℕ) :
    MvPowerSeries.coeff β (slice f e).val = MvPowerSeries.coeff (snocIdx β e) f.val := rfl

omit [CompleteSpace K] in
private lemma slice_add {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f g : TateAlg K ρ hρ) (e : ℕ) : slice (f + g) e = slice f e + slice g e :=
  TateAlg.ext (by ext β; rfl)

omit [CompleteSpace K] in
private lemma slice_sub {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f g : TateAlg K ρ hρ) (e : ℕ) : slice (f - g) e = slice f e - slice g e :=
  TateAlg.ext (by ext β; rfl)

omit [CompleteSpace K] in
private lemma slice_zero {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i} (e : ℕ) :
    slice (0 : TateAlg K ρ hρ) e = 0 :=
  TateAlg.ext (by ext β; rfl)

omit [CompleteSpace K] in
private lemma slice_one {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i} (e : ℕ) :
    slice (1 : TateAlg K ρ hρ) e = if e = 0 then 1 else 0 := by
  apply TateAlg.ext; ext β
  change MvPowerSeries.coeff (snocIdx β e) (1 : MvPowerSeries _ K) = _
  change MvPowerSeries.coeff _ (1 : MvPowerSeries _ K) = _; rw [MvPowerSeries.coeff_one]
  by_cases he : e = 0
  · subst he; rw [if_pos rfl, TateAlg.val_one, MvPowerSeries.coeff_one]
    by_cases hβ : β = 0
    · subst hβ; simp [snocIdx_zero]
    · rw [if_neg hβ, if_neg (fun h => hβ (by have hc := congrArg initIdx h; rw [initIdx_snocIdx] at hc; exact hc.trans (by ext i; simp [initIdx, Fin.init_def])))]
  · rw [if_neg he, TateAlg.val_zero, map_zero, if_neg (fun h => he (by simpa [snocIdx_last] using congrArg (· (Fin.last k)) h))]

omit [CompleteSpace K] in
private lemma slice_mul {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f g : TateAlg K ρ hρ) (e : ℕ) :
    slice (f * g) e = ∑ i ∈ Finset.range (e + 1), slice f i * slice g (e - i) := by
  apply TateAlg.ext; ext β
  have hsum_val : (∑ i ∈ Finset.range (e + 1), slice f i * slice g (e - i)).val =
      ∑ i ∈ Finset.range (e + 1), (slice f i).val * (slice g (e - i)).val := by
    induction (Finset.range (e + 1)) using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
  rw [coeff_slice, hsum_val, map_sum]; change MvPowerSeries.coeff _ (f.val * g.val) = _; rw [MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_mul, coeff_slice]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q hq =>
      ⟨q.1 (Fin.last k), (initIdx q.1, initIdx q.2)⟩) ?_ ?_ ?_ ?_
  · intro q hq
    have hadd := Finset.mem_antidiagonal.mp hq
    have he : q.1 (Fin.last k) + q.2 (Fin.last k) = e := by
      have := congrArg (· (Fin.last k)) hadd; simpa [snocIdx_last] using this
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) he.le)), Finset.mem_antidiagonal.mpr ?_⟩
    ext i; have := congrArg (· i.castSucc) hadd; simpa [initIdx, snocIdx, Fin.init_def] using this
  · intro q₁ hq₁ q₂ hq₂ heq
    have hadd₁ := Finset.mem_antidiagonal.mp hq₁
    have hadd₂ := Finset.mem_antidiagonal.mp hq₂
    have hl1 : q₁.1 (Fin.last k) = q₂.1 (Fin.last k) := congrArg Sigma.fst heq
    have hp : (initIdx q₁.1, initIdx q₁.2) = (initIdx q₂.1, initIdx q₂.2) := by
      simpa using (Sigma.mk.inj_iff.mp heq).2
    have hl2 : q₁.2 (Fin.last k) = q₂.2 (Fin.last k) := by
      have h1 : q₁.1 (Fin.last k) + q₁.2 (Fin.last k) = e := by
        simpa [snocIdx_last] using congrArg (· (Fin.last k)) hadd₁
      have h2 : q₂.1 (Fin.last k) + q₂.2 (Fin.last k) = e := by
        simpa [snocIdx_last] using congrArg (· (Fin.last k)) hadd₂
      omega
    refine Prod.ext ?_ ?_
    · rw [← snocIdx_init_last q₁.1, ← snocIdx_init_last q₂.1, (Prod.mk.inj hp).1, hl1]
    · rw [← snocIdx_init_last q₁.2, ← snocIdx_init_last q₂.2, (Prod.mk.inj hp).2, hl2]
  · rintro ⟨i, γ₁, γ₂⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨hi, hγ⟩
    have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hγ' : γ₁ + γ₂ = β := Finset.mem_antidiagonal.mp hγ
    refine ⟨(snocIdx γ₁ i, snocIdx γ₂ (e - i)), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal, ← snocIdx_add, hγ', Nat.add_sub_cancel' hie]
    · simp [snocIdx_last, initIdx_snocIdx]
  · intro q hq
    have hadd := Finset.mem_antidiagonal.mp hq
    have he : q.2 (Fin.last k) = e - q.1 (Fin.last k) := by
      have h1 : q.1 (Fin.last k) + q.2 (Fin.last k) = e := by
        simpa [snocIdx_last] using congrArg (· (Fin.last k)) hadd
      omega
    simp [snocIdx_init_last, ← he]

omit [CompleteSpace K] in
private lemma norm_slice_mul_le {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) (e : ℕ) :
    ‖slice f e‖ * ρ (Fin.last k) ^ e ≤ ‖f‖ := by
  have hσ : 0 < ρ (Fin.last k) ^ e := pow_pos (hρ (Fin.last k)) e
  rw [← le_div_iff₀ hσ]
  refine TateAlg.norm_le (div_nonneg (norm_nonneg f) hσ.le) fun β => ?_
  rw [le_div_iff₀ hσ, mul_assoc, ← weight_snocIdx]
  exact TateAlg.coeff_le_norm f (snocIdx β e)

omit [CompleteSpace K] in
private lemma norm_le_of_slice {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {f : TateAlg K ρ hρ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ e, ‖slice f e‖ * ρ (Fin.last k) ^ e ≤ C) : ‖f‖ ≤ C :=
  TateAlg.norm_le hC fun α => by
    rw [← snocIdx_init_last α, weight_snocIdx, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (TateAlg.coeff_le_norm (slice f _) _)
      (pow_nonneg (hρ _).le _)).trans (h _)

omit [CompleteSpace K] in
private lemma slice_ext {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {f g : TateAlg K ρ hρ} (h : ∀ e, slice f e = slice g e) : f = g :=
  TateAlg.ext <| by
    ext α; rw [← snocIdx_init_last α]
    exact congrArg (MvPowerSeries.coeff (initIdx α)) (congrArg TateAlg.val (h (α (Fin.last k))))

omit [CompleteSpace K] in
private lemma tendsto_slice {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) :
    Filter.Tendsto (fun e => ‖slice f e‖ * ρ (Fin.last k) ^ e) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hs := finite_ge_of_restricted hρ f.prop (half_pos hε)
  let N := hs.toFinset.sup (fun α => α (Fin.last k)) + 1
  refine ⟨N, fun e he => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (hρ _).le _))]
  have hσ : 0 < ρ (Fin.last k) ^ e := pow_pos (hρ (Fin.last k)) e
  refine ((le_div_iff₀ hσ).mp (TateAlg.norm_le (div_nonneg (half_pos hε).le hσ.le) fun β => ?_)).trans_lt
    (half_lt_self hε)
  rw [le_div_iff₀ hσ, mul_assoc, ← weight_snocIdx, coeff_slice]
  by_contra hgt
  have hmem : snocIdx β e ∈ hs.toFinset := hs.mem_toFinset.mpr (le_of_not_ge hgt)
  have hle : e ≤ hs.toFinset.sup (fun α => α (Fin.last k)) := by
    simpa [snocIdx_last] using Finset.le_sup (f := fun α : Fin (k + 1) →₀ ℕ => α (Fin.last k)) hmem
  omega

omit [CompleteSpace K] in
/-- Assemble `b : ℕ → B` with `‖b e‖ * σ^e → 0` into `∑_e b_e t_{k+1}^e ∈ A`. -/
private noncomputable def assemble {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (b : ℕ → TateAlg K (Fin.init ρ) (initPos hρ))
    (hb : Filter.Tendsto (fun e => ‖b e‖ * ρ (Fin.last k) ^ e) Filter.atTop (nhds 0)) :
    TateAlg K ρ hρ where
  val := fun α => MvPowerSeries.coeff (initIdx α) (b (α (Fin.last k))).val
  prop := by
    unfold IsRestrictedSeries; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
    let s : Set (Fin (k + 1) →₀ ℕ) := ⋃ e ∈ Finset.range N,
      (fun β => snocIdx β e) ''
        {β | ε / ρ (Fin.last k) ^ e ≤
          ‖MvPowerSeries.coeff β (b e).val‖ * polyradiusWeight (Fin.init ρ) β}
    have hs : s.Finite :=
      (Finset.finite_toSet (Finset.range N)).biUnion fun e _ =>
        (finite_ge_of_restricted (initPos hρ) (b e).prop
          (div_pos hε (pow_pos (hρ _) e))).image _
    refine Filter.mem_cofinite.mpr (hs.subset fun α hα => ?_)
    have hge : ε ≤ ‖MvPowerSeries.coeff (initIdx α) (b (α (Fin.last k))).val‖ *
        polyradiusWeight ρ α := by
      by_contra hlt; apply hα
      change dist (‖MvPowerSeries.coeff (initIdx α) (b (α (Fin.last k))).val‖ *
        polyradiusWeight ρ α) 0 < ε
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg hρ α))]
      linarith
    have hltN : α (Fin.last k) < N := by
      by_contra hgeN
      have h1 := hN (α (Fin.last k)) (by omega)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (hρ _).le _))] at h1
      have h2 : ‖MvPowerSeries.coeff (initIdx α) (b (α (Fin.last k))).val‖ *
          polyradiusWeight ρ α ≤ ‖b (α (Fin.last k))‖ * ρ (Fin.last k) ^ α (Fin.last k) := by
        conv_lhs => rw [← snocIdx_init_last α, weight_snocIdx, snocIdx_last, initIdx_snocIdx]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (TateAlg.coeff_le_norm _ _) (pow_nonneg (hρ _).le _)
      linarith
    refine Set.mem_iUnion₂.mpr ⟨α (Fin.last k), Finset.mem_range.mpr hltN, initIdx α, ?_,
      snocIdx_init_last α⟩
    change ε / ρ (Fin.last k) ^ α (Fin.last k) ≤ _
    rw [div_le_iff₀ (pow_pos (hρ _) _), mul_assoc, ← weight_snocIdx, snocIdx_init_last]
    exact hge

omit [CompleteSpace K] in
private lemma slice_assemble {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (b : ℕ → TateAlg K (Fin.init ρ) (initPos hρ))
    (hb : Filter.Tendsto (fun e => ‖b e‖ * ρ (Fin.last k) ^ e) Filter.atTop (nhds 0)) (e : ℕ) :
    slice (assemble (hρ := hρ) b hb) e = b e := by
  apply TateAlg.ext; ext β
  change MvPowerSeries.coeff (initIdx (snocIdx β e)) (b (snocIdx β e (Fin.last k))).val =
    MvPowerSeries.coeff β (b e).val
  rw [initIdx_snocIdx, snocIdx_last]

/-- Canonical ring embedding `B[X] →+* B⟨σ⁻¹ t_{k+1}⟩`. -/
private noncomputable def embedPoly {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) :
    (TateAlg K (Fin.init ρ) (initPos hρ))[X] →+* TateAlg K ρ hρ :=
  Polynomial.eval₂RingHom
    { toFun := fun b => assemble (fun e => if e = 0 then b else 0) <|
        tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨1, fun e he => by
          simp [show e ≠ 0 by omega]⟩
      map_one' := slice_ext (hρ := hρ) fun e => by rw [slice_assemble, slice_one]
      map_mul' := fun b₁ b₂ => slice_ext (hρ := hρ) fun e => by
        rw [slice_assemble, slice_mul]
        cases e with
        | zero => rw [if_pos rfl, Finset.sum_range_one, Nat.sub_zero, slice_assemble, slice_assemble, if_pos rfl, if_pos rfl]
        | succ e =>
          rw [if_neg (Nat.succ_ne_zero e)]
          refine (Finset.sum_eq_zero fun i _ => ?_).symm
          simp only [slice_assemble]
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi]
      map_zero' := slice_ext (hρ := hρ) fun e => by rw [slice_assemble, slice_zero]; split_ifs <;> rfl
      map_add' := fun b₁ b₂ => slice_ext (hρ := hρ) fun e => by
        rw [slice_assemble, slice_add, slice_assemble, slice_assemble]
        split_ifs <;> simp }
    (TateAlg.varX (Fin.last k))

omit [CompleteSpace K] in
private lemma slice_varX_last {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i} (e : ℕ) :
    slice (TateAlg.varX (Fin.last k) : TateAlg K ρ hρ) e = if e = 1 then 1 else 0 := by
  apply TateAlg.ext; ext β
  change MvPowerSeries.coeff (snocIdx β e) (MvPowerSeries.X (Fin.last k)) = _
  change MvPowerSeries.coeff _ (MvPowerSeries.X _) = _; rw [MvPowerSeries.coeff_X]
  have hiff : snocIdx β e = Finsupp.single (Fin.last k) 1 ↔ β = 0 ∧ e = 1 := by
    constructor
    · intro h
      refine ⟨?_, by simpa [snocIdx_last] using congrArg (· (Fin.last k)) h⟩
      ext i; have := congrArg (· i.castSucc) h
      simpa [snocIdx, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm] using this
    · rintro ⟨rfl, rfl⟩
      ext i; cases i using Fin.lastCases
      · simp [snocIdx]
      · next j => simp only [snocIdx, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_castSucc, Finsupp.coe_zero, Pi.zero_apply]; rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
  by_cases he : e = 1
  · subst he; rw [if_pos rfl, TateAlg.val_one, MvPowerSeries.coeff_one]
    by_cases hβ : β = 0
    · subst hβ; rw [if_pos (hiff.mpr ⟨rfl, rfl⟩), if_pos rfl]
    · rw [if_neg (fun h => hβ (hiff.mp h).1), if_neg hβ]
  · rw [if_neg he, TateAlg.val_zero, map_zero, if_neg (fun h => he (hiff.mp h).2)]

omit [CompleteSpace K] in
private lemma slice_mul_varX_last_pow {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) (m e : ℕ) :
    slice (f * (TateAlg.varX (Fin.last k)) ^ m) e = if m ≤ e then slice f (e - m) else 0 := by
  induction m generalizing e with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, slice_mul]
    simp_rw [slice_varX_last, mul_ite, mul_one, mul_zero]
    cases e with
    | zero => simp
    | succ e =>
      rw [Finset.sum_eq_single e
        (fun i hi hie => if_neg (by have := Finset.mem_range.mp hi; omega))
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
        if_pos (by omega), ih e]
      by_cases hm : m + 1 ≤ e + 1
      · rw [if_pos hm, if_pos (by omega)]; congr 1; omega
      · rw [if_neg hm, if_neg (by omega)]

omit [CompleteSpace K] in
private lemma slice_embedPoly {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    (P : (TateAlg K (Fin.init ρ) (initPos hρ))[X]) (e : ℕ) :
    slice (embedPoly hρ P) e = P.coeff e := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, slice_add, ihp, ihq, Polynomial.coeff_add]
  | monomial m b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      show embedPoly hρ X = TateAlg.varX (Fin.last k) by dsimp only [embedPoly]; exact Polynomial.eval₂_X _ _,
      slice_mul_varX_last_pow]
    have hc : ∀ j, slice (embedPoly hρ (C b)) j = if j = 0 then b else 0 := fun j => by
      have hcb : embedPoly hρ (C b) = assemble (hρ := hρ) (fun e => if e = 0 then b else 0) (by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun e he => ?_⟩)
        simp [show e ≠ 0 by omega]) := Polynomial.eval₂_C _ _
      rw [hcb, slice_assemble]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hm : m ≤ e
    · rw [if_pos hm, hc]
      by_cases hme : m = e
      · subst hme; simp
      · rw [if_neg (by omega), if_neg hme]
    · rw [if_neg hm, if_neg (by omega)]

/-! ### Section 3: Weierstrass division and monic Weierstrass preparation -/

/-- `f ∈ B⟨σ⁻¹ t⟩` is Weierstrass-distinguished of degree `d` if `slice f d` is a norm-1 unit with
`‖(slice f d)⁻¹‖ ≤ 1`, `‖slice f e‖ σ^e ≤ σ^d` for all `e`, and `∃ θ ∈ [0, 1)` with
`‖slice f e‖ σ^e ≤ θ σ^d` for all `e > d`. -/
private def IsDistinguished {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : TateAlg K ρ hρ) (d : ℕ) : Prop :=
  ∃ (u : (TateAlg K (Fin.init ρ) (initPos hρ))ˣ) (θ : ℝ),
    (u : TateAlg K (Fin.init ρ) (initPos hρ)) = slice f d ∧
    ‖(↑u⁻¹ : TateAlg K (Fin.init ρ) (initPos hρ))‖ ≤ 1 ∧
    (∀ e, ‖slice f e‖ * ρ (Fin.last k) ^ e ≤ ρ (Fin.last k) ^ d) ∧
    0 ≤ θ ∧ θ < 1 ∧
    ∀ e, d < e → ‖slice f e‖ * ρ (Fin.last k) ^ e ≤ θ * ρ (Fin.last k) ^ d

omit [CompleteSpace K] in
/-- Polynomial division bound for a single monomial `b * X^e` by a degree-`d` polynomial `f₀` with
unit leading coefficient `u` (`‖u⁻¹‖ ≤ 1`) and `‖f₀.coeff j‖ σ^j ≤ σ^d`. -/
private lemma poly_monomial_div {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f₀ : (TateAlg K (Fin.init ρ) (initPos hρ))[X]) (d : ℕ)
    (hdeg : ∀ j, d < j → f₀.coeff j = 0)
    (u : (TateAlg K (Fin.init ρ) (initPos hρ))ˣ)
    (hu : (u : TateAlg K (Fin.init ρ) _) = f₀.coeff d)
    (huinv : ‖(↑u⁻¹ : TateAlg K (Fin.init ρ) _)‖ ≤ 1)
    (hfb : ∀ j, ‖f₀.coeff j‖ * ρ (Fin.last k) ^ j ≤ ρ (Fin.last k) ^ d) :
    ∀ (e : ℕ) (b : TateAlg K (Fin.init ρ) (initPos hρ)),
      ∃ q r : (TateAlg K (Fin.init ρ) (initPos hρ))[X],
        Polynomial.monomial e b = q * f₀ + r ∧
        (∀ j, d ≤ j → r.coeff j = 0) ∧
        ‖embedPoly hρ q‖ ≤ (ρ (Fin.last k) ^ d)⁻¹ * (‖b‖ * ρ (Fin.last k) ^ e) ∧
        ‖embedPoly hρ r‖ ≤ ‖b‖ * ρ (Fin.last k) ^ e := by
  let σ := ρ (Fin.last k)
  have hσ : 0 < σ := hρ (Fin.last k)
  have hσd : 0 < σ ^ d := pow_pos hσ d
  have hnorm_f₀ : ‖embedPoly hρ f₀‖ ≤ σ ^ d :=
    norm_le_of_slice hσd.le fun j => by rw [slice_embedPoly]; exact hfb j
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b
    have hbe : 0 ≤ ‖b‖ * σ ^ e := mul_nonneg (norm_nonneg b) (pow_nonneg hσ.le e)
    by_cases hed : e < d
    · refine ⟨0, Polynomial.monomial e b, by simp,
        fun j hj => by rw [Polynomial.coeff_monomial, if_neg (by omega)],
        by rw [map_zero, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hσd.le) hbe,
        norm_le_of_slice hbe fun j => ?_⟩
      rw [slice_embedPoly, Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; exact le_rfl
      · rw [norm_zero, zero_mul]; exact hbe
    · have hde : d ≤ e := by omega
      let c := b * (↑u⁻¹ : TateAlg K (Fin.init ρ) _)
      have hc : ‖c‖ ≤ ‖b‖ :=
        (norm_mul_le b _).trans ((mul_le_mul_of_nonneg_left huinv (norm_nonneg b)).trans_eq (mul_one _))
      let q₀ := Polynomial.monomial (e - d) c
      have hq₀_norm : ‖embedPoly hρ q₀‖ ≤ (σ ^ d)⁻¹ * (‖b‖ * σ ^ e) := by
        refine norm_le_of_slice (mul_nonneg (inv_nonneg.mpr hσd.le) hbe) fun j => ?_
        rw [slice_embedPoly, Polynomial.coeff_monomial]
        split_ifs with h
        · subst h
          have hpow : σ ^ e = σ ^ d * σ ^ (e - d) := by rw [← pow_add, Nat.add_sub_cancel' hde]
          rw [hpow, ← mul_assoc (σ ^ d)⁻¹, mul_comm (σ ^ d)⁻¹ ‖b‖, mul_assoc,
            inv_mul_cancel_left₀ hσd.ne']
          exact mul_le_mul_of_nonneg_right hc (pow_nonneg hσ.le _)
        · rw [norm_zero, zero_mul]; exact mul_nonneg (inv_nonneg.mpr hσd.le) hbe
      let rem := Polynomial.monomial e b - q₀ * f₀
      have hrem_hi : ∀ j, e ≤ j → rem.coeff j = 0 := by
        intro j hj
        have hq0c : (q₀ * f₀).coeff j = c * f₀.coeff (j - (e - d)) := by
          have h1 : q₀ * f₀ = C c * (f₀ * X ^ (e - d)) := by
            change Polynomial.monomial (e - d) c * f₀ = _
            rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
          rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
        rw [show rem.coeff j = (Polynomial.monomial e b).coeff j - (q₀ * f₀).coeff j from
          Polynomial.coeff_sub _ _ _, Polynomial.coeff_monomial, hq0c]
        by_cases hje : e = j
        · subst hje
          rw [if_pos rfl, show e - (e - d) = d by omega, ← hu]
          dsimp only [c]; rw [mul_assoc, Units.inv_mul, mul_one, sub_self]
        · rw [if_neg hje, zero_sub, neg_eq_zero, hdeg _ (by omega), mul_zero]
      have hrem_norm : ∀ j : ℕ, ‖rem.coeff j‖ * σ ^ j ≤ ‖b‖ * σ ^ e := fun j => by
        have hse : slice (embedPoly hρ rem) j = rem.coeff j := slice_embedPoly (hρ := hρ) rem j
        rw [← hse]
        refine (norm_slice_mul_le (embedPoly hρ rem) j).trans ?_
        rw [map_sub, map_mul]
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg _).le.trans ?_))
        · refine norm_le_of_slice hbe fun l => ?_
          rw [slice_embedPoly, Polynomial.coeff_monomial]
          split_ifs with h
          · subst h; exact le_rfl
          · simp [hbe]
        · refine (norm_mul_le _ _).trans ((mul_le_mul hq₀_norm hnorm_f₀ (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hσd.le) hbe)).trans_eq ?_)
          calc (σ ^ d)⁻¹ * (‖b‖ * σ ^ e) * σ ^ d
              = ((σ ^ d)⁻¹ * σ ^ d) * (‖b‖ * σ ^ e) := by ring
            _ = ‖b‖ * σ ^ e := by rw [inv_mul_cancel₀ hσd.ne', one_mul]
      choose qj rj hqrj hrj_deg hqj_n hrj_n using
        fun j : Fin e => ih j.1 j.2 (rem.coeff j.1)
      refine ⟨q₀ + ∑ j : Fin e, qj j, ∑ j : Fin e, rj j, ?_, ?_, ?_, ?_⟩
      · have hrem_eq : rem = ∑ j : Fin e, Polynomial.monomial j.1 (rem.coeff j.1) := by
          ext l; rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_monomial]
          by_cases hl : l < e
          · rw [Finset.sum_eq_single ⟨l, hl⟩
              (fun j _ hj => if_neg (fun h => hj (Fin.ext h)))
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          · rw [hrem_hi l (by omega),
              Finset.sum_eq_zero fun j _ => if_neg (by omega)]
        have : ∑ j : Fin e, Polynomial.monomial j.1 (rem.coeff j.1) =
            (∑ j : Fin e, qj j) * f₀ + ∑ j : Fin e, rj j := by
          simp_rw [hqrj, Finset.sum_add_distrib, Finset.sum_mul]
        calc Polynomial.monomial e b = q₀ * f₀ + rem := by simp [rem]
          _ = (q₀ + ∑ j : Fin e, qj j) * f₀ + ∑ j : Fin e, rj j := by rw [hrem_eq, this]; ring
      · intro j hj
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun l _ => hrj_deg l j hj
      · rw [map_add, map_sum]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq₀_norm ?_)
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (mul_nonneg (inv_nonneg.mpr hσd.le) hbe) fun l _ =>
          (hqj_n l).trans (mul_le_mul_of_nonneg_left (hrem_norm l.1) (inv_nonneg.mpr hσd.le))
      · rw [map_sum]
        exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbe fun l _ =>
          (hrj_n l).trans (hrem_norm l.1)

/-- Weierstrass Division Theorem (existence + bounds + uniqueness). -/
private theorem weierstrass_div {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {f : TateAlg K ρ hρ} {d : ℕ} (hf : IsDistinguished hρ f d) :
    (∀ g : TateAlg K ρ hρ,
      ∃ (q : TateAlg K ρ hρ) (r : (TateAlg K (Fin.init ρ) (initPos hρ))[X]),
        g = q * f + embedPoly hρ r ∧
        (∀ j, d ≤ j → r.coeff j = 0) ∧
        ‖q‖ ≤ (ρ (Fin.last k) ^ d)⁻¹ * ‖g‖ ∧
        ‖embedPoly hρ r‖ ≤ ‖g‖) ∧
    (∀ (q : TateAlg K ρ hρ) (r : (TateAlg K (Fin.init ρ) (initPos hρ))[X]),
      (∀ j, d ≤ j → r.coeff j = 0) → q * f + embedPoly hρ r = 0 → q = 0 ∧ r = 0) := by
  rcases hf with ⟨u, θ, hu, huinv, hfb, hθ0, hθ1, htail⟩
  let σ := ρ (Fin.last k)
  have hσ : 0 < σ := hρ (Fin.last k)
  have hσd : 0 < σ ^ d := pow_pos hσ d
  let f₀ : (TateAlg K (Fin.init ρ) (initPos hρ))[X] :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (slice f j)
  have hf₀_coeff : ∀ j, f₀.coeff j = if j ≤ d then slice f j else 0 := by
    intro j; simp only [f₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ d
    · rw [if_pos hj, Finset.sum_eq_single j (fun i _ hi => if_neg hi)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
    · rw [if_neg hj, Finset.sum_eq_zero fun i hi =>
        if_neg (by have := Finset.mem_range.mp hi; omega)]
  have hf₀_deg : ∀ j, d < j → f₀.coeff j = 0 := fun j hj => by rw [hf₀_coeff, if_neg (by omega)]
  have hf₀_d : (u : TateAlg K (Fin.init ρ) _) = f₀.coeff d := by rw [hf₀_coeff, if_pos le_rfl, hu]
  have hf₀_b : ∀ j, ‖f₀.coeff j‖ * σ ^ j ≤ σ ^ d := fun j => by
    rw [hf₀_coeff]; split_ifs; · exact hfb j
    · rw [norm_zero, zero_mul]; exact hσd.le
  let f₁ : TateAlg K ρ hρ := f - embedPoly hρ f₀
  have hf₁_norm : ‖f₁‖ ≤ θ * σ ^ d := by
    refine norm_le_of_slice (mul_nonneg hθ0 hσd.le) fun j => ?_
    rw [slice_sub, slice_embedPoly, hf₀_coeff]
    by_cases hj : j ≤ d
    · rw [if_pos hj, sub_self, norm_zero, zero_mul]; exact mul_nonneg hθ0 hσd.le
    · rw [if_neg hj, sub_zero]; exact htail j (by omega)
  -- Step 1: exact division by `embedPoly hρ f₀`
  have hdiv₀ : ∀ g : TateAlg K ρ hρ,
      ∃ (q : TateAlg K ρ hρ) (r : (TateAlg K (Fin.init ρ) (initPos hρ))[X]),
        g = q * embedPoly hρ f₀ + embedPoly hρ r ∧
        (∀ j, d ≤ j → r.coeff j = 0) ∧
        ‖q‖ ≤ (σ ^ d)⁻¹ * ‖g‖ ∧
        ‖embedPoly hρ r‖ ≤ ‖g‖ := by
    intro g
    choose qe re hqre hre_deg hqe_n hre_n using
      fun e => poly_monomial_div hρ f₀ d hf₀_deg u hf₀_d huinv hf₀_b e (slice g e)
    have hq_t : Filter.Tendsto (fun e => ‖embedPoly hρ (qe e)‖) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hqe_n
        (by simpa using (tendsto_slice g).const_mul (σ ^ d)⁻¹)
    have hr_t : Filter.Tendsto (fun e => ‖embedPoly hρ (re e)‖) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hre_n (tendsto_slice g)
    have hq_sum : Summable (fun e => embedPoly hρ (qe e)) := ultra_summable hq_t
    have hr_sum : Summable (fun e => embedPoly hρ (re e)) := ultra_summable hr_t
    let q : TateAlg K ρ hρ := ∑' e, embedPoly hρ (qe e)
    let R : TateAlg K ρ hρ := ∑' e, embedPoly hρ (re e)
    -- Show `slice R j = 0` for `j ≥ d`, so `R = embedPoly r`!
    have hslice_tsum : ∀ {w : ℕ → TateAlg K ρ hρ}, Summable w → ∀ j,
        (∀ e, slice (w e) j = 0) → slice (∑' e, w e) j = 0 := by
      intro w hw j hz; apply TateAlg.ext; ext β
      rw [coeff_slice, coeff_tsum hw]
      simp [← coeff_slice, hz]
    have hR_hi : ∀ j, d ≤ j → slice R j = 0 := fun j hj =>
      hslice_tsum hr_sum j fun e => by rw [slice_embedPoly, hre_deg e j hj]
    let r : (TateAlg K (Fin.init ρ) _)[X] :=
      ∑ j ∈ Finset.range d, Polynomial.monomial j (slice R j)
    have hr_coeff : ∀ j, r.coeff j = if j < d then slice R j else 0 := by
      intro j; simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j < d
      · rw [if_pos hj, Finset.sum_eq_single j (fun i _ hi => if_neg hi)
          (fun h => absurd (Finset.mem_range.mpr hj) h), if_pos rfl]
      · rw [if_neg hj, Finset.sum_eq_zero fun i hi =>
          if_neg (by have := Finset.mem_range.mp hi; omega)]
    have hR_eq : embedPoly hρ r = R := slice_ext (hρ := hρ) fun j => by
      rw [slice_embedPoly, hr_coeff]
      split_ifs with hj
      · rfl
      · exact (hR_hi j (by omega)).symm
    have hg_sum : HasSum (fun e => embedPoly hρ (Polynomial.monomial e (slice g e))) g := by
      have hts := ultra_summable (u := fun e => embedPoly hρ (Polynomial.monomial e (slice g e))) <|
        squeeze_zero (fun _ => norm_nonneg _)
          (fun e => norm_le_of_slice (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e)) fun j => by
            rw [slice_embedPoly, Polynomial.coeff_monomial]
            split_ifs with h
            · subst h; exact le_rfl
            · simp [mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e)])
          (tendsto_slice g)
      have heq : (∑' e, embedPoly hρ (Polynomial.monomial e (slice g e))) = g :=
        slice_ext (hρ := hρ) fun j => TateAlg.ext (by
          ext β
          rw [coeff_slice, coeff_slice, coeff_tsum hts]
          simp_rw [← coeff_slice, slice_embedPoly, Polynomial.coeff_monomial]
          rw [tsum_eq_single j (fun e he => by rw [if_neg he, TateAlg.val_zero, map_zero]),
            if_pos rfl])
      simpa only [heq] using hts.hasSum
    have hsum_eq : g = q * embedPoly hρ f₀ + R := by
      have hrhs : HasSum (fun e => embedPoly hρ (qe e) * embedPoly hρ f₀ + embedPoly hρ (re e))
          (q * embedPoly hρ f₀ + R) :=
        (hq_sum.hasSum.mul_right (embedPoly hρ f₀)).add hr_sum.hasSum
      have hcongr : (fun e => embedPoly hρ (Polynomial.monomial e (slice g e))) =
          (fun e => embedPoly hρ (qe e) * embedPoly hρ f₀ + embedPoly hρ (re e)) := by
        ext e; rw [hqre e, map_add, map_mul]
      exact hg_sum.unique (hcongr ▸ hrhs)
    refine ⟨q, r, by rw [hR_eq]; exact hsum_eq,
      fun j hj => by rw [hr_coeff, if_neg (by omega)],
      ultra_norm_tsum_le hq_sum (mul_nonneg (inv_nonneg.mpr hσd.le) (norm_nonneg g)) fun e =>
        (hqe_n e).trans (mul_le_mul_of_nonneg_left (norm_slice_mul_le g e) (inv_nonneg.mpr hσd.le)),
      hR_eq.symm ▸ ultra_norm_tsum_le hr_sum (norm_nonneg g) fun e =>
        (hre_n e).trans (norm_slice_mul_le g e)⟩
  constructor
  · -- Step 2: Neumann perturbation `f = embedPoly f₀ + f₁` with `‖f₁‖ ≤ θ * σ^d`, `θ < 1`
    intro g
    choose Q R hQR hRdeg hQn hRn using hdiv₀
    let seq : ℕ → TateAlg K ρ hρ := fun m => Nat.rec g (fun _ gm => -(Q gm * f₁)) m
    have hseq_norm : ∀ m, ‖seq m‖ ≤ θ ^ m * ‖g‖ := by
      intro m; induction m with
      | zero => simp [seq]
      | succ m ih =>
        change ‖-(Q (seq m) * f₁)‖ ≤ θ ^ (m + 1) * ‖g‖
        rw [norm_neg]
        calc ‖Q (seq m) * f₁‖ ≤ ‖Q (seq m)‖ * ‖f₁‖ := norm_mul_le _ _
          _ ≤ ((σ ^ d)⁻¹ * ‖seq m‖) * (θ * σ ^ d) :=
              mul_le_mul (hQn _) hf₁_norm (norm_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hσd.le) (norm_nonneg _))
          _ = θ * ‖seq m‖ := by field_simp
          _ ≤ θ * (θ ^ m * ‖g‖) := mul_le_mul_of_nonneg_left ih hθ0
          _ = θ ^ (m + 1) * ‖g‖ := by rw [pow_succ']; ring
    have hθ_t : Filter.Tendsto (fun m => θ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    have hq_sum : Summable (fun m => Q (seq m)) := ultra_summable <|
      squeeze_zero (fun _ => norm_nonneg _)
        (fun m => (hQn _).trans (mul_le_mul_of_nonneg_left (hseq_norm m) (inv_nonneg.mpr hσd.le)))
        (by simpa using (hθ_t.mul_const ‖g‖).const_mul (σ ^ d)⁻¹)
    have hr_sum : Summable (fun m => embedPoly hρ (R (seq m))) := ultra_summable <|
      squeeze_zero (fun _ => norm_nonneg _)
        (fun m => (hRn _).trans (hseq_norm m))
        (by simpa using hθ_t.mul_const ‖g‖)
    let q : TateAlg K ρ hρ := ∑' m, Q (seq m)
    let Rtot : TateAlg K ρ hρ := ∑' m, embedPoly hρ (R (seq m))
    let r : (TateAlg K (Fin.init ρ) _)[X] :=
      ∑ j ∈ Finset.range d, Polynomial.monomial j (slice Rtot j)
    have hr_coeff : ∀ j, r.coeff j = if j < d then slice Rtot j else 0 := by
      intro j; simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j < d
      · rw [if_pos hj, Finset.sum_eq_single j (fun i _ hi => if_neg hi)
          (fun h => absurd (Finset.mem_range.mpr hj) h), if_pos rfl]
      · rw [if_neg hj, Finset.sum_eq_zero fun i hi =>
          if_neg (by have := Finset.mem_range.mp hi; omega)]
    have hRtot_eq : embedPoly hρ r = Rtot := slice_ext (hρ := hρ) fun j => by
      rw [slice_embedPoly, hr_coeff]
      split_ifs with hj
      · rfl
      · symm; apply TateAlg.ext; ext β
        rw [TateAlg.val_zero, map_zero, coeff_slice, coeff_tsum hr_sum]
        simp [← coeff_slice, slice_embedPoly, hRdeg _ j (by omega)]
    have htel : ∀ N, g - (∑ m ∈ Finset.range N, Q (seq m)) * f -
        ∑ m ∈ Finset.range N, embedPoly hρ (R (seq m)) = seq N := by
      intro N; induction N with
      | zero => simp [seq]
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
        have hstep : seq N = Q (seq N) * f + embedPoly hρ (R (seq N)) + seq (N + 1) := by
          change seq N = Q (seq N) * f + embedPoly hρ (R (seq N)) + -(Q (seq N) * (f - embedPoly hρ f₀))
          conv_lhs => rw [hQR (seq N)]
          ring
        calc g - ((∑ m ∈ Finset.range N, Q (seq m)) * f + Q (seq N) * f) -
              (∑ m ∈ Finset.range N, embedPoly hρ (R (seq m)) + embedPoly hρ (R (seq N)))
            = seq N - Q (seq N) * f - embedPoly hρ (R (seq N)) := by rw [← ih]; ring
          _ = seq (N + 1) := by linear_combination hstep
    have hlim_zero : Filter.Tendsto (fun N => seq N) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ => norm_nonneg _) hseq_norm (by simpa using hθ_t.mul_const ‖g‖)
    have hlim_lhs : Filter.Tendsto
        (fun N => g - (∑ m ∈ Finset.range N, Q (seq m)) * f -
          ∑ m ∈ Finset.range N, embedPoly hρ (R (seq m)))
        Filter.atTop (nhds (g - q * f - Rtot)) :=
      ((tendsto_const_nhds.sub (((continuous_mul_const f).tendsto q).comp hq_sum.hasSum.tendsto_sum_nat)).sub
        hr_sum.hasSum.tendsto_sum_nat)
    have hzero : g - q * f - Rtot = 0 := tendsto_nhds_unique (hlim_lhs.congr htel) hlim_zero
    have hθle1 : ∀ m, θ ^ m ≤ 1 := fun m => pow_le_one₀ hθ0 hθ1.le
    refine ⟨q, r, by rw [hRtot_eq]; linear_combination hzero,
      fun j hj => by rw [hr_coeff, if_neg (by omega)],
      ultra_norm_tsum_le hq_sum (mul_nonneg (inv_nonneg.mpr hσd.le) (norm_nonneg g)) fun m =>
        (hQn _).trans <| mul_le_mul_of_nonneg_left
          ((hseq_norm m).trans ((mul_le_mul_of_nonneg_right (hθle1 m) (norm_nonneg g)).trans_eq (one_mul _)))
          (inv_nonneg.mpr hσd.le),
      hRtot_eq.symm ▸ ultra_norm_tsum_le hr_sum (norm_nonneg g) fun m =>
        (hRn _).trans ((hseq_norm m).trans
          ((mul_le_mul_of_nonneg_right (hθle1 m) (norm_nonneg g)).trans_eq (one_mul _)))⟩
  · -- Step 3: Uniqueness! If `q * f + embedPoly r = 0` with `deg r < d`, then `q = 0` and `r = 0`!
    intro q r hrdeg hzero
    by_cases hq : q = 0
    · refine ⟨hq, ?_⟩
      rw [hq, zero_mul, zero_add] at hzero
      ext j; rw [← slice_embedPoly (hρ := hρ), hzero, slice_zero, Polynomial.coeff_zero]
    · exfalso
      -- Choose `e₀` maximizing `‖slice q e‖ * σ^e` (exists since `‖slice q e‖ * σ^e → 0` and `q ≠ 0`)!
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      obtain ⟨N, hN0⟩ := Metric.tendsto_atTop.mp (tendsto_slice q) (‖q‖ / 2) (half_pos hqpos)
      have hN : ∀ e, N ≤ e → ‖slice q e‖ * σ ^ e < ‖q‖ / 2 := fun e he => by
        have h := hN0 e he
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e))] at h
      have hNpos : 0 < N := by
        by_contra h0; have hN0 : N = 0 := by omega
        have : ‖q‖ ≤ ‖q‖ / 2 := norm_le_of_slice (half_pos hqpos).le fun e =>
          (hN e (by omega)).le
        linarith
      -- Take the LARGEST `e₀ < N` maximizing `‖slice q e‖ * σ^e`
      obtain ⟨e₀, he₀_mem, he₀_max⟩ := (Finset.range N).exists_max_image
        (fun e => ‖slice q e‖ * σ ^ e) ⟨0, Finset.mem_range.mpr hNpos⟩
      have he₀_all : ∀ e, ‖slice q e‖ * σ ^ e ≤ ‖slice q e₀‖ * σ ^ e₀ := fun e => by
        by_cases he : e < N
        · exact he₀_max e (Finset.mem_range.mpr he)
        · have hlt : ‖slice q e‖ * σ ^ e < ‖q‖ / 2 := by
            exact hN e (by omega)
          have hqle : ‖q‖ ≤ ‖slice q e₀‖ * σ ^ e₀ := by
            by_contra hgt; push Not at hgt
            have : ‖q‖ ≤ max (‖slice q e₀‖ * σ ^ e₀) (‖q‖ / 2) :=
              norm_le_of_slice (le_max_of_le_right (half_pos hqpos).le) fun j => by
                by_cases hj : j < N
                · exact le_max_of_le_left (he₀_max j (Finset.mem_range.mpr hj))
                · exact le_max_of_le_right (by
                    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _))] using
                      (hN j (by omega)).le)
            rcases max_lt hgt (half_lt_self hqpos) |> not_le_of_gt <| this with h
            exact h
          linarith
      have hM_eq : ‖slice q e₀‖ * σ ^ e₀ = ‖q‖ :=
        le_antisymm (norm_slice_mul_le q e₀) (norm_le_of_slice
          (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _)) he₀_all)
      -- Pick the largest `e₁` with `‖slice q e₁‖ * σ^e₁ = ‖q‖`
      let Smax := (Finset.range N).filter (fun e => ‖slice q e‖ * σ ^ e = ‖q‖)
      have hSne : Smax.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀_mem, hM_eq⟩⟩
      let e₁ := Smax.max' hSne
      have he₁_eq : ‖slice q e₁‖ * σ ^ e₁ = ‖q‖ :=
        (Finset.mem_filter.mp (Finset.max'_mem Smax hSne)).2
      have he₁_gt : ∀ i, e₁ < i → ‖slice q i‖ * σ ^ i < ‖q‖ := fun i hi => by
        refine lt_of_le_of_ne (norm_slice_mul_le q i) fun heq => ?_
        have hiN : i < N := by
          by_contra hge
          have hlt : ‖slice q i‖ * σ ^ i < ‖q‖ / 2 := by
            exact hN i (by omega)
          linarith
        exact not_le_of_gt hi (Finset.le_max' Smax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, heq⟩))
      -- Examine `slice (q * f) (e₁ + d) = 0`!
      have hqf0 : slice (q * f) (e₁ + d) = 0 := by
        have := congrArg (fun x => slice x (e₁ + d)) hzero
        rw [slice_add, slice_embedPoly, hrdeg (e₁ + d) (by omega), add_zero, slice_zero] at this
        exact this
      rw [slice_mul, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _))),
        Nat.add_sub_cancel_left] at hqf0
      have hmain : slice q e₁ * slice f d =
          -(∑ i ∈ (Finset.range (e₁ + d + 1)).erase e₁, slice q i * slice f (e₁ + d - i)) :=
        eq_neg_of_add_eq_zero_left hqf0
      -- Lower bound: `‖slice q e₁‖ ≤ ‖slice q e₁ * slice f d‖` since `‖u⁻¹‖ ≤ 1`!
      have hlb : ‖slice q e₁‖ ≤ ‖slice q e₁ * slice f d‖ := by
        have : slice q e₁ = (slice q e₁ * slice f d) * (↑u⁻¹ : TateAlg K (Fin.init ρ) _) := by
          rw [mul_assoc, ← hu, show (u : TateAlg K (Fin.init ρ) _) * ↑u⁻¹ = 1 from u.val_inv, mul_one]
        calc ‖slice q e₁‖ = ‖(slice q e₁ * slice f d) * (↑u⁻¹ : TateAlg K (Fin.init ρ) _)‖ :=
              congrArg norm this
          _ ≤ ‖slice q e₁ * slice f d‖ * ‖(↑u⁻¹ : TateAlg K (Fin.init ρ) _)‖ := norm_mul_le _ _
          _ ≤ ‖slice q e₁ * slice f d‖ * 1 := mul_le_mul_of_nonneg_left huinv (norm_nonneg _)
          _ = ‖slice q e₁ * slice f d‖ := mul_one _
      -- Upper bound: every term `i ≠ e₁` has `‖slice q i * slice f (e₁ + d - i)‖ * σ^(e₁ + d) < ‖q‖ * σ^d`!
      have hterm_lt : ∀ i ∈ (Finset.range (e₁ + d + 1)).erase e₁,
          ‖slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d) < ‖q‖ * σ ^ d := by
        intro i hi
        have hne : i ≠ e₁ := (Finset.mem_erase.mp hi).1
        have hle_ed : i ≤ e₁ + d := by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
        have hsplit : σ ^ (e₁ + d) = σ ^ i * σ ^ (e₁ + d - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hle_ed]
        calc ‖slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d)
            ≤ (‖slice q i‖ * σ ^ i) * (‖slice f (e₁ + d - i)‖ * σ ^ (e₁ + d - i)) := by
              refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hσ.le _)).trans_eq ?_
              rw [hsplit]; ring
          _ < ‖q‖ * σ ^ d := by
              by_cases hlt : i < e₁
              · refine (mul_le_mul (norm_slice_mul_le q i) (htail _ (by omega))
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _)) hqpos.le).trans_lt ?_
                calc ‖q‖ * (θ * σ ^ d) = (‖q‖ * θ) * σ ^ d := by ring
                  _ < (‖q‖ * 1) * σ ^ d :=
                      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hθ1 hqpos) hσd
                  _ = ‖q‖ * σ ^ d := by ring
              · have hgt : e₁ < i := by omega
                exact (mul_le_mul_of_nonneg_left (hfb _)
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _))).trans_lt
                  (mul_lt_mul_of_pos_right (he₁_gt i hgt) hσd)
      let S := (Finset.range (e₁ + d + 1)).erase e₁
      have hub : ‖∑ i ∈ S, slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d) < ‖q‖ * σ ^ d := by
        by_cases hS : S.Nonempty
        · obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image
            (fun i => ‖slice q i * slice f (e₁ + d - i)‖) hS
          refine (mul_le_mul_of_nonneg_right
            (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax)
            (pow_nonneg hσ.le _)).trans_lt (hterm_lt i₀ hi₀)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, norm_zero, zero_mul]
          exact mul_pos hqpos hσd
      have hlb' : ‖q‖ * σ ^ d ≤ ‖slice q e₁ * slice f d‖ * σ ^ (e₁ + d) := by
        rw [← he₁_eq, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlb (pow_nonneg hσ.le _)) hσd.le
      rw [hmain, norm_neg] at hlb'
      linarith

/-- Monic Weierstrass Preparation Theorem: every `IsDistinguished hρ f d` factors as
`f = u * embedPoly hρ P` with `u` a unit of `B⟨σ⁻¹ t⟩` and `P ∈ B[X]` monic of degree `d`. -/
private theorem weierstrass_prep_full {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {f : TateAlg K ρ hρ} {d : ℕ} (hf : IsDistinguished hρ f d) :
    ∃ (v : (TateAlg K ρ hρ)ˣ) (P : (TateAlg K (Fin.init ρ) (initPos hρ))[X]),
      P.Monic ∧ P.natDegree = d ∧ IsDistinguished hρ (embedPoly hρ P) d ∧
      f = (v : TateAlg K ρ hρ) * embedPoly hρ P := by
  obtain ⟨hdiv, _⟩ := weierstrass_div hf
  rcases hf with ⟨u, θ, hu, huinv, hfb, hθ0, hθ1, htail⟩
  let σ := ρ (Fin.last k)
  have hσ : 0 < σ := hρ (Fin.last k)
  have hσd : 0 < σ ^ d := pow_pos hσ d
  let td : TateAlg K ρ hρ := (TateAlg.varX (Fin.last k)) ^ d
  have htd_norm : ‖td‖ ≤ σ ^ d :=
    (norm_pow_le (TateAlg.varX (Fin.last k)) d).trans_eq (by rw [TateAlg.norm_varX])
  obtain ⟨q, r, hqr, hrdeg, hqn, hrn⟩ := hdiv td
  have hq_le1 : ‖q‖ ≤ 1 :=
    (hqn.trans (mul_le_mul_of_nonneg_left htd_norm (inv_nonneg.mpr hσd.le))).trans_eq
      (inv_mul_cancel₀ hσd.ne')
  let P : (TateAlg K (Fin.init ρ) _)[X] := X ^ d - r
  have hP_eq : embedPoly hρ P = q * f := by
    change embedPoly hρ (X ^ d - r) = q * f
    rw [map_sub, map_pow, show embedPoly hρ X = TateAlg.varX (Fin.last k) by dsimp only [embedPoly]; exact Polynomial.eval₂_X _ _]
    change td - embedPoly hρ r = q * f
    linear_combination hqr
  have hP_monic : P.Monic := by
    by_cases hr0 : r = 0
    · simp [P, hr0, Polynomial.monic_X_pow]
    · refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow d) ?_
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr ?_)
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hrdeg r.natDegree (Nat.le_of_not_lt hge))
  have hP_deg : P.natDegree = d := by
    by_cases hr0 : r = 0
    · simp [P, hr0]
    · have hlt : r.natDegree < d := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hrdeg r.natDegree (Nat.le_of_not_lt hge))
      change (X ^ d + -r).natDegree = d
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [hlt]
  -- Show `q` is a unit in `TateAlg K ρ hρ`: specifically `‖1 - q * c_u‖ ≤ θ < 1`!
  -- First show `∀ e ≥ 1, ‖slice q e‖ * σ^e ≤ θ` by contradiction on largest violating `e`!
  have hq_hi : ∀ e, 1 ≤ e → ‖slice q e‖ * σ ^ e ≤ θ := by
    by_contra hbad; push Not at hbad
    rcases hbad with ⟨e₀, he₀, he₀_gt⟩
    let c₀ : ℝ := ‖slice q e₀‖ * σ ^ e₀
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_slice q) c₀ (by linarith)
    let S := (Finset.Icc 1 (max N e₀)).filter (fun e => c₀ ≤ ‖slice q e‖ * σ ^ e)
    have hSne : S.Nonempty :=
      ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he₀, le_max_right _ _⟩, le_rfl⟩⟩
    let e₁ := S.max' hSne
    have he₁_pos : 1 ≤ e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1).1
    have he₁_c₀ : c₀ ≤ ‖slice q e₁‖ * σ ^ e₁ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have he₁_gt : θ < ‖slice q e₁‖ * σ ^ e₁ := lt_of_lt_of_le he₀_gt he₁_c₀
    have he₁_lt : ∀ i, e₁ < i → ‖slice q i‖ * σ ^ i < ‖slice q e₁‖ * σ ^ e₁ := by
      intro i hi
      by_cases hci : c₀ ≤ ‖slice q i‖ * σ ^ i
      · have hiN : max N e₀ < i := by
          by_contra hle
          exact not_le_of_gt hi (Finset.le_max' S i
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hci⟩))
        have hlt := hN i (by omega)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _))] at hlt
        exact absurd hlt (not_lt_of_ge hci)
      · exact lt_of_lt_of_le (lt_of_not_ge hci) he₁_c₀
    have he₁_max : ∀ i, e₁ < i → ‖slice q i‖ * σ ^ i ≤ max θ (‖slice q e₁‖ * σ ^ e₁) ∧
        ‖slice q i‖ * σ ^ i < ‖slice q e₁‖ * σ ^ e₁ := fun i hi =>
      ⟨le_max_of_le_right (he₁_lt i hi).le, he₁_lt i hi⟩
    -- Note: `slice (q * f) (e₁ + d) = P.coeff (e₁ + d) = 0` since `e₁ ≥ 1`!
    have hqf0 : slice (q * f) (e₁ + d) = 0 := by
      rw [← hP_eq, slice_embedPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [slice_mul, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _))),
      Nat.add_sub_cancel_left] at hqf0
    have hmain := eq_neg_of_add_eq_zero_left hqf0
    have hlb : ‖slice q e₁‖ ≤ ‖slice q e₁ * slice f d‖ := by
      have : slice q e₁ = (slice q e₁ * slice f d) * (↑u⁻¹ : TateAlg K (Fin.init ρ) _) := by
        rw [mul_assoc, ← hu, show (u : TateAlg K (Fin.init ρ) _) * ↑u⁻¹ = 1 from u.val_inv, mul_one]
      exact (congrArg norm this).le.trans
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left huinv (norm_nonneg _)).trans_eq (mul_one _)))
    let T := (Finset.range (e₁ + d + 1)).erase e₁
    have hub : ∀ i ∈ T,
        ‖slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d) <
          (‖slice q e₁‖ * σ ^ e₁) * σ ^ d := by
      intro i hi
      have hne : i ≠ e₁ := (Finset.mem_erase.mp hi).1
      have hle_ed : i ≤ e₁ + d := by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
      have hsp : σ ^ (e₁ + d) = σ ^ i * σ ^ (e₁ + d - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hle_ed]
      calc ‖slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d)
          ≤ (‖slice q i‖ * σ ^ i) * (‖slice f (e₁ + d - i)‖ * σ ^ (e₁ + d - i)) := by
            refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hσ.le _)).trans_eq ?_
            rw [hsp]; ring
        _ < (‖slice q e₁‖ * σ ^ e₁) * σ ^ d := by
            by_cases hlt : i < e₁
            · have hqi : ‖slice q i‖ * σ ^ i ≤ 1 := (norm_slice_mul_le q i).trans hq_le1
              exact (mul_le_mul hqi (htail _ (by omega))
                (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _)) zero_le_one).trans_lt
                (by rw [one_mul]; exact mul_lt_mul_of_pos_right he₁_gt hσd)
            · exact (mul_le_mul_of_nonneg_left (hfb _)
                (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _))).trans_lt
                (mul_lt_mul_of_pos_right (he₁_max i (by omega)).2 hσd)
    have hsum_lt : ‖∑ i ∈ T, slice q i * slice f (e₁ + d - i)‖ * σ ^ (e₁ + d) <
        (‖slice q e₁‖ * σ ^ e₁) * σ ^ d := by
      by_cases hT : T.Nonempty
      · obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image
          (fun i => ‖slice q i * slice f (e₁ + d - i)‖) hT
        exact (mul_le_mul_of_nonneg_right
          (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax)
          (pow_nonneg hσ.le _)).trans_lt (hub i₀ hi₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, norm_zero, zero_mul]
        exact mul_pos (by linarith) hσd
    have hlb' : (‖slice q e₁‖ * σ ^ e₁) * σ ^ d ≤ ‖slice q e₁ * slice f d‖ * σ ^ (e₁ + d) := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlb (pow_nonneg hσ.le _)) hσd.le
    rw [hmain, norm_neg] at hlb'
    linarith
  -- Now compare degree `d` of `embedPoly P = q * f`: `1 = slice q 0 * u + ∑_{1 ≤ i ≤ d} slice q i * slice f (d - i)`!
  have hqd : ‖1 - slice q 0 * (u : TateAlg K (Fin.init ρ) _)‖ ≤ θ := by
    have hd_eq : (1 : TateAlg K (Fin.init ρ) _) = slice (q * f) d := by
      rw [← hP_eq, slice_embedPoly, ← hP_deg]; exact hP_monic.leadingCoeff.symm
    rw [slice_mul, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ d)),
      Nat.sub_zero, ← hu] at hd_eq
    have hsub : 1 - slice q 0 * (u : TateAlg K (Fin.init ρ) _) =
        ∑ i ∈ (Finset.range (d + 1)).erase 0, slice q i * slice f (d - i) := by
      linear_combination hd_eq
    rw [hsub]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hθ0 fun i hi => ?_
    rw [← mul_le_mul_iff_left₀ hσd]
    have hi1 : 1 ≤ i := by have := (Finset.mem_erase.mp hi).1; omega
    have hid : i ≤ d := by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
    have hsp : σ ^ d = σ ^ i * σ ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
    calc ‖slice q i * slice f (d - i)‖ * σ ^ d
        ≤ (‖slice q i‖ * σ ^ i) * (‖slice f (d - i)‖ * σ ^ (d - i)) := by
          refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hσ.le _)).trans_eq ?_
          rw [hsp]; ring
      _ ≤ θ * σ ^ d := mul_le_mul (hq_hi i hi1) (hfb (d - i))
          (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le _)) hθ0
  -- Hence `‖1 - q * embedPoly (C u)‖ ≤ θ < 1`, so `q * embedPoly (C u)` is a unit, so `q` is a unit!
  let cu : TateAlg K ρ hρ := embedPoly hρ (C (u : TateAlg K (Fin.init ρ) _))
  have hcu_unit : IsUnit cu :=
    ⟨⟨cu, embedPoly hρ (C (↑u⁻¹ : TateAlg K (Fin.init ρ) _)),
      by dsimp only [cu]; rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one],
      by dsimp only [cu]; rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]⟩, rfl⟩
  have hqu_lt : ‖1 - q * cu‖ < 1 := by
    refine (norm_le_of_slice hθ0 fun e => ?_).trans_lt hθ1
    have hqcu : slice (q * cu) e = slice q e * (u : TateAlg K (Fin.init ρ) _) := by
      rw [slice_mul]
      simp_rw [cu, slice_embedPoly, Polynomial.coeff_C]
      rw [Finset.sum_eq_single e
        (fun i hi hie => by rw [if_neg (by have := Finset.mem_range.mp hi; omega), mul_zero])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
        Nat.sub_self, if_pos rfl]
    rw [slice_sub, slice_one, hqcu]
    cases e with
    | zero => simpa using hqd
    | succ e =>
      rw [if_neg (Nat.succ_ne_zero e), zero_sub, norm_neg]
      have hu_le1 : ‖(u : TateAlg K (Fin.init ρ) _)‖ ≤ 1 := by
        have := hfb d; rw [← hu] at this
        exact (mul_le_mul_iff_left₀ hσd).mp (by simpa using this)
      calc ‖slice q (e + 1) * (u : TateAlg K (Fin.init ρ) _)‖ * σ ^ (e + 1)
          ≤ ‖slice q (e + 1)‖ * 1 * σ ^ (e + 1) :=
            mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)))
              (pow_nonneg hσ.le _)
        _ ≤ θ := by rw [mul_one]; exact hq_hi (e + 1) (by omega)
  have hqu_unit : IsUnit (q * cu) := by
    have := isUnit_one_sub_of_norm_lt_one hqu_lt
    rwa [sub_sub_cancel] at this
  have hq_unit : IsUnit q := by
    rcases hqu_unit with ⟨w, hw⟩
    exact IsUnit.of_mul_eq_one (cu * ↑w⁻¹) (by rw [← mul_assoc, ← hw, Units.mul_inv])
  rcases hq_unit with ⟨wq, rfl⟩
  have hP_dist : IsDistinguished hρ (embedPoly hρ P) d :=
    ⟨1, 0, by rw [slice_embedPoly, ← hP_deg, hP_monic.coeff_natDegree]; rfl,
      by simp, fun e => by
        rw [slice_embedPoly]
        rcases lt_trichotomy e d with hlt | rfl | hgt
        · have hpe : P.coeff e = -r.coeff e := by
            change (X ^ d - r).coeff e = -r.coeff e; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hlt.ne, zero_sub]
          rw [hpe, norm_neg, ← slice_embedPoly (hρ := hρ)]
          exact (norm_slice_mul_le _ e).trans (hrn.trans htd_norm)
        · rw [← hP_deg, hP_monic.coeff_natDegree, norm_one, one_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt), norm_zero, zero_mul]
          exact hσd.le,
      le_rfl, zero_lt_one, fun e hgt => by
        rw [slice_embedPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
          norm_zero, zero_mul, zero_mul]⟩
  refine ⟨wq⁻¹, P, hP_monic, hP_deg, hP_dist, ?_⟩
  rw [hP_eq, ← mul_assoc, Units.inv_mul, one_mul]

end PolydiscBanach

/-! ### Section 4: Odd-dyadic strict radii and isometric Nagata automorphisms -/

section DyadicNagata

open Polynomial

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- A polyradius `ρ : Fin n → ℝ` is `(ϖ, M)`-dyadic if each `ρ i = ‖ϖ‖ ^ (a_i / 2 ^ (M + i))`
for some odd integer `a_i : ℤ`. Restricting to `Fin.init ρ` preserves `(ϖ, M)`-dyadicity, and the
last exponent `a_k` is coprime to `2 ^ (M + k)`. -/
private def IsDyadicRadii (ϖ : K) (M : ℕ) {n : ℕ} (ρ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∃ a : ℤ, Odd a ∧ ρ i = ‖ϖ‖ ^ ((a : ℝ) / (2 : ℝ) ^ (M + i.1))

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma isDyadicRadii_init {ϖ : K} {M k : ℕ} {ρ : Fin (k + 1) → ℝ}
    (h : IsDyadicRadii ϖ M ρ) : IsDyadicRadii ϖ M (Fin.init ρ) :=
  fun i => h i.castSucc

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma exists_dyadic_shift {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hdyad : IsDyadicRadii ϖ M ρ) (i : Fin k) (m₀ : ℕ) :
    ∃ (m : ℕ) (u : K), max 1 m₀ ≤ m ∧ u ≠ 0 ∧
      ‖u‖ * ρ (Fin.last k) ^ m = ρ i.castSucc := by
  obtain ⟨ai, _, hai⟩ := hdyad i.castSucc
  obtain ⟨ak, hak_odd, hak⟩ := hdyad (Fin.last k)
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  let Qnat : ℕ := 2 ^ (M + k)
  let Q : ℤ := (2 : ℤ) ^ (M + k)
  have hQpos : (0 : ℤ) < Q := by positivity
  have hcop2 : IsCoprime ak (2 : ℤ) := by
    rcases hak_odd with ⟨c, rfl⟩
    exact ⟨-1, c + 1, by ring⟩
  have hcop : IsCoprime ak Q := hcop2.pow_right
  rcases hcop with ⟨x, y, hxy⟩
  let B : ℤ := (2 : ℤ) ^ (k - i.1) * ai
  let x₀ : ℤ := x * B
  let t : ℕ := max 1 m₀ + x₀.natAbs
  have hQ1 : (1 : ℤ) ≤ Q := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have hm_ge : ((max 1 m₀ : ℕ) : ℤ) ≤ x₀ + (t : ℤ) * Q := by
    have htQ : (t : ℤ) ≤ (t : ℤ) * Q := le_mul_of_one_le_right (Nat.cast_nonneg t) hQ1
    have habs : -(x₀.natAbs : ℤ) ≤ x₀ := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
    have htd : (t : ℤ) = (max 1 m₀ : ℕ) + (x₀.natAbs : ℤ) := by simp [t]
    linarith
  have hm_nn : 0 ≤ x₀ + (t : ℤ) * Q := le_trans (Nat.cast_nonneg _) hm_ge
  let m : ℕ := (x₀ + (t : ℤ) * Q).toNat
  have hm_cast : (m : ℤ) = x₀ + (t : ℤ) * Q := Int.toNat_of_nonneg hm_nn
  have hm_bound : max 1 m₀ ≤ m := by exact_mod_cast (hm_cast ▸ hm_ge)
  let d : ℤ := -y * B + (t : ℤ) * ak
  have hcong : (m : ℤ) * ak - B = d * Q := by
    rw [hm_cast]
    dsimp only [x₀, d]
    linear_combination B * hxy
  refine ⟨m, ϖ ^ (-d), hm_bound, zpow_ne_zero (-d) hϖ_ne, ?_⟩
  rw [norm_zpow, ← Real.rpow_intCast ‖ϖ‖ (-d), hak, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul hϖ0.le, ← Real.rpow_add hϖ0, hai]
  congr 1
  have hQne : (2 : ℝ) ^ (M + k) ≠ 0 := by positivity
  have hQine : (2 : ℝ) ^ (M + i.1) ≠ 0 := by positivity
  have hpow_split : (2 : ℝ) ^ (M + k) = (2 : ℝ) ^ (k - i.1) * (2 : ℝ) ^ (M + i.1) := by
    rw [← pow_add]; congr 1; have := i.isLt; omega
  have hcongR : (m : ℝ) * (ak : ℝ) - (2 : ℝ) ^ (k - i.1) * (ai : ℝ) =
      (d : ℝ) * (2 : ℝ) ^ (M + k) := by
    have hR : (((m : ℤ) * ak - B : ℤ) : ℝ) = ((d * Q : ℤ) : ℝ) := congrArg Int.cast hcong
    simpa [B, Q] using hR
  rw [Int.cast_neg, show (Fin.last k).1 = k from rfl]
  have h1 : -(d : ℝ) + (ak : ℝ) / (2 : ℝ) ^ (M + k) * (m : ℝ) =
      ((2 : ℝ) ^ (k - i.1) * (ai : ℝ)) / (2 : ℝ) ^ (M + k) := by
    field_simp [hQne]; linarith
  rw [h1, hpow_split, mul_div_mul_left _ _ (by positivity)]; rfl

/-- Cofinite ultrametric summability in any complete ultrametric normed group. -/
private lemma ultra_summable_cofinite {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [IsUltrametricDist E] {u : ι → E}
    (hu : Filter.Tendsto (fun a => ‖u a‖) Filter.cofinite (nhds 0)) : Summable u := by
  classical
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  have hfin : {a : ι | ε / 2 ≤ ‖u a‖}.Finite :=
    (Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hu (ε / 2) (half_pos hε))).subset
      fun a ha hlt => not_lt_of_ge ha (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; exact hlt)
  refine ⟨hfin.toFinset, fun s hs t ht => ?_⟩
  rw [dist_eq_norm, ← Finset.sum_sdiff_sub_sum_sdiff, sub_eq_add_neg]
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans ?_).trans_lt (half_lt_self hε)
  rw [norm_neg]
  refine max_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun a ha => ?_)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun a ha => ?_)
  · by_contra hgt; push Not at hgt
    exact (Finset.mem_sdiff.mp ha).2 (ht (hfin.mem_toFinset.mpr hgt.le))
  · by_contra hgt; push Not at hgt
    exact (Finset.mem_sdiff.mp ha).2 (hs (hfin.mem_toFinset.mpr hgt.le))

private lemma ultra_norm_tsum_le_cofinite {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [IsUltrametricDist E] {u : ι → E} (hs : Summable u) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ‖u a‖ ≤ C) : ‖∑' a, u a‖ ≤ C :=
  le_of_tendsto (continuous_norm.tendsto _ |>.comp hs.hasSum) <|
    Filter.Eventually.of_forall fun _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ => h a

omit [CompleteSpace K] in
private lemma tate_hasSum_monomial {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (f : TateAlg K ρ hρ) :
    HasSum (fun α : Fin n →₀ ℕ => TateAlg.monomial α (MvPowerSeries.coeff α f.val)) f := by
  change Filter.Tendsto _ Filter.atTop _; rw [tendsto_atTop_nhds]
  intro U hU hUo
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo f hU
  have hfin := finite_ge_of_restricted hρ f.prop (half_pos hε)
  refine ⟨hfin.toFinset, fun s hs => hεU ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (TateAlg.norm_le (half_pos hε).le fun α => ?_).trans_lt (half_lt_self hε)
  have hval : ∀ t : Finset (Fin n →₀ ℕ), (∑ β ∈ t, (TateAlg.monomial β (MvPowerSeries.coeff β f.val) : TateAlg K ρ hρ)).val =
      ∑ β ∈ t, MvPowerSeries.monomial β (MvPowerSeries.coeff β f.val) := fun t => by
    induction t using Finset.induction_on with
    | empty => rfl
    | @insert b t hbt ih => rw [Finset.sum_insert hbt, Finset.sum_insert hbt, TateAlg.val_add, ih]; rfl

  change ‖MvPowerSeries.coeff α ((∑ β ∈ s, TateAlg.monomial β (MvPowerSeries.coeff β f.val) :
    TateAlg K ρ hρ).val - f.val)‖ * polyradiusWeight ρ α ≤ ε / 2
  rw [map_sub, hval s, map_sum]
  by_cases hαs : α ∈ s
  · rw [Finset.sum_eq_single α
      (fun β _ hβα => by rw [MvPowerSeries.coeff_monomial, if_neg hβα.symm])
      (fun h => absurd hαs h), MvPowerSeries.coeff_monomial, if_pos rfl, sub_self, norm_zero,
      zero_mul]
    exact (half_pos hε).le
  · rw [Finset.sum_eq_zero (fun β hβ => by
      rw [MvPowerSeries.coeff_monomial, if_neg (fun h => hαs (by rwa [h]))]), zero_sub, norm_neg]
    by_contra hgt; push Not at hgt
    exact hαs (hs (hfin.mem_toFinset.mpr hgt.le))

/-- Multi-index monomial `∏ j, g j ^ α j` in `TateAlg K ρ hρ`. -/
private noncomputable def gpow {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (α : Fin n →₀ ℕ) : TateAlg K ρ hρ :=
  ∏ j : Fin n, g j ^ α j

omit [CompleteSpace K] in
private lemma gpow_zero {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) : gpow g 0 = 1 := by
  simp [gpow]

omit [CompleteSpace K] in
private lemma gpow_add {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (α β : Fin n →₀ ℕ) :
    gpow g (α + β) = gpow g α * gpow g β := by
  simp [gpow, pow_add, Finset.prod_mul_distrib]

omit [CompleteSpace K] in
private lemma gpow_single_one {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (j : Fin n) : gpow g (Finsupp.single j 1) = g j := by
  rw [gpow, Finset.prod_eq_single j
    (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij, pow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, pow_one]

omit [CompleteSpace K] in
private lemma norm_gpow_le {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) (α : Fin n →₀ ℕ) :
    ‖gpow g α‖ ≤ polyradiusWeight ρ α := by
  unfold gpow polyradiusWeight
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
    have hpow : ‖g j ^ α j‖ ≤ ρ j ^ α j :=
      (norm_pow_le (g j) (α j)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hg j) _)
    exact (norm_mul_le _ _).trans
      (mul_le_mul hpow ih (norm_nonneg _) (pow_nonneg (hρ j).le _))

omit [CompleteSpace K] in
private lemma monomial_eq_smul_gpow_varX {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (α : Fin n →₀ ℕ) (c : K) :
    (TateAlg.monomial α c : TateAlg K ρ hρ) = c • gpow TateAlg.varX α := by
  induction α using Finsupp.induction with
  | zero =>
    rw [gpow_zero]
    exact TateAlg.ext (by ext β; change MvPowerSeries.coeff β (MvPowerSeries.monomial 0 c) = MvPowerSeries.coeff β (c • (1 : MvPowerSeries _ K)); rw [MvPowerSeries.coeff_monomial, map_smul, smul_eq_mul, MvPowerSeries.coeff_one]; split_ifs <;> simp)
  | single_add j a α hj ha ih =>
    have hrec : ∀ b : ℕ, (TateAlg.monomial (Finsupp.single j b + α) c : TateAlg K ρ hρ) =
        (TateAlg.varX j) ^ b * TateAlg.monomial α c := fun b => by
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.add_comm b 1, Finsupp.single_add, add_assoc, pow_add, pow_one, mul_assoc, ← ihb]
        refine TateAlg.ext (by
          ext β
          have hmul : (MvPowerSeries.X j : MvPowerSeries (Fin n) K) *
              MvPowerSeries.monomial (Finsupp.single j b + α) c =
              MvPowerSeries.monomial (Finsupp.single j 1 + (Finsupp.single j b + α)) c := by
            rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]
          exact congrArg (MvPowerSeries.coeff β) hmul.symm)
    rw [hrec a, ih, mul_smul_comm, gpow_add]
    congr 2
    rw [gpow, Finset.prod_eq_single j
      (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij, pow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]

private lemma evalTate_summable {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) (f : TateAlg K ρ hρ) :
    Summable (fun α : Fin n →₀ ℕ => MvPowerSeries.coeff α f.val • gpow g α) :=
  ultra_summable_cofinite <| squeeze_zero (fun _ => norm_nonneg _)
    (fun α => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_gpow_le hg α) (norm_nonneg _))
    f.prop

/-- Contractive `K`-algebra substitution `f ↦ f(g₁, ..., gₙ)` on `TateAlg K ρ hρ` when `‖g j‖ ≤ ρ j`. -/
private noncomputable def evalTateFun {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (f : TateAlg K ρ hρ) : TateAlg K ρ hρ :=
  ∑' α : Fin n →₀ ℕ, MvPowerSeries.coeff α f.val • gpow g α

private lemma evalTate_props {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (hg : ∀ j, ‖g j‖ ≤ ρ j) :
    let F := evalTateFun (hρ := hρ) g
    (∀ f₁ f₂, F (f₁ + f₂) = F f₁ + F f₂) ∧
    (∀ f₁ f₂, F (f₁ * f₂) = F f₁ * F f₂) ∧
    (∀ c : K, F (algebraMap K (TateAlg K ρ hρ) c) = algebraMap K (TateAlg K ρ hρ) c) := by
  let F : TateAlg K ρ hρ → TateAlg K ρ hρ := evalTateFun (hρ := hρ) g
  have hnorm : ∀ f, ‖F f‖ ≤ ‖f‖ := fun f =>
    show ‖∑' α : Fin n →₀ ℕ, MvPowerSeries.coeff α f.val • gpow g α‖ ≤ ‖f‖ from
  ultra_norm_tsum_le_cofinite (evalTate_summable hg f) (norm_nonneg f) fun α => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (norm_gpow_le hg α) (norm_nonneg _)).trans
        (TateAlg.coeff_le_norm f α)
  have hadd : ∀ f₁ f₂, F (f₁ + f₂) = F f₁ + F f₂ := fun f₁ f₂ => by
    have hcongr : (fun α => MvPowerSeries.coeff α (f₁ + f₂).val • gpow g α) =
        fun α => MvPowerSeries.coeff α f₁.val • gpow g α +
          MvPowerSeries.coeff α f₂.val • gpow g α :=
      funext fun α => by change MvPowerSeries.coeff α (f₁.val + f₂.val) • _ = _; rw [map_add, add_smul]
    dsimp only [F, evalTateFun]; rw [hcongr]
    exact (evalTate_summable hg f₁).tsum_add (evalTate_summable hg f₂)
  have _hsmul : ∀ (c : K) f, F (c • f) = c • F f := fun c f => by
    have hcongr : (fun α => MvPowerSeries.coeff α (c • f).val • gpow g α) =
        fun α => c • (MvPowerSeries.coeff α f.val • gpow g α) :=
      funext fun α => by
        change MvPowerSeries.coeff α (c • f.val) • _ = _
        rw [map_smul, smul_eq_mul, mul_smul]
    dsimp only [F, evalTateFun]; rw [hcongr, Summable.tsum_const_smul c (evalTate_summable hg f)]
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun f =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun {f' : TateAlg K ρ hρ} (hf' : dist f' f < ε) => by
      have hsub : F f' - F f = F (f' - f) :=
        (eq_sub_iff_add_eq.mpr (by rw [← hadd (f' - f) f, sub_add_cancel])).symm
      rw [dist_eq_norm, hsub]
      exact (hnorm (f' - f)).trans_lt (by rwa [dist_eq_norm] at hf')⟩
  have hmon : ∀ (α : Fin n →₀ ℕ) (c : K), F (TateAlg.monomial (hρ := hρ) α c) = c • gpow g α := fun α c => by
    dsimp only [F, evalTateFun, TateAlg.monomial]
    rw [tsum_eq_single α (fun β hβα => by rw [MvPowerSeries.coeff_monomial, if_neg hβα, zero_smul]),
      MvPowerSeries.coeff_monomial, if_pos rfl]
  have _hfin : ∀ (s : Finset (Fin n →₀ ℕ)) (a : (Fin n →₀ ℕ) → K),
      F (∑ α ∈ s, TateAlg.monomial α (a α)) = ∑ α ∈ s, a α • gpow g α := fun s a => by
    induction s using Finset.induction_on with
    | empty =>
      change F 0 = 0
      simp [F, evalTateFun]
    | @insert β s hβs ih => rw [Finset.sum_insert hβs, Finset.sum_insert hβs, hadd, hmon, ih]
  have hmul : ∀ f₁ f₂, F (f₁ * f₂) = F f₁ * F f₂ := fun f₁ f₂ => by
    have hmul_mon : ∀ α₁ c₁ f₂, F (TateAlg.monomial α₁ c₁ * f₂) =
        F (TateAlg.monomial α₁ c₁) * F f₂ := fun α₁ c₁ f₂ => by
      have hlhs := (hcont.tendsto _).comp
        ((tate_hasSum_monomial f₂).mul_left (TateAlg.monomial α₁ c₁))
      have hrhs := ((continuous_const_mul (F (TateAlg.monomial α₁ c₁))).tendsto _).comp
        ((hcont.tendsto _).comp (tate_hasSum_monomial f₂))
      refine tendsto_nhds_unique (hlhs.congr fun s => ?_) hrhs
      dsimp only [Function.comp_apply]
      induction s using Finset.induction_on with
      | empty => simp [show F 0 = 0 by simp [F, evalTateFun]]
      | @insert α₂ s hα₂s ih =>
        rw [Finset.sum_insert hα₂s, hadd, ih, Finset.sum_insert hα₂s, hadd, mul_add]; congr 1
        have hmm : TateAlg.monomial (hρ := hρ) α₁ c₁ *
            TateAlg.monomial (hρ := hρ) α₂ (MvPowerSeries.coeff α₂ f₂.val) =
            TateAlg.monomial (hρ := hρ) (α₁ + α₂) (c₁ * MvPowerSeries.coeff α₂ f₂.val) :=
          TateAlg.ext (MvPowerSeries.monomial_mul_monomial _ _ _ _)
        rw [hmm, hmon, hmon, hmon, gpow_add, smul_mul_smul_comm]
    have hlhs := (hcont.tendsto _).comp ((tate_hasSum_monomial f₁).mul_right f₂)
    have hrhs := ((continuous_mul_const (F f₂)).tendsto _).comp
      ((hcont.tendsto _).comp (tate_hasSum_monomial f₁))
    refine tendsto_nhds_unique (hlhs.congr fun s => ?_) hrhs
    dsimp only [Function.comp_apply]
    induction s using Finset.induction_on with
    | empty => simp [show F 0 = 0 by simp [F, evalTateFun]]
    | @insert α₁ s hα₁s ih =>
      rw [Finset.sum_insert hα₁s, hadd, hmul_mon, ih, Finset.sum_insert hα₁s, hadd, add_mul]
  have halg : ∀ c : K, F (algebraMap K (TateAlg K ρ hρ) c) = algebraMap K (TateAlg K ρ hρ) c :=
    fun c => by
      have heq : algebraMap K (TateAlg K ρ hρ) c = TateAlg.monomial (hρ := hρ) 0 c :=
        TateAlg.ext (MvPowerSeries.ext fun β => by
          change MvPowerSeries.coeff β (MvPowerSeries.C c) =
            MvPowerSeries.coeff β ((MvPowerSeries.monomial 0) c)
          by_cases hβ : β = 0
          · subst hβ; rw [MvPowerSeries.coeff_zero_eq_constantCoeff,
              MvPowerSeries.constantCoeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
              MvPowerSeries.coeff_monomial_same]
          · rw [MvPowerSeries.coeff_C, if_neg hβ, MvPowerSeries.coeff_monomial, if_neg hβ])
      rw [heq, hmon, gpow_zero, Algebra.smul_def, mul_one, heq]
  exact ⟨hadd, hmul, halg⟩

private noncomputable def evalTate {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    (g : Fin n → TateAlg K ρ hρ) (hg : ∀ j, ‖g j‖ ≤ ρ j) :
    TateAlg K ρ hρ →ₐ[K] TateAlg K ρ hρ where
  toFun := evalTateFun g
  map_one' := by simpa using (evalTate_props g hg).2.2 1
  map_mul' := (evalTate_props g hg).2.1
  map_zero' := by simpa using (evalTate_props g hg).2.2 0
  map_add' := (evalTate_props g hg).1
  commutes' := (evalTate_props g hg).2.2

private lemma norm_evalTate_le {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) (f : TateAlg K ρ hρ) :
    ‖evalTate g hg f‖ ≤ ‖f‖ :=
  show ‖∑' α : Fin n →₀ ℕ, MvPowerSeries.coeff α f.val • gpow g α‖ ≤ ‖f‖ from
  ultra_norm_tsum_le_cofinite (evalTate_summable hg f) (norm_nonneg f) fun α => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_gpow_le hg α) (norm_nonneg _)).trans
      (TateAlg.coeff_le_norm f α)

private lemma continuous_evalTate {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) :
    Continuous (evalTate (K := K) (hρ := hρ) g hg) :=
  continuous_iff_continuousAt.mpr fun f =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun f' hf' => by
      rw [dist_eq_norm, ← map_sub]
      exact (norm_evalTate_le hg (f' - f)).trans_lt (by rwa [dist_eq_norm] at hf')⟩

private lemma evalTate_varX {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) (j : Fin n) :
    evalTate g hg (TateAlg.varX j) = g j := by
  change ∑' α : Fin n →₀ ℕ, MvPowerSeries.coeff α (MvPowerSeries.X j : MvPowerSeries (Fin n) K) • gpow g α = g j
  rw [tsum_eq_single (Finsupp.single j 1) (fun α hα => by
    rw [MvPowerSeries.coeff_X, if_neg hα, zero_smul]),
    MvPowerSeries.coeff_X, if_pos rfl, one_smul, gpow_single_one]

private lemma evalTate_monomial {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {g : Fin n → TateAlg K ρ hρ} (hg : ∀ j, ‖g j‖ ≤ ρ j) (α : Fin n →₀ ℕ) (c : K) :
    evalTate g hg (TateAlg.monomial α c) = c • gpow g α := by
  change ∑' β : Fin n →₀ ℕ, MvPowerSeries.coeff β (TateAlg.monomial α c : TateAlg K ρ hρ).val • gpow g β = _
  dsimp only [TateAlg.monomial]
  rw [tsum_eq_single α (fun β hβα => by
    rw [MvPowerSeries.coeff_monomial, if_neg hβα, zero_smul]),
    MvPowerSeries.coeff_monomial, if_pos rfl]

omit [CompleteSpace K] in
private lemma algHom_eq_of_varX {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ i, 0 < ρ i}
    {Φ Ψ : TateAlg K ρ hρ →ₐ[K] TateAlg K ρ hρ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hX : ∀ j : Fin n, Φ (TateAlg.varX j) = Ψ (TateAlg.varX j)) : Φ = Ψ := by
  ext f
  refine tendsto_nhds_unique ((hΦ.tendsto f).comp (tate_hasSum_monomial f))
    (((hΨ.tendsto f).comp (tate_hasSum_monomial f)).congr fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monomial_eq_smul_gpow_varX, map_smul, map_smul, gpow, map_prod, map_prod]
  congr 1; refine Finset.prod_congr rfl fun j _ => by rw [map_pow, map_pow, hX j]

/-- Nagata generator tuple `t_i ↦ t_i + u_i t_{k+1}^{m_i}` (`i < k`), `t_{k+1} ↦ t_{k+1}`. -/
private noncomputable def nagataGen {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (m : Fin k → ℕ) (u : Fin k → K) : Fin (k + 1) → TateAlg K ρ hρ :=
  Fin.snoc
    (fun i : Fin k => TateAlg.varX i.castSucc + u i • (TateAlg.varX (Fin.last k)) ^ m i)
    (TateAlg.varX (Fin.last k))

omit [CompleteSpace K] in
private lemma norm_nagataGen_le {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (m : Fin k → ℕ) (u : Fin k → K)
    (hu : ∀ i, ‖u i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc) (j : Fin (k + 1)) :
    ‖nagataGen hρ m u j‖ ≤ ρ j := by
  cases j using Fin.lastCases with
  | last => simp [nagataGen, TateAlg.norm_varX]
  | cast i =>
    simp only [nagataGen, Fin.snoc_castSucc]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [TateAlg.norm_varX]
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)).trans
        (by rw [TateAlg.norm_varX, hu i])

/-- Isometric Nagata `K`-algebra automorphism `t_i ↦ t_i + u_i t_{k+1}^{m_i}` of `TateAlg K ρ hρ`. -/
private noncomputable def nagataEquiv {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (m : Fin k → ℕ) (u : Fin k → K)
    (hu : ∀ i, ‖u i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc) :
    TateAlg K ρ hρ ≃ₐ[K] TateAlg K ρ hρ := by
  have hun : ∀ i, ‖(-u) i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc := fun i => by
    simp [hu i]
  let fwd := evalTate (nagataGen hρ m u) (norm_nagataGen_le hρ m u hu)
  let bwd := evalTate (nagataGen hρ m (-u)) (norm_nagataGen_le hρ m (-u) hun)
  have hcomp : ∀ (u₁ u₂ : Fin k → K)
      (h₁ : ∀ i, ‖u₁ i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc)
      (h₂ : ∀ i, ‖u₂ i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc),
      u₁ + u₂ = 0 →
      (evalTate (nagataGen hρ m u₁) (norm_nagataGen_le hρ m u₁ h₁)).comp
        (evalTate (nagataGen hρ m u₂) (norm_nagataGen_le hρ m u₂ h₂)) = AlgHom.id K _ := by
    intro u₁ u₂ h₁ h₂ hsum
    refine algHom_eq_of_varX ((continuous_evalTate (norm_nagataGen_le hρ m u₁ h₁)).comp (continuous_evalTate (norm_nagataGen_le hρ m u₂ h₂))) continuous_id
      fun j => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, evalTate_varX]
    cases j using Fin.lastCases with
    | last => simp [nagataGen, evalTate_varX]
    | cast i =>
      simp only [nagataGen, Fin.snoc_castSucc, map_add, map_smul, map_pow, evalTate_varX,
        Fin.snoc_last]
      rw [add_assoc, ← add_smul, show u₁ i + u₂ i = 0 from congrFun hsum i, zero_smul, add_zero]
  exact AlgEquiv.ofAlgHom fwd bwd (hcomp u (-u) hu hun (add_neg_cancel u))
    (hcomp (-u) u hun hu (neg_add_cancel u))

private lemma norm_nagataEquiv {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (m : Fin k → ℕ) (u : Fin k → K)
    (hu : ∀ i, ‖u i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc) (f : TateAlg K ρ hρ) :
    ‖nagataEquiv hρ m u hu f‖ = ‖f‖ := by
  have hun : ∀ i, ‖(-u) i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc := fun i => by simp [hu i]
  apply le_antisymm (norm_evalTate_le (norm_nagataGen_le hρ m u hu) f)
  have h1 : ‖(nagataEquiv hρ m u hu).symm (nagataEquiv hρ m u hu f)‖ ≤
      ‖nagataEquiv hρ m u hu f‖ := norm_evalTate_le (norm_nagataGen_le hρ m (-u) hun) _
  rwa [AlgEquiv.symm_apply_apply] at h1

omit [CompleteSpace K] in
private lemma slice_nagata_gpow_gt {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (m : Fin k → ℕ) (hm : ∀ i, 1 ≤ m i) (u : Fin k → K) (α : Fin (k + 1) →₀ ℕ) :
    let μ := (∑ i : Fin k, α i.castSucc * m i) + α (Fin.last k)
    (∀ e, μ < e → slice (gpow (nagataGen hρ m u) α) e = 0) ∧
      slice (gpow (nagataGen hρ m u) α) μ =
        algebraMap K _ (∏ i : Fin k, u i ^ α i.castSucc) := by
  induction α using Finsupp.induction with
  | zero =>
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      pow_zero, Finset.prod_const_one, map_one, gpow_zero]
    exact ⟨fun e he => by rw [slice_one, if_neg (by omega)], by rw [slice_one, if_pos rfl]⟩
  | single_add j a α hj ha ih =>
    suffices ∀ b : ℕ,
        let β := Finsupp.single j b + α
        let μ := (∑ i : Fin k, β i.castSucc * m i) + β (Fin.last k)
        (∀ e, μ < e → slice (gpow (nagataGen hρ m u) β) e = 0) ∧
          slice (gpow (nagataGen hρ m u) β) μ =
            algebraMap K _ (∏ i : Fin k, u i ^ β i.castSucc) from this a
    intro b
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rcases ihb with ⟨ih_gt, ih_eq⟩
      set β := Finsupp.single j b + α
      set μβ := (∑ i : Fin k, β i.castSucc * m i) + β (Fin.last k)
      have hβ1 : Finsupp.single j (b + 1) + α = Finsupp.single j 1 + β := by
        rw [Nat.add_comm b 1, Finsupp.single_add, add_assoc]
      have hgpow : gpow (nagataGen hρ m u) (Finsupp.single j (b + 1) + α) =
          nagataGen hρ m u j * gpow (nagataGen hρ m u) β := by
        rw [hβ1, gpow_add, gpow_single_one]
      cases j using Fin.lastCases with
      | last =>
        have hμ : (∑ i : Fin k, (Finsupp.single (Fin.last k) (b + 1) + α) i.castSucc * m i) +
            (Finsupp.single (Fin.last k) (b + 1) + α) (Fin.last k) = μβ + 1 := by
          have h1 : (∑ i : Fin k, (Finsupp.single (Fin.last k) (b + 1) + α) i.castSucc * m i) =
              ∑ i : Fin k, β i.castSucc * m i := Finset.sum_congr rfl fun i _ => by
            rw [hβ1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne, zero_add]
          have h2 : (Finsupp.single (Fin.last k) (b + 1) + α) (Fin.last k) = β (Fin.last k) + 1 := by
            rw [hβ1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
          rw [h1, h2]; dsimp only [μβ]; omega
        have hprod : (∏ i : Fin k, u i ^ (Finsupp.single (Fin.last k) (b + 1) + α) i.castSucc) =
            ∏ i : Fin k, u i ^ β i.castSucc := by
          rw [hβ1]; refine Finset.prod_congr rfl fun i _ => by
            simp [Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne]
        have hsl : ∀ e, slice (TateAlg.varX (Fin.last k) * gpow (nagataGen hρ m u) β) e =
            if e = 0 then 0 else slice (gpow (nagataGen hρ m u) β) (e - 1) := fun e => by
          rw [slice_mul]; cases e with
          | zero => rw [Finset.sum_range_one, Nat.sub_zero, slice_varX_last, if_pos rfl, if_neg (by omega), zero_mul]
          | succ e => rw [if_neg (Nat.succ_ne_zero e), Finset.sum_eq_single 1 (fun l _ hl => by rw [slice_varX_last, if_neg hl, zero_mul]) (fun h => absurd (Finset.mem_range.mpr (by omega)) h), slice_varX_last, if_pos rfl, one_mul, Nat.add_sub_cancel]
        dsimp only; rw [hμ, hgpow, hprod, show nagataGen hρ m u (Fin.last k) =
          TateAlg.varX (Fin.last k) by simp [nagataGen]]
        exact ⟨fun e he => by rw [hsl, if_neg (by omega)]; exact ih_gt (e - 1) (by omega),
          by rw [hsl, if_neg (by omega), Nat.add_sub_cancel, ih_eq]⟩
      | cast i₀ =>
        have hmi : 1 ≤ m i₀ := hm i₀
        have hμ : (∑ i : Fin k, (Finsupp.single i₀.castSucc (b + 1) + α) i.castSucc * m i) +
            (Finsupp.single i₀.castSucc (b + 1) + α) (Fin.last k) = μβ + m i₀ := by
          rw [hβ1]
          have hsum : (∑ i : Fin k,
              ((Finsupp.single i₀.castSucc 1 : Fin (k + 1) →₀ ℕ) + β) i.castSucc * m i) =
              m i₀ + ∑ i : Fin k, β i.castSucc * m i := by
            have h1 : (∑ i : Fin k, (Finsupp.single i₀.castSucc 1 : Fin (k + 1) →₀ ℕ) i.castSucc * m i) = m i₀ := by
              rw [Finset.sum_eq_single i₀
                (fun i _ hi => by
                  have hne : i₀.castSucc ≠ i.castSucc := fun h => hi (Fin.castSucc_injective k h).symm
                  rw [Finsupp.single_apply, if_neg hne, zero_mul])
                (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same, one_mul]
            rw [← h1, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply, add_mul]
          rw [hsum, Finsupp.add_apply, Finsupp.single_apply,
            if_neg (Fin.castSucc_lt_last i₀).ne, zero_add]
          dsimp [μβ]; omega
        have hprod : (∏ i : Fin k, u i ^ (Finsupp.single i₀.castSucc (b + 1) + α) i.castSucc) =
            u i₀ * ∏ i : Fin k, u i ^ β i.castSucc := by
          rw [hβ1]
          simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single i₀
            (fun i _ hi => by
              have hne : i₀.castSucc ≠ i.castSucc := fun h => hi (Fin.castSucc_injective k h).symm
              rw [Finsupp.single_apply, if_neg hne, pow_zero])
            (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same, pow_one]
        have hsl_var : ∀ e, slice (TateAlg.varX i₀.castSucc * gpow (nagataGen hρ m u) β) e =
            TateAlg.varX i₀ * slice (gpow (nagataGen hρ m u) β) e := fun e => by
          rw [slice_mul, Finset.sum_eq_single 0
            (fun l _ hl => by
              have : slice (TateAlg.varX i₀.castSucc : TateAlg K ρ hρ) l = 0 :=
                TateAlg.ext (by
                  ext γ
                  change MvPowerSeries.coeff (snocIdx γ l) (MvPowerSeries.X i₀.castSucc) = 0
                  rw [MvPowerSeries.coeff_X, if_neg (fun h => hl (by
                    have := congrArg (fun δ => δ (Fin.last k)) h
                    simpa [snocIdx, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i₀).ne] using this))])
              rw [this, zero_mul])
            (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ e)) h), Nat.sub_zero]
          congr 1
          exact TateAlg.ext (by
            ext γ
            change MvPowerSeries.coeff (snocIdx γ 0) (MvPowerSeries.X i₀.castSucc) =
              MvPowerSeries.coeff γ (MvPowerSeries.X i₀)
            rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
            by_cases hγ : γ = Finsupp.single i₀ 1
            · subst hγ; rw [if_pos rfl, if_pos (by
                ext l; cases l using Fin.lastCases with
                | last => simp only [snocIdx, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_last]; exact (Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i₀).ne').symm
                | cast l =>
                  simp only [snocIdx, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_castSucc]
                  by_cases hl : l = i₀
                  · subst hl; simp
                  · rw [Finsupp.single_eq_of_ne hl,
                      Finsupp.single_eq_of_ne ((Fin.castSucc_injective k).ne_iff.mpr hl)])]
            · rw [if_neg hγ, if_neg (fun h => hγ (by
                ext l
                have := congrArg (fun δ => δ l.castSucc) h
                simp only [snocIdx, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_castSucc] at this
                rw [this]
                by_cases hl : l = i₀
                · subst hl; simp
                · rw [Finsupp.single_eq_of_ne hl,
                    Finsupp.single_eq_of_ne ((Fin.castSucc_injective k).ne_iff.mpr hl)]))])
        have hsl_pow : ∀ e, m i₀ ≤ e →
            slice ((TateAlg.varX (Fin.last k)) ^ m i₀ * gpow (nagataGen hρ m u) β) e =
              slice (gpow (nagataGen hρ m u) β) (e - m i₀) := fun e hme => by
          have hpow : ∀ q (x : TateAlg K ρ hρ) e, q ≤ e →
              slice ((TateAlg.varX (Fin.last k)) ^ q * x) e = slice x (e - q) := fun q => by
            induction q with
            | zero => intro x e _; simp
            | succ q ihq =>
              intro x e hqe
              rw [pow_succ', mul_assoc, slice_mul, Finset.sum_eq_single 1
                (fun l _ hl => by rw [slice_varX_last, if_neg hl, zero_mul])
                (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
                slice_varX_last, if_pos rfl, one_mul, ihq x (e - 1) (by omega), Nat.sub_sub, Nat.add_comm 1 q]
          exact hpow (m i₀) _ e hme
        have hsl_smul : ∀ (c : K) (x : TateAlg K ρ hρ) e, slice (c • x) e = c • slice x e :=
          fun c x e => TateAlg.ext (by ext γ; rfl)
        dsimp only; rw [hμ, hgpow, hprod, show nagataGen hρ m u i₀.castSucc =
          TateAlg.varX i₀.castSucc + u i₀ • (TateAlg.varX (Fin.last k)) ^ m i₀ by simp [nagataGen],
          add_mul, smul_mul_assoc]
        refine ⟨fun e he => ?_, ?_⟩
        · rw [slice_add, hsl_var, ih_gt e (by omega), mul_zero, zero_add, hsl_smul,
            hsl_pow e (by omega), ih_gt (e - m i₀) (by omega), smul_zero]
        · rw [slice_add, hsl_var, ih_gt (μβ + m i₀) (by omega), mul_zero, zero_add, hsl_smul,
            hsl_pow _ (by omega), Nat.add_sub_cancel, ih_eq, map_mul, Algebra.smul_def]

/-- Over a `(ϖ, M)`-dyadic polyradius (`0 < ‖ϖ‖`), every nonzero `f ∈ TateAlg K ρ hρ` can be
mapped by an isometric Nagata `K`-algebra automorphism `T` and rescaled by `c ∈ Kˣ` so that
`c • T f` is distinguished in the last variable of some degree `d`. -/
private theorem exists_nagata_distinguished {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    {f : TateAlg K ρ hρ} (hf_ne : f ≠ 0) :
    ∃ (T : TateAlg K ρ hρ ≃ₐ[K] TateAlg K ρ hρ) (c : K) (d : ℕ),
      (∀ g, ‖T g‖ = ‖g‖) ∧ c ≠ 0 ∧ IsDistinguished hρ (c • T f) d := by
  classical
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hf_vne : f.val ≠ 0 := fun h => hf_ne (TateAlg.ext h)
  obtain ⟨θ, hθ0, hθ1, hgap⟩ := exists_spectral_gap hρ f.prop hf_vne
  let S : Finset (Fin (k + 1) →₀ ℕ) :=
    (finite_ge_of_restricted hρ f.prop (half_pos hf_pos)).toFinset.filter
      (fun α => ‖MvPowerSeries.coeff α f.val‖ * polyradiusWeight ρ α = ‖f‖)
  have hmemS : ∀ α, α ∈ S ↔ ‖MvPowerSeries.coeff α f.val‖ * polyradiusWeight ρ α = ‖f‖ := by
    intro α; simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred]
    exact ⟨And.right, fun h => ⟨by linarith, h⟩⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ‖f‖ ≤ θ * ‖f‖ := TateAlg.norm_le (mul_nonneg hθ0 hf_pos.le) fun α =>
      hgap α (fun h => Finset.notMem_empty α (hemp ▸ (hmemS α).mpr h))
    nlinarith
  let D : ℕ := 1 + S.sup (fun α => Finset.univ.sup fun j : Fin (k + 1) => α j)
  have hD_pos : 1 ≤ D := Nat.le_add_right 1 _
  have hD : ∀ α ∈ S, ∀ j : Fin (k + 1), α j < D := fun α hα j =>
    Nat.lt_of_le_of_lt
      (le_trans (Finset.le_sup (f := fun l => α l) (Finset.mem_univ j))
        (Finset.le_sup (f := fun β : Fin (k + 1) →₀ ℕ => Finset.univ.sup fun l => β l) hα))
      (by dsimp [D]; omega)
  -- Choose `m : Fin k → ℕ` and `u : Fin k → K` recursively with `m r ≥ D * (1 + ∑_{l < r} m l)`!
  have hrec : ∀ r : ℕ, r ≤ k → ∃ (m : Fin r → ℕ) (u : Fin r → K),
      (∀ l : Fin r, 1 ≤ m l) ∧
      (∀ l : Fin r, D * (1 + ∑ p : Fin r, if p.1 < l.1 then m p else 0) ≤ m l) ∧
      (∀ (l : Fin r) (hl : l.1 < k), u l ≠ 0 ∧ ‖u l‖ * ρ (Fin.last k) ^ m l = ρ ⟨l.1, Nat.lt_succ_of_lt hl⟩) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun l _ => Fin.elim0 l⟩
    | succ r ih =>
      intro hrk
      obtain ⟨m', u', hm'1, hm'g, hu'⟩ := ih (by omega)
      let m₀ : ℕ := D * (1 + ∑ p : Fin r, m' p)
      obtain ⟨mr, ur, hmr, hur_ne, hur_eq⟩ :=
        exists_dyadic_shift hϖ0 hdyad ⟨r, hrk⟩ m₀
      refine ⟨Fin.snoc m' mr, Fin.snoc u' ur, ?_, ?_, ?_⟩
      · intro l; cases l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact le_trans (le_max_left _ _) hmr
        | cast l => simpa using hm'1 l
      · intro l; cases l using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.val_last]
          have hsum : (∑ p : Fin (r + 1), if p.1 < r then Fin.snoc m' mr p else 0) =
              ∑ p : Fin r, m' p := by
            rw [Fin.sum_univ_castSucc, Fin.val_last, if_neg (lt_irrefl r), add_zero]
            exact Finset.sum_congr rfl fun p _ => by simp [p.isLt]
          rw [hsum]; exact le_trans (le_max_right _ _) hmr
        | cast l =>
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          have hsum : (∑ p : Fin (r + 1), if p.1 < l.1 then Fin.snoc m' mr p else 0) =
              ∑ p : Fin r, if p.1 < l.1 then m' p else 0 := by
            rw [Fin.sum_univ_castSucc, Fin.val_last, if_neg (by have := l.isLt; omega), add_zero]
            exact Finset.sum_congr rfl fun p _ => by simp [Fin.val_castSucc]
          rw [hsum]; exact hm'g l
      · intro l hl; cases l using Fin.lastCases with
        | last => simpa using And.intro hur_ne hur_eq
        | cast l => simpa using hu' l (Nat.lt_of_lt_of_le l.isLt (by omega))
  obtain ⟨m, u, hm1, hmgap, hu_all⟩ := hrec k le_rfl
  have _hu_ne : ∀ i, u i ≠ 0 := fun i => (hu_all i i.isLt).1
  have hu_eq : ∀ i, ‖u i‖ * ρ (Fin.last k) ^ m i = ρ i.castSucc := fun i => (hu_all i i.isLt).2
  let μ : (Fin (k + 1) →₀ ℕ) → ℕ := fun α => (∑ i : Fin k, α i.castSucc * m i) + α (Fin.last k)
  -- Super-increasing `m` makes `μ` strictly injective on `S`!
  have hμ_inj : ∀ α ∈ S, ∀ β ∈ S, μ α = μ β → α = β := by
    intro α hα β hβ hμeq
    by_contra hne
    by_cases hpre : ∃ i : Fin k, α i.castSucc ≠ β i.castSucc
    · let bad := Finset.univ.filter (fun i : Fin k => α i.castSucc ≠ β i.castSucc)
      have hbad : bad.Nonempty := by rcases hpre with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := bad.max' hbad
      have hi₀_ne : α i₀.castSucc ≠ β i₀.castSucc := (Finset.mem_filter.mp (Finset.max'_mem bad hbad)).2
      have hi₀_hi : ∀ i : Fin k, i₀.1 < i.1 → α i.castSucc = β i.castSucc := fun i hi => by
        by_contra h
        exact not_le_of_gt hi (Finset.le_max' bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have hlt_abs : ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ i₀.castSucc < γ₂ i₀.castSucc →
          (∀ i : Fin k, i₀.1 < i.1 → γ₁ i.castSucc = γ₂ i.castSucc) → μ γ₁ < μ γ₂ := by
        intro γ₁ hγ₁ γ₂ hγ₂ hlt hhi
        have hlow : (∑ i : Fin k, if i.1 < i₀.1 then γ₁ i.castSucc * m i else 0) + γ₁ (Fin.last k) <
            m i₀ := by
          have h1 : (∑ i : Fin k, if i.1 < i₀.1 then γ₁ i.castSucc * m i else 0) ≤
              ∑ i : Fin k, if i.1 < i₀.1 then (D - 1) * m i else 0 :=
            Finset.sum_le_sum fun i _ => by
              split_ifs
              · exact Nat.mul_le_mul_right _ (by have := hD γ₁ hγ₁ i.castSucc; omega)
              · exact le_rfl
          have h2 : (∑ i : Fin k, if i.1 < i₀.1 then (D - 1) * m i else 0) =
              (D - 1) * ∑ i : Fin k, if i.1 < i₀.1 then m i else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          have hlast : γ₁ (Fin.last k) ≤ D - 1 := by have := hD γ₁ hγ₁ (Fin.last k); omega
          have hgm := hmgap i₀
          set L := ∑ i : Fin k, if i.1 < i₀.1 then m i else 0
          have h3 : (D - 1) * (1 + L) < D * (1 + L) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have h4 : (D - 1) * L + (D - 1) = (D - 1) * (1 + L) := by ring
          omega
        have hsplit' : ∀ γ : Fin (k + 1) →₀ ℕ,
            ∑ i : Fin k, γ i.castSucc * m i =
              (∑ i : Fin k, if i.1 < i₀.1 then γ i.castSucc * m i else 0) +
              γ i₀.castSucc * m i₀ +
              (∑ i : Fin k, if i₀.1 < i.1 then γ i.castSucc * m i else 0) := fun γ => by
          have hs1 : γ i₀.castSucc * m i₀ =
              ∑ i : Fin k, if i = i₀ then γ i.castSucc * m i else 0 := by
            simp
          rw [hs1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases lt_trichotomy i.1 i₀.1 with h1 | h2 | h3
          · rw [if_pos h1, if_neg (fun h : i = i₀ => by subst h; omega), if_neg (by omega), add_zero, add_zero]
          · rw [if_neg (by omega), if_pos (Fin.ext h2), if_neg (by omega), zero_add, add_zero]
          · rw [if_neg (by omega), if_neg (fun h : i = i₀ => by subst h; omega), if_pos h3, zero_add, zero_add]
        have hhi_eq : (∑ i : Fin k, if i₀.1 < i.1 then γ₁ i.castSucc * m i else 0) =
            (∑ i : Fin k, if i₀.1 < i.1 then γ₂ i.castSucc * m i else 0) :=
          Finset.sum_congr rfl fun i _ => by
            by_cases h : i₀.1 < i.1
            · simp only [if_pos h]; rw [hhi i h]
            · simp only [if_neg h]
        have hstep : (γ₁ i₀.castSucc + 1) * m i₀ ≤ γ₂ i₀.castSucc * m i₀ :=
          Nat.mul_le_mul_right _ hlt
        dsimp only [μ]; rw [hsplit' γ₁, hsplit' γ₂, hhi_eq, add_mul, one_mul] at *
        omega
      rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
      · exact (hlt_abs α hα β hβ hlt hi₀_hi).ne hμeq
      · exact (hlt_abs β hβ α hα hgt (fun i hi => (hi₀_hi i hi).symm)).ne hμeq.symm
    · push Not at hpre
      have hlast : α (Fin.last k) ≠ β (Fin.last k) := fun hl => hne (by
        ext j; cases j using Fin.lastCases with | last => exact hl | cast i => exact hpre i)
      have hsum : (∑ i : Fin k, α i.castSucc * m i) = ∑ i : Fin k, β i.castSucc * m i :=
        Finset.sum_congr rfl fun i _ => by rw [hpre i]
      dsimp only [μ] at hμeq; omega
  obtain ⟨α0, hα0S, hα0max⟩ := S.exists_max_image μ hSne
  let d : ℕ := μ α0
  let σ : ℝ := ρ (Fin.last k)
  have hσ : 0 < σ := hρ (Fin.last k)
  let c0 : K := MvPowerSeries.coeff α0 f.val * ∏ i : Fin k, u i ^ α0 i.castSucc
  have hc0_norm : ‖c0‖ * σ ^ d = ‖f‖ := by
    have h1 : ‖c0‖ * σ ^ d = ‖MvPowerSeries.coeff α0 f.val‖ * polyradiusWeight ρ α0 := by
      dsimp only [c0, d, μ, σ]
      simp only [norm_mul, norm_prod, norm_pow, pow_add, ← Finset.prod_pow_eq_pow_sum]
      have hassoc : ∀ a b c e : ℝ, a * b * (c * e) = a * (b * c) * e := fun _ _ _ _ => by ring
      rw [hassoc]
      have hpr : (∏ i : Fin k, ‖u i‖ ^ α0 i.castSucc) * (∏ i : Fin k, ρ (Fin.last k) ^ (α0 i.castSucc * m i)) =
          ∏ i : Fin k, ρ i.castSucc ^ α0 i.castSucc := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_comm (α0 i.castSucc), pow_mul, ← mul_pow, hu_eq i]
      rw [hpr, mul_assoc, polyradiusWeight, Fin.prod_univ_castSucc]
    exact h1.trans ((hmemS α0).mp hα0S)
  have hc0_pos : 0 < ‖c0‖ := pos_of_mul_pos_left (hc0_norm.symm ▸ hf_pos) (pow_nonneg hσ.le d)
  have hc0_ne : c0 ≠ 0 := norm_pos_iff.mp hc0_pos
  let T := nagataEquiv hρ m u hu_eq
  refine ⟨T, c0⁻¹, d, norm_nagataEquiv hρ m u hu_eq, inv_ne_zero hc0_ne, ?_⟩
  -- Decompose `c0⁻¹ • T f` termwise via `slice` continuity!
  let hg := norm_nagataGen_le hρ m u hu_eq
  let term : (Fin (k + 1) →₀ ℕ) → TateAlg K ρ hρ :=
    fun α => (c0⁻¹ * MvPowerSeries.coeff α f.val) • gpow (nagataGen hρ m u) α
  have hterm_sum : Summable term := by
    have hs := (evalTate_summable hg f).const_smul c0⁻¹
    exact hs.congr fun α => by rw [smul_smul]
  have hTf_eq : c0⁻¹ • T f = ∑' α, term α := by
    have hT : T f = ∑' α, MvPowerSeries.coeff α f.val • gpow (nagataGen hρ m u) α := rfl
    rw [hT, ← (evalTate_summable hg f).tsum_const_smul c0⁻¹]
    exact tsum_congr fun α => by rw [smul_smul]
  have hslice_cont : ∀ e : ℕ, Continuous (fun g : TateAlg K ρ hρ => slice g e) := fun e =>
    continuous_iff_continuousAt.mpr fun g₁ => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε * σ ^ e, mul_pos hε (pow_pos hσ e), fun g₂ hg₂ => by
        rw [dist_eq_norm, ← slice_sub]
        exact lt_of_mul_lt_mul_right
          ((norm_slice_mul_le (g₂ - g₁) e).trans_lt (by rwa [dist_eq_norm] at hg₂))
          (pow_nonneg hσ.le e)⟩
  have hslice_tsum : ∀ e : ℕ, HasSum (fun α => slice (term α) e) (slice (c0⁻¹ • T f) e) :=
    fun e => by
      rw [hTf_eq]
      refine ((hslice_cont e).tendsto _ |>.comp hterm_sum.hasSum).congr fun s => ?_
      dsimp only [Function.comp_apply]
      induction s using Finset.induction_on with
      | empty => exact slice_zero e
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, slice_add, ih]
  have hterm_notS : ∀ α, α ∉ S → ∀ e, ‖slice (term α) e‖ * σ ^ e ≤ θ * σ ^ d := fun α hα e => by
    refine (norm_slice_mul_le (term α) e).trans ?_
    dsimp only [term]
    rw [norm_smul, norm_mul, norm_inv]
    have h1 : ‖MvPowerSeries.coeff α f.val‖ * ‖gpow (nagataGen hρ m u) α‖ ≤ θ * ‖f‖ :=
      (mul_le_mul_of_nonneg_left (norm_gpow_le hg α) (norm_nonneg _)).trans
        (hgap α (fun h => hα ((hmemS α).mpr h)))
    calc ‖c0‖⁻¹ * ‖MvPowerSeries.coeff α f.val‖ * ‖gpow (nagataGen hρ m u) α‖
        = ‖c0‖⁻¹ * (‖MvPowerSeries.coeff α f.val‖ * ‖gpow (nagataGen hρ m u) α‖) := mul_assoc _ _ _
      _ ≤ ‖c0‖⁻¹ * (θ * ‖f‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc0_pos.le)
      _ = θ * σ ^ d := by rw [← hc0_norm]; field_simp [hc0_pos.ne']
  have hsl_smul : ∀ (c : K) (x : TateAlg K ρ hρ) e, slice (c • x) e = c • slice x e :=
    fun c x e => TateAlg.ext (by ext γ; rfl)
  -- Bound on `slice (c0⁻¹ • T f) d - 1`: `‖slice (c0⁻¹ • T f) d - 1‖ ≤ θ < 1`!
  have hterm_α0_d : slice (term α0) d = 1 := by
    dsimp only [term]; rw [hsl_smul, (slice_nagata_gpow_gt hρ m hm1 u α0).2, Algebra.smul_def,
      ← map_mul, mul_assoc, show MvPowerSeries.coeff α0 f.val *
        (∏ i : Fin k, u i ^ α0 i.castSucc) = c0 from rfl, inv_mul_cancel₀ hc0_ne, map_one]
  have hrem_d : ‖slice (c0⁻¹ • T f) d - 1‖ ≤ θ := by
    let rem : (Fin (k + 1) →₀ ℕ) → TateAlg K (Fin.init ρ) (initPos hρ) :=
      fun α => if α = α0 then 0 else slice (term α) d
    have hrem_has : HasSum rem (slice (c0⁻¹ • T f) d - 1) := by
      let delta : (Fin (k + 1) →₀ ℕ) → TateAlg K (Fin.init ρ) (initPos hρ) :=
        fun α => if α = α0 then 1 else 0
      have h1 : HasSum delta 1 := hasSum_ite_eq α0 (1 : TateAlg K (Fin.init ρ) (initPos hρ))
      refine ((hslice_tsum d).sub h1).congr_fun fun α => ?_
      dsimp only [rem, delta, Pi.sub_apply]
      by_cases h : α = α0
      · subst h; rw [if_pos rfl, if_pos rfl, hterm_α0_d, sub_self]
      · rw [if_neg h, if_neg h, sub_zero]
    rw [← hrem_has.tsum_eq]
    refine ultra_norm_tsum_le_cofinite hrem_has.summable hθ0 fun α => ?_
    dsimp only [rem]; split_ifs with h
    · rw [norm_zero]; exact hθ0
    · by_cases hαS : α ∈ S
      · have hlt : μ α < d := lt_of_le_of_ne (hα0max α hαS) (fun heq => h (hμ_inj α hαS α0 hα0S heq))
        rw [show slice (term α) d = 0 by
          dsimp only [term]; rw [hsl_smul, (slice_nagata_gpow_gt hρ m hm1 u α).1 d hlt, smul_zero],
          norm_zero]
        exact hθ0
      · exact le_of_mul_le_mul_right (hterm_notS α hαS d) (pow_pos hσ d)
  -- Hence `slice (c0⁻¹ • T f) d = 1 - y` with `‖y‖ ≤ θ < 1`, a unit with `‖v⁻¹‖ ≤ 1`!
  let y : TateAlg K (Fin.init ρ) (initPos hρ) := 1 - slice (c0⁻¹ • T f) d
  have hy_le : ‖y‖ ≤ θ := by rw [show y = -(slice (c0⁻¹ • T f) d - 1) by dsimp only [y]; abel, norm_neg]; exact hrem_d
  have hy_lt : ‖y‖ < 1 := lt_of_le_of_lt hy_le hθ1
  have hy_sum : Summable (fun j : ℕ => y ^ j) :=
    ultra_summable <| squeeze_zero (fun _ => norm_nonneg _) (fun j => norm_pow_le y j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg y) hy_lt)
  let vinv : TateAlg K (Fin.init ρ) (initPos hρ) := ∑' j : ℕ, y ^ j
  have hmul_inv : (1 - y) * vinv = 1 := by
    have ht : Filter.Tendsto (fun N => (1 - y) * ∑ j ∈ Finset.range N, y ^ j) Filter.atTop (nhds ((1 - y) * vinv)) :=
      ((continuous_const_mul (1 - y)).tendsto vinv).comp hy_sum.hasSum.tendsto_sum_nat
    have htel : ∀ N, (1 - y) * ∑ j ∈ Finset.range N, y ^ j = 1 - y ^ N :=
      fun N => by rw [mul_comm, geom_sum_mul_neg]
    have hlim : Filter.Tendsto (fun N => 1 - y ^ N) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : TateAlg K (Fin.init ρ) (initPos hρ)))).sub (tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ => norm_nonneg _) (fun N => norm_pow_le y N)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg y) hy_lt))
    exact tendsto_nhds_unique (ht.congr htel) hlim
  let v : (TateAlg K (Fin.init ρ) (initPos hρ))ˣ :=
    ⟨slice (c0⁻¹ • T f) d, vinv, by simpa [y] using hmul_inv,
      by rw [mul_comm]; simpa [y] using hmul_inv⟩
  have hvinv_le : ‖(↑v⁻¹ : TateAlg K (Fin.init ρ) (initPos hρ))‖ ≤ 1 :=
    ultra_norm_tsum_le (u := fun j : ℕ => y ^ j) hy_sum zero_le_one fun j =>
      (norm_pow_le y j).trans (pow_le_one₀ (norm_nonneg y) hy_lt.le)
  have hnorm_cTf : ‖c0⁻¹ • T f‖ = σ ^ d := by
    rw [norm_smul, norm_inv, norm_nagataEquiv, ← hc0_norm, inv_mul_cancel_left₀ hc0_pos.ne']
  refine ⟨v, θ, rfl, hvinv_le, fun e => (norm_slice_mul_le _ e).trans_eq hnorm_cTf, hθ0, hθ1,
    fun e hed => ?_⟩
  have hs := hslice_tsum e
  rw [← hs.tsum_eq]
  have hbd : ‖∑' α, slice (term α) e‖ ≤ θ * σ ^ d * (σ ^ e)⁻¹ :=
    ultra_norm_tsum_le_cofinite hs.summable
        (mul_nonneg (mul_nonneg hθ0 (pow_nonneg hσ.le d)) (inv_nonneg.mpr (pow_nonneg hσ.le e)))
        fun α => by
          refine (le_mul_inv_iff₀ (pow_pos hσ e)).mpr ?_
          by_cases hαS : α ∈ S
          · have hlt : μ α < e := lt_of_le_of_lt (hα0max α hαS) hed
            have hz : slice (term α) e = 0 := by
              dsimp only [term]; rw [hsl_smul, (slice_nagata_gpow_gt hρ m hm1 u α).1 e hlt, smul_zero]
            rw [hz, norm_zero, zero_mul]; exact mul_nonneg hθ0 (pow_nonneg hσ.le d)
          · exact hterm_notS α hαS e
  exact (mul_le_mul_of_nonneg_right hbd (pow_nonneg hσ.le e)).trans_eq
    (by rw [mul_assoc, inv_mul_cancel₀ (pow_pos hσ e).ne', mul_one])

end DyadicNagata


open OMA.S_mo_479986

/-! ### Section 5: Quillen–Suslin and finite free resolutions for dyadic polydiscs -/

section DyadicQuillenSuslin

open Polynomial Matrix TensorProduct

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Build `NontriviallyNormedField K` (with definitionally identical `toNormedField`) from any
element `ϖ : K` satisfying `0 < ‖ϖ‖ < 1`. -/
private noncomputable abbrev nontrivFieldOf {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    NontriviallyNormedField K :=
  { (inferInstance : NormedField K) with
    non_trivial := ⟨ϖ⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ hϖ0).mpr hϖ1⟩ }

omit [CompleteSpace K] in
private noncomputable def tateAlgZeroEquiv {ρ : Fin 0 → ℝ} (hρ : ∀ i, 0 < ρ i) :
    K ≃ₐ[K] TateAlg K ρ hρ :=
  AlgEquiv.ofAlgHom (Algebra.ofId K (TateAlg K ρ hρ))
    { toFun := fun f => MvPowerSeries.coeff 0 f.val
      map_one' := by change MvPowerSeries.coeff 0 (1 : MvPowerSeries (Fin 0) K) = 1; simp
      map_mul' := fun f g => by
        change MvPowerSeries.coeff 0 (f.val * g.val) = _
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, 0) (fun ab _ hab => absurd (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hab) (fun h => absurd (Finset.mem_antidiagonal.mpr (add_zero 0)) h)]
      map_zero' := by change MvPowerSeries.coeff 0 (0 : MvPowerSeries (Fin 0) K) = 0; simp
      map_add' := fun f g => map_add (MvPowerSeries.coeff 0) f.val g.val
      commutes' := fun c => by
        change MvPowerSeries.coeff 0 (MvPowerSeries.C c) = c; simp }
    (AlgHom.ext fun f => TateAlg.ext (by
      ext α; rw [Subsingleton.elim α 0]
      change MvPowerSeries.coeff 0 (MvPowerSeries.C (MvPowerSeries.coeff 0 f.val)) = _
      simp))
    (AlgHom.ext fun c => by change MvPowerSeries.coeff 0 (MvPowerSeries.C c : MvPowerSeries (Fin 0) K) = c; simp)

/-- Diagonal unit `diag(u, 1, ..., 1) ∈ GL (Fin r) R` for `u : Rˣ`. -/
private def diag0GL {R : Type*} [CommRing R] {r : ℕ} (hr : 0 < r) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin r) R where
  val := Matrix.diagonal fun i => if i = ⟨0, hr⟩ then (u : R) else 1
  inv := Matrix.diagonal fun i => if i = ⟨0, hr⟩ then (↑u⁻¹ : R) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> simp

/-- Base case `n = 0`: every field satisfies `HasUnimodularProp`. -/
private lemma hasUnimodularProp_of_isField {R : Type*} [CommRing R] (hF : IsField R) :
    HasUnimodularProp R := by
  let _ : Field R := hF.toField
  intro r hr v ⟨w, hw⟩
  let i0 : Fin r := ⟨0, hr⟩
  obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, v j ≠ 0 := by
    by_contra hall; push Not at hall
    have : (0 : R) = 1 := by
      rw [← hw]; exact (Finset.sum_eq_zero fun j _ => by rw [hall j (Finset.mem_univ j), mul_zero]).symm
    exact zero_ne_one this
  by_cases hj0 : j = i0
  · subst hj0
    let M := diag0GL hr (Units.mk0 (v i0) hj)⁻¹
    have h0 : ((M : Matrix (Fin r) (Fin r) R) *ᵥ v) i0 = 1 := by
      change (Matrix.diagonal (fun i => if i = i0 then (v i0)⁻¹ else 1) *ᵥ v) i0 = 1
      rw [Matrix.mulVec_diagonal, if_pos rfl, inv_mul_cancel₀ hj]
    exact glEquiv_trans ⟨M, rfl⟩ (glEquiv_stdE0_of_eq_one hr _ h0)
  · let M := transvGL i0 j (Ne.symm hj0) ((1 - v i0) * (v j)⁻¹)
    have h0 : ((M : Matrix (Fin r) (Fin r) R) *ᵥ v) i0 = 1 := by
      rw [transvGL_mulVec, Function.update_self, mul_assoc, inv_mul_cancel₀ hj, mul_one,
        add_sub_cancel]
    exact glEquiv_trans ⟨M, rfl⟩ (glEquiv_stdE0_of_eq_one hr _ h0)

/-- Coefficient ring embedding `coeffHom hρ : TateAlg K (Fin.init ρ) _ →+* TateAlg K ρ hρ`. -/
private noncomputable def coeffHom {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) :
    TateAlg K (Fin.init ρ) (initPos hρ) →+* TateAlg K ρ hρ :=
  (embedPoly hρ).comp Polynomial.C

omit [CompleteSpace K] in
private lemma slice_coeffHom_mul {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (b : TateAlg K (Fin.init ρ) (initPos hρ)) (f : TateAlg K ρ hρ) (e : ℕ) :
    slice (coeffHom hρ b * f) e = b * slice f e := by
  rw [slice_mul, Finset.sum_eq_single 0
    (fun i _ hi => by
      rw [coeffHom, RingHom.comp_apply, slice_embedPoly, Polynomial.coeff_C, if_neg hi, zero_mul])
    (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ e)) h),
    Nat.sub_zero, coeffHom, RingHom.comp_apply, slice_embedPoly, Polynomial.coeff_C_zero]

omit [CompleteSpace K] in
private lemma norm_coeffHom {k : ℕ} {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (b : TateAlg K (Fin.init ρ) (initPos hρ)) : ‖coeffHom hρ b‖ = ‖b‖ := by
  apply le_antisymm
  · refine norm_le_of_slice (norm_nonneg b) fun e => ?_
    rw [coeffHom, RingHom.comp_apply, slice_embedPoly, Polynomial.coeff_C]
    split_ifs with h
    · subst h; rw [pow_zero, mul_one]
    · rw [norm_zero, zero_mul]; exact norm_nonneg b
  · simpa [coeffHom, slice_embedPoly] using norm_slice_mul_le (coeffHom hρ b) 0

/-- Combine `exists_nagata_distinguished` and `weierstrass_prep`: for any nonzero `f ∈ A`, there
exist an isometric `K`-algebra automorphism `T` of `A`, a unit `u : Aˣ`, `d : ℕ`, and a monic
`P ∈ B[X]` of degree `d` such that `IsDistinguished hρ (embedPoly hρ P) d` and
`embedPoly hρ P = u * T f`. -/
private lemma exists_monic_aut {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    {f : TateAlg K ρ hρ} (hf : f ≠ 0) :
    ∃ (T : TateAlg K ρ hρ ≃ₐ[K] TateAlg K ρ hρ) (u : (TateAlg K ρ hρ)ˣ) (d : ℕ)
      (P : (TateAlg K (Fin.init ρ) (initPos hρ))[X]),
      (∀ g, ‖T g‖ = ‖g‖) ∧ P.Monic ∧ P.natDegree = d ∧
      IsDistinguished hρ (embedPoly hρ P) d ∧
      embedPoly hρ P = (u : TateAlg K ρ hρ) * T f := by
  obtain ⟨T, c, d, hTiso, hc_ne, hdist⟩ := exists_nagata_distinguished hϖ0 hρ hdyad hf
  obtain ⟨v, P, hPmon, hPdeg, hPdist, hfvP⟩ := weierstrass_prep_full hdist
  let uc : (TateAlg K ρ hρ)ˣ := Units.map (algebraMap K (TateAlg K ρ hρ)).toMonoidHom (Units.mk0 c hc_ne)
  refine ⟨T, v⁻¹ * uc, d, P, hTiso, hPmon, hPdeg, hPdist, ?_⟩
  have h1 : (uc : TateAlg K ρ hρ) * T f = c • T f := (Algebra.smul_def c (T f)).symm
  rw [Units.val_mul, mul_assoc, h1, hfvP, ← mul_assoc, Units.inv_mul, one_mul]

/-- Inductive step 1: `HasUnimodularProp` for `(ϖ, M)`-dyadic `TateAlg K ρ hρ`. -/
private lemma dyadic_unimod_step {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    (ih : HasUnimodularProp (TateAlg K (Fin.init ρ) (initPos hρ))) :
    HasUnimodularProp (TateAlg K ρ hρ) := by
  let A := TateAlg K ρ hρ
  let B := TateAlg K (Fin.init ρ) (initPos hρ)
  intro r hr v hv
  let i0 : Fin r := ⟨0, hr⟩
  -- Step 1: Ensure entry `0` is nonzero
  have hex_ne : ∃ j : Fin r, v j ≠ 0 := by
    rcases hv with ⟨w, hw⟩
    by_contra hall; push Not at hall
    have : (0 : A) = 1 := by
      rw [← hw]; exact (Finset.sum_eq_zero fun j _ => by rw [hall j, mul_zero]).symm
    exact zero_ne_one this
  obtain ⟨v1, hgv1, hv1_ne⟩ : ∃ v1 : Fin r → A, GLEquiv v v1 ∧ v1 i0 ≠ 0 := by
    by_cases h0 : v i0 ≠ 0
    · exact ⟨v, glEquiv_refl v, h0⟩
    · push Not at h0
      rcases hex_ne with ⟨j, hj⟩
      have hji : i0 ≠ j := fun h => hj (h ▸ h0)
      refine ⟨Function.update v i0 (v i0 + 1 * v j),
        ⟨transvGL i0 j hji 1, transvGL_mulVec _ _ _ _ _⟩, ?_⟩
      rwa [Function.update_self, h0, zero_add, one_mul]
  -- Step 2: Apply Nagata automorphism + Weierstrass preparation to make entry `0` = `embedPoly P₀`
  obtain ⟨T, u, d, P₀, _, hP₀_mon, hP₀_deg, hP₀_dist, hP₀_eq⟩ :=
    exists_monic_aut hϖ0 hρ hdyad hv1_ne
  obtain ⟨hdiv, huniq⟩ := weierstrass_div hP₀_dist
  let v2 : Fin r → A := fun i => if i = i0 then embedPoly hρ P₀ else T (v1 i)
  have hgv2 : GLEquiv (fun i => T (v1 i)) v2 := by
    refine ⟨diag0GL hr u, ?_⟩
    ext i; simp only [diag0GL, Matrix.mulVec_diagonal, v2]
    split_ifs with hi
    · subst hi; exact hP₀_eq.symm
    · exact one_mul _
  have hv2_unim : IsUnimodular v2 := by
    have hTv1 : IsUnimodular (fun i => T (v1 i)) := by
      rcases isUnimodular_of_glEquiv hv hgv1 with ⟨w, hw⟩
      refine ⟨fun i => T (w i), ?_⟩
      simpa [map_sum, map_mul] using congrArg T hw
    exact isUnimodular_of_glEquiv hTv1 hgv2
  -- Step 3: Weierstrass-divide `v2 i` (`i ≠ i0`) by `embedPoly P₀` to reduce into `B[X]`!
  choose qf rf hqrf _ _ _ using fun i : Fin r => hdiv (v2 i)
  let P : Fin r → B[X] := fun i => if i = i0 then P₀ else rf i
  let v3 : Fin r → A := fun i => embedPoly hρ (P i)
  have hgv23 : GLEquiv v2 v3 := by
    suffices ∀ (s : Finset (Fin r)) (w : Fin r → A),
        w i0 = embedPoly hρ P₀ →
        (∀ i, i ∉ s → i ≠ i0 → w i = v3 i) →
        (∀ i ∈ s, i ≠ i0 → w i = v2 i) →
        GLEquiv w v3 from
      this (Finset.univ.erase i0) v2 (if_pos rfl)
        (fun i hi h0 => absurd (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩) hi)
        (fun _ _ _ => rfl)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw0 hdone _
      have heq : w = v3 := funext fun i => by
        by_cases hi : i = i0
        · subst hi; simp [hw0, v3, P]
        · exact hdone i (Finset.notMem_empty i) hi
      rw [heq]; exact glEquiv_refl v3
    | @insert j s hjs ihs =>
      intro w hw0 hdone htodo
      by_cases hj0 : j = i0
      · exact ihs w hw0
          (fun i hi h0 => hdone i (fun hm => (Finset.mem_insert.mp hm).elim (fun h => h0 (h.trans hj0)) hi) h0)
          (fun i hi h0 => htodo i (Finset.mem_insert_of_mem hi) h0)
      · let w' := Function.update w j (w j + (-qf j) * w i0)
        have hstep : GLEquiv w w' := ⟨transvGL j i0 hj0 (-qf j), transvGL_mulVec _ _ _ _ _⟩
        refine glEquiv_trans hstep (ihs w' (by dsimp only [w']; rw [Function.update_of_ne (Ne.symm hj0), hw0]) ?_ ?_)
        · intro i hi h0
          by_cases hij : i = j
          · subst hij
            dsimp only [w']; rw [Function.update_self, htodo i (Finset.mem_insert_self i s) h0, hw0]
            simp only [v3, P, if_neg h0]
            linear_combination hqrf i
          · dsimp only [w']; rw [Function.update_of_ne hij]
            exact hdone i (fun hm => (Finset.mem_insert.mp hm).elim hij hi) h0
        · intro i hi h0
          dsimp only [w']; rw [Function.update_of_ne (fun h : i = j => hjs (h ▸ hi))]
          exact htodo i (Finset.mem_insert_of_mem hi) h0
  -- Step 4: Verify `P` is unimodular in `B[X]` by Weierstrass uniqueness!
  have hP_unim : IsUnimodular P := by
    rcases isUnimodular_of_glEquiv hv2_unim hgv23 with ⟨y, hy⟩
    choose hyq hyr hyqr _ _ _ using fun i : Fin r => hdiv (y i)
    let S : B[X] := 1 - ∑ i : Fin r, hyr i * P i
    have hSeq : (∑ i : Fin r, hyq i * embedPoly hρ (P i)) * embedPoly hρ P₀ = embedPoly hρ S := by
      have h1 : embedPoly hρ S = 1 - ∑ i : Fin r, embedPoly hρ (hyr i) * embedPoly hρ (P i) := by
        simp [S, map_sub, map_sum, map_mul]
      rw [h1, ← hy, Finset.sum_mul]
      have h2 : (∑ i : Fin r, y i * v3 i) =
          ∑ i : Fin r, (hyq i * embedPoly hρ P₀ + embedPoly hρ (hyr i)) * embedPoly hρ (P i) :=
        Finset.sum_congr rfl fun i _ => by rw [hyqr i]
      rw [h2]; simp only [add_mul, Finset.sum_add_distrib]
      have h3 : (∑ i : Fin r, hyq i * embedPoly hρ P₀ * embedPoly hρ (P i)) =
          ∑ i : Fin r, hyq i * embedPoly hρ (P i) * embedPoly hρ P₀ :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h3]; abel
    have hSdiv : S = (S /ₘ P₀) * P₀ + S %ₘ P₀ := by
      have hm := Polynomial.modByMonic_add_div S P₀
      calc S = S %ₘ P₀ + P₀ * (S /ₘ P₀) := hm.symm
        _ = (S /ₘ P₀) * P₀ + S %ₘ P₀ := by ring
    have hrem_deg : ∀ j, d ≤ j → (-(S %ₘ P₀)).coeff j = 0 := fun j hj => by
      rw [Polynomial.coeff_neg, neg_eq_zero]
      by_cases hd0 : d = 0
      · rw [Polynomial.eq_one_of_monic_natDegree_zero hP₀_mon (hP₀_deg.trans hd0),
          Polynomial.modByMonic_one, Polynomial.coeff_zero]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ?_ hj)
        rw [← hP₀_deg]
        exact Polynomial.natDegree_modByMonic_lt S hP₀_mon
          (fun h1 => hd0 (by rw [← hP₀_deg, h1, Polynomial.natDegree_one]))
    have hzero : (∑ i : Fin r, hyq i * embedPoly hρ (P i) - embedPoly hρ (S /ₘ P₀)) *
        embedPoly hρ P₀ + embedPoly hρ (-(S %ₘ P₀)) = 0 := by
      rw [sub_mul, hSeq, map_neg, show embedPoly hρ S =
        embedPoly hρ (S /ₘ P₀) * embedPoly hρ P₀ + embedPoly hρ (S %ₘ P₀) by
          conv_lhs => rw [hSdiv]; rw [map_add, map_mul]]
      ring
    have hSmod0 : S %ₘ P₀ = 0 := neg_eq_zero.mp (huniq _ _ hrem_deg hzero).2
    refine ⟨fun i => if i = i0 then hyr i + S /ₘ P₀ else hyr i, ?_⟩
    have hsplit : (∑ i : Fin r, (if i = i0 then hyr i + S /ₘ P₀ else hyr i) * P i) =
        (∑ i : Fin r, hyr i * P i) + (S /ₘ P₀) * P₀ := by
      have : (S /ₘ P₀) * P₀ = ∑ i : Fin r, if i = i0 then (S /ₘ P₀) * P i else 0 := by
        simp [P]
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit]
    have hS1 : (S /ₘ P₀) * P₀ = 1 - ∑ i : Fin r, hyr i * P i := by
      rw [hSmod0, add_zero] at hSdiv; exact hSdiv.symm
    rw [hS1]; ring
  -- Step 5: Apply Suslin's monic theorem in `B[X]` + IH in `B`, then map back to `A` via `T⁻¹`!
  have hP0_mon' : (P i0).Monic := by simp only [P, if_pos rfl]; exact hP₀_mon
  obtain ⟨G₁, hG₁⟩ := suslin_monic hr P hP_unim hP0_mon'
  have hP0_unim : IsUnimodular (fun i => (P i).eval 0) := by
    rcases hP_unim with ⟨z, hz⟩
    refine ⟨fun i => (z i).eval 0, ?_⟩
    have := congrArg (Polynomial.eval 0) hz
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_mul] using this
  obtain ⟨G₂, hG₂⟩ := ih hr _ hP0_unim
  have hgv3 : GLEquiv v3 (stdE0 A hr) := by
    let Gtot : Matrix.GeneralLinearGroup (Fin r) B[X] :=
      glMap (S := B[X]) (Polynomial.C : B →+* B[X]) G₂ * G₁
    refine ⟨glMap (S := A) (embedPoly hρ) Gtot, ?_⟩
    have hBX : (Gtot : Matrix (Fin r) (Fin r) B[X]) *ᵥ P = stdE0 B[X] hr := by
      change ((glMap (Polynomial.C : B →+* B[X]) G₂).val * G₁.val) *ᵥ P = _
      rw [← mulVec_mulVec, show G₁.val *ᵥ P = _ from hG₁]
      refine funext fun i => ?_
      have hi := congrArg Polynomial.C (congrFun hG₂ i)
      have hl : (↑(glMap (Polynomial.C : B →+* B[X]) G₂) *ᵥ fun j => C ((P j).eval 0)) i =
          C ((G₂.val *ᵥ fun j => (P j).eval 0) i) := by
        simp only [mulVec, dotProduct, map_sum, map_mul]; rfl
      have hr : C (stdE0 B hr i) = stdE0 B[X] hr i := by simp only [stdE0]; split_ifs <;> simp
      exact hl.trans (hi.trans hr)
    refine funext fun i => ?_
    have hi := congrArg (embedPoly hρ) (congrFun hBX i)
    have hl : (↑(glMap (embedPoly hρ) Gtot) *ᵥ v3) i = embedPoly hρ ((Gtot.val *ᵥ P) i) := by
      simp only [mulVec, dotProduct, map_sum, map_mul, v3]; rfl
    have hr : embedPoly hρ (stdE0 B[X] hr i) = stdE0 A hr i := by simp only [stdE0]; split_ifs <;> simp
    exact hl.trans (hi.trans hr)
  have hgTv1 : GLEquiv (fun i => T (v1 i)) (stdE0 A hr) :=
    glEquiv_trans hgv2 (glEquiv_trans hgv23 hgv3)
  rcases hgTv1 with ⟨GA, hGA⟩
  have hgv1_end : GLEquiv v1 (stdE0 A hr) := by
    refine ⟨glMap T.symm.toRingHom GA, ?_⟩
    refine funext fun i => ?_
    have hi := congrArg T.symm (congrFun hGA i)
    have hl : (↑(glMap T.symm.toRingHom GA) *ᵥ v1) i = T.symm ((GA.val *ᵥ fun j => T (v1 j)) i) := by
      simp only [mulVec, dotProduct, map_sum, map_mul, AlgEquiv.symm_apply_apply]; rfl
    have hr : T.symm (stdE0 A hr i) = stdE0 A hr i := by simp only [stdE0]; split_ifs <;> simp
    exact hl.trans (hi.trans hr)
  exact glEquiv_trans hgv1 hgv1_end

/-- Canonical `B`-linear Weierstrass quotient and remainder maps for a distinguished `pA : A` of
degree `d` (with `A` regarded as a `B`-algebra via `coeffHom hρ`). -/
private noncomputable def weierstrassRemFun {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {pA : TateAlg K ρ hρ} {d : ℕ} (hp : IsDistinguished hρ pA d)
    (g : TateAlg K ρ hρ) : (TateAlg K (Fin.init ρ) (initPos hρ))[X] :=
  Classical.choose (Classical.choose_spec ((weierstrass_div hp).1 g))

private noncomputable def weierstrassQuotFun {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {pA : TateAlg K ρ hρ} {d : ℕ} (hp : IsDistinguished hρ pA d)
    (g : TateAlg K ρ hρ) : TateAlg K ρ hρ :=
  Classical.choose ((weierstrass_div hp).1 g)

private lemma weierstrass_qr_spec {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {pA : TateAlg K ρ hρ} {d : ℕ} (hp : IsDistinguished hρ pA d) (g : TateAlg K ρ hρ) :
    g = weierstrassQuotFun hp g * pA + embedPoly hρ (weierstrassRemFun hp g) ∧
      (∀ j, d ≤ j → (weierstrassRemFun hp g).coeff j = 0) ∧
      ‖embedPoly hρ (weierstrassRemFun hp g)‖ ≤ ‖g‖ := by
  have hs := Classical.choose_spec (Classical.choose_spec ((weierstrass_div hp).1 g))
  exact ⟨hs.1, hs.2.1, hs.2.2.2⟩

private lemma weierstrass_qr_eq {k : ℕ} {ρ : Fin (k + 1) → ℝ} {hρ : ∀ i, 0 < ρ i}
    {pA : TateAlg K ρ hρ} {d : ℕ} (hp : IsDistinguished hρ pA d)
    {g q : TateAlg K ρ hρ} {r : (TateAlg K (Fin.init ρ) (initPos hρ))[X]}
    (hdeg : ∀ j, d ≤ j → r.coeff j = 0) (heq : g = q * pA + embedPoly hρ r) :
    weierstrassQuotFun hp g = q ∧ weierstrassRemFun hp g = r := by
  obtain ⟨heq0, hdeg0, _⟩ := weierstrass_qr_spec hp g
  have hdiff : (weierstrassQuotFun hp g - q) * pA +
      embedPoly hρ (weierstrassRemFun hp g - r) = 0 := by
    rw [sub_mul, map_sub]; linear_combination heq0.symm + heq
  have hsub := (weierstrass_div hp).2 _ _
    (fun j hj => by rw [Polynomial.coeff_sub, hdeg0 j hj, hdeg j hj, sub_self]) hdiff
  exact ⟨sub_eq_zero.mp hsub.1, sub_eq_zero.mp hsub.2⟩

/-- Inductive step 2: `IsNoetherianRing` for `(ϖ, M)`-dyadic `TateAlg K ρ hρ`. -/
private lemma dyadic_noetherian_step {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    (ih : IsNoetherianRing (TateAlg K (Fin.init ρ) (initPos hρ))) :
    IsNoetherianRing (TateAlg K ρ hρ) := by
  classical
  have _ : IsNoetherianRing (TateAlg K (Fin.init ρ) (initPos hρ)) := ih
  let A := TateAlg K ρ hρ
  let B := TateAlg K (Fin.init ρ) (initPos hρ)
  refine (isNoetherianRing_iff_ideal_fg (TateAlg K ρ hρ)).mpr fun I => ?_
  by_cases hI : I = ⊥
  · rw [hI]; exact ⟨∅, by simp⟩
  · obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
    obtain ⟨T, u, d, P, _, _, _, hPdist, hPeq⟩ := exists_monic_aut hϖ0 hρ hdyad hf0
    let pA : A := embedPoly hρ P
    let I' : Ideal A := I.map T.toRingHom
    have hpA_mem : pA ∈ I' := by
      change embedPoly hρ P ∈ I'; rw [hPeq]; exact I'.mul_mem_left _ (Ideal.mem_map_of_mem T.toRingHom hfI)
    let N : Submodule B (Fin d → B) :=
      { carrier := {w | ∃ g ∈ I', ∀ j : Fin d, (weierstrassRemFun hPdist g).coeff j.1 = w j}
        zero_mem' := ⟨0, I'.zero_mem, fun j => by
          have hr := (weierstrass_qr_eq hPdist (g := 0) (q := 0) (r := 0) (fun _ _ => Polynomial.coeff_zero _) (by simp)).2
          rw [hr, Polynomial.coeff_zero]; rfl⟩
        add_mem' := by
          rintro w₁ w₂ ⟨g₁, hg₁, hw₁⟩ ⟨g₂, hg₂, hw₂⟩
          refine ⟨g₁ + g₂, I'.add_mem hg₁ hg₂, fun j => ?_⟩
          obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist g₁
          obtain ⟨h2, hd2, _⟩ := weierstrass_qr_spec hPdist g₂
          have hr := (weierstrass_qr_eq hPdist
            (q := weierstrassQuotFun hPdist g₁ + weierstrassQuotFun hPdist g₂)
            (r := weierstrassRemFun hPdist g₁ + weierstrassRemFun hPdist g₂)
            (fun l hl => by rw [Polynomial.coeff_add, hd1 l hl, hd2 l hl, add_zero])
            (by
              have heq : g₁ + g₂ =
                  (weierstrassQuotFun hPdist g₁ + weierstrassQuotFun hPdist g₂) * pA +
                  embedPoly hρ (weierstrassRemFun hPdist g₁ + weierstrassRemFun hPdist g₂) := by
                dsimp only [pA]; rw [add_mul, map_add]; linear_combination h1 + h2
              exact heq)).2
          rw [hr, Polynomial.coeff_add, hw₁ j, hw₂ j]; rfl
        smul_mem' := by
          rintro b w ⟨g, hg, hw⟩
          refine ⟨coeffHom hρ b * g, I'.mul_mem_left _ hg, fun j => ?_⟩
          obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist g
          have hr := (weierstrass_qr_eq hPdist
            (q := coeffHom hρ b * weierstrassQuotFun hPdist g)
            (r := C b * weierstrassRemFun hPdist g)
            (fun l hl => by rw [Polynomial.coeff_C_mul, hd1 l hl, mul_zero])
            (by have heq : coeffHom hρ b * g = coeffHom hρ b * weierstrassQuotFun hPdist g * pA + embedPoly hρ (C b * weierstrassRemFun hPdist g) := by rw [map_mul, show embedPoly hρ (C b) = coeffHom hρ b from rfl]; conv_lhs => rw [h1]; ring
                exact heq)).2
          rw [hr, Polynomial.coeff_C_mul, hw j]; rfl }
    have hNfg : N.FG := IsNoetherian.noetherian N
    rcases hNfg with ⟨s, hs⟩
    have hmemN : ∀ w : s, ∃ g ∈ I', ∀ j : Fin d, (weierstrassRemFun hPdist g).coeff j.1 = w.1 j :=
      fun w => by have hwN : w.1 ∈ N := hs ▸ Submodule.subset_span w.2; exact hwN
    choose liftG hlift_mem hlift_eq using hmemN
    let gen' : Finset A := insert pA (s.attach.image liftG)
    have hI'_eq : I' = Ideal.span (gen' : Set A) := by
      apply le_antisymm
      · intro g hg
        let wg : Fin d → B := fun j => (weierstrassRemFun hPdist g).coeff j.1
        have hwg : wg ∈ Submodule.span B (s : Set (Fin d → B)) := by
          rw [hs]; exact ⟨g, hg, fun _ => rfl⟩
        rw [Submodule.mem_span_finset] at hwg
        rcases hwg with ⟨c, hc_supp, hc_eq⟩
        let gsum : A := ∑ w ∈ s.attach, coeffHom hρ (c w.1) * liftG w
        have hgsum_span : gsum ∈ Ideal.span (gen' : Set A) :=
          Submodule.sum_mem _ fun w _ => Ideal.mul_mem_left _ _
            (Ideal.subset_span (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem liftG (Finset.mem_attach s w))))
        have hgsum_I' : gsum ∈ I' :=
          Submodule.sum_mem _ fun w _ => I'.mul_mem_left _ (hlift_mem w)
        -- `weierstrassRemFun hPdist g = ∑ w ∈ s.attach, C (c w.1) * weierstrassRemFun (liftG w)`
        have hrem_eq : weierstrassRemFun hPdist g =
            ∑ w ∈ s.attach, C (c w.1) * weierstrassRemFun hPdist (liftG w) := by
          ext l
          rw [Polynomial.finsetSum_coeff]
          by_cases hld : l < d
          · have hjl := congrFun hc_eq ⟨l, hld⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wg] at hjl
            rw [← hjl, ← Finset.sum_attach s (fun x => c x * x ⟨l, hld⟩)]
            exact Finset.sum_congr rfl fun w _ => by
              rw [Polynomial.coeff_C_mul, hlift_eq w ⟨l, hld⟩]
          · rw [(weierstrass_qr_spec hPdist g).2.1 l (by omega)]
            exact (Finset.sum_eq_zero fun w _ => by
              rw [Polynomial.coeff_C_mul,
                (weierstrass_qr_spec hPdist (liftG w)).2.1 l (by omega), mul_zero]).symm
        have hdiff_div : g - gsum =
            (weierstrassQuotFun hPdist g -
              ∑ w ∈ s.attach, coeffHom hρ (c w.1) * weierstrassQuotFun hPdist (liftG w)) * pA := by
          have hg1 := (weierstrass_qr_spec hPdist g).1
          have hg2 : gsum =
              (∑ w ∈ s.attach, coeffHom hρ (c w.1) * weierstrassQuotFun hPdist (liftG w)) * pA +
              embedPoly hρ (∑ w ∈ s.attach, C (c w.1) * weierstrassRemFun hPdist (liftG w)) := by
            rw [Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            conv_lhs => rw [(weierstrass_qr_spec hPdist (liftG w)).1]
            rw [map_mul, show embedPoly hρ (C (c w.1)) = coeffHom hρ (c w.1) from rfl]; ring
          rw [← hrem_eq] at hg2; rw [sub_mul]; linear_combination hg1 - hg2
        have hdiff_span : g - gsum ∈ Ideal.span (gen' : Set A) := by
          rw [hdiff_div]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_insert_self pA _))
        simpa using Ideal.add_mem _ hdiff_span hgsum_span
      · rw [Ideal.span_le]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpA_mem
        · rcases Finset.mem_image.mp hx' with ⟨w, _, rfl⟩
          exact hlift_mem w
    refine ⟨gen'.image T.symm, (le_antisymm ?_ ?_).symm⟩
    · intro x hx
      have hTx : T x ∈ Ideal.span (gen' : Set A) := hI'_eq ▸ Ideal.mem_map_of_mem T.toRingHom hx
      have hx' : T.symm (T x) ∈ (Ideal.span (gen' : Set A)).map T.symm.toRingHom :=
        Ideal.mem_map_of_mem T.symm.toRingHom hTx
      have hts : T.symm.toRingHom (T x) = x := T.symm_apply_apply x
      rw [Ideal.map_span] at hx'
      have himg : (T.symm.toRingHom : A → A) '' (gen' : Set A) =
          ((gen'.image (T.symm : A → A) : Finset A) : Set A) := by
        rw [Finset.coe_image]; rfl
      rwa [himg, show T.symm (T x) = x from hts] at hx'
    · rw [Ideal.span_le, Finset.coe_image]
      rintro _ ⟨y, hy, rfl⟩
      have hyI' : y ∈ I' := hI'_eq.symm ▸ Ideal.subset_span hy
      have : T.symm y ∈ I'.map T.symm.toRingHom := Ideal.mem_map_of_mem T.symm.toRingHom hyI'
      rw [Ideal.map_map] at this
      have hid : T.symm.toRingHom.comp T.toRingHom = RingHom.id A :=
        RingHom.ext T.symm_apply_apply
      rwa [hid, Ideal.map_id] at this

/-- Inductive step 3: Every `A`-submodule of `Fin q → A` is closed in the Banach topology. -/
private lemma dyadic_closed_step {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    (hnoeth : IsNoetherianRing (TateAlg K ρ hρ))
    (ih : ∀ (q : ℕ) (N : Submodule (TateAlg K (Fin.init ρ) (initPos hρ))
      (Fin q → TateAlg K (Fin.init ρ) (initPos hρ))), IsClosed (N : Set (Fin q → TateAlg K (Fin.init ρ) (initPos hρ)))) :
    ∀ (q : ℕ) (N : Submodule (TateAlg K ρ hρ) (Fin q → TateAlg K ρ hρ)),
      IsClosed (N : Set (Fin q → TateAlg K ρ hρ)) := by
  let A := TateAlg K ρ hρ
  let B := TateAlg K (Fin.init ρ) (initPos hρ)
  have _ : IsNoetherianRing A := hnoeth
  -- Step 3a: Every ideal `I : Ideal A` is closed
  have hideal : ∀ I : Ideal A, IsClosed (I : Set A) := fun I => by
    by_cases hI : I = ⊥
    · rw [hI]; exact isClosed_singleton
    · obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨T, _, d, P, hTiso, _, _, hPdist, hPeq⟩ := exists_monic_aut hϖ0 hρ hdyad hf0
      let pA : A := embedPoly hρ P
      let I' : Ideal A := I.map T.toRingHom
      have hpA_mem : pA ∈ I' := by
        change embedPoly hρ P ∈ I'; rw [hPeq]; exact I'.mul_mem_left _ (Ideal.mem_map_of_mem T.toRingHom hfI)
      let rem : A → (Fin d → B) := fun g j => (weierstrassRemFun hPdist g).coeff j.1
      have hrem_sub : ∀ g₁ g₂, rem (g₁ - g₂) = rem g₁ - rem g₂ := fun g₁ g₂ => by
        obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist g₁
        obtain ⟨h2, hd2, _⟩ := weierstrass_qr_spec hPdist g₂
        have hr := (weierstrass_qr_eq hPdist
          (q := weierstrassQuotFun hPdist g₁ - weierstrassQuotFun hPdist g₂)
          (r := weierstrassRemFun hPdist g₁ - weierstrassRemFun hPdist g₂)
          (fun l hl => by rw [Polynomial.coeff_sub, hd1 l hl, hd2 l hl, sub_self])
          (by
            have heq : g₁ - g₂ =
                (weierstrassQuotFun hPdist g₁ - weierstrassQuotFun hPdist g₂) * pA +
                embedPoly hρ (weierstrassRemFun hPdist g₁ - weierstrassRemFun hPdist g₂) := by
              rw [sub_mul, map_sub]; linear_combination h1 - h2
            exact heq)).2
        exact funext fun j => by dsimp only [rem, Pi.sub_apply]; rw [hr, Polynomial.coeff_sub]
      have hrem_cont : Continuous rem := continuous_pi fun j =>
        continuous_iff_continuousAt.mpr fun g₁ => Metric.continuousAt_iff.mpr fun ε hε =>
          ⟨ε * ρ (Fin.last k) ^ j.1, mul_pos hε (pow_pos (hρ (Fin.last k)) j.1), fun g₂ hg₂ => by
            rw [dist_eq_norm, show rem g₂ j - rem g₁ j = rem (g₂ - g₁) j from
              (congrFun (hrem_sub g₂ g₁) j).symm]
            have hle : ‖rem (g₂ - g₁) j‖ * ρ (Fin.last k) ^ j.1 ≤ ‖g₂ - g₁‖ := by
              have h1 := norm_slice_mul_le (embedPoly hρ (weierstrassRemFun hPdist (g₂ - g₁))) j.1
              rw [slice_embedPoly] at h1
              exact h1.trans (weierstrass_qr_spec hPdist (g₂ - g₁)).2.2
            exact lt_of_mul_lt_mul_right (hle.trans_lt (by rwa [dist_eq_norm] at hg₂))
              (pow_nonneg (hρ (Fin.last k)).le j.1)⟩
      let N : Submodule B (Fin d → B) :=
        { carrier := rem '' (I' : Set A)
          zero_mem' := ⟨0, I'.zero_mem, funext fun j => by
            have hr := (weierstrass_qr_eq hPdist (g := 0) (q := 0) (r := 0) (fun _ _ => Polynomial.coeff_zero _) (by simp)).2
            dsimp only [rem, Pi.zero_apply]; rw [hr, Polynomial.coeff_zero]⟩
          add_mem' := by
            rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
            refine ⟨g₁ + g₂, I'.add_mem hg₁ hg₂, funext fun j => ?_⟩
            have := congrFun (hrem_sub (g₁ + g₂) g₂) j
            simp only [add_sub_cancel_right, Pi.sub_apply] at this
            exact eq_add_of_sub_eq this.symm
          smul_mem' := by
            rintro b _ ⟨g, hg, rfl⟩
            refine ⟨coeffHom hρ b * g, I'.mul_mem_left _ hg, funext fun j => ?_⟩
            obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist g
            have hr := (weierstrass_qr_eq hPdist
              (q := coeffHom hρ b * weierstrassQuotFun hPdist g)
              (r := C b * weierstrassRemFun hPdist g)
              (fun l hl => by rw [Polynomial.coeff_C_mul, hd1 l hl, mul_zero])
              (by have heq : coeffHom hρ b * g = coeffHom hρ b * weierstrassQuotFun hPdist g * pA + embedPoly hρ (C b * weierstrassRemFun hPdist g) := by rw [map_mul, show embedPoly hρ (C b) = coeffHom hρ b from rfl]; conv_lhs => rw [h1]; ring
                  exact heq)).2
            dsimp only [rem, Pi.smul_apply, smul_eq_mul]; rw [hr, Polynomial.coeff_C_mul] }
      have hpre : (I' : Set A) = rem ⁻¹' (N : Set (Fin d → B)) := by
        ext g; constructor
        · intro hg; exact ⟨g, hg, rfl⟩
        · rintro ⟨g', hg', heq⟩
          have hr0 : weierstrassRemFun hPdist (g - g') = 0 := by
            ext l
            by_cases hld : l < d
            · have := congrFun (hrem_sub g g') ⟨l, hld⟩
              change (weierstrassRemFun hPdist (g - g')).coeff l =
                rem g ⟨l, hld⟩ - rem g' ⟨l, hld⟩ at this
              rw [this, heq, sub_self, Polynomial.coeff_zero]
            · rw [(weierstrass_qr_spec hPdist (g - g')).2.1 l (by omega), Polynomial.coeff_zero]
          have hgg' := (weierstrass_qr_spec hPdist (g - g')).1
          rw [hr0, map_zero, add_zero] at hgg'
          have hsub_mem : g - g' ∈ I' := hgg' ▸ I'.mul_mem_left _ hpA_mem
          simpa using I'.add_mem hsub_mem hg'
      have hI'_closed : IsClosed (I' : Set A) := hpre ▸ (ih d N).preimage hrem_cont
      have hT_cont : Continuous T := continuous_iff_continuousAt.mpr fun x =>
        Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun y hy => by
          rwa [dist_eq_norm, ← map_sub, hTiso, ← dist_eq_norm]⟩
      have hI_pre : (I : Set A) = T ⁻¹' (I' : Set A) := by
        ext x; constructor
        · exact fun hx => Ideal.mem_map_of_mem T.toRingHom hx
        · intro hTx
          have : T.symm (T x) ∈ I'.map T.symm.toRingHom :=
            Ideal.mem_map_of_mem T.symm.toRingHom hTx
          rw [AlgEquiv.symm_apply_apply, Ideal.map_map,
            show T.symm.toRingHom.comp T.toRingHom = RingHom.id A from
              RingHom.ext T.symm_apply_apply, Ideal.map_id] at this
          exact this
      exact hI_pre ▸ hI'_closed.preimage hT_cont
  -- Step 3b: Induction on `q` using Banach's Open Mapping Theorem on ideals of `A`!
  intro q
  induction q with
  | zero =>
    intro N
    have h0 : (N : Set (Fin 0 → A)) = {(0 : Fin 0 → A)} :=
      Set.ext fun x => ⟨fun _ => Subsingleton.elim x 0, fun hx => hx.symm ▸ N.zero_mem⟩
    rw [h0]; exact isClosed_singleton
  | succ q ihq =>
    intro N
    let π : (Fin (q + 1) → A) →ₗ[A] A := LinearMap.proj (Fin.last q)
    let I : Ideal A := LinearMap.range (π.comp N.subtype)
    have hI_closed : IsClosed (I : Set A) := hideal I
    have hIfg : I.FG := IsNoetherian.noetherian I
    classical
    rcases hIfg with ⟨s, hs⟩
    let m := s.card
    let es : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hmemI : ∀ l : Fin m, (es l : A) ∈ I := fun l => by
      rw [← hs]; exact Ideal.subset_span (es l).2
    choose g hg_last using fun l : Fin m => hmemI l
    -- Apply Banach Open Mapping Theorem over `ntK := nontrivFieldOf hϖ0 hϖ1`!
    have hopen : ∃ C : ℝ, 0 < C ∧ ∀ y : A, y ∈ I →
        ∃ c : Fin m → A, (∑ l : Fin m, c l * (g l).1 (Fin.last q)) = y ∧
          ∀ l : Fin m, ‖c l‖ ≤ C * ‖y‖ := by
      let _ : NontriviallyNormedField K := nontrivFieldOf hϖ0 hϖ1
      let IK : Submodule K A := I.restrictScalars K
      have hIK_closed : IsClosed (IK : Set A) := hI_closed
      have _ : CompleteSpace IK := hIK_closed.isComplete.completeSpace_coe
      let Φlin : (Fin m → A) →ₗ[K] IK :=
        { toFun := fun c => ⟨∑ l : Fin m, c l * (g l).1 (Fin.last q),
            Submodule.sum_mem I fun l _ => I.mul_mem_left (c l) ⟨g l, rfl⟩⟩
          map_add' := fun c₁ c₂ => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
          map_smul' := fun r c => Subtype.ext (by simp [Finset.smul_sum]) }
      let Mbound : ℝ := ∑ l : Fin m, ‖(g l).1 (Fin.last q)‖
      let Φ : (Fin m → A) →L[K] IK := Φlin.mkContinuous Mbound fun c => by
        change ‖∑ l : Fin m, c l * (g l).1 (Fin.last q)‖ ≤ Mbound * ‖c‖
        calc ‖∑ l : Fin m, c l * (g l).1 (Fin.last q)‖
            ≤ ∑ l : Fin m, ‖c l * (g l).1 (Fin.last q)‖ := norm_sum_le _ _
          _ ≤ ∑ l : Fin m, ‖c‖ * ‖(g l).1 (Fin.last q)‖ := Finset.sum_le_sum fun l _ =>
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm c l) (norm_nonneg _))
          _ = Mbound * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
      have hΦ_surj : Function.Surjective Φ := fun ⟨y, hy⟩ => by
        have hy' : y ∈ Ideal.span (s : Set A) := by rwa [hs]
        rw [Submodule.mem_span_finset] at hy'
        rcases hy' with ⟨c, _, rfl⟩
        refine ⟨fun l => c (es l).1, Subtype.ext ?_⟩
        change (∑ l : Fin m, c (es l).1 * (g l).1 (Fin.last q)) = ∑ x ∈ s, c x * x
        simp_rw [show ∀ l, (g l).1 (Fin.last q) = (es l).1 from hg_last]
        rw [← Finset.sum_attach s (fun x => c x * x)]
        exact Equiv.sum_comp es (fun x : s => c x.1 * x.1)
      obtain ⟨C, hCpos, hClift⟩ := Φ.exists_preimage_norm_le hΦ_surj
      exact ⟨C, hCpos, fun y hy => by
        obtain ⟨c, hc, hcn⟩ := hClift ⟨y, hy⟩
        exact ⟨c, congrArg Subtype.val hc, fun l => (norm_le_pi_norm c l).trans hcn⟩⟩
    obtain ⟨C, _, hClift⟩ := hopen
    let snoc0 : (Fin q → A) →ₗ[A] (Fin (q + 1) → A) :=
      { toFun := fun w => Fin.snoc w 0
        map_add' := fun w₁ w₂ => by ext j; cases j using Fin.lastCases <;> simp [Fin.snoc]
        map_smul' := fun a w => by ext j; cases j using Fin.lastCases <;> simp [Fin.snoc] }
    let N₀ : Submodule A (Fin q → A) := N.comap snoc0
    have hN₀_closed : IsClosed (N₀ : Set (Fin q → A)) := ihq N₀
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨u, huN, hux⟩ := mem_closure_iff_seq_limit.mp hx
    have hulast : Filter.Tendsto (fun n => u n (Fin.last q)) Filter.atTop (nhds (x (Fin.last q))) :=
      (continuous_apply (Fin.last q)).tendsto x |>.comp hux
    have hxI : x (Fin.last q) ∈ I :=
      hI_closed.mem_of_tendsto hulast (Filter.Eventually.of_forall fun n => ⟨⟨u n, huN n⟩, rfl⟩)
    obtain ⟨c₀, hc₀, _⟩ := hClift (x (Fin.last q)) hxI
    have hdiffI : ∀ n, u n (Fin.last q) - x (Fin.last q) ∈ I := fun n =>
      I.sub_mem ⟨⟨u n, huN n⟩, rfl⟩ hxI
    choose δ hδ_eq hδ_norm using fun n => hClift _ (hdiffI n)
    have hδ_lim : ∀ l : Fin m, Filter.Tendsto (fun n => δ n l) Filter.atTop (nhds 0) := fun l =>
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hδ_norm n l)
        (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hulast)).const_mul C)
    let z : ℕ → Fin (q + 1) → A := fun n => u n - ∑ l : Fin m, (c₀ l + δ n l) • (g l).1
    let zlim : Fin (q + 1) → A := x - ∑ l : Fin m, c₀ l • (g l).1
    have hz_in : ∀ n, Fin.init (z n) ∈ N₀ := fun n => by
      have hzN : z n ∈ N := N.sub_mem (huN n) (Submodule.sum_mem N fun l _ => N.smul_mem _ (g l).2)
      have hzlast : z n (Fin.last q) = 0 := by
        simp only [z, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, hc₀, hδ_eq n]
        ring
      have hsnoc : snoc0 (Fin.init (z n)) = z n := by
        ext j; cases j using Fin.lastCases with
        | last => change Fin.snoc (Fin.init (z n)) (0 : A) (Fin.last q) = z n (Fin.last q); rw [Fin.snoc_last]; exact hzlast.symm
        | cast j => exact @Fin.snoc_castSucc q (fun _ => A) 0 (Fin.init (z n)) j
      change snoc0 (Fin.init (z n)) ∈ N; rwa [hsnoc]
    have hz_tend : Filter.Tendsto (fun n => Fin.init (z n)) Filter.atTop (nhds (Fin.init zlim)) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      simp only [Fin.init_def, z, zlim, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine ((continuous_apply j.castSucc).tendsto x |>.comp hux).sub ?_
      refine tendsto_finsetSum _ fun l _ => ?_
      simpa using (tendsto_const_nhds.add (hδ_lim l)).mul tendsto_const_nhds
    have hzlim_N₀ : Fin.init zlim ∈ N₀ :=
      hN₀_closed.mem_of_tendsto hz_tend (Filter.Eventually.of_forall hz_in)
    have hzlim_last : zlim (Fin.last q) = 0 := by
      simp [zlim, hc₀]
    have hsnoc_lim : snoc0 (Fin.init zlim) = zlim := by
      ext j; cases j using Fin.lastCases with
      | last => change Fin.snoc (Fin.init zlim) (0 : A) (Fin.last q) = zlim (Fin.last q); rw [Fin.snoc_last]; exact hzlim_last.symm
      | cast j => exact @Fin.snoc_castSucc q (fun _ => A) 0 (Fin.init zlim) j
    have hzlim_N : zlim ∈ N := hsnoc_lim ▸ hzlim_N₀
    have hx_eq : x = zlim + ∑ l : Fin m, c₀ l • (g l).1 := by simp [zlim]
    rw [hx_eq]
    exact N.add_mem hzlim_N (Submodule.sum_mem N fun l _ => N.smul_mem _ (g l).2)

/-- Open-mapping slicewise exactness: over `(ϖ, M)`-dyadic `A = B⟨σ⁻¹ t⟩`, base change `A ⊗_B (-)`
preserves finite free resolutions of length `n`! -/
private lemma dyadic_baseChange_ffr {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hB_noeth : IsNoetherianRing (TateAlg K (Fin.init ρ) (initPos hρ)))
    (hB_closed : ∀ (q : ℕ) (N : Submodule (TateAlg K (Fin.init ρ) (initPos hρ))
      (Fin q → TateAlg K (Fin.init ρ) (initPos hρ))), IsClosed (N : Set (Fin q → TateAlg K (Fin.init ρ) (initPos hρ)))) :
    letI : Algebra (TateAlg K (Fin.init ρ) (initPos hρ)) (TateAlg K ρ hρ) :=
      (coeffHom hρ).toAlgebra
    ∀ {m : ℕ} {P : Type u} [AddCommGroup P]
      [Module (TateAlg K (Fin.init ρ) (initPos hρ)) P],
      HasFFROfLen (TateAlg K (Fin.init ρ) (initPos hρ)) m (M := P) →
      HasFFROfLen (TateAlg K ρ hρ) m
        (M := TensorProduct (TateAlg K (Fin.init ρ) (initPos hρ)) (TateAlg K ρ hρ) P) := by
  let A := TateAlg K ρ hρ
  let B := TateAlg K (Fin.init ρ) (initPos hρ)
  let _ : Algebra B A := (coeffHom hρ).toAlgebra
  have hsmulBA : ∀ (b : B) (a : A), b • a = coeffHom hρ b * a := fun _ _ => rfl
  have _ : IsNoetherianRing B := hB_noeth
  -- Canonical `A`-linear equivalence `eFree q : (Fin q → A) ≃ₗ[A] (A ⊗[B] (Fin q → B))`
  let eFree : ∀ q : ℕ, (Fin q → A) ≃ₗ[A] (A ⊗[B] (Fin q → B)) := fun q =>
    let fwd : (Fin q → A) →ₗ[A] (A ⊗[B] (Fin q → B)) :=
      { toFun := fun v => ∑ l : Fin q, v l ⊗ₜ[B] Pi.single l (1 : B)
        map_add' := fun v₁ v₂ => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun a v => by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
    let bwd : (A ⊗[B] (Fin q → B)) →ₗ[A] (Fin q → A) :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun a =>
            { toFun := fun w l => a * coeffHom hρ (w l)
              map_add' := fun w₁ w₂ => by ext l; simp [mul_add]
              map_smul' := fun b w => by
                ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, hsmulBA]
                ring }
          map_add' := fun a₁ a₂ => LinearMap.ext fun w => funext fun l => add_mul _ _ _
          map_smul' := fun a₁ a₂ => LinearMap.ext fun w => funext fun l => mul_assoc _ _ _ }
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a w =>
          change ∑ l : Fin q, (a * coeffHom hρ (w l)) ⊗ₜ[B] Pi.single l (1 : B) = a ⊗ₜ[B] w
          have h1 : ∀ l : Fin q, (a * coeffHom hρ (w l)) ⊗ₜ[B] Pi.single l (1 : B) =
              a ⊗ₜ[B] (w l • Pi.single l (1 : B)) := fun l => by
            rw [mul_comm, ← hsmulBA, TensorProduct.smul_tmul]
          simp_rw [h1, ← TensorProduct.tmul_sum]
          congr 1; ext l; simp [Pi.single_apply]
        | add x y ihx ihy => rw [map_add, map_add, ihx, ihy])
      (LinearMap.ext fun v => funext fun l => by
        change (bwd (∑ j : Fin q, v j ⊗ₜ[B] Pi.single j (1 : B))) l = v l
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single l
          (fun j _ hjl => by
            change v j * coeffHom hρ (Pi.single (M := fun _ : Fin q => B) j (1 : B) l) = 0
            rw [Pi.single_eq_of_ne (Ne.symm hjl), map_zero, mul_zero])
          (fun h => absurd (Finset.mem_univ l) h)]
        change v l * coeffHom hρ (Pi.single (M := fun _ : Fin q => B) l (1 : B) l) = v l
        rw [Pi.single_eq_same, map_one, mul_one])
  -- Slicewise action of `extMap α : (Fin r → A) →ₗ[A] (Fin q → A)`
  let extMap : ∀ {r q : ℕ}, ((Fin r → B) →ₗ[B] (Fin q → B)) →
      ((Fin r → A) →ₗ[A] (Fin q → A)) := fun α =>
    (eFree _).symm.toLinearMap.comp ((TensorProduct.AlgebraTensorModule.lTensor A A α).comp
      (eFree _).toLinearMap)
  have hslice_extMap : ∀ {r q : ℕ} (α : (Fin r → B) →ₗ[B] (Fin q → B))
      (w : Fin r → A) (l : Fin q) (e : ℕ),
      slice (extMap α w l) e = α (fun s => slice (w s) e) l := by
    intro r q α w l e
    have hexp : extMap α w l = ∑ s : Fin r, w s * coeffHom hρ (α (Pi.single s 1) l) := by
      have h1 : (eFree r) w = ∑ s : Fin r, w s ⊗ₜ[B] Pi.single (M := fun _ => B) s (1 : B) := rfl
      change ((eFree q).symm ((TensorProduct.AlgebraTensorModule.lTensor A A α) ((eFree r) w))) l = _
      rw [h1, map_sum, map_sum, Finset.sum_apply]; rfl
    have hB : (fun s => slice (w s) e) = ∑ s : Fin r, slice (w s) e • Pi.single s (1 : B) := by
      ext s; simp [Pi.single_apply]
    have hsl_sum : ∀ (t : Finset (Fin r)) (F : Fin r → A),
        slice (∑ s ∈ t, F s) e = ∑ s ∈ t, slice (F s) e := fun t F => by
      induction t using Finset.induction_on with
      | empty => exact slice_zero e
      | @insert s t hst ih => rw [Finset.sum_insert hst, Finset.sum_insert hst, slice_add, ih]
    rw [hexp, hsl_sum]
    conv_rhs => rw [hB, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm (w s), slice_coeffHom_mul, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Core slicewise lifting lemma: if `α : B^r →ₗ B^q` and `v : A^q` has `∀ e, v_e ∈ range α`,
  -- then `v ∈ range (extMap α)`!
  have hlift_range : ∀ {r q : ℕ} (α : (Fin r → B) →ₗ[B] (Fin q → B)) (v : Fin q → A),
      (∀ e : ℕ, (fun l => slice (v l) e) ∈ LinearMap.range α) →
      v ∈ LinearMap.range (extMap α) := by
    intro r q α v hve
    let N : Submodule B (Fin q → B) := LinearMap.range α
    have hN_closed : IsClosed (N : Set (Fin q → B)) := hB_closed q N
    let _ : NontriviallyNormedField K := nontrivFieldOf hϖ0 hϖ1
    let NK : Submodule K (Fin q → B) := N.restrictScalars K
    have hNK_closed : IsClosed (NK : Set (Fin q → B)) := hN_closed
    have _ : CompleteSpace NK := hNK_closed.isComplete.completeSpace_coe
    let Φlin : (Fin r → B) →ₗ[K] NK :=
      { toFun := fun z => ⟨α z, ⟨z, rfl⟩⟩
        map_add' := fun z₁ z₂ => Subtype.ext (map_add α z₁ z₂)
        map_smul' := fun c z => Subtype.ext (by
          change α (c • z) = c • α z
          rw [← IsScalarTower.algebraMap_smul B c z, map_smul,
            IsScalarTower.algebraMap_smul]) }
    let Mbd : ℝ := ∑ s : Fin r, ‖α (Pi.single s 1)‖
    let Φ : (Fin r → B) →L[K] NK := Φlin.mkContinuous Mbd fun z => by
      change ‖α z‖ ≤ Mbd * ‖z‖
      have hz : z = ∑ s : Fin r, z s • Pi.single s (1 : B) := by ext s; simp [Pi.single_apply]
      conv_lhs => rw [hz, map_sum]
      calc ‖∑ s : Fin r, α (z s • Pi.single s 1)‖
          ≤ ∑ s : Fin r, ‖z s • α (Pi.single s 1)‖ := by
            simp_rw [← map_smul]; exact norm_sum_le _ _
        _ ≤ ∑ s : Fin r, ‖z‖ * ‖α (Pi.single s 1)‖ := Finset.sum_le_sum fun s _ =>
            (norm_smul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_le_pi_norm z s) (norm_nonneg _))
        _ = Mbd * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
    have hΦ_surj : Function.Surjective Φ := fun ⟨y, z, hz⟩ => ⟨z, Subtype.ext hz⟩
    obtain ⟨C, _, hClift⟩ := Φ.exists_preimage_norm_le hΦ_surj
    choose z hz_eq hz_norm using fun e : ℕ => hClift ⟨fun l => slice (v l) e, hve e⟩
    let σ := ρ (Fin.last k)
    have hσ : 0 < σ := hρ (Fin.last k)
    have hytend : Filter.Tendsto (fun e => ‖(fun l => slice (v l) e)‖ * σ ^ e)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hall : ∀ l : Fin q, ∃ N, ∀ e ≥ N, ‖slice (v l) e‖ * σ ^ e < ε := fun l => by
        obtain ⟨Nl, hNl⟩ := Metric.tendsto_atTop.mp (tendsto_slice (v l)) ε hε
        exact ⟨Nl, fun e he => by
          have := hNl e he
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e))] at this⟩
      choose Nl hNl using hall
      refine ⟨Finset.univ.sup Nl, fun e he => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e))]
      have hpi : ‖(fun l : Fin q => slice (v l) e)‖ ≤ ε * (σ ^ e)⁻¹ :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (inv_nonneg.mpr (pow_nonneg hσ.le e)))).mpr
          fun l => (le_mul_inv_iff₀ (pow_pos hσ e)).mpr
            (hNl l e (le_trans (Finset.le_sup (Finset.mem_univ l)) he)).le
      -- use `ε / 2` for strict inequality!
      have hall2 : True := trivial; clear hall2 hpi
      by_cases hq0 : q = 0
      · subst hq0
        have : ‖(fun l : Fin 0 => slice (v l) e)‖ = 0 :=
          le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun l => Fin.elim0 l)
            (norm_nonneg _)
        rw [this, zero_mul]; exact hε
      · have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hq0⟩⟩
        obtain ⟨l₀, _, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => ‖slice (v l) e‖) hne
        have hpi' : ‖(fun l : Fin q => slice (v l) e)‖ ≤ ‖slice (v l₀) e‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => hl₀ l (Finset.mem_univ l)
        exact (mul_le_mul_of_nonneg_right hpi' (pow_nonneg hσ.le e)).trans_lt
          (hNl l₀ e (le_trans (Finset.le_sup (Finset.mem_univ l₀)) he))
    have hztend : ∀ s : Fin r, Filter.Tendsto (fun e => ‖z e s‖ * σ ^ e) Filter.atTop (nhds 0) :=
      fun s => squeeze_zero (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg hσ.le e))
        (fun e => by
          have h1 : ‖z e s‖ ≤ C * ‖(fun l => slice (v l) e)‖ :=
            (norm_le_pi_norm (z e) s).trans (hz_norm e)
          exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hσ.le e)).trans_eq (mul_assoc _ _ _))
        (by simpa using hytend.const_mul C)
    let w : Fin r → A := fun s => assemble (fun e => z e s) (hztend s)
    refine ⟨w, funext fun l => slice_ext (hρ := hρ) fun e => ?_⟩
    rw [hslice_extMap]
    have hws : (fun s => slice (w s) e) = z e := funext fun s => slice_assemble _ _ e
    rw [hws]
    exact congrFun (congrArg Subtype.val (hz_eq e)) l
  -- `slice` as a `B`-linear map `sliceB e : A →ₗ[B] B`
  let sliceB : ℕ → (A →ₗ[B] B) := fun e =>
    { toFun := fun a => slice a e
      map_add' := fun a₁ a₂ => slice_add a₁ a₂ e
      map_smul' := fun b a => slice_coeffHom_mul hρ b a e }
  -- Now prove `HasFFROfLen B m P → HasFFROfLen A m (A ⊗[B] P)` by induction on `m`!
  intro m
  induction m with
  | zero =>
    intro P _ _ ⟨q, ⟨e⟩⟩
    exact ⟨q, ⟨(eFree q).trans (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) e)⟩⟩
  | succ m ihm =>
    intro P _ _ ⟨q, L, _, _, i, p, hi, hp, hex, hL⟩
    let lT_p : (A ⊗[B] (Fin q → B)) →ₗ[A] (A ⊗[B] P) :=
      TensorProduct.AlgebraTensorModule.lTensor A A p
    let lT_i : (A ⊗[B] L) →ₗ[A] (A ⊗[B] (Fin q → B)) :=
      TensorProduct.AlgebraTensorModule.lTensor A A i
    let pA : (Fin q → A) →ₗ[A] (A ⊗[B] P) := lT_p.comp (eFree q).toLinearMap
    let iA : (A ⊗[B] L) →ₗ[A] (Fin q → A) := (eFree q).symm.toLinearMap.comp lT_i
    have hlT_surj : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
        {g : X →ₗ[B] Y}, Function.Surjective g →
        Function.Surjective (TensorProduct.AlgebraTensorModule.lTensor A A g) :=
      fun {_ _ _ _ _ _ g} hg z => by
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | tmul a y => obtain ⟨x, rfl⟩ := hg y; exact ⟨a ⊗ₜ[B] x, rfl⟩
        | add z₁ z₂ ih₁ ih₂ =>
          obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂; exact ⟨u₁ + u₂, map_add _ _ _⟩
    have hpA_surj : Function.Surjective pA := (hlT_surj hp).comp (eFree q).surjective
    -- Present `L` via `j : B^r ↠ L` and `ker j` via `j' : B^r' ↠ ker j` (since `B` is Noetherian!)
    obtain ⟨r, L', _, _, i', j, _, hj, hex', _⟩ := hasFFROfLen_succ hL
    have hkj_fg : (LinearMap.ker j).FG := IsNoetherian.noetherian (LinearMap.ker j)
    have _ : Module.Finite B (LinearMap.ker j) := Module.Finite.iff_fg.mpr hkj_fg
    obtain ⟨r', j0, hj0⟩ := Module.Finite.exists_fin' B (LinearMap.ker j)
    let j' : (Fin r' → B) →ₗ[B] (Fin r → B) := (LinearMap.ker j).subtype.comp j0
    have hrange_j' : LinearMap.range j' = LinearMap.ker j := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hj0, Submodule.map_top,
        Submodule.range_subtype]
    let qL : (Fin r → A) →ₗ[A] (A ⊗[B] L) :=
      (TensorProduct.AlgebraTensorModule.lTensor A A j).comp (eFree r).toLinearMap
    have hqL_surj : Function.Surjective qL := (hlT_surj hj).comp (eFree r).surjective
    have hiAqL : iA.comp qL = extMap (i.comp j) :=
      LinearMap.ext fun w => funext fun l => by
      change (eFree q).symm ((lT_i ∘ₗ TensorProduct.AlgebraTensorModule.lTensor A A j)
          ((eFree r) w)) l =
        (eFree q).symm ((TensorProduct.AlgebraTensorModule.lTensor A A (i.comp j))
          ((eFree r) w)) l
      rw [← TensorProduct.AlgebraTensorModule.lTensor_comp]
    have hrange_ij : LinearMap.range (i.comp j) = LinearMap.ker p := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hj, Submodule.map_top, hex]
    -- Exactness `range iA = ker pA`:
    have hexA : LinearMap.range iA = LinearMap.ker pA := by
      apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, rfl⟩ := hqL_surj z
        have hpi0 : p.comp i = 0 := LinearMap.ext fun y =>
          LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨y, rfl⟩)
        rw [LinearMap.mem_ker]
        change lT_p ((eFree q) ((eFree q).symm (lT_i (qL w)))) = 0
        rw [LinearEquiv.apply_symm_apply]
        change (lT_p ∘ₗ lT_i) (qL w) = 0
        rw [← TensorProduct.AlgebraTensorModule.lTensor_comp, hpi0]; simp
      · intro v hv
        have hve : ∀ e : ℕ, (fun l => slice (v l) e) ∈ LinearMap.range (i.comp j) := fun e => by
          rw [hrange_ij, LinearMap.mem_ker]
          let πe : (A ⊗[B] P) →ₗ[B] P :=
            (TensorProduct.lid B P).toLinearMap.comp (LinearMap.rTensor P (sliceB e))
          have h0 : πe (pA v) = 0 := by rw [LinearMap.mem_ker.mp hv, map_zero]
          have hval : πe (pA v) = p (fun l => slice (v l) e) := by
            have h1 : (eFree q) v = ∑ l : Fin q, v l ⊗ₜ[B] Pi.single (M := fun _ => B) l (1 : B) := rfl
            change πe (lT_p ((eFree q) v)) = _
            rw [h1, map_sum, map_sum]
            have hsum : (fun l => slice (v l) e) = ∑ l : Fin q, slice (v l) e • Pi.single l (1 : B) :=
              funext fun l => by simp [Pi.single_apply]
            conv_rhs => rw [hsum, map_sum]
            exact Finset.sum_congr rfl fun l _ => (map_smul p _ _).symm
          exact hval.symm.trans h0
        obtain ⟨w, rfl⟩ := hlift_range (i.comp j) v hve
        exact ⟨qL w, congrFun (LinearMap.congr_fun hiAqL w) |> fun _ => LinearMap.congr_fun hiAqL w⟩
    -- Injectivity of `iA`:
    have hiA_inj : Function.Injective iA :=
      (injective_iff_map_eq_zero iA).mpr fun z hz => by
        obtain ⟨w, rfl⟩ := hqL_surj z
        have hw0 : extMap (i.comp j) w = 0 := (LinearMap.congr_fun hiAqL w).symm.trans hz
        have hwe : ∀ e : ℕ, (fun s => slice (w s) e) ∈ LinearMap.range j' := fun e => by
          rw [hrange_j', LinearMap.mem_ker]
          apply hi; rw [map_zero]
          exact funext fun l => by
            have := congrArg (fun f => slice (f l) e) hw0
            change slice (extMap (i.comp j) w l) e = slice (0 : A) e at this
            rwa [hslice_extMap, slice_zero] at this
        obtain ⟨u, rfl⟩ := hlift_range j' w hwe
        have hjj' : j.comp j' = 0 := LinearMap.ext fun x =>
          LinearMap.mem_ker.mp (SetLike.le_def.mp hrange_j'.le ⟨x, rfl⟩)
        change ((TensorProduct.AlgebraTensorModule.lTensor A A j)
          ((eFree r) ((eFree r).symm ((TensorProduct.AlgebraTensorModule.lTensor A A j')
            ((eFree r') u))))) = 0
        rw [LinearEquiv.apply_symm_apply]
        change (TensorProduct.AlgebraTensorModule.lTensor A A j ∘ₗ
          TensorProduct.AlgebraTensorModule.lTensor A A j') ((eFree r') u) = 0
        rw [← TensorProduct.AlgebraTensorModule.lTensor_comp, hjj']; simp
    exact ⟨q, A ⊗[B] L, inferInstance, inferInstance, iA, pA, hiA_inj, hpA_surj, hexA, ihm hL⟩

/-- Inductive step 4: Every finite `A`-module has a finite free `A`-resolution (`HasFFR A N`). -/
private lemma dyadic_ffr_step {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {M k : ℕ}
    {ρ : Fin (k + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    (hB_noeth : IsNoetherianRing (TateAlg K (Fin.init ρ) (initPos hρ)))
    (hB_closed : ∀ (q : ℕ) (N : Submodule (TateAlg K (Fin.init ρ) (initPos hρ))
      (Fin q → TateAlg K (Fin.init ρ) (initPos hρ))), IsClosed (N : Set (Fin q → TateAlg K (Fin.init ρ) (initPos hρ))))
    (ih_ffr : ∀ (Q : Type u) [AddCommGroup Q]
      [Module (TateAlg K (Fin.init ρ) (initPos hρ)) Q],
      Module.Finite (TateAlg K (Fin.init ρ) (initPos hρ)) Q →
      HasFFR (TateAlg K (Fin.init ρ) (initPos hρ)) Q) :
    ∀ (N : Type u) [AddCommGroup N] [Module (TateAlg K ρ hρ) N],
      Module.Finite (TateAlg K ρ hρ) N → HasFFR (TateAlg K ρ hρ) N := by
  let A := TateAlg K ρ hρ
  let B := TateAlg K (Fin.init ρ) (initPos hρ)
  let _ : Algebra B A := (coeffHom hρ).toAlgebra
  have hsmulBA : ∀ (b : B) (a : A), b • a = coeffHom hρ b * a := fun _ _ => rfl
  -- Step 4a: Every cyclic `A`-module `A ⧸ I` has a finite free `A`-resolution!
  have hquot : ∀ I : Ideal A, HasFFR A (A ⧸ I) := fun I => by
    by_cases hI : I = ⊥
    · let e1 : (Fin 1 → A) ≃ₗ[A] (A ⧸ I) :=
        LinearEquiv.ofBijective
          { toFun := fun v => Ideal.Quotient.mk I (v 0)
            map_add' := fun _ _ => map_add _ _ _
            map_smul' := fun a v => by
              change Ideal.Quotient.mk I (a * v 0) = a • Ideal.Quotient.mk I (v 0); rfl }
          ⟨fun v₁ v₂ h => funext fun j => by
            rw [Subsingleton.elim j 0]
            have hm : v₁ 0 - v₂ 0 ∈ I := Ideal.Quotient.eq.mp h
            rw [hI, Ideal.mem_bot] at hm; exact sub_eq_zero.mp hm,
           fun x => by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨fun _ => a, rfl⟩⟩
      exact ⟨0, 1, ⟨e1⟩⟩
    · obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨T, _, d, P, _, _, hPdeg, hPdist, hPeq⟩ := exists_monic_aut hϖ0 hρ hdyad hf0
      let pA : A := embedPoly hρ P
      let I' : Ideal A := I.map T.toRingHom
      have hpA_mem : pA ∈ I' := by
        change embedPoly hρ P ∈ I'; rw [hPeq]; exact I'.mul_mem_left _ (Ideal.mem_map_of_mem T.toRingHom hfI)
      let Q := A ⧸ I'
      let mkQ : A →+* Q := Ideal.Quotient.mk I'
      have hpA_ann : ∀ x : Q, pA • x = 0 := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change mkQ (pA * a) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hpA_mem, zero_mul]
      let _ : Module B Q := Module.compHom Q (coeffHom hρ)
      have _ : IsScalarTower B A Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      let t : A := TateAlg.varX (Fin.last k)
      have ht_emb : embedPoly hρ X = t := by dsimp only [embedPoly, t]; exact Polynomial.eval₂_X _ _
      -- `Q` is finitely generated over `B` (spanned by `mkQ (t ^ j)` for `j < d`)!
      have hQ_finB : Module.Finite B Q := by
        classical
        refine Module.Finite.of_fg_top ⟨(Finset.range d).image (fun j => mkQ (t ^ j)), ?_⟩
        rw [eq_top_iff]; rintro x _
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨ha, hdeg, _⟩ := weierstrass_qr_spec hPdist a
        have hmk : mkQ a = mkQ (embedPoly hρ (weierstrassRemFun hPdist a)) := by
          conv_lhs => rw [ha]
          rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hpA_mem, mul_zero, zero_add]
        rw [hmk]
        by_cases hd0 : d = 0
        · have hr0 : weierstrassRemFun hPdist a = 0 := by ext j; exact hdeg j (by omega)
          rw [hr0, map_zero, map_zero]; exact Submodule.zero_mem _
        · set r := weierstrassRemFun hPdist a
          have hr_sum : r = ∑ j ∈ Finset.range d, C (r.coeff j) * X ^ j := by
            ext l; rw [Polynomial.finsetSum_coeff]
            by_cases hl : l < d
            · rw [Finset.sum_eq_single l
                (fun j _ hjl => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hjl)])
                (fun h => absurd (Finset.mem_range.mpr hl) h),
                Polynomial.coeff_C_mul_X_pow, if_pos rfl]
            · rw [hdeg l (by omega), Finset.sum_eq_zero fun j hj => by
                rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hj; omega)]]
          rw [hr_sum, map_sum, map_sum]
          refine Submodule.sum_mem _ fun j hj => ?_
          rw [map_mul, map_pow, ht_emb, show embedPoly hρ (C (r.coeff j)) = coeffHom hρ (r.coeff j) from rfl]
          exact Submodule.smul_mem _ (r.coeff j)
            (Submodule.subset_span (Finset.mem_image_of_mem _ hj))
      obtain ⟨mB, hQ_ffrB⟩ := ih_ffr Q hQ_finB
      have hAQ_ffr : HasFFR A (A ⊗[B] Q) :=
        ⟨mB, dyadic_baseChange_ffr hϖ0 hϖ1 hρ hB_noeth hB_closed hQ_ffrB⟩
      -- Characteristic exact sequence `0 → A ⊗[B] Q →[Φ] A ⊗[B] Q →[Ψ] Q → 0`!
      let Ψ : (A ⊗[B] Q) →ₗ[A] Q :=
        TensorProduct.AlgebraTensorModule.lift
          { toFun := fun a =>
              { toFun := fun x => a • x
                map_add' := fun x y => smul_add a x y
                map_smul' := fun b x => by
                  simp only [RingHom.id_apply]
                  change a • (coeffHom hρ b • x) = coeffHom hρ b • (a • x)
                  rw [smul_smul, smul_smul, mul_comm] }
            map_add' := fun a₁ a₂ => LinearMap.ext fun x => add_smul a₁ a₂ x
            map_smul' := fun a₁ a₂ => LinearMap.ext fun x => mul_smul a₁ a₂ x }
      let τ : Q →ₗ[B] Q :=
        { toFun := fun x => t • x
          map_add' := fun x y => smul_add t x y
          map_smul' := fun b x => by
            change t • (coeffHom hρ b • x) = coeffHom hρ b • (t • x)
            rw [smul_smul, smul_smul, mul_comm] }
      let lT_τ : (A ⊗[B] Q) →ₗ[A] (A ⊗[B] Q) := TensorProduct.AlgebraTensorModule.lTensor A A τ
      let Φ : (A ⊗[B] Q) →ₗ[A] (A ⊗[B] Q) := LinearMap.lsmul A (A ⊗[B] Q) t - lT_τ
      have hΦ_tmul : ∀ (a : A) (x : Q), Φ (a ⊗ₜ[B] x) = (t * a) ⊗ₜ[B] x - a ⊗ₜ[B] (t • x) :=
        fun _ _ => rfl
      have hΨ_surj : Function.Surjective Ψ := fun x => ⟨1 ⊗ₜ[B] x, one_smul A x⟩
      -- Exactness `range Φ = ker Ψ`
      have hpow_mem : ∀ (j : ℕ) (a : A) (x : Q),
          (t ^ j * a) ⊗ₜ[B] x - a ⊗ₜ[B] (t ^ j • x) ∈ LinearMap.range Φ := fun j => by
        induction j with
        | zero => intro a x; simp
        | succ j ihj =>
          intro a x
          have h1 : Φ ((t ^ j * a) ⊗ₜ[B] x) ∈ LinearMap.range Φ := ⟨_, rfl⟩
          have h2 : (t ^ j * a) ⊗ₜ[B] (t • x) - a ⊗ₜ[B] (t ^ j • (t • x)) ∈ LinearMap.range Φ :=
            ihj a (t • x)
          have hsum := Submodule.add_mem (LinearMap.range Φ) h1 h2
          rw [hΦ_tmul, ← mul_assoc, ← pow_succ', smul_smul, ← pow_succ] at hsum
          simpa [sub_add_sub_cancel] using hsum
      have hpoly_mem : ∀ (R : B[X]) (a : A) (x : Q),
          (embedPoly hρ R * a) ⊗ₜ[B] x - a ⊗ₜ[B] (embedPoly hρ R • x) ∈ LinearMap.range Φ := by
        intro R
        induction R using Polynomial.induction_on' with
        | add R₁ R₂ ih₁ ih₂ =>
          intro a x
          have h := Submodule.add_mem (LinearMap.range Φ) (ih₁ a x) (ih₂ a x)
          have heq : (embedPoly hρ (R₁ + R₂) * a) ⊗ₜ[B] x - a ⊗ₜ[B] (embedPoly hρ (R₁ + R₂) • x) =
              ((embedPoly hρ R₁ * a) ⊗ₜ[B] x - a ⊗ₜ[B] (embedPoly hρ R₁ • x)) +
              ((embedPoly hρ R₂ * a) ⊗ₜ[B] x - a ⊗ₜ[B] (embedPoly hρ R₂ • x)) := by
            rw [map_add, add_mul, TensorProduct.add_tmul, add_smul, TensorProduct.tmul_add]; abel
          rwa [heq]
        | monomial j b =>
          intro a x
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ht_emb,
            show embedPoly hρ (C b) = coeffHom hρ b from rfl]
          have h1 : (coeffHom hρ b * t ^ j * a) ⊗ₜ[B] x = (t ^ j * a) ⊗ₜ[B] (b • x) := by
            rw [mul_assoc, ← hsmulBA, TensorProduct.smul_tmul]
          have h2 : a ⊗ₜ[B] ((coeffHom hρ b * t ^ j) • x) = a ⊗ₜ[B] (t ^ j • (b • x)) := by
            congr 1; change (coeffHom hρ b * t ^ j) • x = t ^ j • (coeffHom hρ b • x)
            rw [smul_smul, mul_comm]
          rw [h1, h2]; exact hpow_mem j a (b • x)
      have hex_char : LinearMap.range Φ = LinearMap.ker Ψ := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul a x =>
            rw [LinearMap.mem_ker, hΦ_tmul, map_sub]
            change (t * a) • x - a • (t • x) = 0
            rw [smul_smul, mul_comm, sub_self]
          | add z₁ z₂ ih₁ ih₂ =>
            rw [LinearMap.mem_ker, map_add, map_add, LinearMap.mem_ker.mp ih₁,
              LinearMap.mem_ker.mp ih₂, add_zero]
        · intro z hz
          suffices ∀ w : A ⊗[B] Q, w - (1 : A) ⊗ₜ[B] Ψ w ∈ LinearMap.range Φ by
            have h := this z
            rwa [LinearMap.mem_ker.mp hz, TensorProduct.tmul_zero, sub_zero] at h
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul a x =>
            obtain ⟨ha, _, _⟩ := weierstrass_qr_spec hPdist a
            set qa := weierstrassQuotFun hPdist a
            set ra := weierstrassRemFun hPdist a
            have h1 : (pA * qa) ⊗ₜ[B] x ∈ LinearMap.range Φ := by
              have hpm := hpoly_mem P qa x
              rwa [show embedPoly hρ P = pA from rfl, hpA_ann x, TensorProduct.tmul_zero, sub_zero] at hpm
            have h2 : (embedPoly hρ ra * 1) ⊗ₜ[B] x - (1 : A) ⊗ₜ[B] (embedPoly hρ ra • x) ∈
                LinearMap.range Φ := hpoly_mem ra 1 x
            have hΨa : Ψ (a ⊗ₜ[B] x) = embedPoly hρ ra • x := by
              change a • x = _; rw [ha, add_smul, mul_comm qa, mul_smul, hpA_ann, zero_add]
            have htot := Submodule.add_mem (LinearMap.range Φ) h1 h2
            rw [mul_one, ← hΨa] at htot
            have hsplit : a ⊗ₜ[B] x - (1 : A) ⊗ₜ[B] Ψ (a ⊗ₜ[B] x) =
                (pA * qa) ⊗ₜ[B] x + (embedPoly hρ ra ⊗ₜ[B] x - (1 : A) ⊗ₜ[B] Ψ (a ⊗ₜ[B] x)) := by
              have h1' : a ⊗ₜ[B] x = (pA * qa) ⊗ₜ[B] x + embedPoly hρ ra ⊗ₜ[B] x := by
                conv_lhs => rw [ha]; rw [mul_comm qa, TensorProduct.add_tmul]
              rw [h1', add_sub_assoc]
            rwa [hsplit]
          | add w₁ w₂ ih₁ ih₂ =>
            have h := Submodule.add_mem (LinearMap.range Φ) ih₁ ih₂
            have heq : w₁ + w₂ - (1 : A) ⊗ₜ[B] Ψ (w₁ + w₂) =
                (w₁ - (1 : A) ⊗ₜ[B] Ψ w₁) + (w₂ - (1 : A) ⊗ₜ[B] Ψ w₂) := by
              rw [map_add, TensorProduct.tmul_add]; abel
            rwa [heq]
      -- Injectivity of `Φ` via `B`-linear Weierstrass quotient left inverse to `pA * ·`!
      have hΦ_inj : Function.Injective Φ :=
        (injective_iff_map_eq_zero Φ).mpr fun z hz => by
          have htz : t • z = lT_τ z := sub_eq_zero.mp hz
          let τpow : ℕ → (Q →ₗ[B] Q) := fun j => Nat.rec LinearMap.id (fun _ f => τ.comp f) j
          have hτpow_act : ∀ (j : ℕ) (x : Q), τpow j x = t ^ j • x := fun j => by
            induction j with
            | zero => intro x; simp [τpow]
            | succ j ihj => intro x; change t • τpow j x = _; rw [ihj, ← mul_smul, ← pow_succ']
          have hpowz : ∀ j : ℕ, (t ^ j) • z =
              TensorProduct.AlgebraTensorModule.lTensor A A (τpow j) z := fun j => by
            induction j with
            | zero =>
              rw [pow_zero, one_smul]
              change z = TensorProduct.AlgebraTensorModule.lTensor A A (LinearMap.id : Q →ₗ[B] Q) z
              rw [TensorProduct.AlgebraTensorModule.lTensor_id]; rfl
            | succ j ihj =>
              rw [pow_succ', mul_smul, ihj, ← map_smul, htz]
              have hcomm : (τpow j).comp τ = τpow (j + 1) := LinearMap.ext fun x => by
                change τpow j (t • x) = t • τpow j x
                rw [hτpow_act, hτpow_act, smul_smul, smul_smul, ← pow_succ, ← pow_succ']
              change (TensorProduct.AlgebraTensorModule.lTensor A A (τpow j)
                  ∘ₗ TensorProduct.AlgebraTensorModule.lTensor A A τ) z = _
              rw [← TensorProduct.AlgebraTensorModule.lTensor_comp, hcomm]
          have hb_smul : ∀ (b : B) (g : Q →ₗ[B] Q) (w : A ⊗[B] Q),
              coeffHom hρ b • TensorProduct.AlgebraTensorModule.lTensor A A g w =
                TensorProduct.AlgebraTensorModule.lTensor A A (b • g) w := fun b g w => by
            induction w using TensorProduct.induction_on with
            | zero => simp
            | tmul a x =>
              change (coeffHom hρ b * a) ⊗ₜ[B] g x = a ⊗ₜ[B] (b • g x)
              rw [← hsmulBA, TensorProduct.smul_tmul]
            | add w₁ w₂ ih₁ ih₂ => rw [map_add, smul_add, ih₁, ih₂, map_add]
          have hPsum : P = ∑ j ∈ Finset.range (d + 1), C (P.coeff j) * X ^ j := by
            ext l; rw [Polynomial.finsetSum_coeff]
            by_cases hl : l < d + 1
            · rw [Finset.sum_eq_single l
                (fun j _ hjl => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hjl)])
                (fun h => absurd (Finset.mem_range.mpr hl) h),
                Polynomial.coeff_C_mul_X_pow, if_pos rfl]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Finset.sum_eq_zero fun j hj => by
                  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hj; omega)]]
          let endP : Q →ₗ[B] Q := ∑ j ∈ Finset.range (d + 1), P.coeff j • τpow j
          have hpA_eq : pA = ∑ j ∈ Finset.range (d + 1), coeffHom hρ (P.coeff j) * t ^ j := by
            change embedPoly hρ P = _; conv_lhs => rw [hPsum]
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by
              rw [map_mul, map_pow, ht_emb]; rfl
          have hendP_zero : endP = 0 := LinearMap.ext fun x => by
            dsimp only [endP]; rw [LinearMap.sum_apply]
            have h1 : (∑ j ∈ Finset.range (d + 1), (P.coeff j • τpow j) x) = pA • x := by
              rw [hpA_eq, Finset.sum_smul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [LinearMap.smul_apply, hτpow_act, mul_smul]; rfl
            rw [h1, hpA_ann]; rfl
          have hpAz : pA • z = 0 := by
            have h1 : pA • z = TensorProduct.AlgebraTensorModule.lTensor A A endP z := by
              rw [hpA_eq, Finset.sum_smul]
              have hr : TensorProduct.AlgebraTensorModule.lTensor A A endP z =
                  ∑ j ∈ Finset.range (d + 1),
                    TensorProduct.AlgebraTensorModule.lTensor A A (P.coeff j • τpow j) z := by
                dsimp only [endP]; rw [map_sum, LinearMap.sum_apply]
              rw [hr]; refine Finset.sum_congr rfl fun j _ => by
                rw [mul_smul, hpowz j, hb_smul]
            rw [h1, hendP_zero, map_zero, LinearMap.zero_apply]
          -- Left inverse `quotB : A →ₗ[B] A` to `mulPA : A →ₗ[B] A` (`a ↦ pA * a`)!
          let quotB : A →ₗ[B] A :=
            { toFun := weierstrassQuotFun hPdist
              map_add' := fun a₁ a₂ => by
                obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist a₁
                obtain ⟨h2, hd2, _⟩ := weierstrass_qr_spec hPdist a₂
                exact (weierstrass_qr_eq hPdist
                  (q := weierstrassQuotFun hPdist a₁ + weierstrassQuotFun hPdist a₂)
                  (r := weierstrassRemFun hPdist a₁ + weierstrassRemFun hPdist a₂)
                  (fun l hl => by rw [Polynomial.coeff_add, hd1 l hl, hd2 l hl, add_zero])
                  (by rw [add_mul, map_add]; exact (by linear_combination h1 + h2))).1
              map_smul' := fun b a => by
                obtain ⟨h1, hd1, _⟩ := weierstrass_qr_spec hPdist a
                exact (weierstrass_qr_eq hPdist
                  (q := coeffHom hρ b * weierstrassQuotFun hPdist a)
                  (r := C b * weierstrassRemFun hPdist a)
                  (fun l hl => by rw [Polynomial.coeff_C_mul, hd1 l hl, mul_zero])
                  (by have heq : b • a = coeffHom hρ b * weierstrassQuotFun hPdist a * pA + embedPoly hρ (C b * weierstrassRemFun hPdist a) := by rw [hsmulBA, map_mul, show embedPoly hρ (C b) = coeffHom hρ b from rfl]; conv_lhs => rw [h1]; ring
                      exact heq)).1 }
          have hquot_mul : ∀ a : A, quotB (pA * a) = a := fun a =>
            (weierstrass_qr_eq hPdist (q := a) (r := 0) (fun _ _ => Polynomial.coeff_zero _)
              (by rw [map_zero, add_zero, mul_comm])).1
          have hrinv : ∀ w : A ⊗[B] Q, LinearMap.rTensor Q quotB (pA • w) = w := fun w => by
            induction w using TensorProduct.induction_on with
            | zero => simp
            | tmul a x =>
              change (quotB (pA * a)) ⊗ₜ[B] x = a ⊗ₜ[B] x; rw [hquot_mul]
            | add z₁ z₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂]
          rw [← hrinv z, hpAz, map_zero]
      have hQ_finA : Module.Finite A Q :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ A I').toLinearMap
          Ideal.Quotient.mk_surjective
      have hQ_ffrA : HasFFR A Q :=
        hasFFR_of_ses_right Φ Ψ hΦ_inj hΨ_surj hex_char hAQ_ffr hAQ_ffr hQ_finA
      -- Transport `HasFFR A (A ⧸ I')` back to `HasFFR A (A ⧸ I)` via `T`!
      rcases hQ_ffrA with ⟨nQ, hnQ⟩
      -- Note `T` is a ring automorphism of `A` mapping `I` onto `I'`; transport `HasFFROfLen` along `T.symm`!
      have htransport : ∀ {m : ℕ} {X : Type u} [AddCommGroup X] [Module A X],
          HasFFROfLen A m (M := X) →
          @HasFFROfLen A _ m X _ (Module.compHom X T.toRingHom) := by
        intro m
        induction m with
        | zero =>
          intro X _ _ ⟨s, ⟨e⟩⟩
          have he_sm : ∀ (r : A) (v : Fin s → A), e (r • v) = r • e v := fun r v => e.map_smul r v
          let mXX : Module A X := Module.compHom X T.toRingHom
          let e' : @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
              (Fin s → A) X _ _ _ mXX :=
            { toFun := fun v => e (fun l => T (v l))
              map_add' := fun v₁ v₂ => by
                rw [show (fun l => T ((v₁ + v₂) l)) = (fun l => T (v₁ l)) + (fun l => T (v₂ l))
                  from funext fun l => map_add T _ _, map_add]
              map_smul' := fun a v => by
                exact (congrArg e (funext fun l => map_mul T a (v l))).trans
                  (he_sm (T a) (fun l => T (v l)))
              invFun := fun x l => T.symm (e.symm x l)
              left_inv := fun v => funext fun l => by simp
              right_inv := fun x => by simp }
          exact @Exists.intro ℕ (fun s => Nonempty (@LinearEquiv A A _ _
            (RingHom.id A) (RingHom.id A) _ _ (Fin s → A) X _ _ _ mXX)) s ⟨e'⟩
        | succ m ihm =>
          intro X _ _ ⟨s, L, _, _, i, p, hi, hp, hex, hL⟩
          have hi_sm : ∀ (r : A) (y : L), i (r • y) = r • i y := fun r y => i.map_smul r y
          have hp_sm : ∀ (r : A) (v : Fin s → A), p (r • v) = r • p v := fun r v => p.map_smul r v
          have hex_fwd : ∀ y : L, p (i y) = 0 := fun y =>
            LinearMap.mem_ker.mp (SetLike.le_def.mp hex.le ⟨y, rfl⟩)
          have hex_bwd : ∀ w : Fin s → A, p w = 0 → ∃ y : L, i y = w := fun w hw => by
            have : w ∈ LinearMap.range i := by rw [hex]; exact hw
            exact this
          have hL' := ihm hL
          let mLX : Module A L := Module.compHom L T.toRingHom
          let mXX : Module A X := Module.compHom X T.toRingHom
          let i' : @LinearMap A A _ _ (RingHom.id A) L (Fin s → A) _ _ mLX _ :=
            { toFun := fun y l => T.symm (i y l)
              map_add' := fun y₁ y₂ => funext fun l => by simp [map_add]
              map_smul' := fun a y => funext fun l =>
                (congrArg (fun f : Fin s → A => T.symm (f l)) (hi_sm (T a) y)).trans
                  (by rw [Pi.smul_apply, smul_eq_mul, map_mul, T.symm_apply_apply]; rfl) }
          let p' : @LinearMap A A _ _ (RingHom.id A) (Fin s → A) X _ _ _ mXX :=
            { toFun := fun v => p (fun l => T (v l))
              map_add' := fun v₁ v₂ => by
                rw [show (fun l => T ((v₁ + v₂) l)) = (fun l => T (v₁ l)) + (fun l => T (v₂ l))
                  from funext fun l => map_add T _ _, map_add]
              map_smul' := fun a v =>
                (congrArg p (funext fun l => map_mul T a (v l))).trans
                  (hp_sm (T a) (fun l => T (v l))) }
          refine @Exists.intro ℕ (fun s => ∃ (L : Type u) (i1 : AddCommGroup L)
              (i2 : Module A L)
              (i : @LinearMap A A _ _ (RingHom.id A) L (Fin s → A) _ _ i2 _)
              (p : @LinearMap A A _ _ (RingHom.id A) (Fin s → A) X _ _ _ mXX),
              Function.Injective i ∧ Function.Surjective p ∧
              LinearMap.range i = LinearMap.ker p ∧ @HasFFROfLen A _ m L i1 i2)
            s ⟨L, inferInstance, mLX, i', p',
              fun y₁ y₂ h => hi (funext fun l => T.symm.injective (congrFun h l)),
              fun x => by obtain ⟨v, hv⟩ := hp x; exact ⟨fun l => T.symm (v l), by simp [p', hv]⟩,
              ?_, hL'⟩
          ext v; constructor
          · rintro ⟨y, rfl⟩
            change p (fun l => T (T.symm (i y l))) = 0
            simp only [AlgEquiv.apply_symm_apply]; exact hex_fwd y
          · intro hv
            obtain ⟨y, hy⟩ := hex_bwd (fun l => T (v l)) hv
            exact ⟨y, funext fun l => by change T.symm (i y l) = v l; rw [hy, T.symm_apply_apply]⟩
      have hQ_tw := htransport hnQ
      let mQQ : Module A Q := Module.compHom Q T.toRingHom
      have hII' : ∀ a : A, T a ∈ I' ↔ a ∈ I := fun a =>
        ⟨fun h => by
          have hmem := Ideal.mem_map_of_mem T.symm.toRingHom h
          have hts : T.symm.toRingHom (T a) = a := T.symm_apply_apply a
          rwa [hts, Ideal.map_map,
            show T.symm.toRingHom.comp T.toRingHom = RingHom.id A from
              RingHom.ext T.symm_apply_apply, Ideal.map_id] at hmem,
         fun h => Ideal.mem_map_of_mem T.toRingHom h⟩
      let eQI : @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _ Q (A ⧸ I) _ _ mQQ _ :=
        { toFun := Ideal.Quotient.lift I' ((Ideal.Quotient.mk I).comp T.symm.toRingHom) fun a ha =>
            Ideal.Quotient.eq_zero_iff_mem.mpr ((hII' (T.symm a)).mp (by simpa using ha))
          map_add' := fun x y => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact map_add _ _ _
          map_smul' := fun r x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk I (T.symm (T r * a)) =
              r • Ideal.Quotient.mk I (T.symm a)
            rw [map_mul, T.symm_apply_apply]; rfl
          invFun := Ideal.Quotient.lift I (mkQ.comp T.toRingHom) fun a ha =>
            Ideal.Quotient.eq_zero_iff_mem.mpr ((hII' a).mpr ha)
          left_inv := fun x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk I' (T (T.symm a)) = Ideal.Quotient.mk I' a
            rw [T.apply_symm_apply]
          right_inv := fun x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk I (T.symm (T a)) = Ideal.Quotient.mk I a
            rw [T.symm_apply_apply] }
      exact ⟨nQ, @hasFFR_of_equiv A _ Q (A ⧸ I) _ mQQ _ _ eQI nQ hQ_tw⟩
  -- Step 4b: Every finitely generated `A`-module has a FFR by induction on generator count!
  suffices ∀ (s : ℕ) (N : Type u) [AddCommGroup N] [Module A N]
      (p : (Fin s → A) →ₗ[A] N), Function.Surjective p → HasFFR A N by
    intro N _ _ hN
    obtain ⟨s, p, hp⟩ := Module.Finite.exists_fin' A N
    exact this s N p hp
  intro s
  induction s with
  | zero =>
    intro N _ _ p hp
    have he : Function.Bijective p := ⟨fun u v _ => Subsingleton.elim u v, hp⟩
    exact ⟨0, 0, ⟨LinearEquiv.ofBijective p he⟩⟩
  | succ s ihs =>
    intro N _ _ p hp
    let incl₀ : (Fin s → A) →ₗ[A] (Fin (s + 1) → A) :=
      { toFun := fun w => Fin.snoc w 0
        map_add' := fun w₁ w₂ => by ext j; cases j using Fin.lastCases <;> simp [Fin.snoc]
        map_smul' := fun a w => by
          ext j; cases j using Fin.lastCases <;> simp [Fin.snoc, smul_eq_mul] }
    let p₀ : (Fin s → A) →ₗ[A] N := p.comp incl₀
    let N' : Submodule A N := LinearMap.range p₀
    have hN'_ffr : HasFFR A N' :=
      ihs N' (LinearMap.rangeRestrict p₀) (LinearMap.surjective_rangeRestrict p₀)
    let xlast : N ⧸ N' := Submodule.Quotient.mk (p (Pi.single (Fin.last s) 1))
    let φ : A →ₗ[A] (N ⧸ N') :=
      { toFun := fun a => a • xlast
        map_add' := fun a₁ a₂ => add_smul a₁ a₂ xlast
        map_smul' := fun a₁ a₂ => mul_smul a₁ a₂ xlast }
    have hφ_surj : Function.Surjective φ := fun q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N' q
      obtain ⟨v, rfl⟩ := hp y
      refine ⟨v (Fin.last s), ?_⟩
      have hdecomp : v = Fin.snoc (Fin.init v) (0 : A) +
          v (Fin.last s) • Pi.single (Fin.last s) (1 : A) := by
        ext j; cases j using Fin.lastCases <;> simp [Fin.init_def]
      have hmk0 : (Submodule.Quotient.mk (p (Fin.snoc (Fin.init v) (0 : A))) : N ⧸ N') = 0 :=
        (Submodule.Quotient.mk_eq_zero N').mpr ⟨Fin.init v, rfl⟩
      conv_rhs => rw [hdecomp, map_add, Submodule.Quotient.mk_add, hmk0, zero_add, map_smul,
        Submodule.Quotient.mk_smul]
      rfl
    let I : Ideal A := LinearMap.ker φ
    let eCyc : (A ⧸ I) ≃ₗ[A] (N ⧸ N') := φ.quotKerEquivOfSurjective hφ_surj
    rcases hquot I with ⟨nI, hnI⟩
    exact hasFFR_of_ses_mid N'.subtype N'.mkQ Subtype.val_injective
      (Submodule.Quotient.mk_surjective N')
      ((Submodule.range_subtype N').trans (Submodule.ker_mkQ N').symm)
      hN'_ffr ⟨nI, hasFFR_of_equiv eCyc hnI⟩

/-- Combined induction on `n`: for every `(ϖ, M)`-dyadic polyradius `ρ : Fin n → ℝ` with
`0 < ‖ϖ‖ < 1`, every finite projective module over `TateAlg K ρ hρ` is free! -/
private theorem dyadic_bundle {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (M : ℕ) :
    ∀ (n : ℕ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i), IsDyadicRadii ϖ M ρ →
      HasUnimodularProp (TateAlg K ρ hρ) ∧
      IsNoetherianRing (TateAlg K ρ hρ) ∧
      (∀ (q : ℕ) (N : Submodule (TateAlg K ρ hρ) (Fin q → TateAlg K ρ hρ)),
        IsClosed (N : Set (Fin q → TateAlg K ρ hρ))) ∧
      (∀ (Q : Type u) [AddCommGroup Q] [Module (TateAlg K ρ hρ) Q],
        Module.Finite (TateAlg K ρ hρ) Q → HasFFR (TateAlg K ρ hρ) Q)
  | 0, ρ, hρ, _ => by
    let A := TateAlg K ρ hρ
    let e0 : K ≃ₐ[K] A := tateAlgZeroEquiv hρ
    have hF : IsField A := MulEquiv.isField (Field.toIsField K) e0.symm.toMulEquiv
    have hunim : HasUnimodularProp A := hasUnimodularProp_of_isField hF
    have hnoeth : IsNoetherianRing A := isNoetherianRing_of_ringEquiv K e0.toRingEquiv
    have hclosed : ∀ (q : ℕ) (N : Submodule A (Fin q → A)), IsClosed (N : Set (Fin q → A)) := by
      intro q N
      let _ : NontriviallyNormedField K := nontrivFieldOf hϖ0 hϖ1
      have _ : Module.Finite K A := Module.Finite.equiv e0.toLinearEquiv
      have _ : FiniteDimensional K (Fin q → A) := inferInstance
      exact (N.restrictScalars K).closed_of_finiteDimensional
    have hffr : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q],
        Module.Finite A Q → HasFFR A Q := by
      intro Q _ _ hQ
      classical
      let _ : Field A := hF.toField
      have _ : Module.Finite A Q := hQ
      let b := Module.Basis.ofVectorSpace A Q
      have _ : Finite (Module.Basis.ofVectorSpaceIndex A Q) := Module.Finite.finite_basis b
      let _ : Fintype (Module.Basis.ofVectorSpaceIndex A Q) := Fintype.ofFinite _
      let k := Fintype.card (Module.Basis.ofVectorSpaceIndex A Q)
      let ek : (Fin k → A) ≃ₗ[A] Q :=
        (LinearEquiv.funCongrLeft A A (Fintype.equivFin _)).trans b.equivFun.symm
      exact ⟨0, k, ⟨ek⟩⟩
    exact ⟨hunim, hnoeth, hclosed, hffr⟩
  | k + 1, ρ, hρ, hdyad => by
    obtain ⟨ih_u, ih_n, ih_c, ih_f⟩ :=
      dyadic_bundle hϖ0 hϖ1 M k (Fin.init ρ) (initPos hρ) (isDyadicRadii_init hdyad)
    have hn := dyadic_noetherian_step hϖ0 hρ hdyad ih_n
    exact ⟨dyadic_unimod_step hϖ0 hρ hdyad ih_u, hn,
      dyadic_closed_step hϖ0 hϖ1 hρ hdyad hn ih_c,
      dyadic_ffr_step hϖ0 hϖ1 hρ hdyad ih_n ih_c ih_f⟩

private theorem dyadic_projective_free {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {M n : ℕ}
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hdyad : IsDyadicRadii ϖ M ρ)
    (P : Type u) [AddCommGroup P] [Module (TateAlg K ρ hρ) P]
    [Module.Finite (TateAlg K ρ hρ) P] [Module.Projective (TateAlg K ρ hρ) P] :
    Module.Free (TateAlg K ρ hρ) P := by
  obtain ⟨hu, _, _, hf⟩ := dyadic_bundle hϖ0 hϖ1 M n ρ hρ hdyad
  exact free_of_unimod_and_ffr hu hf P

end DyadicQuillenSuslin

/-! ### Section 6: Overconvergent Newton idempotent lifting to arbitrary non-strict polydiscs -/

section OverconvergentNewton

open Matrix

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Ultrametric entrywise sup norm on `Matrix (Fin m) (Fin m) R` (`m ≥ 1`). -/
private noncomputable def matNorm {R : Type*} [NormedCommRing R] {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin m) R) : ℝ :=
  (Finset.univ : Finset (Fin m × Fin m)).sup'
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩ (fun ab => ‖X ab.1 ab.2‖)

private lemma entry_le_matNorm {R : Type*} [NormedCommRing R] {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin m) R) (a b : Fin m) : ‖X a b‖ ≤ matNorm hm X :=
  Finset.le_sup' (fun ab : Fin m × Fin m => ‖X ab.1 ab.2‖) (Finset.mem_univ (a, b))

private lemma matNorm_le {R : Type*} [NormedCommRing R] {m : ℕ} (hm : 0 < m)
    {X : Matrix (Fin m) (Fin m) R} {C : ℝ} (h : ∀ a b, ‖X a b‖ ≤ C) : matNorm hm X ≤ C :=
  Finset.sup'_le _ _ fun ab _ => h ab.1 ab.2

private lemma matNorm_nonneg {R : Type*} [NormedCommRing R] {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin m) R) : 0 ≤ matNorm hm X :=
  (norm_nonneg (X ⟨0, hm⟩ ⟨0, hm⟩)).trans (entry_le_matNorm hm X _ _)

private lemma matNorm_neg {R : Type*} [NormedCommRing R] {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin m) R) : matNorm hm (-X) = matNorm hm X := by
  apply le_antisymm <;> refine matNorm_le hm fun a b => ?_
  · rw [Matrix.neg_apply, norm_neg]; exact entry_le_matNorm hm X a b
  · rw [← norm_neg, ← Matrix.neg_apply]; exact entry_le_matNorm hm (-X) a b

private lemma matNorm_add_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {m : ℕ} (hm : 0 < m) (X Y : Matrix (Fin m) (Fin m) R) :
    matNorm hm (X + Y) ≤ max (matNorm hm X) (matNorm hm Y) :=
  matNorm_le hm fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (entry_le_matNorm hm X a b) (entry_le_matNorm hm Y a b))

private lemma matNorm_sub_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {m : ℕ} (hm : 0 < m) (X Y : Matrix (Fin m) (Fin m) R) :
    matNorm hm (X - Y) ≤ max (matNorm hm X) (matNorm hm Y) := by
  rw [sub_eq_add_neg, ← matNorm_neg hm Y]; exact matNorm_add_le hm X (-Y)

private lemma matNorm_mul_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {m : ℕ} (hm : 0 < m) (X Y : Matrix (Fin m) (Fin m) R) :
    matNorm hm (X * Y) ≤ matNorm hm X * matNorm hm Y :=
  matNorm_le hm fun a b => by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (matNorm_nonneg hm X) (matNorm_nonneg hm Y)) fun c _ =>
        (norm_mul_le _ _).trans (mul_le_mul (entry_le_matNorm hm X a c)
          (entry_le_matNorm hm Y c b) (norm_nonneg _) (matNorm_nonneg hm X))

private lemma matNorm_one_le {R : Type*} [NormedCommRing R] [NormOneClass R]
    {m : ℕ} (hm : 0 < m) : matNorm hm (1 : Matrix (Fin m) (Fin m) R) ≤ 1 := by
  classical
  refine matNorm_le hm fun a b => ?_
  rw [Matrix.one_apply]; split_ifs <;> simp

private lemma matNorm_nsmul_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {m : ℕ} (hm : 0 < m) (k : ℕ) (X : Matrix (Fin m) (Fin m) R) :
    matNorm hm (k • X) ≤ matNorm hm X := by
  induction k with
  | zero => rw [zero_smul]; exact matNorm_le hm fun _ _ => by simp [matNorm_nonneg hm X]
  | succ k ih => rw [succ_nsmul]; exact (matNorm_add_le hm _ _).trans (max_le ih le_rfl)

private lemma matNorm_pow_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
    {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) R) :
    ∀ k : ℕ, matNorm hm (X ^ k) ≤ matNorm hm X ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact matNorm_one_le hm
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (matNorm_mul_le hm _ _).trans
      (mul_le_mul_of_nonneg_right (matNorm_pow_le hm X k) (matNorm_nonneg hm X))

/-- Entrywise geometric-series inverse `U * V = V * U = 1` when `matNorm hm (1 - U) < 1`. -/
private lemma exists_mat_inv_of_lt_one {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [IsUltrametricDist R] [NormOneClass R] {m : ℕ} (hm : 0 < m)
    {U : Matrix (Fin m) (Fin m) R} (hU : matNorm hm (1 - U) < 1) :
    ∃ V : Matrix (Fin m) (Fin m) R, U * V = 1 ∧ V * U = 1 := by
  let N := 1 - U
  have hsum : ∀ a b : Fin m, Summable (fun k : ℕ => (N ^ k) a b) := fun a b =>
    ultra_summable <| squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (entry_le_matNorm hm (N ^ k) a b).trans (matNorm_pow_le hm N k))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (matNorm_nonneg hm N) hU)
  let V : Matrix (Fin m) (Fin m) R := fun a b => ∑' k : ℕ, (N ^ k) a b
  have hS_tend : ∀ a b : Fin m,
      Filter.Tendsto (fun t : ℕ => (∑ k ∈ Finset.range t, N ^ k) a b) Filter.atTop (nhds (V a b)) :=
    fun a b => ((hsum a b).hasSum.tendsto_sum_nat).congr fun t => by simp [Matrix.sum_apply]
  have hN_zero : ∀ a b : Fin m, Filter.Tendsto (fun t : ℕ => (N ^ t) a b) Filter.atTop (nhds 0) :=
    fun a b => tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun t => (entry_le_matNorm hm (N ^ t) a b).trans (matNorm_pow_le hm N t))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (matNorm_nonneg hm N) hU)
  have hU_eq : U = 1 - N := by simp [N]
  have htel_l : ∀ t : ℕ, U * (∑ k ∈ Finset.range t, N ^ k) = 1 - N ^ t := fun t => by
    rw [hU_eq, sub_mul, one_mul]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, add_sub_add_comm, ih, pow_succ']; abel
  have htel_r : ∀ t : ℕ, (∑ k ∈ Finset.range t, N ^ k) * U = 1 - N ^ t := fun t => by
    rw [hU_eq, mul_sub, mul_one]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, add_mul, add_sub_add_comm, ih, pow_succ]; abel
  refine ⟨V, ?_, ?_⟩
  · ext a b
    have h1 : Filter.Tendsto (fun t => (U * ∑ k ∈ Finset.range t, N ^ k) a b)
        Filter.atTop (nhds ((U * V) a b)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul (hS_tend c b)
    have h2 : Filter.Tendsto (fun t => ((1 : Matrix (Fin m) (Fin m) R) - N ^ t) a b)
        Filter.atTop (nhds ((1 : Matrix (Fin m) (Fin m) R) a b)) := by
      simpa [Matrix.sub_apply] using
        (tendsto_const_nhds (x := (1 : Matrix (Fin m) (Fin m) R) a b)).sub (hN_zero a b)
    exact tendsto_nhds_unique (h1.congr fun t => congrFun (congrFun (htel_l t) a) b) h2
  · ext a b
    have h1 : Filter.Tendsto (fun t => ((∑ k ∈ Finset.range t, N ^ k) * U) a b)
        Filter.atTop (nhds ((V * U) a b)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun c _ => (hS_tend a c).mul tendsto_const_nhds
    have h2 : Filter.Tendsto (fun t => ((1 : Matrix (Fin m) (Fin m) R) - N ^ t) a b)
        Filter.atTop (nhds ((1 : Matrix (Fin m) (Fin m) R) a b)) := by
      simpa [Matrix.sub_apply] using
        (tendsto_const_nhds (x := (1 : Matrix (Fin m) (Fin m) R) a b)).sub (hN_zero a b)
    exact tendsto_nhds_unique (h1.congr fun t => congrFun (congrFun (htel_r t) a) b) h2

/-- Ultrametric Newton idempotent refinement `F_{k+1} = 3 F_k^2 - 2 F_k^3` in `M_m(R)`. -/
private lemma newton_idempotent_lift {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [IsUltrametricDist R] [NormOneClass R] {m : ℕ} (hm : 0 < m)
    (E₀ : Matrix (Fin m) (Fin m) R) {B₁ δ : ℝ} (hB₁ : 1 ≤ B₁) (hδ0 : 0 ≤ δ)
    (hδB : B₁ * δ ≤ 1 / 2) (hE₀ : matNorm hm E₀ ≤ B₁)
    (hdef : matNorm hm (E₀ * E₀ - E₀) ≤ δ) :
    ∃ F : Matrix (Fin m) (Fin m) R, F * F = F ∧ matNorm hm (F - E₀) ≤ B₁ * δ := by
  have hδ1 : δ < 1 := by nlinarith
  let step : Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) R :=
    fun X => (3 : ℕ) • (X * X) - (2 : ℕ) • (X * X * X)
  let seq : ℕ → Matrix (Fin m) (Fin m) R := fun k => step^[k] E₀
  have hstep_diff : ∀ X : Matrix (Fin m) (Fin m) R,
      step X - X = (1 - (2 : ℕ) • X) * (X * X - X) := fun X => by
    dsimp only [step]; noncomm_ring
  have hstep_idem : ∀ X : Matrix (Fin m) (Fin m) R,
      let Δ := X * X - X
      step X * step X - step X = (4 : ℕ) • (Δ * Δ * Δ) - (3 : ℕ) • (Δ * Δ) := fun X => by
    dsimp only [step]; noncomm_ring
  have hseq_next : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' step k E₀
  have hind : ∀ k : ℕ, matNorm hm (seq k) ≤ B₁ ∧
      matNorm hm (seq k * seq k - seq k) ≤ δ ^ (2 ^ k) ∧
      matNorm hm (seq (k + 1) - seq k) ≤ B₁ * δ ^ (2 ^ k) ∧
      matNorm hm (seq k - E₀) ≤ B₁ * δ := by
    intro k
    have hcore : ∀ t : ℕ, matNorm hm (seq t) ≤ B₁ ∧
        matNorm hm (seq t * seq t - seq t) ≤ δ ^ (2 ^ t) := fun t => by
      induction t with
      | zero => simpa [seq] using And.intro hE₀ hdef
      | succ t ih =>
        rcases ih with ⟨hbt, hdt⟩
        have hδpow1 : δ ^ (2 ^ t) ≤ 1 := pow_le_one₀ hδ0 hδ1.le
        have hδpow_le : δ ^ (2 ^ t) ≤ δ := by
          simpa using pow_le_pow_of_le_one hδ0 hδ1.le
            (show 1 ≤ 2 ^ t from Nat.one_le_two_pow)
        have hdiff_t : matNorm hm (seq (t + 1) - seq t) ≤ B₁ * δ ^ (2 ^ t) := by
          rw [hseq_next, hstep_diff]
          refine (matNorm_mul_le hm _ _).trans (mul_le_mul ?_ hdt (matNorm_nonneg hm _) (by linarith))
          exact (matNorm_sub_le hm _ _).trans
            (max_le ((matNorm_one_le hm).trans hB₁) ((matNorm_nsmul_le hm 2 _).trans hbt))
        have hbt1 : matNorm hm (seq (t + 1)) ≤ B₁ := by
          rw [show seq (t + 1) = seq t + (seq (t + 1) - seq t) by abel]
          refine (matNorm_add_le hm _ _).trans (max_le hbt (hdiff_t.trans ?_))
          have : B₁ * δ ^ (2 ^ t) ≤ B₁ * δ := mul_le_mul_of_nonneg_left hδpow_le (by linarith)
          linarith
        have hdt1 : matNorm hm (seq (t + 1) * seq (t + 1) - seq (t + 1)) ≤ δ ^ (2 ^ (t + 1)) := by
          rw [hseq_next, hstep_idem]
          set Δ := seq t * seq t - seq t
          have hΔ2 : matNorm hm (Δ * Δ) ≤ δ ^ (2 ^ (t + 1)) := by
            have := (matNorm_mul_le hm Δ Δ).trans
              (mul_le_mul hdt hdt (matNorm_nonneg hm Δ) (pow_nonneg hδ0 _))
            rwa [← pow_add, show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by ring] at this
          have hΔ3 : matNorm hm (Δ * Δ * Δ) ≤ δ ^ (2 ^ (t + 1)) :=
            (matNorm_mul_le hm _ _).trans <|
              (mul_le_mul hΔ2 (hdt.trans hδpow1) (matNorm_nonneg hm _) (pow_nonneg hδ0 _)).trans_eq
                (mul_one _)
          exact (matNorm_sub_le hm _ _).trans
            (max_le ((matNorm_nsmul_le hm 4 _).trans hΔ3) ((matNorm_nsmul_le hm 3 _).trans hΔ2))
        exact ⟨hbt1, hdt1⟩
    rcases hcore k with ⟨hbk, hdk⟩
    have hdiff_k : matNorm hm (seq (k + 1) - seq k) ≤ B₁ * δ ^ (2 ^ k) := by
      rw [hseq_next, hstep_diff]
      refine (matNorm_mul_le hm _ _).trans (mul_le_mul ?_ hdk (matNorm_nonneg hm _) (by linarith))
      exact (matNorm_sub_le hm _ _).trans
        (max_le ((matNorm_one_le hm).trans hB₁) ((matNorm_nsmul_le hm 2 _).trans hbk))
    have hdist0 : ∀ t : ℕ, matNorm hm (seq t - E₀) ≤ B₁ * δ := fun t => by
      induction t with
      | zero =>
        change matNorm hm (E₀ - E₀) ≤ B₁ * δ
        rw [sub_self]
        exact matNorm_le hm fun _ _ => by rw [Matrix.zero_apply, norm_zero]; positivity
      | succ t iht =>
        rcases hcore t with ⟨hbt, hdt⟩
        have hstep_t : matNorm hm (seq (t + 1) - seq t) ≤ B₁ * δ := by
          rw [hseq_next, hstep_diff]
          have h1 : matNorm hm (1 - (2 : ℕ) • seq t) ≤ B₁ :=
            (matNorm_sub_le hm _ _).trans
              (max_le ((matNorm_one_le hm).trans hB₁) ((matNorm_nsmul_le hm 2 _).trans hbt))
          have h2 : δ ^ (2 ^ t) ≤ δ := by
            simpa using pow_le_pow_of_le_one hδ0 hδ1.le
              (show 1 ≤ 2 ^ t from Nat.one_le_two_pow)
          exact (matNorm_mul_le hm _ _).trans
            (mul_le_mul h1 (hdt.trans h2) (matNorm_nonneg hm _) (by linarith))
        rw [show seq (t + 1) - E₀ = (seq t - E₀) + (seq (t + 1) - seq t) by abel]
        exact (matNorm_add_le hm _ _).trans (max_le iht hstep_t)
    exact ⟨hbk, hdk, hdiff_k, hdist0 k⟩
  have hpow_le : ∀ k : ℕ, δ ^ (2 ^ k) ≤ δ ^ k := fun k =>
    pow_le_pow_of_le_one hδ0 hδ1.le (Nat.lt_two_pow_self (n := k)).le
  have hsum : ∀ a b : Fin m, Summable (fun k : ℕ => (seq (k + 1) - seq k) a b) := fun a b =>
    ultra_summable <| squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (entry_le_matNorm hm _ a b).trans <| (hind k).2.2.1.trans
        (mul_le_mul_of_nonneg_left (hpow_le k) (by linarith)))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul B₁)
  let F : Matrix (Fin m) (Fin m) R := fun a b => E₀ a b + ∑' k : ℕ, (seq (k + 1) - seq k) a b
  have hlim : ∀ a b : Fin m, Filter.Tendsto (fun t => seq t a b) Filter.atTop (nhds (F a b)) :=
    fun a b => by
      have ht := tendsto_const_nhds (x := E₀ a b) |>.add (hsum a b).hasSum.tendsto_sum_nat
      refine ht.congr fun t => ?_
      induction t with
      | zero => simp [seq]
      | succ t ih => rw [Finset.sum_range_succ, ← add_assoc, ih, Matrix.sub_apply, add_sub_cancel]
  refine ⟨F, ?_, ?_⟩
  · ext a b
    have h1 : Filter.Tendsto (fun t => (seq t * seq t - seq t) a b)
        Filter.atTop (nhds ((F * F - F) a b)) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (tendsto_finsetSum _ fun c _ => (hlim a c).mul (hlim c b)).sub (hlim a b)
    have h2 : Filter.Tendsto (fun t => (seq t * seq t - seq t) a b) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
        (fun t => (entry_le_matNorm hm _ a b).trans ((hind t).2.1.trans (hpow_le t)))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  · refine matNorm_le hm fun a b => ?_
    change ‖F a b - E₀ a b‖ ≤ B₁ * δ
    rw [show F a b - E₀ a b = ∑' k : ℕ, (seq (k + 1) - seq k) a b by dsimp [F]; abel]
    exact ultra_norm_tsum_le (hsum a b) (by positivity) fun k =>
      (entry_le_matNorm hm _ a b).trans <| (hind k).2.2.1.trans <|
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_of_le_one hδ0 hδ1.le (show 1 ≤ 2 ^ k from Nat.one_le_two_pow)).trans_eq (pow_one δ))
          (by linarith)

omit [CompleteSpace K] [IsUltrametricDist K] in
private lemma exists_overconvergent_dyadic {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) {η : ℝ} (hη : 1 < η) :
    ∃ (M : ℕ) (σ : Fin n → ℝ), (∀ i, 0 < σ i) ∧ IsDyadicRadii ϖ M σ ∧
      ∀ i, ρ i ≤ σ i ∧ σ i ≤ η * ρ i := by
  have hlogϖ : Real.log ‖ϖ‖ < 0 := Real.log_neg hϖ0 hϖ1
  let L : ℝ := -Real.log ‖ϖ‖
  have hL : 0 < L := neg_pos.mpr hlogϖ
  have hlogη : 0 < Real.log η := Real.log_pos hη
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * L / Real.log η < (2 : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * L / Real.log η)
    exact ⟨M, hM.trans (by exact_mod_cast Nat.lt_two_pow_self (n := M))⟩
  have hodd : ∀ i : Fin n, ∃ a : ℤ, Odd a ∧
      (2 : ℝ) ^ (M + i.1) * (-Real.log (ρ i) - Real.log η) / L < (a : ℝ) ∧
      (a : ℝ) < (2 : ℝ) ^ (M + i.1) * (-Real.log (ρ i)) / L := fun i => by
    let Q : ℝ := (2 : ℝ) ^ (M + i.1)
    have hQM : (2 : ℝ) ^ M ≤ Q :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right M i.1)
    let x : ℝ := Q * (-Real.log (ρ i) - Real.log η) / L
    let y : ℝ := Q * (-Real.log (ρ i)) / L
    have hgap : 2 < y - x := by
      have hsub : y - x = Q * Real.log η / L := by dsimp [x, y]; ring
      rw [hsub, lt_div_iff₀ hL]
      have h1 : 2 * L < (2 : ℝ) ^ M * Real.log η := (div_lt_iff₀ hlogη).mp hM
      exact h1.trans_le (mul_le_mul_of_nonneg_right hQM hlogη.le)
    let z : ℤ := Int.floor ((x - 1) / 2) + 1
    refine ⟨2 * z + 1, ⟨z, rfl⟩, ?_, ?_⟩
    · have hz : (x - 1) / 2 < (z : ℝ) := by
        dsimp [z]; push_cast; linarith [Int.lt_floor_add_one ((x - 1) / 2)]
      push_cast; linarith
    · have hz : (z : ℝ) ≤ (x - 1) / 2 + 1 := by
        dsimp [z]; push_cast; linarith [Int.floor_le ((x - 1) / 2)]
      push_cast; linarith
  choose a ha_odd ha_lo ha_hi using hodd
  let σ : Fin n → ℝ := fun i => ‖ϖ‖ ^ ((a i : ℝ) / (2 : ℝ) ^ (M + i.1))
  have hσ_pos : ∀ i, 0 < σ i := fun i => Real.rpow_pos_of_pos hϖ0 _
  refine ⟨M, σ, hσ_pos, fun i => ⟨a i, ha_odd i, rfl⟩, fun i => ?_⟩
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ (M + i.1) := by positivity
  have hlogσ : Real.log (σ i) = -((a i : ℝ) / (2 : ℝ) ^ (M + i.1)) * L := by
    dsimp [σ, L]; rw [Real.log_rpow hϖ0]; ring
  constructor
  · rw [← Real.log_le_log_iff (hρ i) (hσ_pos i), hlogσ]
    have h1 : (a i : ℝ) * L < (2 : ℝ) ^ (M + i.1) * (-Real.log (ρ i)) :=
      (lt_div_iff₀ hL).mp (ha_hi i)
    have h2 : (a i : ℝ) / (2 : ℝ) ^ (M + i.1) * L < -Real.log (ρ i) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hQpos]; linarith
    linarith
  · rw [← Real.log_le_log_iff (hσ_pos i) (mul_pos (by linarith) (hρ i)), hlogσ,
      Real.log_mul (by linarith) (hρ i).ne']
    have h1 : (2 : ℝ) ^ (M + i.1) * (-Real.log (ρ i) - Real.log η) < (a i : ℝ) * L :=
      (div_lt_iff₀ hL).mp (ha_lo i)
    have h2 : -Real.log (ρ i) - Real.log η < (a i : ℝ) / (2 : ℝ) ^ (M + i.1) * L := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hQpos]; linarith
    linarith

/-- Quillen–Suslin theorem for arbitrary (possibly non-strict) closed polydiscs over any complete
ultrametric field `K` containing a nonzero topologically nilpotent element `ϖ` (`0 < ‖ϖ‖ < 1`). -/
private theorem polydisc_projective_free {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (P : Type v) [AddCommGroup P] [Module (TateAlg K ρ hρ) P]
    [Module.Finite (TateAlg K ρ hρ) P] [Module.Projective (TateAlg K ρ hρ) P] :
    Module.Free (TateAlg K ρ hρ) P := by
  classical
  let Aρ := TateAlg K ρ hρ
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' Aρ P
  obtain ⟨s, hs0⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hs : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs0 x
  by_cases hm0 : m = 0
  · subst hm0
    have hsub : Subsingleton P :=
      ⟨fun x y => by rw [← hs x, ← hs y, Subsingleton.elim (s x) (s y)]⟩
    exact Module.Free.of_subsingleton Aρ P
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    -- Represent the idempotent `s ∘ p : Aρ^m →ₗ Aρ^m` as an idempotent matrix `E ∈ M_m(Aρ)`!
    let e : (Fin m → Aρ) →ₗ[Aρ] (Fin m → Aρ) := s.comp p
    let E : Matrix (Fin m) (Fin m) Aρ := fun a b => e (Pi.single b 1) a
    have hE_mulVec : ∀ v : Fin m → Aρ, E.mulVec v = e v := fun v => by
      have hv : v = ∑ b : Fin m, v b • Pi.single b (1 : Aρ) := by ext b; simp [Pi.single_apply]
      ext a; conv_rhs => rw [hv, map_sum, Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul, E, mul_comm]
    have hE_idem : E * E = E := by
      ext a b
      have h1 : (E * E).mulVec (Pi.single b 1) = E.mulVec (Pi.single b 1) := by
        rw [← Matrix.mulVec_mulVec, hE_mulVec, hE_mulVec]
        change s (p (s (p (Pi.single b 1)))) = s (p (Pi.single b 1))
        rw [hs]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h1 a
    have hrange_eq : LinearMap.range E.mulVecLin = LinearMap.range s := by
      ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hE_mulVec, e,
        LinearMap.comp_apply]
      exact ⟨fun ⟨w, hw⟩ => ⟨p w, hw⟩, fun ⟨x, hx⟩ => by obtain ⟨w, rfl⟩ := hp x; exact ⟨w, hx⟩⟩
    have hs_inj : Function.Injective s := fun x y h => by rw [← hs x, ← hs y, h]
    let ePE : P ≃ₗ[Aρ] LinearMap.range E.mulVecLin :=
      (LinearEquiv.ofInjective s hs_inj).trans (LinearEquiv.ofEq _ _ hrange_eq.symm)
    -- Step 1: Truncate `E` to a matrix `E₀` of multivariate polynomials within `ε = 1 / (64 B₀³)`
    let B₀ : ℝ := max 1 (matNorm hm E)
    have hB₀ : 1 ≤ B₀ := le_max_left _ _
    have hE_B₀ : matNorm hm E ≤ B₀ := le_max_right _ _
    let ε : ℝ := 1 / (64 * B₀ ^ 3)
    have hε : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := by
      have : (1 : ℝ) ≤ 64 * B₀ ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hB₀ 2]
      exact div_le_one_of_le₀ this (by positivity)
    let supp : Fin m → Fin m → Finset (Fin n →₀ ℕ) := fun a b =>
      (finite_ge_of_restricted hρ (E a b).prop hε).toFinset
    let E₀_ps : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin n) K) := fun a b =>
      ∑ α ∈ supp a b, MvPowerSeries.monomial α (MvPowerSeries.coeff α (E a b).val)
    have hE₀_fin : ∀ (ρ' : Fin n → ℝ) (a b : Fin m), IsRestrictedSeries ρ' (E₀_ps a b) :=
      fun ρ' a b => isRestricted_of_finite_support <| (supp a b).finite_toSet.subset fun α hα => by
        by_contra hnot; apply hα
        rw [map_sum, Finset.sum_eq_zero fun β hβ => by
          rw [MvPowerSeries.coeff_monomial, if_neg (fun h => hnot (by rwa [h]))]]
    have hE₀_coeff : ∀ a b α, MvPowerSeries.coeff α (E₀_ps a b) =
        if α ∈ supp a b then MvPowerSeries.coeff α (E a b).val else 0 := fun a b α => by
      dsimp only [E₀_ps]; rw [map_sum]
      by_cases h : α ∈ supp a b
      · rw [if_pos h, Finset.sum_eq_single α
          (fun β _ hβα => by rw [MvPowerSeries.coeff_monomial, if_neg hβα.symm])
          (fun hn => absurd h hn), MvPowerSeries.coeff_monomial, if_pos rfl]
      · rw [if_neg h, Finset.sum_eq_zero fun β hβ => by
          rw [MvPowerSeries.coeff_monomial, if_neg (fun he => h (by rwa [he]))]]
    let E₀ρ : Matrix (Fin m) (Fin m) Aρ := fun a b => ⟨E₀_ps a b, hE₀_fin ρ a b⟩
    have hdiff_ρ : matNorm hm (E₀ρ - E) ≤ ε := matNorm_le hm fun a b =>
      TateAlg.norm_le hε.le fun α => by
        change ‖MvPowerSeries.coeff α (E₀_ps a b) - MvPowerSeries.coeff α (E a b).val‖ *
          polyradiusWeight ρ α ≤ ε
        rw [hE₀_coeff]; split_ifs with h
        · rw [sub_self, norm_zero, zero_mul]; exact hε.le
        · rw [zero_sub, norm_neg]
          by_contra hgt; push Not at hgt
          exact h ((finite_ge_of_restricted hρ (E a b).prop hε).mem_toFinset.mpr hgt.le)
    have hE₀ρ_norm : matNorm hm E₀ρ ≤ B₀ := by
      rw [show E₀ρ = E + (E₀ρ - E) by abel]
      exact (matNorm_add_le hm _ _).trans (max_le hE_B₀ (hdiff_ρ.trans (hε_le1.trans hB₀)))
    have hdef_ρ : matNorm hm (E₀ρ * E₀ρ - E₀ρ) ≤ B₀ * ε := by
      have hid : E₀ρ * E₀ρ - E₀ρ = (E₀ρ - E) * E₀ρ + E * (E₀ρ - E) - (E₀ρ - E) := by
        simp only [sub_mul, mul_sub, hE_idem]; abel
      rw [hid]
      have h1 : matNorm hm ((E₀ρ - E) * E₀ρ) ≤ B₀ * ε :=
        (matNorm_mul_le hm _ _).trans <|
          (mul_le_mul hdiff_ρ hE₀ρ_norm (matNorm_nonneg hm _) hε.le).trans_eq (mul_comm _ _)
      have h2 : matNorm hm (E * (E₀ρ - E)) ≤ B₀ * ε :=
        (matNorm_mul_le hm _ _).trans
          (mul_le_mul hE_B₀ hdiff_ρ (matNorm_nonneg hm _) (by linarith))
      have h3 : matNorm hm (E₀ρ - E) ≤ B₀ * ε := hdiff_ρ.trans (le_mul_of_one_le_left hε.le hB₀)
      exact (matNorm_sub_le hm _ _).trans (max_le ((matNorm_add_le hm _ _).trans (max_le h1 h2)) h3)
    -- Step 2: Uniform total-degree bound `D = 2 * D₀` on `E₀_ps` and `E₀_ps * E₀_ps - E₀_ps`!
    let totDeg : (Fin n →₀ ℕ) → ℕ := fun α => ∑ i : Fin n, α i
    let D₀ : ℕ := Finset.univ.sup fun ab : Fin m × Fin m => (supp ab.1 ab.2).sup totDeg
    let entryDeg : Fin m × Fin m → ℕ := fun ab => (supp ab.1 ab.2).sup totDeg
    let D₀' : ℕ := (Finset.univ : Finset (Fin m × Fin m)).sup entryDeg
    have hmem_deg : ∀ (a b : Fin m) (α : Fin n →₀ ℕ), α ∈ supp a b → totDeg α ≤ D₀ :=
      fun a b α hmem =>
        have h1 : totDeg α ≤ entryDeg (a, b) := Finset.le_sup (f := totDeg) hmem
        have h2 : entryDeg (a, b) ≤ D₀' := Finset.le_sup (f := entryDeg) (Finset.mem_univ (a, b))
        le_trans h1 h2
    have hsupp_deg : ∀ a b α, MvPowerSeries.coeff α (E₀_ps a b) ≠ 0 → totDeg α ≤ D₀ :=
      fun a b α hne => hmem_deg a b α (by
        by_contra h; exact hne ((hE₀_coeff a b α).trans (if_neg h)))
    let D : ℕ := 2 * D₀
    let η : ℝ := (2 : ℝ) ^ ((1 : ℝ) / ((D + 1 : ℕ) : ℝ))
    have hη1 : 1 < η := Real.one_lt_rpow (by norm_num) (by positivity)
    have hη_pow : ∀ d : ℕ, d ≤ D → η ^ d ≤ 2 := fun d hd => by
      dsimp only [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_).trans_eq
        (Real.rpow_one 2)
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact_mod_cast Nat.le_succ_of_le hd
    -- Step 3: Pick overconvergent odd-dyadic `σ` with `ρ i ≤ σ i ≤ η * ρ i`!
    obtain ⟨M, σ, hσ, hdyad, hρσ⟩ := exists_overconvergent_dyadic hϖ0 hϖ1 hρ hη1
    let Aσ := TateAlg K σ hσ
    have hw_bound : ∀ α : Fin n →₀ ℕ, totDeg α ≤ D →
        polyradiusWeight σ α ≤ 2 * polyradiusWeight ρ α := fun α hα => by
      calc polyradiusWeight σ α
          ≤ ∏ i : Fin n, (η * ρ i) ^ α i :=
            Finset.prod_le_prod (fun i _ => pow_nonneg (hσ i).le _)
              (fun i _ => pow_le_pow_left₀ (hσ i).le (hρσ i).2 _)
        _ = (η ^ totDeg α) * polyradiusWeight ρ α := by
            simp [polyradiusWeight, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              totDeg]
        _ ≤ 2 * polyradiusWeight ρ α :=
            mul_le_mul_of_nonneg_right (hη_pow _ hα) (weight_nonneg hρ α)
    let E₀σ : Matrix (Fin m) (Fin m) Aσ := fun a b => ⟨E₀_ps a b, hE₀_fin σ a b⟩
    let B₁ : ℝ := 2 * B₀
    let δ : ℝ := 1 / (32 * B₀ ^ 2)
    have hE₀σ_norm : matNorm hm E₀σ ≤ B₁ := matNorm_le hm fun a b =>
      TateAlg.norm_le (by positivity) fun α => by
        by_cases h0 : MvPowerSeries.coeff α (E₀_ps a b) = 0
        · change ‖MvPowerSeries.coeff α (E₀_ps a b)‖ * _ ≤ _; rw [h0, norm_zero, zero_mul]; positivity
        · calc ‖MvPowerSeries.coeff α (E₀_ps a b)‖ * polyradiusWeight σ α
              ≤ ‖MvPowerSeries.coeff α (E₀_ps a b)‖ * (2 * polyradiusWeight ρ α) :=
                mul_le_mul_of_nonneg_left
                  (hw_bound α (le_trans (hsupp_deg a b α h0) (by dsimp [D]; omega)))
                  (norm_nonneg _)
            _ = 2 * (‖MvPowerSeries.coeff α (E₀ρ a b).val‖ * polyradiusWeight ρ α) := by ring
            _ ≤ 2 * B₀ := mul_le_mul_of_nonneg_left
                ((TateAlg.coeff_le_norm (E₀ρ a b) α).trans
                  ((entry_le_matNorm hm E₀ρ a b).trans hE₀ρ_norm)) (by norm_num)
    have hdef_σ : matNorm hm (E₀σ * E₀σ - E₀σ) ≤ δ := matNorm_le hm fun a b =>
      TateAlg.norm_le (by positivity) fun α => by
        have hval_σ : ((E₀σ * E₀σ - E₀σ) a b).val =
            (∑ c : Fin m, E₀_ps a c * E₀_ps c b) - E₀_ps a b := by
          let valHomσ : Aσ →+ MvPowerSeries (Fin n) K :=
            ⟨⟨TateAlg.val, TateAlg.val_zero⟩, TateAlg.val_add⟩
          simp only [Matrix.sub_apply, Matrix.mul_apply]
          rw [TateAlg.val_sub, show (∑ c : Fin m, E₀σ a c * E₀σ c b).val =
              ∑ c : Fin m, valHomσ (E₀σ a c * E₀σ c b) from map_sum valHomσ _ _]; rfl
        have hval_ρ : ((E₀ρ * E₀ρ - E₀ρ) a b).val =
            (∑ c : Fin m, E₀_ps a c * E₀_ps c b) - E₀_ps a b := by
          let valHomρ : Aρ →+ MvPowerSeries (Fin n) K :=
            ⟨⟨TateAlg.val, TateAlg.val_zero⟩, TateAlg.val_add⟩
          simp only [Matrix.sub_apply, Matrix.mul_apply]
          rw [TateAlg.val_sub, show (∑ c : Fin m, E₀ρ a c * E₀ρ c b).val =
              ∑ c : Fin m, valHomρ (E₀ρ a c * E₀ρ c b) from map_sum valHomρ _ _]; rfl
        have hval : ((E₀σ * E₀σ - E₀σ) a b).val = ((E₀ρ * E₀ρ - E₀ρ) a b).val :=
          hval_σ.trans hval_ρ.symm
        have hdeg_def : MvPowerSeries.coeff α ((E₀σ * E₀σ - E₀σ) a b).val ≠ 0 → totDeg α ≤ D := by
          intro hne; rw [hval_σ] at hne
          rw [map_sub] at hne
          by_cases h1 : MvPowerSeries.coeff α (E₀_ps a b) ≠ 0
          · have := hsupp_deg a b α h1; dsimp [D]; omega
          · push Not at h1; rw [h1, sub_zero, map_sum] at hne
            obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [MvPowerSeries.coeff_mul] at hc
            obtain ⟨uv, huv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
            have hu := hsupp_deg a c uv.1 (left_ne_zero_of_mul huv_ne)
            have hv := hsupp_deg c b uv.2 (right_ne_zero_of_mul huv_ne)
            have hadd : totDeg α = totDeg uv.1 + totDeg uv.2 := by
              rw [← Finset.mem_antidiagonal.mp huv]; simp [totDeg, Finset.sum_add_distrib]
            dsimp [D]; omega
        by_cases h0 : MvPowerSeries.coeff α ((E₀σ * E₀σ - E₀σ) a b).val = 0
        · rw [h0, norm_zero, zero_mul]; positivity
        · calc ‖MvPowerSeries.coeff α ((E₀σ * E₀σ - E₀σ) a b).val‖ * polyradiusWeight σ α
              ≤ ‖MvPowerSeries.coeff α ((E₀σ * E₀σ - E₀σ) a b).val‖ * (2 * polyradiusWeight ρ α) :=
                mul_le_mul_of_nonneg_left (hw_bound α (hdeg_def h0)) (norm_nonneg _)
            _ = 2 * (‖MvPowerSeries.coeff α ((E₀ρ * E₀ρ - E₀ρ) a b).val‖ * polyradiusWeight ρ α) := by
                rw [hval]; ring
            _ ≤ 2 * (B₀ * ε) := mul_le_mul_of_nonneg_left
                ((TateAlg.coeff_le_norm _ α).trans ((entry_le_matNorm hm _ a b).trans hdef_ρ))
                (by norm_num)
            _ = δ := by dsimp [ε, δ]; field_simp; ring
    -- Step 4: Newton-refine `E₀σ` to an exact idempotent `Fσ ∈ M_m(Aσ)`!
    have hB₁ : 1 ≤ B₁ := by dsimp [B₁]; linarith
    have hδB : B₁ * δ ≤ 1 / 2 := by
      have h1 : B₁ * δ = 1 / (16 * B₀) := by dsimp [B₁, δ]; field_simp; ring
      rw [h1]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    obtain ⟨Fσ, hFσ_idem, hFσ_close⟩ :=
      newton_idempotent_lift hm E₀σ hB₁ (by positivity) hδB hE₀σ_norm hdef_σ
    -- Step 5: Restrict `Fσ` to `Fρ ∈ M_m(Aρ)` and conjugate `Fρ` to `E` by a unit `U ∈ GL_m(Aρ)`!
    let res : Aσ →+* Aρ :=
      { toFun := fun f => ⟨f.val, isRestricted_mono hρ (fun i => (hρσ i).1) f.prop⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hres_norm : ∀ f : Aσ, ‖res f‖ ≤ ‖f‖ := fun f =>
      gaussNorm_mono hρ hσ (fun i => (hρσ i).1) f.prop
    let Fρ : Matrix (Fin m) (Fin m) Aρ := res.mapMatrix Fσ
    have hFρ_idem : Fρ * Fρ = Fρ := by
      change res.mapMatrix Fσ * res.mapMatrix Fσ = res.mapMatrix Fσ
      rw [← map_mul, hFσ_idem]
    have hFρ_E : matNorm hm (Fρ - E) ≤ 1 / (16 * B₀) := by
      have h1 : matNorm hm (Fρ - E₀ρ) ≤ 1 / (16 * B₀) := by
        refine (matNorm_le hm fun a b => ?_).trans (hFσ_close.trans_eq ?_)
        · have hent : (Fρ - E₀ρ) a b = res (Fσ a b - E₀σ a b) := by
            change res (Fσ a b) - res (E₀σ a b) = res (Fσ a b - E₀σ a b)
            exact (map_sub res _ _).symm
          rw [hent]
          exact (hres_norm _).trans (entry_le_matNorm hm (Fσ - E₀σ) a b)
        · dsimp [B₁, δ]; field_simp; ring
      have h2 : matNorm hm (E₀ρ - E) ≤ 1 / (16 * B₀) := hdiff_ρ.trans <| by
        dsimp [ε]; refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_left₀ zero_le_one hB₀ 2]
      rw [show Fρ - E = (Fρ - E₀ρ) + (E₀ρ - E) by abel]
      exact (matNorm_add_le hm _ _).trans (max_le h1 h2)
    let U : Matrix (Fin m) (Fin m) Aρ := 1 + ((2 : ℕ) • E - 1) * (Fρ - E)
    have h1U_lt : matNorm hm (1 - U) < 1 := by
      have h1U : 1 - U = -(((2 : ℕ) • E - 1) * (Fρ - E)) := by
        simp only [U, sub_add_cancel_left]
      rw [h1U, matNorm_neg]
      have h2E : matNorm hm ((2 : ℕ) • E - 1) ≤ B₀ :=
        (matNorm_sub_le hm _ _).trans
          (max_le ((matNorm_nsmul_le hm 2 E).trans hE_B₀) ((matNorm_one_le hm).trans hB₀))
      calc matNorm hm (((2 : ℕ) • E - 1) * (Fρ - E))
          ≤ B₀ * (1 / (16 * B₀)) :=
            (matNorm_mul_le hm _ _).trans (mul_le_mul h2E hFρ_E (matNorm_nonneg hm _) (by linarith))
        _ = 1 / 16 := by field_simp
        _ < 1 := by norm_num
    obtain ⟨V, hUV, hVU⟩ := exists_mat_inv_of_lt_one hm h1U_lt
    have hEU : E * U = U * Fρ := by
      have hU' : U = 1 - E - Fρ + (E * Fρ + E * Fρ) := by
        simp only [U, two_nsmul, sub_mul, mul_sub, add_mul, one_mul, hE_idem]; abel
      have hl : E * U = E * Fρ := by
        rw [hU']; simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hE_idem]; abel
      have hr : U * Fρ = E * Fρ := by
        rw [hU']; simp only [add_mul, sub_mul, one_mul, mul_assoc, hFρ_idem]; abel
      exact hl.trans hr.symm
    -- Step 6: `range Fσ.mulVecLin` is finite projective over dyadic `Aσ`, hence FREE by Section 5!
    let Qσ := LinearMap.range Fσ.mulVecLin
    have hQσ_fin : Module.Finite Aσ Qσ :=
      Module.Finite.of_surjective Fσ.mulVecLin.rangeRestrict Fσ.mulVecLin.surjective_rangeRestrict
    have hQσ_proj : Module.Projective Aσ Qσ :=
      Module.Projective.of_split Qσ.subtype Fσ.mulVecLin.rangeRestrict <| LinearMap.ext fun ⟨v, w, hw⟩ =>
        Subtype.ext (by
          change Fσ.mulVec v = v; rw [← hw]
          change Fσ.mulVec (Fσ.mulVec w) = Fσ.mulVec w
          rw [Matrix.mulVec_mulVec, hFσ_idem])
    have _ : Module.Free Aσ Qσ := dyadic_projective_free hϖ0 hϖ1 hσ hdyad Qσ
    let bσ := Module.Free.chooseBasis Aσ Qσ
    let ι := Module.Free.ChooseBasisIndex Aσ Qσ
    have _ : Nontrivial Aσ := ⟨0, 1, fun h => by
      have := congrArg norm h; rw [norm_zero, norm_one] at this; norm_num at this⟩
    have _ : Finite ι := Module.Finite.finite_basis bσ
    let _ : Fintype ι := Fintype.ofFinite ι
    -- Extract dual basis vectors `φ : ι → (Fin m → Aσ)` and `ψ : Fin m → (ι → Aσ)` and transport to `Aρ`!
    let φ : ι → Fin m → Aρ := fun i a => res ((bσ i).1 a)
    let ψ : Fin m → ι → Aρ := fun l i =>
      res (bσ.repr ⟨Fσ.mulVec (Pi.single l 1), ⟨Pi.single l 1, rfl⟩⟩ i)
    have hFρ_φ : ∀ i : ι, Fρ.mulVec (φ i) = φ i := fun i => by
      rcases (bσ i).2 with ⟨w, hw⟩
      have hσi : Fσ.mulVec (bσ i).1 = (bσ i).1 := by
        rw [← hw]; change Fσ.mulVec (Fσ.mulVec w) = Fσ.mulVec w
        rw [Matrix.mulVec_mulVec, hFσ_idem]
      ext a
      have := congrArg res (congrFun hσi a)
      simpa [Fρ, φ, Matrix.mulVec, dotProduct, map_sum, map_mul] using this
    have hψφ : ∀ i j : ι, ∑ l : Fin m, φ i l * ψ l j = if i = j then 1 else 0 := fun i j => by
      have hdecomp : (bσ i).1 = ∑ l : Fin m, (bσ i).1 l • Pi.single l (1 : Aσ) := by
        ext l; simp [Pi.single_apply]
      have hsub : bσ i = ∑ l : Fin m, (bσ i).1 l •
          (⟨Fσ.mulVec (Pi.single l 1), ⟨Pi.single l 1, rfl⟩⟩ : Qσ) := by
        apply Subtype.ext
        rcases (bσ i).2 with ⟨w, hw⟩
        have hbi : Fσ.mulVec (bσ i).1 = (bσ i).1 := by
          rw [← hw]; change Fσ.mulVec (Fσ.mulVec w) = Fσ.mulVec w
          rw [Matrix.mulVec_mulVec, hFσ_idem]
        calc (bσ i).1 = Fσ.mulVec (bσ i).1 := hbi.symm
          _ = ∑ l : Fin m, (bσ i).1 l • Fσ.mulVec (Pi.single l 1) := by
              change Fσ.mulVecLin (bσ i).1 = _
              conv_lhs => rw [hdecomp]
              rw [map_sum]
              exact Finset.sum_congr rfl fun l _ => map_smul Fσ.mulVecLin _ _
          _ = _ := by simp
      have hrepr := congrArg (fun q => res (bσ.repr q j)) hsub
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_mul, Module.Basis.repr_self,
        Finsupp.single_apply] at hrepr
      rw [← hrepr]; split_ifs <;> simp
    have hφψ : ∀ l a : Fin m, ∑ i : ι, ψ l i * φ i a = Fρ a l := fun l a => by
      let ql : Qσ := ⟨Fσ.mulVec (Pi.single l 1), ⟨Pi.single l 1, rfl⟩⟩
      have hsum := congrArg (fun q : Qσ => res (q.1 a)) (bσ.sum_repr ql)
      simp only [AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hsum
      have hrhs : res (ql.1 a) = Fρ a l := by
        simp [ql, Fρ, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact hsum.trans hrhs
    -- Build the `Aρ`-linear isomorphism `(ι → Aρ) ≃ₗ[Aρ] LinearMap.range E.mulVecLin`!
    let Qρ := LinearMap.range E.mulVecLin
    let fwd : (ι → Aρ) →ₗ[Aρ] Qρ :=
      { toFun := fun c => ⟨U.mulVec (∑ i : ι, c i • φ i), by
          refine ⟨U.mulVec (∑ i : ι, c i • φ i), ?_⟩
          change E.mulVec (U.mulVec _) = U.mulVec _
          rw [Matrix.mulVec_mulVec, hEU, ← Matrix.mulVec_mulVec]
          congr 1
          change Fρ.mulVecLin (∑ i : ι, c i • φ i) = _
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]; congr 1; exact hFρ_φ i⟩
        map_add' := fun c₁ c₂ => Subtype.ext (by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mulVec_add]; rfl)
        map_smul' := fun r c => Subtype.ext (by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
            Matrix.mulVec_smul, RingHom.id_apply]; rfl) }
    let bwd : Qρ →ₗ[Aρ] (ι → Aρ) :=
      { toFun := fun q j => ∑ l : Fin m, (V.mulVec q.1) l * ψ l j
        map_add' := fun q₁ q₂ => funext fun j => by
          simp [Matrix.mulVec_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r q => funext fun j => by
          simp [Matrix.mulVec_smul, mul_assoc, ← Finset.mul_sum] }
    have hli : ∀ c : ι → Aρ, bwd (fwd c) = c := fun c => funext fun j => by
      change ∑ l : Fin m, (V.mulVec (U.mulVec (∑ i : ι, c i • φ i))) l * ψ l j = c j
      rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; ext x; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ i : ι, (∑ l : Fin m, c i * φ i l * ψ l j) = c i * if i = j then 1 else 0 :=
        fun i => by simp_rw [mul_assoc]; rw [← Finset.mul_sum, hψφ i j]
      simp [h1]
    have hri : ∀ q : Qρ, fwd (bwd q) = q := fun ⟨v, w, hw⟩ => Subtype.ext <| by
      have hEv : E.mulVec v = v := by
        rw [← hw]; change E.mulVec (E.mulVec w) = E.mulVec w; rw [Matrix.mulVec_mulVec, hE_idem]
      have hmid : (∑ i : ι, (bwd ⟨v, w, hw⟩ i) • φ i) = Fρ.mulVec (V.mulVec v) := by
        ext a
        simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        conv_lhs => arg 2; ext x; rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h1 : ∀ l : Fin m, (∑ i : ι, (V.mulVec v) l * ψ l i * φ i a) =
            Fρ a l * (V.mulVec v) l := fun l => by
          simp_rw [mul_assoc]; rw [← Finset.mul_sum, hφψ l a, mul_comm]
        exact (Finset.sum_congr rfl fun l _ => h1 l)
      change U.mulVec (∑ i : ι, (bwd ⟨v, w, hw⟩ i) • φ i) = v
      rw [hmid, Matrix.mulVec_mulVec, ← hEU, Matrix.mulVec_mulVec, mul_assoc, hUV, mul_one, hEv]
    let eFreeQ : (ι → Aρ) ≃ₗ[Aρ] Qρ :=
      LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hri) (LinearMap.ext hli)
    exact Module.Free.of_equiv (eFreeQ.trans ePE.symm)

end OverconvergentNewton

/-! ### Main theorem: Quillen–Suslin theorem for non-strict Berkovich polydiscs -/

section MainTheorem

open OMA.S_mo_479986

/-- Canonical ring isomorphism between `TateAlg K ρ hρ` and `↥(polydiscAlgebra K ρ hρ)`. -/
private noncomputable def tateAlgEquivPolydisc (K : Type u) [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    TateAlg K ρ hρ ≃+* ↥(polydiscAlgebra K ρ hρ) where
  toFun f := ⟨f.val, f.prop⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem main_proof (K : Type u) [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) (hK : IsMixedCharacteristic K p)
    (n : ℕ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i)
    (P : Type v) [AddCommGroup P] [Module (polydiscAlgebra K ρ hρ) P]
    [Module.Finite (polydiscAlgebra K ρ hρ) P]
    [Module.Projective (polydiscAlgebra K ρ hρ) P] :
    Module.Free (polydiscAlgebra K ρ hρ) P := by
  rcases hK with ⟨hchar0, hp_prime, hp_lt1⟩
  have _ : CharZero K := hchar0
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr hp_ne
  let eR : TateAlg K ρ hρ ≃+* ↥(polydiscAlgebra K ρ hρ) := tateAlgEquivPolydisc K ρ hρ
  let mT : Module (TateAlg K ρ hρ) P := Module.compHom P eR.toRingHom
  have hfinT : @Module.Finite (TateAlg K ρ hρ) P _ _ mT := by
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' (polydiscAlgebra K ρ hρ) P
    let qT : @LinearMap (TateAlg K ρ hρ) (TateAlg K ρ hρ) _ _ (RingHom.id _)
        (Fin m → TateAlg K ρ hρ) P _ _ _ mT :=
      { toFun := fun v => q (fun i => eR (v i))
        map_add' := fun u v => by
          rw [show (fun i => eR ((u + v) i)) = (fun i => eR (u i)) + (fun i => eR (v i))
            from funext fun i => map_add eR _ _, map_add]
        map_smul' := fun r v => by
          change q (fun i => eR (r * v i)) = eR r • q (fun i => eR (v i))
          have hfun : (fun i => eR (r * v i)) = eR r • fun i => eR (v i) :=
            funext fun i => map_mul eR r (v i)
          rw [hfun, map_smul] }
    have hqT : Function.Surjective qT := fun x => by
      obtain ⟨w, rfl⟩ := hq x
      exact ⟨fun i => eR.symm (w i), by change q (fun i => eR (eR.symm (w i))) = q w; simp⟩
    let _ : Module (TateAlg K ρ hρ) P := mT
    exact Module.Finite.of_surjective qT hqT
  have hprojT : @Module.Projective (TateAlg K ρ hρ) _ P _ mT := by
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' (polydiscAlgebra K ρ hρ) P
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
    let sT : @LinearMap (TateAlg K ρ hρ) (TateAlg K ρ hρ) _ _ (RingHom.id _)
        P (Fin m → TateAlg K ρ hρ) _ _ mT _ :=
      { toFun := fun x i => eR.symm (s x i)
        map_add' := fun x y => funext fun i => by simp [map_add]
        map_smul' := fun r x => funext fun i => by
          change eR.symm ((s (eR r • x)) i) = r * eR.symm (s x i)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, eR.symm_apply_apply] }
    let qT : @LinearMap (TateAlg K ρ hρ) (TateAlg K ρ hρ) _ _ (RingHom.id _)
        (Fin m → TateAlg K ρ hρ) P _ _ _ mT :=
      { toFun := fun v => q (fun i => eR (v i))
        map_add' := fun u v => by
          rw [show (fun i => eR ((u + v) i)) = (fun i => eR (u i)) + (fun i => eR (v i))
            from funext fun i => map_add eR _ _, map_add]
        map_smul' := fun r v => by
          change q (fun i => eR (r * v i)) = eR r • q (fun i => eR (v i))
          have hfun : (fun i => eR (r * v i)) = eR r • fun i => eR (v i) :=
            funext fun i => map_mul eR r (v i)
          rw [hfun, map_smul] }
    let _ : Module (TateAlg K ρ hρ) P := mT
    exact Module.Projective.of_split sT qT (LinearMap.ext fun x => by
      have h1 : qT (sT x) = q (s x) := by
        change q (fun i => eR (eR.symm (s x i))) = q (s x)
        simp only [RingEquiv.apply_symm_apply]
      exact h1.trans (LinearMap.congr_fun hs x))
  have hfreeT : @Module.Free (TateAlg K ρ hρ) P _ _ mT :=
    @polydisc_projective_free K _ _ _ (p : K) hp_pos hp_lt1 n ρ hρ P _ mT hfinT hprojT
  let bT := @Module.Free.chooseBasis (TateAlg K ρ hρ) P _ _ mT hfreeT
  let ι := @Module.Free.ChooseBasisIndex (TateAlg K ρ hρ) P _ _ mT hfreeT
  let eFinsupp : (ι →₀ ↥(polydiscAlgebra K ρ hρ)) ≃ₗ[polydiscAlgebra K ρ hρ] P :=
    { toFun := fun c => bT.repr.symm (c.mapRange eR.symm (map_zero eR.symm))
      map_add' := fun c₁ c₂ => by
        rw [Finsupp.mapRange_add (map_add eR.symm), map_add]
      map_smul' := fun r c => by
        rw [RingHom.id_apply]
        have hmr : (r • c).mapRange eR.symm (map_zero eR.symm) =
            eR.symm r • c.mapRange eR.symm (map_zero eR.symm) := by
          ext i; simp [Finsupp.mapRange_apply, smul_eq_mul, map_mul]
        have hsm : bT.repr.symm (eR.symm r • c.mapRange eR.symm (map_zero eR.symm)) = eR (eR.symm r) • bT.repr.symm (c.mapRange eR.symm (map_zero eR.symm)) := bT.repr.symm.map_smul (eR.symm r) (c.mapRange eR.symm (map_zero eR.symm))
        rw [hmr, hsm]
        exact congrArg (· • bT.repr.symm (c.mapRange eR.symm (map_zero eR.symm))) (eR.apply_symm_apply r)
      invFun := fun x => (bT.repr x).mapRange eR (map_zero eR)
      left_inv := fun c => by
        dsimp only; rw [bT.repr.apply_symm_apply]; ext i; simp
      right_inv := fun x => by
        dsimp only
        have h : ((bT.repr x).mapRange eR (map_zero eR)).mapRange eR.symm (map_zero eR.symm) =
            bT.repr x := by ext i; simp
        rw [h, bT.repr.symm_apply_apply] }
  exact Module.Free.of_basis (Module.Basis.ofRepr eFinsupp.symm)

end MainTheorem

end Mo479986Proof

theorem OMA.solution : type_of% @OMA.S_mo_479986.main :=
  fun K _ _ _ p hK n ρ hρ P _ _ _ _ =>
    Mo479986Proof.main_proof K p hK n ρ hρ P
