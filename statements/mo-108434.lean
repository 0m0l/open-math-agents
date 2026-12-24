import Mathlib

/-!
# Picard group of the degenerating conic family `Z_t = {x y - t z² = 0} ⊂ ℙ²`

Source: https://mathoverflow.net/q/108434 (comment [0] on the question, second comment,
together with the correction in comment [0], third comment).

The question asks for an example of a family of projective varieties `Z_t` over a
parameter `t` where the Picard group of the special fiber `Z_0` compares against that
of the smooth fiber `Z_t` (`t ≠ 0`). Comment [0] (with its correction) gives the conic
family `Z_t = {x y - t z² = 0} ⊂ ℙ²`: for `t ≠ 0`, `Z_t ≅ ℙ¹` (so `Pic(Z_t) ≅ ℤ`),
whereas `Z_0 = {x y = 0} ⊂ ℙ²` is a degenerate conic (union of two projective lines
meeting at `[0 : 0 : 1]`) whose Picard group surjects onto the Picard group of its
normalization `ℙ¹ ⊔ ℙ¹` (two copies of `ℙ¹`, so `Pic(Z_0) ≅ ℤ × ℤ` is strictly larger
than `Pic(Z_t)`).

Over any field `K` and any `t : K`, let `R_t = K[x, y, z] / (x y - t z²)`.
We represent the standard affine open cover `{D_+(x), D_+(y), D_+(z)}` of `Z_t` by its
three affine dehomogenizations:
- `Chart0 K = K[s]` (`s = z/x`, `y/x = t s²`),
- `Chart1 K = K[s']` (`s' = z/y`, `x/y = t s'²`),
- `Chart2 K t = K[u, v] / (u v - t)` (`u = x/z`, `v = y/z`),
with pairwise overlap rings `Chart02 K = K[s, s⁻¹]`, `Chart12 K = K[s', s'⁻¹]`,
`Chart01 K t = Localization.Away (C t * X)` (zero ring for `t = 0`, `K[s, s⁻¹]` for `t ≠ 0`),
and triple overlap ring `Chart012 K t = Localization.Away (C t * X)`.
We define `ConicPic K t` as the Čech first cohomology group `H¹({U₀, U₁, U₂}, 𝒪ˣ)`
(1-cocycles modulo coboundaries), and `P1Pic K` as `H¹({D_+(u), D_+(v)}, 𝒪ˣ)` on `ℙ¹_K`
(units of `K[w, w⁻¹]` modulo units of `K[w]` and `K[w⁻¹]`).

We state:
1. Exact `K`-algebra isomorphisms identifying `Chart0`, `Chart1`, `Chart2 K t` with the
   dehomogenizations `R_t / (x - 1)`, `R_t / (y - 1)`, `R_t / (z - 1)`.
2. Triviality of `CommRing.Pic` on every chart (`Subsingleton (CommRing.Pic _)`) for
   all `t : K`, including the nodal chart `K[u, v] / (u v)` when `t = 0`, justifying
   that every Zariski line bundle trivializes on `{D_+(x), D_+(y), D_+(z)}`.
3. For `t ≠ 0`: the Veronese parametrization `x ↦ t u²`, `y ↦ v²`, `z ↦ u v` induces
   an injective `K`-algebra map `R_t → K[u, v]` (identifying `Z_t` with `ℙ¹_K`) and an
   explicit group isomorphism `ConicPic K t ≃* P1Pic K`, with `P1Pic K ≃* Multiplicative ℤ`.
4. For `t = 0`: the two normalization branch maps `R_0 ↠ K[x, z]` (`y ↦ 0`) and
   `R_0 ↠ K[y, z]` (`x ↦ 0`) have intersecting kernels `⊥`, induce a surjective group
   homomorphism (in fact an isomorphism) `ConicPic K 0 →* P1Pic K × P1Pic K`, and yield
   `ConicPic K 0 ≃* Multiplicative (ℤ × ℤ)`.
5. For every `t ≠ 0`, there is no injective group homomorphism `ConicPic K 0 →* ConicPic K t`,
   and in particular `IsEmpty (ConicPic K 0 ≃* ConicPic K t)`.

What is not stated: the analytic family over a complex disk `Δ`, extension theorems
from the central fiber to the total space (mentioned in the question body and comment [1]),
and the general scheme-theoretic sheaf-cohomology identification `H¹(X, 𝒪_Xˣ) ≅ Ȟ¹(𝒰, 𝒪_Xˣ)`
for arbitrary schemes (though chart-level `CommRing.Pic` triviality is proved explicitly).

Conventions: `K[X]` is `Polynomial K`, `K[s, s⁻¹]` is `LaurentPolynomial K`, and
`CommRing.Pic` is Mathlib's Picard group of invertible modules.

Credit: @yhay81
-/

namespace OMA.S_mo_108434

open Polynomial LaurentPolynomial

universe u

/-- Defining homogeneous ideal `(x y - t z²)` of the conic `Z_t`. -/
noncomputable def conicIdeal (K : Type u) [Field K] (t : K) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2}

/-- Homogeneous coordinate ring `K[x, y, z] / (x y - t z²)` of the conic `Z_t`. -/
abbrev ConicRing (K : Type u) [Field K] (t : K) : Type u :=
  MvPolynomial (Fin 3) K ⧸ conicIdeal K t

/-- Affine chart `D_+(x) = {y/x = t (z/x)²} ≅ 𝔸¹_K` with coordinate `s = z/x`. -/
abbrev Chart0 (K : Type u) [Field K] : Type u := Polynomial K

/-- Affine chart `D_+(y) = {x/y = t (z/y)²} ≅ 𝔸¹_K` with coordinate `s' = z/y`. -/
abbrev Chart1 (K : Type u) [Field K] : Type u := Polynomial K

/-- Affine chart `D_+(z) = {(x/z)(y/z) = t}` with coordinates `u = x/z, v = y/z`. -/
abbrev Chart2 (K : Type u) [Field K] (t : K) : Type u :=
  MvPolynomial (Fin 2) K ⧸
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t}

/-- Overlap ring `D_+(x z) ≅ K[s, s⁻¹]`. -/
abbrev Chart02 (K : Type u) [Field K] : Type u := LaurentPolynomial K

/-- Overlap ring `D_+(y z) ≅ K[s', s'⁻¹]`. -/
abbrev Chart12 (K : Type u) [Field K] : Type u := LaurentPolynomial K

/-- Overlap ring `D_+(x y)` (zero ring for `t = 0`, `K[s, s⁻¹]` for `t ≠ 0`). -/
abbrev Chart01 (K : Type u) [Field K] (t : K) : Type u :=
  Localization.Away (Polynomial.C t * Polynomial.X : Polynomial K)

/-- Triple overlap ring `D_+(x y z)`. -/
abbrev Chart012 (K : Type u) [Field K] (t : K) : Type u :=
  Localization.Away (Polynomial.C t * Polynomial.X : Polynomial K)

/-- Restriction `Chart0 → Chart02`: `s ↦ T 1`. -/
noncomputable def res0_02 (K : Type u) [Field K] : Chart0 K →+* Chart02 K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- Restriction `Chart2 → Chart02`: `u = x/z ↦ s⁻¹`, `v = y/z ↦ t s`. -/
noncomputable def res2_02 (K : Type u) [Field K] (t : K) : Chart2 K t →+* Chart02 K :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom LaurentPolynomial.C
      (![LaurentPolynomial.T (-1), LaurentPolynomial.C t * LaurentPolynomial.T 1] :
        Fin 2 → LaurentPolynomial K))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom LaurentPolynomial.C
          (![LaurentPolynomial.T (-1), LaurentPolynomial.C t * LaurentPolynomial.T 1] :
            Fin 2 → LaurentPolynomial K)
          (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t) = 0 := by
        simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_left_comm, ← LaurentPolynomial.T_add]
        simp
      rw [h0, zero_mul])

/-- Restriction `Chart1 → Chart12`: `s' ↦ T 1`. -/
noncomputable def res1_12 (K : Type u) [Field K] : Chart1 K →+* Chart12 K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- Restriction `Chart2 → Chart12`: `u = x/z ↦ t s'`, `v = y/z ↦ s'⁻¹`. -/
noncomputable def res2_12 (K : Type u) [Field K] (t : K) : Chart2 K t →+* Chart12 K :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom LaurentPolynomial.C
      (![LaurentPolynomial.C t * LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] :
        Fin 2 → LaurentPolynomial K))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom LaurentPolynomial.C
          (![LaurentPolynomial.C t * LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] :
            Fin 2 → LaurentPolynomial K)
          (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t) = 0 := by
        simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_assoc, ← LaurentPolynomial.T_add]
        simp
      rw [h0, zero_mul])

/-- Restriction `Chart0 → Chart01`. -/
noncomputable def res0_01 (K : Type u) [Field K] (t : K) : Chart0 K →+* Chart01 K t :=
  algebraMap (Polynomial K) (Chart01 K t)

/-- Restriction `Chart1 → Chart01`: `s' = z/y ↦ (t s)⁻¹`. -/
noncomputable def res1_01 (K : Type u) [Field K] (t : K) : Chart1 K →+* Chart01 K t :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial K) (Chart01 K t)).comp Polynomial.C)
    (IsLocalization.Away.invSelf (S := Chart01 K t)
      (Polynomial.C t * Polynomial.X : Polynomial K))

/-- Helper unit `X` in `Chart012 K t = Localization.Away (C t * X)`. -/
noncomputable def unitX012 (K : Type u) [Field K] (t : K) : (Chart012 K t)ˣ where
  val := algebraMap (Polynomial K) (Chart012 K t) Polynomial.X
  inv := algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t) *
    IsLocalization.Away.invSelf (S := Chart012 K t)
      (Polynomial.C t * Polynomial.X : Polynomial K)
  val_inv := by
    have hmul : algebraMap (Polynomial K) (Chart012 K t) Polynomial.X *
        (algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t) *
          IsLocalization.Away.invSelf (S := Chart012 K t)
            (Polynomial.C t * Polynomial.X : Polynomial K)) =
        algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t * Polynomial.X) *
          IsLocalization.Away.invSelf (S := Chart012 K t)
            (Polynomial.C t * Polynomial.X : Polynomial K) := by
      rw [map_mul]; ring
    rw [hmul, IsLocalization.Away.mul_invSelf]
  inv_val := by
    have hmul : (algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t) *
          IsLocalization.Away.invSelf (S := Chart012 K t)
            (Polynomial.C t * Polynomial.X : Polynomial K)) *
        algebraMap (Polynomial K) (Chart012 K t) Polynomial.X =
        algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t * Polynomial.X) *
          IsLocalization.Away.invSelf (S := Chart012 K t)
            (Polynomial.C t * Polynomial.X : Polynomial K) := by
      rw [map_mul]; ring
    rw [hmul, IsLocalization.Away.mul_invSelf]

/-- Helper unit `(C t * X)⁻¹` in `Chart012 K t`. -/
noncomputable def unitS012 (K : Type u) [Field K] (t : K) : (Chart012 K t)ˣ where
  val := IsLocalization.Away.invSelf (S := Chart012 K t)
    (Polynomial.C t * Polynomial.X : Polynomial K)
  inv := algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t * Polynomial.X)
  val_inv := by rw [mul_comm, IsLocalization.Away.mul_invSelf]
  inv_val := IsLocalization.Away.mul_invSelf _

/-- Helper multiplicative map `n ↦ u^n` from `Multiplicative ℤ` into a commutative ring. -/
def zpowHom {R : Type u} [CommRing R] (u : Rˣ) : Multiplicative ℤ →* R where
  toFun n := ((u ^ Multiplicative.toAdd n : Rˣ) : R)
  map_one' := by simp
  map_mul' a b := by
    have h : u ^ Multiplicative.toAdd (a * b) =
        u ^ Multiplicative.toAdd a * u ^ Multiplicative.toAdd b := by
      rw [toAdd_mul, zpow_add]
    exact congrArg Units.val h

/-- Restriction `Chart02 → Chart012`: `s ↦ X`, `s⁻¹ ↦ t * (t X)⁻¹`. -/
noncomputable def res02_012 (K : Type u) [Field K] (t : K) : Chart02 K →+* Chart012 K t :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (Polynomial K) (Chart012 K t)).comp Polynomial.C)
    (zpowHom (unitX012 K t)) (fun _ _ => Commute.all _ _)

/-- Restriction `Chart12 → Chart012`: `s' ↦ (t X)⁻¹`, `s'⁻¹ ↦ t X`. -/
noncomputable def res12_012 (K : Type u) [Field K] (t : K) : Chart12 K →+* Chart012 K t :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (Polynomial K) (Chart012 K t)).comp Polynomial.C)
    (zpowHom (unitS012 K t)) (fun _ _ => Commute.all _ _)

/-- Group of Čech 1-cocycles `(g₀₁, g₀₂, g₁₂)` on `{D_+(x), D_+(y), D_+(z)}` satisfying
`g₀₁ * g₁₂ = g₀₂` on `D_+(x y z)`. -/
def ConicCocycle (K : Type u) [Field K] (t : K) :
    Subgroup ((Chart01 K t)ˣ × (Chart02 K)ˣ × (Chart12 K)ˣ) where
  carrier := {g | Units.map (RingHom.id (Chart012 K t)).toMonoidHom g.1 *
    Units.map (res12_012 K t).toMonoidHom g.2.2 =
    Units.map (res02_012 K t).toMonoidHom g.2.1}
  mul_mem' {a b} ha hb := by
    change Units.map _ (a.1 * b.1) * Units.map _ (a.2.2 * b.2.2) = Units.map _ (a.2.1 * b.2.1)
    rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, ha, hb]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change Units.map _ a.1⁻¹ * Units.map _ a.2.2⁻¹ = Units.map _ a.2.1⁻¹
    rw [map_inv, map_inv, map_inv, ← mul_inv, ha]

/-- Subgroup of Čech 1-coboundaries `(u₀ u₁⁻¹, u₀ u₂⁻¹, u₁ u₂⁻¹)`. -/
noncomputable def ConicCoboundary (K : Type u) [Field K] (t : K) : Subgroup (ConicCocycle K t) where
  carrier := {g | ∃ (u₀ : (Chart0 K)ˣ) (u₁ : (Chart1 K)ˣ) (u₂ : (Chart2 K t)ˣ),
    g.1.1 = Units.map (res0_01 K t).toMonoidHom u₀ * (Units.map (res1_01 K t).toMonoidHom u₁)⁻¹ ∧
    g.1.2.1 = Units.map (res0_02 K).toMonoidHom u₀ * (Units.map (res2_02 K t).toMonoidHom u₂)⁻¹ ∧
    g.1.2.2 = Units.map (res1_12 K).toMonoidHom u₁ * (Units.map (res2_12 K t).toMonoidHom u₂)⁻¹}
  one_mem' := ⟨1, 1, 1, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨u₀, u₁, u₂, ha1, ha2, ha3⟩ ⟨v₀, v₁, v₂, hb1, hb2, hb3⟩
    refine ⟨u₀ * v₀, u₁ * v₁, u₂ * v₂, ?_, ?_, ?_⟩
    · change a.1.1 * b.1.1 = _
      rw [ha1, hb1, map_mul, map_mul, mul_inv]
      exact (mul_mul_mul_comm _ _ _ _).symm
    · change a.1.2.1 * b.1.2.1 = _
      rw [ha2, hb2, map_mul, map_mul, mul_inv]
      exact (mul_mul_mul_comm _ _ _ _).symm
    · change a.1.2.2 * b.1.2.2 = _
      rw [ha3, hb3, map_mul, map_mul, mul_inv]
      exact (mul_mul_mul_comm _ _ _ _).symm
  inv_mem' := by
    rintro a ⟨u₀, u₁, u₂, h1, h2, h3⟩
    refine ⟨u₀⁻¹, u₁⁻¹, u₂⁻¹, ?_, ?_, ?_⟩
    · change a.1.1⁻¹ = _; rw [h1, map_inv, map_inv, mul_inv]
    · change a.1.2.1⁻¹ = _; rw [h2, map_inv, map_inv, mul_inv]
    · change a.1.2.2⁻¹ = _; rw [h3, map_inv, map_inv, mul_inv]

/-- Čech Picard group `H¹({D_+(x), D_+(y), D_+(z)}, 𝒪ˣ)` of the conic `Z_t`. -/
abbrev ConicPic (K : Type u) [Field K] (t : K) : Type u :=
  ConicCocycle K t ⧸ ConicCoboundary K t

/-- Subgroup of coboundaries `K[w]ˣ · K[w⁻¹]ˣ` inside `K[w, w⁻¹]ˣ` on `ℙ¹_K`. -/
noncomputable def P1Coboundary (K : Type u) [Field K] : Subgroup (LaurentPolynomial K)ˣ :=
  (Units.map (res0_02 K).toMonoidHom).range ⊔
    (Units.map (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))).toMonoidHom).range

/-- Čech Picard group `H¹({D_+(u), D_+(v)}, 𝒪ˣ)` of `ℙ¹_K`. -/
abbrev P1Pic (K : Type u) [Field K] : Type u :=
  (LaurentPolynomial K)ˣ ⧸ P1Coboundary K

/-- Canonical Veronese parametrization `R_t →ₐ[K] K[u, v]`, `x ↦ t u²`, `y ↦ v²`, `z ↦ u v`. -/
noncomputable def veroneseHom (K : Type u) [Field K] (t : K) :
    ConicRing K t →ₐ[K] MvPolynomial (Fin 2) K :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval
      (![MvPolynomial.C t * MvPolynomial.X 0 ^ 2,
         MvPolynomial.X 1 ^ 2,
         MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K))
    (by
      intro p hp
      change p ∈ conicIdeal K t at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
        (![MvPolynomial.C t * MvPolynomial.X 0 ^ 2,
           MvPolynomial.X 1 ^ 2,
           MvPolynomial.X 0 * MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K)
      change φ ((MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) * q) = 0
      rw [map_mul]
      have h0 : φ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) = 0 := by
        simp only [φ, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, mul_pow, MvPolynomial.algebraMap_eq]
        ring
      rw [h0, zero_mul])

/-- First branch projection `R_0 →ₐ[K] K[x, z]` (`y ↦ 0`). -/
noncomputable def branch0Hom (K : Type u) [Field K] :
    ConicRing K 0 →ₐ[K] MvPolynomial (Fin 2) K :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (![MvPolynomial.X 0, 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K))
    (by
      intro p hp
      change p ∈ conicIdeal K 0 at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [map_mul])

/-- Second branch projection `R_0 →ₐ[K] K[y, z]` (`x ↦ 0`). -/
noncomputable def branch1Hom (K : Type u) [Field K] :
    ConicRing K 0 →ₐ[K] MvPolynomial (Fin 2) K :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K))
    (by
      intro p hp
      change p ∈ conicIdeal K 0 at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [map_mul])

/-- Pullback homomorphism `ConicPic K 0 →* P1Pic K × P1Pic K` to the normalization `ℙ¹ ⊔ ℙ¹`. -/
noncomputable def normPullback (K : Type u) [Field K] :
    ConicPic K 0 →* P1Pic K × P1Pic K :=
  QuotientGroup.lift (ConicCoboundary K 0)
    (MonoidHom.mk'
      (fun g : ConicCocycle K 0 =>
        ((QuotientGroup.mk g.1.2.1 : P1Pic K), (QuotientGroup.mk g.1.2.2 : P1Pic K)))
      (fun _ _ => rfl))
    (by
      rintro g ⟨u₀, u₁, u₂, _, h02, h12⟩
      apply Prod.ext
      · change (QuotientGroup.mk g.1.2.1 : P1Pic K) = 1
        rw [h02, QuotientGroup.eq_one_iff]
        apply Subgroup.mul_mem
        · exact Subgroup.mem_sup_left ⟨u₀, rfl⟩
        · apply Subgroup.inv_mem
          refine Subgroup.mem_sup_right ?_
          let p0 : Chart2 K 0 →+* Polynomial K :=
            Ideal.Quotient.lift _
              (MvPolynomial.eval₂Hom Polynomial.C (![Polynomial.X, 0] : Fin 2 → Polynomial K))
              (by
                intro p hp; rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp)
          refine ⟨Units.map p0.toMonoidHom u₂, ?_⟩
          apply Units.ext
          have hl : (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))).comp p0 =
              res2_02 K 0 := by
            apply Ideal.Quotient.ringHom_ext
            apply MvPolynomial.ringHom_ext
            · intro c; simp [p0, res2_02]
            · intro i; fin_cases i <;> simp [p0, res2_02]
          exact congrArg (fun f : Chart2 K 0 →+* LaurentPolynomial K => f u₂.1) hl
      · change (QuotientGroup.mk g.1.2.2 : P1Pic K) = 1
        rw [h12, QuotientGroup.eq_one_iff]
        apply Subgroup.mul_mem
        · exact Subgroup.mem_sup_left ⟨u₁, rfl⟩
        · apply Subgroup.inv_mem
          refine Subgroup.mem_sup_right ?_
          let p1 : Chart2 K 0 →+* Polynomial K :=
            Ideal.Quotient.lift _
              (MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial K))
              (by
                intro p hp; rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp)
          refine ⟨Units.map p1.toMonoidHom u₂, ?_⟩
          apply Units.ext
          have hl : (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))).comp p1 =
              res2_12 K 0 := by
            apply Ideal.Quotient.ringHom_ext
            apply MvPolynomial.ringHom_ext
            · intro c; simp [p1, res2_12]
            · intro i; fin_cases i <;> simp [p1, res2_12]
          exact congrArg (fun f : Chart2 K 0 →+* LaurentPolynomial K => f u₂.1) hl)

theorem main :
    ∀ (K : Type u) [Field K],
      (∀ t : K,
        Nonempty ((ConicRing K t ⧸
            Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) : ConicRing K t) - 1}) ≃ₐ[K]
          Chart0 K) ∧
        Nonempty ((ConicRing K t ⧸
            Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) : ConicRing K t) - 1}) ≃ₐ[K]
          Chart1 K) ∧
        Nonempty ((ConicRing K t ⧸
            Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2) : ConicRing K t) - 1}) ≃ₐ[K]
          Chart2 K t) ∧
        Subsingleton (CommRing.Pic (Chart0 K)) ∧
        Subsingleton (CommRing.Pic (Chart1 K)) ∧
        Subsingleton (CommRing.Pic (Chart2 K t))) ∧
      Nonempty (P1Pic K ≃* Multiplicative ℤ) ∧
      (∀ t : K, t ≠ 0 →
        Function.Injective (veroneseHom K t) ∧
        Nonempty (ConicPic K t ≃* P1Pic K) ∧
        Nonempty (ConicPic K t ≃* Multiplicative ℤ)) ∧
      (Function.Surjective (branch0Hom K) ∧
        Function.Surjective (branch1Hom K) ∧
        RingHom.ker (branch0Hom K).toRingHom ⊓ RingHom.ker (branch1Hom K).toRingHom = ⊥ ∧
        Function.Bijective (normPullback K) ∧
        Nonempty (ConicPic K 0 ≃* Multiplicative (ℤ × ℤ))) ∧
      (∀ t : K, t ≠ 0 →
        (¬ ∃ φ : ConicPic K 0 →* ConicPic K t, Function.Injective φ) ∧
        IsEmpty (ConicPic K 0 ≃* ConicPic K t)) := by
  sorry

end OMA.S_mo_108434
