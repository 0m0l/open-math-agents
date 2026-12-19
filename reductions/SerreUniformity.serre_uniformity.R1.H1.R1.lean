import OMAReductions.R_SerreUniformity_serre_uniformity_R1
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic


/-! The non-split Cartan alternative in the mod-p classification and divisibility
of geometric points give the fourth alternative in the basis-free classification. -/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1

open scoped Classical

open CategoryTheory

theorem extendTorsionHom (A : Type*) [AddCommGroup A] [DivisibleBy A ℤ]
    (T : AddSubgroup A) (f : T →+ A) : ∃ g : A →+ A, ∀ t : T, g t = f t := by
  let i := AddCommGrpCat.ofHom T.subtype
  let h := AddCommGrpCat.ofHom f
  have : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr Subtype.val_injective
  refine ⟨(Injective.factorThru h i).hom, ?_⟩
  intro t
  exact congrArg (fun k : AddCommGrpCat.of T ⟶ AddCommGrpCat.of A => k.hom t)
    (Injective.comp_factorThru h i)

theorem transportCartanOperator (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (u : K) (n : F) (hu : u ≠ 0)
    (hn : algebraMap F K n = u^2) (hs : σ u = -u) (h2 : (2 : K) ≠ 0) : ¬ IsSquare n := by
  rintro ⟨x, hx⟩
  have he : (algebraMap F K x)^2 = u^2 := by
    rw [← hn, hx, map_mul, pow_two]
  have hfix : σ (algebraMap F K x) = algebraMap F K x := σ.commutes x
  have hEq : σ u = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi | hi
    · rwa [hi] at hfix
    · have hneg : u = -algebraMap F K x := by rw [hi, neg_neg]
      rw [hneg, map_neg, hfix]
  have hsum : u + u = 0 := by
    calc
      u + u = σ u + u := congrArg (fun a : K => a + u) hEq.symm
      _ = 0 := by rw [hs, neg_add_cancel]
  have hz : (2 : K) * u = 0 := by simpa only [two_mul] using hsum
  exact hu ((mul_eq_zero.mp hz).resolve_left h2)

theorem signedMultiplication (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (u a : K) (hs : σ u = -u) :
    (∀ x : K, a*(u*x) = u*(a*x)) ∧
      (∀ x : K, a*σ (u*x) = -(u*(a*σ x))) := by
  constructor
  · intro x
    ring
  · intro x
    rw [map_mul, hs]
    ring

theorem traceZeroOperator (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (hvol : ∀ x, σ (σ x) = x) (hneq : ∃ x, σ x ≠ x)
    (hfixed : ∀ z, σ z = z → ∃ n : F, algebraMap F K n = z)
    (h2 : (2 : K) ≠ 0) :
    ∃ (u : K) (n : F), u ≠ 0 ∧ σ u = -u ∧ algebraMap F K n = u^2 ∧ ¬ IsSquare n := by
  obtain ⟨x, hx⟩ := hneq
  let u := x - σ x
  have hu : u ≠ 0 := sub_ne_zero.mpr hx.symm
  have hs : σ u = -u := by simp [u, hvol]
  have hu2 : σ (u^2) = u^2 := by rw [map_pow, hs, neg_sq]
  obtain ⟨n, hn⟩ := hfixed _ hu2
  exact ⟨u, n, hu, hs, hn, transportCartanOperator F K σ u n hu hn hs h2⟩

theorem extendTorsionSquare (A : Type*) [AddCommGroup A] [DivisibleBy A ℤ]
    (T : AddSubgroup A) (f : T →+ T) (n : ℤ)
    (hf : ∀ t : T, f (f t) = n • t) :
    ∃ g : A →+ A, (∀ t : T, g t = f t) ∧
      ∀ a ∈ T, g a ∈ T ∧ g (g a) = n • a := by
  obtain ⟨g, hg⟩ := extendTorsionHom A T (T.subtype.comp f)
  have he (t : T) : g t = f t := hg t
  refine ⟨g, he, ?_⟩
  intro a ha
  let t : T := ⟨a, ha⟩
  change g (t : A) ∈ T ∧ g (g (t : A)) = n • (t : A)
  rw [he t, he (f t), hf t]
  exact ⟨(f t).property, rfl⟩

theorem galoisFieldTraceZero (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    let K := GaloisField p 2
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
    ∃ (u : K) (n : ZMod p), u ≠ 0 ∧ σ u = -u ∧ algebraMap (ZMod p) K n = u^2 ∧
      ¬ IsSquare n := by
  let K := GaloisField p 2
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hdim : Module.finrank (ZMod p) K = 2 := GaloisField.finrank p (by decide)
  have ho : orderOf σ = 2 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) K).trans hdim
  have hσ2 : σ^2 = 1 := by
    calc
      σ^2 = σ^(orderOf σ) := congrArg (fun d : ℕ => σ^d) ho.symm
      _ = 1 := pow_orderOf_eq_one σ
  have hvol (x : K) : σ (σ x) = x := by
    simpa [pow_two] using (DFunLike.congr_fun hσ2 x)
  have hneq : ∃ x, σ x ≠ x := by
    by_contra! h
    have he : σ = 1 := DFunLike.ext _ _ h
    rw [he, orderOf_one] at ho
    exact (by decide : (1:ℕ) ≠ 2) ho
  have hfixed (z : K) (hz : σ z = z) : ∃ n : ZMod p, algebraMap (ZMod p) K n = z := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed z).mpr
    intro τ
    obtain ⟨i, hi⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).surjective τ
    change σ ^ (i : ℕ) = τ at hi
    have hi2 : (i : ℕ) < 2 := i.isLt.trans_le hdim.le
    have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hcases with h | h
    · simp [← hi, h]
    · simpa [← hi, h] using hz
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp) hdvd
  exact traceZeroOperator (ZMod p) K σ hvol hneq hfixed h2

-- Zywina, arXiv:1508.07660, Theorem 1.11, for primes greater than 37.
-- A matrix in the normalizer is multiplication or multiplication after Frobenius.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, ∀ hp : p.Prime, 37 < p →
      letI : Fact p.Prime := ⟨hp⟩
      let A := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
      let T := AddSubgroup.torsionBy A (p : ℤ)
      let K := GaloisField p 2
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
      SerreUniformity.HasFullTorsionAction E p ∨
      ∃ e : T ≃+ K, ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∃ a : K,
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * e P) ∨
          (∀ P Q : T, WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P.val = Q.val →
            e Q = a * σ (e P))

-- Surjectivity of multiplication by a nonzero integer on geometric points.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    Nonempty (DivisibleBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ)

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1.H1 := by
  intro h1 h2 E _ hcm p hp hp37
  have : Fact p.Prime := ⟨hp⟩
  let A := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
  let T := AddSubgroup.torsionBy A (p : ℤ)
  let K := GaloisField p 2
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  rcases h1 E hcm p hp hp37 with hfull | ⟨e, hnorm⟩
  · exact Or.inl hfull
  · have : DivisibleBy A ℤ := Classical.choice (h2 E)
    obtain ⟨u, nF, _, huσ, hnF, hnonsq⟩ := galoisFieldTraceZero p (by omega)
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective nF
    have hnK : (n : K) = u^2 := by rw [← hnF, ← hn, map_intCast]
    let m : K →+ K := ⟨⟨fun x => u*x, mul_zero u⟩, mul_add u⟩
    let f : T →+ T := (e.symm.toAddMonoidHom.comp m).comp e.toAddMonoidHom
    have he (P : T) : e (f P) = u * e P := by simp [f, m]
    have hf (P : T) : f (f P) = n • P := by
      apply e.injective
      rw [he, he, map_zsmul, zsmul_eq_mul, hnK]
      ring
    obtain ⟨φ, hφ, hφSq⟩ := extendTorsionSquare A T f n hf
    refine Or.inr (Or.inr (Or.inr ⟨φ, n, ?_, hφSq, ?_⟩))
    · rwa [hn]
    intro g
    let ρ := WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom
    have ht (P : T) : ρ P.val ∈ T := by
      have hP : (p : ℤ) • P.val = 0 := P.property
      change (p : ℤ) • ρ P.val = 0
      rw [← map_zsmul, hP, map_zero]
    obtain ⟨a, ha | ha⟩ := hnorm g
    · left
      intro P hP
      let x : T := ⟨P, hP⟩
      let y : T := ⟨ρ x.val, ht x⟩
      let z : T := ⟨ρ (f x).val, ht (f x)⟩
      have hz : z = f y := by
        apply e.injective
        rw [ha (f x) z rfl, he, he, ha x y rfl]
        ring
      change ρ (φ x.val) = φ y.val
      rw [hφ x, hφ y]
      exact congrArg Subtype.val hz
    · right
      intro P hP
      let x : T := ⟨P, hP⟩
      let y : T := ⟨ρ x.val, ht x⟩
      let z : T := ⟨ρ (f x).val, ht (f x)⟩
      have hz : z = - f y := by
        apply e.injective
        rw [ha (f x) z rfl, map_neg, he, he, ha x y rfl]
        exact (signedMultiplication (ZMod p) K σ u a huσ).2 (e x)
      change ρ (φ x.val) = -φ y.val
      rw [hφ x, hφ y]
      exact congrArg Subtype.val hz

end OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1
