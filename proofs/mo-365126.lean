import OMAStatements.S_mo_365126
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Reduced

open OMA.S_mo_365126
open Polynomial

namespace OMA.P_mo_365126

lemma field_separation (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [IsReduced A] (a : A)
    (h : ∀ (L : Type) [Field L] [Algebra k L], ∀ x : A →ₐ[k] L, x a = 0) :
    a = 0 := by
  have ha : a ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    letI : I.IsPrime := hI
    exact Ideal.algebraMap_residueField_eq_zero.mp
      (h I.ResidueField (IsScalarTower.toAlgHom k A I.ResidueField))
  simpa [nilradical_eq_zero] using ha

lemma closed_separation (k K A : Type) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [CommRing A] [Algebra k A] [IsReduced A]
    [Algebra.FiniteType k A] (a : A) (h : ∀ x : A →ₐ[k] K, x a = 0) :
    a = 0 := by
  letI := isJacobsonRing_of_finiteType (A := k) (B := A)
  have ha : a ∈ nilradical A := by
    rw [nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro I hI
    letI : I.IsMaximal := hI.2
    letI : Field (A ⧸ I) := Ideal.Quotient.field I
    letI : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
    let e : (A ⧸ I) →ₐ[k] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    change e (Ideal.Quotient.mk I a) = e 0
    simpa only [map_zero, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using
      h (e.comp (Ideal.Quotient.mkₐ k I))
  simpa [nilradical_eq_zero] using ha

lemma trunc_pow (k : Type) [Field k] (n : ℕ) :
    (truncPolyMk k n X) ^ n = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma trunc_ne (k : Type) [Field k] (n : ℕ) (hn : 1 < n) :
    truncPolyMk k n X ≠ 0 := by
  intro h
  have hd : (X : Polynomial k) ^ n ∣ X :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hc := Polynomial.X_pow_dvd_iff.mp hd 1 hn
  simpa using hc

lemma trunc_point_zero (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ)
    (x : TruncPoly k n →ₐ[k] L) : x (truncPolyMk k n X) = 0 := by
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow, trunc_pow, map_zero]

lemma counit_X (k : Type) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    truncPolyCounit k hn (truncPolyMk k n X) = 0 := by
  simp [truncPolyMk, truncPolyCounit]

lemma frac_no_point (k : Type) [Field k] :
    IsEmpty (FractionRing (Polynomial k) →ₐ[k] k) := by
  constructor
  intro x
  let i : Polynomial k →ₐ[k] FractionRing (Polynomial k) :=
    IsScalarTower.toAlgHom k (Polynomial k) _
  let f := x.comp i
  have hf : Function.Injective f := x.injective.comp (IsFractionRing.injective _ _)
  have h : f (X - C (f X)) = 0 := by
    rw [map_sub, ← Polynomial.algebraMap_eq, f.commutes]
    simp
  exact Polynomial.X_sub_C_ne_zero (f X) (hf (h.trans (map_zero f).symm))

end OMA.P_mo_365126

open OMA.P_mo_365126

theorem OMA.solution : type_of% @OMA.S_mo_365126.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B _ _ _ _ _ φ ψ
    constructor
    · rintro rfl L _ _ x
      rfl
    · intro h
      ext b
      apply sub_eq_zero.mp
      apply field_separation k A
      intro L _ _ x
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun (h L x) b
  · intro k K _ _ _ _ A B _ _ _ _ _ _ φ ψ
    constructor
    · rintro rfl x
      rfl
    · intro h
      ext b
      apply sub_eq_zero.mp
      apply closed_separation k K A
      intro x
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun (h x) b
  · intro k K _ _ _ _ A B _ _ _ _ _ _ φ
    have hz (b : B) : (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔
        b ∈ RingHom.ker φ.toRingHom := by
      constructor
      · exact closed_separation k K A (φ b)
      · intro hb x
        change φ b = 0 at hb
        rw [hb, map_zero]
    exact ⟨hz, fun y => ⟨fun h b hb => h ((hz b).mp hb),
      fun h b hb => h b ((hz b).mpr hb)⟩⟩
  · intro k _ p hp _
    dsimp only
    have htwo : 1 < p := hp.out.one_lt
    constructor
    · intro h
      have he := AlgHom.congr_fun h (truncPolyMk k p X)
      exact trunc_ne k p htwo (by simpa [truncPolyTrivial, counit_X] using he)
    · intro L _ _ x
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change x (truncPolyMk k p X) = x (truncPolyTrivial k _ (truncPolyMk k p X))
      simp [truncPolyTrivial, counit_X, trunc_point_zero]
  · intro k _
    dsimp only
    constructor
    · intro h
      have he := AlgHom.congr_fun h (X : Polynomial k)
      exact trunc_ne k 2 (by decide) (by simpa using he.symm)
    · intro L _ _ x
      apply Polynomial.algHom_ext
      simp [trunc_point_zero]
  · intro k _ _
    have h := frac_no_point k
    let i : Polynomial k →ₐ[k] FractionRing (Polynomial k) :=
      IsScalarTower.toAlgHom k (Polynomial k) _
    refine ⟨h, i, Polynomial.aeval 0, ?_, fun x => (h.false x).elim⟩
    intro he
    have hx := AlgHom.congr_fun he (X : Polynomial k)
    have hx' : algebraMap (Polynomial k) (FractionRing (Polynomial k)) X = 0 := by
      simpa [i] using hx
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial k)
      (FractionRing (Polynomial k))) (hx'.trans (map_zero _).symm))
  · intro k _ _ p hp _
    have hpos : 0 < p := hp.out.pos
    have htwo : 1 < p := hp.out.one_lt
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro R _ _ x y
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Subsingleton.elim _ _
      · letI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
        simp [gaPointVal, frobGaComorphism, add_pow_char]
    · intro x y h
      apply Polynomial.algHom_ext
      apply frobenius_inj k p
      change x X ^ p = y X ^ p
      simpa [frobGaComorphism] using AlgHom.congr_fun h X
    · intro y
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y X) hpos
      refine ⟨Polynomial.aeval z, Polynomial.algHom_ext ?_⟩
      simpa [frobGaComorphism] using hz
    · intro h
      obtain ⟨f, hf⟩ := h X
      have hd := congrArg natDegree hf
      change natDegree (aeval (X ^ p) f) = natDegree (X : Polynomial k) at hd
      rw [← comp_eq_aeval, natDegree_comp, natDegree_X_pow, natDegree_X] at hd
      have hpdiv : p ∣ 1 := ⟨f.natDegree, hd.symm.trans (Nat.mul_comm _ _)⟩
      have := Nat.le_of_dvd (by decide : 0 < 1) hpdiv
      omega
    · intro h
      let f : Polynomial k →ₐ[k] TruncPoly k p := Polynomial.aeval 0
      have he : f.comp (frobGaComorphism k p) =
          (truncPolyMk k p).comp (frobGaComorphism k p) := by
        apply Polynomial.algHom_ext
        simp [f, frobGaComorphism, zero_pow hpos.ne', trunc_pow]
      have hx := AlgHom.congr_fun (h he) (X : Polynomial k)
      exact trunc_ne k p htwo (by simpa [f] using hx.symm)
