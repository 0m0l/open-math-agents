import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3

/-!
# The relative zeta factorization of an abelian CM field

The three arithmetic inputs are a cyclotomic embedding, the description and
conductor product of the primitive odd characters of its Galois quotient, and
the Euler coefficients at the powers of each rational prime. Primes dividing
the cyclotomic level are included.

The analytic step uses Dirichlet convolution. The norm counts are multiplicative:
if m and n are coprime and I has norm mn, its factors are I+(m) and I+(n).
The ideal-count asymptotic gives absolute convergence on the open half-plane.

References: L. C. Washington, Introduction to Cyclotomic Fields, Chapter 3
and Theorem 4.3; A. V. Sutherland, MIT 18.785, Lectures 19–20.
Credit: @rautej1
-/

/- Multiplicativity of the number of ideals of prescribed positive norm. -/
namespace OMA.SawinAbelian
open NumberField
open scoped NumberField

private theorem components {m n j k d : ℕ} (cop : m.Coprime n) (eq : j*k=m*n)
    (hj : j ∣ m^d) (hk : k ∣ n^d) : j=m ∧ k=n := by
  have jn : j.Coprime n := (cop.pow_left d).coprime_dvd_left hj
  have km : k.Coprime m := (cop.symm.pow_left d).coprime_dvd_left hk
  constructor
  · apply Nat.dvd_antisymm
    · apply jn.dvd_of_dvd_mul_right
      rw [← eq]
      exact dvd_mul_right _ _
    · apply km.symm.dvd_of_dvd_mul_right
      rw [eq]
      exact dvd_mul_right _ _
  · apply Nat.dvd_antisymm
    · apply km.dvd_of_dvd_mul_left
      rw [← eq]
      exact dvd_mul_left _ _
    · apply jn.symm.dvd_of_dvd_mul_left
      rw [eq]
      exact dvd_mul_left _ _

theorem coprime_ideal_norm_count (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (cop : m.Coprime n) :
    Nat.card {I : Ideal (𝓞 K) // I.absNorm=m*n} =
      Nat.card {I : Ideal (𝓞 K) // I.absNorm=m} * Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} := by
  let A := Ideal.span {(m:𝓞 K)}
  let B := Ideal.span {(n:𝓞 K)}
  have ab : A ⊔ B = ⊤ := ((Ideal.isCoprime_span_singleton_iff _ _).mpr cop.cast).sup_eq
  have normA : A.absNorm=m^(Module.finrank ℤ (𝓞 K)) := Ideal.absNorm_span_natCast _
  have normB : B.absNorm=n^(Module.finrank ℤ (𝓞 K)) := Ideal.absNorm_span_natCast _
  have sp (I : Ideal (𝓞 K)) (h : I.absNorm=m*n) : (I ⊔ A)*(I ⊔ B)=I := by
    have abI : A*B ≤ I := by
      rw [show A=Ideal.span {(m:𝓞 K)} from rfl,show B=Ideal.span {(n:𝓞 K)} from rfl,
        Ideal.span_singleton_mul_span_singleton,← Nat.cast_mul,← h]
      exact I.span_singleton_absNorm_le
    apply le_antisymm
    · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
      exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right abI)
    · calc
        I = I*(A ⊔ B) := by rw [ab,Ideal.mul_top]
        _ = A*I ⊔ I*B := by rw [Ideal.mul_sup,mul_comm I A]
        _ ≤ (I ⊔ A)*(I ⊔ B) := sup_le
          (mul_le_mul' le_sup_right le_sup_left) (mul_le_mul' le_sup_left le_sup_right)
  have vals (I : Ideal (𝓞 K)) (h : I.absNorm=m*n) :
      (I ⊔ A).absNorm=m ∧ (I ⊔ B).absNorm=n := by
    apply components cop (d:=Module.finrank ℤ (𝓞 K))
    · rw [← map_mul,sp I h,h]
    · rw [← normA]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    · rw [← normB]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  let e : {I : Ideal (𝓞 K) // I.absNorm=m*n} ≃
      {I : Ideal (𝓞 K) // I.absNorm=m} × {I : Ideal (𝓞 K) // I.absNorm=n} :=
    { toFun := fun I => (⟨I.1⊔A,(vals I.1 I.2).1⟩,⟨I.1⊔B,(vals I.1 I.2).2⟩)
      invFun := fun v => ⟨v.1.1*v.2.1,by rw [map_mul,v.1.2,v.2.2]⟩
      left_inv := fun I => Subtype.ext (sp I.1 I.2)
      right_inv := by
        rintro ⟨⟨J,hJ⟩,⟨H,hH⟩⟩
        have aJ : A ≤ J := by simpa [A,hJ] using J.span_singleton_absNorm_le
        have bH : B ≤ H := by simpa [B,hH] using H.span_singleton_absNorm_le
        have aH : A ⊔ H = ⊤ := top_unique (ab ▸ sup_le_sup_left bH A)
        have bJ : B ⊔ J = ⊤ := top_unique ((sup_comm A B ▸ ab) ▸ sup_le_sup_left aJ B)
        apply Prod.ext
        · apply Subtype.ext
          change J*H ⊔ A = J
          rw [sup_comm,Ideal.sup_mul_eq_of_coprime_right aH,sup_eq_right.mpr aJ]
        · apply Subtype.ext
          change J*H ⊔ B = H
          rw [sup_comm,Ideal.sup_mul_eq_of_coprime_left bJ,sup_eq_right.mpr bH] }
  rw [← Nat.card_prod]
  exact Nat.card_congr e

end OMA.SawinAbelian

/- From prime-power Artin coefficient identities to equality of all L-series for Re(s)>1. -/
namespace OMA.SawinAbelian
open NumberField Ideal Filter Finset Asymptotics
open scoped NumberField Topology

theorem normCounts_multiplicative (K : Type*) [Field K] [NumberField K] :
    ((toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ)))).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [toArithmeticFunction]
  · intro m n hm hn cop
    simpa [toArithmeticFunction,hm,hn,mul_ne_zero hm hn] using
      congrArg (Nat.cast (R:=ℂ)) (coprime_ideal_norm_count K cop)

theorem charCoeffs_multiplicative {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ((toArithmeticFunction (fun n : ℕ => χ n))).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [toArithmeticFunction]
  · intro m n hm hn _
    simp [toArithmeticFunction,hm,hn,mul_ne_zero hm hn]

set_option maxHeartbeats 650000 in
theorem dedekind_hasSum {K : Type*} [Field K] [NumberField K] {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum ((toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ)))) s (dedekindZeta K s) := by
  let a (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // I.absNorm=n}
  have limit : ∃ c : ℝ, Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n,a k)/(n:ℝ)) atTop (𝓝 c) := by
    refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr ?_⟩
    intro n
    simp only [Function.comp_apply, Nat.cast_le, a, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  obtain ⟨c,lim⟩ := limit
  have growth : (fun n => ∑ k ∈ Icc 1 n,a k) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
    apply isBigO_of_div_tendsto_nhds _ c lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Nat.ne_of_gt hn]
  have conv : LSeriesSummable (fun n => (a n : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (r:=1) (by simpa using growth)
      (fun n => Nat.cast_nonneg _) zero_le_one hs
  have e : ∀ {n : ℕ}, n ≠ 0 → (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ))) n = (a n : ℂ) := by
    intro n hn
    simp [a,toArithmeticFunction,hn]
  have hc : LSeriesHasSum (fun n => (a n : ℂ)) s (dedekindZeta K s) := by
    simpa [a,NumberField.dedekindZeta] using conv.LSeriesHasSum
  exact (LSeriesHasSum_congr s _ e).mpr hc

set_option maxHeartbeats 600000 in
theorem dedekind_identity_of_prime_powers
    (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] {d : ℕ}
    (m : Fin d → ℕ) (χ : (i : Fin d) → DirichletCharacter ℂ (m i + 2))
    (localEq : ∀ p v : ℕ, Nat.Prime p →
      (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ))) (p^v) = ((toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ))) * ∏ i, (toArithmeticFunction (fun n : ℕ => χ i n))) (p^v))
    {s : ℂ} (hs : 1<s.re) :
    dedekindZeta K s = dedekindZeta F s * ∏ i, (χ i).LFunction s := by
  have coeff : (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ))) = (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ))) * ∏ i, (toArithmeticFunction (fun n : ℕ => χ i n)) :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (normCounts_multiplicative K) _
      ((normCounts_multiplicative F).mul (ArithmeticFunction.isMultiplicative_finsetProd _ _
        (fun i _ => charCoeffs_multiplicative _)))).mpr localEq
  have sum (S : Finset (Fin d)) : LSeriesHasSum
      (((toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ))) * ∏ i ∈ S,(toArithmeticFunction (fun n : ℕ => χ i n))) : ArithmeticFunction ℂ) s
      (dedekindZeta F s * ∏ i ∈ S,(χ i).LFunction s) := by
    induction S using Finset.induction_on with
    | empty => simpa using (dedekind_hasSum (K:=F) hs)
    | @insert i S hi ih =>
      have char : LSeriesHasSum ((toArithmeticFunction (fun n : ℕ => χ i n))) s ((χ i).LFunction s) := by
        rw [(χ i).LFunction_eq_LSeries hs]
        apply (LSeriesHasSum_congr s _ (fun {n} hn => ?_)).mpr ((χ i).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
        simp [toArithmeticFunction,hn]
      simp only [Finset.prod_insert hi]
      convert ArithmeticFunction.LSeriesHasSum_mul ih char using 1 <;> ac_rfl
  have hk := (dedekind_hasSum (K:=K) hs).LSeries_eq
  rw [coeff] at hk
  exact hk.symm.trans (sum Finset.univ).LSeries_eq

end OMA.SawinAbelian

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3_H1_R1

open NumberField Filter
open scoped NumberField Topology

/-- Kronecker–Weber for the abelian CM fields of real degree at least two. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    2 ≤ Module.finrank ℚ (maximalRealSubfield K) → IsAbelianGalois ℚ K →
      ∃ n : ℕ, Nonempty (K →ₐ[ℚ] CyclotomicField (n+1) ℚ)

/-- The full family of primitive odd characters factoring through the embedded
field, with the conductor–discriminant product for the CM quotient. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    2 ≤ d → ∀ (n : ℕ) (ι : K →ₐ[ℚ] CyclotomicField (n+1) ℚ),
      ∃ ζ : CyclotomicField (n+1) ℚ, IsPrimitiveRoot ζ (n+1) ∧
      let E := CyclotomicField (n+1) ℚ
      let belongs := fun ψ : DirichletCharacter ℂ (n+1) =>
        ψ.Odd ∧ ∀ (σ : E ≃ₐ[ℚ] E) (a : (ZMod (n+1))ˣ), (∀ x : K, σ (ι x)=ι x) →
          σ ζ = ζ ^ (a : ZMod (n+1)).val → ψ (a : ZMod (n+1))=1
      ∃ (m : Fin d → ℕ) (χ : (i : Fin d) → DirichletCharacter ℂ (m i + 2))
        (divides : ∀ i, m i + 2 ∣ n+1),
        (∀ i, (χ i).IsPrimitive) ∧
        Function.Injective (fun i => DirichletCharacter.changeLevel (divides i) (χ i)) ∧
        (∀ ψ, (∃ i, DirichletCharacter.changeLevel (divides i) (χ i)=ψ) ↔ belongs ψ) ∧
        (∏ i, ((m i + 2 : ℕ) : ℝ)) = |(discr K : ℝ)| / |(discr F : ℝ)|

/-- Equality of local Euler coefficients for powers of each rational prime,
for the same odd family. The products of arithmetic functions are Dirichlet convolution. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    2 ≤ d → ∀ (n : ℕ) (ι : K →ₐ[ℚ] CyclotomicField (n+1) ℚ),
      ∀ ζ : CyclotomicField (n+1) ℚ, IsPrimitiveRoot ζ (n+1) →
      let E := CyclotomicField (n+1) ℚ
      let belongs := fun ψ : DirichletCharacter ℂ (n+1) =>
        ψ.Odd ∧ ∀ (σ : E ≃ₐ[ℚ] E) (a : (ZMod (n+1))ˣ), (∀ x : K, σ (ι x)=ι x) →
          σ ζ = ζ ^ (a : ZMod (n+1)).val → ψ (a : ZMod (n+1))=1
      ∀ (m : Fin d → ℕ) (χ : (i : Fin d) → DirichletCharacter ℂ (m i + 2))
        (divides : ∀ i, m i + 2 ∣ n+1),
        (∀ i, (χ i).IsPrimitive) →
        Function.Injective (fun i => DirichletCharacter.changeLevel (divides i) (χ i)) →
        (∀ ψ, (∃ i, DirichletCharacter.changeLevel (divides i) (χ i)=ψ) ↔ belongs ψ) →
        ∀ p v : ℕ, Nat.Prime p →
          toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ)) (p^v) =
            (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ)) *
              ∏ i, toArithmeticFunction (fun n : ℕ => χ i n)) (p^v)

theorem main : H1 → H2 → H3 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3.H1 := by
  intro embed conductors euler K _ _ _
  dsimp only
  intro hd abelian
  obtain ⟨n,⟨ι⟩⟩ := embed K hd abelian
  obtain ⟨ζ,hζ,m,χ,divides,primitive,distinct,complete,disc⟩ := conductors K hd n ι
  refine ⟨m,χ,?_,disc,?_⟩
  · intro i trivial
    have h := primitive i
    rw [trivial,DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] at h
    omega
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact SawinAbelian.dedekind_identity_of_prime_powers (maximalRealSubfield K) K m χ
      (euler K hd n ι ζ hζ m χ divides primitive distinct complete) (by simpa using hs : 1<(s:ℂ).re)

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3_H1_R1
