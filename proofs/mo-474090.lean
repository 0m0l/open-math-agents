import OMAStatements.S_mo_474090
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

open scoped ContDiff Manifold

/-!
# Disproof of MathOverflow 474090

We construct a `4`-dimensional complex affine symplectic variety `(X, σ)` with terminal
singularities — the quotient `X = ℂ⁴ / {±1}` realized via its Veronese/rank-at-most-one embedding
`q : ℂ⁴ → ℂ¹⁶`, `q(x)_{ij} = x_i x_j`, carrying the holomorphic symplectic form `σ` descended from
`dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `X^reg = X \ {0}` — together with its strong log resolution
`π : X̃ = Bl₀(X) ≅ Tot(O_{ℙ³}(-2)) → X` whose single smooth exceptional divisor `E ≅ ℙ³` has
strictly positive discrepancy (`σ̃^∧2` vanishes along `E`), and prove that no analytic open
neighborhood `U` of `0 ∈ X` embeds as a closed complex-analytic subvariety of any smooth
holomorphic symplectic manifold `(U', σ')` with `σ'|_{U^reg} = σ|_{U^reg}`: for any local
holomorphic chart extension `H` of `i` around `0`, the composite `F = H ∘ q` is even, so
`DF(0) = 0`, forcing `((i ∘ q)* σ')_x(e₀, e₁) → 0` as `x → 0` whereas `(q* σ)_x(e₀, e₁) = 1`.
-/

namespace Mathoverflow474090

open OMA.S_mo_474090

/-- Canonical equivalence `(Fin 4 × Fin 4) ≃ Fin 16`. -/
def idxEquiv : Fin 4 × Fin 4 ≃ Fin 16 :=
  finProdFinEquiv

/-- Flatten `(i, j) : Fin 4 × Fin 4` into `Fin 16`. -/
def idx (i j : Fin 4) : Fin 16 :=
  idxEquiv (i, j)

/-- The `ℂ`-algebra homomorphism `ℂ[z_{ij}] → ℂ[x₀, x₁, x₂, x₃]` sending `z_{ij} ↦ x_i x_j`. -/
noncomputable def veroneseHom : MvPolynomial (Fin 16) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval fun k : Fin 16 =>
    MvPolynomial.X (idxEquiv.symm k).1 * MvPolynomial.X (idxEquiv.symm k).2

lemma veroneseHom_X (i j : Fin 4) :
    veroneseHom (MvPolynomial.X (idx i j)) = MvPolynomial.X i * MvPolynomial.X j := by
  simp [veroneseHom, idx]

/-- The defining ideal `I = ker(veroneseHom) ⊆ ℂ[z₀, …, z₁₅]` of `X = ℂ⁴ / {±1}`. -/
noncomputable def quotIdeal : Ideal (MvPolynomial (Fin 16) ℂ) :=
  RingHom.ker veroneseHom.toRingHom

/-- The negation involution `x_i ↦ -x_i` on `ℂ[x₀, x₁, x₂, x₃]`. -/
noncomputable def negPolyHom : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval fun i : Fin 4 => -MvPolynomial.X i

lemma negPolyHom_monomial (d : Fin 4 →₀ ℕ) (c : ℂ) :
    negPolyHom (MvPolynomial.monomial d c) =
      ((-1 : ℂ) ^ (∑ i : Fin 4, d i)) • MvPolynomial.monomial d c := by
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  simp only [negPolyHom, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one]
  have hprod : (∏ x ∈ d.support, (-MvPolynomial.X x : MvPolynomial (Fin 4) ℂ) ^ d x) =
      (∏ x ∈ d.support, (-1 : MvPolynomial (Fin 4) ℂ) ^ d x) *
        ∏ x ∈ d.support, (MvPolynomial.X x : MvPolynomial (Fin 4) ℂ) ^ d x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← mul_pow, neg_one_mul]
  simp only [Finsupp.prod]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ x ∈ d.support, d x) = ∑ i : Fin 4, d i :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsum]
  have hpow : ((-1 : MvPolynomial (Fin 4) ℂ) ^ ∑ i : Fin 4, d i) =
      MvPolynomial.C ((-1 : ℂ) ^ ∑ i : Fin 4, d i) := by
    rw [map_pow, map_neg, map_one]
  rw [hpow, MvPolynomial.smul_eq_C_mul]
  simp only [MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul, ← smul_assoc, smul_eq_mul,
    mul_comm c]

lemma exists_ne_zero_of_sum_ne_zero {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i ≠ 0) : ∃ i ∈ s, f i ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h (Finset.sum_eq_zero hall)

lemma monomial_mem_veroneseRange :
    ∀ (m : ℕ) (d : Fin 4 →₀ ℕ), (∑ i : Fin 4, d i) = 2 * m →
      MvPolynomial.monomial d (1 : ℂ) ∈ veroneseHom.range
  | 0, d, hd => by
    have hd0 : d = 0 := by
      ext i
      have h0 : ∑ j : Fin 4, d j = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    rw [hd0]
    exact ⟨1, map_one veroneseHom⟩
  | m + 1, d, hd => by
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := d) (by omega)
    by_cases hi2 : 2 ≤ d i
    · let d' : Fin 4 →₀ ℕ := d - Finsupp.single i 2
      have hd' : d = d' + Finsupp.single i 2 := by
        ext r
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hr : r = i
        · subst hr; simp only [↓reduceIte]; omega
        · simp only [if_neg (Ne.symm hr)]; omega
      have hsum' : (∑ r : Fin 4, d' r) = 2 * m := by
        have : (∑ r : Fin 4, d r) = (∑ r : Fin 4, d' r) + 2 := by
          simp [hd', Finset.sum_add_distrib]
        omega
      have hmem := monomial_mem_veroneseRange m d' hsum'
      have hsq : MvPolynomial.monomial (Finsupp.single i 2) (1 : ℂ) ∈ veroneseHom.range := by
        refine ⟨MvPolynomial.X (idx i i), ?_⟩
        change veroneseHom (MvPolynomial.X (idx i i)) = _
        rw [veroneseHom_X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        rw [← Finsupp.single_add]
      have hmul := veroneseHom.range.mul_mem hmem hsq
      rwa [MvPolynomial.monomial_mul, one_mul, ← hd'] at hmul
    · have hi1 : d i = 1 := by omega
      have hrest : ∑ r ∈ Finset.univ.erase i, d r ≠ 0 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun r => d r) (Finset.mem_univ i)
        omega
      obtain ⟨j, hjmem, hj⟩ := exists_ne_zero_of_sum_ne_zero hrest
      have hji : j ≠ i := Finset.ne_of_mem_erase hjmem
      have hj1 : 1 ≤ d j := Nat.pos_of_ne_zero hj
      let e : Fin 4 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
      let d' : Fin 4 →₀ ℕ := d - e
      have hd' : d = d' + e := by
        ext r
        simp only [d', e, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hri : r = i
        · subst hri; simp only [↓reduceIte, if_neg hji]; omega
        · by_cases hrj : r = j
          · subst hrj; simp only [if_neg (Ne.symm hji), ↓reduceIte]; omega
          · simp only [if_neg (Ne.symm hri), if_neg (Ne.symm hrj)]; omega
      have hsum' : (∑ r : Fin 4, d' r) = 2 * m := by
        have : (∑ r : Fin 4, d r) = (∑ r : Fin 4, d' r) + 2 := by
          simp [hd', e, Finset.sum_add_distrib]
        omega
      have hmem := monomial_mem_veroneseRange m d' hsum'
      have hij : MvPolynomial.monomial e (1 : ℂ) ∈ veroneseHom.range := by
        refine ⟨MvPolynomial.X (idx i j), ?_⟩
        change veroneseHom (MvPolynomial.X (idx i j)) = _
        rw [veroneseHom_X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      have hmul := veroneseHom.range.mul_mem hmem hij
      rwa [MvPolynomial.monomial_mul, one_mul, ← hd'] at hmul

lemma mem_veroneseRange_iff (f : MvPolynomial (Fin 4) ℂ) :
    f ∈ veroneseHom.range ↔ negPolyHom f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    change negPolyHom (veroneseHom g) = veroneseHom g
    induction g using MvPolynomial.induction_on with
    | C c => simp [veroneseHom, negPolyHom]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective k
      have hk : idxEquiv (i, j) = idx i j := rfl
      rw [hk, map_mul, veroneseHom_X, map_mul, map_mul, hp]
      simp only [negPolyHom, MvPolynomial.aeval_X]
      ring
  · intro hf
    rw [f.as_sum]
    refine veroneseHom.range.sum_mem fun d hd => ?_
    have hcoeff : MvPolynomial.coeff d (negPolyHom f) =
        ((-1 : ℂ) ^ (∑ i : Fin 4, d i)) * MvPolynomial.coeff d f := by
      conv_lhs => rw [f.as_sum, map_sum]
      simp_rw [negPolyHom_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul]
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd]
      · intro hnot; exact absurd hd hnot
    rw [hf] at hcoeff
    have hne : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hpow1 : (-1 : ℂ) ^ (∑ i : Fin 4, d i) = 1 :=
      mul_right_cancel₀ hne (hcoeff.symm.trans (one_mul _).symm)
    have heven : Even (∑ i : Fin 4, d i) := by
      rcases Nat.even_or_odd (∑ i : Fin 4, d i) with he | ho
      · exact he
      · exfalso; rw [ho.neg_one_pow] at hpow1; norm_num at hpow1
    obtain ⟨m, hm⟩ := heven
    rw [← two_mul] at hm
    have h1 := monomial_mem_veroneseRange m d hm
    have hsc := veroneseHom.range.smul_mem h1 (MvPolynomial.coeff d f)
    rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hsc

lemma quotIdeal_isPrime : quotIdeal.IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  let f : (MvPolynomial (Fin 16) ℂ ⧸ quotIdeal) →+* MvPolynomial (Fin 4) ℂ :=
    Ideal.Quotient.lift quotIdeal veroneseHom.toRingHom fun _ h => h
  have hf : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  exact hf.isDomain f

lemma veroneseRange_isIntegrallyClosed : IsIntegrallyClosed veroneseHom.range := by
  let R := veroneseHom.range
  let P := MvPolynomial (Fin 4) ℂ
  let K := FractionRing P
  have hinj : Function.Injective (algebraMap R P) := Subtype.val_injective
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbP : (b : P) ≠ 0 := fun h => hb0 (Subtype.ext h)
  let compHom : R →+* K := (algebraMap P K).comp (algebraMap R P)
  have hcomp_inj : Function.Injective compHom :=
    (IsFractionRing.injective P K).comp hinj
  let liftHom : FractionRing R →+* K := IsFractionRing.lift hcomp_inj
  have hlift : ∀ r : R, liftHom (algebraMap R (FractionRing R) r) = algebraMap P K r.1 :=
    fun r => IsFractionRing.lift_algebraMap hcomp_inj r
  have hxK : IsIntegral P (liftHom (algebraMap R (FractionRing R) a /
      algebraMap R (FractionRing R) b)) := by
    obtain ⟨q, hqm, hqeval⟩ := hx
    refine ⟨q.map (algebraMap R P), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap P K).comp (algebraMap R P) =
        liftHom.comp (algebraMap R (FractionRing R)) := by
      ext r; exact (hlift r).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hqeval, map_zero]
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff K).mp inferInstance hxK
  rw [map_div₀, hlift a, hlift b] at hp
  have hbK : algebraMap P K b.1 ≠ 0 :=
    fun h => hbP ((IsFractionRing.injective P K) (h.trans (map_zero _).symm))
  have hab : p * b.1 = a.1 :=
    IsFractionRing.injective P K (by rw [map_mul, hp, div_mul_cancel₀ _ hbK])
  have hp_mem : p ∈ veroneseHom.range := by
    rw [mem_veroneseRange_iff]
    have ha : negPolyHom a.1 = a.1 := (mem_veroneseRange_iff a.1).mp a.2
    have hb' : negPolyHom b.1 = b.1 := (mem_veroneseRange_iff b.1).mp b.2
    have hneg : negPolyHom p * b.1 = p * b.1 := by
      calc negPolyHom p * b.1 = negPolyHom p * negPolyHom b.1 := by rw [hb']
        _ = negPolyHom (p * b.1) := (map_mul _ _ _).symm
        _ = negPolyHom a.1 := by rw [hab]
        _ = p * b.1 := ha.trans hab.symm
    exact mul_right_cancel₀ hbP hneg
  refine ⟨⟨p, hp_mem⟩, ?_⟩
  have hbR : algebraMap R (FractionRing R) b ≠ 0 :=
    fun h => hb0 ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm))
  rw [eq_div_iff hbR, ← map_mul]
  exact congr_arg (algebraMap R (FractionRing R)) (Subtype.ext hab)

lemma quot_isIntegrallyClosed :
    IsIntegrallyClosed (MvPolynomial (Fin 16) ℂ ⧸ quotIdeal) :=
  @IsIntegrallyClosed.of_equiv _ _ _ _
    (RingHom.quotientKerEquivRange veroneseHom.toRingHom).symm veroneseRange_isIntegrallyClosed

lemma poly_isIntegral_over_veroneseRange :
    Algebra.IsIntegral veroneseHom.range (MvPolynomial (Fin 4) ℂ) := by
  rw [Algebra.isIntegral_def]
  intro f
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.C c ∈ veroneseHom.range :=
      ⟨MvPolynomial.C c, by change veroneseHom _ = _; simp [veroneseHom]⟩
    exact isIntegral_algebraMap (x := (⟨MvPolynomial.C c, hc⟩ : veroneseHom.range))
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    have hX : IsIntegral veroneseHom.range (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) := by
      have hsq : (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) ^ 2 ∈ veroneseHom.range :=
        ⟨MvPolynomial.X (idx i i), by change veroneseHom _ = _; rw [veroneseHom_X, sq]⟩
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨MvPolynomial.X i ^ 2, hsq⟩,
        Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp
    exact hp.mul hX

lemma quot_ringKrullDim :
    ringKrullDim (MvPolynomial (Fin 16) ℂ ⧸ quotIdeal) = ((2 * 2 : ℕ) : WithBot ℕ∞) := by
  have heq1 : ringKrullDim (MvPolynomial (Fin 16) ℂ ⧸ quotIdeal) =
      ringKrullDim veroneseHom.range :=
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange veroneseHom.toRingHom)
  have : Algebra.IsIntegral veroneseHom.range (MvPolynomial (Fin 4) ℂ) :=
    poly_isIntegral_over_veroneseRange
  let R := veroneseHom.range
  let S := MvPolynomial (Fin 4) ℂ
  have heq2 : ringKrullDim R = ringKrullDim S := by
    apply le_antisymm
    · refine iSup_le fun l => ?_
      have hlift : ∀ (n : ℕ) (c : LTSeries (PrimeSpectrum R)),
          c.length = n →
          ∃ c' : LTSeries (PrimeSpectrum S),
            c'.length = n ∧ Ideal.comap (algebraMap R S) (c'.last).asIdeal = (c.last).asIdeal := by
        intro n
        induction n with
        | zero =>
          intro c hc
          have hker : RingHom.ker (algebraMap R S) ≤ (c.last).asIdeal := fun r hr => by
            have hr0 : r = 0 := Subtype.ext hr
            rw [hr0]; exact (c.last).asIdeal.zero_mem
          obtain ⟨Q, hQprime, hQover⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) (c.last).asIdeal hker
          exact ⟨RelSeries.singleton _ ⟨Q, hQprime⟩, rfl, hQover⟩
        | succ m ih =>
          intro c hc
          obtain ⟨c₀, hc₀len, hc₀over⟩ := ih c.eraseLast (by simp [hc])
          have hle : (c.eraseLast.last).asIdeal ≤ (c.last).asIdeal := by
            have hlt : c.eraseLast.last < c.last := by
              have hst : c ⟨m, by omega⟩ < c ⟨m + 1, by omega⟩ := c.step ⟨m, by omega⟩
              have he1 : c.eraseLast.last = c ⟨m, by omega⟩ := by
                change c ⟨c.length - 1, _⟩ = _; congr 1; ext; simp [hc]
              have he2 : c.last = c ⟨m + 1, by omega⟩ := by
                change c (Fin.last c.length) = _; congr 1; ext; simp [Fin.last, hc]
              rw [he1, he2]; exact hst
            exact hlt.le
          have hne : (c.eraseLast.last).asIdeal ≠ (c.last).asIdeal := by
            have hlt : c.eraseLast.last < c.last := by
              have hst : c ⟨m, by omega⟩ < c ⟨m + 1, by omega⟩ := c.step ⟨m, by omega⟩
              have he1 : c.eraseLast.last = c ⟨m, by omega⟩ := by
                change c ⟨c.length - 1, _⟩ = _; congr 1; ext; simp [hc]
              have he2 : c.last = c ⟨m + 1, by omega⟩ := by
                change c (Fin.last c.length) = _; congr 1; ext; simp [Fin.last, hc]
              rw [he1, he2]; exact hst
            exact fun h => hlt.ne (PrimeSpectrum.ext h)
          obtain ⟨Q, hQle, hQprime, hQover⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral (c.last).asIdeal (c₀.last).asIdeal
              (hc₀over.symm ▸ hle)
          have hQlt : c₀.last < ⟨Q, hQprime⟩ :=
            lt_of_le_of_ne hQle fun h => hne (by
              rw [← hc₀over, ← hQover, show (c₀.last).asIdeal = Q from congr_arg PrimeSpectrum.asIdeal h])
          refine ⟨c₀.snoc ⟨Q, hQprime⟩ hQlt, by simp [hc₀len], by simpa using hQover⟩
      obtain ⟨l', hl', _⟩ := hlift l.length l rfl
      exact le_iSup_of_le l' (by simp [hl'])
    · refine Order.krullDim_le_of_strictMono
        (fun Q : PrimeSpectrum S => ⟨Ideal.comap (algebraMap R S) Q.asIdeal, inferInstance⟩) ?_
      intro Q₁ Q₂ hlt
      refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne (PrimeSpectrum.ext ?_)
      refine le_antisymm hlt.le fun y hy2 => ?_
      by_contra hy1
      let P0 := Ideal.comap (algebraMap R S) Q₁.asIdeal
      have hcomap : Ideal.comap (algebraMap R S) Q₂.asIdeal = P0 :=
        (congr_arg PrimeSpectrum.asIdeal heq).symm
      have hybar0 : (Ideal.Quotient.mk Q₁.asIdeal y) ≠ 0 := by
        rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      have hmin : ∀ (d : ℕ) (p : Polynomial R), p.natDegree = d → p ≠ 0 →
          (∀ k, p.coeff k ∉ P0 → k = 0 → False) ∨
            Polynomial.eval₂ (algebraMap R S) y p ∈ Q₁.asIdeal →
          (∃ k, p.coeff k ∉ P0) →
          Polynomial.eval₂ (algebraMap R S) y p ∈ Q₁.asIdeal → False := by
        intro d
        induction d with
        | zero =>
          intro p hd _ _ ⟨k, hk⟩ hev
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hev hk
          simp only [Polynomial.eval₂_C, Polynomial.coeff_C] at hev hk
          split_ifs at hk with hk0
          · exact hk hev
          · exact hk P0.zero_mem
        | succ d ih =>
          intro p hd hp0 _ ⟨k, hk⟩ hev
          by_cases hc0 : p.coeff 0 ∈ P0
          · let p' : Polynomial R := p.divX
            have hdecomp : p = Polynomial.X * p' + Polynomial.C (p.coeff 0) :=
              (Polynomial.X_mul_divX_add p).symm
            have hev' : y * Polynomial.eval₂ (algebraMap R S) y p' ∈ Q₁.asIdeal := by
              have h0 : algebraMap R S (p.coeff 0) ∈ Q₁.asIdeal := hc0
              have hev0 : y * Polynomial.eval₂ (algebraMap R S) y p' +
                  algebraMap R S (p.coeff 0) ∈ Q₁.asIdeal := by
                have hev1 := hev
                conv at hev1 => arg 2; arg 3; rw [hdecomp]
                rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
                  Polynomial.eval₂_C] at hev1
              simpa using Q₁.asIdeal.sub_mem hev0 h0
            have hev'' : Polynomial.eval₂ (algebraMap R S) y p' ∈ Q₁.asIdeal :=
              (Q₁.isPrime.mem_or_mem hev').resolve_left hy1
            have hk0 : k ≠ 0 := fun h => hk (h ▸ hc0)
            have hex' : ∃ j, p'.coeff j ∉ P0 := by
              refine ⟨k - 1, ?_⟩
              simpa [p', Polynomial.coeff_divX, show k - 1 + 1 = k by omega] using hk
            have hp'0 : p' ≠ 0 := fun h0 => by obtain ⟨j, hj⟩ := hex'; simp [h0, P0.zero_mem] at hj
            have hd' : p'.natDegree = d := by
              rw [show p' = p.divX from rfl, Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]
              omega
            exact ih p' hd' hp'0 (Or.inr hev'') hex' hev''
          · have htail : Polynomial.eval₂ (algebraMap R S) y (Polynomial.X * p.divX) ∈ Q₂.asIdeal := by
              rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
              exact Q₂.asIdeal.mul_mem_right _ hy2
            have hev2 : Polynomial.eval₂ (algebraMap R S) y p ∈ Q₂.asIdeal := hlt.le hev
            have hc0_2 : algebraMap R S (p.coeff 0) ∈ Q₂.asIdeal := by
              have hev2' : Polynomial.eval₂ (algebraMap R S) y (Polynomial.X * p.divX) +
                  algebraMap R S (p.coeff 0) ∈ Q₂.asIdeal := by
                have hxp := (Polynomial.X_mul_divX_add p).symm
                conv at hev2 => arg 2; arg 3; rw [hxp]
                rwa [Polynomial.eval₂_add, Polynomial.eval₂_C] at hev2
              simpa using Q₂.asIdeal.sub_mem hev2' htail
            have : p.coeff 0 ∈ Ideal.comap (algebraMap R S) Q₂.asIdeal := hc0_2
            rw [hcomap] at this
            exact hc0 this
      obtain ⟨p, hpm, hpev⟩ := Algebra.IsIntegral.isIntegral (R := R) y
      have hex : ∃ k, p.coeff k ∉ P0 := ⟨p.natDegree, by
        rw [Polynomial.coeff_natDegree, hpm.leadingCoeff]
        intro h1; exact Q₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩
      have hpev1 : Polynomial.eval₂ (algebraMap R S) y p ∈ Q₁.asIdeal := by
        rw [hpev]; exact Q₁.asIdeal.zero_mem
      exact hmin p.natDegree p rfl hpm.ne_zero (Or.inr hpev1) hex hpev1
  rw [heq1, heq2, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

/-- The quotient morphism `q : ℂ⁴ → ℂ¹⁶`, `(q x)_{ij} = x_i x_j`. -/
def quotMap (x : Fin 4 → ℂ) : Fin 16 → ℂ :=
  fun k => x (idxEquiv.symm k).1 * x (idxEquiv.symm k).2

@[simp]
lemma quotMap_idx (x : Fin 4 → ℂ) (i j : Fin 4) :
    quotMap x (idx i j) = x i * x j := by
  simp [quotMap, idx]

@[simp]
lemma quotMap_neg (x : Fin 4 → ℂ) : quotMap (-x) = quotMap x := by
  ext k; simp [quotMap]

@[simp]
lemma quotMap_zero : quotMap 0 = 0 := by
  ext k; simp [quotMap]

lemma eval_quotMap (x : Fin 4 → ℂ) (f : MvPolynomial (Fin 16) ℂ) :
    MvPolynomial.eval (quotMap x) f = MvPolynomial.eval x (veroneseHom f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [veroneseHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp, veroneseHom, quotMap]

lemma symPoly_mem (i j : Fin 4) :
    MvPolynomial.X (idx i j) - MvPolynomial.X (idx j i) ∈ quotIdeal := by
  change veroneseHom _ = 0
  simp [map_sub, veroneseHom_X, mul_comm]

lemma minorPoly_mem (i j k l : Fin 4) :
    MvPolynomial.X (idx i k) * MvPolynomial.X (idx j l) -
      MvPolynomial.X (idx i l) * MvPolynomial.X (idx j k) ∈ quotIdeal := by
  change veroneseHom _ = 0
  simp only [map_sub, map_mul, veroneseHom_X]
  ring

lemma affineZeroLocus_eq_range :
    affineZeroLocus quotIdeal = Set.range quotMap := by
  ext p
  constructor
  · intro hp
    have hsym : ∀ i j : Fin 4, p (idx i j) = p (idx j i) := fun i j =>
      sub_eq_zero.mp (by simpa using hp _ (symPoly_mem i j))
    have hmin : ∀ i j k l : Fin 4,
        p (idx i k) * p (idx j l) = p (idx i l) * p (idx j k) := fun i j k l =>
      sub_eq_zero.mp (by simpa using hp _ (minorPoly_mem i j k l))
    by_cases hdiag : ∀ k : Fin 4, p (idx k k) = 0
    · refine ⟨0, ?_⟩
      ext m
      obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
      rw [show idxEquiv (i, j) = idx i j from rfl, quotMap_zero, Pi.zero_apply]
      have hsq : p (idx i j) * p (idx i j) = 0 := by
        have h1 := hmin i j j i
        rwa [hdiag i, hdiag j, zero_mul, hsym j i] at h1
      exact (mul_self_eq_zero.mp hsq).symm
    · push Not at hdiag
      obtain ⟨k, hk⟩ := hdiag
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (p (idx k k))
      refine ⟨fun i => p (idx i k) / s, ?_⟩
      ext m
      obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
      rw [show idxEquiv (i, j) = idx i j from rfl, quotMap_idx]
      rw [div_mul_div_comm, ← hs, div_eq_iff hk, hsym j k]
      exact hmin i k k j
  · rintro ⟨x, rfl⟩ f hf
    rw [eval_quotMap]
    have hf0 : veroneseHom f = 0 := hf
    simp [hf0]

lemma quotMap_eq_iff (x y : Fin 4 → ℂ) :
    quotMap x = quotMap y ↔ x = y ∨ x = -y := by
  refine ⟨fun h => ?_, fun h => h.elim (fun e => e ▸ rfl) (fun e => by rw [e, quotMap_neg])⟩
  by_cases hx : x = 0
  · subst hx
    left; ext i
    have hi : 0 = y i * y i := by simpa using congr_fun h (idx i i)
    exact (mul_self_eq_zero.mp hi.symm).symm
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have hkk : x k * x k = y k * y k := by simpa using congr_fun h (idx k k)
    rcases mul_self_eq_mul_self_iff.mp hkk with heq | hneg
    · left; ext i
      have hik : x i * x k = y i * y k := by simpa using congr_fun h (idx i k)
      rw [← heq] at hik
      exact mul_right_cancel₀ hk hik
    · right; ext i
      have hik : x i * x k = y i * y k := by simpa using congr_fun h (idx i k)
      have : x i * x k = (-y i) * x k := by rw [hik, hneg]; ring
      exact mul_right_cancel₀ hk this

lemma quotMap_eq_zero_iff (x : Fin 4 → ℂ) : quotMap x = 0 ↔ x = 0 := by
  rw [← quotMap_zero, quotMap_eq_iff]; simp

lemma hasFDerivAt_quotMap (x : Fin 4 → ℂ) :
    HasFDerivAt quotMap
      (ContinuousLinearMap.pi fun k : Fin 16 =>
        x (idxEquiv.symm k).1 •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (idxEquiv.symm k).2 +
        x (idxEquiv.symm k).2 •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (idxEquiv.symm k).1) x := by
  rw [hasFDerivAt_pi]
  intro k
  have h1 : HasFDerivAt (fun y : Fin 4 → ℂ => y (idxEquiv.symm k).1)
      (ContinuousLinearMap.proj (R := ℂ) (idxEquiv.symm k).1) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (idxEquiv.symm k).1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℂ => y (idxEquiv.symm k).2)
      (ContinuousLinearMap.proj (R := ℂ) (idxEquiv.symm k).2) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (idxEquiv.symm k).2).hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  ext v; simp

lemma contDiff_quotMap : ContDiff ℂ ⊤ quotMap :=
  contDiff_pi.mpr fun k =>
    (contDiff_apply ℂ ℂ (idxEquiv.symm k).1).mul (contDiff_apply ℂ ℂ (idxEquiv.symm k).2)

/-- The differential `Dq(x) : ℂ⁴ →ₗ[ℂ] ℂ¹⁶`. -/
noncomputable def dqLinear (x : Fin 4 → ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 16 → ℂ) :=
  (fderiv ℂ quotMap x).toLinearMap

lemma fderiv_quotMap_apply (x v : Fin 4 → ℂ) (i j : Fin 4) :
    fderiv ℂ quotMap x v (idx i j) = x i * v j + x j * v i := by
  rw [(hasFDerivAt_quotMap x).fderiv]
  simp [idx]

lemma fderiv_quotMap_injective {x : Fin 4 → ℂ} (hx : x ≠ 0) :
    Function.Injective (fderiv ℂ quotMap x) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  intro u v huv
  have hsub : fderiv ℂ quotMap x (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hkk : x k * (u - v) k + x k * (u - v) k = 0 := by
    simpa [fderiv_quotMap_apply] using congr_fun hsub (idx k k)
  have hvk : (u - v) k = 0 := by
    have h2 : (2 * x k) * (u - v) k = 0 := by linear_combination hkk
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hk)
  ext i
  have hik : x i * (u - v) k + x k * (u - v) i = 0 := by
    simpa [fderiv_quotMap_apply] using congr_fun hsub (idx i k)
  rw [hvk, mul_zero, zero_add] at hik
  exact sub_eq_zero.mp ((mul_eq_zero.mp hik).resolve_left hk)

lemma hasFDerivAt_mvPoly_eval {N : ℕ} (f : MvPolynomial (Fin N) ℂ) (p : Fin N → ℂ) :
    HasFDerivAt (fun y => MvPolynomial.eval y f)
      (LinearMap.toContinuousLinearMap (polyDifferentialAt f p)) p := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h0 : polyDifferentialAt (MvPolynomial.C c) p = 0 := by
      ext v; simp [polyDifferentialAt]
    rw [h0, map_zero]
    simpa using hasFDerivAt_const c p
  | add g h hg hh =>
    have hadd : polyDifferentialAt (g + h) p =
        polyDifferentialAt g p + polyDifferentialAt h p := by
      ext v; simp [polyDifferentialAt, map_add, add_mul, Finset.sum_add_distrib]
    rw [hadd, map_add]
    exact (hg.add hh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => map_add _ _ _)
  | mul_X g k hg =>
    have hX : HasFDerivAt (fun y : Fin N → ℂ => y k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) k) p :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) k).hasFDerivAt
    have hmul := hg.mul hX
    have hfn : (fun y : Fin N → ℂ => MvPolynomial.eval y (g * MvPolynomial.X k)) =
        (fun y => MvPolynomial.eval y g * y k) := by ext y; simp [map_mul]
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
      polyDifferentialAt, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
      map_add, map_mul, MvPolynomial.eval_X, smul_eq_mul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (MvPolynomial.eval p), map_one, map_zero, ite_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-- Explicit left inverse of `Dq(x)` on `T_{q(x)} X` when `x k ≠ 0`. -/
noncomputable def invDqAt (x : Fin 4 → ℂ) (k : Fin 4) (V : Fin 16 → ℂ) (i : Fin 4) : ℂ :=
  (V (idx i k) - x i * (V (idx k k) / (2 * x k))) / x k

lemma invDqAt_fderiv {x : Fin 4 → ℂ} {k : Fin 4} (hk : x k ≠ 0) (v : Fin 4 → ℂ) :
    invDqAt x k (fderiv ℂ quotMap x v) = v := by
  ext i
  simp only [invDqAt, fderiv_quotMap_apply]
  have h2 : (2 : ℂ) * x k ≠ 0 := mul_ne_zero two_ne_zero hk
  field_simp
  ring

lemma zariskiTangent_quotMap {x : Fin 4 → ℂ} (hx : x ≠ 0) :
    zariskiTangent quotIdeal (quotMap x) = LinearMap.range (dqLinear x) := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    intro V hV
    have hmem : ∀ f ∈ quotIdeal, polyDifferentialAt f (quotMap x) V = 0 := fun f hf => by
      simp only [zariskiTangent, Submodule.mem_iInf, LinearMap.mem_ker] at hV
      exact hV f hf
    have hsymV : ∀ i j, V (idx i j) = V (idx j i) := fun i j => by
      have h := hmem _ (symPoly_mem i j)
      simp [polyDifferentialAt, MvPolynomial.pderiv_X, Pi.single_apply, sub_mul,
        Finset.sum_sub_distrib] at h
      exact sub_eq_zero.mp h
    refine ⟨invDqAt x k V, ?_⟩
    ext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
    change fderiv ℂ quotMap x (invDqAt x k V) (idx i j) = V (idx i j)
    rw [fderiv_quotMap_apply]
    have hmin := hmem _ (minorPoly_mem i k k j)
    have hmin' : x k * x k * V (idx i j) + x i * x j * V (idx k k) -
        x i * x k * V (idx k j) - x k * x j * V (idx i k) = 0 := by
      have hp1 : HasFDerivAt (fun y : Fin 16 → ℂ =>
          y (idx i k) * y (idx k j) - y (idx i j) * y (idx k k)) _ (quotMap x) :=
        (hasFDerivAt_mvPoly_eval
          (MvPolynomial.X (idx i k) * MvPolynomial.X (idx k j) -
            MvPolynomial.X (idx i j) * MvPolynomial.X (idx k k)) (quotMap x)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y : Fin 16 → ℂ => by simp [map_sub, map_mul])
      let pr : Fin 16 → (Fin 16 → ℂ) →L[ℂ] ℂ :=
        fun r => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 16 => ℂ) r
      have hp2 := (((pr (idx i k)).hasFDerivAt (x := quotMap x)).mul
        ((pr (idx k j)).hasFDerivAt)).sub
        (((pr (idx i j)).hasFDerivAt).mul ((pr (idx k k)).hasFDerivAt))
      have heq := DFunLike.congr_fun (hp2.unique hp1) V
      have hmin0 : (LinearMap.toContinuousLinearMap
          (polyDifferentialAt
            (MvPolynomial.X (idx i k) * MvPolynomial.X (idx k j) -
              MvPolynomial.X (idx i j) * MvPolynomial.X (idx k k)) (quotMap x))) V = 0 := hmin
      rw [hmin0] at heq
      simp only [sub_apply, add_apply, smul_apply, pr, ContinuousLinearMap.proj_apply,
        quotMap_idx, smul_eq_mul] at heq
      linear_combination -heq
    rw [hsymV k j] at hmin'
    simp only [invDqAt]
    have hxk : x k ≠ 0 := hk
    have h2 : (2 : ℂ) * x k ≠ 0 := mul_ne_zero two_ne_zero hxk
    field_simp [hxk]
    linear_combination -2 * hmin'
  · rintro _ ⟨v, rfl⟩
    simp only [zariskiTangent, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f hf
    have hcomp : HasFDerivAt ((fun y => MvPolynomial.eval y f) ∘ quotMap)
        ((LinearMap.toContinuousLinearMap (polyDifferentialAt f (quotMap x))).comp
          (fderiv ℂ quotMap x)) x :=
      (hasFDerivAt_mvPoly_eval f (quotMap x)).comp x (contDiff_quotMap.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hzero : ((fun y => MvPolynomial.eval y f) ∘ quotMap) = fun _ => (0 : ℂ) := by
      ext y; simp [Function.comp, eval_quotMap, show veroneseHom f = 0 from hf]
    rw [hzero] at hcomp
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (0 : ℂ) x)) v

-- Clean 5-line proof that `0 ∉ regularLocus 4 quotIdeal`
lemma quotMap_mem_zariskiTangent_zero (v : Fin 4 → ℂ) :
    quotMap v ∈ zariskiTangent quotIdeal 0 := by
  simp only [zariskiTangent, Submodule.mem_iInf, LinearMap.mem_ker]; intro f hf
  have hlin : HasFDerivAt (fun s : ℂ => s • quotMap v)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (quotMap v)) 0 :=
    (hasFDerivAt_id (0 : ℂ)).smul_const (quotMap v)
  have hp := hasFDerivAt_mvPoly_eval f ((0 : ℂ) • quotMap v)
  have hcomp := hp.comp (0 : ℂ) hlin
  have hzero : ((fun y => MvPolynomial.eval y f) ∘ (fun s : ℂ => s • quotMap v)) =
      fun _ => (0 : ℂ) := by
    ext s
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_eq_mul_self s
    have hsm : (t * t) • quotMap v = quotMap (t • v) := by
      ext k; simp [quotMap]; ring
    simp [Function.comp, hsm, eval_quotMap, show veroneseHom f = 0 from hf]
  rw [hzero] at hcomp
  have h0 := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (0 : ℂ) 0)) 1
  simpa [zero_smul] using h0

lemma zero_not_mem_regularLocus : (0 : Fin 16 → ℂ) ∉ regularLocus 4 quotIdeal := by
  intro h0
  let symVec : Fin 5 → Fin 16 → ℂ
    | 0 => quotMap (Pi.single 0 1)
    | 1 => quotMap (Pi.single 1 1)
    | 2 => quotMap (Pi.single 2 1)
    | 3 => quotMap (Pi.single 3 1)
    | 4 => quotMap (Pi.single 0 1 + Pi.single 1 1) -
        quotMap (Pi.single 0 1) - quotMap (Pi.single 1 1)
  have hmem : ∀ a : Fin 5, symVec a ∈ zariskiTangent quotIdeal 0 := by
    intro a
    fin_cases a
    · exact quotMap_mem_zariskiTangent_zero _
    · exact quotMap_mem_zariskiTangent_zero _
    · exact quotMap_mem_zariskiTangent_zero _
    · exact quotMap_mem_zariskiTangent_zero _
    · exact sub_mem (sub_mem (quotMap_mem_zariskiTangent_zero _)
        (quotMap_mem_zariskiTangent_zero _)) (quotMap_mem_zariskiTangent_zero _)
  let subVec : Fin 5 → zariskiTangent quotIdeal 0 := fun a => ⟨symVec a, hmem a⟩
  have hli : LinearIndependent ℂ subVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ a : Fin 5, c a • symVec a = 0 := congr_arg Subtype.val hc
    have h00 := congr_fun hval (idx 0 0)
    have h11 := congr_fun hval (idx 1 1)
    have h22 := congr_fun hval (idx 2 2)
    have h33 := congr_fun hval (idx 3 3)
    have h01 := congr_fun hval (idx 0 1)
    simp [Fin.sum_univ_five, symVec] at h00 h11 h22 h33 h01
    intro a; fin_cases a <;> assumption
  have hle : 5 ≤ Module.finrank ℂ (zariskiTangent quotIdeal 0) := by
    simpa using hli.fintype_card_le_finrank
  rw [h0.2] at hle
  omega

lemma regularLocus_eq :
    regularLocus 4 quotIdeal = {p ∈ affineZeroLocus quotIdeal | p ≠ 0} := by
  ext p
  constructor
  · intro hp
    refine ⟨hp.1, fun h0 => zero_not_mem_regularLocus (h0 ▸ hp)⟩
  · rintro ⟨hp, hp0⟩
    refine ⟨hp, ?_⟩
    rw [affineZeroLocus_eq_range] at hp
    obtain ⟨x, rfl⟩ := hp
    have hx : x ≠ 0 := fun h => hp0 (by rw [h, quotMap_zero])
    rw [zariskiTangent_quotMap hx]
    have hinj : Function.Injective (dqLinear x) := fderiv_quotMap_injective hx
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-! ### Local holomorphic inverse of `quotMap` and submanifold charts -/

noncomputable def holoSqrtNear (c w : ℂ) : ℂ :=
  c * Complex.exp (Complex.log (w / (c * c)) / 2)

lemma ball_one_half_sub_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (1 / 2)) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : ‖z - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hz
  have h2 : -(1 / 2 : ℝ) < (z - 1).re :=
    (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (z - 1)) h1)).1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

lemma holoSqrtNear_sq {c w : ℂ} (hc : c ≠ 0)
    (hw : w / (c * c) ∈ Metric.ball (1 : ℂ) (1 / 2)) :
    holoSqrtNear c w * holoSqrtNear c w = w := by
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  have hw0 : w / (c * c) ≠ 0 := Complex.slitPlane_ne_zero (ball_one_half_sub_slitPlane hw)
  simp only [holoSqrtNear]
  calc c * Complex.exp (Complex.log (w / (c * c)) / 2) *
        (c * Complex.exp (Complex.log (w / (c * c)) / 2))
      = (c * c) * (Complex.exp (Complex.log (w / (c * c)) / 2 +
          Complex.log (w / (c * c)) / 2)) := by rw [Complex.exp_add]; ring
    _ = (c * c) * Complex.exp (Complex.log (w / (c * c))) := by rw [add_halves]
    _ = (c * c) * (w / (c * c)) := by rw [Complex.exp_log hw0]
    _ = w := mul_div_cancel₀ w hcc

lemma holoSqrtNear_ne_zero {c : ℂ} (w : ℂ) (hc : c ≠ 0) : holoSqrtNear c w ≠ 0 :=
  mul_ne_zero hc (Complex.exp_ne_zero _)

lemma contDiffOn_holoSqrtNear {c : ℂ} :
    ContDiffOn ℂ ⊤ (holoSqrtNear c) {w : ℂ | w / (c * c) ∈ Metric.ball (1 : ℂ) (1 / 2)} := by
  have hopen : IsOpen {w : ℂ | w / (c * c) ∈ Metric.ball (1 : ℂ) (1 / 2)} :=
    Metric.isOpen_ball.preimage (continuous_id.div_const (c * c))
  refine DifferentiableOn.contDiffOn (fun w hw => ?_) hopen
  have hslit : w / (c * c) ∈ Complex.slitPlane := ball_one_half_sub_slitPlane hw
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / (c * c)) w :=
    differentiableAt_id.div_const (c * c)
  have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z / (c * c))) w :=
    DifferentiableAt.comp (g := Complex.log) (f := fun z : ℂ => z / (c * c)) w
      (Complex.differentiableAt_log hslit) hdiv
  have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.log (z / (c * c)) / 2)) w :=
    DifferentiableAt.comp (g := Complex.exp) (f := fun z : ℂ => Complex.log (z / (c * c)) / 2) w
      Complex.differentiableAt_exp (hlog.div_const 2)
  exact (hexp.const_mul c).differentiableWithinAt

/-- Open neighborhood of `quotMap x₀` on which coordinate `(k, k)` has a holomorphic square root. -/
def locInvDom (c : ℂ) (k : Fin 4) : Set (Fin 16 → ℂ) :=
  {p | p (idx k k) / (c * c) ∈ Metric.ball (1 : ℂ) (1 / 2)}

/-- Local holomorphic right inverse to `quotMap` near `x₀` when `x₀ k = c ≠ 0`. -/
noncomputable def locInv (c : ℂ) (k : Fin 4) (p : Fin 16 → ℂ) (i : Fin 4) : ℂ :=
  p (idx i k) / holoSqrtNear c (p (idx k k))

lemma isOpen_locInvDom (c : ℂ) (k : Fin 4) : IsOpen (locInvDom c k) := by
  have hp : Continuous (fun p : Fin 16 → ℂ => p (idx k k)) := continuous_apply (idx k k)
  exact Metric.isOpen_ball.preimage (hp.div_const (c * c))

lemma quotMap_mem_locInvDom {x₀ : Fin 4 → ℂ} {k : Fin 4} (hk : x₀ k ≠ 0) :
    quotMap x₀ ∈ locInvDom (x₀ k) k := by
  simp [locInvDom, div_self (mul_ne_zero hk hk)]

lemma contDiffOn_locInv {c : ℂ} (hc : c ≠ 0) (k : Fin 4) :
    ContDiffOn ℂ ⊤ (locInv c k) (locInvDom c k) := by
  refine contDiffOn_pi.mpr fun i => ?_
  have hkk : ContDiffOn ℂ ⊤ (fun z : Fin 16 → ℂ => z (idx k k)) (locInvDom c k) :=
    (contDiff_apply ℂ ℂ (idx k k)).contDiffOn
  have hik : ContDiffOn ℂ ⊤ (fun z : Fin 16 → ℂ => z (idx i k)) (locInvDom c k) :=
    (contDiff_apply ℂ ℂ (idx i k)).contDiffOn
  have hsq : ContDiffOn ℂ ⊤ (fun z : Fin 16 → ℂ => holoSqrtNear c (z (idx k k))) (locInvDom c k) :=
    contDiffOn_holoSqrtNear.comp hkk fun _ hp => hp
  exact hik.div hsq fun _ _ => holoSqrtNear_ne_zero _ hc

lemma quotMap_locInv {c : ℂ} (hc : c ≠ 0) {k : Fin 4} {p : Fin 16 → ℂ}
    (hp : p ∈ locInvDom c k) (hpX : p ∈ affineZeroLocus quotIdeal) :
    quotMap (locInv c k p) = p := by
  have hsym : ∀ i j, p (idx i j) = p (idx j i) := fun i j =>
    sub_eq_zero.mp (by simpa using hpX _ (symPoly_mem i j))
  have hmin : ∀ i j a b, p (idx i a) * p (idx j b) = p (idx i b) * p (idx j a) := fun i j a b =>
    sub_eq_zero.mp (by simpa using hpX _ (minorPoly_mem i j a b))
  have hsq := holoSqrtNear_sq hc hp
  have hpk : p (idx k k) ≠ 0 := by
    rw [← hsq]; exact mul_ne_zero (holoSqrtNear_ne_zero _ hc) (holoSqrtNear_ne_zero _ hc)
  ext m
  obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
  rw [show idxEquiv (i, j) = idx i j from rfl, quotMap_idx]
  simp only [locInv]
  rw [div_mul_div_comm, hsq, div_eq_iff hpk, hsym j k]
  exact hmin i k k j

lemma locInv_quotMap {x₀ x : Fin 4 → ℂ} {k : Fin 4} (hk : x₀ k ≠ 0)
    (hxdom : quotMap x ∈ locInvDom (x₀ k) k) (hnear : ‖x k - x₀ k‖ < ‖x₀ k‖) :
    locInv (x₀ k) k (quotMap x) = x := by
  have hq : quotMap (locInv (x₀ k) k (quotMap x)) = quotMap x :=
    quotMap_locInv hk hxdom (by rw [affineZeroLocus_eq_range]; exact ⟨x, rfl⟩)
  rcases (quotMap_eq_iff _ _).mp hq with heq | hneg
  · exact heq
  · exfalso
    have hkk : locInv (x₀ k) k (quotMap x) k = -x k := congr_fun hneg k
    have hs : locInv (x₀ k) k (quotMap x) k = holoSqrtNear (x₀ k) (x k * x k) := by
      have hsq := holoSqrtNear_sq hk hxdom
      simp only [quotMap_idx] at hsq
      simp only [locInv, quotMap_idx]
      set s := holoSqrtNear (x₀ k) (x k * x k)
      calc x k * x k / s = s * s / s := by rw [hsq]
        _ = s := mul_div_cancel_right₀ s (holoSqrtNear_ne_zero _ hk)
    rw [hs] at hkk
    -- `holoSqrtNear (x₀ k) (x k * x k) = x₀ k * exp(log((x k / x₀ k)^2) / 2)` has Re(./x₀ k) > 0,
    -- while `-x k / x₀ k` has Re < 0 since `‖x k / x₀ k - 1‖ < 1`.
    have hre_pos : 0 < (holoSqrtNear (x₀ k) (x k * x k) / x₀ k).re := by
      simp only [holoSqrtNear, mul_div_cancel_left₀ _ hk, Complex.exp_re]
      have him_lt : |(Complex.log (x k * x k / (x₀ k * x₀ k)) / 2).im| < Real.pi / 2 := by
        have hlt : (Complex.log (x k * x k / (x₀ k * x₀ k))).im < Real.pi := by
          have h1 := Complex.log_im_le_pi (x k * x k / (x₀ k * x₀ k))
          rcases eq_or_lt_of_le h1 with heq' | hlt'
          · exfalso
            have hslit := ball_one_half_sub_slitPlane hxdom
            simp only [quotMap_idx] at hslit
            rw [Complex.mem_slitPlane_iff_not_le_zero] at hslit
            have : (x k * x k / (x₀ k * x₀ k)).im = 0 ∧ (x k * x k / (x₀ k * x₀ k)).re ≤ 0 := by
              have hne := Complex.slitPlane_ne_zero (ball_one_half_sub_slitPlane hxdom)
              simp only [quotMap_idx] at hne
              rw [← Complex.exp_log hne]
              simp [Complex.exp_im, Complex.exp_re, heq', Real.sin_pi, Real.cos_pi,
                le_of_lt (Real.exp_pos _)]
            exact hslit ⟨this.2, this.1⟩
          · exact hlt'
        have hgt := Complex.neg_pi_lt_log_im (x k * x k / (x₀ k * x₀ k))
        rw [Complex.div_ofNat_im, abs_lt]
        constructor <;> linarith
      rw [abs_lt] at him_lt
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨him_lt.1, him_lt.2⟩)
    have hre_neg : (-x k / x₀ k).re < 0 := by
      have h1 : ‖x k / x₀ k - 1‖ < 1 := by
        rw [show x k / x₀ k - 1 = (x k - x₀ k) / x₀ k by field_simp, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hk)).mpr hnear
      have h2 : -1 < (x k / x₀ k - 1).re :=
        (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).1
      simp only [Complex.sub_re, Complex.one_re, neg_div, Complex.neg_re] at h2 ⊢
      linarith
    rw [hkk] at hre_pos
    linarith

lemma exists_chart_ball {x₀ : Fin 4 → ℂ} (hx₀ : x₀ ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      IsSubmanifoldChart 4 (regularLocus 4 quotIdeal) (Metric.ball x₀ δ) quotMap := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀
  have hopen : IsOpen (quotMap ⁻¹' locInvDom (x₀ k) k) :=
    (isOpen_locInvDom (x₀ k) k).preimage contDiff_quotMap.continuous
  have hmem : x₀ ∈ quotMap ⁻¹' locInvDom (x₀ k) k := quotMap_mem_locInvDom hk
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hopen x₀ hmem
  let δ := min r (min δ₁ ‖x₀ k‖)
  have hδ : 0 < δ := lt_min hr (lt_min hδ₁ (norm_pos_iff.mpr hk))
  have hnear : ∀ x ∈ Metric.ball x₀ δ, ‖x k - x₀ k‖ < ‖x₀ k‖ := fun x hx => by
    calc ‖x k - x₀ k‖ ≤ ‖x - x₀‖ := norm_le_pi_norm (x - x₀) k
      _ < δ := by simpa [dist_eq_norm] using hx
      _ ≤ ‖x₀ k‖ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdom : ∀ x ∈ Metric.ball x₀ δ, quotMap x ∈ locInvDom (x₀ k) k := fun x hx =>
    hsub₁ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hx)
  have hne0 : ∀ x ∈ Metric.ball x₀ δ, x ≠ 0 := fun x hx h0 => by
    have := hnear x hx
    simp [h0] at this
  refine ⟨δ, hδ, min_le_left _ _, Metric.isOpen_ball, contDiff_quotMap.contDiffOn,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [regularLocus_eq]
    refine ⟨?_, fun h0 => hne0 x hx ((quotMap_eq_zero_iff x).mp h0)⟩
    rw [affineZeroLocus_eq_range]; exact ⟨x, rfl⟩
  · intro x hx y hy hxy
    have hlx := locInv_quotMap hk (hdom x hx) (hnear x hx)
    have hly := locInv_quotMap hk (hdom y hy) (hnear y hy)
    rw [← hlx, ← hly, hxy]
  · intro V hVD hVopen
    have hcont : ContinuousOn (locInv (x₀ k) k) (locInvDom (x₀ k) k) :=
      (contDiffOn_locInv hk k).continuousOn
    obtain ⟨W₀, hW₀open, hW₀eq⟩ := continuousOn_iff'.mp hcont V hVopen
    refine ⟨W₀ ∩ locInvDom (x₀ k) k, hW₀open.inter (isOpen_locInvDom _ _), ?_⟩
    ext p
    constructor
    · rintro ⟨x, hxV, rfl⟩
      have hxD := hVD hxV
      have hdx := hdom x hxD
      have hpre : quotMap x ∈ locInv (x₀ k) k ⁻¹' V ∩ locInvDom (x₀ k) k :=
        ⟨by simp [locInv_quotMap hk hdx (hnear x hxD), hxV], hdx⟩
      rw [hW₀eq] at hpre
      refine ⟨hpre, ?_⟩
      rw [regularLocus_eq]
      exact ⟨by rw [affineZeroLocus_eq_range]; exact ⟨x, rfl⟩,
        fun h0 => hne0 x hxD ((quotMap_eq_zero_iff x).mp h0)⟩
    · rintro ⟨hpW, hpS⟩
      have hpW' : p ∈ locInv (x₀ k) k ⁻¹' V ∩ locInvDom (x₀ k) k := by rwa [hW₀eq]
      exact ⟨locInv (x₀ k) k p, hpW'.1, quotMap_locInv hk hpW'.2 hpS.1⟩
  · intro x hx; exact fderiv_quotMap_injective (hne0 x hx)

/-! ### Section 3: The holomorphic symplectic form `σ` on `X^reg = X \ {0}` -/

/-- The standard holomorphic symplectic form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℂ⁴`. -/
def omega4 (a b : Fin 4 → ℂ) : ℂ :=
  a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2

/-- Continuous bilinear version of `omega4` for clean differentiation. -/
noncomputable def omega4CLM : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] ℂ :=
  let pr : Fin 4 → (Fin 4 → ℂ) →L[ℂ] ℂ :=
    fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i
  (pr 0).smulRight (pr 1) - (pr 1).smulRight (pr 0) +
    (pr 2).smulRight (pr 3) - (pr 3).smulRight (pr 2)

lemma omega4CLM_apply (a b : Fin 4 → ℂ) : omega4CLM a b = omega4 a b := by
  simp [omega4CLM, omega4]

lemma omega4_add_left (a₁ a₂ b : Fin 4 → ℂ) :
    omega4 (a₁ + a₂) b = omega4 a₁ b + omega4 a₂ b := by
  simp only [omega4, Pi.add_apply]; ring

lemma omega4_smul_left (c : ℂ) (a b : Fin 4 → ℂ) :
    omega4 (c • a) b = c * omega4 a b := by
  simp only [omega4, Pi.smul_apply, smul_eq_mul]; ring

lemma omega4_add_right (a b₁ b₂ : Fin 4 → ℂ) :
    omega4 a (b₁ + b₂) = omega4 a b₁ + omega4 a b₂ := by
  simp only [omega4, Pi.add_apply]; ring

lemma omega4_smul_right (c : ℂ) (a b : Fin 4 → ℂ) :
    omega4 a (c • b) = c * omega4 a b := by
  simp only [omega4, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
lemma omega4_self (a : Fin 4 → ℂ) : omega4 a a = 0 := by
  simp only [omega4]; ring

lemma omega4_swap (a b : Fin 4 → ℂ) : omega4 a b = -omega4 b a := by
  simp only [omega4]; ring

@[simp]
lemma omega4_neg_neg (a b : Fin 4 → ℂ) : omega4 (-a) (-b) = omega4 a b := by
  simp only [omega4, Pi.neg_apply]; ring

lemma omega4_nondeg {a : Fin 4 → ℂ} (h : ∀ b, omega4 a b = 0) : a = 0 := by
  have h0 := h (Pi.single 1 1)
  have h1 := h (Pi.single 0 1)
  have h2 := h (Pi.single 3 1)
  have h3 := h (Pi.single 2 1)
  simp [omega4] at h0 h1 h2 h3
  ext i; fin_cases i <;> assumption

/-- The descended holomorphic symplectic form `σ` on `X^reg = (ℂ⁴ \ {0}) / {±1}`. -/
noncomputable def quotSigma (p V W : Fin 16 → ℂ) : ℂ :=
  letI := Classical.propDecidable
  if h : ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ quotMap x = p then
    let x := Classical.choose h
    let k := Classical.choose (Function.ne_iff.mp (Classical.choose_spec h).1)
    omega4 (invDqAt x k V) (invDqAt x k W)
  else 0

lemma quotSigma_quotMap {x : Fin 4 → ℂ} (hx : x ≠ 0) (a b : Fin 4 → ℂ) :
    quotSigma (quotMap x) (fderiv ℂ quotMap x a) (fderiv ℂ quotMap x b) = omega4 a b := by
  have hex : ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ quotMap y = quotMap x := ⟨x, hx, rfl⟩
  classical
  have hstep : ∀ (y : Fin 4 → ℂ) (k : Fin 4), quotMap y = quotMap x → y k ≠ 0 →
      omega4 (invDqAt y k (fderiv ℂ quotMap x a)) (invDqAt y k (fderiv ℂ quotMap x b)) =
        omega4 a b := by
    intro y k hyq hk
    rcases (quotMap_eq_iff y x).mp hyq with rfl | hneg
    · rw [invDqAt_fderiv hk, invDqAt_fderiv hk]
    · have hfd : ∀ v, fderiv ℂ quotMap x v = fderiv ℂ quotMap y (-v) := fun v => by
        ext m; obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
        have hx' : x = -y := by rw [hneg, neg_neg]
        change fderiv ℂ quotMap x v (idx i j) = fderiv ℂ quotMap y (-v) (idx i j)
        simp only [hx', fderiv_quotMap_apply, Pi.neg_apply]; ring
      rw [hfd a, hfd b, invDqAt_fderiv hk, invDqAt_fderiv hk, omega4_neg_neg]
  unfold quotSigma
  rw [dif_pos hex]
  exact hstep _ _ (Classical.choose_spec hex).2
    (Classical.choose_spec (Function.ne_iff.mp (Classical.choose_spec hex).1))

lemma quotSigma_isHolomorphicSymplectic :
    IsHolomorphicSymplecticOnReg 2 quotIdeal quotSigma := by
  have h22 : 2 * 2 = 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [h22, regularLocus_eq] at hp
    have hxmem : p ∈ Set.range quotMap := affineZeroLocus_eq_range ▸ hp.1
    rcases hxmem with ⟨x, rfl⟩
    have hx : x ≠ 0 := fun h => hp.2 (by rw [h, quotMap_zero])
    obtain ⟨δ, hδ, _, hchart⟩ := exists_chart_ball hx 1 one_pos
    exact ⟨Metric.ball x δ, quotMap, hchart, ⟨x, Metric.mem_ball_self hδ, rfl⟩⟩
  · intro p hp
    rw [h22, regularLocus_eq] at hp
    have hxmem : p ∈ Set.range quotMap := affineZeroLocus_eq_range ▸ hp.1
    rcases hxmem with ⟨x, rfl⟩
    have hx : x ≠ 0 := fun h => hp.2 (by rw [h, quotMap_zero])
    have htan := zariskiTangent_quotMap hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v₁ v₂ w hv₁ hv₂ hw
      rw [htan] at hv₁ hv₂ hw; rcases hv₁ with ⟨a₁, rfl⟩; rcases hv₂ with ⟨a₂, rfl⟩; rcases hw with ⟨b, rfl⟩
      simp only [dqLinear, ContinuousLinearMap.coe_coe]
      rw [← map_add, quotSigma_quotMap hx, quotSigma_quotMap hx, quotSigma_quotMap hx, omega4_add_left]
    · intro c v w hv hw
      rw [htan] at hv hw; rcases hv with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
      simp only [dqLinear, ContinuousLinearMap.coe_coe]
      rw [← map_smul, quotSigma_quotMap hx, quotSigma_quotMap hx, omega4_smul_left]
    · intro v w₁ w₂ hv hw₁ hw₂
      rw [htan] at hv hw₁ hw₂; rcases hv with ⟨a, rfl⟩; rcases hw₁ with ⟨b₁, rfl⟩; rcases hw₂ with ⟨b₂, rfl⟩
      simp only [dqLinear, ContinuousLinearMap.coe_coe]
      rw [← map_add, quotSigma_quotMap hx, quotSigma_quotMap hx, quotSigma_quotMap hx, omega4_add_right]
    · intro c v w hv hw
      rw [htan] at hv hw; rcases hv with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
      simp only [dqLinear, ContinuousLinearMap.coe_coe]
      rw [← map_smul, quotSigma_quotMap hx, quotSigma_quotMap hx, omega4_smul_right]
    · intro v hv
      rw [htan] at hv
      obtain ⟨a, rfl⟩ := hv
      change quotSigma _ (fderiv ℂ quotMap x a) (fderiv ℂ quotMap x a) = 0
      rw [quotSigma_quotMap hx, omega4_self]
    · intro v hv hall
      rw [htan] at hv
      obtain ⟨a, rfl⟩ := hv
      have ha : a = 0 := omega4_nondeg fun b => by
        have hb : fderiv ℂ quotMap x b ∈ zariskiTangent quotIdeal (quotMap x) := by
          rw [htan]; exact ⟨b, rfl⟩
        simpa [dqLinear, quotSigma_quotMap hx] using hall _ hb
      simp [dqLinear, ha]
  · intro D φ hchart
    have hlocal : ∀ u₀ ∈ D, ∃ D₀ : Set (Fin 4 → ℂ), IsOpen D₀ ∧ u₀ ∈ D₀ ∧ D₀ ⊆ D ∧
        ∃ ψ : (Fin 4 → ℂ) → (Fin 4 → ℂ), ContDiffOn ℂ ⊤ ψ D₀ ∧
          ∀ u ∈ D₀, ∀ a b : Fin 4 → ℂ,
            quotSigma (φ u) (fderiv ℂ φ u a) (fderiv ℂ φ u b) =
              omega4 (fderiv ℂ ψ u a) (fderiv ℂ ψ u b) := by
      intro u₀ hu₀
      have hφu₀ := hchart.2.2.1 hu₀
      rw [regularLocus_eq] at hφu₀
      have hx0m : φ u₀ ∈ Set.range quotMap := affineZeroLocus_eq_range ▸ hφu₀.1
      obtain ⟨x₀, hx₀eq⟩ := hx0m
      have hx₀ : x₀ ≠ 0 := fun h => hφu₀.2 (by rw [← hx₀eq, h, quotMap_zero])
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀
      have hφcont : ContinuousOn φ D := hchart.2.1.continuousOn
      obtain ⟨U₁, hU₁open, hU₁eq⟩ :=
        continuousOn_iff'.mp hφcont (locInvDom (x₀ k) k) (isOpen_locInvDom _ _)
      let D₀ := U₁ ∩ D
      have hD₀open : IsOpen D₀ := hU₁open.inter hchart.1
      have hu₀D₀ : u₀ ∈ D₀ := by
        have : u₀ ∈ φ ⁻¹' locInvDom (x₀ k) k ∩ D :=
          ⟨by simpa [← hx₀eq] using quotMap_mem_locInvDom hk, hu₀⟩
        rwa [hU₁eq] at this
      have hmaps : Set.MapsTo φ D₀ (locInvDom (x₀ k) k) := fun u hu => by
        have : u ∈ φ ⁻¹' locInvDom (x₀ k) k ∩ D := by rwa [hU₁eq]
        exact this.1
      let ψ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := locInv (x₀ k) k ∘ φ
      have hψsmooth : ContDiffOn ℂ ⊤ ψ D₀ :=
        (contDiffOn_locInv hk k).comp (hchart.2.1.mono Set.inter_subset_right) hmaps
      have hψdiff : DifferentiableOn ℂ ψ D₀ := hψsmooth.differentiableOn (by simp)
      refine ⟨D₀, hD₀open, hu₀D₀, Set.inter_subset_right, ψ, hψsmooth, ?_⟩
      intro u hu a b
      have huD : u ∈ D := hu.2
      have hqψ : ∀ y ∈ D₀, quotMap (ψ y) = φ y := fun y hy =>
        quotMap_locInv hk (hmaps hy) (hchart.2.2.1 hy.2).1
      have hψne : ψ u ≠ 0 := fun h0 => by
        have hreg := ((Set.ext_iff.mp regularLocus_eq _).mp (hchart.2.2.1 huD)).2
        exact hreg (by rw [← hqψ u hu, h0, quotMap_zero])
      have hfd_eq : fderiv ℂ φ u = (fderiv ℂ quotMap (ψ u)).comp (fderiv ℂ ψ u) := by
        have hev : (quotMap ∘ ψ) =ᶠ[nhds u] φ :=
          Filter.eventually_of_mem (hD₀open.mem_nhds hu) fun y hy => hqψ y hy
        rw [← hev.fderiv_eq]
        exact fderiv_comp (g := quotMap) (f := ψ) u ((contDiff_quotMap.differentiable (by simp)).differentiableAt)
          (hψdiff.differentiableAt (hD₀open.mem_nhds hu))
      rw [hfd_eq, ← hqψ u hu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        quotSigma_quotMap hψne]
    refine ⟨?_, ?_⟩
    · intro a b u₀ hu₀
      obtain ⟨D₀, hD₀open, hu₀D₀, _, ψ, hψ, heq⟩ := hlocal u₀ hu₀
      have hda : ContDiffOn ℂ ⊤ (fun u => fderiv ℂ ψ u a) D₀ :=
        ((hψ.fderiv_of_isOpen hD₀open (m := ⊤) le_rfl).clm_apply contDiffOn_const)
      have hdb : ContDiffOn ℂ ⊤ (fun u => fderiv ℂ ψ u b) D₀ :=
        ((hψ.fderiv_of_isOpen hD₀open (m := ⊤) le_rfl).clm_apply contDiffOn_const)
      have hsm : ContDiffOn ℂ ⊤ (fun u => omega4CLM (fderiv ℂ ψ u a) (fderiv ℂ ψ u b)) D₀ :=
        (omega4CLM.contDiff.comp_contDiffOn hda).clm_apply hdb
      have hsm' : ContDiffAt ℂ ⊤ (fun u => omega4 (fderiv ℂ ψ u a) (fderiv ℂ ψ u b)) u₀ := by
        simpa only [omega4CLM_apply] using hsm.contDiffAt (hD₀open.mem_nhds hu₀D₀)
      have hev : (fun u => quotSigma (φ u) (fderiv ℂ φ u a) (fderiv ℂ φ u b)) =ᶠ[nhds u₀]
          (fun u => omega4 (fderiv ℂ ψ u a) (fderiv ℂ ψ u b)) :=
        Filter.eventually_of_mem (hD₀open.mem_nhds hu₀D₀) fun u hu => heq u hu a b
      exact (hsm'.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro u₀ hu₀ a b c
      obtain ⟨D₀, hD₀open, hu₀D₀, _, ψ, hψ, heq⟩ := hlocal u₀ hu₀
      have hψat : ContDiffAt ℂ ⊤ ψ u₀ := hψ.contDiffAt (hD₀open.mem_nhds hu₀D₀)
      let d2 : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
        fderiv ℂ (fderiv ℂ ψ) u₀
      have hsym : ∀ v w, d2 v w = d2 w v :=
        hψat.isSymmSndFDerivAt (n := ⊤) (by simp)
      have hfd1 : ∀ v : Fin 4 → ℂ,
          HasFDerivAt (fun y => fderiv ℂ ψ y v) ((ContinuousLinearMap.apply ℂ _ v).comp d2) u₀ := fun v => by
        have h1 : HasFDerivAt (fderiv ℂ ψ) d2 u₀ :=
          (((hψ.fderiv_of_isOpen hD₀open (m := ⊤) (by simp)).differentiableOn (by simp)).differentiableAt
            (hD₀open.mem_nhds hu₀D₀)).hasFDerivAt
        exact (ContinuousLinearMap.apply ℂ (Fin 4 → ℂ) v).hasFDerivAt.comp u₀ h1
      have hterm : ∀ p q r : Fin 4 → ℂ,
          fderiv ℂ (fun y => quotSigma (φ y) (fderiv ℂ φ y p) (fderiv ℂ φ y q)) u₀ r =
            omega4 (d2 r p) (fderiv ℂ ψ u₀ q) + omega4 (fderiv ℂ ψ u₀ p) (d2 r q) := by
        intro p q r
        have hev : (fun y => quotSigma (φ y) (fderiv ℂ φ y p) (fderiv ℂ φ y q)) =ᶠ[nhds u₀]
            (fun y => omega4CLM (fderiv ℂ ψ y p) (fderiv ℂ ψ y q)) :=
          Filter.eventually_of_mem (hD₀open.mem_nhds hu₀D₀) fun y hy => by
            change quotSigma _ _ _ = omega4CLM _ _
            rw [omega4CLM_apply, heq y hy p q]
        rw [hev.fderiv_eq]
        have hbil := omega4CLM.isBoundedBilinearMap.hasFDerivAt (fderiv ℂ ψ u₀ p, fderiv ℂ ψ u₀ q)
        have hpair : HasFDerivAt (fun y => (fderiv ℂ ψ y p, fderiv ℂ ψ y q))
            (((ContinuousLinearMap.apply ℂ _ p).comp d2).prod ((ContinuousLinearMap.apply ℂ _ q).comp d2)) u₀ :=
          (hfd1 p).prodMk (hfd1 q)
        have hcomp := hbil.comp u₀ hpair
        change fderiv ℂ ((fun ab : (Fin 4 → ℂ) × (Fin 4 → ℂ) => omega4CLM ab.1 ab.2) ∘
          (fun y => (fderiv ℂ ψ y p, fderiv ℂ ψ y q))) u₀ r = _
        rw [hcomp.fderiv]
        simp [omega4CLM_apply, add_comm]
      rw [hterm b c a, hterm a c b, hterm a b c]
      rw [hsym b a, hsym c a, hsym c b,
        omega4_swap (fderiv ℂ ψ u₀ b) (d2 a c),
        omega4_swap (fderiv ℂ ψ u₀ a) (d2 b c)]
      ring

/-! ### Section 4: The strong log resolution `π : X̃ = Tot(O_{ℙ³}(-2)) → X` -/

/-- The underlying set of `X̃ = Bl₀(ℂ⁴ / {±1}) ⊆ ℂ¹⁶ × M₄(ℂ)`, using Hermitian rank-`1`
projections `P` to represent points of `ℙ³` without quotients. -/
def xtildeSet : Set ((Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ) :=
  {zp | (∀ i j, zp.1 (idx i j) = zp.1 (idx j i)) ∧
    zp.2.conjTranspose = zp.2 ∧
    zp.2.trace = 1 ∧
    (∀ i j k l, zp.2 i k * zp.2 j l = zp.2 i l * zp.2 j k) ∧
    (∀ i j, ∑ r : Fin 4, zp.2 i r * zp.1 (idx r j) = zp.1 (idx i j))}

/-- The total space `X̃` of the resolution. -/
abbrev Xtilde : Type := ↥xtildeSet

/-- The blow-up projection `π : X̃ → ℂ¹⁶`. -/
def resProj (zp : Xtilde) : Fin 16 → ℂ := zp.1.1

lemma xtilde_exists_diag (zp : Xtilde) : ∃ k : Fin 4, zp.1.2 k k ≠ 0 := by
  by_contra hall
  push Not at hall
  have htr : zp.1.2.trace = 0 := Finset.sum_eq_zero fun k _ => hall k
  exact one_ne_zero (zp.2.2.2.1.symm.trans htr)

lemma xtilde_P_self_adj (zp : Xtilde) (i j : Fin 4) :
    star (zp.1.2 j i) = zp.1.2 i j :=
  congr_fun (congr_fun zp.2.2.1 i) j

lemma xtilde_Z_formula (zp : Xtilde) {k : Fin 4} (hk : zp.1.2 k k ≠ 0) (i j : Fin 4) :
    zp.1.1 (idx i j) =
      zp.1.1 (idx k k) * (zp.1.2 i k / zp.1.2 k k) * (zp.1.2 j k / zp.1.2 k k) := by
  have hcol : ∀ a b, zp.1.1 (idx a b) = (zp.1.2 a k / zp.1.2 k k) * zp.1.1 (idx k b) := by
    intro a b
    rw [div_mul_eq_mul_div, eq_div_iff hk, mul_comm]
    calc zp.1.2 k k * zp.1.1 (idx a b)
        = zp.1.2 k k * ∑ r : Fin 4, zp.1.2 a r * zp.1.1 (idx r b) := by rw [zp.2.2.2.2.2 a b]
      _ = ∑ r : Fin 4, (zp.1.2 a r * zp.1.2 k k) * zp.1.1 (idx r b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin 4, (zp.1.2 a k * zp.1.2 k r) * zp.1.1 (idx r b) := by
          refine Finset.sum_congr rfl fun r _ => by rw [zp.2.2.2.2.1 a k r k]
      _ = zp.1.2 a k * ∑ r : Fin 4, zp.1.2 k r * zp.1.1 (idx r b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = zp.1.2 a k * zp.1.1 (idx k b) := by rw [zp.2.2.2.2.2 k b]
  rw [hcol i j, zp.2.1 k j, hcol j k]
  ring

lemma xtilde_P_formula (zp : Xtilde) {k : Fin 4} (hk : zp.1.2 k k ≠ 0) (i j : Fin 4) :
    let u : Fin 4 → ℂ := fun r => zp.1.2 r k / zp.1.2 k k
    zp.1.2 i j = u i * star (u j) / ((∑ r : Fin 4, ‖u r‖ ^ 2 : ℝ) : ℂ) := by
  intro u
  have hsum : ((∑ r : Fin 4, ‖u r‖ ^ 2 : ℝ) : ℂ) = 1 / zp.1.2 k k := by
    have hterm : ∀ r : Fin 4, ((‖u r‖ ^ 2 : ℝ) : ℂ) = zp.1.2 r r / zp.1.2 k k := by
      intro r
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      simp only [u, star_div₀]
      rw [div_mul_div_comm, xtilde_P_self_adj zp k r, xtilde_P_self_adj zp k k,
        zp.2.2.2.2.1 r k k r, mul_div_mul_right _ _ hk]
    rw [Complex.ofReal_sum]
    simp_rw [hterm, ← Finset.sum_div]
    change zp.1.2.trace / zp.1.2 k k = 1 / zp.1.2 k k
    rw [zp.2.2.2.1]
  rw [hsum]
  simp only [u, star_div₀, xtilde_P_self_adj zp k j, xtilde_P_self_adj zp k k]
  have hrel := zp.2.2.2.2.1 i k k j
  field_simp
  linear_combination -hrel

/-- Given chart index `k : Fin 4` and chart coordinates `w : Fin 4 → ℂ`, reconstruct the affine
homogeneous vector `u : Fin 4 → ℂ` with `u k = 1` and remaining entries `w 1, w 2, w 3`. -/
def vecOfChart (k : Fin 4) (w : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  if i = k then 1
  else if hlt : i < k then w ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2⟩
  else w i

/-- For `s : Fin 3`, `k.succAbove s` is the `s`-th index in `Fin 4 \ {k}`. -/
lemma vecOfChart_self (k : Fin 4) (w : Fin 4 → ℂ) : vecOfChart k w k = 1 := by
  simp [vecOfChart]

lemma vecOfChart_succAbove (k : Fin 4) (w : Fin 4 → ℂ) (s : Fin 3) :
    vecOfChart k w (k.succAbove s) = w s.succ := by
  have hne : k.succAbove s ≠ k := Fin.succAbove_ne k s
  unfold vecOfChart
  rw [if_neg hne]
  by_cases hs : s.castSucc < k
  · have h1 : k.succAbove s = s.castSucc := Fin.succAbove_of_castSucc_lt k s hs
    have hlt : k.succAbove s < k := h1 ▸ hs
    rw [dif_pos hlt]
    congr 1; ext; simp [h1]
  · have hle : k ≤ s.castSucc := le_of_not_gt hs
    have h1 : k.succAbove s = s.succ := Fin.succAbove_of_le_castSucc k s hle
    have hnlt : ¬ k.succAbove s < k := by
      rw [h1]; exact not_lt.mpr (le_trans hle (Fin.castSucc_le_succ s))
    rw [dif_neg hnlt, h1]

lemma contDiff_vecOfChart (k : Fin 4) : ContDiff ℂ ⊤ (vecOfChart k) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases hik : i = k
  · subst hik; simpa [vecOfChart] using contDiff_const
  · by_cases hlt : i < k
    · have hlt' : i.1 + 1 < 4 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2
      simpa [vecOfChart, hik, hlt] using contDiff_apply ℂ ℂ (⟨i.1 + 1, hlt'⟩ : Fin 4)
    · simpa [vecOfChart, hik, hlt] using contDiff_apply ℂ ℂ i

lemma sum_norm_sq_pos (u : Fin 4 → ℂ) {k : Fin 4} (hk : u k ≠ 0) :
    0 < ∑ r : Fin 4, ‖u r‖ ^ 2 :=
  Finset.sum_pos' (fun r _ => sq_nonneg ‖u r‖) ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩

/-- Hermitian rank-`1` projection onto `ℂ · u`. -/
noncomputable def rankOneProj (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => u i * star (u j) / ((∑ r : Fin 4, ‖u r‖ ^ 2 : ℝ) : ℂ)

lemma mkXtilde_mem (t : ℂ) (u : Fin 4 → ℂ) {k : Fin 4} (hk : u k ≠ 0) :
    ((fun m : Fin 16 => t * u (idxEquiv.symm m).1 * u (idxEquiv.symm m).2), rankOneProj u) ∈
      xtildeSet := by
  have hpos : 0 < ∑ r : Fin 4, ‖u r‖ ^ 2 := sum_norm_sq_pos u hk
  have hS : ((∑ r : Fin 4, ‖u r‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm : ∀ r : Fin 4, u r * star (u r) = ((‖u r‖ ^ 2 : ℝ) : ℂ) := fun r => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp [idx]; ring
  · ext i j
    simp [rankOneProj, Matrix.conjTranspose_apply, Complex.conj_ofReal, mul_comm]
  · simp only [Matrix.trace, Matrix.diag, rankOneProj, Matrix.of_apply, hnorm, ← Finset.sum_div,
      ← Complex.ofReal_sum]
    exact div_self hS
  · intro i j a b
    simp only [rankOneProj, Matrix.of_apply]
    field_simp
  · intro i j
    simp only [rankOneProj, Matrix.of_apply, idx, Equiv.symm_apply_apply]
    have hsum : ∑ r : Fin 4,
        u i * star (u r) / ((∑ q : Fin 4, ‖u q‖ ^ 2 : ℝ) : ℂ) * (t * u r * u j) =
        (t * u i * u j / ((∑ q : Fin 4, ‖u q‖ ^ 2 : ℝ) : ℂ)) *
          ∑ r : Fin 4, u r * star (u r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    simp_rw [hnorm, ← Complex.ofReal_sum]
    exact div_mul_cancel₀ _ hS

/-- Forward coordinate map of chart `k` on `X̃`. -/
noncomputable def chartToFun (k : Fin 4) (zp : Xtilde) : Fin 4 → ℂ :=
  Fin.cons (zp.1.1 (idx k k)) (fun s : Fin 3 => zp.1.2 (k.succAbove s) k / zp.1.2 k k)

/-- Inverse coordinate map of chart `k` on `X̃`. -/
noncomputable def chartInvFun (k : Fin 4) (w : Fin 4 → ℂ) : Xtilde :=
  ⟨((fun m => w 0 * vecOfChart k w (idxEquiv.symm m).1 * vecOfChart k w (idxEquiv.symm m).2),
    rankOneProj (vecOfChart k w)),
    mkXtilde_mem (w 0) (vecOfChart k w) (k := k) (by simp [vecOfChart_self])⟩

lemma vecOfChart_chartToFun (k : Fin 4) (zp : Xtilde) (hk : zp.1.2 k k ≠ 0) :
    vecOfChart k (chartToFun k zp) = fun i => zp.1.2 i k / zp.1.2 k k := by
  ext i
  by_cases hik : i = k
  · subst hik; rw [vecOfChart_self, div_self hk]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hik
    rw [vecOfChart_succAbove]
    simp [chartToFun]

/-- The `k`-th affine holomorphic chart `U_k ≃ ℂ⁴` on `X̃`. -/
noncomputable def chartK (k : Fin 4) : OpenPartialHomeomorph Xtilde (Fin 4 → ℂ) where
  toFun := chartToFun k
  invFun := chartInvFun k
  source := {zp : Xtilde | zp.1.2 k k ≠ 0}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    change rankOneProj (vecOfChart k w) k k ≠ 0
    have hpos := sum_norm_sq_pos (vecOfChart k w) (k := k) (by simp [vecOfChart_self])
    have hS : ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [rankOneProj, Matrix.of_apply, vecOfChart_self, star_one, mul_one]
    exact div_ne_zero one_ne_zero hS
  left_inv' zp hzp := by
    apply Subtype.ext
    apply Prod.ext
    · ext m
      obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
      simp only [chartInvFun, vecOfChart_chartToFun k zp hzp, Equiv.symm_apply_apply]
      have h0 : chartToFun k zp 0 = zp.1.1 (idx k k) := rfl
      rw [h0]
      exact (xtilde_Z_formula zp hzp i j).symm
    · ext i j
      simp only [chartInvFun, rankOneProj, Matrix.of_apply, vecOfChart_chartToFun k zp hzp]
      exact (xtilde_P_formula zp hzp i j).symm
  right_inv' w _ := by
    have hpos := sum_norm_sq_pos (vecOfChart k w) (k := k) (by simp [vecOfChart_self])
    have hS : ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    ext i
    refine Fin.cases ?_ (fun s => ?_) i
    · simp [chartToFun, chartInvFun, idx, vecOfChart_self]
    · simp only [chartToFun, Fin.cons_succ, chartInvFun, rankOneProj, Matrix.of_apply,
        vecOfChart_self, star_one, mul_one]
      rw [div_div_div_cancel_right₀ hS, div_one, vecOfChart_succAbove]
  open_source := isOpen_ne.preimage ((continuous_snd.comp continuous_subtype_val).matrix_elem k k)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_pi.mpr fun i => Fin.cases ?_ (fun s => ?_) i
    · exact ((continuous_apply (idx k k)).comp
        (continuous_fst.comp continuous_subtype_val)).continuousOn
    · have hnum : Continuous fun zp : Xtilde => zp.1.2 (k.succAbove s) k :=
        (continuous_snd.comp continuous_subtype_val).matrix_elem (k.succAbove s) k
      have hden : Continuous fun zp : Xtilde => zp.1.2 k k :=
        (continuous_snd.comp continuous_subtype_val).matrix_elem k k
      exact hnum.continuousOn.div hden.continuousOn fun _ h => h
  continuousOn_invFun := by
    have hu : Continuous (vecOfChart k) := (contDiff_vecOfChart k).continuous
    have hS : Continuous fun w : Fin 4 → ℂ =>
        ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun r _ => ((continuous_apply r).comp hu).norm.pow 2)
    have hZ : Continuous fun w : Fin 4 → ℂ =>
        fun m : Fin 16 => w 0 * vecOfChart k w (idxEquiv.symm m).1 *
          vecOfChart k w (idxEquiv.symm m).2 :=
      continuous_pi fun m =>
        by fun_prop
    have hP : Continuous fun w : Fin 4 → ℂ => rankOneProj (vecOfChart k w) := by
      refine continuous_matrix fun i j => ?_
      refine (((continuous_apply i).comp hu).mul
        (continuous_star.comp ((continuous_apply j).comp hu))).div hS fun w => ?_
      have hpos := sum_norm_sq_pos (vecOfChart k w) (k := k) (by simp [vecOfChart_self])
      exact Complex.ofReal_ne_zero.mpr (by simpa using hpos.ne')
    exact (Continuous.subtype_mk (hZ.prodMk hP) _).continuousOn

/-- Preferred chart index for a point of `X̃`. -/
noncomputable def prefIdx (zp : Xtilde) : Fin 4 :=
  Classical.choose (xtilde_exists_diag zp)

noncomputable instance : ChartedSpace (Fin 4 → ℂ) Xtilde where
  atlas := Set.range chartK
  chartAt zp := chartK (prefIdx zp)
  mem_chart_source zp := show zp.1.2 (prefIdx zp) (prefIdx zp) ≠ 0 from Classical.choose_spec (xtilde_exists_diag zp)
  chart_mem_atlas zp := ⟨prefIdx zp, rfl⟩

lemma chart_transition_formula (k l : Fin 4) (w : Fin 4 → ℂ)
    (hw : vecOfChart k w l ≠ 0) :
    chartK l ((chartK k).symm w) =
      Fin.cons (w 0 * vecOfChart k w l * vecOfChart k w l)
        (fun s : Fin 3 => vecOfChart k w (l.succAbove s) / vecOfChart k w l) := by
  have hpos := sum_norm_sq_pos (vecOfChart k w) (k := k) (by simp [vecOfChart_self])
  have hS : ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  ext i
  refine Fin.cases ?_ (fun s => ?_) i
  · change (chartInvFun k w).1.1 (idx l l) = _
    simp [chartInvFun, idx]
  · change (chartInvFun k w).1.2 (l.succAbove s) l / (chartInvFun k w).1.2 l l = _
    simp only [chartInvFun, rankOneProj, Matrix.of_apply]
    rw [div_div_div_cancel_right₀ hS]
    have hc : star (vecOfChart k w l) ≠ 0 := star_ne_zero.mpr hw
    exact mul_div_mul_right _ _ hc

lemma chart_symm_mem_source_iff (k l : Fin 4) (w : Fin 4 → ℂ) :
    (chartK k).symm w ∈ (chartK l).source ↔ vecOfChart k w l ≠ 0 := by
  have hpos := sum_norm_sq_pos (vecOfChart k w) (k := k) (by simp [vecOfChart_self])
  have hS : ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  change vecOfChart k w l * star (vecOfChart k w l) /
    ((∑ r : Fin 4, ‖vecOfChart k w r‖ ^ 2 : ℝ) : ℂ) ≠ 0 ↔ vecOfChart k w l ≠ 0
  rw [div_ne_zero_iff]
  refine ⟨fun h => left_ne_zero_of_mul h.1,
    fun h => ⟨mul_ne_zero h (star_ne_zero.mpr h), hS⟩⟩

instance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ⊤ Xtilde := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin 4 → ℂ) ⊤ Xtilde ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  let transFun : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun w =>
    Fin.cons (w 0 * vecOfChart k w l * vecOfChart k w l)
      (fun s : Fin 3 => vecOfChart k w (l.succAbove s) / vecOfChart k w l)
  have hu : ContDiff ℂ ⊤ (vecOfChart k) := contDiff_vecOfChart k
  have hsm : ContDiffOn ℂ ⊤ transFun ((chartK k).symm ≫ₕ chartK l).source := by
    refine contDiffOn_pi.mpr fun i => Fin.cases ?_ (fun s => ?_) i
    · exact (((contDiff_apply ℂ ℂ 0).mul ((contDiff_apply ℂ ℂ l).comp hu)).mul
        ((contDiff_apply ℂ ℂ l).comp hu)).contDiffOn
    · refine (((contDiff_apply ℂ ℂ (l.succAbove s)).comp hu).contDiffOn).div
        (((contDiff_apply ℂ ℂ l).comp hu).contDiffOn) fun w hw => ?_
      exact (chart_symm_mem_source_iff k l w).mp hw.2
  have hcongr : ContDiffOn ℂ ⊤ ((chartK k).symm ≫ₕ chartK l) ((chartK k).symm ≫ₕ chartK l).source :=
    hsm.congr fun w hw => chart_transition_formula k l w ((chart_symm_mem_source_iff k l w).mp hw.2)
  simpa using hcongr

lemma xtilde_connected : ConnectedSpace Xtilde := by
  have hbase : ∃ p₀ : Xtilde, ∀ k : Fin 4, p₀ ∈ Set.range (chartK k).symm := by
    let u : Fin 4 → ℂ := fun _ => 1
    have hm0 := mkXtilde_mem 0 u (k := 0) one_ne_zero
    simp only [zero_mul] at hm0
    let p₀ : Xtilde := ⟨(fun _ => 0, rankOneProj u), hm0⟩
    refine ⟨p₀, fun k => ?_⟩
    have hsrc : p₀ ∈ (chartK k).source := by
      change rankOneProj u k k ≠ 0
      have hpos := sum_norm_sq_pos u (k := 0) one_ne_zero
      have hS : ((∑ r : Fin 4, ‖u r‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simp only [rankOneProj, Matrix.of_apply, u, star_one, mul_one]
      exact div_ne_zero one_ne_zero hS
    exact ⟨chartK k p₀, (chartK k).left_inv hsrc⟩
  obtain ⟨p₀, hp₀⟩ := hbase
  refine @ConnectedSpace.mk Xtilde _ ⟨?_⟩ ⟨p₀⟩
  have hcov : (Set.univ : Set Xtilde) = ⋃ k : Fin 4, Set.range (chartK k).symm := by
    ext zp
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨k, hk⟩ := xtilde_exists_diag zp
    exact ⟨k, chartK k zp, (chartK k).left_inv hk⟩
  rw [hcov]
  refine isPreconnected_of_forall_pair fun x _ y _ => ?_
  have hpc : ∀ k : Fin 4, IsPreconnected (Set.range (chartK k).symm) := fun k => by
    have himg : Set.range (chartK k).symm = (chartK k).symm '' (chartK k).target := by simp [chartK]
    rw [himg]; exact isPreconnected_univ.image _ (chartK k).continuousOn_invFun
  obtain ⟨kx, hkx⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  obtain ⟨ky, hky⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y)
  refine ⟨Set.range (chartK kx).symm ∪ Set.range (chartK ky).symm,
    Set.union_subset (Set.subset_iUnion (fun k => Set.range (chartK k).symm) kx)
      (Set.subset_iUnion (fun k => Set.range (chartK k).symm) ky),
    Or.inl hkx, Or.inr hky,
    (hpc kx).union p₀ (hp₀ kx) (hp₀ ky) (hpc ky)⟩ --

lemma contDiff_resProj_chart (k : Fin 4) :
    ContDiff ℂ ⊤ (resProj ∘ (chartK k).symm) := by
  have hu := contDiff_vecOfChart k
  refine contDiff_pi.mpr fun m => ?_
  have h0 : ContDiff ℂ ⊤ (fun w : Fin 4 → ℂ => w 0) := contDiff_apply ℂ ℂ 0
  have h1 : ContDiff ℂ ⊤ (fun w : Fin 4 → ℂ => vecOfChart k w (idxEquiv.symm m).1) :=
    (contDiff_apply ℂ ℂ (idxEquiv.symm m).1).comp hu
  have h2 : ContDiff ℂ ⊤ (fun w : Fin 4 → ℂ => vecOfChart k w (idxEquiv.symm m).2) :=
    (contDiff_apply ℂ ℂ (idxEquiv.symm m).2).comp hu
  exact (h0.mul h1).mul h2

lemma resProj_contMDiff :
    ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) ⊤ resProj := by
  intro zp
  rw [contMDiffAt_iff]
  refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
  exact (contDiff_resProj_chart (prefIdx zp)).contDiffAt.contDiffWithinAt.congr
    (fun _ _ => rfl) rfl

lemma isClosed_xtildeSet : IsClosed xtildeSet := by
  have h1 : IsClosed {zp : (Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ |
      ∀ i j, zp.1 (idx i j) = zp.1 (idx j i)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply (idx i j)).comp continuous_fst)
        ((continuous_apply (idx j i)).comp continuous_fst)
  have h2 : IsClosed {zp : (Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ |
      zp.2.conjTranspose = zp.2} :=
    isClosed_eq (continuous_snd.matrix_conjTranspose) continuous_snd
  have h3 : IsClosed {zp : (Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ | zp.2.trace = 1} :=
    isClosed_eq (continuous_snd.matrix_trace) continuous_const
  have h4 : IsClosed {zp : (Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ |
      ∀ i j k l, zp.2 i k * zp.2 j l = zp.2 i l * zp.2 j k} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun k => isClosed_iInter fun l =>
        isClosed_eq
          ((continuous_snd.matrix_elem i k).mul (continuous_snd.matrix_elem j l))
          ((continuous_snd.matrix_elem i l).mul (continuous_snd.matrix_elem j k))
  have h5 : IsClosed {zp : (Fin 16 → ℂ) × Matrix (Fin 4) (Fin 4) ℂ |
      ∀ i j, ∑ r : Fin 4, zp.2 i r * zp.1 (idx r j) = zp.1 (idx i j)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq
        (continuous_finsetSum _ fun r _ =>
          (continuous_snd.matrix_elem i r).mul ((continuous_apply (idx r j)).comp continuous_fst))
        ((continuous_apply (idx i j)).comp continuous_fst)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

lemma xtilde_entry_norm_le_one (zp : Xtilde) (i j : Fin 4) : ‖zp.1.2 i j‖ ≤ 1 := by
  have hdiag_nonneg : ∀ r : Fin 4, 0 ≤ (zp.1.2 r r).re ∧ (zp.1.2 r r).im = 0 := by
    intro r
    obtain ⟨k, hk⟩ := xtilde_exists_diag zp
    have hf := xtilde_P_formula zp hk r r
    dsimp only at hf
    have hpos := sum_norm_sq_pos (fun q => zp.1.2 q k / zp.1.2 k k) (k := k)
      (by simp [div_self hk])
    rw [hf, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div]
    exact ⟨div_nonneg (sq_nonneg _) hpos.le, Complex.ofReal_im _⟩
  have hdiag_le : ∀ r : Fin 4, (zp.1.2 r r).re ≤ 1 := by
    intro r
    have htr : ∑ q : Fin 4, (zp.1.2 q q).re = 1 := by
      have := congr_arg Complex.re zp.2.2.2.1
      simpa [Matrix.trace, Matrix.diag] using this
    have hle : (zp.1.2 r r).re ≤ ∑ q : Fin 4, (zp.1.2 q q).re :=
      Finset.single_le_sum (fun q _ => (hdiag_nonneg q).1) (Finset.mem_univ r)
    linarith
  have hsq : ‖zp.1.2 i j‖ ^ 2 = (zp.1.2 i i).re * (zp.1.2 j j).re := by
    have hc : ((‖zp.1.2 i j‖ ^ 2 : ℝ) : ℂ) = zp.1.2 i i * zp.1.2 j j := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, xtilde_P_self_adj zp j i]
      exact zp.2.2.2.2.1 i j j i
    have hre := congr_arg Complex.re hc
    simp only [Complex.ofReal_re, Complex.mul_re, (hdiag_nonneg i).2, (hdiag_nonneg j).2,
      mul_zero, sub_zero] at hre
    exact hre
  have hsq_le : ‖zp.1.2 i j‖ ^ 2 ≤ 1 := by
    rw [hsq]
    nlinarith [(hdiag_nonneg i).1, (hdiag_nonneg j).1, hdiag_le i, hdiag_le j]
  nlinarith [norm_nonneg (zp.1.2 i j)]

lemma resProj_isProperMap : IsProperMap resProj := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨resProj_contMDiff.continuous, fun K hK => ?_⟩
  let B : Set (Matrix (Fin 4) (Fin 4) ℂ) := {P | ∀ i j, ‖P i j‖ ≤ 1}
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ : Fin 4 => isCompact_univ_pi fun _ : Fin 4 =>
      isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (by simp_rw [B, Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (continuous_id.matrix_elem i j).norm continuous_const)
      (fun P hP i _ j _ => by simpa [Metric.mem_closedBall, dist_eq_norm] using hP i j)
  have hsub : Subtype.val '' (resProj ⁻¹' K) ⊆ K ×ˢ B := by
    rintro _ ⟨zp, hzp, rfl⟩
    exact ⟨hzp, fun i j => xtilde_entry_norm_le_one zp i j⟩
  have hcl : IsClosed (Subtype.val '' (resProj ⁻¹' K)) := by
    have heq : Subtype.val '' (resProj ⁻¹' K) = xtildeSet ∩ Prod.fst ⁻¹' K := by
      ext zp
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨zp, h1⟩, h2, rfl⟩
    rw [heq]
    exact isClosed_xtildeSet.inter (hK.isClosed.preimage continuous_fst)
  have hcomp : IsCompact (Subtype.val '' (resProj ⁻¹' K)) := (hK.prod hB).of_isClosed_subset hcl hsub
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp

lemma resProj_range : Set.range resProj = affineZeroLocus quotIdeal := by
  rw [affineZeroLocus_eq_range]
  ext p
  constructor
  · rintro ⟨zp, rfl⟩
    obtain ⟨k, hk⟩ := xtilde_exists_diag zp
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (zp.1.1 (idx k k))
    refine ⟨fun i => s * (zp.1.2 i k / zp.1.2 k k), ?_⟩
    ext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
    rw [show idxEquiv (i, j) = idx i j from rfl, quotMap_idx]
    change s * (zp.1.2 i k / zp.1.2 k k) * (s * (zp.1.2 j k / zp.1.2 k k)) = zp.1.1 (idx i j)
    rw [xtilde_Z_formula zp hk i j, hs]
    ring
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · subst hx
      have hm := mkXtilde_mem 0 (fun _ => 1) (k := 0) one_ne_zero
      have hz : (fun m : Fin 16 => (0 : ℂ) * (1 : ℂ) * 1) = 0 := by ext m; simp
      rw [hz] at hm
      exact ⟨⟨(0, rankOneProj (fun _ => 1)), hm⟩, by simp [resProj]⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hm := mkXtilde_mem 1 x hk
      have hz : (fun m : Fin 16 => (1 : ℂ) * x (idxEquiv.symm m).1 * x (idxEquiv.symm m).2) = quotMap x := by
        ext m; simp [quotMap]
      rw [hz] at hm
      exact ⟨⟨(quotMap x, rankOneProj x), hm⟩, rfl⟩

lemma resProj_bijOn_reg :
    Set.BijOn resProj (resProj ⁻¹' regularLocus 4 quotIdeal) (regularLocus 4 quotIdeal) := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · intro zp₁ h₁ zp₂ h₂ heq
    apply Subtype.ext
    apply Prod.ext heq
    rw [regularLocus_eq] at h₁
    have hxm : zp₁.1.1 ∈ Set.range quotMap := affineZeroLocus_eq_range ▸ h₁.1
    obtain ⟨x, hx⟩ := hxm
    have hxne : x ≠ 0 := fun h => h₁.2 (by change zp₁.1.1 = 0; rw [← hx, h, quotMap_zero])
    have hPeq : ∀ zp : Xtilde, zp.1.1 = quotMap x → zp.1.2 = rankOneProj x := by
      intro zp hzp
      obtain ⟨k, hk⟩ := xtilde_exists_diag zp
      have hzk : ∀ i, quotMap x (idx i k) =
          zp.1.1 (idx k k) * (zp.1.2 i k / zp.1.2 k k) := fun i => by
        have := xtilde_Z_formula zp hk i k
        rw [div_self hk, mul_one] at this
        rw [← hzp]; exact this
      have hxk : x k ≠ 0 := by
        intro hxk0
        apply hxne
        ext i
        have hkk : zp.1.1 (idx k k) = 0 := by rw [hzp, quotMap_idx, hxk0, mul_zero]
        have hii : x i * x i = 0 := by
          have := xtilde_Z_formula zp hk i i
          rw [hkk, zero_mul, zero_mul, hzp, quotMap_idx] at this
          exact this
        exact mul_self_eq_zero.mp hii
      have hratio : ∀ i, zp.1.2 i k / zp.1.2 k k = x i / x k := fun i => by
        have hkk : zp.1.1 (idx k k) = x k * x k := by rw [hzp, quotMap_idx]
        have hi := hzk i
        rw [quotMap_idx, hkk] at hi
        apply mul_left_cancel₀ (mul_ne_zero hxk hxk)
        rw [← hi]; field_simp
      ext i j
      rw [xtilde_P_formula zp hk i j]
      dsimp only
      simp only [hratio, rankOneProj, Matrix.of_apply, norm_div, div_pow, ← Finset.sum_div,
        Complex.ofReal_div, star_div₀]
      have hnc : ((‖x k‖ ^ 2 : ℝ) : ℂ) = x k * star (x k) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnc]
      have hpos := sum_norm_sq_pos x hxk
      have hS : ((∑ r : Fin 4, ‖x r‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hcx : star (x k) ≠ 0 := star_ne_zero.mpr hxk
      field_simp
    rw [hPeq zp₁ hx.symm, hPeq zp₂ (heq.symm.trans hx.symm)]
  · intro p hp
    have hzpm : p ∈ Set.range resProj := resProj_range.symm ▸ hp.1
    obtain ⟨zp, hzp⟩ := hzpm
    exact ⟨zp, by simpa [hzp] using hp, hzp⟩

lemma resProj_chart_on_reg (zp : Xtilde) {k : Fin 4} (hzk : zp.1.1 (idx k k) ≠ 0) :
    zp ∈ (chartK k).source ∧
      chartK k zp = Fin.cons (zp.1.1 (idx k k))
        (fun s : Fin 3 => zp.1.1 (idx (k.succAbove s) k) / zp.1.1 (idx k k)) := by
  have hpk : zp.1.2 k k ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := xtilde_exists_diag zp
    have := xtilde_Z_formula zp hl k k
    have hkl : zp.1.2 k l = 0 := by
      have hsq : zp.1.2 k l * star (zp.1.2 k l) = 0 := by
        rw [xtilde_P_self_adj zp l k, zp.2.2.2.2.1 k l l k, h0, zero_mul]
      exact (mul_eq_zero.mp hsq).elim id fun h => star_eq_zero.mp h
    rw [hkl, zero_div, mul_zero] at this
    exact hzk this
  refine ⟨hpk, ?_⟩
  ext i
  refine Fin.cases rfl (fun s => ?_) i
  change zp.1.2 (k.succAbove s) k / zp.1.2 k k =
    zp.1.1 (idx (k.succAbove s) k) / zp.1.1 (idx k k)
  have hf := xtilde_Z_formula zp hpk (k.succAbove s) k
  rw [div_self hpk, mul_one] at hf
  rw [hf, mul_div_cancel_left₀ _ hzk]

lemma resProj_inv_holo :
    ∀ D φ (g : (Fin 4 → ℂ) → Xtilde),
      IsSubmanifoldChart 4 (regularLocus 4 quotIdeal) D φ →
      (∀ u ∈ D, g u ∈ resProj ⁻¹' regularLocus 4 quotIdeal ∧ resProj (g u) = φ u) →
      ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ g D := by
  intro D φ g hchart hg u₀ hu₀
  have hreg : φ u₀ ∈ affineZeroLocus quotIdeal ∧ φ u₀ ≠ 0 := (Set.ext_iff.mp regularLocus_eq _).mp (hchart.2.2.1 hu₀)
  have hx0m : φ u₀ ∈ Set.range quotMap := affineZeroLocus_eq_range ▸ hreg.1
  obtain ⟨x₀, hx₀⟩ := hx0m
  have hx₀ne : x₀ ≠ 0 := fun h => hreg.2 (by rw [← hx₀, h, quotMap_zero])
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀ne
  have hφk0 : φ u₀ (idx k k) ≠ 0 := by rw [← hx₀, quotMap_idx]; exact mul_ne_zero hk hk
  have hφsmooth : ContDiffOn ℂ ⊤ φ D := hchart.2.1
  obtain ⟨U₁, hU₁open, hU₁eq⟩ := continuousOn_iff'.mp hchart.2.1.continuousOn
    {p : Fin 16 → ℂ | p (idx k k) ≠ 0} (isOpen_ne.preimage (continuous_apply (idx k k)))
  let D₀ := U₁ ∩ D
  have hD₀open : IsOpen D₀ := hU₁open.inter hchart.1
  have hu₀D₀ : u₀ ∈ D₀ := by
    have : u₀ ∈ φ ⁻¹' {p | p (idx k k) ≠ 0} ∩ D := ⟨hφk0, hu₀⟩
    rwa [hU₁eq] at this
  have hne : ∀ u ∈ D₀, φ u (idx k k) ≠ 0 := fun u hu => by
    have : u ∈ φ ⁻¹' {p | p (idx k k) ≠ 0} ∩ D := by rwa [hU₁eq]
    exact this.1
  let coord : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u =>
    Fin.cons (φ u (idx k k))
      (fun s : Fin 3 => φ u (idx (k.succAbove s) k) / φ u (idx k k))
  have hcoord : ContDiffOn ℂ ⊤ coord D₀ := by
    have hφ0 : ContDiffOn ℂ ⊤ φ D₀ := hφsmooth.mono Set.inter_subset_right
    refine contDiffOn_pi.mpr fun i => Fin.cases ?_ (fun s => ?_) i
    · exact (contDiff_apply ℂ ℂ (idx k k)).comp_contDiffOn hφ0
    · exact ((contDiff_apply ℂ ℂ (idx (k.succAbove s) k)).comp_contDiffOn hφ0).div
        ((contDiff_apply ℂ ℂ (idx k k)).comp_contDiffOn hφ0) hne
  have hsymm : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k).symm := by
    intro w
    have hch : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k).symm
        (chartK k).target :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (⟨k, rfl⟩ : chartK k ∈ atlas _ Xtilde))
    exact hch.contMDiffAt (by simp [chartK])
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ ((chartK k).symm ∘ coord) u₀ :=
    ContMDiffAt.comp (I := 𝓘(ℂ, Fin 4 → ℂ)) (I' := 𝓘(ℂ, Fin 4 → ℂ)) (I'' := 𝓘(ℂ, Fin 4 → ℂ)) u₀ hsymm.contMDiffAt (hcoord.contDiffAt (hD₀open.mem_nhds hu₀D₀)).contMDiffAt
  have hev : ((chartK k).symm ∘ coord) =ᶠ[nhds u₀] g := by
    refine Filter.eventually_of_mem (hD₀open.mem_nhds hu₀D₀) fun u hu => ?_
    have hgu : (g u).1.1 = φ u := (hg u hu.2).2
    have hzk : (g u).1.1 (idx k k) ≠ 0 := by rw [hgu]; exact hne u hu
    obtain ⟨hsrc, hceq⟩ := resProj_chart_on_reg (g u) hzk
    simp only [Function.comp, coord, ← hgu, ← hceq]
    exact (chartK k).left_inv hsrc
  exact (hcomp.congr_of_eventuallyEq hev.symm).contMDiffWithinAt

lemma exc_eq_zero_fiber :
    resProj ⁻¹' (affineZeroLocus quotIdeal \ regularLocus 4 quotIdeal) =
      {zp : Xtilde | zp.1.1 = 0} := by
  ext zp
  simp only [Set.mem_preimage, Set.mem_sdiff, regularLocus_eq, Set.mem_ofPred_eq, resProj]
  have hmem : zp.1.1 ∈ affineZeroLocus quotIdeal := by
    rw [← resProj_range]; exact ⟨zp, rfl⟩
  tauto

lemma exc_isSncDivisor :
    IsSimpleNormalCrossingsDivisor 4 Xtilde
      (resProj ⁻¹' (affineZeroLocus quotIdeal \ regularLocus 4 quotIdeal)) := by
  rw [exc_eq_zero_fiber]
  refine ⟨isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const, ?_⟩
  intro q hq
  let k := prefIdx q
  have hqsrc : q ∈ (chartK k).source := Classical.choose_spec (xtilde_exists_diag q)
  have hcq0 : chartK k q 0 = 0 := by change q.1.1 (idx k k) = 0; rw [hq]; rfl
  have hch_mdiff : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k) (chartK k).source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (⟨k, rfl⟩ : chartK k ∈ atlas _ Xtilde))
  have hsymm_mdiff : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k).symm Set.univ := by
    simpa [chartK] using contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (⟨k, rfl⟩ : chartK k ∈ atlas _ Xtilde))
  let ψ : Xtilde → (Fin 4 → ℂ) := fun x => chartK k x - chartK k q
  refine ⟨(chartK k).source, Set.univ, ψ, {0}, Finset.singleton_nonempty 0,
    (chartK k).open_source, hqsrc, isOpen_univ, ?_, ?_, ?_, sub_self _, ?_⟩
  · refine ⟨fun _ _ => Set.mem_univ _, fun a ha b hb hab =>
      (chartK k).injOn ha hb (sub_left_inj.mp hab), fun z _ =>
      ⟨(chartK k).symm (z + chartK k q), (chartK k).map_target (Set.mem_univ _), by
        simp [ψ, (chartK k).right_inv (Set.mem_univ _)]⟩⟩
  · exact ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn hch_mdiff)
  · intro g hg
    have hsm : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤
        (fun z => (chartK k).symm (z + chartK k q)) Set.univ :=
      hsymm_mdiff.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun _ _ => Set.mem_univ _)
    refine hsm.congr fun z hz => ?_
    obtain ⟨hgz, hψg⟩ := hg z hz
    have hcg : chartK k (g z) = z + chartK k q := eq_add_of_sub_eq hψg
    rw [← hcg, (chartK k).left_inv hgz]
  · ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      Finset.prod_singleton]
    constructor
    · rintro ⟨x, ⟨_, hx0⟩, rfl⟩
      simp only [ψ, Pi.sub_apply, hcq0, sub_zero]
      change x.1.1 (idx k k) = 0; rw [hx0]; rfl
    · intro hz0
      refine ⟨(chartK k).symm (z + chartK k q), ⟨(chartK k).map_target (Set.mem_univ _), ?_⟩,
        by simp [ψ, (chartK k).right_inv (Set.mem_univ _)]⟩
      have hw0 : (z + chartK k q) 0 = 0 := by simp [hz0, hcq0]
      ext m; change (z + chartK k q) 0 * _ * _ = 0; rw [hw0]; ring

lemma resProj_isStrongLogResolution :
    @IsStrongLogResolution 2 16 quotIdeal Xtilde inferInstance
      (inferInstance : ChartedSpace (Fin 4 → ℂ) Xtilde) resProj :=
  ⟨xtilde_connected, resProj_contMDiff, resProj_isProperMap, resProj_range,
    resProj_bijOn_reg, resProj_inv_holo, exc_isSncDivisor⟩

/-! ### Section 5: The extended `2`-form `σ̃` on `X̃` and terminal discrepancy vanishing -/

/-- Directional derivative of `vecOfChart k` (which is affine-linear, so independent of base). -/
def dVecOfChart (k : Fin 4) (v : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  if i = k then 0
  else if hlt : i < k then v ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2⟩
  else v i

lemma dVecOfChart_add (k : Fin 4) (v₁ v₂ : Fin 4 → ℂ) :
    dVecOfChart k (v₁ + v₂) = dVecOfChart k v₁ + dVecOfChart k v₂ := by
  ext i; simp only [dVecOfChart, Pi.add_apply]; split_ifs <;> simp

lemma dVecOfChart_smul (k : Fin 4) (c : ℂ) (v : Fin 4 → ℂ) :
    dVecOfChart k (c • v) = c • dVecOfChart k v := by
  ext i; simp only [dVecOfChart, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

noncomputable def dVecCLM (k : Fin 4) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 4 =>
    if i = k then 0
    else if hlt : i < k then
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
        ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2⟩
    else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i

lemma dVecCLM_apply (k : Fin 4) (v : Fin 4 → ℂ) : dVecCLM k v = dVecOfChart k v := by
  ext i; simp only [dVecCLM, dVecOfChart, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl

lemma hasFDerivAt_vecOfChart (k : Fin 4) (z : Fin 4 → ℂ) :
    HasFDerivAt (vecOfChart k) (dVecCLM k) z := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  by_cases hik : i = k
  · rw [if_pos hik]
    exact (hasFDerivAt_const (1 : ℂ) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp [vecOfChart, hik])
  · by_cases hlt : i < k
    · rw [if_neg hik, dif_pos hlt]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
        ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2⟩).hasFDerivAt (x := z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [vecOfChart, hik, hlt])
    · rw [if_neg hik, dif_neg hlt]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt (x := z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [vecOfChart, hik, hlt])

/-- Explicit polynomial expression of `π* σ` in chart `k`:
`½ (v₀ ω(u, du(w)) - w₀ ω(u, du(v))) + z₀ ω(du(v), du(w))`. -/
noncomputable def chartForm (k : Fin 4) (z v w : Fin 4 → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (v 0 * omega4 (vecOfChart k z) (dVecOfChart k w) -
      w 0 * omega4 (vecOfChart k z) (dVecOfChart k v)) +
    z 0 * omega4 (dVecOfChart k v) (dVecOfChart k w)

lemma chartForm_eq_pullback (k : Fin 4) {z : Fin 4 → ℂ} (hz : z 0 ≠ 0) (v w : Fin 4 → ℂ) :
    chartForm k z v w =
      quotSigma (resProj ((chartK k).symm z))
        (fderiv ℂ (resProj ∘ (chartK k).symm) z v)
        (fderiv ℂ (resProj ∘ (chartK k).symm) z w) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (z 0)
  have hs0 : s ≠ 0 := fun h => hz (by rw [hs, h, mul_zero])
  let x : Fin 4 → ℂ := s • vecOfChart k z
  have hxne : x ≠ 0 := fun h => by
    have := congr_fun h k
    simp [x, vecOfChart_self, hs0] at this
  have hqx : resProj ((chartK k).symm z) = quotMap x := by
    ext m; change z 0 * _ * _ = (s * _) * (s * _); rw [hs]; ring
  have hfd : ∀ a : Fin 4 → ℂ,
      fderiv ℂ (resProj ∘ (chartK k).symm) z a =
        fderiv ℂ quotMap x ((a 0 / (2 * s)) • vecOfChart k z + s • dVecOfChart k a) := by
    intro a
    ext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
    have h1 : HasFDerivAt (fun y : Fin 4 → ℂ => y 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).hasFDerivAt
    let pri := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i
    let prj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
    have hi : HasFDerivAt (fun y : Fin 4 → ℂ => vecOfChart k y i) (pri.comp (dVecCLM k)) z :=
      pri.hasFDerivAt.comp z (hasFDerivAt_vecOfChart k z)
    have hj : HasFDerivAt (fun y : Fin 4 → ℂ => vecOfChart k y j) (prj.comp (dVecCLM k)) z :=
      prj.hasFDerivAt.comp z (hasFDerivAt_vecOfChart k z)
    have hcomp : HasFDerivAt (fun y : Fin 4 → ℂ => (resProj ∘ (chartK k).symm) y (idx i j)) _ z :=
      ((h1.mul hi).mul hj).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change y 0 * vecOfChart k y (idxEquiv.symm (idx i j)).1 *
          vecOfChart k y (idxEquiv.symm (idx i j)).2 =
          (y 0 * vecOfChart k y i) * vecOfChart k y j
        simp [idx])
    have hlhs : fderiv ℂ (resProj ∘ (chartK k).symm) z a (idx i j) =
        (a 0 * vecOfChart k z i + z 0 * dVecOfChart k a i) * vecOfChart k z j +
          z 0 * vecOfChart k z i * dVecOfChart k a j := by
      let prm := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 16 => ℂ) (idx i j)
      have hpi := (prm.hasFDerivAt.comp z
        (((contDiff_resProj_chart k).differentiable (by simp)).differentiableAt.hasFDerivAt)).unique hcomp
      have happ := DFunLike.congr_fun hpi a
      change fderiv ℂ (resProj ∘ (chartK k).symm) z a (idx i j) = _ at happ
      rw [happ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pri, prj,
        ContinuousLinearMap.proj_apply, dVecCLM_apply, smul_eq_mul, Pi.mul_apply]
      ring
    rw [show idxEquiv (i, j) = idx i j from rfl, hlhs, fderiv_quotMap_apply]
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs]
    have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs0
    field_simp
    ring
  rw [hqx, hfd v, hfd w, quotSigma_quotMap hxne]
  simp only [omega4_add_left, omega4_add_right, omega4_smul_left, omega4_smul_right,
    omega4_self, mul_zero, zero_add, chartForm, hs]
  rw [omega4_swap (dVecOfChart k v) (vecOfChart k z)]
  have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs0
  field_simp
  ring

/-- Global holomorphic `2`-form `σ̃` on `X̃` extending `π* σ`. -/
noncomputable def sigmaTilde (q : Xtilde)
    (v w : TangentSpace 𝓘(ℂ, Fin 4 → ℂ) q) : ℂ :=
  chartForm (prefIdx q) (chartK (prefIdx q) q) v w

lemma sigmaTilde_extends :
    ∀ q ∈ resProj ⁻¹' regularLocus 4 quotIdeal,
      ∀ v w : TangentSpace 𝓘(ℂ, Fin 4 → ℂ) q,
        sigmaTilde q v w =
          quotSigma (resProj q)
            (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj q v)
            (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj q w) := by
  intro q hq v w
  let k := prefIdx q
  have hsrc : q ∈ (chartK k).source := Classical.choose_spec (xtilde_exists_diag q)
  have hq0 : q.1.1 ≠ 0 := ((Set.ext_iff.mp regularLocus_eq _).mp hq).2
  have hz0 : chartK k q 0 ≠ 0 := by
    intro h0
    apply hq0
    ext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
    change q.1.1 (idx i j) = 0
    rw [xtilde_Z_formula q hsrc i j]
    change q.1.1 (idx k k) = 0 at h0
    rw [h0, zero_mul, zero_mul]
  have hmf : ∀ a, mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj q a =
      fderiv ℂ (resProj ∘ (chartK k).symm) (chartK k q) a := fun a => by
    have hd : MDifferentiableAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj q :=
      resProj_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    simp only [mfderiv, hd, ↓reduceIte, writtenInExtChartAt, extChartAt, chartAt,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, fderivWithin_univ,
      Function.id_comp, Function.comp_id]
    rfl
  have hpb := chartForm_eq_pullback k hz0 v w
  rw [(chartK k).left_inv hsrc, ← hmf v, ← hmf w] at hpb
  exact hpb

lemma sigmaTilde_chart_compat (k : Fin 4) (z a b : Fin 4 → ℂ) :
    sigmaTilde ((chartK k).symm z)
      (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm z a)
      (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm z b) =
    chartForm k z a b := by
  have hsymm_mdiff : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k).symm := by
    have hch : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK k).symm Set.univ := by
      simpa [chartK] using contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (⟨k, rfl⟩ : chartK k ∈ atlas _ Xtilde))
    exact fun w => hch.contMDiffAt Filter.univ_mem
  have hne : ∀ y : Fin 4 → ℂ, y 0 ≠ 0 →
      sigmaTilde ((chartK k).symm y)
        (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm y a)
        (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm y b) =
      chartForm k y a b := by
    intro y hy
    have hreg : (chartK k).symm y ∈ resProj ⁻¹' regularLocus 4 quotIdeal := by
      change resProj ((chartK k).symm y) ∈ regularLocus 4 quotIdeal
      rw [regularLocus_eq]
      refine ⟨by rw [← resProj_range]; exact ⟨_, rfl⟩, fun h0 => ?_⟩
      have hkk : y 0 * vecOfChart k y (idxEquiv.symm (idx k k)).1 *
          vecOfChart k y (idxEquiv.symm (idx k k)).2 = 0 := congr_fun h0 (idx k k)
      simp only [idx, Equiv.symm_apply_apply, vecOfChart_self, mul_one] at hkk
      exact hy hkk
    rw [sigmaTilde_extends _ hreg, chartForm_eq_pullback k hy]
    have hchain : (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj ((chartK k).symm y)).comp
        (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm y) =
        fderiv ℂ (resProj ∘ (chartK k).symm) y := by
      rw [← mfderiv_comp y (resProj_contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (hsymm_mdiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    have hc1 := DFunLike.congr_fun hchain a
    have hc2 := DFunLike.congr_fun hchain b
    exact congr_arg₂ (quotSigma (resProj ((chartK k).symm y))) hc1 hc2
  by_cases hz : z 0 ≠ 0
  · exact hne z hz
  · push Not at hz
    let l := prefIdx ((chartK k).symm z)
    have hsrc : (chartK k).symm z ∈ (chartK l).source :=
      Classical.choose_spec (xtilde_exists_diag ((chartK k).symm z))
    let U : Set (Fin 4 → ℂ) := (chartK k).symm ⁻¹' (chartK l).source
    have hUopen : IsOpen U := (chartK l).open_source.preimage hsymm_mdiff.continuous
    have hzU : z ∈ U := hsrc
    have htrans : ContDiffOn ℂ ⊤ (chartK l ∘ (chartK k).symm) U := by
      have hch : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK l) (chartK l).source :=
        contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (⟨l, rfl⟩ : chartK l ∈ atlas _ Xtilde))
      have hm : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ⊤ (chartK l ∘ (chartK k).symm) U :=
        hch.comp hsymm_mdiff.contMDiffOn fun _ h => h
      exact contMDiffOn_iff_contDiffOn.mp hm
    -- On `U`, `chartForm l (T y) (fderiv T y a) (fderiv T y b)` is continuous and agrees with
    -- `chartForm k y a b` whenever `y 0 ≠ 0`.
    let T := chartK l ∘ (chartK k).symm
    let lhsFun : (Fin 4 → ℂ) → ℂ := fun y =>
      chartForm l (T y) (fderiv ℂ T y a) (fderiv ℂ T y b)
    have hlhs_eq : ∀ y ∈ U, y 0 ≠ 0 → lhsFun y = chartForm k y a b := by
      intro y hyU hy0
      rw [← hne y hy0]
      have hreg : (chartK k).symm y ∈ resProj ⁻¹' regularLocus 4 quotIdeal := by
        change resProj ((chartK k).symm y) ∈ regularLocus 4 quotIdeal
        rw [regularLocus_eq]
        refine ⟨by rw [← resProj_range]; exact ⟨_, rfl⟩, fun h0 => ?_⟩
        have hkk : y 0 * vecOfChart k y (idxEquiv.symm (idx k k)).1 *
            vecOfChart k y (idxEquiv.symm (idx k k)).2 = 0 := congr_fun h0 (idx k k)
        simp only [idx, Equiv.symm_apply_apply, vecOfChart_self, mul_one] at hkk
        exact hy0 hkk
      have hTy0 : T y 0 ≠ 0 := by
        intro h0
        apply ((Set.ext_iff.mp regularLocus_eq _).mp hreg).2
        ext m; obtain ⟨⟨i, j⟩, rfl⟩ := idxEquiv.surjective m
        change ((chartK k).symm y).1.1 (idx i j) = 0
        rw [xtilde_Z_formula ((chartK k).symm y) hyU i j]
        change ((chartK k).symm y).1.1 (idx l l) = 0 at h0
        rw [h0, zero_mul, zero_mul]
      simp only [lhsFun]
      rw [chartForm_eq_pullback l hTy0, sigmaTilde_extends _ hreg]
      have hleft : (chartK l).symm (T y) = (chartK k).symm y := (chartK l).left_inv hyU
      have hev : (resProj ∘ (chartK l).symm) ∘ T =ᶠ[nhds y] resProj ∘ (chartK k).symm :=
        Filter.eventually_of_mem (hUopen.mem_nhds hyU) fun y' hy' => by
          simp [Function.comp, T, (chartK l).left_inv hy']
      have hfdT : (fderiv ℂ (resProj ∘ (chartK l).symm) (T y)).comp (fderiv ℂ T y) =
          fderiv ℂ (resProj ∘ (chartK k).symm) y := by
        rw [← fderiv_comp y ((contDiff_resProj_chart l).differentiable (by simp)).differentiableAt
          ((htrans.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds hyU)),
          hev.fderiv_eq]
      have hchain : (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 16 → ℂ) resProj ((chartK k).symm y)).comp
          (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm y) =
          fderiv ℂ (resProj ∘ (chartK k).symm) y := by
        rw [← mfderiv_comp y (resProj_contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (hsymm_mdiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      have ht1 := DFunLike.congr_fun hfdT a
      have ht2 := DFunLike.congr_fun hfdT b
      have hc1 := DFunLike.congr_fun hchain a
      have hc2 := DFunLike.congr_fun hchain b
      rw [hleft]
      exact congr_arg₂ (quotSigma (resProj ((chartK k).symm y)))
        (ht1.trans hc1.symm) (ht2.trans hc2.symm)
    have hmfz : ∀ v, mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm z v =
        fderiv ℂ T z v := fun v => by
      have hd : MDifferentiableAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (chartK k).symm z :=
        hsymm_mdiff.contMDiffAt.mdifferentiableAt (by simp)
      simp only [mfderiv, hd, ↓reduceIte, writtenInExtChartAt, extChartAt, chartAt,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, Set.range_id, fderivWithin_univ,
        Function.id_comp, Function.comp_id]
      rfl
    unfold sigmaTilde
    rw [hmfz a, hmfz b]
    change lhsFun z = chartForm k z a b
    have hcont_cf : ∀ m : Fin 4, Continuous (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
        chartForm m p.1 p.2.1 p.2.2) := by
      intro m
      have hdv : Continuous (dVecOfChart m) := by
        have heq : dVecOfChart m = dVecCLM m := funext fun v => (dVecCLM_apply m v).symm
        rw [heq]; exact (dVecCLM m).continuous
      have hvc : Continuous (vecOfChart m) := (contDiff_vecOfChart m).continuous
      have hom : Continuous (fun q : (Fin 4 → ℂ) × (Fin 4 → ℂ) => omega4 q.1 q.2) := by
        simp only [omega4]
        fun_prop
      simp only [chartForm]
      exact (continuous_const.mul
        ((((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).mul
          (hom.comp ((hvc.comp continuous_fst).prodMk (hdv.comp (continuous_snd.comp continuous_snd))))).sub
        (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).mul
          (hom.comp ((hvc.comp continuous_fst).prodMk (hdv.comp (continuous_fst.comp continuous_snd))))))).add
        (((continuous_apply 0).comp continuous_fst).mul
          (hom.comp ((hdv.comp (continuous_fst.comp continuous_snd)).prodMk
            (hdv.comp (continuous_snd.comp continuous_snd)))))
    have hlhs_cont : ContinuousAt lhsFun z := by
      have hT : ContinuousOn T U := htrans.continuousOn
      have hda : ContinuousOn (fun y => fderiv ℂ T y a) U :=
        ((htrans.fderiv_of_isOpen hUopen (m := ⊤) le_rfl).clm_apply contDiffOn_const).continuousOn
      have hdb : ContinuousOn (fun y => fderiv ℂ T y b) U :=
        ((htrans.fderiv_of_isOpen hUopen (m := ⊤) le_rfl).clm_apply contDiffOn_const).continuousOn
      exact ((hcont_cf l).comp_continuousOn (hT.prodMk (hda.prodMk hdb))).continuousAt
        (hUopen.mem_nhds hzU)
    have hpair_ab : Continuous (fun y : Fin 4 → ℂ => (y, (a, b))) :=
      continuous_id.prodMk continuous_const
    have hrhs_cont : ContinuousAt (fun y => chartForm k y a b) z :=
      ((hcont_cf k).comp hpair_ab).continuousAt
    let seq : ℕ → Fin 4 → ℂ := fun n i => if i = 0 then (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) else z i
    have hseq : Filter.Tendsto seq Filter.atTop (nhds z) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      by_cases hi : i = 0
      · subst hi
        simp only [seq, ↓reduceIte, hz, ← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [seq, if_neg hi]; exact tendsto_const_nhds
    have hev_eq : (lhsFun ∘ seq) =ᶠ[Filter.atTop] (fun n => chartForm k (seq n) a b) := by
      filter_upwards [hseq.eventually (hUopen.mem_nhds hzU)] with n hnU
      refine hlhs_eq (seq n) hnU ?_
      simp only [seq, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
      positivity
    exact tendsto_nhds_unique ((hlhs_cont.tendsto.comp hseq).congr' hev_eq)
      (hrhs_cont.tendsto.comp hseq)

lemma sigmaTilde_isHolomorphicTwoForm :
    @IsHolomorphicTwoForm 4 Xtilde inferInstance
      (inferInstance : ChartedSpace (Fin 4 → ℂ) Xtilde) sigmaTilde := by
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro (v₁ : Fin 4 → ℂ) (v₂ : Fin 4 → ℂ) (w : Fin 4 → ℂ)
      change chartForm _ _ (v₁ + v₂) w = chartForm _ _ v₁ w + chartForm _ _ v₂ w
      simp only [chartForm, dVecOfChart_add, omega4_add_left, omega4_add_right, Pi.add_apply]
      ring
    · intro (c : ℂ) (v : Fin 4 → ℂ) (w : Fin 4 → ℂ)
      change chartForm _ _ (c • v) w = c * chartForm _ _ v w
      simp only [chartForm, dVecOfChart_smul, omega4_smul_left, omega4_smul_right,
        Pi.smul_apply, smul_eq_mul]
      ring
    · intro (v : Fin 4 → ℂ) (w₁ : Fin 4 → ℂ) (w₂ : Fin 4 → ℂ)
      change chartForm _ _ v (w₁ + w₂) = chartForm _ _ v w₁ + chartForm _ _ v w₂
      simp only [chartForm, dVecOfChart_add, omega4_add_right, Pi.add_apply]
      ring
    · intro (c : ℂ) (v : Fin 4 → ℂ) (w : Fin 4 → ℂ)
      change chartForm _ _ v (c • w) = c * chartForm _ _ v w
      simp only [chartForm, dVecOfChart_smul, omega4_smul_right, Pi.smul_apply, smul_eq_mul]
      ring
    · intro (v : Fin 4 → ℂ)
      change chartForm _ _ v v = 0
      simp only [chartForm, omega4_self]; ring
  · rintro _ ⟨k, rfl⟩ a b
    have hcd : ContDiff ℂ ⊤ (fun z => chartForm k z a b) := by
      have hu : ContDiff ℂ ⊤ (vecOfChart k) := contDiff_vecOfChart k
      have hom : ∀ c : Fin 4 → ℂ, ContDiff ℂ ⊤ (fun z => omega4 (vecOfChart k z) c) :=
        fun c => by
          simp only [omega4]
          have h0 : ContDiff ℂ ⊤ (fun z => vecOfChart k z 0) := (contDiff_apply ℂ ℂ 0).comp hu
          have h1 : ContDiff ℂ ⊤ (fun z => vecOfChart k z 1) := (contDiff_apply ℂ ℂ 1).comp hu
          have h2 : ContDiff ℂ ⊤ (fun z => vecOfChart k z 2) := (contDiff_apply ℂ ℂ 2).comp hu
          have h3 : ContDiff ℂ ⊤ (fun z => vecOfChart k z 3) := (contDiff_apply ℂ ℂ 3).comp hu
          exact (((h0.mul contDiff_const).sub (h1.mul contDiff_const)).add
            (h2.mul contDiff_const)).sub (h3.mul contDiff_const)
      simp only [chartForm]
      exact (contDiff_const.mul ((contDiff_const.mul (hom (dVecOfChart k b))).sub
        (contDiff_const.mul (hom (dVecOfChart k a))))).add
        ((contDiff_apply ℂ ℂ 0).mul contDiff_const)
    exact hcd.contDiffOn.congr fun z _ => sigmaTilde_chart_compat k z a b

lemma topExteriorPower_two_rank_two (A B : Fin 4 → ℂ) :
    topExteriorPower 2 (fun i j : Fin 4 => (1 / 2 : ℂ) * (A i * B j - A j * B i)) id = 0 := by
  have hcancel : ∀ (p q r s : Fin 4), p ≠ q → r ≠ p → r ≠ q → s ≠ p → s ≠ q →
      (∑ τ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign τ : ℤ) • (A (τ p) * A (τ q) * B (τ r) * B (τ s))) = 0 := by
    intro p q r s hpq hrp hrq hsp hsq
    let sw : Equiv.Perm (Fin 4) := Equiv.swap p q
    have hsum : (∑ τ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign τ : ℤ) • (A (τ p) * A (τ q) * B (τ r) * B (τ s))) =
      -(∑ τ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign τ : ℤ) • (A (τ p) * A (τ q) * B (τ r) * B (τ s))) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulRight sw)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsign : ((Equiv.Perm.sign (τ * sw) : ℤ) : ℂ) = -((Equiv.Perm.sign τ : ℤ) : ℂ) := by
        rw [map_mul, Equiv.Perm.sign_swap hpq, Units.val_mul, Units.val_neg, Units.val_one,
          mul_neg_one, Int.cast_neg]
      have hterm : A (τ (sw p)) * A (τ (sw q)) * B (τ (sw r)) * B (τ (sw s)) =
          A (τ p) * A (τ q) * B (τ r) * B (τ s) := by
        have hA : A (τ (sw p)) * A (τ (sw q)) = A (τ p) * A (τ q) := by
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
        rw [hA, Equiv.swap_apply_of_ne_of_ne hrp hrq, Equiv.swap_apply_of_ne_of_ne hsp hsq]
      simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, zsmul_eq_mul,
        hsign, hterm, neg_mul]
    have h2 : (2 : ℂ) * (∑ τ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign τ : ℤ) • (A (τ p) * A (τ q) * B (τ r) * B (τ s))) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 := hcancel 0 2 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := hcancel 0 3 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := hcancel 1 2 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := hcancel 1 3 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold topExteriorPower
  have hexp : (∑ τ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign τ : ℤ) •
        ((1 / 2 : ℂ) * (A (τ 0) * B (τ 1) - A (τ 1) * B (τ 0)) *
          ((1 / 2 : ℂ) * (A (τ 2) * B (τ 3) - A (τ 3) * B (τ 2))))) =
      (1 / 4 : ℂ) * ((∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign τ : ℤ) • (A (τ 0) * A (τ 2) * B (τ 1) * B (τ 3))) -
        (∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign τ : ℤ) • (A (τ 0) * A (τ 3) * B (τ 1) * B (τ 2))) -
        (∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign τ : ℤ) • (A (τ 1) * A (τ 2) * B (τ 0) * B (τ 3))) +
        (∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign τ : ℤ) • (A (τ 1) * A (τ 3) * B (τ 0) * B (τ 2)))) := by
    simp only [zsmul_eq_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  refine (Finset.sum_congr rfl fun τ _ => ?_).trans (hexp.trans (by rw [h1, h2, h3, h4]; ring))
  rw [Fin.prod_univ_two]
  rfl

lemma sigmaTilde_terminal_vanishing :
    ∀ q ∈ resProj ⁻¹' (affineZeroLocus quotIdeal \ regularLocus 4 quotIdeal),
      ∀ v : Fin 4 → TangentSpace 𝓘(ℂ, Fin 4 → ℂ) q,
        topExteriorPower 2 (sigmaTilde q) v = 0 := by
  intro q hq v
  rw [exc_eq_zero_fiber] at hq
  let k := prefIdx q
  have hz0 : chartK k q 0 = 0 := by change q.1.1 (idx k k) = 0; rw [hq]; rfl
  let A : Fin 4 → ℂ := fun i => v i 0
  let B : Fin 4 → ℂ := fun i => omega4 (vecOfChart k (chartK k q)) (dVecOfChart k (v i))
  convert topExteriorPower_two_rank_two A B using 1
  unfold topExteriorPower
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [sigmaTilde, chartForm, k, hz0, zero_mul, add_zero, A, B, id]

lemma xtilde_secondCountable : SecondCountableTopology Xtilde := by
  let eMat : Matrix (Fin 4) (Fin 4) ℂ ≃ₜ (Fin 4 → Fin 4 → ℂ) := Homeomorph.refl _
  have : SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℂ) := eMat.secondCountableTopology
  exact inferInstance

lemma quotVariety_isTerminalSymplectic :
    IsTerminalSymplecticVariety 2 quotIdeal quotSigma :=
  ⟨quotIdeal_isPrime, quot_isIntegrallyClosed, quot_ringKrullDim,
    quotSigma_isHolomorphicSymplectic, Xtilde, inferInstance, inferInstance, xtilde_secondCountable,
    (inferInstance : ChartedSpace (Fin 4 → ℂ) Xtilde),
    (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ⊤ Xtilde),
    resProj, sigmaTilde, resProj_isStrongLogResolution,
    sigmaTilde_isHolomorphicTwoForm, sigmaTilde_extends, sigmaTilde_terminal_vanishing⟩

/-! ### Section 6: Differential obstruction to local smooth symplectic embedding at `0` -/

lemma zero_mem_quotVariety : (0 : Fin 16 → ℂ) ∈ affineZeroLocus quotIdeal := by
  rw [affineZeroLocus_eq_range]
  exact ⟨0, quotMap_zero⟩

lemma bilinear_expand {d : ℕ} {β : (Fin d → ℂ) → (Fin d → ℂ) → ℂ}
    (haddL : ∀ v₁ v₂ w, β (v₁ + v₂) w = β v₁ w + β v₂ w)
    (hsmulL : ∀ (c : ℂ) v w, β (c • v) w = c * β v w)
    (haddR : ∀ v w₁ w₂, β v (w₁ + w₂) = β v w₁ + β v w₂)
    (hsmulR : ∀ (c : ℂ) v w, β v (c • w) = c * β v w)
    (v w : Fin d → ℂ) :
    β v w = ∑ r : Fin d, ∑ s : Fin d, v r * w s * β (Pi.single r 1) (Pi.single s 1) := by
  let L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a =>
        { toFun := fun b => β a b
          map_add' := haddR a
          map_smul' := fun c b => by simp [hsmulR c a b] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => haddL a₁ a₂ b
      map_smul' := fun c a => LinearMap.ext fun b => by simp [hsmulL c a b] }
  have hv : v = ∑ r : Fin d, v r • Pi.single r (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  have hw : w = ∑ s : Fin d, w s • Pi.single s (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  change L v w = _
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs => arg 2; rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma fderiv_zero_of_even {d : ℕ} {F : (Fin 4 → ℂ) → (Fin d → ℂ)} {ε : ℝ} (hε : 0 < ε)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 ε))
    (heven : ∀ x ∈ Metric.ball (0 : Fin 4 → ℂ) ε, F (-x) = F x) :
    fderiv ℂ F 0 = 0 := by
  have hd : HasFDerivAt F (fderiv ℂ F 0) 0 :=
    (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).hasFDerivAt
  have hneg : HasFDerivAt (fun x : Fin 4 → ℂ => -x) (-ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id (0 : Fin 4 → ℂ)).neg
  have hd' : HasFDerivAt F (fderiv ℂ F 0) (-(0 : Fin 4 → ℂ)) := by simpa using hd
  have hcomp := hd'.comp (0 : Fin 4 → ℂ) hneg
  have hev : (F ∘ fun x : Fin 4 → ℂ => -x) =ᶠ[nhds 0] F :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) heven
  have heq : -(fderiv ℂ F 0) = fderiv ℂ F 0 := by
    simpa using (hcomp.congr_of_eventuallyEq hev.symm).unique hd
  ext v j
  have hv : -(fderiv ℂ F 0 v j) = fderiv ℂ F 0 v j := by
    simpa using congr_fun (DFunLike.congr_fun heq v) j
  have h2 : (2 : ℂ) * fderiv ℂ F 0 v j = 0 := by linear_combination -hv
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem not_main : ¬ (type_of% @OMA.S_mo_474090.main) := by
  intro hmain
  obtain ⟨W, hWopen, h0W, m, _, U', tU', _, _, cU', mU', σ', i, hσ', hemb, hrest⟩ :=
    hmain 2 16 (by omega) quotIdeal quotSigma quotVariety_isTerminalSymplectic 0 zero_mem_quotVariety
  let p₀ : ↥(W ∩ affineZeroLocus quotIdeal) := ⟨0, h0W, zero_mem_quotVariety⟩
  obtain ⟨e, W₁, H, heatlas, hip₀, hW₁open, h0W₁, hHdiff, hHeq⟩ := hemb.2.1 p₀
  have hpre_open : IsOpen (quotMap ⁻¹' (W ∩ W₁)) :=
    (hWopen.inter hW₁open).preimage contDiff_quotMap.continuous
  have h0pre : (0 : Fin 4 → ℂ) ∈ quotMap ⁻¹' (W ∩ W₁) := by
    exact ⟨by simpa using h0W, by simpa [p₀] using h0W₁⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0pre
  let F : (Fin 4 → ℂ) → (Fin (2 * m) → ℂ) := H ∘ quotMap
  have hFsmooth : ContDiffOn ℂ ⊤ F (Metric.ball 0 ε) :=
    hHdiff.comp contDiff_quotMap.contDiffOn fun x hx => (hball hx).2
  have hFdiff : DifferentiableOn ℂ F (Metric.ball 0 ε) := hFsmooth.differentiableOn (by simp)
  have hF0 : fderiv ℂ F 0 = 0 :=
    fderiv_zero_of_even hε hFdiff fun x _ => by simp [F]
  have hFtgt : ∀ x ∈ Metric.ball (0 : Fin 4 → ℂ) ε, F x ∈ e.target := by
    intro x hx
    have hqxX : quotMap x ∈ affineZeroLocus quotIdeal := by
      rw [affineZeroLocus_eq_range]; exact ⟨x, rfl⟩
    let y : ↥(W ∩ affineZeroLocus quotIdeal) := ⟨quotMap x, (hball hx).1, hqxX⟩
    obtain ⟨hysrc, hyeq⟩ := hHeq y (hball hx).2
    change H (quotMap x) ∈ e.target
    rw [← hyeq]
    exact e.map_source hysrc
  let ηe : (Fin (2 * m) → ℂ) → (Fin (2 * m) → ℂ) → (Fin (2 * m) → ℂ) → ℂ :=
    fun z a b => σ' (e.symm z)
      (mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm z a)
      (mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm z b)
  let e₀ : Fin 4 → ℂ := Pi.single 0 1
  let e₁ : Fin 4 → ℂ := Pi.single 1 1
  have hunit : ∀ x ∈ Metric.ball (0 : Fin 4 → ℂ) ε, x ≠ 0 →
      ηe (F x) (fderiv ℂ F x e₀) (fderiv ℂ F x e₁) = 1 := by
    intro x hx hxne
    have hrad : 0 < ε - ‖x‖ := by
      have : ‖x‖ < ε := by simpa [dist_eq_norm] using hx
      linarith
    obtain ⟨δ, hδ, hδle, hchart⟩ := exists_chart_ball hxne (ε - ‖x‖) hrad
    have hsub : Metric.ball x δ ⊆ Metric.ball 0 ε := fun u hu => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
      have := norm_add_le (u - x) x
      rw [sub_add_cancel] at this
      linarith
    let f : (Fin 4 → ℂ) → U' := e.symm ∘ F
    have hf : ∀ u ∈ Metric.ball x δ,
        ∃ hu : quotMap u ∈ W ∩ affineZeroLocus quotIdeal, f u = i ⟨quotMap u, hu⟩ := by
      intro u hu
      have huε := hsub hu
      have hqu : quotMap u ∈ W ∩ affineZeroLocus quotIdeal :=
        ⟨(hball huε).1, by rw [affineZeroLocus_eq_range]; exact ⟨u, rfl⟩⟩
      refine ⟨hqu, ?_⟩
      obtain ⟨hsrc, heq⟩ := hHeq ⟨quotMap u, hqu⟩ (hball huε).2
      simp only [f, Function.comp, F, ← heq]
      exact e.left_inv hsrc
    have hpull := hrest (Metric.ball x δ) quotMap f hchart hf x (Metric.mem_ball_self hδ) e₀ e₁
    have hrhs : quotSigma (quotMap x) (fderiv ℂ quotMap x e₀) (fderiv ℂ quotMap x e₁) = 1 := by
      rw [quotSigma_quotMap hxne]
      simp [omega4, e₀, e₁]
    have hsymm_at : MDifferentiableAt 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ)
        e.symm (F x) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas heatlas)).contMDiffAt
        (e.open_target.mem_nhds (hFtgt x hx))).mdifferentiableAt (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    have hFat : MDifferentiableAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) F x :=
      (hFsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    have hmf : ∀ a, mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) f x a =
        mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm (F x) (fderiv ℂ F x a) := by
      intro a
      change (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) (e.symm ∘ F) x) a = _
      rw [mfderiv_comp x hsymm_at hFat, mfderiv_eq_fderiv]; rfl
    rw [hmf e₀, hmf e₁, hrhs] at hpull
    exact hpull
  have hexpand : ∀ x ∈ Metric.ball (0 : Fin 4 → ℂ) ε,
      ηe (F x) (fderiv ℂ F x e₀) (fderiv ℂ F x e₁) =
        ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
          (fderiv ℂ F x e₀ r) * (fderiv ℂ F x e₁ s) *
            ηe (F x) (Pi.single r 1) (Pi.single s 1) := by
    intro x _
    obtain ⟨h1, h2, h3, h4, _⟩ := hσ'.1.1 (e.symm (F x))
    refine bilinear_expand (β := ηe (F x)) ?_ ?_ ?_ ?_ _ _
    · intro v₁ v₂ w
      let L := mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm (F x)
      have hL : L (v₁ + v₂) = L v₁ + L v₂ := L.map_add v₁ v₂
      change σ' (e.symm (F x)) (L (v₁ + v₂)) (L w) = _
      rw [hL]; exact h1 _ _ _
    · intro c v w
      let L := mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm (F x)
      have hL : L (c • v) = c • L v := L.map_smul c v
      change σ' (e.symm (F x)) (L (c • v)) (L w) = _
      rw [hL]; exact h2 _ _ _
    · intro v w₁ w₂
      let L := mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm (F x)
      have hL : L (w₁ + w₂) = L w₁ + L w₂ := L.map_add w₁ w₂
      change σ' (e.symm (F x)) (L v) (L (w₁ + w₂)) = _
      rw [hL]; exact h3 _ _ _
    · intro c v w
      let L := mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm (F x)
      have hL : L (c • w) = c • L w := L.map_smul c w
      change σ' (e.symm (F x)) (L v) (L (c • w)) = _
      rw [hL]; exact h4 _ _ _
  let xseq : ℕ → Fin 4 → ℂ := fun k => (((ε / (2 * ((k : ℝ) + 1))) : ℝ) : ℂ) • e₀
  have hnorm_seq : ∀ k : ℕ, ‖xseq k‖ = ε / (2 * ((k : ℝ) + 1)) := by
    intro k
    have hpos : 0 < ε / (2 * ((k : ℝ) + 1)) := div_pos hε (by positivity)
    have he0 : ‖e₀‖ = 1 := by simp [e₀, Pi.norm_single]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he0, mul_one]
  have hseq_mem : ∀ k : ℕ, xseq k ∈ Metric.ball (0 : Fin 4 → ℂ) ε := by
    intro k
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero, hnorm_seq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hseq_ne : ∀ k : ℕ, xseq k ≠ 0 := by
    intro k h0
    have := hnorm_seq k
    rw [h0, norm_zero] at this
    have hpos : 0 < ε / (2 * ((k : ℝ) + 1)) := div_pos hε (by positivity)
    linarith
  have hseq_lim : Filter.Tendsto xseq Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm_seq]
    have h1 : Filter.Tendsto (fun k : ℕ => (ε / 2) * (1 / ((k : ℝ) + 1)))
        Filter.atTop (nhds ((ε / 2) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
  have h0ball : (0 : Fin 4 → ℂ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hFcont : ContinuousAt F 0 := hFsmooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0ball)
  have hfd_cont : ∀ a : Fin 4 → ℂ, ContinuousAt (fun x => fderiv ℂ F x a) 0 := fun a =>
    ((hFsmooth.fderiv_of_isOpen Metric.isOpen_ball (m := ⊤) le_rfl).clm_apply
      contDiffOn_const).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0ball)
  have hη_cont : ∀ r s : Fin (2 * m),
      ContinuousAt (fun z => ηe z (Pi.single r 1) (Pi.single s 1)) (F 0) := fun r s =>
    (hσ'.1.2 e heatlas _ _).continuousOn.continuousAt
      (e.open_target.mem_nhds (hFtgt 0 h0ball))
  have hlim_zero : Filter.Tendsto
      (fun k : ℕ => ηe (F (xseq k)) (fderiv ℂ F (xseq k) e₀) (fderiv ℂ F (xseq k) e₁))
      Filter.atTop (nhds 0) := by
    have hfn : (fun k : ℕ => ηe (F (xseq k)) (fderiv ℂ F (xseq k) e₀) (fderiv ℂ F (xseq k) e₁)) =
        fun k : ℕ => ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
          (fderiv ℂ F (xseq k) e₀ r) * (fderiv ℂ F (xseq k) e₁ s) *
            ηe (F (xseq k)) (Pi.single r 1) (Pi.single s 1) :=
      funext fun k => hexpand (xseq k) (hseq_mem k)
    rw [hfn]
    have hsum : Filter.Tendsto
        (fun k : ℕ => ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
          (fderiv ℂ F (xseq k) e₀ r) * (fderiv ℂ F (xseq k) e₁ s) *
            ηe (F (xseq k)) (Pi.single r 1) (Pi.single s 1))
        Filter.atTop
        (nhds (∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
          (fderiv ℂ F 0 e₀ r) * (fderiv ℂ F 0 e₁ s) *
            ηe (F 0) (Pi.single r 1) (Pi.single s 1))) :=
      tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ =>
        ((((continuous_apply r).continuousAt.tendsto.comp ((hfd_cont e₀).tendsto.comp hseq_lim)).mul
          ((continuous_apply s).continuousAt.tendsto.comp ((hfd_cont e₁).tendsto.comp hseq_lim))).mul
          ((hη_cont r s).tendsto.comp (hFcont.tendsto.comp hseq_lim)))
    simpa [hF0] using hsum
  have hlim_one : Filter.Tendsto
      (fun k : ℕ => ηe (F (xseq k)) (fderiv ℂ F (xseq k) e₀) (fderiv ℂ F (xseq k) e₁))
      Filter.atTop (nhds 1) := by
    have hfn : (fun k : ℕ => ηe (F (xseq k)) (fderiv ℂ F (xseq k) e₀) (fderiv ℂ F (xseq k) e₁)) =
        fun _ : ℕ => (1 : ℂ) :=
      funext fun k => hunit (xseq k) (hseq_mem k) (hseq_ne k)
    rw [hfn]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim_one hlim_zero)

end Mathoverflow474090

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474090.main) :=
  Mathoverflow474090.not_main
