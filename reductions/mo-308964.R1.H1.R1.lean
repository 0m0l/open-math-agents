import OMAReductions.R_mo_308964_R1

namespace OMA.R_mo_308964_R1_H1_R1

open Filter UpperHalfPlane CongruenceSubgroup WeierstrassCurve
open scoped Topology

/-- Mazur's bound on rational point orders, with order zero for infinite order. -/
def H1 : Prop :=
  ∀ F : WeierstrassCurve ℚ, F.IsElliptic → ∀ P : F.toAffine.Point, addOrderOf P ≤ 12

open scoped Classical in
/-- A stable line for a semistable curve gives rational p-torsion up to isogeny.
Only the homomorphism on rational points and its kernel condition are needed. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ E : WeierstrassCurve ℤ,
    (E.map (Int.castRingHom ℚ)).IsElliptic →
    (∀ q : ℕ, ∀ [Fact q.Prime],
      HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
      HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q]))) →
    (∃ P : ((E.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine.Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∃ a : ℕ,
        Affine.Point.map (W' := (E.map (Int.castRingHom ℚ)).toAffine) σ.toAlgHom P = a • P) →
    ∃ F : WeierstrassCurve ℚ, F.IsElliptic ∧
      (∃ U : F.toAffine.Point, U ≠ 0 ∧ p • U = 0) ∧
      ∃ φ : (E.map (Int.castRingHom ℚ)).toAffine.Point →+ F.toAffine.Point,
        ∀ P, φ P = 0 → p • P = 0

open scoped Classical in
/-- Semistable modularity and level lowering over the rationals.
The condition on the prime divisors specifies the lowered level. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ E : WeierstrassCurve ℤ,
    (E.map (Int.castRingHom ℚ)).IsElliptic →
    (∀ q : ℕ, ∀ [Fact q.Prime],
      HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
      HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q]))) →
    ¬ (∃ P : ((E.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine.Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∃ a : ℕ,
        Affine.Point.map (W' := (E.map (Int.castRingHom ℚ)).toAffine) σ.toAlgHom P = a • P) →
    p ∣ padicValInt p E.Δ → ∀ N : ℕ, Squarefree N →
    (∀ q : ℕ, q.Prime → (q ∣ N ↔ ¬ p ∣ padicValInt q E.Δ)) →
    ∃ f : CuspForm
      ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) 2, f ≠ 0

/- The integral curve attached to a rational point. -/

lemma modelC (r M : ℤ) :
    (⟨1, r, 0, -M, 0⟩ : WeierstrassCurve ℤ).c₄ = (1 + 4 * r)^2 + 48 * M := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma modelD (r M : ℤ) :
    (⟨1, r, 0, -M, 0⟩ : WeierstrassCurve ℤ).Δ = M^2 * ((1 + 4 * r)^2 + 64 * M) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma makeSign (Y : ℤ) (h : ¬ 2 ∣ Y) : ∃ r : ℤ, (1 + 4 * r)^2 = Y^2 := by
  rcases (show Y % 4 = 1 ∨ Y % 4 = 3 by omega) with h1 | h3
  · exact ⟨Y / 4, by rw [show 1 + 4 * (Y / 4) = Y by omega]⟩
  · refine ⟨(-Y) / 4, ?_⟩
    rw [show 1 + 4 * ((-Y) / 4) = -Y by omega, neg_sq]

lemma primitive (Y M : ℤ) (h : IsCoprime (Y^2) (128 * M)) :
    IsCoprime (Y^2 + 48 * M) (M^2 * (Y^2 + 64 * M)) := by
  have hy2 : IsCoprime (Y^2) 2 :=
    h.of_isCoprime_of_dvd_right (by exact ⟨64 * M, by ring⟩)
  have hym : IsCoprime (Y^2) M :=
    h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h2 : IsCoprime (Y^2 + 48 * M) 2 := by
    rw [show 48 * M = 2 * (24 * M) by ring]
    exact hy2.add_mul_left_left _
  have hm : IsCoprime (Y^2 + 48 * M) M := by
    rw [mul_comm (48 : ℤ)]
    exact hym.add_mul_left_left _
  have h16 : IsCoprime (Y^2 + 48 * M) (16 * M) := by
    rw [show (16 : ℤ) = 2^4 by decide]
    exact h2.pow_right.mul_right hm
  refine hm.pow_right.mul_right ?_
  rw [show Y^2 + 64 * M = 16 * M + (Y^2 + 48 * M) * 1 by ring]
  exact (h16.symm.add_mul_left_left _).symm

/-- This construction only needs 7 ≤ p. -/
theorem build {p : ℕ} (hp : 7 ≤ p) {x y : ℚ} (he : x ^ p - 1 / 2 = y ^ 2) :
    ∃ E : WeierstrassCurve ℤ, E.a₃ = 0 ∧ E.a₆ = 0 ∧ E.Δ ≠ 0 ∧ IsCoprime E.c₄ E.Δ ∧
      ∃ w : ℤ, 2^14 * E.Δ = w^p := by
  obtain ⟨X, Y, b, D, hb, _, hc, hd, ha⟩ :=
    OMA.R_mo_308964_R1.normalizePoint (by omega) he
  have heven : 2 ∣ D := Int.prime_two.dvd_of_dvd_pow
    (show 2 ∣ D^p by rw [hd]; exact dvd_trans (dvd_mul_right 2 b) (dvd_pow_self _ (by decide)))
  have h128 : (2 : ℤ)^7 ∣ D^p :=
    dvd_trans (pow_dvd_pow_of_dvd heven 7) (pow_dvd_pow D hp)
  rw [hd, mul_pow] at h128
  norm_num at h128
  obtain ⟨M, hm⟩ : 32 ∣ b^2 := by omega
  have hmpos : 0 < M := by nlinarith [sq_pos_of_pos hb]
  have hden : (2*b)^2 = 128*M := by linear_combination 4 * hm
  have hnum : X^p = Y^2 + 64*M := by linear_combination ha + 2 * hm
  have hy : IsCoprime Y 2 := hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := makeSign Y (OMA.R_mo_308964_R1.coprimeOdd hy)
  have hcop : IsCoprime (Y^2) (128*M) := by rw [← hden]; exact hc.pow_left.pow_right
  refine ⟨⟨1, r, 0, -M, 0⟩, rfl, rfl, ?_, ?_, D^2 * X, ?_⟩
  · rw [modelD, hr]
    positivity
  · rw [modelC, modelD, hr]
    exact primitive Y M hcop
  · rw [modelD, hr, mul_pow, pow_right_comm D 2 p, hd, hden, hnum]
    ring

lemma elliptic {E : WeierstrassCurve ℤ} (hd : E.Δ ≠ 0) :
    (E.map (Int.castRingHom ℚ)).IsElliptic := by
  rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero]
  change (E.Δ : ℚ) ≠ 0
  exact_mod_cast hd

lemma orderTwo {E : WeierstrassCurve ℤ} (h3 : E.a₃ = 0) (h6 : E.a₆ = 0) (hd : E.Δ ≠ 0) :
    ∃ P : (E.map (Int.castRingHom ℚ)).toAffine.Point, P ≠ 0 ∧ P + P = 0 := by
  have hn : (E.map (Int.castRingHom ℚ)).toAffine.Nonsingular 0 0 := by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero (elliptic hd).isUnit.ne_zero,
      Affine.equation_iff]
    simp [h6]
  refine ⟨Affine.Point.some 0 0 hn, Affine.Point.some_ne_zero hn, ?_⟩
  apply Affine.Point.add_self_of_Y_eq
  simp [Affine.negY, h3]

/- Coprime invariants force good or multiplicative reduction at each prime. -/

section Local
open IsDedekindDomain.HeightOneSpectrum

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

lemma minimalC {W : WeierstrassCurve K} [hi : WeierstrassCurve.IsIntegral R W]
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1 ∨
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = 1) :
    IsMinimal R W := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  rw [isMinimal_iff]
  refine ⟨by simpa using hi, ?_⟩
  intro C hi' _
  simp only [one_smul]
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral R W]
  rcases h with hc | hd
  · have hb : v (C • W).c₄ ≤ 1 := by
      rw [← integralModel_c₄_eq R (C • W)]
      exact valuation_le_one _ _
    rw [variableChange_c₄, Valuation.map_mul, Valuation.map_pow, hc, mul_one] at hb
    rw [valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, Valuation.map_mul,
      Valuation.map_pow, show 12 = 4 * 3 by decide, pow_mul]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hb)
  · rw [hd]
    exact (valuation_Δ_aux R (C • W)).property

lemma localCriterion (E : WeierstrassCurve ℤ) (hc : IsCoprime E.c₄ E.Δ) :
    HasGoodReduction R (E.map (Int.castRingHom K)) ∨
      HasMultiplicativeReduction R (E.map (Int.castRingHom K)) := by
  let W := E.map (Int.castRingHom K)
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hi : WeierstrassCurve.IsIntegral R W := by
    rw [isIntegral_iff]
    refine ⟨E.map (Int.castRingHom R), ?_⟩
    change W = (E.map (Int.castRingHom R)).map (algebraMap R K)
    rw [WeierstrassCurve.map_map]
    exact congrArg E.map (Subsingleton.elim _ _)
  have hu (n : ℤ) : v (n : K) ≤ 1 := by
    rw [← map_intCast (algebraMap R K)]
    exact valuation_le_one _ _
  have h1 : v W.c₄ ≤ 1 := by unfold W; rw [map_c₄]; exact hu _
  have h2 : v W.Δ ≤ 1 := by unfold W; rw [map_Δ]; exact hu _
  have h : v W.c₄ = 1 ∨ v W.Δ = 1 := by
    obtain ⟨a, b, he⟩ := hc
    have he' : (a : K) * W.c₄ + (b : K) * W.Δ = 1 := by
      unfold W
      rw [map_c₄, map_Δ]
      have hh := congrArg (Int.castRingHom K) he
      rw [map_add, map_mul, map_mul, map_one] at hh
      exact hh
    have hsum := v.map_add ((a : K) * W.c₄) ((b : K) * W.Δ)
    rw [he', Valuation.map_one, Valuation.map_mul, Valuation.map_mul] at hsum
    rcases le_max_iff.mp hsum with ha | hb
    · exact Or.inl (h1.antisymm (ha.trans (mul_le_of_le_one_left zero_le (hu _))))
    · exact Or.inr (h2.antisymm (hb.trans (mul_le_of_le_one_left zero_le (hu _))))
  have hm : IsMinimal R W := minimalC R h
  rcases h2.eq_or_lt with he | hl
  · exact Or.inl ((hasGoodReduction_iff R W).mpr ⟨hm, he⟩)
  · exact Or.inr ((hasMultiplicativeReduction_iff R W).mpr ⟨hm, hl, h.resolve_right hl.ne⟩)
end Local

theorem semistable {E : WeierstrassCurve ℤ} (hc : IsCoprime E.c₄ E.Δ) :
  ∀ q : ℕ, ∀ [Fact q.Prime], HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
    HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) :=
  fun q _ => localCriterion ℤ_[q] E hc

open scoped Classical in
/-- A stable line would produce a rational point of order 2p, exceeding 12. -/
lemma irreducible (hm : H1) (ht : H2)
    {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) {E : WeierstrassCurve ℤ}
    (he : (E.map (Int.castRingHom ℚ)).IsElliptic)
    (hs : (∀ q : ℕ, ∀ [Fact q.Prime],
      HasGoodReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q])) ∨
      HasMultiplicativeReduction ℤ_[q] (E.map (Int.castRingHom ℚ_[q]))))
    (h2 : ∃ P : (E.map (Int.castRingHom ℚ)).toAffine.Point, P ≠ 0 ∧ P + P = 0) :
    ¬ (∃ P : ((E.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine.Point,
      P ≠ 0 ∧ p • P = 0 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∃ a : ℕ,
        Affine.Point.map (W' := (E.map (Int.castRingHom ℚ)).toAffine) σ.toAlgHom P = a • P) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hn, hadd⟩ := h2
  obtain ⟨F, hf, ⟨U, hu, hpu⟩, φ, hker⟩ := ht p hp h7 E he hs h
  have hP : 2 • P = 0 := by rw [two_nsmul, hadd]
  have ho : addOrderOf P = 2 := addOrderOf_eq_prime hP hn
  have hne : φ P ≠ 0 := by
    intro hz
    have hb := addOrderOf_dvd_of_nsmul_eq_zero (hker P hz)
    rw [ho, Nat.prime_dvd_prime_iff_eq Nat.prime_two hp] at hb
    omega
  have hφ : addOrderOf (φ P) = 2 :=
    addOrderOf_eq_prime (by rw [← map_nsmul, hP, map_zero]) hne
  have hU : addOrderOf U = p := addOrderOf_eq_prime hpu hu
  have hcop : Nat.Coprime (addOrderOf (φ P)) (addOrderOf U) := by
    rw [hφ, hU, Nat.coprime_primes Nat.prime_two hp]
    omega
  have hsum := hm F hf (φ P + U)
  have hcomm : AddCommute (φ P) U := add_comm _ _
  rw [hcomm.addOrderOf_add_eq_mul_addOrderOf_of_coprime hcop, hφ, hU] at hsum
  omega

/- The discriminant identity determines which primes survive lowering. -/

lemma vpPow {q : ℕ} (hq : q.Prime) (a : ℤ) (n : ℕ) :
    padicValInt q (a^n) = n * padicValInt q a := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValInt.eq_1, Int.natAbs_pow, padicValNat.pow, padicValInt.eq_1]

lemma atPrime {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hq : q.Prime)
    {d w : ℤ} (hd : d ≠ 0) (he : 2^14 * d = w^p) :
    (¬ p ∣ padicValInt q d) ↔ q = 2 ∧ p ≠ 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have ht : p ∣ padicValInt q (2^14 * d) := by
    rw [he, vpPow hq]
    exact dvd_mul_right _ _
  rw [padicValInt.mul (by norm_num) hd, vpPow hq] at ht
  by_cases h2 : q = 2
  · subst q
    have hv : padicValInt 2 2 = 1 := by
      simpa using padicValInt.self (show 1 < 2 by decide)
    rw [hv, mul_one] at ht
    have h14 : p ∣ 14 ↔ p = 7 := by
      rw [show 14 = 2 * 7 by decide, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)]
      omega
    simp only [true_and]
    constructor
    · intro hn heq
      exact hn ((Nat.dvd_add_right (h14.mpr heq)).mp ht)
    · intro hn hdv
      exact hn (h14.mp ((Nat.dvd_add_left hdv).mp ht))
  · have hn : ¬ (↑q : ℤ) ∣ 2 := by
      exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    rw [padicValInt.eq_zero_of_not_dvd hn, mul_zero, zero_add] at ht
    simp [ht, h2]

lemma loweredLevel {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    {d w : ℤ} (hd : d ≠ 0) (he : 2^14 * d = w^p) :
    ∃ N : ℕ, (N = 1 ∨ N = 2) ∧ Squarefree N ∧
      ∀ q : ℕ, q.Prime → (q ∣ N ↔ ¬ p ∣ padicValInt q d) := by
  let N : ℕ := if p = 7 then 1 else 2
  have hn : N = 1 ∨ N = 2 := by
    unfold N
    split <;> simp
  refine ⟨N, hn, ?_, ?_⟩
  · rcases hn with h | h
    · rw [h]; exact squarefree_one
    · rw [h]; exact Nat.prime_two.squarefree
  · intro q hq
    rw [atPrime hp h7 hq hd he]
    by_cases h : p = 7
    · simp [N, h, hq.ne_one]
    · simp [N, h, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two]

/- A norm from either possible level has weight at most six at full level. -/

open ModularGroup in
lemma indexTwo : (Gamma0 2).index ≤ 3 := by
  let reps : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℤ := ![1, S, T*S]
  let π : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Gamma0 2 := fun i => ↑(reps i)
  have hs : Function.Surjective π := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    by_cases hc : (↑(g.1 1 0) : ZMod 2) = 0
    · refine ⟨0, QuotientGroup.eq.mpr ?_⟩
      change (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ * g ∈ Gamma0 2
      simpa [Gamma0_mem] using hc
    by_cases ha : (↑(g.1 0 0) : ZMod 2) = 0
    · refine ⟨1, QuotientGroup.eq.mpr ?_⟩
      change S⁻¹ * g ∈ Gamma0 2
      rw [Gamma0_mem]
      simp [S_inv, Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, ha]
    · refine ⟨2, QuotientGroup.eq.mpr ?_⟩
      change (T * S)⁻¹ * g ∈ Gamma0 2
      have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      rw [Gamma0_mem, mul_inv_rev]
      simp [S_inv, Matrix.SpecialLinearGroup.coe_mul, coe_S,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, h _ ha, h _ hc]
      decide
  rw [Subgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective π hs

lemma indexSmall {N : ℕ} (hn : N = 1 ∨ N = 2) :
    (Gamma0 N).index ≤ 3 := by
  rcases hn with rfl | rfl
  · have ht : Gamma0 1 = ⊤ := by
      ext g
      rw [Gamma0_mem]
      simp [Subsingleton.elim (↑(g.1 1 0) : ZMod 1) 0]
    simp [ht]
  · exact indexTwo

lemma vanishFull {k : ℤ} (hk : k < 12)
    (g : ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k)
    (hg : IsZeroAtImInfty g) : g = 0 := by
  have h : PowerSeries.coeff 0 (qExpansion 1 g) = 0 := by
    rw [qExpansion_coeff]
    simp [hg.cuspFunction_apply_zero (show (0 : ℝ) < 1 by norm_num)]
  have : Subsingleton (CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk)
  have h0 : g.toCuspForm h = 0 := Subsingleton.elim _ _
  ext z
  rw [← ModularForm.toCuspForm_apply g h z, h0]
  rfl

lemma zeroProd {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → ℍ → ℂ)
    (h : ∀ i, IsZeroAtImInfty (F i)) : IsZeroAtImInfty (∏ i, F i) := by
  have hp := tendsto_finsetProd (f := F) (a := fun _ => (0 : ℂ)) (x := atImInfty)
    Finset.univ (fun i _ => h i)
  simp only [Finset.prod_const, Finset.card_univ, zero_pow (Fintype.card_pos (α := ι)).ne',
    ← Finset.prod_apply] at hp
  exact hp

lemma normCusp {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) 2) :
    IsZeroAtImInfty
      (ModularForm.norm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f) := by
  classical
  let inc := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ
  let Q := inc.range ⧸ ((Gamma0 N).map inc).subgroupOf inc.range
  have h : ∀ q : Q, IsZeroAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [SlashInvariantForm.quotientFunc_mk]
    obtain ⟨a, ha⟩ := x.property
    rw [← ha, ← map_inv]
    have he := CuspFormClass.zero_at_infty_slash f a⁻¹
    rw [ModularForm.SL_slash] at he
    exact he
  rw [ModularForm.coe_norm]
  refine @zeroProd Q ?_ inferInstance (fun q => SlashInvariantForm.quotientFunc f q) h

theorem noForm (N : ℕ) (hn : N = 1 ∨ N = 2)
    (f : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) 2) :
    f = 0 := by
  have : NeZero N := ⟨by omega⟩
  let inc := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ
  have hi : Nat.card (inc.range ⧸ ((Gamma0 N).map inc).subgroupOf inc.range) ≤ 3 := by
    change (Subgroup.map inc (Gamma0 N)).relIndex inc.range ≤ 3
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _
      (show Function.Injective inc from Matrix.SpecialLinearGroup.mapGL_injective),
      Subgroup.relIndex_top_right]
    exact indexSmall hn
  have hk : 2 * (Nat.card (inc.range ⧸ ((Gamma0 N).map inc).subgroupOf inc.range) : ℤ) < 12 := by
    omega
  have he := (ModularForm.norm_eq_zero_iff inc.range f).mp
    (vanishFull hk _ (normCusp f))
  exact DFunLike.coe_injective he

theorem main : H1 → H2 → H3 → OMA.R_mo_308964_R1.H1 := by
  intro hm ht hl p hp h7
  rintro ⟨x, y, he⟩
  obtain ⟨E, h3, h6, hn, hc, w, hw⟩ := build h7 he
  have hdiv : p ∣ padicValInt p E.Δ := by
    by_contra hnd
    have := ((atPrime hp h7 hp hn hw).mp hnd).1
    omega
  obtain ⟨N, hN, hsq, hq⟩ := loweredLevel hp h7 hn hw
  have hEll := elliptic hn
  have hs := semistable hc
  have hirr := irreducible hm ht hp h7 hEll hs (orderTwo h3 h6 hn)
  obtain ⟨f, hf⟩ := hl p hp h7 E hEll hs hirr hdiv N hsq hq
  exact hf (noForm N hN f)

end OMA.R_mo_308964_R1_H1_R1
