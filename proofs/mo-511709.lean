import OMAStatements.S_mo_511709
import Mathlib

universe u

namespace OMA511709

open Polynomial

/-- Zorn: a subfield maximal among those avoiding `θ`. -/
theorem exists_maximal {Ω : Type u} [Field Ω] (K₀ : Subfield Ω) (θ : Ω) (h : θ ∉ K₀) :
    ∃ K : Subfield Ω, K₀ ≤ K ∧ θ ∉ K ∧ ∀ E : Subfield Ω, K ≤ E → θ ∉ E → E ≤ K := by
  have ih : ∀ c ⊆ {E : Subfield Ω | θ ∉ E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield Ω | θ ∉ E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro hmem
    rw [Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn] at hmem
    obtain ⟨s, hs, hθs⟩ := hmem
    exact hc hs hθs
  obtain ⟨m, hle, hm⟩ := zorn_le_nonempty₀ {E : Subfield Ω | θ ∉ E} ih K₀ h
  exact ⟨m, hle, hm.prop, fun E hE hθ => hm.le_of_ge hθ hE⟩

/-- The data of the counterexample: `K` is maximal among the subfields avoiding `θ`,
a root of `X ^ 2 + X - t` with `t` in `K`. -/
structure MaxData {Ω : Type u} [Field Ω] (K : Subfield Ω) (t θ : Ω) : Prop where
  ht : t ∈ K
  hθ : θ ∉ K
  eq : θ ^ 2 + θ = t
  max : ∀ E : Subfield Ω, K ≤ E → θ ∉ E → E ≤ K

section basic

variable {Ω : Type u} [Field Ω] {K : Subfield Ω} {t θ : Ω}

theorem aeval_theta (H : MaxData K t θ) :
    aeval θ (X ^ 2 + X - C (⟨t, H.ht⟩ : K) : K[X]) = 0 := by
  have hc : algebraMap K Ω ⟨t, H.ht⟩ = t := rfl
  simp [H.eq, hc]

theorem isIntegral_theta (H : MaxData K t θ) : IsIntegral K θ := by
  refine ⟨X ^ 2 + X - C (⟨t, H.ht⟩ : K), ?_, aeval_theta H⟩
  monicity!

theorem natDegree_minpoly (H : MaxData K t θ) : (minpoly K θ).natDegree = 2 := by
  have hne : (X ^ 2 + X - C (⟨t, H.ht⟩ : K) : K[X]) ≠ 0 := by
    have hm : (X ^ 2 + X - C (⟨t, H.ht⟩ : K) : K[X]).Monic := by monicity!
    exact hm.ne_zero
  have hdeg : (X ^ 2 + X - C (⟨t, H.ht⟩ : K) : K[X]).natDegree ≤ 2 := by compute_degree
  have h1 : (minpoly K θ).natDegree ≤ 2 :=
    (natDegree_le_of_dvd (minpoly.dvd K θ (aeval_theta H)) hne).trans hdeg
  have h2 : (minpoly K θ).natDegree ≠ 1 := by
    rw [Ne, minpoly.natDegree_eq_one_iff]
    rintro ⟨y, hy⟩
    exact H.hθ (hy ▸ y.2)
  have h3 : 0 < (minpoly K θ).natDegree := minpoly.natDegree_pos (isIntegral_theta H)
  omega

theorem not_algClosed (H : MaxData K t θ) : ¬ IsAlgClosed K := by
  intro h
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible (isIntegral_theta H))
  have h2 := natDegree_minpoly H
  have h3 : (minpoly K θ).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (h1.trans (by simp))
  omega

theorem not_algFin (H : MaxData K t θ) (hinj : Function.Injective fun n : ℕ => t ^ n) :
    ¬ OMA.S_mo_511709.AlgebraicOverFiniteField K := by
  rintro ⟨F, hF, hfin, hAlg, halg⟩
  have hint : IsIntegral F (⟨t, H.ht⟩ : K) := (halg.isAlgebraic _).isIntegral
  have hfm : Module.Finite F (Algebra.adjoin F {(⟨t, H.ht⟩ : K)}) :=
    Module.Finite.iff_fg.mpr hint.fg_adjoin_singleton
  have hfin' : Finite (Algebra.adjoin F {(⟨t, H.ht⟩ : K)}) := Module.finite_of_finite F
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨⟨t, H.ht⟩, Algebra.self_mem_adjoin_singleton F _⟩ :
      Algebra.adjoin F {(⟨t, H.ht⟩ : K)}) ^ n)
  apply hmn
  apply hinj
  have h' := congrArg (fun z : Algebra.adjoin F {(⟨t, H.ht⟩ : K)} => ((z : K) : Ω)) h
  simpa using h'

end basic

section char2

variable {Ω : Type u} [Field Ω] [CharP Ω 2] {K : Subfield Ω} {t θ : Ω}

theorem sqrt_mem (H : MaxData K t θ) (x : Ω) (hx : x ^ 2 ∈ K) : x ∈ K := by
  have h1 : K.comap (frobenius Ω 2) ≤ K := by
    refine H.max _ ?_ ?_
    · intro y hy
      rw [Subfield.mem_comap, frobenius_def]
      exact pow_mem hy 2
    · intro hθ'
      rw [Subfield.mem_comap, frobenius_def] at hθ'
      apply H.hθ
      have h2 : θ = t - θ ^ 2 := by rw [← H.eq]; ring
      rw [h2]
      exact sub_mem H.ht hθ'
  apply h1
  rw [Subfield.mem_comap, frobenius_def]
  exact hx

theorem not_realClosed : ¬ IsRealClosed K := by
  intro h
  have h1 := h.toIsSemireal.one_add_ne_zero (s := (1 : K)) IsSumSq.one
  exact h1 (CharTwo.add_self_eq_zero 1)

theorem not_listed (H : MaxData K t θ) (hinj : Function.Injective fun n : ℕ => t ^ n) :
    ¬ OMA.S_mo_511709.ListedClass K := by
  rintro (h | h | h)
  · exact not_algClosed H h
  · exact not_realClosed h
  · exact not_algFin H hinj h

end char2

section algclosed

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {K : Subfield Ω} {t θ : Ω}

theorem finrank_one_or_even (H : MaxData K t θ) (E : Type u) [Field E] [Algebra K E]
    [FiniteDimensional K E] : Module.finrank K E = 1 ∨ 2 ∣ Module.finrank K E := by
  let φ : E →ₐ[K] Ω := IsAlgClosed.lift
  by_cases h : ∃ y, φ y = θ
  · obtain ⟨y, hy⟩ := h
    right
    have h1 := minpoly.degree_dvd (K := K) (x := y) (Algebra.IsIntegral.isIntegral y)
    rw [← minpoly.algHom_eq φ φ.injective, hy, natDegree_minpoly H] at h1
    exact h1
  · left
    have hle : φ.fieldRange.toSubfield ≤ K := by
      refine H.max _ ?_ ?_
      · intro x hx
        exact ⟨algebraMap K E ⟨x, hx⟩, φ.commutes ⟨x, hx⟩⟩
      · intro hθ
        exact h hθ
    rw [finrank_eq_one_iff_of_nonzero' (1 : E) one_ne_zero]
    intro w
    have hw : φ w ∈ K := hle ⟨w, rfl⟩
    refine ⟨⟨φ w, hw⟩, ?_⟩
    apply φ.injective
    rw [Algebra.smul_def, mul_one]
    exact φ.commutes ⟨φ w, hw⟩

theorem galois_two_pow (H : MaxData K t θ) (M : Type u) [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] : ∃ k, Module.finrank K M = 2 ^ k := by
  classical
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 (M ≃ₐ[K] M)))
  have h1 : Module.finrank (IntermediateField.fixedField (S : Subgroup (M ≃ₐ[K] M))) M
      = Nat.card (S : Subgroup (M ≃ₐ[K] M)) :=
    IntermediateField.finrank_fixedField_eq_card _
  have h2 : Nat.card (S : Subgroup (M ≃ₐ[K] M)) = 2 ^ (Nat.card (M ≃ₐ[K] M)).factorization 2 :=
    S.card_eq_multiplicity
  have h3 : Nat.card (M ≃ₐ[K] M) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have h4 : Module.finrank K (IntermediateField.fixedField (S : Subgroup (M ≃ₐ[K] M)))
      * Module.finrank (IntermediateField.fixedField (S : Subgroup (M ≃ₐ[K] M))) M
      = Module.finrank K M := Module.finrank_mul_finrank K _ M
  have hpos : Module.finrank K M ≠ 0 := Module.finrank_pos.ne'
  rw [h1, h2, h3] at h4
  rcases finrank_one_or_even H (IntermediateField.fixedField (S : Subgroup (M ≃ₐ[K] M)))
    with h5 | h5
  · rw [h5, one_mul] at h4
    exact ⟨_, h4.symm⟩
  · exfalso
    have h6 : Module.finrank K (IntermediateField.fixedField (S : Subgroup (M ≃ₐ[K] M)))
        = Module.finrank K M / 2 ^ (Module.finrank K M).factorization 2 :=
      (Nat.div_eq_of_eq_mul_left (by positivity) h4.symm).symm
    exact Nat.not_dvd_ordCompl Nat.prime_two hpos (h6 ▸ h5)

end algclosed

section generic

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] {K : Subfield Ω} {t θ : Ω}

theorem perfect (H : MaxData K t θ) : PerfectField K := by
  have hp : PerfectRing K 2 := PerfectRing.ofSurjective K 2 (fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : Ω) (n := 2) (by norm_num)
    refine ⟨⟨z, sqrt_mem H z (hz ▸ x.2)⟩, Subtype.ext ?_⟩
    rw [frobenius_def]
    exact hz)
  exact PerfectRing.toPerfectField K 2

theorem finrank_two_pow (H : MaxData K t θ) (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] : ∃ k, Module.finrank K L = 2 ^ k := by
  have hperf := perfect H
  have hgal : IsGalois K (IntermediateField.normalClosure K L (AlgebraicClosure L)) := ⟨⟩
  obtain ⟨k, hk⟩ := galois_two_pow H (IntermediateField.normalClosure K L (AlgebraicClosure L))
  have hdvd : Module.finrank K L ∣ 2 ^ k :=
    hk ▸ Dvd.intro _ (Module.finrank_mul_finrank K L
      (IntermediateField.normalClosure K L (AlgebraicClosure L)))
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hj⟩

theorem exists_prime_root (H : MaxData K t θ) (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] (p : ℕ) (hp : p.Prime) (a : L) : ∃ b : L, b ^ p = a := by
  by_cases h2 : p = 2
  · subst h2
    have hperf := perfect H
    have hperfL : PerfectField L := Algebra.IsAlgebraic.perfectField K
    have hchar : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
    have hpr : PerfectRing L 2 := PerfectField.toPerfectRing 2
    obtain ⟨b, hb⟩ := surjective_frobenius L 2 a
    exact ⟨b, by rw [← hb, frobenius_def]⟩
  · by_contra hne
    have hne' : ∀ b : L, b ^ p ≠ a := fun b hb => hne ⟨b, hb⟩
    have hirr := X_pow_sub_C_irreducible_of_prime hp hne'
    have hfact : Fact (Irreducible (X ^ p - C a)) := ⟨hirr⟩
    have hne0 : (X ^ p - C a : L[X]) ≠ 0 := hirr.ne_zero
    have hfin : FiniteDimensional L (AdjoinRoot (X ^ p - C a)) :=
      (AdjoinRoot.powerBasis hne0).finite
    have hfr : Module.finrank L (AdjoinRoot (X ^ p - C a)) = p := by
      rw [(AdjoinRoot.powerBasis hne0).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
    have hfinK : FiniteDimensional K (AdjoinRoot (X ^ p - C a)) := FiniteDimensional.trans K L _
    obtain ⟨k, hk⟩ := finrank_two_pow H (AdjoinRoot (X ^ p - C a))
    have h3 : p ∣ 2 ^ k :=
      hk ▸ Dvd.intro_left _ (hfr ▸ Module.finrank_mul_finrank K L (AdjoinRoot (X ^ p - C a)))
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h3))

theorem exists_root (H : MaxData K t θ) (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ) (hn : n ≠ 0) (a : L) : ∃ b : L, b ^ n = a := by
  induction n using Nat.recOnMul generalizing a with
  | zero => exact absurd rfl hn
  | one => exact ⟨a, pow_one a⟩
  | prime p hp => exact exists_prime_root H L p hp a
  | mul m k ihm ihk =>
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨c, hc⟩ := ihk hk a
    obtain ⟨b, hb⟩ := ihm hm c
    exact ⟨b, by rw [pow_mul, hb, hc]⟩

theorem dmt (H : MaxData K t θ) : OMA.S_mo_511709.DivisibleModuloTorsion K := by
  intro L _ _ _
  refine ⟨rootableByOfPowLeftSurj _ _ ?_⟩
  intro n hn x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, hb⟩ := exists_root H L n hn (y : L)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hb
    exact y.ne_zero hb.symm
  refine ⟨QuotientGroup.mk (Units.mk0 b hb0), ?_⟩
  show (QuotientGroup.mk (Units.mk0 b hb0) : Lˣ ⧸ CommGroup.torsion Lˣ) ^ n = _
  rw [← QuotientGroup.mk_pow]
  congr 1
  ext
  simpa using hb

end generic

theorem ratFunc_no_root (k : Type u) [Field k] [CharP k 2] (r : RatFunc k) :
    r ^ 2 + r ≠ RatFunc.X := by
  intro h
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have h' : r * (r + 1) = RatFunc.X := by rw [← h]; ring
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h'
    exact hX h'.symm
  have hr1 : r + 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h'
    exact hX h'.symm
  have hd := RatFunc.intDegree_mul hr hr1
  rw [h', RatFunc.intDegree_X] at hd
  have h10 : (1 : RatFunc k) ≠ 0 := one_ne_zero
  have h1 := RatFunc.intDegree_add_le (x := r) (y := 1) h10 hr1
  rw [RatFunc.intDegree_one] at h1
  have hr' : r + 1 + 1 = r := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hr2 : r + 1 + 1 ≠ 0 := by rw [hr']; exact hr
  have h2 := RatFunc.intDegree_add_le (x := r + 1) (y := 1) h10 hr2
  rw [hr', RatFunc.intDegree_one] at h2
  omega

theorem ratFunc_X_pow_injective (k : Type u) [Field k] :
    Function.Injective fun n : ℕ => (RatFunc.X : RatFunc k) ^ n := by
  intro m n h
  have h' : algebraMap k[X] (RatFunc k) (X ^ m) = algebraMap k[X] (RatFunc k) (X ^ n) := by
    simpa [RatFunc.algebraMap_X] using h
  have h'' := congrArg natDegree (RatFunc.algebraMap_injective k h')
  simpa using h''

theorem exists_counterexample_aux (k : Type u) [Field k] [CharP k 2] :
    ∃ K : Subfield (AlgebraicClosure (RatFunc k)),
      OMA.S_mo_511709.DivisibleModuloTorsion K ∧ ¬ OMA.S_mo_511709.ListedClass K := by
  have hdeg : (X ^ 2 + X - C (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X) :
      (AlgebraicClosure (RatFunc k))[X]).degree ≠ 0 := by
    intro h0
    have h1 : (X ^ 2 + X - C (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X) :
      (AlgebraicClosure (RatFunc k))[X]).natDegree = 2 := by compute_degree!
    have h2 := natDegree_eq_of_degree_eq_some (n := 0) (h0.trans Nat.cast_zero.symm)
    omega
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root _ hdeg
  have heq : θ ^ 2 + θ = algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X := by
    have h1 : θ ^ 2 + θ - algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X = 0 := by
      simpa [IsRoot.def] using hθ
    exact sub_eq_zero.mp h1
  have hθ₀ : θ ∉ (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).fieldRange := by
    rintro ⟨r, rfl⟩
    apply ratFunc_no_root k r
    apply (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective
    rw [← heq, map_add, map_pow]
  obtain ⟨K, hK₀, hθK, hmax⟩ := exists_maximal _ θ hθ₀
  have H : MaxData K (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X) θ :=
    ⟨hK₀ ⟨RatFunc.X, rfl⟩, hθK, heq, hmax⟩
  have hinj : Function.Injective fun n : ℕ =>
      (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X) ^ n := by
    intro m n h
    apply ratFunc_X_pow_injective k
    apply (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective
    simpa using h
  exact ⟨K, dmt H, not_listed H hinj⟩

theorem exists_counterexample : ∃ (Ω : Type u) (_ : Field Ω) (K : Subfield Ω),
    OMA.S_mo_511709.DivisibleModuloTorsion K ∧ ¬ OMA.S_mo_511709.ListedClass K := by
  obtain ⟨K, hK⟩ := exists_counterexample_aux (ULift.{u} (ZMod 2))
  exact ⟨_, _, K, hK⟩

end OMA511709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) := by
  intro h
  obtain ⟨Ω, _, K, h1, h2⟩ := OMA511709.exists_counterexample
  exact h2 ((h K).2.mp h1)
