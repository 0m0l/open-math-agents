import OMAReductions.R_mo_121539_R1
import Mathlib

/-!
# Residual Finiteness of Finite-Rank Coxeter Groups (`mo-121539.R1.H3`)

We prove `OMA.R_mo_121539_R1.H3`: for every finite type `B` and every Coxeter matrix
`M : CoxeterMatrix B`, the Coxeter group `M.Group` is residually finite.

1. **Malcev's Theorem for Finitely Generated Linear Groups over `ℝ`:**
   Given a finite generating set of invertible `B × B` matrices over `ℝ`, their entries generate
   a finitely generated `ℤ`-subalgebra `A ⊆ ℝ`. For any non-identity element in the generated
   subgroup, some entry `a ∈ A` of `g - I` is nonzero. Passing to `L = Localization.Away a`
   and quotienting by a maximal ideal `m` gives a field `F = L ⧸ m` of finite type over `ℤ`.
   Since `ℤ` is a Jacobson ring, Zariski's lemma (`finite_of_finite_type_of_isJacobsonRing`)
   implies `Module.Finite ℤ F`, which forces positive characteristic and hence `Finite F`.
   Reducing entries modulo `m` produces a group homomorphism into the finite group
   `(Matrix B B F)ˣ` separating `g` from `1`.
2. **Tits' Faithful Geometric Representation of `M.Group`:**
   Define the symmetric Gram form `g(i, j) = -1` if `M i j = 0` and `-cos (π / M i j)` otherwise,
   and simple reflections `σ_i(v) = v - 2 * g(i, v) • e_i`. Using the Chebyshev recurrence
   `U_0 = 0, U_1 = 1, U_{k+2} = 2 c U_{k+1} - U_k`, we verify `σ_i^2 = 1` and
   `(σ_i σ_j)^(M i j) = 1`, yielding a homomorphism `ρ : M.Group →* (Matrix B B ℝ)ˣ` whose
   generator matrices lie in a finitely generated `ℤ`-subalgebra `A ⊆ ℝ`. Strong induction on
   `CoxeterSystem.length` with dihedral right-coset decomposition proves that whenever
   `¬ cs.IsRightDescent w i`, all coordinates of `ρ w *ᵥ e_i` are nonnegative; faithfulness
   follows immediately by evaluating at a right descent `i` of any `w ≠ 1`.
-/

namespace OMA.Proof_mo_121539_R1_H3

open Matrix

/-! ## Part 1: Malcev's Theorem for Finitely Generated Subgroups of `GL(B, ℝ)` -/

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨p, hpx, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hmem : x ∈ Ideal.span {(p : ℤ)} := Ideal.mem_sInf.mp hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hmem
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
    omega
  · have : P.IsMaximal := hP.isMaximal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma finite_of_field_finite_type_int (F : Type*) [Field F] [Algebra ℤ F]
    [Algebra.FiniteType ℤ F] : Finite F := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hfin_alg := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hfin_int : Module.Finite ℤ F := by
    convert hfin_alg
    · rfl
    · exact Subsingleton.elim _ _
  have hsmul_eq : ∀ (k : ℤ) (x : F), k • x = (k : F) * x := fun k x => by
    rw [zsmul_eq_mul]
  have hnotcz : ¬ CharZero F := by
    intro hcz
    have hnoeth : IsNoetherian ℤ F := isNoetherian_of_isNoetherianRing_of_finite ℤ F
    have h2ne : (2 : F) ≠ 0 := by exact_mod_cast (by decide : (2 : ℤ) ≠ 0)
    let M : ℕ →o Submodule ℤ F :=
      { toFun := fun n => Submodule.span ℤ {((2 : F)⁻¹) ^ n}
        monotone' := by
          intro a b hab
          rw [Submodule.span_singleton_le_iff_mem]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          have hmul : ((2 : F)⁻¹) ^ a = ((2 : ℤ) ^ d) • (((2 : F)⁻¹) ^ (a + d)) := by
            rw [hsmul_eq, pow_add, mul_comm (((2 : F)⁻¹) ^ a), ← mul_assoc]
            have hinv : ((2 : ℤ) ^ d : F) * ((2 : F)⁻¹) ^ d = 1 := by
              rw [← mul_pow]
              push_cast
              rw [mul_inv_cancel₀ h2ne, one_pow]
            push_cast at hinv ⊢
            rw [hinv, one_mul]
          rw [hmul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)) }
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth M
    have hmem : ((2 : F)⁻¹) ^ (n + 1) ∈ M n := by
      rw [hn (n + 1) (Nat.le_succ n)]
      exact Submodule.subset_span (Set.mem_singleton _)
    change ((2 : F)⁻¹) ^ (n + 1) ∈ Submodule.span ℤ {((2 : F)⁻¹) ^ n} at hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [hsmul_eq] at hk
    have hpow : (2 : F) ^ (n + 1) ≠ 0 := pow_ne_zero _ h2ne
    have h1 : (1 : F) = (2 * k : ℤ) := by
      have hmul := congrArg (fun z : F => z * (2 : F) ^ (n + 1)) hk
      have hrhs : ((2 : F)⁻¹) ^ (n + 1) * (2 : F) ^ (n + 1) = 1 := by
        rw [inv_pow, inv_mul_cancel₀ hpow]
      have hlhs : (k : F) * ((2 : F)⁻¹) ^ n * (2 : F) ^ (n + 1) = (2 * k : ℤ) := by
        rw [pow_succ, mul_assoc, ← mul_assoc (((2 : F)⁻¹) ^ n), inv_pow,
          inv_mul_cancel₀ (pow_ne_zero n h2ne), one_mul]
        push_cast
        ring
      exact hrhs.symm.trans (hmul.symm.trans hlhs)
    have hzero : ((1 - 2 * k : ℤ) : F) = 0 := by
      push_cast at h1 ⊢
      linear_combination h1
    have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
    exact hne (Int.cast_eq_zero.mp hzero)
  have hchar_pos : 0 < ringChar F := by
    by_contra h0
    have hz : ringChar F = 0 := by omega
    have : CharP F 0 := ringChar.of_eq hz
    exact hnotcz (CharP.charP_to_charZero F)
  have hchar_zero : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := F)
  let p := ringChar F
  let f : (s → Fin p) → F := fun g => ∑ y : s, ((g y : ℕ) : ℤ) • (y : F)
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ Submodule.span ℤ (s : Set F) := hs.symm ▸ Submodule.mem_top
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨fun y => ⟨(l y % (p : ℤ)).toNat, ?_⟩, ?_⟩
    · have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hchar_pos
      have hnonneg : 0 ≤ l y % (p : ℤ) := Int.emod_nonneg (l y) hp0.ne'
      have hlt : l y % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos (l y) hp0
      omega
    · dsimp only [f]
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      · refine Finset.sum_congr rfl ?_
        intro y _
        have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hchar_pos
        have hnonneg : 0 ≤ l y % (p : ℤ) := Int.emod_nonneg (l y) hp0.ne'
        have hdiv := Int.emod_add_mul_ediv (l y) (p : ℤ)
        have hcast : (((l y % (p : ℤ)).toNat : ℕ) : ℤ) = l y % (p : ℤ) :=
          Int.toNat_of_nonneg hnonneg
        rw [hcast]
        have hdiff : l y - l y % (p : ℤ) = (p : ℤ) * (l y / (p : ℤ)) := by omega
        have hzmul : (l y - l y % (p : ℤ)) • (y : F) = 0 := by
          rw [hdiff, hsmul_eq]
          push_cast
          rw [hchar_zero, zero_mul, zero_mul]
        rw [sub_smul, sub_eq_zero] at hzmul
        exact hzmul.symm
      · intro y
        simp
  exact Finite.of_surjective f hsurj

private lemma exists_finite_field_hom_ne_zero {S : Set ℝ} (hS : S.Finite)
    (a : Algebra.adjoin ℤ S) (ha : a ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (φ : Algebra.adjoin ℤ S →+* F), φ a ≠ 0 := by
  let A := Algebra.adjoin ℤ S
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite hS
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  let L := Localization.Away a
  have hmem : Submonoid.powers a ≤ nonZeroDivisors A :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha)
  have hinj : Function.Injective (algebraMap A L) := IsLocalization.injective L hmem
  have : Nontrivial L := hinj.nontrivial
  have : Monoid.FG (Submonoid.powers a) := by
    refine ⟨{⟨a, Submonoid.mem_powers a⟩}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, ⟨n, rfl⟩⟩ _
    have hpow : (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) ^ n =
        ⟨a ^ n, ⟨n, rfl⟩⟩ := by
      ext
      simp
    rw [← hpow]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) n
  have : Algebra.FiniteType A L := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers a) L
  have : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := L) ‹_› ‹_›
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  let _ : Field (L ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType ℤ (L ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  have : Finite (L ⧸ m) := finite_of_field_finite_type_int (L ⧸ m)
  let φ : A →+* (L ⧸ m) := (Ideal.Quotient.mk m).comp (algebraMap A L)
  have hunit : IsUnit (φ a) := (IsLocalization.Away.algebraMap_isUnit a).map (Ideal.Quotient.mk m)
  exact ⟨L ⧸ m, inferInstance, inferInstance, φ, hunit.ne_zero⟩

private lemma residuallyFinite_of_matrix_hom {G B : Type} [Group G] [Fintype B] [DecidableEq B]
    {S : Set ℝ} (hS : S.Finite)
    (ρ : G →* (Matrix B B (Algebra.adjoin ℤ S))ˣ) (hinj : Function.Injective ρ) :
    Group.ResiduallyFinite G := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  have hne : ρ g ≠ 1 := fun h => hg (hinj (h.trans (map_one ρ).symm))
  have hmat_ne : (ρ g : Matrix B B (Algebra.adjoin ℤ S)) ≠ 1 :=
    fun h => hne (Units.ext h)
  have hex : ∃ p q : B, (ρ g : Matrix B B (Algebra.adjoin ℤ S)) p q ≠ (1 : Matrix B B _) p q := by
    by_contra hall
    push Not at hall
    exact hmat_ne (Matrix.ext hall)
  obtain ⟨p, q, hpq⟩ := hex
  let a : Algebra.adjoin ℤ S := (ρ g : Matrix B B _) p q - (1 : Matrix B B _) p q
  have ha : a ≠ 0 := sub_ne_zero.mpr hpq
  obtain ⟨F, _, _, φ, hφa⟩ := exists_finite_field_hom_ne_zero hS a ha
  let ψ : G →* (Matrix B B F)ˣ := (Units.map (φ.mapMatrix).toMonoidHom).comp ρ
  refine ⟨(Matrix B B F)ˣ, inferInstance, inferInstance, ψ, ?_⟩
  intro hψ
  have h1 : ((ψ g : Matrix B B F) p q) = (1 : Matrix B B F) p q := by
    rw [hψ]
    rfl
  have h2 : φ ((ρ g : Matrix B B _) p q) = φ ((1 : Matrix B B _) p q) := by
    simpa [ψ, RingHom.mapMatrix_apply, Matrix.one_apply] using h1
  apply hφa
  change φ ((ρ g : Matrix B B _) p q - (1 : Matrix B B _) p q) = 0
  rw [map_sub, h2, sub_self]

/-! ## Part 2: Chebyshev Polynomials and Tits' Faithful Representation -/

private def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

private lemma cheb_one (n : ℕ) : cheb 1 n = (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | k + 2 =>
      rw [cheb, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

private lemma sin_mul_cheb_cos (θ : ℝ) (n : ℕ) :
    Real.sin θ * cheb (Real.cos θ) n = Real.sin ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | k + 2 =>
      rw [cheb]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hlhs : Real.sin θ * (2 * Real.cos θ * cheb (Real.cos θ) (k + 1) - cheb (Real.cos θ) k) =
          2 * Real.cos θ * (Real.sin θ * cheb (Real.cos θ) (k + 1)) -
            (Real.sin θ * cheb (Real.cos θ) k) := by ring
      rw [hlhs, h1, h0]
      have hadd := Real.sin_add (((k : ℝ) + 1) * θ) θ
      have hsub := Real.sin_sub (((k : ℝ) + 1) * θ) θ
      have heq1 : ((k + 2 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ + θ := by push_cast; ring
      have heq2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
      have heq3 : ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ := by push_cast; ring
      rw [heq1, heq2, heq3, hadd, hsub]
      ring

private lemma cheb_cos_pi_div_nonneg {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ m) :
    0 ≤ cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
  have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hprod := sin_mul_cheb_cos (Real.pi / (m : ℝ)) n
  have hangle_nonneg : 0 ≤ (n : ℝ) * (Real.pi / (m : ℝ)) := by positivity
  have hangle_le : (n : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
    rw [mul_div_assoc', div_le_iff₀ hm_pos]
    have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin ((n : ℝ) * (Real.pi / (m : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hangle_nonneg hangle_le
  nlinarith

private lemma cheb_cos_pi_div_two_mul {m : ℕ} (hm : 2 ≤ m) :
    cheb (Real.cos (Real.pi / (m : ℝ))) (2 * m) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
  have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi / (m : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hprod := sin_mul_cheb_cos (Real.pi / (m : ℝ)) (2 * m)
  have harg : ((2 * m : ℕ) : ℝ) * (Real.pi / (m : ℝ)) = 2 * Real.pi := by
    push_cast
    field_simp [hm_pos.ne']
  rw [harg, Real.sin_two_pi] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left hsin_ne

private lemma cheb_cos_pi_div_two_mul_succ {m : ℕ} (hm : 2 ≤ m) :
    cheb (Real.cos (Real.pi / (m : ℝ))) (2 * m + 1) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
  have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi / (m : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hprod := sin_mul_cheb_cos (Real.pi / (m : ℝ)) (2 * m + 1)
  have harg : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / (m : ℝ)) = Real.pi / (m : ℝ) + 2 * Real.pi := by
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [harg, Real.sin_add_two_pi] at hprod
  exact mul_left_cancel₀ hsin_ne (by simpa using hprod)

section TitsBasic

variable {B : Type} (M : CoxeterMatrix B)

private noncomputable def gram (i j : B) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

private lemma gram_self (i : B) : gram M i i = 1 := by
  simp [gram]

private lemma gram_symm (i j : B) : gram M i j = gram M j i := by
  have h : M i j = M j i := M.symmetric i j
  simp [gram, h]

private def altLeft (i j : B) : ℕ → M.Group
  | 0 => 1
  | r + 1 => (if Even r then M.simple j else M.simple i) * altLeft i j r

private lemma altLeft_succ_right (i j : B) (r : ℕ) :
    altLeft M i j (r + 1) = altLeft M j i r * M.simple j := by
  induction r generalizing i j with
  | zero => simp [altLeft]
  | succ r ih =>
    rw [altLeft, ih i j, altLeft, mul_assoc]
    by_cases hr : Even r
    · have hne : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp [hr, hne]
    · have hev : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp [hr, hev]

private lemma length_altLeft_le (i j : B) (r : ℕ) :
    M.toCoxeterSystem.length (altLeft M i j r) ≤ r := by
  induction r with
  | zero => simp [altLeft]
  | succ r ih =>
    rw [altLeft]
    have h1 := M.toCoxeterSystem.length_mul_le
      (if Even r then M.simple j else M.simple i) (altLeft M i j r)
    have h2 : M.toCoxeterSystem.length (if Even r then M.simple j else M.simple i) = 1 := by
      split_ifs <;>
        simpa [CoxeterMatrix.toCoxeterSystem_simple] using M.toCoxeterSystem.length_simple _
    omega

private lemma altLeft_mul_altLeft_eq_pow (i j : B) (k : ℕ) :
    altLeft M i j (2 * k) = (M.simple i * M.simple j) ^ k ∧
      altLeft M i j (2 * k + 1) = M.simple j * (M.simple i * M.simple j) ^ k := by
  induction k with
  | zero => simp [altLeft]
  | succ k ih =>
    have hev : Even (2 * k) := ⟨k, by omega⟩
    have hodd : ¬ Even (2 * k + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr hev
    have h2 : altLeft M i j (2 * (k + 1)) = (M.simple i * M.simple j) ^ (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, altLeft, if_neg hodd, ih.2,
        pow_succ', mul_assoc]
    have hev2 : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
    have h21 : altLeft M i j (2 * (k + 1) + 1) =
        M.simple j * (M.simple i * M.simple j) ^ (k + 1) := by
      rw [altLeft, if_pos hev2, h2]
    exact ⟨h2, h21⟩

private lemma altLeft_swap_at_entry (i j : B) :
    altLeft M i j (M i j) = altLeft M j i (M i j) := by
  have hrel : (M.simple i * M.simple j) ^ M i j = 1 := by
    simpa [CoxeterMatrix.toCoxeterSystem_simple] using
      M.toCoxeterSystem.simple_mul_simple_pow i j
  have hsi : M.simple i * M.simple i = 1 := by
    simpa [CoxeterMatrix.toCoxeterSystem_simple] using
      M.toCoxeterSystem.simple_mul_simple_self i
  have hsj : M.simple j * M.simple j = 1 := by
    simpa [CoxeterMatrix.toCoxeterSystem_simple] using
      M.toCoxeterSystem.simple_mul_simple_self j
  have hinv_pair : (M.simple i * M.simple j) * (M.simple j * M.simple i) = 1 := by
    rw [mul_assoc, ← mul_assoc (M.simple j), hsj, one_mul, hsi]
  have hinv_eq : (M.simple i * M.simple j)⁻¹ = M.simple j * M.simple i :=
    inv_eq_of_mul_eq_one_right hinv_pair
  rcases Nat.even_or_odd (M i j) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : M i j = 2 * k := by omega
    rw [h2k, (altLeft_mul_altLeft_eq_pow M i j k).1, (altLeft_mul_altLeft_eq_pow M j i k).1]
    rw [h2k, mul_comm 2 k, pow_mul, pow_two] at hrel
    have hinv_k : ((M.simple i * M.simple j) ^ k)⁻¹ = (M.simple i * M.simple j) ^ k :=
      inv_eq_of_mul_eq_one_right hrel
    rw [← inv_pow, hinv_eq] at hinv_k
    exact hinv_k.symm
  · rw [hk, (altLeft_mul_altLeft_eq_pow M i j k).2, (altLeft_mul_altLeft_eq_pow M j i k).2]
    rw [hk, pow_succ, mul_comm 2 k, pow_mul, pow_two] at hrel
    have hlhs :
        ((M.simple i * M.simple j) ^ k * M.simple i) *
          (M.simple j * (M.simple i * M.simple j) ^ k) = 1 := by
      set g := M.simple i * M.simple j
      calc
        (g ^ k * M.simple i) * (M.simple j * g ^ k)
            = g ^ k * g * g ^ k := by simp [g, mul_assoc]
        _ = g ^ k * (g * g ^ k) := by rw [mul_assoc]
        _ = g ^ k * (g ^ k * g) := by rw [← pow_succ', ← pow_succ]
        _ = g ^ k * g ^ k * g := by rw [← mul_assoc]
        _ = 1 := hrel
    have hrhs :
        ((M.simple i * M.simple j) ^ k * M.simple i) *
          (M.simple i * (M.simple j * M.simple i) ^ k) = 1 := by
      calc
        ((M.simple i * M.simple j) ^ k * M.simple i) *
            (M.simple i * (M.simple j * M.simple i) ^ k)
            = (M.simple i * M.simple j) ^ k * (M.simple i * M.simple i) *
                (M.simple j * M.simple i) ^ k := by simp [mul_assoc]
        _ = (M.simple i * M.simple j) ^ k * ((M.simple i * M.simple j) ^ k)⁻¹ := by
              rw [hsi, mul_one, ← inv_pow, hinv_eq]
        _ = 1 := mul_inv_cancel _
    exact mul_left_cancel (hlhs.trans hrhs.symm)

private lemma dihedral_coset_decomp (i j : B) (w : M.Group)
    (hwi : ¬ M.toCoxeterSystem.IsRightDescent w i) :
    ∃ (u : M.Group) (r : ℕ),
      ¬ M.toCoxeterSystem.IsRightDescent u i ∧
      ¬ M.toCoxeterSystem.IsRightDescent u j ∧
      w = u * altLeft M i j r ∧
      M.toCoxeterSystem.length w = M.toCoxeterSystem.length u + r := by
  have hgen : ∀ n : ℕ, ∀ (a b : B) (x : M.Group),
      M.toCoxeterSystem.length x = n → ¬ M.toCoxeterSystem.IsRightDescent x a →
      ∃ (u : M.Group) (r : ℕ),
        ¬ M.toCoxeterSystem.IsRightDescent u a ∧ ¬ M.toCoxeterSystem.IsRightDescent u b ∧
        x = u * altLeft M a b r ∧ M.toCoxeterSystem.length x = M.toCoxeterSystem.length u + r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b x hlen hxa
      by_cases hxb : M.toCoxeterSystem.IsRightDescent x b
      · have hlen' : M.toCoxeterSystem.length (x * M.simple b) + 1 = n := by
          have hd := M.toCoxeterSystem.isRightDescent_iff.mp hxb
          rw [CoxeterMatrix.toCoxeterSystem_simple] at hd
          omega
        have hnotb : ¬ M.toCoxeterSystem.IsRightDescent (x * M.simple b) b := by
          rw [CoxeterSystem.not_isRightDescent_iff, CoxeterMatrix.toCoxeterSystem_simple]
          have hsq : M.simple b * M.simple b = 1 := by
            have := M.toCoxeterSystem.simple_mul_simple_self b
            rwa [CoxeterMatrix.toCoxeterSystem_simple] at this
          rw [mul_assoc, hsq, mul_one]
          omega
        obtain ⟨u, r, hub, hua, hux, hlu⟩ := ih (M.toCoxeterSystem.length (x * M.simple b))
          (by omega) b a (x * M.simple b) rfl hnotb
        refine ⟨u, r + 1, hua, hub, ?_, ?_⟩
        · have hsq : M.simple b * M.simple b = 1 := by
            have := M.toCoxeterSystem.simple_mul_simple_self b
            rwa [CoxeterMatrix.toCoxeterSystem_simple] at this
          calc
            x = (x * M.simple b) * M.simple b := by rw [mul_assoc, hsq, mul_one]
            _ = (u * altLeft M b a r) * M.simple b := by rw [hux]
            _ = u * altLeft M a b (r + 1) := by rw [mul_assoc, altLeft_succ_right]
        · omega
      · exact ⟨x, 0, hxa, hxb, by simp [altLeft], by simp⟩
  exact hgen (M.toCoxeterSystem.length w) i j w rfl hwi

private lemma altLeft_split (i j : B) (r m : ℕ) (hrm : m ≤ r) :
    ∃ v : M.Group,
      M.toCoxeterSystem.length v ≤ r - m ∧
      altLeft M i j r = v * altLeft M i j m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrm
  clear hrm
  induction k with
  | zero =>
    exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨v, hvlen, hveq⟩ := ih
    rw [show k + 1 + m = (k + m) + 1 by omega, altLeft, hveq, ← mul_assoc]
    refine ⟨(if Even (k + m) then M.simple j else M.simple i) * v, ?_, rfl⟩
    have h1 := M.toCoxeterSystem.length_mul_le
      (if Even (k + m) then M.simple j else M.simple i) v
    have h2 : M.toCoxeterSystem.length (if Even (k + m) then M.simple j else M.simple i) = 1 := by
      split_ifs <;>
        simpa [CoxeterMatrix.toCoxeterSystem_simple] using M.toCoxeterSystem.length_simple _
    omega

end TitsBasic

section Tits

variable {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

private noncomputable def reflMat (i : B) : Matrix B B ℝ :=
  Matrix.of fun r c => (if r = c then (1 : ℝ) else 0) - if r = i then 2 * gram M i c else 0

private lemma reflMat_mulVec_single (i k : B) :
    reflMat M i *ᵥ Pi.single k (1 : ℝ) =
      Pi.single k (1 : ℝ) - (2 * gram M i k) • Pi.single i (1 : ℝ) := by
  ext r
  simp only [reflMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases hri : r = i <;> by_cases hrk : r = k <;> simp [hri, hrk, Pi.single_apply]
  · intro c _ hck
    simp [hck]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma reflMat_mulVec_single_self (i : B) :
    reflMat M i *ᵥ Pi.single i (1 : ℝ) = -Pi.single i (1 : ℝ) := by
  rw [reflMat_mulVec_single, gram_self]
  ext r
  simp
  ring

private lemma matrix_eq_of_mulVec_single {P Q : Matrix B B ℝ}
    (h : ∀ k : B, P *ᵥ Pi.single k (1 : ℝ) = Q *ᵥ Pi.single k (1 : ℝ)) : P = Q := by
  ext r k
  have hk := congrFun (h k) r
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hk

private lemma reflMat_mul_self (i : B) : reflMat M i * reflMat M i = 1 := by
  apply matrix_eq_of_mulVec_single
  intro k
  rw [← Matrix.mulVec_mulVec, reflMat_mulVec_single, Matrix.mulVec_sub, Matrix.mulVec_smul,
    reflMat_mulVec_single, reflMat_mulVec_single_self, Matrix.one_mulVec]
  ext r
  simp

private noncomputable def reflUnit (i : B) : (Matrix B B ℝ)ˣ :=
  ⟨reflMat M i, reflMat M i, reflMat_mul_self M i, reflMat_mul_self M i⟩

private lemma reflMat_pair_pow_mulVec_single {i j : B} (_hij : i ≠ j) (k : ℕ) :
    let c := -gram M i j
    ((reflMat M i * reflMat M j) ^ k) *ᵥ Pi.single i (1 : ℝ) =
      cheb c (2 * k + 1) • Pi.single i (1 : ℝ) + cheb c (2 * k) • Pi.single j (1 : ℝ) := by
  dsimp only
  set c := -gram M i j
  have hsi : reflMat M i *ᵥ Pi.single j (1 : ℝ) =
      Pi.single j (1 : ℝ) + (2 * c) • Pi.single i (1 : ℝ) := by
    rw [reflMat_mulVec_single]
    ext r
    simp [c]
    ring
  have hsj : reflMat M j *ᵥ Pi.single i (1 : ℝ) =
      Pi.single i (1 : ℝ) + (2 * c) • Pi.single j (1 : ℝ) := by
    rw [reflMat_mulVec_single, gram_symm M j i]
    ext r
    simp [c]
    ring
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    simp [cheb]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg,
      hsj, hsi, reflMat_mulVec_single_self]
    have h1 : cheb c (2 * (k + 1)) = 2 * c * cheb c (2 * k + 1) - cheb c (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, cheb]
    have h2 : cheb c (2 * (k + 1) + 1) =
        2 * c * cheb c (2 * (k + 1)) - cheb c (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, cheb,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, h2, h1]
    ring

private lemma reflMat_coxeter_rel (i j : B) :
    (reflMat M i * reflMat M j) ^ M i j = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, reflMat_mul_self]
  by_cases hm0 : M i j = 0
  · rw [hm0, pow_zero]
  have hm2 : 2 ≤ M i j := by
    have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
    omega
  set m := M i j
  set T : Matrix B B ℝ := reflMat M i * reflMat M j
  set c := -gram M i j
  have hc_eq : c = Real.cos (Real.pi / (m : ℝ)) := by
    simp [c, gram, hm0, m]
  have hTi : (T ^ m) *ᵥ Pi.single i (1 : ℝ) = Pi.single i (1 : ℝ) := by
    have h := reflMat_pair_pow_mulVec_single M hij m
    dsimp only at h
    change (T ^ m) *ᵥ Pi.single i (1 : ℝ) =
      cheb c (2 * m + 1) • Pi.single i (1 : ℝ) + cheb c (2 * m) • Pi.single j (1 : ℝ) at h
    rw [h, hc_eq, cheb_cos_pi_div_two_mul_succ hm2, cheb_cos_pi_div_two_mul hm2]
    simp
  have hTj : (T ^ m) *ᵥ Pi.single j (1 : ℝ) = Pi.single j (1 : ℝ) := by
    have hsymm : M j i = m := M.symmetric j i
    have hrev := reflMat_pair_pow_mulVec_single M (Ne.symm hij) m
    dsimp only at hrev
    have hcj : -gram M j i = Real.cos (Real.pi / (m : ℝ)) := by
      rw [gram_symm M j i]
      exact hc_eq
    rw [hcj, cheb_cos_pi_div_two_mul_succ hm2, cheb_cos_pi_div_two_mul hm2] at hrev
    simp only [one_smul, zero_smul, add_zero] at hrev
    have hinv : T * (reflMat M j * reflMat M i) = 1 := by
      dsimp only [T]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat M j), reflMat_mul_self, Matrix.one_mul,
        reflMat_mul_self]
    have hpow_inv : T ^ m * (reflMat M j * reflMat M i) ^ m = 1 := by
      have hcomm : Commute T (reflMat M j * reflMat M i) := by
        rw [Commute, SemiconjBy, hinv]
        dsimp only [T]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat M i), reflMat_mul_self, Matrix.one_mul,
          reflMat_mul_self]
      rw [← hcomm.mul_pow, hinv, one_pow]
    calc
      (T ^ m) *ᵥ Pi.single j (1 : ℝ)
          = (T ^ m) *ᵥ (((reflMat M j * reflMat M i) ^ m) *ᵥ Pi.single j (1 : ℝ)) := by rw [hrev]
      _ = (T ^ m * (reflMat M j * reflMat M i) ^ m) *ᵥ Pi.single j (1 : ℝ) := by
          rw [Matrix.mulVec_mulVec]
      _ = Pi.single j (1 : ℝ) := by rw [hpow_inv, Matrix.one_mulVec]
  have hinv2 : ∀ a b : ℝ,
      ∃ a' b' : ℝ, T *ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) =
        a' • Pi.single i (1 : ℝ) + b' • Pi.single j (1 : ℝ) := by
    intro a b
    have h1 := reflMat_pair_pow_mulVec_single M hij 1
    dsimp only at h1
    rw [pow_one] at h1
    have h2 : T *ᵥ Pi.single j (1 : ℝ) =
        (-2 * c) • Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j (1 : ℝ) := by
      dsimp only [T]
      rw [← Matrix.mulVec_mulVec, reflMat_mulVec_single_self, Matrix.mulVec_neg,
        reflMat_mulVec_single]
      ext r
      simp [c]
      ring
    refine ⟨a * cheb c 3 + b * (-2 * c), a * cheb c 2 + b * (-1), ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
    ext r
    simp
    ring
  have hpow_span : ∀ (t : ℕ) (a b : ℝ),
      ∃ a' b' : ℝ, (T ^ t) *ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) =
        a' • Pi.single i (1 : ℝ) + b' • Pi.single j (1 : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro a b
      exact ⟨a, b, by simp [Matrix.one_mulVec]⟩
    | succ t ih =>
      intro a b
      obtain ⟨a1, b1, h1⟩ := ih a b
      obtain ⟨a2, b2, h2⟩ := hinv2 a1 b1
      refine ⟨a2, b2, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, h1, h2]
  have hfix_zero : ∀ a b : ℝ,
      T *ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) →
      a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) = 0 := by
    intro a b hfix
    set u := a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)
    have hsi_eq_sj : reflMat M j *ᵥ u = reflMat M i *ᵥ u := by
      have hmul := congrArg (fun v => reflMat M i *ᵥ v) hfix
      dsimp only [T] at hmul
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, reflMat_mul_self, Matrix.one_mul] at hmul
    have hsi_u : reflMat M i *ᵥ u =
        (-a + 2 * c * b) • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
      dsimp only [u]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        reflMat_mulVec_single_self, reflMat_mulVec_single]
      ext r
      simp [c]
      ring
    have hsj_u : reflMat M j *ᵥ u =
        a • Pi.single i (1 : ℝ) + (2 * c * a - b) • Pi.single j (1 : ℝ) := by
      dsimp only [u]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        reflMat_mulVec_single, gram_symm M j i, reflMat_mulVec_single_self]
      ext r
      simp [c]
      ring
    rw [hsj_u, hsi_u] at hsi_eq_sj
    have hi_coord := congrFun hsi_eq_sj i
    have hj_coord := congrFun hsi_eq_sj j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij), mul_one, mul_zero,
      add_zero, zero_add] at hi_coord hj_coord
    have hc_lt_one : c < 1 := by
      rw [hc_eq]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
      have hθ_lt : Real.pi / (m : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hm_pos]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith [Real.pi_pos]
      have hstrict := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hθ_pos.le, hθ_lt⟩ hθ_pos
      simpa [Real.cos_zero] using hstrict
    have hc_nonneg : 0 ≤ c := by
      rw [hc_eq]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hθ_nonneg : 0 ≤ Real.pi / (m : ℝ) := by positivity
      have hθ_le : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        exact_mod_cast hm2
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    have h1mc : 0 < 1 - c * c := by nlinarith
    have ha_mul : (1 - c * c) * a = 0 := by
      have ha_eq : a = c * b := by linarith
      have hb_eq : b = c * a := by linarith
      nlinarith
    have ha0 : a = 0 := (mul_eq_zero.mp ha_mul).resolve_left h1mc.ne'
    have hb0 : b = 0 := by nlinarith
    simp [u, ha0, hb0]
  apply matrix_eq_of_mulVec_single
  intro k
  rw [Matrix.one_mulVec]
  have hstep : ∃ α β : ℝ,
      T *ᵥ Pi.single k (1 : ℝ) =
        Pi.single k (1 : ℝ) + (α • Pi.single i (1 : ℝ) + β • Pi.single j (1 : ℝ)) := by
    refine ⟨-2 * gram M i k - 4 * c * gram M j k, -2 * gram M j k, ?_⟩
    dsimp only [T]
    rw [← Matrix.mulVec_mulVec, reflMat_mulVec_single, Matrix.mulVec_sub, Matrix.mulVec_smul,
      reflMat_mulVec_single, reflMat_mulVec_single]
    ext r
    simp [c]
    ring
  obtain ⟨α, β, hstep⟩ := hstep
  set w := α • Pi.single i (1 : ℝ) + β • Pi.single j (1 : ℝ)
  have hpow_k : ∀ t : ℕ,
      (T ^ t) *ᵥ Pi.single k (1 : ℝ) =
        Pi.single k (1 : ℝ) + ∑ s ∈ Finset.range t, (T ^ s) *ᵥ w := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, hstep, add_assoc]
      congr 1
      rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, add_comm]
      congr 1
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [hpow_k m]
  set u := ∑ s ∈ Finset.range m, (T ^ s) *ᵥ w
  have hu_span : ∃ a b : ℝ, u = a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
    have hgen : ∀ n : ℕ, ∃ a b : ℝ,
        ∑ s ∈ Finset.range n, (T ^ s) *ᵥ w =
          a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
      intro n
      induction n with
      | zero => exact ⟨0, 0, by simp⟩
      | succ n ih =>
        obtain ⟨a1, b1, h1⟩ := ih
        obtain ⟨a2, b2, h2⟩ := hpow_span n α β
        refine ⟨a1 + a2, b1 + b2, ?_⟩
        rw [Finset.sum_range_succ, h1, h2]
        ext r
        simp
        ring
    exact hgen m
  have hTm_w : (T ^ m) *ᵥ w = w := by
    dsimp only [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hTi, hTj]
  have hTu : T *ᵥ u = u := by
    dsimp only [u]
    rw [Matrix.mulVec_sum]
    have hl : ∑ s ∈ Finset.range m, T *ᵥ ((T ^ s) *ᵥ w) =
        ∑ s ∈ Finset.range m, (T ^ (s + 1)) *ᵥ w := by
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hl]
    have hshift := Finset.sum_range_succ' (fun s => (T ^ s) *ᵥ w) m
    have hlast := Finset.sum_range_succ (fun s => (T ^ s) *ᵥ w) m
    rw [pow_zero, Matrix.one_mulVec] at hshift
    rw [hTm_w] at hlast
    have heq : (∑ s ∈ Finset.range m, (T ^ (s + 1)) *ᵥ w) + w =
        (∑ s ∈ Finset.range m, (T ^ s) *ᵥ w) + w := hshift.symm.trans hlast
    exact add_right_cancel heq
  obtain ⟨a, b, hab⟩ := hu_span
  have hu0 : u = 0 := by
    rw [hab] at hTu ⊢
    exact hfix_zero a b hTu
  rw [hu0, add_zero]

private noncomputable def titsRep : M.Group →* (Matrix B B ℝ)ˣ :=
  M.toCoxeterSystem.lift
    ⟨reflUnit M, fun i j => by
      apply Units.ext
      simpa [reflUnit] using reflMat_coxeter_rel M i j⟩

private lemma titsRep_simple (i : B) :
    ((titsRep M (M.simple i) : (Matrix B B ℝ)ˣ) : Matrix B B ℝ) = reflMat M i := by
  have h : titsRep M (M.simple i) = reflUnit M i := by
    rw [← CoxeterMatrix.toCoxeterSystem_simple]
    exact M.toCoxeterSystem.lift_apply_simple _ i
  rw [h]
  rfl

private lemma titsRep_altLeft_mulVec_single {i j : B} (_hij : i ≠ j) (r : ℕ) :
    let c := -gram M i j
    ((titsRep M (altLeft M i j r) : (Matrix B B ℝ)ˣ) : Matrix B B ℝ) *ᵥ Pi.single i (1 : ℝ) =
      if Even r then
        cheb c (r + 1) • Pi.single i (1 : ℝ) + cheb c r • Pi.single j (1 : ℝ)
      else
        cheb c r • Pi.single i (1 : ℝ) + cheb c (r + 1) • Pi.single j (1 : ℝ) := by
  dsimp only
  set c := -gram M i j
  have hsi : reflMat M i *ᵥ Pi.single j (1 : ℝ) =
      Pi.single j (1 : ℝ) + (2 * c) • Pi.single i (1 : ℝ) := by
    rw [reflMat_mulVec_single]
    ext x
    simp [c]
    ring
  have hsj : reflMat M j *ᵥ Pi.single i (1 : ℝ) =
      Pi.single i (1 : ℝ) + (2 * c) • Pi.single j (1 : ℝ) := by
    rw [reflMat_mulVec_single, gram_symm M j i]
    ext x
    simp [c]
    ring
  induction r with
  | zero =>
    rw [altLeft, map_one, Units.val_one, Matrix.one_mulVec]
    simp [cheb]
  | succ r ih =>
    rw [altLeft, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ih]
    by_cases hr : Even r
    · have hne : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_pos hr, if_pos hr, if_neg hne, titsRep_simple]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hsj, reflMat_mulVec_single_self]
      have hcheb : cheb c (r + 2) = 2 * c * cheb c (r + 1) - cheb c r := by rw [cheb]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hcheb]
      ring
    · have hev : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_neg hr, if_neg hr, if_pos hev, titsRep_simple]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        reflMat_mulVec_single_self, hsi]
      have hcheb : cheb c (r + 2) = 2 * c * cheb c (r + 1) - cheb c r := by rw [cheb]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hcheb]
      ring

private lemma titsRep_nonneg_of_not_isRightDescent (w : M.Group) :
    ∀ i : B, ¬ M.toCoxeterSystem.IsRightDescent w i →
      ∀ b : B, 0 ≤ (((titsRep M w : (Matrix B B ℝ)ˣ) : Matrix B B ℝ) *ᵥ Pi.single i (1 : ℝ)) b := by
  have hstrong : ∀ n : ℕ, ∀ w : M.Group, M.toCoxeterSystem.length w = n →
      ∀ i : B, ¬ M.toCoxeterSystem.IsRightDescent w i →
        ∀ b : B, 0 ≤ (((titsRep M w : (Matrix B B ℝ)ˣ) : Matrix B B ℝ) *ᵥ Pi.single i (1 : ℝ)) b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen i hwi
      by_cases hw1 : w = 1
      · subst hw1
        intro b
        by_cases hbi : b = i <;> simp [hbi]
      · obtain ⟨j, hwj⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw1
        have hij : i ≠ j := fun h => hwi (h ▸ hwj)
        obtain ⟨u, r, hui, huj, hwu, hlen_wu⟩ := dihedral_coset_decomp M i j w hwi
        have hr_pos : 0 < r := by
          by_contra hr0
          have hrz : r = 0 := by omega
          rw [hrz, altLeft, mul_one] at hwu
          exact huj (hwu ▸ hwj)
        have hlen_u_lt : M.toCoxeterSystem.length u < n := by omega
        have hui_pos := ih (M.toCoxeterSystem.length u) hlen_u_lt u rfl i hui
        have huj_pos := ih (M.toCoxeterSystem.length u) hlen_u_lt u rfl j huj
        have hr_bound : M i j = 0 ∨ r < M i j := by
          by_cases hm0 : M i j = 0
          · exact Or.inl hm0
          · right
            by_contra hge
            push Not at hge
            have hm_pos : 0 < M i j := Nat.pos_of_ne_zero hm0
            obtain ⟨v, hvlen, hveq⟩ := altLeft_split M i j r (M i j) hge
            have hswap : altLeft M i j (M i j) = altLeft M i j (M i j - 1) * M.simple i := by
              rw [altLeft_swap_at_entry M i j]
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc]
              exact altLeft_succ_right M j i (M i j - 1)
            have hsi_sq : M.simple i * M.simple i = 1 := by
              have := M.toCoxeterSystem.simple_mul_simple_self i
              rwa [CoxeterMatrix.toCoxeterSystem_simple] at this
            have hwsi : w * M.simple i = u * v * altLeft M i j (M i j - 1) := by
              rw [hwu, hveq, hswap]
              calc
                u * (v * (altLeft M i j (M i j - 1) * M.simple i)) * M.simple i
                    = u * v * altLeft M i j (M i j - 1) * (M.simple i * M.simple i) := by
                        simp [mul_assoc]
                _ = u * v * altLeft M i j (M i j - 1) := by rw [hsi_sq, mul_one]
            have hlt : M.toCoxeterSystem.length (w * M.simple i) < M.toCoxeterSystem.length w := by
              rw [hwsi]
              have h1 := M.toCoxeterSystem.length_mul_le (u * v) (altLeft M i j (M i j - 1))
              have h2 := M.toCoxeterSystem.length_mul_le u v
              have h3 := length_altLeft_le M i j (M i j - 1)
              omega
            exact hwi (by simpa [CoxeterSystem.IsRightDescent, CoxeterMatrix.toCoxeterSystem_simple] using hlt)
        have hcheb_nonneg : ∀ t : ℕ, t ≤ r + 1 → 0 ≤ cheb (-gram M i j) t := by
          intro t ht
          rcases hr_bound with hm0 | hrm
          · have hc1 : -gram M i j = 1 := by simp [gram, hm0]
            rw [hc1, cheb_one]
            exact Nat.cast_nonneg t
          · have hm0 : M i j ≠ 0 := by omega
            have hm2 : 2 ≤ M i j := by
              have := M.off_diagonal i j hij
              omega
            have hcc : -gram M i j = Real.cos (Real.pi / (M i j : ℝ)) := by simp [gram, hm0]
            rw [hcc]
            exact cheb_cos_pi_div_nonneg hm2 (by omega)
        have halt := titsRep_altLeft_mulVec_single M hij r
        dsimp only at halt
        rw [hwu, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, halt]
        intro b
        by_cases hrev : Even r
        · rw [if_pos hrev, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (hcheb_nonneg (r + 1) le_rfl) (hui_pos b))
            (mul_nonneg (hcheb_nonneg r (by omega)) (huj_pos b))
        · rw [if_neg hrev, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (hcheb_nonneg r (by omega)) (hui_pos b))
            (mul_nonneg (hcheb_nonneg (r + 1) le_rfl) (huj_pos b))
  exact hstrong (M.toCoxeterSystem.length w) w rfl

private lemma titsRep_injective : Function.Injective (titsRep M) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨i, hwi⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw1
  have hsi_sq : M.simple i * M.simple i = 1 := by
    simpa [CoxeterMatrix.toCoxeterSystem_simple] using M.toCoxeterSystem.simple_mul_simple_self i
  have hnot : ¬ M.toCoxeterSystem.IsRightDescent (w * M.simple i) i := by
    rw [CoxeterSystem.not_isRightDescent_iff]
    have hmul : (w * M.simple i) * M.toCoxeterSystem.simple i = w := by
      rw [CoxeterMatrix.toCoxeterSystem_simple, mul_assoc, hsi_sq, mul_one]
    have hd := M.toCoxeterSystem.isRightDescent_iff.mp hwi
    have hlen : M.toCoxeterSystem.length (w * M.simple i) + 1 = M.toCoxeterSystem.length w := by
      simpa [CoxeterMatrix.toCoxeterSystem_simple] using hd
    rw [hmul]
    omega
  have hpos := titsRep_nonneg_of_not_isRightDescent M (w * M.simple i) i hnot i
  rw [map_mul, hw, one_mul, titsRep_simple, reflMat_mulVec_single_self] at hpos
  simp at hpos
  linarith

private lemma coxeter_residuallyFinite : Group.ResiduallyFinite M.Group := by
  let S : Set ℝ := Set.range fun p : B × B × B => reflMat M p.1 p.2.1 p.2.2
  have hS : S.Finite := Set.finite_range _
  let A := Algebra.adjoin ℤ S
  let fMat : Matrix B B A →+* Matrix B B ℝ := A.val.toRingHom.mapMatrix
  let reflA (i : B) : Matrix B B A :=
    Matrix.of fun r c => ⟨reflMat M i r c, Algebra.subset_adjoin ⟨(i, r, c), rfl⟩⟩
  have hmapA (i : B) : fMat (reflA i) = reflMat M i := by
    ext r c
    rfl
  have hmap_inj : Function.Injective fMat := by
    intro P Q hPQ
    ext r c
    exact congrFun (congrFun hPQ r) c
  have hreflA_sq (i : B) : reflA i * reflA i = 1 := by
    apply hmap_inj
    rw [map_mul, map_one, hmapA, reflMat_mul_self]
  let reflUnitA (i : B) : (Matrix B B A)ˣ :=
    ⟨reflA i, reflA i, hreflA_sq i, hreflA_sq i⟩
  let ρA : M.Group →* (Matrix B B A)ˣ :=
    M.toCoxeterSystem.lift
      ⟨reflUnitA, fun i j => by
        apply Units.ext
        apply hmap_inj
        simpa [reflUnitA, hmapA] using reflMat_coxeter_rel M i j⟩
  have hcomp : (Units.map fMat.toMonoidHom).comp ρA = titsRep M := by
    apply PresentedGroup.ext
    intro i
    change Units.map fMat.toMonoidHom (ρA (M.simple i)) = titsRep M (M.simple i)
    apply Units.ext
    have h1 : ρA (M.simple i) = reflUnitA i := by
      rw [← CoxeterMatrix.toCoxeterSystem_simple]
      exact M.toCoxeterSystem.lift_apply_simple _ i
    rw [Units.coe_map, h1, titsRep_simple]
    exact hmapA i
  have hρA_inj : Function.Injective ρA := by
    intro x y hxy
    apply titsRep_injective M
    rw [← hcomp]
    exact congrArg (Units.map fMat.toMonoidHom) hxy
  exact residuallyFinite_of_matrix_hom hS ρA hρA_inj

end Tits

end OMA.Proof_mo_121539_R1_H3

theorem OMA.solution : OMA.R_mo_121539_R1.H3 := by
  intro B _ M
  classical
  let _ : Fintype B := Fintype.ofFinite B
  exact OMA.Proof_mo_121539_R1_H3.coxeter_residuallyFinite M
