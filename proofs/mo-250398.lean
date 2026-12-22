import OMAStatements.S_mo_250398
import Mathlib


open Polynomial

namespace OMA.Aux250398

def a (j : ℕ) : ℕ := (j + 2).factorial

lemma a_succ (j : ℕ) : a (j + 1) = (j + 3) * a j := by
  simp [a, Nat.factorial_succ]

lemma le_a (j : ℕ) : j + 2 ≤ a j := Nat.self_le_factorial _

lemma a_pos (j : ℕ) : 0 < a j := Nat.factorial_pos _

lemma a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [a_succ]
  have := a_pos j
  nlinarith

noncomputable def fN (N : ℕ) : Polynomial ℚ := ∑ j ∈ Finset.range N, (X : Polynomial ℚ) ^ (a j)

lemma fN_succ (N : ℕ) : fN (N + 1) = fN N + X ^ (a N) := by
  simp [fN, Finset.sum_range_succ]

lemma coeff_fN_stable (n K M : ℕ) (hKM : K ≤ M) (h : ∀ j, K ≤ j → j < M → a j ≠ n) :
    (fN M).coeff n = (fN K).coeff n := by
  induction M, hKM using Nat.le_induction with
  | base => rfl
  | succ M hKM ih =>
    rw [fN_succ, coeff_add, coeff_X_pow, ih (fun j h1 h2 => h j h1 (by omega))]
    have := h M hKM (by omega)
    simp [Ne.symm this]

noncomputable def f : PowerSeries ℚ := PowerSeries.mk (fun n => (fN (n + 1)).coeff n)

lemma coeff_f_eq (n N : ℕ) (hn : n < a N) :
    PowerSeries.coeff n f = (fN N).coeff n := by
  simp only [f, PowerSeries.coeff_mk]
  rcases le_or_gt N (n + 1) with h | h
  · rw [coeff_fN_stable n N (n + 1) h]
    intro j hj _ hjn
    have := a_strictMono.monotone hj
    omega
  · symm
    rw [coeff_fN_stable n (n + 1) N h.le]
    intro j hj _ hjn
    have := le_a j
    omega

lemma X_pow_dvd_f_sub (N : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ^ (a N) ∣ f - (fN N : PowerSeries ℚ) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_f_eq m N hm, Polynomial.coeff_coe, sub_self]

lemma natDegree_fN_le (N : ℕ) : (fN (N + 1)).natDegree ≤ a N := by
  unfold fN
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [natDegree_X_pow]
  exact a_strictMono.monotone (by simp at hj; omega)

lemma coeff_fN_aN (N : ℕ) : (fN (N + 1)).coeff (a N) = 1 := by
  rw [fN_succ, coeff_add, coeff_X_pow_self]
  rw [coeff_fN_stable (a N) 0 N (Nat.zero_le _)]
  · simp [fN]
  · intro j _ hj
    exact (a_strictMono hj).ne

lemma fN_injective : Function.Injective (fun N => fN (N + 1)) := by
  intro M N hMN
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := coeff_fN_aN N
    have h2 : (fN (M + 1)).coeff (a N) = 0 := by
      rw [coeff_fN_stable (a N) 0 (M + 1) (Nat.zero_le _)]
      · simp [fN]
      · intro j _ hj
        exact (a_strictMono (by omega : j < N)).ne
    simp only at hMN
    rw [hMN] at h2
    rw [h2] at h1
    exact zero_ne_one h1
  · have h1 := coeff_fN_aN M
    have h2 : (fN (N + 1)).coeff (a M) = 0 := by
      rw [coeff_fN_stable (a M) 0 (N + 1) (Nat.zero_le _)]
      · simp [fN]
      · intro j _ hj
        exact (a_strictMono (by omega : j < M)).ne
    simp only at hMN
    rw [← hMN] at h2
    rw [h2] at h1
    exact zero_ne_one h1


noncomputable def ψ0 : (Polynomial (Polynomial ℚ)) →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.ringHom) f

lemma natDegree_eval_le (g : (Polynomial (Polynomial ℚ))) (y : Polynomial ℚ) (e : ℕ)
    (he : ∀ i, (g.coeff i).natDegree ≤ e) :
    (g.eval y).natDegree ≤ e + g.natDegree * y.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ g.natDegree := by simp at hi; omega
  calc (g.coeff i * y ^ i).natDegree ≤ (g.coeff i).natDegree + (y ^ i).natDegree :=
        natDegree_mul_le
    _ ≤ e + i * y.natDegree := by
        gcongr
        · exact he i
        · exact natDegree_pow_le
    _ ≤ e + g.natDegree * y.natDegree := by gcongr

lemma ψ0_injective : Function.Injective ψ0 := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg0
  set e := g.support.sup (fun i => (g.coeff i).natDegree) with he_def
  have he : ∀ i, (g.coeff i).natDegree ≤ e := by
    intro i
    by_cases hi : i ∈ g.support
    · exact Finset.le_sup (f := fun i => (g.coeff i).natDegree) hi
    · rw [Polynomial.notMem_support_iff.mp hi]; simp
  set d := g.natDegree
  have key : ∀ N, d + e ≤ N → g.IsRoot (fN (N + 1)) := by
    intro N hN
    set h := g.eval (fN (N + 1)) with hh
    -- image of h in power series is divisible by X^(a (N+1))
    have hcoe : ((h : Polynomial ℚ) : PowerSeries ℚ) =
        (g.map Polynomial.coeToPowerSeries.ringHom).eval ((fN (N + 1) : PowerSeries ℚ)) := by
      rw [hh, Polynomial.eval_map, ← Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
      rfl
    have hψ : ψ0 g = (g.map Polynomial.coeToPowerSeries.ringHom).eval f := by
      simp [ψ0, Polynomial.eval_map]
    have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ (a (N + 1)) ∣ (h : PowerSeries ℚ) := by
      have h1 := Polynomial.sub_dvd_eval_sub f (fN (N + 1) : PowerSeries ℚ)
        (g.map Polynomial.coeToPowerSeries.ringHom)
      rw [← hψ, hg, ← hcoe, zero_sub] at h1
      exact (dvd_neg.mp ((X_pow_dvd_f_sub (N + 1)).trans h1))
    rw [PowerSeries.X_pow_dvd_iff] at hdvd
    have hdeg : h.natDegree < a (N + 1) := by
      have h1 := natDegree_eval_le g (fN (N + 1)) e he
      have h2 := natDegree_fN_le N
      have h3 : g.natDegree * (fN (N + 1)).natDegree ≤ d * a N := Nat.mul_le_mul_left _ h2
      rw [a_succ]
      have h4 := a_pos N
      nlinarith
    have : h = 0 := by
      ext n
      rcases lt_or_ge n (a (N + 1)) with hn | hn
      · have := hdvd n hn
        rwa [Polynomial.coeff_coe] at this
      · simp only [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact this
  apply hg0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun N => fN (N + d + e + 1))
  · intro M N hMN
    have := fN_injective hMN
    omega
  · intro N
    have := key (N + d + e) (by omega)
    exact this


noncomputable def ev00 : (Polynomial (Polynomial ℚ)) →+* ℚ :=
  (Polynomial.evalRingHom (0 : ℚ)).comp (Polynomial.evalRingHom (0 : Polynomial ℚ))

lemma ev00_surj : Function.Surjective ev00 := by
  intro c
  refine ⟨Polynomial.C (Polynomial.C c), ?_⟩
  simp [ev00]

noncomputable def P : Ideal (Polynomial (Polynomial ℚ)) := RingHom.ker ev00

instance P_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ev00 ev00_surj

instance P_prime : P.IsPrime := P_max.isPrime

def R : Type := Localization.AtPrime P

noncomputable instance instCommRingR : CommRing R :=
  inferInstanceAs (CommRing (Localization.AtPrime P))

noncomputable instance instAlgSR : Algebra (Polynomial (Polynomial ℚ)) R :=
  inferInstanceAs (Algebra (Polynomial (Polynomial ℚ)) (Localization.AtPrime P))

instance instLocR : IsLocalization.AtPrime R P :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime P) P)

instance instLocalR : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P

instance instDomR : IsDomain R := inferInstanceAs (IsDomain (Localization.AtPrime P))

instance instNoethR : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Localization.AtPrime P))

instance instRegR : IsRegularLocalRing R :=
  inferInstanceAs (IsRegularLocalRing (Localization.AtPrime P))

noncomputable def p0 : Ideal (Polynomial ℚ) := RingHom.ker (Polynomial.evalRingHom (0 : ℚ))

instance p0_max : p0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩)

lemma under_P : P.under (Polynomial ℚ) = p0 := by
  ext q
  simp [P, p0, ev00, Ideal.under]

instance : P.LiesOver p0 := ⟨under_P.symm⟩

lemma height_p0 : p0.height = 1 :=
  IsPrincipalIdealRing.height_eq_one_of_isMaximal p0 (Polynomial.not_isField ℚ)

lemma height_P : P.height = 2 := by
  rw [Polynomial.height_eq_height_add_one p0 P, height_p0]
  rfl

lemma dimR : ringKrullDim R = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R, height_P]
  rfl

lemma constantCoeff_ψ0 (g : (Polynomial (Polynomial ℚ))) : PowerSeries.constantCoeff (ψ0 g) = ev00 g := by
  have : (PowerSeries.constantCoeff (R := ℚ)).comp ψ0 = ev00 := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ψ0, ev00, Polynomial.coeff_zero_eq_eval_zero]
    · simp [ψ0, ev00, f, fN, a]
  exact congrArg (fun φ : (Polynomial (Polynomial ℚ)) →+* ℚ => φ g) this

lemma isUnit_ψ0 (s : P.primeCompl) : IsUnit (ψ0 s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ψ0]
  have hs := s.2
  simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, P, RingHom.mem_ker] at hs
  exact isUnit_iff_ne_zero.mpr hs

noncomputable def ψR : R →+* PowerSeries ℚ :=
  IsLocalization.lift (M := P.primeCompl) (S := R) isUnit_ψ0

lemma ψR_algebraMap (g : (Polynomial (Polynomial ℚ))) : ψR (algebraMap (Polynomial (Polynomial ℚ)) R g) = ψ0 g :=
  IsLocalization.lift_eq _ _

lemma ψR_injective : Function.Injective ψR := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
  have h1 := IsLocalization.mk'_spec R x s
  have h2 : ψR (IsLocalization.mk' R x s) * ψR (algebraMap (Polynomial (Polynomial ℚ)) R s) = ψR (algebraMap (Polynomial (Polynomial ℚ)) R x) := by
    rw [← map_mul, h1]
  rw [hr, zero_mul, ψR_algebraMap] at h2
  have hx : x = 0 := ψ0_injective (by rw [← h2, map_zero])
  simp [hx]

abbrev F := FractionRing (Polynomial (Polynomial ℚ))

noncomputable instance instAlgRF : Algebra R F :=
  inferInstanceAs (Algebra (Localization.AtPrime P) F)

instance instFracRF : IsFractionRing R F :=
  inferInstanceAs (IsFractionRing (Localization.AtPrime P) F)

noncomputable def ψF : F →+* LaurentSeries ℚ :=
  IsFractionRing.lift (A := R) (K := F) (L := LaurentSeries ℚ)
    (g := (HahnSeries.ofPowerSeries ℤ ℚ).comp ψR)
    ((HahnSeries.ofPowerSeries_injective).comp ψR_injective)

lemma ψF_algebraMap (r : R) : ψF (algebraMap R F r) = HahnSeries.ofPowerSeries ℤ ℚ (ψR r) :=
  IsFractionRing.lift_algebraMap (A := R) (K := F) (L := LaurentSeries ℚ) _ _

noncomputable def vF : Valuation F (WithZero (Multiplicative ℤ)) := (Valued.v : Valuation (LaurentSeries ℚ) (WithZero (Multiplicative ℤ))).comap ψF

noncomputable def Aval : ValuationSubring F := vF.valuationSubring

abbrev A := ↥Aval

lemma mem_A_iff (z : F) : z ∈ Aval ↔ ∃ G : PowerSeries ℚ, HahnSeries.ofPowerSeries ℤ ℚ G = ψF z := by
  rw [Aval, Valuation.mem_valuationSubring_iff, vF, Valuation.comap_apply,
    LaurentSeries.val_le_one_iff_eq_coe]


lemma ofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℚ) :=
  HahnSeries.ofPowerSeries_injective

lemma exists_G (z : A) : ∃ G : PowerSeries ℚ, HahnSeries.ofPowerSeries ℤ ℚ G = ψF z :=
  (mem_A_iff z).1 z.2

noncomputable def ρfun (z : A) : PowerSeries ℚ := Classical.choose (exists_G z)

lemma ρfun_spec (z : A) : HahnSeries.ofPowerSeries ℤ ℚ (ρfun z) = ψF z :=
  Classical.choose_spec (exists_G z)

noncomputable def ρ : A →+* PowerSeries ℚ where
  toFun := ρfun
  map_one' := ofPS_inj (by rw [ρfun_spec, map_one]; simp)
  map_mul' x y := ofPS_inj (by rw [map_mul, ρfun_spec, ρfun_spec, ρfun_spec]; simp)
  map_zero' := ofPS_inj (by rw [ρfun_spec, map_zero]; simp)
  map_add' x y := ofPS_inj (by rw [map_add, ρfun_spec, ρfun_spec, ρfun_spec]; simp)

lemma ρ_spec (z : A) : HahnSeries.ofPowerSeries ℤ ℚ (ρ z) = ψF z := ρfun_spec z

lemma ρ_injective : Function.Injective ρ := by
  intro x y h
  apply Subtype.ext
  apply ψF.injective
  rw [← ρ_spec, ← ρ_spec, h]

lemma isUnit_of_ρ (z : A) (h : IsUnit (ρ z)) : IsUnit z := by
  obtain ⟨u, hu⟩ := h
  have h1 : HahnSeries.ofPowerSeries ℤ ℚ (u : PowerSeries ℚ) *
      HahnSeries.ofPowerSeries ℤ ℚ (↑u⁻¹ : PowerSeries ℚ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hz : (z : F) ≠ 0 := by
    intro h0
    have : ρ z = 0 := ofPS_inj (by rw [ρ_spec, h0, map_zero, map_zero])
    rw [← hu] at this
    exact u.ne_zero this
  have hmem : (z : F)⁻¹ ∈ Aval := by
    rw [mem_A_iff]
    refine ⟨(↑u⁻¹ : PowerSeries ℚ), ?_⟩
    rw [map_inv₀ ψF, ← ρ_spec, ← hu]
    exact eq_inv_of_mul_eq_one_right h1
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (by simp [hz])⟩

lemma algebraMap_mem (r : R) : algebraMap R F r ∈ Aval := by
  rw [mem_A_iff]
  exact ⟨ψR r, (ψF_algebraMap r).symm⟩

noncomputable def toA : R →+* A := (algebraMap R F).codRestrict Aval algebraMap_mem

noncomputable instance algRA : Algebra R A := toA.toAlgebra

instance towerRAF : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma ρ_algebraMap (r : R) : ρ (algebraMap R A r) = ψR r :=
  ofPS_inj (by rw [ρ_spec]; exact ψF_algebraMap r)

instance localRA : IsLocalHom (algebraMap R A) := by
  constructor
  intro r hr
  have h1 : IsUnit (ψR r) := by rw [← ρ_algebraMap]; exact hr.map ρ
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
  have h2 := IsLocalization.mk'_spec R x s
  have hx : IsUnit (ψ0 x) := by
    rw [← ψR_algebraMap, ← h2, map_mul]
    exact h1.mul (by rw [ψR_algebraMap]; exact isUnit_ψ0 s)
  have hxP : x ∈ P.primeCompl := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ψ0] at hx
    intro hxP
    have hxP' : ev00 x = 0 := hxP
    rw [hxP'] at hx
    exact not_isUnit_zero hx
  have h3 : IsUnit (algebraMap (Polynomial (Polynomial ℚ)) R x) :=
    IsLocalization.map_units R (⟨x, hxP⟩ : P.primeCompl)
  rw [← h2] at h3
  exact isUnit_of_mul_isUnit_left h3

noncomputable def ϖ : A := algebraMap R A (algebraMap (Polynomial (Polynomial ℚ)) R
  (Polynomial.C Polynomial.X))

lemma ρ_ϖ : ρ ϖ = PowerSeries.X := by
  rw [ϖ, ρ_algebraMap, ψR_algebraMap]
  simp [ψ0]

lemma ϖ_ne_zero : (ϖ : F) ≠ 0 := by
  intro h
  have : ρ ϖ = 0 := ofPS_inj (by rw [ρ_spec, h, map_zero, map_zero])
  rw [ρ_ϖ] at this
  exact PowerSeries.X_ne_zero this

lemma ofPS_X_ne_zero : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero (ofPS_inj (by rw [h, map_zero]))

lemma factor (z : A) (n : ℕ) (G : PowerSeries ℚ) (h : ρ z = PowerSeries.X ^ n * G) :
    ∃ w : A, z = ϖ ^ n * w ∧ ρ w = G := by
  have hmem : (z : F) / (ϖ : F) ^ n ∈ Aval := by
    rw [mem_A_iff]
    refine ⟨G, ?_⟩
    rw [map_div₀, map_pow, ← ρ_spec, ← ρ_spec, h, ρ_ϖ, map_mul, map_pow]
    have := ofPS_X_ne_zero
    field_simp
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_, ?_⟩
  · have := ϖ_ne_zero
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    field_simp
  · apply ofPS_inj
    rw [ρ_spec]
    show ψF ((z : F) / (ϖ : F) ^ n) = _
    rw [map_div₀, map_pow, ← ρ_spec, ← ρ_spec, h, ρ_ϖ, map_mul, map_pow]
    have := ofPS_X_ne_zero
    field_simp

lemma ϖ_not_unit : ¬ IsUnit ϖ := by
  intro h
  have := h.map ρ
  rw [ρ_ϖ] at this
  exact PowerSeries.X_irreducible.not_isUnit this

lemma ϖ_irreducible : Irreducible ϖ := by
  refine ⟨ϖ_not_unit, ?_⟩
  intro x y hxy
  have h1 : PowerSeries.X = ρ x * ρ y := by rw [← ρ_ϖ, hxy, map_mul]
  rcases PowerSeries.X_irreducible.isUnit_or_isUnit h1 with h | h
  · exact Or.inl (isUnit_of_ρ x h)
  · exact Or.inr (isUnit_of_ρ y h)

lemma hasFact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization A := by
  refine ⟨ϖ, ϖ_irreducible, ?_⟩
  intro x hx
  have hρx : ρ x ≠ 0 := by
    intro h0
    exact hx (ρ_injective (by rw [h0, map_zero]))
  obtain ⟨w, hw, hρw⟩ := factor x (ρ x).order.toNat (PowerSeries.divXPowOrder (ρ x))
    (PowerSeries.X_pow_order_mul_divXPowOrder).symm
  have hwu : IsUnit w := isUnit_of_ρ w (by rw [hρw]; exact PowerSeries.isUnit_divided_by_X_pow_order hρx)
  refine ⟨(ρ x).order.toNat, hwu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact hw.symm

instance dvrA : IsDiscreteValuationRing A :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hasFact

lemma mem_maxpow (z : A) (n : ℕ) (h : (PowerSeries.X : PowerSeries ℚ) ^ n ∣ ρ z) :
    z ∈ (IsLocalRing.maximalIdeal A) ^ n := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨w, hw, -⟩ := factor z n G hG
  rw [hw]
  apply Ideal.mul_mem_right
  apply Ideal.pow_mem_pow
  exact (IsLocalRing.mem_maximalIdeal ϖ).2 ϖ_not_unit


open IsLocalRing in
lemma le_comap_max : maximalIdeal R ≤ (maximalIdeal A).comap (algebraMap R A) :=
  fun x hx => map_nonunit (algebraMap R A) x hx

open IsLocalRing in
lemma hle (n : ℕ) : maximalIdeal R ^ n ≤ ((maximalIdeal A) ^ n).comap (algebraMap R A) :=
  (Ideal.pow_right_mono le_comap_max n).trans (Ideal.le_comap_pow _ n)

open IsLocalRing in
noncomputable def fmap (n : ℕ) :
    AdicCompletion (R := R) (maximalIdeal R) R →+* A ⧸ (maximalIdeal A) ^ n :=
  (Ideal.quotientMap ((maximalIdeal A) ^ n) (algebraMap R A) (hle n)).comp
    (AdicCompletion.evalₐ (R := R) (maximalIdeal R) n).toRingHom

open IsLocalRing in
lemma fmap_mk (n : ℕ) (x : AdicCompletion (R := R) (maximalIdeal R) R) (r : R)
    (h : AdicCompletion.evalₐ (R := R) (maximalIdeal R) n x = Ideal.Quotient.mk _ r) :
    fmap n x = Ideal.Quotient.mk _ (algebraMap R A r) := by
  simp only [fmap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [h, Ideal.quotientMap_mk]

open IsLocalRing in
lemma fmap_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hmn).comp (fmap n) = fmap m := by
  ext x
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (R := R) (maximalIdeal R) R x
  rw [RingHom.comp_apply, fmap_mk n _ (c n) (AdicCompletion.evalₐ_mk _ _ _),
    fmap_mk m _ (c m) (AdicCompletion.evalₐ_mk _ _ _)]
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  apply hle m
  have hc := c.property hmn
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hc
  rw [← neg_sub, Ideal.neg_mem_iff]
  exact hc

open IsLocalRing in
noncomputable def φ : AdicCompletion (R := R) (maximalIdeal R) R →+* AdicCompletion (R := A) (maximalIdeal A) A :=
  AdicCompletion.liftRingHom (S := A) (maximalIdeal A) fmap (fun hmn => fmap_compat hmn)

open IsLocalRing in
lemma φ_compat (n : ℕ) (x : AdicCompletion (R := R) (maximalIdeal R) R) (r : R)
    (h : AdicCompletion.evalₐ (R := R) (maximalIdeal R) n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ (R := A) (maximalIdeal A) n (φ x) = Ideal.Quotient.mk _ (algebraMap R A r) := by
  rw [φ, AdicCompletion.evalₐ_liftRingHom]
  exact fmap_mk n x r h

noncomputable def cseq (n : ℕ) : R :=
  algebraMap (Polynomial (Polynomial ℚ)) R (Polynomial.X - Polynomial.C (fN n))

lemma x_mem_max : algebraMap (Polynomial (Polynomial ℚ)) R (Polynomial.C Polynomial.X) ∈
    IsLocalRing.maximalIdeal R := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R]
  apply Ideal.mem_map_of_mem
  show ev00 (Polynomial.C Polynomial.X) = 0
  simp [ev00]

lemma cseq_sub (n : ℕ) : cseq n - cseq (n + 1) =
    (algebraMap (Polynomial (Polynomial ℚ)) R (Polynomial.C Polynomial.X)) ^ (a n) := by
  simp only [cseq, fN_succ]
  rw [← map_sub, ← map_pow]
  congr 1
  simp only [map_add, map_pow]
  ring

lemma cseq_mem (n : ℕ) : cseq n - cseq (n + 1) ∈ (IsLocalRing.maximalIdeal R) ^ n := by
  rw [cseq_sub]
  exact Ideal.pow_le_pow_right (by have := le_a n; omega) (Ideal.pow_mem_pow x_mem_max _)

noncomputable def zR : AdicCompletion (R := R) (IsLocalRing.maximalIdeal R) R :=
  AdicCompletion.mk (R := R) _ _ (AdicCompletion.AdicCauchySequence.mk (R := R) _ _ cseq (fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact cseq_mem n))

lemma evalₐ_zR (n : ℕ) : AdicCompletion.evalₐ (R := R) (IsLocalRing.maximalIdeal R) n zR =
    Ideal.Quotient.mk _ (cseq n) := by
  rw [zR, AdicCompletion.evalₐ_mk]
  rfl

lemma φ_zR : φ zR = 0 := by
  apply AdicCompletion.ext_evalₐ (R := A)
  intro n
  rw [map_zero, φ_compat n zR (cseq n) (evalₐ_zR n), Ideal.Quotient.eq_zero_iff_mem]
  apply mem_maxpow
  rw [ρ_algebraMap, cseq, ψR_algebraMap]
  have h1 : ψ0 (Polynomial.X - Polynomial.C (fN n)) = f - (fN n : PowerSeries ℚ) := by
    simp [ψ0]
  rw [h1]
  exact (pow_dvd_pow _ (by have := le_a n; omega)).trans (X_pow_dvd_f_sub n)

noncomputable def δ0 : Polynomial (Polynomial ℚ) →+* DualNumber ℚ :=
  Polynomial.eval₂RingHom ((algebraMap ℚ (DualNumber ℚ)).comp (Polynomial.evalRingHom 0))
    DualNumber.eps

lemma fst_δ0 (g : Polynomial (Polynomial ℚ)) : (δ0 g).fst = ev00 g := by
  have : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp δ0 = ev00 := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [δ0, ev00]
    · simp [δ0, ev00]
  exact congrArg (fun φ : Polynomial (Polynomial ℚ) →+* ℚ => φ g) this

lemma isUnit_δ0 (s : P.primeCompl) : IsUnit (δ0 s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_δ0]
  have hs : ev00 s ≠ 0 := s.2
  exact isUnit_iff_ne_zero.mpr hs

noncomputable def δ : R →+* DualNumber ℚ :=
  IsLocalization.lift (M := P.primeCompl) (S := R) isUnit_δ0

lemma fst_δ_of_mem (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) : (δ r).fst = 0 := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R] at hr
  have : Ideal.map (algebraMap (Polynomial (Polynomial ℚ)) R) P ≤
      RingHom.ker ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp δ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    have hg' : ev00 g = 0 := hg
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
    rw [δ, IsLocalization.lift_eq]
    simpa [fst_δ0] using hg'
  exact this hr

lemma cseq2_not_mem : cseq 2 ∉ (IsLocalRing.maximalIdeal R) ^ 2 := by
  intro h
  have hker : (IsLocalRing.maximalIdeal R) ^ 2 ≤ RingHom.ker δ := by
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro r hr s hs
    rw [RingHom.mem_ker, map_mul]
    have h1 := fst_δ_of_mem r hr
    have h2 := fst_δ_of_mem s hs
    ext
    · simp [h1]
    · simp [h1, h2]
  have h2 := hker h
  rw [RingHom.mem_ker, cseq, δ, IsLocalization.lift_eq] at h2
  have h3 : (δ0 (Polynomial.X - Polynomial.C (fN 2))).snd = 1 := by
    simp [δ0, fN, a, Finset.sum_range_succ, Polynomial.eval₂_pow]
  rw [h2] at h3
  simp at h3

lemma zR_ne_zero : zR ≠ 0 := by
  intro h
  have := congrArg (AdicCompletion.evalₐ (R := R) (IsLocalRing.maximalIdeal R) 2) h
  rw [evalₐ_zR, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
  exact cseq2_not_mem this

end OMA.Aux250398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250398.main) := by
  intro h
  have hinj := h OMA.Aux250398.R OMA.Aux250398.A OMA.Aux250398.F OMA.Aux250398.dimR
    OMA.Aux250398.φ OMA.Aux250398.φ_compat
  exact OMA.Aux250398.zR_ne_zero (hinj (by rw [OMA.Aux250398.φ_zR, map_zero]))
