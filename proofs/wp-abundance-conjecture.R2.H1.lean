import OMAReductions.R_wp_abundance_conjecture_R2

/-
# Algebraic Hartogs's Lemma on Normal Locally Noetherian Integral Schemes (`wp-abundance-conjecture.R2.H1`)

Proves `OMA.R_wp_abundance_conjecture_R2.H1`: on a normal locally Noetherian integral scheme `X`,
a nonzero rational function `r : X.functionField` with `0 ≤ Scheme.ord r y` at every codimension-1
point `y ∈ U` extends to a regular section `a : Γ(X, U)`, and `germ U x hx a` is a unit whenever
`Scheme.ord r y = 0` for all codimension-1 points `y ∈ U` specializing to `x`.

## Proof Outline
1. **DVR stalk criterion (`mem_stalk_of_ord_nonneg`):** At any point `y` with `coheight y = 1`,
   `X.presheaf.stalk y` is a Noetherian integrally closed local domain of Krull dimension `1`,
   hence a DVR (`IsDiscreteValuationRing.TFAE`). Thus `0 ≤ Scheme.ord r y` implies `r` lies
   in the image of `X.presheaf.stalk y` in `X.functionField`.
2. **Algebraic Hartogs's lemma (`mem_of_mem_loc_krullDim_one`):** For any Noetherian domain `A`
   with fraction field `K` whose localizations at all primes are integrally closed, if `r : K`
   lies in `A_P` for every prime `P` with `ringKrullDim A_P = 1`, then `r ∈ A`. Otherwise,
   a maximal colon ideal `P = (I : b)` of the denominator ideal `I` is a nonzero prime; by the
   determinant trick (`isIntegral_of_smul_mem_submodule`) and integral closedness of `A_P`,
   `P A_P` must be principal, so `IsDiscreteValuationRing.TFAE` yields `ringKrullDim A_P = 1`,
   contradiction.
3. **Affine regularity and gluing:** Applying (2) to every affine open `V ⊆ U` yields regular
   sections `a_V : Γ(X, V)` mapping to `r`, which agree on overlaps by injectivity of
   `germToFunctionField` and glue via `X.sheaf.existsUnique_gluing'` to `a : Γ(X, U)`.
4. **Unit detection at `x ∈ U`:** Applying (2) to `r⁻¹` over the local ring `X.presheaf.stalk x`
   (whose height-1 primes correspond to codimension-1 points `y ∈ V ⊆ U` with `y ⤳ x`) yields
   `b : X.presheaf.stalk x` mapping to `r⁻¹`, proving `IsUnit (X.presheaf.germ U x hx a)`.
-/

namespace OMA.Proof_wp_abundance_conjecture_R2_H1

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Opposite
open scoped AlgebraicGeometry

section CommAlg

private lemma isIntegrallyClosed_of_ringEquiv {S T K : Type*}
    [CommRing S] [CommRing T] [Field K]
    [IsDomain S] [IsDomain T]
    [Algebra T K] [IsFractionRing T K]
    (e : S ≃+* T) [IsIntegrallyClosed T] : IsIntegrallyClosed S := by
  let : Algebra S K := ((algebraMap T K).comp e.toRingHom).toAlgebra
  have hfrac : IsFractionRing S K := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
      have hne : e s ≠ 0 := (map_ne_zero_iff e (e.injective)).mpr hs0
      exact IsLocalization.map_units K (⟨e s, mem_nonZeroDivisors_of_ne_zero hne⟩ : nonZeroDivisors T)
    · intro z
      obtain ⟨⟨t, u⟩, htu⟩ := IsLocalization.surj (nonZeroDivisors T) z
      have hu0 : (u : T) ≠ 0 := nonZeroDivisors.ne_zero u.2
      have hne : e.symm u ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hu0
      refine ⟨⟨e.symm t, ⟨e.symm u, mem_nonZeroDivisors_of_ne_zero hne⟩⟩, ?_⟩
      simpa [RingHom.algebraMap_toAlgebra] using htu
    · intro a b hab
      have hab' : algebraMap T K (e a) = algebraMap T K (e b) := hab
      have heq : a = b := e.injective (IsFractionRing.injective T K hab')
      exact ⟨1, by simp [heq]⟩
  rw [isIntegrallyClosed_iff K]
  intro x hx
  have hxT : IsIntegral T x := by
    obtain ⟨p, hpMonic, hpEval⟩ := hx
    refine ⟨p.map e.toRingHom, hpMonic.map e.toRingHom, ?_⟩
    rw [← hpEval, Polynomial.eval₂_map]
    rfl
  obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed T› hxT
  exact ⟨e.symm t, by simpa [RingHom.algebraMap_toAlgebra] using ht⟩

private lemma mem_of_mem_loc_krullDim_one {A K : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (hIC : ∀ (P : Ideal A) [P.IsPrime], IsIntegrallyClosed (Localization.AtPrime P))
    {r : K}
    (hord : ∀ (P : Ideal A) [P.IsPrime], ringKrullDim (Localization.AtPrime P) = 1 →
      ∃ (c s : A), s ∉ P ∧ algebraMap A K s * r = algebraMap A K c) :
    ∃ a : A, algebraMap A K a = r := by
  by_contra hnotmem
  -- Denominator ideal I = {a : A | algebraMap A K a * r ∈ range (algebraMap A K)}
  let I : Ideal A :=
    { carrier := {a : A | ∃ c : A, algebraMap A K a * r = algebraMap A K c}
      add_mem' := by
        rintro a₁ a₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro s a ⟨c, h⟩
        refine ⟨s * c, ?_⟩
        change algebraMap A K (s * a) * r = algebraMap A K (s * c)
        rw [map_mul, mul_assoc, h, ← map_mul] }
  have h1_notMem : (1 : A) ∉ I := by
    rintro ⟨c, hc⟩
    rw [map_one, one_mul] at hc
    exact hnotmem ⟨c, hc.symm⟩
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨num, den, hden, hr⟩ := IsFractionRing.div_surjective (A := A) r
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hden_mem : den ∈ I := by
      refine ⟨num, ?_⟩
      rw [← hr]
      have hne : algebraMap A K den ≠ 0 :=
        (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hden_ne
      exact mul_div_cancel₀ _ hne
    intro hbot
    rw [hbot] at hden_mem
    exact hden_ne hden_mem
  -- Take a maximal colon ideal P = I.colon (Ideal.span {b}) with b ∉ I
  let S : Set (Ideal A) := {J : Ideal A | ∃ b : A, b ∉ I ∧ J = I.colon (Ideal.span {b})}
  have hS_ne : S.Nonempty := ⟨_, 1, h1_notMem, rfl⟩
  obtain ⟨P, ⟨b, hb_notMem, rfl⟩, hP_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing A›) S hS_ne
  set P : Ideal A := I.colon (Ideal.span {b})
  have hmemColon : ∀ (x a : A), a ∈ I.colon (Ideal.span {x}) ↔ a * x ∈ I := by
    intro x a
    rw [Submodule.mem_colon]
    constructor
    · intro h
      simpa [smul_eq_mul] using h x (Ideal.subset_span (Set.mem_singleton x))
    · intro h p hp
      obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton.mp hp
      have heq : a • (x * r') = r' * (a * x) := by simp [smul_eq_mul]; ring
      rw [heq]
      exact I.mul_mem_left r' h
  have hmemP : ∀ a : A, a ∈ P ↔ a * b ∈ I := hmemColon b
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    have h1P : (1 : A) ∈ P := htop ▸ Submodule.mem_top
    rw [hmemP, one_mul] at h1P
    exact hb_notMem h1P
  have hI_le_P : I ≤ P := by
    intro a ha
    rw [hmemP]
    exact I.mul_mem_right b ha
  have hP_ne_bot : P ≠ ⊥ := fun hbot => hI_ne_bot (le_bot_iff.mp (hbot ▸ hI_le_P))
  have hP_prime : P.IsPrime := by
    refine ⟨hP_ne_top, ?_⟩
    intro u v huv
    by_cases hv : v ∈ P
    · exact Or.inr hv
    · left
      have hvb_notMem : v * b ∉ I := by
        intro hmem
        exact hv ((hmemP v).mpr hmem)
      let Q : Ideal A := I.colon (Ideal.span {v * b})
      have hQ_mem : Q ∈ S := ⟨v * b, hvb_notMem, rfl⟩
      have hP_le_Q : P ≤ Q := by
        intro a ha
        rw [hmemColon (v * b)]
        have hab : a * b ∈ I := (hmemP a).mp ha
        have heq : a * (v * b) = v * (a * b) := by ring
        rw [heq]
        exact I.mul_mem_left v hab
      have hPQ : P = Q := hP_le_Q.eq_or_lt.resolve_right (hP_max Q hQ_mem)
      rw [hPQ, hmemColon (v * b)]
      have heq : u * (v * b) = (u * v) * b := by ring
      rw [heq]
      exact (hmemP (u * v)).mp huv
  -- Localize at P
  let RP := Localization.AtPrime P
  have : IsDomain RP := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing RP := IsLocalization.isNoetherianRing P.primeCompl RP inferInstance
  have : IsIntegrallyClosed RP := hIC P
  let : Algebra RP K := (IsLocalization.lift (M := P.primeCompl) (g := algebraMap A K) (fun s => by
    have hs : (s : A) ≠ 0 := fun h0 => s.2 (h0 ▸ P.zero_mem)
    exact ((map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hs).isUnit)).toAlgebra
  have : IsScalarTower A RP K := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (IsLocalization.lift_eq (M := P.primeCompl) (g := algebraMap A K) _ a).symm)
  have : IsFractionRing RP K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl RP K
  let x : K := algebraMap A K b * r
  have hx_notMem : ∀ z : RP, algebraMap RP K z ≠ x := by
    intro z hz
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj P.primeCompl z
    have hmap := congrArg (algebraMap RP K) hcs
    simp only [map_mul, hz, ← IsScalarTower.algebraMap_apply A RP K] at hmap
    have hsb : (s : A) * b ∈ I := by
      refine ⟨c, ?_⟩
      rw [map_mul, mul_assoc]
      calc
        algebraMap A K (s : A) * (algebraMap A K b * r)
            = x * algebraMap A K (s : A) := by ring
        _ = algebraMap A K c := hmap
    have hsP : (s : A) ∈ P := (hmemP (s : A)).mpr hsb
    exact s.2 hsP
  -- Every element m of maximalIdeal RP maps x into RP
  have hm_mul_x : ∀ m ∈ IsLocalRing.maximalIdeal RP, ∃ y : RP, algebraMap RP K m * x = algebraMap RP K y := by
    intro m hm
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl m
    have ha_mem_max : algebraMap A RP a ∈ IsLocalRing.maximalIdeal RP := by
      rw [← has]
      exact (IsLocalRing.maximalIdeal RP).mul_mem_right _ hm
    have haP : a ∈ P :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff RP P a).mp ha_mem_max
    obtain ⟨c, hc⟩ := (hmemP a).mp haP
    have hax : algebraMap A K a * x = algebraMap A K c := by
      dsimp only [x]
      rw [← mul_assoc, ← map_mul]
      exact hc
    refine ⟨IsLocalization.mk' RP c s, ?_⟩
    have hs_ne : algebraMap A K (s : A) ≠ 0 := by
      have hs0 : (s : A) ≠ 0 := fun h0 => s.2 (h0 ▸ P.zero_mem)
      exact (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hs0
    have hm_eq : algebraMap RP K m * algebraMap A K (s : A) = algebraMap A K a := by
      have := congrArg (algebraMap RP K) has
      simpa [map_mul, ← IsScalarTower.algebraMap_apply A RP K] using this
    have hmk_eq : algebraMap RP K (IsLocalization.mk' RP c s) * algebraMap A K (s : A) =
        algebraMap A K c := by
      have h1 : algebraMap A RP (s : A) * IsLocalization.mk' RP c s = algebraMap A RP c :=
        IsLocalization.mk'_spec' RP c s
      have h2 := congrArg (algebraMap RP K) h1
      rw [map_mul, ← IsScalarTower.algebraMap_apply A RP K,
        ← IsScalarTower.algebraMap_apply A RP K, mul_comm] at h2
      exact h2
    apply mul_right_cancel₀ hs_ne
    calc
      algebraMap RP K m * x * algebraMap A K (s : A)
          = (algebraMap RP K m * algebraMap A K (s : A)) * x := by ring
      _ = algebraMap A K a * x := by rw [hm_eq]
      _ = algebraMap A K c := hax
      _ = algebraMap RP K (IsLocalization.mk' RP c s) * algebraMap A K (s : A) := hmk_eq.symm
  -- Max ideal of RP is nonzero
  have hmax_ne_bot : IsLocalRing.maximalIdeal RP ≠ ⊥ := by
    obtain ⟨a, haP, ha0⟩ : ∃ a ∈ P, a ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne_bot (le_bot_iff.mp fun a ha => h a ha)
    intro hbot
    have hmem : algebraMap A RP a ∈ IsLocalRing.maximalIdeal RP :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff RP P a).mpr haP
    rw [hbot] at hmem
    exact ha0 ((IsLocalization.injective RP P.primeCompl_le_nonZeroDivisors) (by simpa using hmem))
  -- Split: either x * m_RP ⊆ m_RP (determinant trick) or m_RP is principal (DVR -> dim 1)
  by_cases hcase : ∀ m ∈ IsLocalRing.maximalIdeal RP,
      ∃ m' ∈ IsLocalRing.maximalIdeal RP, algebraMap RP K m * x = algebraMap RP K m'
  · -- Case 1: determinant trick gives IsIntegral RP x
    let N : Submodule RP K := Submodule.map (Algebra.linearMap RP K) (IsLocalRing.maximalIdeal RP)
    have hN_ne_bot : N ≠ ⊥ := by
      obtain ⟨m, hm, hm0⟩ : ∃ m ∈ IsLocalRing.maximalIdeal RP, m ≠ 0 := by
        by_contra h
        push Not at h
        exact hmax_ne_bot (le_bot_iff.mp fun m hm => h m hm)
      intro hbot
      have hmem : algebraMap RP K m ∈ N := Submodule.mem_map_of_mem hm
      rw [hbot] at hmem
      exact hm0 (IsFractionRing.injective RP K (by simpa using hmem))
    have hN_fg : N.FG := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal RP)).map _
    have hx_int : IsIntegral RP x := by
      refine isIntegral_of_smul_mem_submodule N hN_ne_bot hN_fg x ?_
      rintro v hv
      rcases Submodule.mem_map.mp hv with ⟨m, hm, rfl⟩
      obtain ⟨m', hm', hm'eq⟩ := hcase m hm
      refine Submodule.mem_map.mpr ⟨m', hm', ?_⟩
      change algebraMap RP K m' = x * algebraMap RP K m
      rw [mul_comm, hm'eq]
    obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed RP› hx_int
    exact hx_notMem z hz
  · -- Case 2: m_RP is principal -> DVR -> ringKrullDim RP = 1 -> r ∈ RP -> x ∈ RP
    push Not at hcase
    obtain ⟨m₀, hm₀, hm₀_not⟩ := hcase
    obtain ⟨u, hu_eq⟩ := hm_mul_x m₀ hm₀
    have hu_notMem : u ∉ IsLocalRing.maximalIdeal RP := fun huM => hm₀_not u huM hu_eq
    have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_notMem
    obtain ⟨u_u, rfl⟩ := hu_unit
    let π : RP := ↑u_u⁻¹ * m₀
    have hπ_mem : π ∈ IsLocalRing.maximalIdeal RP :=
      (IsLocalRing.maximalIdeal RP).mul_mem_left _ hm₀
    have hπx : algebraMap RP K π * x = 1 := by
      dsimp only [π]
      rw [map_mul, mul_assoc, hu_eq, ← map_mul, Units.inv_mul, map_one]
    have hmax_princ : (IsLocalRing.maximalIdeal RP).IsPrincipal := by
      refine ⟨⟨π, ?_⟩⟩
      refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem))
      intro m hm
      obtain ⟨y, hy⟩ := hm_mul_x m hm
      rw [Ideal.mem_span_singleton]
      refine ⟨y, ?_⟩
      apply IsFractionRing.injective RP K
      rw [map_mul, mul_comm (algebraMap RP K π)]
      calc
        algebraMap RP K m = algebraMap RP K m * (algebraMap RP K π * x) := by rw [hπx, mul_one]
        _ = (algebraMap RP K m * x) * algebraMap RP K π := by ring
        _ = algebraMap RP K y * algebraMap RP K π := by rw [hy]
    have hnotfield : ¬ IsField RP := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq]
      exact hmax_ne_bot
    have : IsDiscreteValuationRing RP :=
      ((IsDiscreteValuationRing.TFAE RP hnotfield).out 4 0).mp hmax_princ
    have hdim : ringKrullDim RP = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one RP
    obtain ⟨c, s, hsP, hsr⟩ := hord P hdim
    have hsb : s * b ∈ I := by
      refine ⟨b * c, ?_⟩
      rw [map_mul, map_mul]
      calc
        algebraMap A K s * algebraMap A K b * r
            = algebraMap A K b * (algebraMap A K s * r) := by ring
        _ = algebraMap A K b * algebraMap A K c := by rw [hsr]
    exact hsP ((hmemP s).mpr hsb)

private lemma mem_dvr_of_one_le_ordFrac {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {r : K} (hr : r ≠ 0) (hle : 1 ≤ Ring.ordFrac R r) :
    ∃ z : R, algebraMap R K z = r := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) r
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hr
    simp [h0]
  have hord_div : Ring.ordFrac R (algebraMap R K a / algebraMap R K b) =
      Ring.ordFrac R (algebraMap R K a) / Ring.ordFrac R (algebraMap R K b) := map_div₀ _ _ _
  rw [hord_div] at hle
  have hb_ord_ne : Ring.ordFrac R (algebraMap R K b) ≠ 0 := by
    rw [Ring.ordFrac_eq_ord R hb_ne]
    exact Ring.ordMonoidWithZeroHom_ne_zero hb
  have hle_ord : Ring.ordFrac R (algebraMap R K b) ≤ Ring.ordFrac R (algebraMap R K a) := by
    have hmul := mul_le_mul_of_nonneg_right hle
      (bot_le : (0 : WithZero (Multiplicative ℤ)) ≤ Ring.ordFrac R (algebraMap R K b))
    rwa [one_mul, div_mul_cancel₀ _ hb_ord_ne] at hmul
  rw [Ring.ordFrac_eq_ord R hb_ne, Ring.ordFrac_eq_ord R ha_ne,
    ← Ring.ord_le_iff hb (mem_nonZeroDivisors_of_ne_zero ha_ne),
    Ring.ord_eq_addVal, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_le_iff_dvd] at hle_ord
  obtain ⟨c, rfl⟩ := hle_ord
  refine ⟨c, ?_⟩
  rw [map_mul]
  have hbk_ne : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb_ne
  exact (mul_div_cancel_left₀ _ hbk_ne).symm

end CommAlg

section SchemePart

private lemma isDiscreteValuationRing_stalk_of_coheight_one
    (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hIC : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {y : X} (hy : coheight y = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk y) := by
  have : IsIntegrallyClosed (X.presheaf.stalk y) := hIC y
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have hdim : ringKrullDim (X.presheaf.stalk y) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight y, hy]
    rfl
  have hnotfield : ¬ IsField (X.presheaf.stalk y) := by
    intro hf
    let : Field (X.presheaf.stalk y) := hf.toField
    have h0 : ringKrullDim (X.presheaf.stalk y) = 0 :=
      ringKrullDim_eq_zero_of_field (X.presheaf.stalk y)
    rw [h0] at hdim
    exact zero_ne_one hdim
  have hiff : (IsIntegrallyClosed (X.presheaf.stalk y) ∧
      ∃! P : Ideal (X.presheaf.stalk y), P ≠ ⊥ ∧ P.IsPrime) ↔
      IsDiscreteValuationRing (X.presheaf.stalk y) :=
    (IsDiscreteValuationRing.TFAE (X.presheaf.stalk y) hnotfield).out 3 0
  refine hiff.mp ⟨hIC y, ?_⟩
  refine ⟨IsLocalRing.maximalIdeal _, ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnotfield,
    inferInstance⟩, ?_⟩
  rintro P ⟨hP_ne, hP_prime⟩
  have hmax : P.IsMaximal :=
    (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) P hP_ne hP_prime
  exact IsLocalRing.eq_maximalIdeal hmax

private lemma mem_stalk_of_ord_nonneg
    (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hIC : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {y : X} (hy : coheight y = 1) {r : X.functionField} (hr : r ≠ 0)
    (hord : 0 ≤ Scheme.ord r y) :
    ∃ z : X.presheaf.stalk y, algebraMap (X.presheaf.stalk y) X.functionField z = r := by
  have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
    isDiscreteValuationRing_stalk_of_coheight_one X hIC hy
  have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ X.ordHom y hy r := by
    have := (Scheme.le_ord_iff hy hr (n := 0)).mp hord
    simpa using this
  exact mem_dvr_of_one_le_ordFrac hr h1

private lemma exists_section_on_affine
    (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hIC : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U) [Nonempty V]
    {r : X.functionField} (hr : r ≠ 0)
    (hord : ∀ y ∈ U, coheight y = 1 → 0 ≤ Scheme.ord r y) :
    ∃ a : Γ(X, V), X.germToFunctionField V a = r := by
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have hloc_ic : ∀ (P : Ideal Γ(X, V)) [hP : P.IsPrime],
      IsIntegrallyClosed (Localization.AtPrime P) := by
    intro P hP
    let y : X := hV.fromSpec ⟨P, hP⟩
    have hyV : y ∈ V := by
      rw [← SetLike.mem_coe, ← IsAffineOpen.range_fromSpec hV]
      exact Set.mem_range_self (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
    let : Algebra Γ(X, V) (X.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyV⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk y) P :=
      hV.isLocalization_stalk' ⟨P, hP⟩ hyV
    have : IsIntegrallyClosed (X.presheaf.stalk y) := hIC y
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    let e : Localization.AtPrime P ≃ₐ[Γ(X, V)] X.presheaf.stalk y :=
      IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk y)
    exact isIntegrallyClosed_of_ringEquiv (K := X.functionField) e.toRingEquiv
  have hloc_ord : ∀ (P : Ideal Γ(X, V)) [hP : P.IsPrime],
      ringKrullDim (Localization.AtPrime P) = 1 →
      ∃ (c s : Γ(X, V)), s ∉ P ∧
        algebraMap Γ(X, V) X.functionField s * r = algebraMap Γ(X, V) X.functionField c := by
    intro P hP hdim
    let y : X := hV.fromSpec ⟨P, hP⟩
    have hyV : y ∈ V := by
      rw [← SetLike.mem_coe, ← IsAffineOpen.range_fromSpec hV]
      exact Set.mem_range_self (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
    let : Algebra Γ(X, V) (X.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyV⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk y) P :=
      hV.isLocalization_stalk' ⟨P, hP⟩ hyV
    have : IsScalarTower Γ(X, V) (X.presheaf.stalk y) X.functionField :=
      functionField_isScalarTower X V ⟨y, hyV⟩
    let e : Localization.AtPrime P ≃ₐ[Γ(X, V)] X.presheaf.stalk y :=
      IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk y)
    have hcoht : coheight y = 1 := by
      have h1 : (coheight y : WithBot ℕ∞) = 1 := by
        rw [← ringKrullDim_stalk_eq_coheight y,
          ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdim]
      exact_mod_cast h1
    obtain ⟨w, hw⟩ := mem_stalk_of_ord_nonneg X hIC hcoht hr (hord y (hVU hyV) hcoht)
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj P.primeCompl w
    refine ⟨c, s.1, s.2, ?_⟩
    have hmap := congrArg (algebraMap (X.presheaf.stalk y) X.functionField) hcs
    simp only [map_mul, hw, ← IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk y) X.functionField] at hmap
    rw [mul_comm, hmap]
  exact mem_of_mem_loc_krullDim_one hloc_ic hloc_ord

private lemma stalk_specializes_localization
    (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hxV : x ∈ V)
    (Q : Ideal (X.presheaf.stalk x)) [hQ : Q.IsPrime] :
    let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    let P : Ideal Γ(X, V) := Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
    letI : P.IsPrime := Ideal.IsPrime.comap _
    let y : X := hV.fromSpec ⟨P, inferInstance⟩
    ∃ (_ : y ∈ V) (hyx : y ⤳ x),
      let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
        (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
      IsLocalization.AtPrime (X.presheaf.stalk y) Q ∧
      IsScalarTower (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
  have hloc_x : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  let P : Ideal Γ(X, V) := Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
  have hP : P.IsPrime := Ideal.IsPrime.comap _
  let y : X := hV.fromSpec ⟨P, hP⟩
  have hyV : y ∈ V := by
    rw [← SetLike.mem_coe, ← IsAffineOpen.range_fromSpec hV]
    exact Set.mem_range_self (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
  have hP_le : P ≤ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro g hg
    have hgM : algebraMap Γ(X, V) (X.presheaf.stalk x) g ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
      IsLocalRing.le_maximalIdeal hQ.ne_top hg
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal g).mp hgM
  have hyx : y ⤳ x := by
    have hfx : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
    rw [← hfx]
    exact ((PrimeSpectrum.le_iff_specializes ⟨P, hP⟩ (hV.primeIdealOf ⟨x, hxV⟩)).mp hP_le).map
      hV.fromSpec.continuous
  let : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyV⟩
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  have htowerV : IsScalarTower Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk y) := by
    apply IsScalarTower.of_algebraMap_eq'
    ext g
    change X.presheaf.germ V y hyV g =
      X.presheaf.stalkSpecializes hyx (X.presheaf.germ V x hxV g)
    rw [← ConcreteCategory.comp_apply, X.presheaf.germ_stalkSpecializes]
  have htowerK : IsScalarTower (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    ext g
    change X.presheaf.stalkSpecializes _ g =
      X.presheaf.stalkSpecializes _ (X.presheaf.stalkSpecializes hyx g)
    rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hloc_y_V : IsLocalization.AtPrime (X.presheaf.stalk y) P :=
    hV.isLocalization_stalk' ⟨P, hP⟩ hyV
  refine ⟨hyV, hyx, ⟨?_, ?_, ?_⟩, htowerK⟩
  · rintro ⟨s, hsQ⟩
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl s
    have hc_notP : c ∉ P := by
      intro hcP
      have hcQ : algebraMap Γ(X, V) (X.presheaf.stalk x) c ∈ Q := hcP
      rw [← hct] at hcQ
      rcases hQ.mem_or_mem hcQ with hs' | htQ
      · exact hsQ hs'
      · exact t.2 (hP_le htQ)
    have hc_unit : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk y) c) :=
      IsLocalization.map_units (X.presheaf.stalk y) (⟨c, hc_notP⟩ : P.primeCompl)
    have hmap := congrArg (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y)) hct
    rw [map_mul, ← IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk y),
      ← IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk y)] at hmap
    exact isUnit_of_mul_isUnit_left (hmap.symm ▸ hc_unit)
  · intro w
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj P.primeCompl w
    have htQ : algebraMap Γ(X, V) (X.presheaf.stalk x) (t : Γ(X, V)) ∉ Q := t.2
    refine ⟨⟨algebraMap Γ(X, V) (X.presheaf.stalk x) c,
      ⟨algebraMap Γ(X, V) (X.presheaf.stalk x) (t : Γ(X, V)), htQ⟩⟩, ?_⟩
    change w * algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y)
        (algebraMap Γ(X, V) (X.presheaf.stalk x) (t : Γ(X, V))) =
      algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y)
        (algebraMap Γ(X, V) (X.presheaf.stalk x) c)
    rw [← IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk y),
      ← IsScalarTower.algebraMap_apply Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk y)]
    exact hct
  · intro u v huv
    have h_inj : Function.Injective (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk y)) := by
      intro a₁ a₂ ha
      apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      rw [IsScalarTower.algebraMap_apply (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField,
        IsScalarTower.algebraMap_apply (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField, ha]
    exact ⟨1, by simp [h_inj huv]⟩

private lemma isUnit_germ_of_ord_zero
    (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hIC : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} [Nonempty U] {a : Γ(X, U)} {r : X.functionField}
    (hr : r ≠ 0) (ha_gen : X.germToFunctionField U a = r)
    {x : X} (hxU : x ∈ U)
    (hord0 : ∀ y ∈ U, coheight y = 1 → y ⤳ x → Scheme.ord r y = 0) :
    IsUnit (X.presheaf.germ U x hxU a) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hQ_ic : ∀ (Q : Ideal (X.presheaf.stalk x)) [hQ : Q.IsPrime],
      IsIntegrallyClosed (Localization.AtPrime Q) := by
    intro Q hQ
    let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    let P : Ideal Γ(X, V) := Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
    have hP : P.IsPrime := Ideal.IsPrime.comap _
    let y : X := hV.fromSpec ⟨P, hP⟩
    obtain ⟨_, hyx, hloc_y_Q, _⟩ := stalk_specializes_localization X hV hxV Q
    let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
      (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
    have : IsIntegrallyClosed (X.presheaf.stalk y) := hIC y
    have : IsDomain (Localization.AtPrime Q) :=
      IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
    let e : Localization.AtPrime Q ≃ₐ[X.presheaf.stalk x] X.presheaf.stalk y :=
      IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (X.presheaf.stalk y)
    exact isIntegrallyClosed_of_ringEquiv (K := X.functionField) e.toRingEquiv
  have hQ_ord : ∀ (Q : Ideal (X.presheaf.stalk x)) [hQ : Q.IsPrime],
      ringKrullDim (Localization.AtPrime Q) = 1 →
      ∃ (c s : X.presheaf.stalk x), s ∉ Q ∧
        algebraMap (X.presheaf.stalk x) X.functionField s * r⁻¹ =
          algebraMap (X.presheaf.stalk x) X.functionField c := by
    intro Q hQ hdim
    let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    let P : Ideal Γ(X, V) := Q.comap (algebraMap Γ(X, V) (X.presheaf.stalk x))
    have hP : P.IsPrime := Ideal.IsPrime.comap _
    let y : X := hV.fromSpec ⟨P, hP⟩
    obtain ⟨hyV, hyx, hloc_y_Q, htowerK⟩ := stalk_specializes_localization X hV hxV Q
    let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
      (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
    let e : Localization.AtPrime Q ≃ₐ[X.presheaf.stalk x] X.presheaf.stalk y :=
      IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (X.presheaf.stalk y)
    have hcoht : coheight y = 1 := by
      have h1 : (coheight y : WithBot ℕ∞) = 1 := by
        rw [← ringKrullDim_stalk_eq_coheight y,
          ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdim]
      exact_mod_cast h1
    have hord_r : Scheme.ord r y = 0 := hord0 y (hVU hyV) hcoht hyx
    have hord_inv : 0 ≤ Scheme.ord r⁻¹ y := by
      have hmul : Scheme.ord (r * r⁻¹) y = Scheme.ord r y + Scheme.ord r⁻¹ y :=
        Scheme.ord_mul hr (inv_ne_zero hr)
      have h1 : Scheme.ord (1 : X.functionField) y = 0 := by
        have h1' := Scheme.ord_of_isUnit (U := U) (f := (1 : Γ(X, U))) isUnit_one (hVU hyV)
        simpa using h1'
      rw [mul_inv_cancel₀ hr, h1, hord_r, zero_add] at hmul
      omega
    obtain ⟨w, hw⟩ := mem_stalk_of_ord_nonneg X hIC hcoht (inv_ne_zero hr) hord_inv
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj Q.primeCompl w
    refine ⟨c, s.1, s.2, ?_⟩
    have hmap := congrArg (algebraMap (X.presheaf.stalk y) X.functionField) hcs
    rw [map_mul, hw,
      ← IsScalarTower.algebraMap_apply (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField,
      ← IsScalarTower.algebraMap_apply (X.presheaf.stalk x) (X.presheaf.stalk y) X.functionField,
      mul_comm] at hmap
    exact hmap
  obtain ⟨b, hb⟩ := mem_of_mem_loc_krullDim_one hQ_ic hQ_ord
  have hmul : X.presheaf.germ U x hxU a * b = 1 := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [map_mul, Scheme.algebraMap_germ_eq_germToFunctionField, ha_gen, hb, mul_inv_cancel₀ hr, map_one]
  exact ⟨⟨X.presheaf.germ U x hxU a, b, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

theorem normal_hartogs_and_unit : OMA.R_wp_abundance_conjecture_R2.H1 := by
  intro X _ _ hIC U hU_ne r hr hord
  let ι := {V : X.Opens // IsAffineOpen V ∧ V ≤ U ∧ Nonempty V}
  let cov : ι → X.Opens := fun i => i.1
  have hcover : U ≤ iSup cov := by
    intro x hxU
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV, hVU, ⟨⟨x, hxV⟩⟩⟩, hxV⟩
  have hex_sec : ∀ i : ι, ∃ a : Γ(X, cov i),
      let := i.2.2.2
      X.germToFunctionField (cov i) a = r := fun i => by
    let := i.2.2.2
    exact exists_section_on_affine X hIC i.2.1 i.2.2.1 hr hord
  let sf : ∀ i : ι, Γ(X, cov i) := fun i => (hex_sec i).choose
  have hsf : ∀ i : ι, let := i.2.2.2; X.germToFunctionField (cov i) (sf i) = r :=
    fun i => (hex_sec i).choose_spec
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf cov sf := by
    intro i j
    have hne_ij : Nonempty (cov i ⊓ cov j : X.Opens) := by
      obtain ⟨x, hx⟩ := i.2.2.2
      obtain ⟨y, hy⟩ := j.2.2.2
      obtain ⟨z, _, hzi, hzj⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (cov i) (cov j) (cov i).isOpen (cov j).isOpen
          ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
      exact ⟨⟨z, hzi, hzj⟩⟩
    apply X.germToFunctionField_injective (cov i ⊓ cov j)
    have h1 : X.germToFunctionField (cov i ⊓ cov j)
        (X.presheaf.map (TopologicalSpace.Opens.infLELeft (cov i) (cov j)).op (sf i)) =
        let := i.2.2.2; X.germToFunctionField (cov i) (sf i) := by
      change (X.presheaf.map (TopologicalSpace.Opens.infLELeft (cov i) (cov j)).op ≫
        X.presheaf.germ (cov i ⊓ cov j) (genericPoint X) _) (sf i) = _
      rw [X.presheaf.germ_res]
    have h2 : X.germToFunctionField (cov i ⊓ cov j)
        (X.presheaf.map (TopologicalSpace.Opens.infLERight (cov i) (cov j)).op (sf j)) =
        let := j.2.2.2; X.germToFunctionField (cov j) (sf j) := by
      change (X.presheaf.map (TopologicalSpace.Opens.infLERight (cov i) (cov j)).op ≫
        X.presheaf.germ (cov i ⊓ cov j) (genericPoint X) _) (sf j) = _
      rw [X.presheaf.germ_res]
    rw [h1, h2, hsf i, hsf j]
  obtain ⟨a_raw, ha_spec, -⟩ :=
    X.sheaf.existsUnique_gluing' cov U (fun i => homOfLE i.2.2.1) hcover sf hcompat
  let a : Γ(X, U) := a_raw
  have ha_gen : X.germToFunctionField U a = r := by
    have ⟨⟨x₀, hx₀⟩⟩ := hU_ne
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hx₀V₀, hV₀U⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx₀ U.isOpen
    let i₀ : ι := ⟨V₀, hV₀, hV₀U, ⟨⟨x₀, hx₀V₀⟩⟩⟩
    have : Nonempty (cov i₀) := i₀.2.2.2
    have hres : X.germToFunctionField (cov i₀) (X.presheaf.map (homOfLE i₀.2.2.1).op a) =
        X.germToFunctionField U a := by
      change (X.presheaf.map (homOfLE i₀.2.2.1).op ≫
        X.presheaf.germ (cov i₀) (genericPoint X) _) a = _
      rw [X.presheaf.germ_res]
    have ha_i0 : X.presheaf.map (homOfLE i₀.2.2.1).op a = sf i₀ := ha_spec i₀
    rw [← hres, ha_i0, hsf i₀]
  exact ⟨a, ha_gen, fun x hxU hord0 => isUnit_germ_of_ord_zero X hIC hr ha_gen hxU hord0⟩

end SchemePart

end OMA.Proof_wp_abundance_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_abundance_conjecture_R2.H1 :=
  OMA.Proof_wp_abundance_conjecture_R2_H1.normal_hartogs_and_unit
