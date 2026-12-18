import FormalConjectures.Wikipedia.SmallCohenMacaulayModules

/-!
# Small Cohen–Macaulay modules in dimension at most two

Same argument as the incumbent proof, restructured and compressed. Choose a system of
parameters and a minimal prime `P` with `dim R/P = dim R` (incumbent lemmas), map the
parameters to `A = R/P`, and case on their number: none gives `R`; one parameter `x` gives
`R/P` (its image is nonzero since otherwise the maximal ideal of the domain `A` would be the
radical of zero, forcing dimension zero); two parameters `x, y` give the ideal
`D n = (x^n) : y^∞` of `A` (now defined with divisibility). From the incumbent: the
prime separating the parameters, Krull intersection after localizing (zero intersection of
the `D n`), Chevalley's lemma in the complete ring `A`, Artin–Rees to get `D (n+1) ≤ (x)`,
the cancellation showing `[x, y]` is regular on `D n`, the completeness transfer to `R/P`,
and the restriction of scalars to `R`. New here: Artinian quotients `A/m^k` via Mathlib's
minimal-prime criterion, the uniform `y`-exponent folded into Artin–Rees, and `x ≠ 0` derived
inside the regularity lemma.
-/

namespace OMA.SmallCM2

open IsLocalRing RingTheory.Sequence

theorem exists_parameters (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ rs : List R, IsSystemOfParameters R rs := by
  obtain ⟨s, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  refine ⟨s.toList, ?_, ?_⟩
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast hcard
  · simp only [Ideal.ofList, Finset.mem_toList, Finset.setOfPred_mem]
    refine le_antisymm ((inferInstance : (maximalIdeal R).IsPrime).radical_le_iff.mpr hmin.le) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun q ⟨hq, hp⟩ ↦ hmin.2 ⟨hp, hq⟩ (le_maximalIdeal hp.ne_top)

theorem exists_fullDim_minimalPrime (R : Type*) [CommRing R] [FiniteRingKrullDim R] :
    ∃ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = ringKrullDim R := by
  let c := LTSeries.longestOf (PrimeSpectrum R)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (J := c.head.asIdeal) bot_le
  let p : PrimeSpectrum R := ⟨P, hP.1.1⟩
  refine ⟨P, hP, le_antisymm (ringKrullDim_quotient_le P) ?_⟩
  rw [ringKrullDim_quotient]
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (Set.Ici p)
  rw [← Order.coheight_eq_krullDim_Ici, Order.krullDim_eq_length_of_finiteDimensionalOrder]
  exact WithBot.coe_le_coe.mpr (Order.length_le_coheight (p := c) (x := p) hle)

theorem adicComplete_quotient (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (P : Ideal R) [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective]
  apply (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) (R ⧸ P)).mpr
  refine (isAdicComplete_iff _ _).mpr ⟨inferInstance, AdicCompletion.of_surjective_iff.mp ?_⟩
  let q := (Ideal.Quotient.mkₐ R P).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  intro z
  obtain ⟨v, hv⟩ := AdicCompletion.map_surjective (maximalIdeal R) hq z
  obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R v
  exact ⟨q a, (AdicCompletion.map_of (maximalIdeal R) q a).symm.trans hv⟩

def satPower {A : Type*} [CommRing A] (x y : A) (n : ℕ) : Ideal A where
  carrier := {a | ∃ k : ℕ, x ^ n ∣ y ^ k * a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ ↦ ⟨k + l, by
    convert dvd_add (hk.mul_left (y ^ l)) (hl.mul_left (y ^ k)) using 1; ring⟩
  smul_mem' c _ := fun ⟨k, hk⟩ ↦ ⟨k, by convert hk.mul_left c using 1; ring⟩

theorem satPower_antitone {A : Type*} [CommRing A] (x y : A) : Antitone (satPower x y) :=
  fun _ _ hij _ ⟨k, hk⟩ ↦ ⟨k, (pow_dvd_pow x hij).trans hk⟩

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Artin–Rees: the subspace topology on the `y`-power torsion modulo `x` is discrete. -/
theorem exists_pow_inf_le_parameter {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ∃ n : ℕ, maximalIdeal A ^ n ⊓ satPower x y 1 ≤ Ideal.span {x} := by
  let I : Ideal A := Ideal.span {x}
  let J := satPower x y 1
  let C := I.colon (J : Set A)
  let F : ℕ →o Ideal A := ⟨fun k ↦ I.colon {y ^ k}, monotone_nat_of_le_succ fun k a ha ↦ by
    rw [Submodule.mem_colon_singleton] at ha ⊢
    simpa [pow_succ, ← mul_assoc, smul_eq_mul] using I.mul_mem_right y ha⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  have hy : y ^ k ∈ C := Submodule.mem_colon.mpr fun a ⟨j, hj⟩ ↦ by
    have := F.monotone (le_max_left j k) (Submodule.mem_colon_singleton.mpr
      (Ideal.mem_span_singleton.mpr (by simpa [mul_comm] using hj)))
    rw [← hk _ (le_max_right j k)] at this
    simpa [mul_comm] using Submodule.mem_colon_singleton.mp this
  have hr : maximalIdeal A ≤ C.radical := by
    rw [← hs.radical_eq, Ideal.radical_le_radical_iff, Ideal.ofList_cons, Ideal.ofList_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.le_radical
      (Submodule.mem_colon.mpr fun a _ ↦ I.mul_mem_right a (Ideal.mem_span_singleton_self x))))
      ((Ideal.span_singleton_le_iff_mem _).mpr ⟨k, hy⟩)
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  obtain ⟨e, he⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A) J
  specialize he (d + e) (by omega)
  simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at he
  exact ⟨d + e, he.le.trans ((mul_le_mul' hd inf_le_right).trans
    (Ideal.mul_le.mpr fun _ h _ ha ↦ Submodule.mem_colon.mp h _ ha))⟩

/-- A prime minimal over the first parameter cannot contain the second. -/
theorem exists_prime_separating_parameters {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ∃ p : Ideal A, p.IsPrime ∧ x ∈ p ∧ y ∉ p := by
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (hs.mem_maximalIdeal (r := x) (by simp)))
  refine ⟨p, hp.isPrime, hp.le (Ideal.mem_span_singleton_self x), fun hy ↦ ?_⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  rw [hpm.antisymm <| hs.radical_eq ▸ hp.isPrime.radical_le_iff.mpr (by
    simpa only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] using
      sup_le hp.le ((Ideal.span_singleton_le_iff_mem _).mpr hy))] at hht
  have hlen := hs.length_eq.trans_le (maximalIdeal_height_eq_ringKrullDim (R := A) ▸
    (show ((maximalIdeal A).height : WithBot ℕ∞) ≤ 1 by exact_mod_cast hht))
  norm_num at hlen

open scoped Pointwise in
/-- Once a saturated power is contained in `(x)`, the preceding saturated ideal
supports the parameter pair as a regular sequence. -/
theorem regular_satPower [IsDomain A] {x y : A} (hs : IsSystemOfParameters A [x, y]) {n : ℕ}
    (hsmall : satPower x y (n + 1) ≤ Ideal.span {x}) : IsRegular (satPower x y n) [x, y] := by
  obtain ⟨p, -, -, hp⟩ := exists_prime_separating_parameters
    (⟨hs.1, by simpa [sup_comm] using hs.2⟩ : IsSystemOfParameters A [y, x])
  have hx : x ≠ 0 := fun h ↦ hp (h ▸ p.zero_mem)
  have : Nontrivial (satPower x y n) :=
    ⟨⟨⟨x ^ n, 0, by simp⟩, 0, fun h ↦ pow_ne_zero n hx (congrArg Subtype.val h)⟩⟩
  refine (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun _ ↦ hs.mem_maximalIdeal).mpr
    (.cons ((show IsSMulRegular A x from fun _ _ h ↦ mul_left_cancel₀ hx h).submodule _ x)
      (.cons ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun a ha ↦ ?_) (.nil _ _)))
  obtain ⟨b, -, hba⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  have heq : x * (b : A) = y * a := congrArg Subtype.val hba
  obtain ⟨k, c, hc⟩ := b.2
  have hnext : (a : A) ∈ satPower x y (n + 1) := ⟨k + 1, c, by
    linear_combination -y ^ k * heq + x * hc⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hsmall hnext)
  obtain ⟨l, e, he⟩ := hnext
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨d, l, e,
    mul_left_cancel₀ hx (by linear_combination -y ^ l * hd + he)⟩,
    Submodule.mem_top, Subtype.ext hd.symm⟩

/-- Localizing above the first parameter turns the second into a unit;
Krull intersection at this prime kills the intersection of the saturations. -/
theorem satPower_inf_eq_bot [IsDomain A] {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ⨅ n, satPower x y n = ⊥ := by
  refine bot_unique fun a ha ↦ ?_
  obtain ⟨p, hp, hx, hy⟩ := exists_prime_separating_parameters hs
  let B := Localization.AtPrime p
  let f := algebraMap A B
  have hall : f a ∈ ⨅ n : ℕ, maximalIdeal B ^ n := Ideal.mem_iInf.mpr fun n ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_iInf.mp ha n
    exact (Ideal.unit_mul_mem_iff_mem _
      (((IsLocalization.AtPrime.isUnit_to_map_iff B p y).mpr hy).pow k)).mp
      (Ideal.mem_of_dvd _ (by simpa only [map_pow, map_mul] using map_dvd f hk)
        (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx) n))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top] at hall
  exact (FaithfulSMul.algebraMap_injective A B) (by simpa [f] using hall)

theorem stable_mod_power (D : ℕ → Ideal A) (hD : Antitone D) (k : ℕ) :
    ∃ j, ∀ n, j ≤ n → D j ⊔ maximalIdeal A ^ k = D n ⊔ maximalIdeal A ^ k := by
  have : IsArtinianRing (A ⧸ maximalIdeal A ^ k) := by
    cases k
    · have := Ideal.Quotient.subsingleton_iff.mpr (by simp : maximalIdeal A ^ 0 = ⊤)
      exact inferInstanceAs (IsArtinianRing (A ⧸ maximalIdeal A ^ 0))
    · exact quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _
        ⟨⟨inferInstance, Ideal.pow_le_self (by omega)⟩, fun _ ⟨_, h⟩ _ ↦ Ideal.IsPrime.le_of_pow_le h⟩
  let I := maximalIdeal A ^ k
  obtain ⟨j, hj⟩ := IsArtinian.monotone_stabilizes (⟨fun n ↦ (D n).map (Ideal.Quotient.mk I),
    fun _ _ h ↦ Ideal.map_mono (hD h)⟩ : ℕ →o (Ideal (A ⧸ I))ᵒᵈ)
  exact ⟨j, fun n hn ↦ by
    have h : (D j).map (Ideal.Quotient.mk I) = (D n).map _ := hj n hn
    simpa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, I] using
      congrArg (Ideal.comap (Ideal.Quotient.mk I)) h⟩

theorem mem_of_mem_sup_all_powers {J : Ideal A} {a : A}
    (ha : ∀ k : ℕ, a ∈ J ⊔ maximalIdeal A ^ k) : a ∈ J := by
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  apply (inferInstance : IsHausdorff (maximalIdeal A) (A ⧸ J)).haus
  intro k
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp (ha k)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, SModEq.zero]
  simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using
    (Submodule.smul_mem_smul hc (show (1 : A ⧸ J) ∈ (⊤ : Submodule A (A ⧸ J)) from trivial))

/-- Chevalley: in a complete Noetherian local ring, a descending family of ideals with zero
intersection is eventually contained in each power of the maximal ideal. -/
theorem chevalley_ideals [IsAdicComplete (maximalIdeal A) A]
    (D : ℕ → Ideal A) (hD : Antitone D) (hzero : ⨅ n, D n = ⊥) (k : ℕ) :
    ∃ n, D n ≤ maximalIdeal A ^ k := by
  let m := maximalIdeal A
  choose j hj using stable_mod_power D hD
  let C (r : ℕ) := D (j r) ⊔ m ^ r
  have hC (r n : ℕ) : C r ≤ D n ⊔ m ^ r := by
    rw [show C r = D (max (j r) n) ⊔ m ^ r from hj r _ (le_max_left _ _)]
    exact sup_le_sup_right (hD (le_max_right _ _)) _
  have lift (r : ℕ) (a : C r) : ∃ b : C (r + 1), (a : A) - b ∈ m ^ r := by
    obtain ⟨b, hb, c, hc, eq⟩ := Submodule.mem_sup.mp (hC r (j (r + 1)) a.property)
    exact ⟨⟨b, Submodule.mem_sup_left hb⟩, by simpa [← eq] using hc⟩
  choose next hnext using lift
  refine ⟨j k, fun x hx ↦ ?_⟩
  let s : (i : ℕ) → C (k + i) :=
    Nat.rec (motive := fun i ↦ C (k + i)) ⟨x, Submodule.mem_sup_left hx⟩
      (fun i a ↦ next (k + i) a)
  have coherent {i l : ℕ} (h : i ≤ l) : (s i).val - (s l).val ∈ m ^ (k + i) := by
    induction l, h using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      simpa using (m ^ (k + i)).add_mem ih
        (Ideal.pow_le_pow_right (I := m) (Nat.add_le_add_left hl k) (hnext (k + l) (s l)))
  obtain ⟨L, hL⟩ := (inferInstance : IsPrecomplete m A).prec
    (f := fun i ↦ (s i).val) (fun {i l} h ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (coherent h))
  have limdiff (i : ℕ) : (s i).val - L ∈ m ^ i := by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL i
  have hz : L ∈ ⨅ n, D n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ mem_of_mem_sup_all_powers fun i ↦ ?_
    simpa using (D n ⊔ m ^ i).sub_mem ((sup_le_sup_left (Ideal.pow_le_pow_right
      (Nat.le_add_left _ _)) (D n)) (hC (k + i) n (s i).property))
      (Submodule.mem_sup_right (limdiff i))
  rw [hzero, Submodule.mem_bot] at hz
  have hi : (s k).val ∈ m ^ k := by simpa [hz] using limdiff k
  have h0 : (s 0).val - (s k).val ∈ m ^ k := by simpa using coherent (Nat.zero_le k)
  simpa [s] using (m ^ k).add_mem h0 hi

/-- Taking the image of a parameter list in a full-dimensional quotient preserves it. -/
theorem parameters_map_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hd : ringKrullDim S = ringKrullDim R) {rs : List R} (hs : IsSystemOfParameters R rs) :
    IsSystemOfParameters S (rs.map f) := by
  constructor
  · rw [List.length_map, hd, hs.length_eq]
  · rw [← Ideal.map_ofList]
    refine le_antisymm ?_ ?_
    · apply (inferInstance : (maximalIdeal S).IsPrime).radical_le_iff.mpr
      rw [← map_maximalIdeal_of_surjective f hf]
      exact Ideal.map_mono (Ideal.le_radical.trans hs.radical_eq.le)
    · rw [← map_maximalIdeal_of_surjective f hf, ← hs.radical_eq]
      exact Ideal.map_radical_le f

end OMA.SmallCM2

open OMA.SmallCM2 IsLocalRing RingTheory.Sequence in
theorem OMA.solution :
    type_of% @SmallCohenMacaulayModules.exists_isSmallCohenMacaulay.variants.ringKrullDim_le_two := by
  intro R _ _ _ _ hd
  obtain ⟨rs, hs⟩ := exists_parameters R
  obtain ⟨P, hp, hdim⟩ := exists_fullDim_minimalPrime R
  have := hp.isPrime
  let f := Ideal.Quotient.mk P
  have : IsLocalRing (R ⧸ P) := .of_surjective' f Ideal.Quotient.mk_surjective
  have hs' := parameters_map_of_surjective f Ideal.Quotient.mk_surjective hdim hs
  have hlen : rs.length ≤ 2 := by exact_mod_cast hs.length_eq.trans_le hd
  match rs, hs, hs', hlen with
  | [], hs, _, _ => exact ⟨R, _, _, inferInstance, [], hs, .nil R R⟩
  | [x], hs, hs', _ =>
    refine ⟨R ⧸ P, _, _, inferInstance, [x], hs,
      (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun _ ↦ hs.mem_maximalIdeal).mpr
      ((isWeaklyRegular_singleton_iff _ _).mpr fun a b ↦ mul_left_cancel₀ (a := f x) fun h ↦ ?_)⟩
    have := hs'.length_eq
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hs'.radical_eq] at this
    simp [h] at this
  | [x, y], hs, hs', _ =>
    have : IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := adicComplete_quotient R P
    obtain ⟨k, hk⟩ := exists_pow_inf_le_parameter hs'
    obtain ⟨n, hn⟩ := chevalley_ideals _ (satPower_antitone _ _) (satPower_inf_eq_bot hs') k
    have : Module.Finite R (satPower (f x) (f y) n) := .trans (R ⧸ P) _
    exact ⟨_, _, _, this, _, hs, (AddEquiv.refl _).isRegular_congr (as := [x, y]) (bs := [f x, f y])
      (.cons (fun _ ↦ rfl) (.cons (fun _ ↦ rfl) .nil)) |>.mpr (regular_satPower hs'
      ((le_inf ((satPower_antitone _ _ n.le_succ).trans hn)
        (satPower_antitone _ _ (by omega))).trans hk))⟩
  | _ :: _ :: _ :: _, _, _, h => simp at h
