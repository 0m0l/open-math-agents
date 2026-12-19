import OMAReductions.R_mo_507680_R1

-- Credit: @longvvy

/-!
The rank bound for the conjugate pair comes from a single quadratic field.
We first handle ordinary units by Dirichlet's theorem, then remove one
finite valuation at a time by raising to a power and dividing by a witness.
-/

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField

namespace PellUnitRank

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

private def ord (v : Place K) (x : Kˣ) : ℤ := WithZero.log (v.valuation K (x : K))

private lemma ord_zero_iff (v : Place K) (x : Kˣ) :
    ord v x = 0 ↔ v.valuation K (x : K) = 1 := by
  unfold ord
  constructor
  · intro h
    rw [← WithZero.exp_log (((v.valuation K).ne_zero_iff).2 x.ne_zero), h]
    rfl
  · intro h
    rw [h, WithZero.log_one]

private lemma ord_cancel (v : Place K) (x y : Kˣ) (a : ℕ) (b : ℤ) :
    ord v (x ^ a * y ^ b) = (a : ℤ) * ord v x + b * ord v y := by
  have h (z : Kˣ) : v.valuation K (z : K) ≠ 0 := (v.valuation K).ne_zero_iff.mpr z.ne_zero
  unfold ord
  rw [Units.val_mul, map_mul, WithZero.log_mul (h _) (h _), Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, map_pow, map_zpow₀, WithZero.log_pow, WithZero.log_zpow,
    nsmul_eq_mul, zsmul_eq_mul, Int.cast_id]

private lemma global_unit (x : Kˣ) (hx : ∀ v : Place K, ord v x = 0) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = x := by
  have h (v : Place K) := (ord_zero_iff v x).mp (hx v)
  obtain ⟨a, ha⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K) fun v => (h v).le
  obtain ⟨b, hb⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)⁻¹ fun v => by
    rw [Valuation.map_inv, h v, inv_one]
  have hab : a * b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, ha, hb, mul_inv_cancel₀ x.ne_zero, map_one]
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩

private lemma ordinary_generators (K : Type) [Field K] [NumberField K] :
    ∃ s : Finset Kˣ, s.card ≤ NumberField.Units.rank K ∧
      ∀ x : Kˣ, (∀ v : Place K, ord v x = 0) →
        ∃ m : ℕ, 0 < m ∧ x ^ m ∈ Subgroup.closure (s : Set Kˣ) := by
  classical
  let f := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  let g := fun i => f (NumberField.Units.fundSystem K i)
  let s := Finset.univ.image g
  refine ⟨s, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx
  obtain ⟨u, rfl⟩ := global_unit x hx
  obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have hf : IsOfFinOrder (ζ : (𝓞 K)ˣ) := (CommGroup.mem_torsion _).mp ζ.property
  obtain ⟨m, hm, hζ⟩ := hf.exists_pow_eq_one
  refine ⟨m, hm, ?_⟩
  change (f u) ^ m ∈ _
  change u = (ζ : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ e i at hu
  rw [hu, map_mul, mul_pow, ← map_pow, hζ, map_one, one_mul, map_prod]
  apply Subgroup.pow_mem
  apply Subgroup.prod_mem
  intro i _
  rw [map_zpow]
  apply Subgroup.zpow_mem
  exact Subgroup.subset_closure (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

-- If the new valuation is nonzero on y, raising x to ord(y)² lets us
-- cancel that valuation without dividing integer exponents.
private lemma local_generators (S : Finset (Place K)) :
    ∃ s : Finset Kˣ, s.card ≤ NumberField.Units.rank K + S.card ∧
      ∀ x : Kˣ, (∀ v : Place K, v ∉ S → ord v x = 0) →
        ∃ m : ℕ, 0 < m ∧ x ^ m ∈ Subgroup.closure (s : Set Kˣ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs, h⟩ := ordinary_generators K
    exact ⟨s, by simpa using hs, fun x hx => h x fun v => hx v (Finset.notMem_empty v)⟩
  | @insert v S hv ih =>
    obtain ⟨s, hs, h⟩ := ih
    rw [Finset.card_insert_of_notMem hv]
    by_cases hex : ∃ y : Kˣ, (∀ w : Place K, w ∉ insert v S → ord w y = 0) ∧ ord v y ≠ 0
    · obtain ⟨y, hy, hv'⟩ := hex
      refine ⟨insert y s, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro x hx
      let a := ((ord v y) ^ 2).toNat
      let b := -(ord v y) * ord v x
      have ha : 0 < (ord v y) ^ 2 := sq_pos_of_ne_zero hv'
      have ha' : (a : ℤ) = (ord v y) ^ 2 := Int.toNat_of_nonneg ha.le
      have hz (w : Place K) (hw : w ∉ S) : ord w (x ^ a * y ^ b) = 0 := by
        rw [ord_cancel]
        by_cases h' : w = v
        · subst w
          rw [ha']
          unfold b
          ring
        · have hn : w ∉ insert v S := by simp [h', hw]
          rw [hx w hn, hy w hn, mul_zero, mul_zero, zero_add]
      obtain ⟨m, hm, hz'⟩ := h _ hz
      refine ⟨a * m, Nat.mul_pos (by omega) hm, ?_⟩
      let H := Subgroup.closure (↑(insert y s : Finset Kˣ) : Set Kˣ)
      have hyH : y ∈ H := Subgroup.subset_closure (Finset.mem_insert_self _ _)
      have hle : Subgroup.closure (s : Set Kˣ) ≤ H :=
        Subgroup.closure_mono (by exact_mod_cast Finset.subset_insert y s)
      rw [mul_pow] at hz'
      rw [pow_mul]
      simpa only [mul_div_cancel_right] using H.div_mem (hle hz') (H.pow_mem (H.zpow_mem hyH b) m)
    · refine ⟨s, by omega, ?_⟩
      intro x hx
      apply h
      intro w hw
      by_cases h' : w = v
      · subst w
        exact of_not_not fun hn => hex ⟨x, hx, hn⟩
      · exact hx w (by simp [h', hw])

-- At most two places of a quadratic field occur above each rational prime.
private lemma support_bound (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (n : ℕ) (hn : n ≠ 0) :
    ∃ S : Finset (Place K), S.card ≤ 2 * n.primeFactors.card ∧
      ∀ v : Place K, v ∉ S → v.valuation K (n : K) = 1 := by
  classical
  let I := fun p : ℕ => Ideal.span ({(p : ℤ)} : Set ℤ)
  have prime (p : ℕ) (hp : p ∈ n.primeFactors) : I p ≠ ⊥ ∧ (I p).IsMaximal := by
    have hpz := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)
    have h0 : I p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpz.ne_zero
    exact ⟨h0, ((Ideal.span_singleton_prime hpz.ne_zero).mpr hpz).isMaximal h0⟩
  let F := fun p => IsDedekindDomain.primesOverFinset (I p) (𝓞 K)
  let T := n.primeFactors.biUnion F
  have hT : T.card ≤ 2 * n.primeFactors.card := by
    refine Finset.card_biUnion_le.trans ?_
    have hF (p : ℕ) (hp : p ∈ n.primeFactors) : (F p).card ≤ 2 := by
      obtain ⟨hp0, hmax⟩ := prime p hp
      let _ : Fintype ((I p).primesOver (𝓞 K)) := Fintype.ofFinite _
      unfold F
      rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0,
        ← Set.fintypeCard_eq_ncard, ← hd, ← RingOfIntegers.rank,
        ← Ideal.sum_ramification_inertia_eq_finrank (I p)]
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro q _
      have : q.val.IsPrime := q.property.1
      exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
    simpa only [smul_eq_mul, mul_comm] using
      Finset.sum_le_card_nsmul n.primeFactors (fun p => (F p).card) 2 hF
  let S := T.preimage (asIdeal (R := 𝓞 K)) asIdeal_injective.injOn
  have hS : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn asIdeal (fun _ h => Finset.mem_preimage.mp h)
      asIdeal_injective.injOn
  refine ⟨S, hS.trans hT, ?_⟩
  intro v hv
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem]
  intro h
  apply hv
  apply Finset.mem_preimage.mpr
  have hn' : ∏ p ∈ n.primeFactors, (p : 𝓞 K) ^ n.factorization p ∈ v.asIdeal := by
    have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    have he' := congrArg (fun a : ℕ => (a : 𝓞 K)) he
    push_cast at he'
    rwa [he']
  obtain ⟨p, hp, hp'⟩ := Ideal.IsPrime.prod_mem_iff.mp hn'
  obtain ⟨hp0, hmax⟩ := prime p hp
  refine Finset.mem_biUnion.mpr ⟨p, hp, (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mpr ?_⟩
  refine ⟨v.isPrime, (Ideal.liesOver_iff _ _).mpr ?_⟩
  apply hmax.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (v.asIdeal.under ℤ).IsPrime))
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
  simpa using v.isPrime.mem_of_pow_mem (n.factorization p) hp'

private lemma integral_outside (f : K →ₐ[ℚ] ℝ) (w : K) (D n : ℕ)
    (hw : w ^ 2 = (D : K)) (hf : f w = Real.sqrt (D : ℝ))
    (v : Place K) (hn : v.valuation K (n : K) = 1)
    (x : K) (hx : f x ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)) :
    v.valuation K x ≤ 1 := by
  let V := v.valuation K
  let A := V.valuationSubring.toSubring
  have hw' : w ∈ A := by
    change w ∈ V.valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    by_contra! h
    have h' := one_lt_pow₀ h (show (2 : ℕ) ≠ 0 by decide)
    rw [← map_pow, hw] at h'
    exact h'.not_ge ((V.mem_valuationSubring_iff _).mp (natCast_mem A D))
  have hn' : (n : K)⁻¹ ∈ A := by
    change (n : K)⁻¹ ∈ V.valuationSubring
    rw [Valuation.mem_valuationSubring_iff, Valuation.map_inv, show V n = 1 from hn, inv_one]
  have le : Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) ≤
      A.map f.toRingHom := by
    apply Subring.closure_le.mpr
    rintro z (rfl | hz)
    · exact ⟨w, hw', hf⟩
    · rw [Set.mem_singleton_iff] at hz
      exact ⟨(n : K)⁻¹, hn', by simp [hz]⟩
  obtain ⟨y, hy, he⟩ := le hx
  have hyx : y = x := f.injective he
  exact (V.mem_valuationSubring_iff _).mp (hyx ▸ hy : x ∈ A)

private lemma unit_outside (f : K →ₐ[ℚ] ℝ) (w : K) (D n : ℕ)
    (hw : w ^ 2 = (D : K)) (hf : f w = Real.sqrt (D : ℝ))
    (v : Place K) (hn : v.valuation K (n : K) = 1) (x : Kˣ)
    (hx : f x ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ))
    (hi : (f x)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)) :
    ord v x = 0 := by
  rw [ord_zero_iff]
  refine le_antisymm (integral_outside f w D n hw hf v hn _ hx) ?_
  have h := integral_outside f w D n hw hf v hn (x : K)⁻¹ (by rwa [map_inv₀])
  have h0 := (v.valuation K).ne_zero_iff.mpr x.ne_zero
  rw [Valuation.map_inv] at h
  exact (inv_le_one₀ (pos_of_ne_zero h0)).mp h

private lemma generators (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (n : ℕ) (hn : n ≠ 0)
    (F : Kˣ →* ℝˣ × ℝˣ) :
    ∃ g : Fin (1 + 2 * n.primeFactors.card) → ℝˣ × ℝˣ,
      ∀ x : Kˣ, (∀ v : Place K, v.valuation K (n : K) = 1 → ord v x = 0) →
        ∃ m : ℕ, 0 < m ∧ F x ^ m ∈ Subgroup.closure (Set.range g) := by
  classical
  obtain ⟨S, hS, hsupp⟩ := support_bound K hd n hn
  obtain ⟨s, hs, hgen⟩ := local_generators S
  have hrank : NumberField.Units.rank K ≤ 1 := by
    unfold NumberField.Units.rank
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hsize : s.card ≤ 1 + 2 * n.primeFactors.card := by omega
  let e := s.equivFin.toEmbedding.trans (Fin.castLEEmb hsize)
  let g := Function.extend e (fun i : s => F i.val) (fun _ => 1)
  refine ⟨g, ?_⟩
  intro x hx
  obtain ⟨m, hm, hpow⟩ := hgen x fun v hv => hx v (hsupp v hv)
  refine ⟨m, hm, ?_⟩
  rw [← map_pow]
  have hmap : F (x ^ m) ∈ (Subgroup.closure (s : Set Kˣ)).map F :=
    ⟨_, hpow, rfl⟩
  rw [MonoidHom.map_closure] at hmap
  refine Subgroup.closure_mono ?_ hmap
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨e ⟨y, hy⟩, e.injective.extend_apply _ _ _⟩

-- Use the same unit at the two real embeddings. Taking the generators
-- independently at each embedding would double the bound.
private lemma conjugates (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (D n : ℕ) (hn : n ≠ 0)
    (w : K) (hw : w ^ 2 = (D : K)) (f h : K →ₐ[ℚ] ℝ)
    (hf : f w = Real.sqrt (D : ℝ)) (hh : h w = -Real.sqrt (D : ℝ)) :
    ∃ g : Fin (1 + 2 * n.primeFactors.card) → ℝˣ × ℝˣ,
      ∀ (p : ℝ × ℝ), p.1 ≠ 0 →
        p.1 ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) →
        p.1⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) →
        ∀ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) →
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ) →
          p.1 + p.2 = 1 ∧ ∃ z : ℝˣ × ℝˣ, ((z.1 : ℝ), (z.2 : ℝ)) = p ∧
            ∃ m : ℕ, 0 < m ∧ z ^ m ∈ Subgroup.closure (Set.range g) := by
  let F := (Units.map f.toRingHom.toMonoidHom).prod (Units.map h.toRingHom.toMonoidHom)
  obtain ⟨g, hg⟩ := generators K hd n hn F
  refine ⟨g, ?_⟩
  intro p hp hr hi t ha hb
  let a : K := 1 / 2 + (t : K) * w
  have hfa : f a = p.1 := by simp [a, hf, ha, map_ofNat]
  have hha : h a = p.2 := by simp [a, hh, hb, sub_eq_add_neg, map_ofNat]
  have ha0 : a ≠ 0 := fun he => hp (hfa.symm.trans (by rw [he, map_zero]))
  let x := Units.mk0 a ha0
  refine ⟨by rw [ha, hb]; ring, F x, Prod.ext hfa hha, hg x ?_⟩
  intro v hv
  apply unit_outside f w D n hw hf v hv
  · change f a ∈ _
    rwa [hfa]
  · change (f a)⁻¹ ∈ _
    rwa [hfa]

end

end PellUnitRank

open PellUnitRank

theorem OMA.solution : OMA.R_mo_507680_R1.H1 := by
  intro D n _ hD hn
  let _ : Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r) := by
    constructor
    intro r he
    apply hD
    apply Rat.isSquare_natCast_iff.mp
    exact ⟨r, by simpa [pow_two] using he.symm⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let w : K := QuadraticAlgebra.omega
  have hw : w ^ 2 = (D : K) := by
    rw [pow_two, show w * w = _ from QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  let emb (r : ℝ) (hr : r ^ 2 = (D : ℝ)) : K →ₐ[ℚ] ℝ :=
    QuadraticAlgebra.lift ⟨r, by simp [Algebra.smul_def, ← pow_two, hr]⟩
  have he (r : ℝ) (hr : r ^ 2 = (D : ℝ)) : emb r hr w = r := by
    change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • r = r
    simp
  have hpos := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D)
  have hneg : (-Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := by rwa [neg_sq]
  obtain ⟨g, hg⟩ := conjugates K (QuadraticAlgebra.finrank_eq_two _ _) D n hn w hw
    (emb _ hpos) (emb _ hneg) (he _ hpos) (he _ hneg)
  refine ⟨g, ?_⟩
  rintro p ⟨hp, _, hr, _, hi, _, t, ha, hb⟩
  exact hg p hp hr hi t ha hb
