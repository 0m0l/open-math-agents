import OMAStatements.S_mo_209129

-- Problem: Algebraic integers with conjugates of fixed norm
-- Upstream: formal-conjectures statements/mo-209129.lean:0 (declaration OMA.S_mo_209129.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Arod19Aux_mo_209129

open Polynomial OMA.S_mo_209129

/-- Every finite subfield K₀ of ℂ of degree k dividing d > 0 extends to a subfield K of ℂ of degree d. -/
lemma exists_intermediateField_finrank (K₀ : IntermediateField ℚ ℂ)
    (k d : ℕ) (hk : Module.finrank ℚ K₀ = k) (hd : 0 < d) (hkd : k ∣ d) :
    ∃ K : IntermediateField ℚ ℂ, K₀ ≤ K ∧ Module.finrank ℚ K = d := by
  have hk_pos : 0 < k := by
    rcases hkd with ⟨r, hr⟩
    by_contra hk0
    have : k = 0 := by omega
    rw [this, zero_mul] at hr
    omega
  set r := d / k
  have hkr : k * r = d := Nat.mul_div_cancel' hkd
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
    rw [hr0, mul_zero] at hkr
    omega
  by_cases hr1 : r = 1
  · refine ⟨K₀, le_rfl, ?_⟩
    rw [hk, ← hkr, hr1, mul_one]
  have hr2 : 2 ≤ r := by omega
  have : FiniteDimensional ℚ K₀ := Module.finite_of_finrank_pos (by omega)
  have : NumberField K₀ := ⟨⟩
  let 𝒪 := NumberField.RingOfIntegers K₀
  have h2ne0 : (2 : 𝒪) ≠ 0 := by norm_num
  have h2notUnit : ¬ IsUnit (2 : 𝒪) := by
    intro hu
    rcases hu.exists_right_inv with ⟨u, hu2⟩
    have hval : algebraMap 𝒪 K₀ (2 : 𝒪) * algebraMap 𝒪 K₀ u = 1 := by
      rw [← map_mul, hu2, map_one]
    have h2K : algebraMap 𝒪 K₀ (2 : 𝒪) = (2 : K₀) := map_ofNat (algebraMap 𝒪 K₀) 2
    rw [h2K] at hval
    have hu_eq : (u : K₀) = (2 : K₀)⁻¹ := eq_inv_of_mul_eq_one_right hval
    have hint_u : IsIntegral ℤ (u : K₀) := u.2
    rw [hu_eq] at hint_u
    have hq : IsIntegral ℤ ((2 : ℚ)⁻¹) := by
      have hmap : algebraMap ℚ K₀ ((2 : ℚ)⁻¹) = (2 : K₀)⁻¹ := by simp
      rw [← hmap] at hint_u
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K₀).injective).mp hint_u
    rw [IsIntegrallyClosed.isIntegral_iff] at hq
    rcases hq with ⟨m, hm⟩
    have hm2 : (2 : ℚ) * (m : ℚ) = 1 := by
      have : (m : ℚ) = (2 : ℚ)⁻¹ := hm
      rw [this]
      norm_num
    have hmint : (2 : ℤ) * m = 1 := by exact_mod_cast hm2
    omega
  have hspan_ne_top : Ideal.span ({(2 : 𝒪)} : Set 𝒪) ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact h2notUnit
  obtain ⟨P, hPmax, h2leP⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  have hPne0 : P ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : 𝒪) ∈ P := h2leP (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at h2mem
    exact h2ne0 h2mem
  have hP2_lt : P ^ 2 < P := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) ?_
    intro heq
    have h1 : P * P = P * ⊤ := by rw [sq] at heq; simpa using heq
    have hPtop : P = ⊤ := mul_left_cancel₀ hPne0 h1
    exact hPmax.ne_top hPtop
  obtain ⟨π, hπP, hπnotP2⟩ : ∃ π ∈ P, π ∉ P ^ 2 := SetLike.exists_of_lt hP2_lt
  let f : Polynomial 𝒪 := Polynomial.X ^ r - Polynomial.C π
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C π (by omega)
  have hf_deg : f.natDegree = r := Polynomial.natDegree_X_pow_sub_C
  have hf_deg_wb : f.degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
  have hf_irr : Irreducible f := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hPmax.isPrime
    · rw [hf_mon.leadingCoeff]
      intro h1
      exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · intro i hi
      have hi' : i < r := by
        rw [hf_deg_wb] at hi
        exact WithBot.coe_lt_coe.mp hi
      simp only [f, coeff_sub, coeff_X_pow, coeff_C]
      have hne : i ≠ r := by omega
      simp only [hne, ↓reduceIte, zero_sub]
      by_cases hi0 : i = 0
      · subst hi0; simp [P.neg_mem hπP]
      · simp [hi0, P.zero_mem]
    · rw [hf_deg_wb]
      exact WithBot.coe_lt_coe.mpr hr_pos
    · simp only [f, coeff_sub, coeff_X_pow, coeff_C]
      have h0r : (0 : ℕ) ≠ r := by omega
      simp only [h0r, ↓reduceIte, zero_sub, ↓reduceIte]
      intro hneg
      have hmem : -(-π) ∈ P ^ 2 := (P ^ 2).neg_mem hneg
      rw [neg_neg] at hmem
      exact hπnotP2 hmem
    · exact hf_mon.isPrimitive
  let g : Polynomial K₀ := f.map (algebraMap 𝒪 K₀)
  have hg_mon : g.Monic := hf_mon.map _
  have hg_deg : g.natDegree = r := by
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪 K₀), hf_deg]
  have hg_irr : Irreducible g :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hf_mon).mp hf_irr
  have hgℂ_deg : (g.map (algebraMap K₀ ℂ)).natDegree = r := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K₀ ℂ).injective, hg_deg]
  have hgℂ_ne_zero : (g.map (algebraMap K₀ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h; rw [h, natDegree_zero] at hgℂ_deg; omega),
      hgℂ_deg]
    exact_mod_cast (show r ≠ 0 by omega)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (g.map (algebraMap K₀ ℂ)) hgℂ_ne_zero
  have hβ_aeval : Polynomial.aeval β g = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hβ
  have hmin : minpoly K₀ β = g := (minpoly.eq_of_irreducible_of_monic hg_irr hβ_aeval hg_mon).symm
  have hβ_int : IsIntegral K₀ β := ⟨g, hg_mon, hβ_aeval⟩
  let L : IntermediateField K₀ ℂ := IntermediateField.adjoin K₀ ({β} : Set ℂ)
  have hL_rank : Module.finrank K₀ L = r := by
    rw [IntermediateField.adjoin.finrank hβ_int, hmin, hg_deg]
  let K : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  refine ⟨K, ?_, ?_⟩
  · intro x hx
    change x ∈ L
    have hmem : algebraMap K₀ ℂ ⟨x, hx⟩ ∈ L := L.algebraMap_mem ⟨x, hx⟩
    exact hmem
  · have hmul := Module.finrank_mul_finrank ℚ K₀ L
    change Module.finrank ℚ L = d
    rw [← hmul, hk, hL_rank, hkr]

lemma natDegree_prod_X_sub_C_le (t : Multiset ℂ) :
    (t.map (fun u => Polynomial.X - Polynomial.C u)).prod.natDegree ≤ t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons u s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    calc ((Polynomial.X - Polynomial.C u) * (s.map (fun v => Polynomial.X - Polynomial.C v)).prod).natDegree
        ≤ (Polynomial.X - Polynomial.C u).natDegree +
            (s.map (fun v => Polynomial.X - Polynomial.C v)).prod.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := add_le_add (by simp) ih
      _ = s.card + 1 := add_comm _ _

/-- Elementary Viète coefficient bound by induction on the multiset of complex roots. -/
lemma norm_coeff_prod_X_sub_C_le (n : ℕ) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, ‖w‖ = (n : ℝ)) :
    ∀ i : ℕ, ‖(s.map (fun w => Polynomial.X - Polynomial.C w)).prod.coeff i‖ ≤
      (n : ℝ) ^ (s.card - i) * (s.card.choose i : ℝ) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.zero_sub,
      pow_zero, one_mul]
    cases i with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one]
  | @cons w t ih =>
    have hw : ‖w‖ = (n : ℝ) := hs w (Multiset.mem_cons_self w t)
    have ht : ∀ u ∈ t, ‖u‖ = (n : ℝ) := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    have ih' := ih ht
    set P : Polynomial ℂ := (t.map (fun u => Polynomial.X - Polynomial.C u)).prod
    have hP_deg : P.natDegree ≤ t.card := natDegree_prod_X_sub_C_le t
    intro i
    have hprod : ((w ::ₘ t).map (fun u => Polynomial.X - Polynomial.C u)).prod =
        (Polynomial.X - Polynomial.C w) * P := by
      simp [P]
    rw [hprod, Multiset.card_cons]
    cases i with
    | zero =>
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hcoeff : ((Polynomial.X - Polynomial.C w) * P).coeff 0 = -w * P.coeff 0 := by
        simp [sub_mul]
      rw [hcoeff, norm_mul, norm_neg, hw]
      have h0 := ih' 0
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
      calc (n : ℝ) * ‖P.coeff 0‖ ≤ (n : ℝ) * (n : ℝ) ^ t.card :=
            mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ (t.card + 1) := by rw [pow_succ']
    | succ j =>
      have hcoeff : ((Polynomial.X - Polynomial.C w) * P).coeff (j + 1) =
          P.coeff j - w * P.coeff (j + 1) := by
        simp [sub_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hcoeff]
      by_cases hj : j + 1 ≤ t.card
      · have h1 := ih' j
        have h2 := ih' (j + 1)
        have hpow : (n : ℝ) * (n : ℝ) ^ (t.card - (j + 1)) = (n : ℝ) ^ (t.card - j) := by
          rw [← pow_succ']
          congr 1
          omega
        calc ‖P.coeff j - w * P.coeff (j + 1)‖
            ≤ ‖P.coeff j‖ + ‖w * P.coeff (j + 1)‖ := norm_sub_le _ _
          _ = ‖P.coeff j‖ + (n : ℝ) * ‖P.coeff (j + 1)‖ := by rw [norm_mul, hw]
          _ ≤ (n : ℝ) ^ (t.card - j) * (t.card.choose j : ℝ) +
                (n : ℝ) * ((n : ℝ) ^ (t.card - (j + 1)) * (t.card.choose (j + 1) : ℝ)) := by
              gcongr
          _ = (n : ℝ) ^ (t.card - j) * ((t.card.choose j : ℝ) + (t.card.choose (j + 1) : ℝ)) := by
              rw [← mul_assoc, hpow]; ring
          _ = (n : ℝ) ^ (t.card + 1 - (j + 1)) * ((t.card + 1).choose (j + 1) : ℝ) := by
              rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
      · have hP_zero : P.coeff (j + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hP_zero, mul_zero, sub_zero]
        by_cases hjeq : j = t.card
        · subst hjeq
          have h1 := ih' t.card
          simpa using h1
        · have hP_zero' : P.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hP_zero', norm_zero]
          positivity

/-- A monic integer polynomial of degree k whose complex roots all have norm n lies in the image of coefficientBox. -/
lemma mem_image_coefficientBox {p : Polynomial ℤ} {n k : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = k)
    (hroots : ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ)) :
    p ∈ (coefficientBox n k).image (Polynomial.ofFn (k + 1)) := by
  rw [Finset.mem_image]
  refine ⟨fun i : Fin (k + 1) => p.coeff i.val, ?_, ?_⟩
  · rw [coefficientBox, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_image, Finset.mem_range]
    set b : ℕ := n ^ (k - i.val) * k.choose i.val
    have hpℂ_mon : (p.map (algebraMap ℤ ℂ)).Monic := hmon.map _
    have hpℂ_deg : (p.map (algebraMap ℤ ℂ)).natDegree = k := by
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ), hdeg]
    have hsplit : (p.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    have hcard : (p.aroots ℂ).card = k := by
      rw [← hpℂ_deg]
      exact (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
    have hprod : p.map (algebraMap ℤ ℂ) =
        ((p.aroots ℂ).map (fun w => Polynomial.X - Polynomial.C w)).prod := by
      have hcard' : (p.map (algebraMap ℤ ℂ)).roots.card = (p.map (algebraMap ℤ ℂ)).natDegree := by
        rw [hpℂ_deg]; exact hcard
      exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpℂ_mon hcard').symm
    have hbound_real : ‖((p.coeff i.val : ℤ) : ℂ)‖ ≤ (b : ℝ) := by
      have hc : ((p.coeff i.val : ℤ) : ℂ) = (p.map (algebraMap ℤ ℂ)).coeff i.val := by
        simp [Polynomial.coeff_map]
      rw [hc, hprod]
      have hle := norm_coeff_prod_X_sub_C_le n (p.aroots ℂ) hroots i.val
      rw [hcard] at hle
      simpa [b, Nat.cast_mul, Nat.cast_pow] using hle
    have habs_real : |(p.coeff i.val : ℝ)| ≤ (b : ℝ) := by
      simpa [Complex.norm_intCast] using hbound_real
    have habs_int : |p.coeff i.val| ≤ (b : ℤ) := by exact_mod_cast habs_real
    have hlo : -(b : ℤ) ≤ p.coeff i.val := (abs_le.mp habs_int).1
    have hhi : p.coeff i.val ≤ (b : ℤ) := (abs_le.mp habs_int).2
    refine ⟨(p.coeff i.val + (b : ℤ)).toNat, ?_, ?_⟩
    · omega
    · omega
  · ext m
    by_cases hm : m < k + 1
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hm]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma aroots_map_int_rat (p : Polynomial ℤ) :
    (p.map (algebraMap ℤ ℚ)).aroots ℂ = p.aroots ℂ := by
  simp [Polynomial.aroots, Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ ℂ]

/-- Part 1: Q n d = enumerate n d for positive n, d. -/
lemma part1 (n d : ℕ) (_hn : 0 < n) (hd : 0 < d) :
    Q n d = (enumerate n d : Set ℂ) := by
  ext z
  simp only [Q, Set.mem_ofPred_eq, Finset.mem_coe, enumerate, Finset.mem_biUnion,
    Nat.mem_divisors, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hint, ⟨K, hzK, hKrank⟩, hnorm⟩
    let p : Polynomial ℤ := minpoly ℤ z
    have hp_mon : p.Monic := minpoly.monic hint
    have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z := by
      simpa [p] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
    have hp_irr : Irreducible (p.map (algebraMap ℤ ℚ)) := by
      rw [hp_map]
      exact minpoly.irreducible (hint.tower_top)
    set k := p.natDegree
    have hk_eq : k = (minpoly ℚ z).natDegree := by
      rw [← hp_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_le : K₀ ≤ K := IntermediateField.adjoin_le_iff.mpr (by simpa using hzK)
    have hK₀_rank : Module.finrank ℚ K₀ = k := by
      rw [IntermediateField.adjoin.finrank hint.tower_top, hk_eq]
    have hkd : k ∣ d := by
      rw [← hKrank, ← hK₀_rank]
      exact IntermediateField.finrank_dvd_of_le_right hK₀_le
    have hproots : p.aroots ℂ = (minpoly ℚ z).aroots ℂ := by
      rw [← hp_map, aroots_map_int_rat]
    have hpnorm : ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ) := by
      rw [hproots]; exact hnorm
    refine ⟨k, ⟨hkd, by omega⟩, p, ⟨mem_image_coefficientBox hp_mon rfl hpnorm,
      hp_mon, rfl, hp_irr, hpnorm⟩, ?_⟩
    rw [Polynomial.mem_aroots]
    refine ⟨hp_mon.ne_zero, ?_⟩
    exact minpoly.aeval ℤ z
  · rintro ⟨k, ⟨hkd, _⟩, p, ⟨_, hp_mon, hp_deg, hp_irr, hp_norm⟩, hz_root⟩
    have hz_aeval : Polynomial.aeval z p = 0 := (Polynomial.mem_aroots.mp hz_root).2
    have hint : IsIntegral ℤ z := ⟨p, hp_mon, hz_aeval⟩
    have hq_aeval : Polynomial.aeval z (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact hz_aeval
    have hmin : minpoly ℚ z = p.map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hp_irr hq_aeval (hp_mon.map _)).symm
    have hroots_eq : (minpoly ℚ z).aroots ℂ = p.aroots ℂ := by
      rw [hmin, aroots_map_int_rat]
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_rank : Module.finrank ℚ K₀ = k := by
      rw [IntermediateField.adjoin.finrank hint.tower_top, hmin,
        Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hp_deg]
    obtain ⟨K, hK₀_le, hK_rank⟩ := exists_intermediateField_finrank K₀ k d hK₀_rank hd hkd
    refine ⟨hint, ⟨K, hK₀_le (IntermediateField.mem_adjoin_simple_self ℚ z), hK_rank⟩, ?_⟩
    rw [hroots_eq]
    exact hp_norm

/-- Every conjugate of z^j is the j-th power of a conjugate of z. -/
lemma pow_mem_Q_one {d : ℕ} {z : ℂ} (hz : z ∈ Q 1 d) (j : ℕ) : z ^ j ∈ Q 1 d := by
  rcases hz with ⟨hint, ⟨K, hzK, hKrank⟩, hnorm⟩
  refine ⟨hint.pow j, ⟨K, K.pow_mem hzK j, hKrank⟩, ?_⟩
  intro w hw
  have hint_q : IsIntegral ℚ z := hint.tower_top
  have hint_qj : IsIntegral ℚ (z ^ j) := (hint.pow j).tower_top
  have hw_aeval : Polynomial.aeval w (minpoly ℚ (z ^ j)) = 0 := (Polynomial.mem_aroots.mp hw).2
  have hint_w : IsIntegral ℚ w := ⟨minpoly ℚ (z ^ j), minpoly.monic hint_qj, hw_aeval⟩
  have hmin_eq : minpoly ℚ (z ^ j) = minpoly ℚ w :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint_qj) hw_aeval (minpoly.monic hint_qj)
  let L1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z ^ j} : Set ℂ)
  let L2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({w} : Set ℂ)
  let pb1 := IntermediateField.adjoin.powerBasis hint_qj
  let pb2 := IntermediateField.adjoin.powerBasis hint_w
  have hpb_min : minpoly ℚ pb1.gen = minpoly ℚ pb2.gen := by
    have h1 : minpoly ℚ (L1.val pb1.gen) = minpoly ℚ pb1.gen :=
      minpoly.algHom_eq L1.val L1.val.injective pb1.gen
    have h2 : minpoly ℚ (L2.val pb2.gen) = minpoly ℚ pb2.gen :=
      minpoly.algHom_eq L2.val L2.val.injective pb2.gen
    rw [← h1, ← h2]
    exact hmin_eq
  let σ₀ : L1 ≃ₐ[ℚ] L2 := pb1.equivOfMinpoly pb2 hpb_min
  let φ : L1 →ₐ[ℚ] ℂ := L2.val.comp σ₀.toAlgHom
  have hφ_gen : φ ⟨z ^ j, IntermediateField.mem_adjoin_simple_self ℚ (z ^ j)⟩ = w := by
    have h1 : σ₀ pb1.gen = pb2.gen := pb1.equivOfMinpoly_gen pb2 hpb_min
    have h2 : L2.val (σ₀ pb1.gen) = L2.val pb2.gen := congrArg L2.val h1
    change L2.val (σ₀ pb1.gen) = w
    rw [h2]
    rfl
  have hint_L1 : IsIntegral L1 z := hint_q.tower_top
  let q : Polynomial L1 := minpoly L1 z
  have hq_mon : q.Monic := minpoly.monic hint_L1
  have hq_deg_pos : 0 < q.natDegree := minpoly.natDegree_pos hint_L1
  let qℂ : Polynomial ℂ := q.map φ.toRingHom
  have hqℂ_mon : qℂ.Monic := hq_mon.map φ.toRingHom
  have hqℂ_deg_ne0 : qℂ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hqℂ_mon.ne_zero, hq_mon.natDegree_map φ.toRingHom]
    exact_mod_cast hq_deg_pos.ne'
  obtain ⟨z', hz'_root⟩ := IsAlgClosed.exists_root qℂ hqℂ_deg_ne0
  have hz'_mem : z' ∈ (minpoly ℚ z).aroots ℂ := by
    have hdiv1 : q ∣ (minpoly ℚ z).map (algebraMap ℚ L1) :=
      minpoly.dvd L1 z (by rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ℚ z)
    rcases hdiv1 with ⟨u1, hu1⟩
    have hmap1 : (minpoly ℚ z).map (algebraMap ℚ ℂ) = qℂ * u1.map φ.toRingHom := by
      have hcomp : φ.toRingHom.comp (algebraMap ℚ L1) = algebraMap ℚ ℂ := φ.comp_algebraMap
      calc (minpoly ℚ z).map (algebraMap ℚ ℂ)
          = ((minpoly ℚ z).map (algebraMap ℚ L1)).map φ.toRingHom := by
              rw [Polynomial.map_map, hcomp]
        _ = (q * u1).map φ.toRingHom := by rw [hu1]
        _ = qℂ * u1.map φ.toRingHom := Polynomial.map_mul φ.toRingHom
    have haeval : Polynomial.aeval z' (minpoly ℚ z) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap1, Polynomial.eval_mul,
        hz'_root.eq_zero, zero_mul]
    rw [Polynomial.mem_aroots]
    exact ⟨(minpoly.monic hint_q).ne_zero, haeval⟩
  have hpow_eq : z' ^ j = w := by
    let r : Polynomial L1 :=
      Polynomial.X ^ j - Polynomial.C ⟨z ^ j, IntermediateField.mem_adjoin_simple_self ℚ (z ^ j)⟩
    have hr_aeval : Polynomial.aeval z r = 0 := by
      simp [r]
    have hdiv2 : q ∣ r := minpoly.dvd L1 z hr_aeval
    rcases hdiv2 with ⟨u2, hu2⟩
    have hmap2 : Polynomial.X ^ j - Polynomial.C w = qℂ * u2.map φ.toRingHom := by
      have hr_map : r.map φ.toRingHom = Polynomial.X ^ j - Polynomial.C w := by
        simp [r, hφ_gen]
      calc Polynomial.X ^ j - Polynomial.C w = r.map φ.toRingHom := hr_map.symm
        _ = (q * u2).map φ.toRingHom := by rw [hu2]
        _ = qℂ * u2.map φ.toRingHom := Polynomial.map_mul φ.toRingHom
    have heval : z' ^ j - w = 0 := by
      have h0 : Polynomial.eval z' (Polynomial.X ^ j - Polynomial.C w) = 0 := by
        rw [hmap2, Polynomial.eval_mul, hz'_root.eq_zero, zero_mul]
      simpa using h0
    exact sub_eq_zero.mp heval
  have hz'_norm : ‖z'‖ = 1 := by simpa using hnorm z' hz'_mem
  rw [← hpow_eq, norm_pow, hz'_norm, one_pow]
  simp

/-- Part 2: Q 1 d consists of primitive m-th roots of unity with φ(m) ∣ d. -/
lemma part2 (d : ℕ) (hd : 0 < d) (z : ℂ) :
    z ∈ Q 1 d ↔ ∃ m : ℕ, 0 < m ∧ m.totient ∣ d ∧ IsPrimitiveRoot z m := by
  constructor
  · intro hz
    have hpow_mem : ∀ j : ℕ, z ^ j ∈ (enumerate 1 d : Set ℂ) := fun j => by
      rw [← part1 1 d Nat.one_pos hd]
      exact pow_mem_Q_one hz j
    have hfin : ((enumerate 1 d : Set ℂ)).Finite := (enumerate 1 d).finite_toSet
    have hnotinj : ¬ Function.Injective (fun j : ℕ => z ^ j) := by
      intro hinj
      exact Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.mpr hpow_mem))
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
    have hz_ne0 : z ≠ 0 := by
      rcases hz with ⟨hint, _, hnorm⟩
      have hz_mem : z ∈ (minpoly ℚ z).aroots ℂ := by
        rw [Polynomial.mem_aroots]
        exact ⟨(minpoly.monic hint.tower_top).ne_zero, minpoly.aeval ℚ z⟩
      have h1 : ‖z‖ = 1 := by simpa using hnorm z hz_mem
      intro h0
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hfinord : IsOfFinOrder z := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, by omega, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero i hz_ne0)
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hij_eq]
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨i - j, by omega, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero j hz_ne0)
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, hij_eq]
    let m := orderOf z
    have hm_pos : 0 < m := orderOf_pos_iff.mpr hfinord
    have hprim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
    have hmin_cyc : minpoly ℚ z = Polynomial.cyclotomic m ℚ := by
      have hirr := Polynomial.cyclotomic.irreducible_rat hm_pos
      have hmon := Polynomial.cyclotomic.monic m ℚ
      have haeval : Polynomial.aeval z (Polynomial.cyclotomic m ℚ) = 0 := by
        have := hprim.isRoot_cyclotomic hm_pos
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          Polynomial.map_cyclotomic] using this
      exact (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
    rcases hz with ⟨hint, ⟨K, hzK, hKrank⟩, _⟩
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_le : K₀ ≤ K := IntermediateField.adjoin_le_iff.mpr (by simpa using hzK)
    have hK₀_rank : Module.finrank ℚ K₀ = m.totient := by
      rw [IntermediateField.adjoin.finrank hint.tower_top, hmin_cyc, Polynomial.natDegree_cyclotomic]
    have hdvd : m.totient ∣ d := by
      rw [← hKrank, ← hK₀_rank]
      exact IntermediateField.finrank_dvd_of_le_right hK₀_le
    exact ⟨m, hm_pos, hdvd, hprim⟩
  · rintro ⟨m, hm_pos, hdvd, hprim⟩
    have hint : IsIntegral ℤ z := by
      refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
      simp [hprim.pow_eq_one]
    have hmin_cyc : minpoly ℚ z = Polynomial.cyclotomic m ℚ := by
      have hirr := Polynomial.cyclotomic.irreducible_rat hm_pos
      have hmon := Polynomial.cyclotomic.monic m ℚ
      have haeval : Polynomial.aeval z (Polynomial.cyclotomic m ℚ) = 0 := by
        have := hprim.isRoot_cyclotomic hm_pos
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          Polynomial.map_cyclotomic] using this
      exact (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_rank : Module.finrank ℚ K₀ = m.totient := by
      rw [IntermediateField.adjoin.finrank hint.tower_top, hmin_cyc, Polynomial.natDegree_cyclotomic]
    obtain ⟨K, hK₀_le, hK_rank⟩ := exists_intermediateField_finrank K₀ m.totient d hK₀_rank hd hdvd
    refine ⟨hint, ⟨K, hK₀_le (IntermediateField.mem_adjoin_simple_self ℚ z), hK_rank⟩, ?_⟩
    intro w hw
    have hw_cyc : Polynomial.aeval w (Polynomial.cyclotomic m ℚ) = 0 := by
      rw [← hmin_cyc]
      exact (Polynomial.mem_aroots.mp hw).2
    have hdiv : Polynomial.cyclotomic m ℚ ∣ Polynomial.X ^ m - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ
    rcases hdiv with ⟨q, hq⟩
    have hw_pow : w ^ m = 1 := by
      have h0 : Polynomial.aeval w (Polynomial.X ^ m - 1 : Polynomial ℚ) = 0 := by
        rw [hq, map_mul, hw_cyc, zero_mul]
      simpa [sub_eq_zero] using h0
    have hnorm_pow : ‖w‖ ^ m = 1 := by
      rw [← norm_pow, hw_pow, norm_one]
    have hnorm_eq : ‖w‖ = 1 := by
      nlinarith [(pow_left_inj₀ (norm_nonneg w) zero_le_one (by omega : m ≠ 0)).mp
        (by simpa using hnorm_pow)]
    simpa using hnorm_eq

/-- Part 3: Q n 2 consists of roots of z^2 - t*z + n^2 = 0 with |t| ≤ 2n. -/
lemma part3 (n : ℕ) (hn : 0 < n) (z : ℂ) :
    z ∈ Q n 2 ↔ ∃ t : ℤ, |t| ≤ 2 * (n : ℤ) ∧ z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0 := by
  constructor
  · rintro ⟨hint, ⟨K, hzK, hKrank⟩, hnorm⟩
    let p : Polynomial ℤ := minpoly ℤ z
    have hp_mon : p.Monic := minpoly.monic hint
    have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z := by
      simpa [p] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_le : K₀ ≤ K := IntermediateField.adjoin_le_iff.mpr (by simpa using hzK)
    have hK₀_rank : Module.finrank ℚ K₀ = p.natDegree := by
      rw [IntermediateField.adjoin.finrank hint.tower_top, ← hp_map,
        Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    have hdvd2 : p.natDegree ∣ 2 := by
      rw [← hKrank, ← hK₀_rank]
      exact IntermediateField.finrank_dvd_of_le_right hK₀_le
    have hpos : 0 < p.natDegree := by
      have := minpoly.natDegree_pos (hint.tower_top : IsIntegral ℚ z)
      rw [← hp_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at this
      exact this
    have hz_mem : z ∈ (minpoly ℚ z).aroots ℂ := by
      rw [Polynomial.mem_aroots]
      exact ⟨(minpoly.monic hint.tower_top).ne_zero, minpoly.aeval ℚ z⟩
    have hz_norm : ‖z‖ = (n : ℝ) := hnorm z hz_mem
    have hdeg12 : p.natDegree = 1 ∨ p.natDegree = 2 := by
      have hle : p.natDegree ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      omega
    rcases hdeg12 with hdeg1 | hdeg2
    · have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext i
        cases i with
        | zero => simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
        | succ j =>
          cases j with
          | zero =>
            have hlc : p.coeff 1 = 1 := by rw [← hdeg1]; exact hp_mon.leadingCoeff
            simp only [hlc, Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
            simp
          | succ m =>
            have h0 : p.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp only [h0, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
            simp
      have hz_int : z = -((p.coeff 0 : ℤ) : ℂ) := by
        have h0 : Polynomial.aeval z p = 0 := minpoly.aeval ℤ z
        rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at h0
        exact eq_neg_of_add_eq_zero_left h0
      set a : ℤ := -p.coeff 0
      have hza : z = (a : ℂ) := by simpa [a] using hz_int
      have habs : |a| = (n : ℤ) := by
        have h1 : |(a : ℝ)| = (n : ℝ) := by
          rw [← Complex.norm_intCast, ← hza, hz_norm]
        exact_mod_cast h1
      refine ⟨2 * a, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), habs]
      · rw [hza]
        have ha2 : (a : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
          have h1 : a ^ 2 = (n : ℤ) ^ 2 := by
            rw [← sq_abs, habs]
          exact_mod_cast h1
        push_cast
        rw [← ha2]
        ring
    · have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
          Polynomial.C (p.coeff 0) := by
        ext i
        match i with
        | 0 =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, mul_zero, add_zero]
          simp
        | 1 =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_one, Polynomial.coeff_C_succ, mul_one, add_zero]
          simp
        | 2 =>
          have hlc : p.coeff 2 = 1 := by rw [← hdeg2]; exact hp_mon.leadingCoeff
          simp only [hlc, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
          simp
        | m + 3 =>
          have h0 : p.coeff (m + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [h0, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
          simp
      have hz_aeval : z ^ 2 + (p.coeff 1 : ℂ) * z + (p.coeff 0 : ℂ) = 0 := by
        have h0 : Polynomial.aeval z p = 0 := minpoly.aeval ℤ z
        rw [hp_eq] at h0
        simpa [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using h0
      have hz_im_ne0 : z.im ≠ 0 := by
        intro him0
        have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
        have hre_abs : |z.re| = (n : ℝ) := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz_re, hz_norm]
        have hre_or : z.re = (n : ℝ) ∨ z.re = -(n : ℝ) := (abs_eq (Nat.cast_nonneg n)).mp hre_abs
        rcases hre_or with hre_pos | hre_neg
        · have hz_eq : z = algebraMap ℚ ℂ (n : ℚ) := by
            rw [hz_re, hre_pos]; simp
          have hmin1 : (minpoly ℚ z).natDegree = 1 := by
            rw [hz_eq, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℂ).injective]
            exact Polynomial.natDegree_X_sub_C _
          rw [← hp_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hmin1
          omega
        · have hz_eq : z = algebraMap ℚ ℂ (-(n : ℚ)) := by
            rw [hz_re, hre_neg]; simp
          have hmin1 : (minpoly ℚ z).natDegree = 1 := by
            rw [hz_eq, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℂ).injective]
            exact Polynomial.natDegree_X_sub_C _
          rw [← hp_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hmin1
          omega
      have him_eq : 2 * z.re * z.im + (p.coeff 1 : ℝ) * z.im = 0 := by
        have h := congrArg Complex.im hz_aeval
        simp [sq, mul_comm] at h
        linarith
      have hre_eq : z.re ^ 2 - z.im ^ 2 + (p.coeff 1 : ℝ) * z.re + (p.coeff 0 : ℝ) = 0 := by
        have h := congrArg Complex.re hz_aeval
        simp [sq] at h
        linarith
      have hb_eq : (p.coeff 1 : ℝ) = -2 * z.re := by
        have : (2 * z.re + (p.coeff 1 : ℝ)) * z.im = 0 := by linarith
        have h0 := (mul_eq_zero.mp this).resolve_right hz_im_ne0
        linarith
      have hnorm_sq : z.re ^ 2 + z.im ^ 2 = (n : ℝ) ^ 2 := by
        have := congrArg (fun x : ℝ => x ^ 2) hz_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        linarith
      have hc_eq : (p.coeff 0 : ℝ) = (n : ℝ) ^ 2 := by
        rw [hb_eq] at hre_eq
        nlinarith
      have hc_int : (p.coeff 0 : ℂ) = (n : ℂ) ^ 2 := by
        have h1 : p.coeff 0 = (n : ℤ) ^ 2 := by exact_mod_cast hc_eq
        exact_mod_cast h1
      refine ⟨-p.coeff 1, ?_, ?_⟩
      · have habs_r : |((-p.coeff 1 : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
          push_cast
          rw [hb_eq]
          have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          rw [hz_norm] at hre_le
          rw [show -(-2 * z.re) = 2 * z.re by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        exact_mod_cast habs_r
      · push_cast
        rw [← hc_int]
        linear_combination hz_aeval
  · rintro ⟨t, ht_le, hzeq⟩
    let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C ((n : ℤ) ^ 2)
    have hCX_deg : (Polynomial.C t * Polynomial.X).degree ≤ 1 := by
      calc (Polynomial.C t * Polynomial.X).degree ≤ (Polynomial.C t).degree + Polynomial.X.degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 1 := by norm_num
    have hX2_sub_deg : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · calc (Polynomial.C t * Polynomial.X).degree ≤ 1 := hCX_deg
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    have hf_mon : f.Monic := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
        calc (Polynomial.C t * Polynomial.X).degree ≤ 1 := hCX_deg
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
      apply Polynomial.Monic.add_of_left h1
      rw [hX2_sub_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    have hf_aeval : Polynomial.aeval z f = 0 := by
      simpa [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hzeq
    have hint : IsIntegral ℤ z := ⟨f, hf_mon, hf_aeval⟩
    have hfℚ_aeval : Polynomial.aeval z (f.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact hf_aeval
    have hdiv : minpoly ℚ z ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z hfℚ_aeval
    have hfℚ_ne0 : f.map (algebraMap ℤ ℚ) ≠ 0 := (hf_mon.map _).ne_zero
    have hf_deg : f.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · calc (Polynomial.C t * Polynomial.X).natDegree ≤ (Polynomial.C t).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
            _ < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1]; simp
    have hmin_le2 : (minpoly ℚ z).natDegree ≤ 2 := by
      have hle := Polynomial.natDegree_le_of_dvd hdiv hfℚ_ne0
      rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hf_deg] at hle
      exact hle
    have hmin_pos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hint.tower_top
    have hdvd2 : (minpoly ℚ z).natDegree ∣ 2 := by
      have : (minpoly ℚ z).natDegree = 1 ∨ (minpoly ℚ z).natDegree = 2 := by omega
      rcases this with h1 | h2
      · rw [h1]; exact one_dvd 2
      · rw [h2]
    let K₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hK₀_rank : Module.finrank ℚ K₀ = (minpoly ℚ z).natDegree :=
      IntermediateField.adjoin.finrank hint.tower_top
    obtain ⟨K, hK₀_le, hK_rank⟩ :=
      exists_intermediateField_finrank K₀ (minpoly ℚ z).natDegree 2 hK₀_rank (by norm_num) hdvd2
    refine ⟨hint, ⟨K, hK₀_le (IntermediateField.mem_adjoin_simple_self ℚ z), hK_rank⟩, ?_⟩
    intro w hw
    have hw_min : Polynomial.aeval w (minpoly ℚ z) = 0 := (Polynomial.mem_aroots.mp hw).2
    rcases hdiv with ⟨q, hq⟩
    have hw_f : Polynomial.aeval w (f.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hq, map_mul, hw_min, zero_mul]
    have hw_eq : w ^ 2 - (t : ℂ) * w + (n : ℂ) ^ 2 = 0 := by
      rw [Polynomial.aeval_map_algebraMap] at hw_f
      simpa [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hw_f
    have hre : w.re ^ 2 - w.im ^ 2 - (t : ℝ) * w.re + (n : ℝ) ^ 2 = 0 := by
      have h := congrArg Complex.re hw_eq
      simp [sq] at h
      linarith
    have him : 2 * w.re * w.im - (t : ℝ) * w.im = 0 := by
      have h := congrArg Complex.im hw_eq
      simp [sq, mul_comm] at h
      linarith
    have hnorm_sq : w.re ^ 2 + w.im ^ 2 = (n : ℝ) ^ 2 := by
      by_cases hwim : w.im = 0
      · rw [hwim] at hre ⊢
        have ht_r : |(t : ℝ)| ≤ 2 * (n : ℝ) := by exact_mod_cast ht_le
        have ht2 : (t : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
          have := abs_le.mp ht_r
          nlinarith
        nlinarith
      · have h2re : 2 * w.re = (t : ℝ) := by
          have : (2 * w.re - (t : ℝ)) * w.im = 0 := by linarith
          have h0 := (mul_eq_zero.mp this).resolve_right hwim
          linarith
        rw [← h2re] at hre
        nlinarith
    have hsq : ‖w‖ ^ 2 = (n : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith
    nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) n]

end Arod19Aux_mo_209129

theorem OMA.solution : type_of% @OMA.S_mo_209129.main := by
  exact ⟨Arod19Aux_mo_209129.part1, Arod19Aux_mo_209129.part2, Arod19Aux_mo_209129.part3⟩
