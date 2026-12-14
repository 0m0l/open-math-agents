import OMAStatements.S_mo_368113
import Mathlib

namespace OMA.P_mo_368113

open OMA.S_mo_368113

private lemma exists_pow_eq_complex (z : ℂ) {n : ℕ} (hn : 0 < n) : ∃ w : ℂ, w ^ n = z := by
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    rw [hz, zero_pow hn.ne']
  · refine ⟨Complex.exp (Complex.log z / (n : ℂ)), ?_⟩
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Complex.exp_log hz]

private lemma exists_pow_eq_units (l : ℂˣ) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℂˣ, m ^ n = l := by
  obtain ⟨w, hw⟩ := exists_pow_eq_complex (l : ℂ) hn
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hw
    exact l.ne_zero hw.symm
  refine ⟨Units.mk0 w hw0, ?_⟩
  ext
  simpa using hw

private lemma punctured_norm_sq_pos (p : PuncturedPlane) :
    0 < ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := by
  by_contra h
  push Not at h
  have h1 : ‖p.1.1‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖p.1.2‖]
  have h2 : ‖p.1.2‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖p.1.1‖]
  have hp1 : p.1.1 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg p.1.1]
  have hp2 : p.1.2 = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg p.1.2]
  exact p.2 (Prod.ext hp1 hp2)

private lemma compact_weightedProj (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    CompactSpace (WeightedProj a b) := by
  let S3 : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
  have hS3_closed : IsClosed S3 :=
    isClosed_eq (by fun_prop) continuous_const
  have hS3_sub : S3 ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := by
    intro p hp
    simp only [S3, Set.mem_ofPred_eq] at hp
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_zero_right]
      nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖]
    · rw [dist_zero_right]
      nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖]
  have hS3_compact : IsCompact S3 :=
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      hS3_closed hS3_sub
  let unitSphere : Set PuncturedPlane := Subtype.val ⁻¹' S3
  have himg : Subtype.val '' unitSphere = S3 := by
    ext p
    simp only [unitSphere, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨_, hp⟩
      exact hp
    · intro hp
      have hp0 : p ≠ (0, 0) := by
        intro h0
        simp only [S3, Set.mem_ofPred_eq, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, zero_ne_one] at hp
      exact ⟨hp0, hp⟩
  have hU_compact : IsCompact unitSphere := by
    have hind : Topology.IsInducing (Subtype.val : PuncturedPlane → ℂ × ℂ) := ⟨rfl⟩
    rw [hind.isCompact_iff, himg]
    exact hS3_compact
  have hsurj : (Quotient.mk (weightedSetoid a b)) '' unitSphere = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun q => ?_
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    let c : ℝ := ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2
    have hc : 0 < c := punctured_norm_sq_pos p
    let T : ℝ := max 1 (1 / c)
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT0 : 0 ≤ T := by linarith
    let f : ℝ → ℝ := fun t => t ^ (2 * a) * ‖p.1.1‖ ^ 2 + t ^ (2 * b) * ‖p.1.2‖ ^ 2
    have hf_cont : Continuous f := by fun_prop
    have hf0 : f 0 = 0 := by
      simp [f, zero_pow (by omega : 2 * a ≠ 0), zero_pow (by omega : 2 * b ≠ 0)]
    have hfT : 1 ≤ f T := by
      have h1 : T ≤ T ^ (2 * a) := le_self_pow₀ hT1 (by omega)
      have h2 : T ≤ T ^ (2 * b) := le_self_pow₀ hT1 (by omega)
      have hTc : 1 ≤ T * c := by
        calc
          1 = (1 / c) * c := (one_div_mul_cancel hc.ne').symm
          _ ≤ T * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le
      calc
        1 ≤ T * c := hTc
        _ = T * ‖p.1.1‖ ^ 2 + T * ‖p.1.2‖ ^ 2 := by simp [c, mul_add]
        _ ≤ T ^ (2 * a) * ‖p.1.1‖ ^ 2 + T ^ (2 * b) * ‖p.1.2‖ ^ 2 := by
          gcongr
    have hivt : (1 : ℝ) ∈ Set.Icc (f 0) (f T) := ⟨by linarith, hfT⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hT0 hf_cont.continuousOn hivt
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
      · exfalso
        rw [← h0, hf0] at ht_eq
        norm_num at ht_eq
      · exact hpos
    let l : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    have hq_norm : ‖(l : ℂ) ^ a * p.1.1‖ ^ 2 + ‖(l : ℂ) ^ b * p.1.2‖ ^ 2 = 1 := by
      have hl_norm : ‖(l : ℂ)‖ = t := by
        simp [l, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      rw [norm_mul, norm_pow, hl_norm, norm_mul, norm_pow, hl_norm]
      calc
        (t ^ a * ‖p.1.1‖) ^ 2 + (t ^ b * ‖p.1.2‖) ^ 2
            = t ^ (2 * a) * ‖p.1.1‖ ^ 2 + t ^ (2 * b) * ‖p.1.2‖ ^ 2 := by
          ring
        _ = f t := rfl
        _ = 1 := ht_eq
    have hq0 : ((l : ℂ) ^ a * p.1.1, (l : ℂ) ^ b * p.1.2) ≠ (0, 0) := by
      intro h0
      have h1 : (l : ℂ) ^ a * p.1.1 = 0 := congrArg Prod.fst h0
      have h2 : (l : ℂ) ^ b * p.1.2 = 0 := congrArg Prod.snd h0
      rw [h1, h2] at hq_norm
      norm_num at hq_norm
    refine ⟨⟨((l : ℂ) ^ a * p.1.1, (l : ℂ) ^ b * p.1.2), hq0⟩, hq_norm, ?_⟩
    symm
    exact Quotient.sound ⟨l, rfl, rfl⟩
  refine ⟨?_⟩
  rw [← hsurj]
  exact hU_compact.image continuous_quotient_mk'

private noncomputable def rInv (p : PuncturedPlane) : ℂ :=
  (((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ))⁻¹

private noncomputable def projVec (p : PuncturedPlane) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((rInv p * (p.1.1 * star p.1.1), rInv p * (p.1.1 * star p.1.2)),
   (rInv p * (p.1.2 * star p.1.1), rInv p * (p.1.2 * star p.1.2)))

private lemma rInv_continuous : Continuous rInv := by
  refine Continuous.inv₀ (by fun_prop) ?_
  intro p
  exact Complex.ofReal_ne_zero.mpr (punctured_norm_sq_pos p).ne'

private lemma projVec_continuous : Continuous projVec := by
  have hr : Continuous rInv := rInv_continuous
  unfold projVec
  fun_prop

private lemma projVec_respects {p q : PuncturedPlane} (h : weightedRel 1 1 p q) :
    projVec p = projVec q := by
  obtain ⟨l, h1, h2⟩ := h
  simp only [pow_one] at h1 h2
  have hnorm_sq : ((‖(l : ℂ)‖ ^ 2 : ℝ) : ℂ) = (l : ℂ) * star (l : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_pos : (‖(l : ℂ)‖ ^ 2 : ℝ) ≠ 0 := by
    have : 0 < ‖(l : ℂ)‖ := norm_pos_iff.mpr l.ne_zero
    positivity
  have hrq : ((‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 : ℝ) : ℂ) =
      ((‖(l : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h1, ← h2, norm_mul, norm_mul]
    push_cast
    ring
  have hls : (l : ℂ) * star (l : ℂ) ≠ 0 := by
    rw [← hnorm_sq]
    exact Complex.ofReal_ne_zero.mpr hnorm_pos
  have step : ∀ a b : ℂ,
      (((‖(l : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ))⁻¹ *
        ((l : ℂ) * a * star ((l : ℂ) * b)) =
      ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)⁻¹ * (a * star b) := by
    intro a b
    rw [star_mul, hnorm_sq, mul_inv]
    calc
      ((l : ℂ) * star (l : ℂ))⁻¹ * ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)⁻¹ *
          ((l : ℂ) * a * (star b * star (l : ℂ)))
          = (((l : ℂ) * star (l : ℂ))⁻¹ * ((l : ℂ) * star (l : ℂ))) *
              (((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)⁻¹ * (a * star b)) := by ring
      _ = ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)⁻¹ * (a * star b) := by
          rw [inv_mul_cancel₀ hls, one_mul]
  simp only [projVec, rInv]
  rw [hrq, ← h1, ← h2]
  ext <;> exact (step _ _).symm

private lemma projVec_inj {p q : PuncturedPlane} (h : projVec p = projVec q) :
    weightedRel 1 1 p q := by
  let rp : ℂ := ((‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 : ℝ) : ℂ)
  let rq : ℂ := ((‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 : ℝ) : ℂ)
  have hrp : rp ≠ 0 := Complex.ofReal_ne_zero.mpr (punctured_norm_sq_pos p).ne'
  have h11 : rp⁻¹ * (p.1.1 * star p.1.1) = rq⁻¹ * (q.1.1 * star q.1.1) :=
    congrArg (fun x => x.1.1) h
  have h12 : rp⁻¹ * (p.1.1 * star p.1.2) = rq⁻¹ * (q.1.1 * star q.1.2) :=
    congrArg (fun x => x.1.2) h
  have h21 : rp⁻¹ * (p.1.2 * star p.1.1) = rq⁻¹ * (q.1.2 * star q.1.1) :=
    congrArg (fun x => x.2.1) h
  have h22 : rp⁻¹ * (p.1.2 * star p.1.2) = rq⁻¹ * (q.1.2 * star q.1.2) :=
    congrArg (fun x => x.2.2) h
  have hp1_id : p.1.1 * star p.1.1 + p.1.2 * star p.1.2 = rp := by
    simp only [rp, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  let α : ℂ := rq⁻¹ * (star q.1.1 * p.1.1 + star q.1.2 * p.1.2)
  have hp1_eq : α * q.1.1 = p.1.1 := by
    calc
      α * q.1.1 = rq⁻¹ * (q.1.1 * star q.1.1) * p.1.1 + rq⁻¹ * (q.1.1 * star q.1.2) * p.1.2 := by
        simp only [α]; ring
      _ = rp⁻¹ * (p.1.1 * star p.1.1) * p.1.1 + rp⁻¹ * (p.1.1 * star p.1.2) * p.1.2 := by
        rw [← h11, ← h12]
      _ = rp⁻¹ * (p.1.1 * star p.1.1 + p.1.2 * star p.1.2) * p.1.1 := by ring
      _ = rp⁻¹ * rp * p.1.1 := by rw [hp1_id]
      _ = p.1.1 := by rw [inv_mul_cancel₀ hrp, one_mul]
  have hp2_eq : α * q.1.2 = p.1.2 := by
    calc
      α * q.1.2 = rq⁻¹ * (q.1.2 * star q.1.1) * p.1.1 + rq⁻¹ * (q.1.2 * star q.1.2) * p.1.2 := by
        simp only [α]; ring
      _ = rp⁻¹ * (p.1.2 * star p.1.1) * p.1.1 + rp⁻¹ * (p.1.2 * star p.1.2) * p.1.2 := by
        rw [← h21, ← h22]
      _ = rp⁻¹ * (p.1.1 * star p.1.1 + p.1.2 * star p.1.2) * p.1.2 := by ring
      _ = rp⁻¹ * rp * p.1.2 := by rw [hp1_id]
      _ = p.1.2 := by rw [inv_mul_cancel₀ hrp, one_mul]
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp1_eq hp2_eq
    exact p.2 (Prod.ext hp1_eq.symm hp2_eq.symm)
  let l : ℂˣ := (Units.mk0 α hα0)⁻¹
  refine ⟨l, ?_, ?_⟩
  · simp only [pow_one, l, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hp1_eq, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
  · simp only [pow_one, l, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hp2_eq, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]

private lemma t2_weightedProj11 : T2Space (WeightedProj 1 1) := by
  let f : WeightedProj 1 1 → (ℂ × ℂ) × (ℂ × ℂ) :=
    Quotient.lift projVec (fun _ _ h => projVec_respects h)
  have hf_cont : Continuous f := Continuous.quotient_lift projVec_continuous _
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound (projVec_inj hxy)
  exact T2Space.of_injective_continuous hf_inj hf_cont

end OMA.P_mo_368113

open OMA.S_mo_368113 OMA.P_mo_368113 in
theorem OMA.solution : type_of% @OMA.S_mo_368113.main := by
  intro a b ha hb
  let d : ℕ := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  let a' : ℕ := a / d
  let b' : ℕ := b / d
  have ha_eq : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hd_pos
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd_pos
  have hcop : Nat.Coprime a' b' := by
    rw [Nat.Coprime]
    have hmul : d * Nat.gcd a' b' = d := by
      rw [← Nat.gcd_mul_left, ha_eq, hb_eq]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans (mul_one d).symm)
  let phiRaw : PuncturedPlane → PuncturedPlane := fun p =>
    ⟨(p.1.1 ^ b', p.1.2 ^ a'), by
      intro h0
      have h1 : p.1.1 ^ b' = 0 := congrArg Prod.fst h0
      have h2 : p.1.2 ^ a' = 0 := congrArg Prod.snd h0
      have hp1 : p.1.1 = 0 := by
        by_contra hx
        exact pow_ne_zero b' hx h1
      have hp2 : p.1.2 = 0 := by
        by_contra hy
        exact pow_ne_zero a' hy h2
      exact p.2 (Prod.ext hp1 hp2)⟩
  have hphi_cont : Continuous phiRaw :=
    Continuous.subtype_mk (by fun_prop) _
  have hphi_resp : ∀ p q : PuncturedPlane, weightedRel a b p q →
      weightedRel 1 1 (phiRaw p) (phiRaw q) := by
    intro p q ⟨l, hp1, hp2⟩
    refine ⟨l ^ (a * b'), ?_, ?_⟩
    · simp only [pow_one, phiRaw, Units.val_pow_eq_pow_val]
      rw [← hp1, mul_pow, ← pow_mul]
    · simp only [pow_one, phiRaw, Units.val_pow_eq_pow_val]
      have hexp : b * a' = a * b' := by
        calc
          b * a' = (d * b') * a' := by rw [hb_eq]
          _ = (d * a') * b' := by ring
          _ = a * b' := by rw [ha_eq]
      rw [← hp2, mul_pow, ← pow_mul, hexp]
  let phi : WeightedProj a b → WeightedProj 1 1 :=
    Quotient.map phiRaw hphi_resp
  have hphi_cont' : Continuous phi :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp hphi_cont) _
  have hphi_surj : Function.Surjective phi := by
    intro y
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    obtain ⟨x, hx⟩ := exists_pow_eq_complex q.1.1 hb'_pos
    obtain ⟨y', hy'⟩ := exists_pow_eq_complex q.1.2 ha'_pos
    have hxy0 : (x, y') ≠ (0, 0) := by
      intro h0
      have hx0 : x = 0 := congrArg Prod.fst h0
      have hy0 : y' = 0 := congrArg Prod.snd h0
      rw [hx0, zero_pow hb'_pos.ne'] at hx
      rw [hy0, zero_pow ha'_pos.ne'] at hy'
      exact q.2 (Prod.ext hx.symm hy'.symm)
    refine ⟨Quotient.mk (weightedSetoid a b) ⟨(x, y'), hxy0⟩, Quotient.sound ⟨1, ?_, ?_⟩⟩
    · simp [phiRaw, hx]
    · simp [phiRaw, hy']
  have hphi_inj : Function.Injective phi := by
    intro x₁ x₂ hxeq
    obtain ⟨p₁, rfl⟩ := Quotient.exists_rep x₁
    obtain ⟨p₂, rfl⟩ := Quotient.exists_rep x₂
    have hrel : weightedRel 1 1 (phiRaw p₁) (phiRaw p₂) := Quotient.exact hxeq
    obtain ⟨μ, hμ1, hμ2⟩ := hrel
    simp only [pow_one, phiRaw] at hμ1 hμ2
    obtain ⟨ν, hν⟩ := exists_pow_eq_units μ (Nat.mul_pos ha hb'_pos)
    let p₁' : PuncturedPlane := ⟨((ν : ℂ) ^ a * p₁.1.1, (ν : ℂ) ^ b * p₁.1.2), by
      intro h0
      have h1 : (ν : ℂ) ^ a * p₁.1.1 = 0 := congrArg Prod.fst h0
      have h2 : (ν : ℂ) ^ b * p₁.1.2 = 0 := congrArg Prod.snd h0
      have h1' : p₁.1.1 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero a ν.ne_zero)
      have h2' : p₁.1.2 = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero b ν.ne_zero)
      exact p₁.2 (Prod.ext h1' h2')⟩
    have hp₁_equiv : Quotient.mk (weightedSetoid a b) p₁ = Quotient.mk (weightedSetoid a b) p₁' :=
      Quotient.sound ⟨ν, rfl, rfl⟩
    rw [hp₁_equiv]
    apply Quotient.sound
    have hx_eq : p₁'.1.1 ^ b' = p₂.1.1 ^ b' := by
      calc
        p₁'.1.1 ^ b' = ((ν : ℂ) ^ a * p₁.1.1) ^ b' := rfl
        _ = (ν : ℂ) ^ (a * b') * p₁.1.1 ^ b' := by rw [mul_pow, ← pow_mul]
        _ = (μ : ℂ) * p₁.1.1 ^ b' := by rw [← hν, Units.val_pow_eq_pow_val]
        _ = p₂.1.1 ^ b' := hμ1
    have hy_eq : p₁'.1.2 ^ a' = p₂.1.2 ^ a' := by
      have hexp : b * a' = a * b' := by
        calc
          b * a' = (d * b') * a' := by rw [hb_eq]
          _ = (d * a') * b' := by ring
          _ = a * b' := by rw [ha_eq]
      calc
        p₁'.1.2 ^ a' = ((ν : ℂ) ^ b * p₁.1.2) ^ a' := rfl
        _ = (ν : ℂ) ^ (b * a') * p₁.1.2 ^ a' := by rw [mul_pow, ← pow_mul]
        _ = (μ : ℂ) * p₁.1.2 ^ a' := by rw [hexp, ← hν, Units.val_pow_eq_pow_val]
        _ = p₂.1.2 ^ a' := hμ2
    by_cases hx1 : p₁'.1.1 = 0
    · have hx2 : p₂.1.1 = 0 := by
        rw [hx1, zero_pow hb'_pos.ne'] at hx_eq
        by_contra h
        exact pow_ne_zero b' h hx_eq.symm
      have hy1 : p₁'.1.2 ≠ 0 := fun h => p₁'.2 (Prod.ext hx1 h)
      have hy2 : p₂.1.2 ≠ 0 := fun h => p₂.2 (Prod.ext hx2 h)
      let ratio : ℂˣ := Units.mk0 (p₂.1.2 / p₁'.1.2) (div_ne_zero hy2 hy1)
      obtain ⟨l, hl⟩ := exists_pow_eq_units ratio hb
      refine ⟨l, ?_, ?_⟩
      · simp [hx1, hx2]
      · have hl' : (l : ℂ) ^ b = p₂.1.2 / p₁'.1.2 := by
          have := congrArg Units.val hl
          simpa [ratio] using this
        rw [hl', div_mul_cancel₀ _ hy1]
    · by_cases hy1 : p₁'.1.2 = 0
      · have hy2 : p₂.1.2 = 0 := by
          rw [hy1, zero_pow ha'_pos.ne'] at hy_eq
          by_contra h
          exact pow_ne_zero a' h hy_eq.symm
        have hx2 : p₂.1.1 ≠ 0 := fun h => p₂.2 (Prod.ext h hy2)
        let ratio : ℂˣ := Units.mk0 (p₂.1.1 / p₁'.1.1) (div_ne_zero hx2 hx1)
        obtain ⟨l, hl⟩ := exists_pow_eq_units ratio ha
        refine ⟨l, ?_, ?_⟩
        · have hl' : (l : ℂ) ^ a = p₂.1.1 / p₁'.1.1 := by
            have := congrArg Units.val hl
            simpa [ratio] using this
          rw [hl', div_mul_cancel₀ _ hx1]
        · simp [hy1, hy2]
      · have hx2 : p₂.1.1 ≠ 0 := by
          intro h0
          rw [h0, zero_pow hb'_pos.ne'] at hx_eq
          exact pow_ne_zero b' hx1 hx_eq
        have hy2 : p₂.1.2 ≠ 0 := by
          intro h0
          rw [h0, zero_pow ha'_pos.ne'] at hy_eq
          exact pow_ne_zero a' hy1 hy_eq
        let ζ : ℂˣ := Units.mk0 (p₂.1.1 / p₁'.1.1) (div_ne_zero hx2 hx1)
        let η : ℂˣ := Units.mk0 (p₂.1.2 / p₁'.1.2) (div_ne_zero hy2 hy1)
        have hζ : ζ ^ b' = 1 := by
          ext
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ζ, div_pow, hx_eq]
          exact div_self (pow_ne_zero b' hx2)
        have hη : η ^ a' = 1 := by
          ext
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, η, div_pow, hy_eq]
          exact div_self (pow_ne_zero a' hy2)
        let u : ℤ := Nat.gcdA a' b'
        let v : ℤ := Nat.gcdB a' b'
        have huv : (a' : ℤ) * u + (b' : ℤ) * v = 1 := by
          have := Nat.gcd_eq_gcd_ab a' b'
          rw [hcop] at this
          simpa [u, v] using this.symm
        let ωt : ℂˣ := ζ ^ u * η ^ v
        have hωt_a : ωt ^ a' = ζ := by
          rw [← zpow_natCast ωt a']
          calc
            ωt ^ (a' : ℤ) = ζ ^ (u * (a' : ℤ)) * (η ^ (a' : ℤ)) ^ v := by
              simp only [ωt, mul_zpow]
              rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm v (a' : ℤ)]
            _ = ζ ^ (1 - (b' : ℤ) * v) * 1 := by
              rw [show u * (a' : ℤ) = 1 - (b' : ℤ) * v by linarith, zpow_natCast, hη, one_zpow]
            _ = ζ * (ζ ^ (b' : ℤ)) ^ (-v) := by
              rw [mul_one, zpow_sub, zpow_one, zpow_mul, zpow_neg, inv_eq_one_div, one_div]
            _ = ζ := by rw [zpow_natCast, hζ, one_zpow, mul_one]
        have hωt_b : ωt ^ b' = η := by
          rw [← zpow_natCast ωt b']
          calc
            ωt ^ (b' : ℤ) = (ζ ^ (b' : ℤ)) ^ u * η ^ (v * (b' : ℤ)) := by
              simp only [ωt, mul_zpow]
              rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm u (b' : ℤ)]
            _ = 1 * η ^ (1 - (a' : ℤ) * u) := by
              rw [show v * (b' : ℤ) = 1 - (a' : ℤ) * u by linarith, zpow_natCast, hζ, one_zpow]
            _ = η * (η ^ (a' : ℤ)) ^ (-u) := by
              rw [one_mul, zpow_sub, zpow_one, zpow_mul, zpow_neg, inv_eq_one_div, one_div]
            _ = η := by rw [zpow_natCast, hη, one_zpow, mul_one]
        obtain ⟨l, hl⟩ := exists_pow_eq_units ωt hd_pos
        refine ⟨l, ?_, ?_⟩
        · have hla : l ^ a = ζ := by
            rw [← ha_eq, pow_mul, hl, hωt_a]
          have hla' : (l : ℂ) ^ a = p₂.1.1 / p₁'.1.1 := by
            have := congrArg Units.val hla
            simpa [ζ] using this
          rw [hla', div_mul_cancel₀ _ hx1]
        · have hlb : l ^ b = η := by
            rw [← hb_eq, pow_mul, hl, hωt_b]
          have hlb' : (l : ℂ) ^ b = p₂.1.2 / p₁'.1.2 := by
            have := congrArg Units.val hlb
            simpa [η] using this
          rw [hlb', div_mul_cancel₀ _ hy1]
  have : CompactSpace (WeightedProj a b) := compact_weightedProj a b ha hb
  have : T2Space (WeightedProj 1 1) := t2_weightedProj11
  let e : WeightedProj a b ≃ WeightedProj 1 1 := Equiv.ofBijective phi ⟨hphi_inj, hphi_surj⟩
  exact ⟨hphi_cont'.homeoOfEquivCompactToT2 (f := e)⟩
