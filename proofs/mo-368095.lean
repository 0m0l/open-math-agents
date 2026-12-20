import OMAStatements.S_mo_368095
import Mathlib

-- Problem: mo-368095
-- Upstream: https://mathoverflow.net/questions/368095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux368095
open OMA.S_mo_368095 Filter Topology Finset

lemma geom (B : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω B) (k : ℕ) :
    ∑ t : Fin B, ω ^ (k * (t : ℕ)) =
      if B ∣ k then (B : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => ω ^ (k * t)) B]
  simp_rw [pow_mul]
  split_ifs with h
  · have : ω ^ k = 1 := (hω.pow_eq_one_iff_dvd k).2 h
    simp [this]
  · have h1 : ω ^ k ≠ 1 := mt (hω.pow_eq_one_iff_dvd k).1 h
    have h2 : (ω ^ k) ^ B = 1 := by rw [pow_right_comm, hω.pow_eq_one, one_pow]
    have := geom_sum_mul (ω ^ k) B
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

lemma hexp (B : ℕ) (t : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / B) =
      Complex.exp (2 * Real.pi * Complex.I / B) ^ t := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

lemma part1 (K B : ℕ) (p : Fin K → ℝ) (hB : 0 < B) (m : ℕ) :
    ((S K B m p : ℝ) : ℂ) =
      ((B : ℂ) ^ K)⁻¹ * ∑ j : Fin K → Fin B,
        (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m) := by
  simp_rw [hexp]
  have hω := Complex.isPrimitiveRoot_exp B hB.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / B)
  have step : ∀ j : Fin K → Fin B, (∑ i, (p i : ℂ) * ω ^ (j i : ℕ)) ^ (B * m) =
      ∑ k ∈ piAntidiag univ (B * m), (Nat.multinomial univ k : ℂ) *
        ((∏ i, (p i : ℂ) ^ (k i)) * ∏ i, ω ^ (k i * (j i : ℕ))) := by
    intro j
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine sum_congr rfl fun k _ => ?_
    rw [← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm (j i : ℕ)]
  simp_rw [step]
  rw [Finset.sum_comm]
  have inner : ∀ k : Fin K → ℕ, ∑ j : Fin K → Fin B, (Nat.multinomial univ k : ℂ) *
        ((∏ i, (p i : ℂ) ^ (k i)) * ∏ i, ω ^ (k i * (j i : ℕ))) =
      (B : ℂ) ^ K * (if ∀ i, B ∣ k i then
        (Nat.multinomial univ k : ℂ) * ∏ i, (p i : ℂ) ^ (k i) else 0) := by
    intro k
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i (t : Fin B) => ω ^ (k i * (t : ℕ)))]
    simp_rw [geom B ω hω]
    split_ifs with h
    · rw [prod_congr rfl (fun i _ => if_pos (h i))]
      rw [prod_const, card_univ, Fintype.card_fin]; ring
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : ∏ i, (if B ∣ k i then (B : ℂ) else 0) = 0 := prod_eq_zero (mem_univ i) (if_neg hi)
      rw [this]; simp
  simp_rw [inner]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by have := hB.ne'; positivity), one_mul]
  rw [← Finset.sum_filter]
  rw [show ((univ.piAntidiag (B*m)).filter (fun a : Fin K → ℕ => ∀ i, B ∣ a i)) =
      (univ.piAntidiag m).map ⟨(B • ·), nsmul_right_injective hB.ne'⟩ by
    convert (Finset.map_nsmul_piAntidiag_univ m hB.ne').symm]
  rw [sum_map,
    Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  unfold S
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rfl

lemma norm_lt (K : ℕ) (p : Fin K → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (u : Fin K → ℂ) (hu : ∀ i, ‖u i‖ = 1) (a b : Fin K) (hab : u a ≠ u b) :
    ‖∑ i, (p i : ℂ) * u i‖ < 1 := by
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  have hb : b ∈ univ.erase a := mem_erase.2 ⟨hne.symm, mem_univ b⟩
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hb] at hs ⊢
  have hn : ∀ i, ‖(p i : ℂ) * u i‖ = p i := fun i => by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp i).le]
  have hstrict : ‖(p a : ℂ) * u a + (p b : ℂ) * u b‖ < p a + p b := by
    have := norm_add_lt_of_not_sameRay (x := (p a : ℂ) * u a) (y := (p b : ℂ) * u b) ?_
    · rwa [hn, hn] at this
    intro h
    rw [sameRay_iff_norm_smul_eq, hn, hn, Complex.real_smul, Complex.real_smul] at h
    apply hab
    have hpa : (p a : ℂ) ≠ 0 := by exact_mod_cast (hp a).ne'
    have hpb : (p b : ℂ) ≠ 0 := by exact_mod_cast (hp b).ne'
    have : ((p a : ℂ) * p b) * u b = ((p a : ℂ) * p b) * u a := by linear_combination h
    exact (mul_left_cancel₀ (mul_ne_zero hpa hpb) this).symm
  have hrest : ‖∑ i ∈ (univ.erase a).erase b, (p i : ℂ) * u i‖ ≤
      ∑ i ∈ (univ.erase a).erase b, p i := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun i _ => hn i
  calc _ ≤ ‖(p a : ℂ) * u a + (p b : ℂ) * u b‖ + ‖∑ i ∈ (univ.erase a).erase b, (p i : ℂ) * u i‖ := by
        rw [← add_assoc]; exact norm_add_le _ _
    _ < p a + p b + ∑ i ∈ (univ.erase a).erase b, p i := by linarith
    _ = 1 := by rw [← hs]; ring

end OMA.Aux368095

open OMA.S_mo_368095 OMA.Aux368095 Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  intro K B p hB hp0 hs
  refine ⟨fun m => part1 K B p hB m, fun hpos => ?_⟩
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hs
    · exact h
  have hω := Complex.isPrimitiveRoot_exp B hB.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / B)
  set z : (Fin K → Fin B) → ℂ := fun j => ∑ i, (p i : ℂ) * ω ^ (j i : ℕ) with hz
  set C : Finset (Fin K → Fin B) := univ.image (fun c : Fin B => fun _ : Fin K => c) with hC
  have hterm : ∀ j, Tendsto (fun m : ℕ => z j ^ (B * m)) atTop
      (𝓝 (if j ∈ C then (1 : ℂ) else 0)) := by
    intro j
    split_ifs with hj
    · obtain ⟨c, _, rfl⟩ := mem_image.1 hj
      have h1 : z (fun _ => c) = ω ^ (c : ℕ) := by
        simp only [hz, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul]
      have h2 : ∀ m : ℕ, z (fun _ => c) ^ (B * m) = 1 := fun m => by
        rw [h1, ← pow_mul, show (c : ℕ) * (B * m) = B * (c * m) by ring, pow_mul, hω.pow_eq_one, one_pow]
      simp only [h2]
      exact tendsto_const_nhds
    · have hne : ∃ b, j b ≠ j ⟨0, hK⟩ := by
        by_contra h
        push Not at h
        apply hj
        exact mem_image.2 ⟨j ⟨0, hK⟩, mem_univ _, funext fun b => (h b).symm⟩
      obtain ⟨b, hb⟩ := hne
      have hlt : ‖z j‖ < 1 := by
        refine norm_lt K p hpos hs (fun i => ω ^ (j i : ℕ)) (fun i => ?_) b ⟨0, hK⟩ ?_
        · rw [norm_pow, hω.norm'_eq_one hB.ne', one_pow]
        · intro h
          exact hb (Fin.ext (hω.pow_inj (j b).isLt (j ⟨0, hK⟩).isLt h))
      have hlt' : ‖z j ^ B‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt hB.ne'
      simp only [pow_mul]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt'
  have hsum := tendsto_finsetSum univ (fun j _ => hterm j)
  have hcard : ∑ j : Fin K → Fin B, (if j ∈ C then (1 : ℂ) else 0) = B := by
    rw [Finset.sum_boole]
    have : (univ.filter (· ∈ C)) = C := by ext; simp
    rw [this, hC, card_image_of_injective _ (fun c d h => congrFun h ⟨0, hK⟩)]
    simp
  rw [hcard] at hsum
  have hlim : Tendsto (fun m : ℕ => (((B : ℝ) ^ (K - 1) * S K B m p : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h3 := hsum.const_mul ((B : ℂ) ^ (K - 1) * ((B : ℂ) ^ K)⁻¹)
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hval : (B : ℂ) ^ (K - 1) * ((B : ℂ) ^ K)⁻¹ * B = 1 := by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hK, mul_inv_cancel₀ (pow_ne_zero _ hB')]
    rw [hval] at h3
    refine h3.congr fun m => ?_
    rw [Complex.ofReal_mul, part1 K B p hB m]
    simp only [hexp, hz]
    push_cast
    ring
  have := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.one_re] at this
  exact this.congr fun m => Complex.ofReal_re _
