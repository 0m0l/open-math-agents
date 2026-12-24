import OMAStatements.S_mo_431751

namespace OMA.R_mo_431751_R1

open Filter

def H1 : Prop :=
  ∃ C N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ T : ℝ, 0 ≤ T →
    |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2 ∧ p.2 ≤ 2 * p.1),
      OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
        (Real.sin (T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) /
          (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)))| ≤
      (C : ℝ) * Real.log (N : ℝ) ^ 3

def H2 : Prop :=
  ∃ C N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ T : ℝ, 0 ≤ T →
    |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => 2 * p.1 < p.2),
      OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
        (Real.sin (T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) /
          (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)))| ≤
      (C : ℝ) * Real.log (N : ℝ) ^ 3

section Helpers

private noncomputable def offDiagTerm (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
    (Real.sin (T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) /
      (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)))

private theorem pair_re (a b t u v : ℝ) :
    ((a : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (u : ℂ)) *
      starRingEnd ℂ ((b : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (v : ℂ)))).re =
    a * b * Real.cos (t * (v - u)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-(t : ℂ) * Complex.I * (v : ℂ)) =
      (t : ℂ) * Complex.I * (v : ℂ) := by
    simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  have hmul :
      (a : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (u : ℂ)) *
        ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (v : ℂ))) =
      ((a * b : ℝ) : ℂ) *
        Complex.exp (((t * (v - u) : ℝ) : ℂ) * Complex.I) := by
    have hadd :
        -(t : ℂ) * Complex.I * (u : ℂ) + (t : ℂ) * Complex.I * (v : ℂ) =
        ((t * (v - u) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    calc (a : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (u : ℂ)) *
          ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (v : ℂ)))
        = ((a : ℂ) * (b : ℂ)) *
          (Complex.exp (-(t : ℂ) * Complex.I * (u : ℂ)) *
            Complex.exp ((t : ℂ) * Complex.I * (v : ℂ))) := by ring
      _ = ((a * b : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * (u : ℂ) + (t : ℂ) * Complex.I * (v : ℂ)) := by
          rw [← Complex.exp_add, Complex.ofReal_mul]
      _ = ((a * b : ℝ) : ℂ) *
          Complex.exp (((t * (v - u) : ℝ) : ℂ) * Complex.I) := by rw [hadd]
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

private theorem norm_sq_dirichlet (N : ℕ) (t : ℝ) :
    ‖OMA.S_mo_431751.dirichletOnImaginaryAxis N t‖ ^ 2 =
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) := by
  let g : ℕ → ℂ := fun n =>
    (OMA.S_mo_431751.primeCoefficient n : ℂ) *
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
  have hdef : OMA.S_mo_431751.dirichletOnImaginaryAxis N t = ∑ n ∈ Finset.Icc 1 N, g n := rfl
  rw [hdef, Complex.sq_norm]
  have hnsq : ∀ z : ℂ, Complex.normSq z = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [hnsq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← Finset.sum_product']
  apply Finset.sum_congr rfl
  intro p _
  exact pair_re
    (OMA.S_mo_431751.primeCoefficient p.1)
    (OMA.S_mo_431751.primeCoefficient p.2)
    t (Real.log (p.1 : ℝ)) (Real.log (p.2 : ℝ))

private theorem integral_cos_mul (T d : ℝ) (hd : d ≠ 0) :
    (∫ t in (0 : ℝ)..T, Real.cos (t * d)) = Real.sin (T * d) / d := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s => Real.sin (s * d) / d) (Real.cos (t * d)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s * d) d t := by
      simpa using (hasDerivAt_id t).mul_const d
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * d) / d) (Real.cos (t * d) * d / d) t :=
      h1.sin.div_const d
    have heq : Real.cos (t * d) * d / d = Real.cos (t * d) := mul_div_cancel_right₀ _ hd
    exact heq ▸ h2
  have hcont : Continuous fun t : ℝ => Real.cos (t * d) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp

private theorem log_sub_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    Real.log (m : ℝ) - Real.log (n : ℝ) ≠ 0 := by
  intro h
  have heq : Real.log (m : ℝ) = Real.log (n : ℝ) := sub_eq_zero.mp h
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hmpos hnpos heq
  exact hne (Nat.cast_injective hcast.symm)

private theorem offDiagTerm_swap (T : ℝ) (p : ℕ × ℕ) :
    offDiagTerm T p.swap = offDiagTerm T p := by
  unfold offDiagTerm
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hmul :
      OMA.S_mo_431751.primeCoefficient p.2 * OMA.S_mo_431751.primeCoefficient p.1 =
      OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 := mul_comm _ _
  have hlog : Real.log (p.1 : ℝ) - Real.log (p.2 : ℝ) =
      -(Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) := by ring
  rw [hmul, hlog, mul_neg, Real.sin_neg, neg_div_neg_eq]

private theorem meanSquareError_eq_two_mul_upper (N : ℕ) (T : ℝ) :
    OMA.S_mo_431751.meanSquareError N T =
      2 * ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2),
        offDiagTerm T p := by
  unfold OMA.S_mo_431751.meanSquareError
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let diag : Finset (ℕ × ℕ) := S.filter fun p => p.1 = p.2
  let upper : Finset (ℕ × ℕ) := S.filter fun p => p.1 < p.2
  let lower : Finset (ℕ × ℕ) := S.filter fun p => p.2 < p.1
  have hInt :
      (∫ t in (0 : ℝ)..T, ‖OMA.S_mo_431751.dirichletOnImaginaryAxis N t‖ ^ 2) =
      ∑ p ∈ S,
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          ∫ t in (0 : ℝ)..T, Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) := by
    simp_rw [norm_sq_dirichlet N]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro p _
      exact intervalIntegral.integral_const_mul _ _
    · intro p _
      exact (by fun_prop : Continuous fun t : ℝ =>
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)))).intervalIntegrable 0 T
  rw [hInt]
  have hpart : S = diag ∪ (upper ∪ lower) := by
    ext p
    simp only [diag, upper, lower, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hp, hlt⟩)
      · exact Or.inl ⟨hp, heq⟩
      · exact Or.inr (Or.inr ⟨hp, hgt⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj_ul : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [upper, lower, Finset.mem_filter] at h1 h2
    omega
  have hdisj_d : Disjoint diag (upper ∪ lower) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [diag, upper, lower, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  rw [hpart, Finset.sum_union hdisj_d, Finset.sum_union hdisj_ul]
  have hdiag :
      ∑ p ∈ diag,
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          ∫ t in (0 : ℝ)..T, Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) =
      T * ∑ n ∈ Finset.Icc 1 N, OMA.S_mo_431751.primeCoefficient n ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p hp
      simp only [diag, S, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p1 hp1 p2 hp2 h
      simp only [diag, Finset.mem_filter] at hp1 hp2
      exact Prod.ext h (by rw [← hp1.2, ← hp2.2, h])
    · intro n hn
      exact ⟨(n, n), by simp [diag, S, hn], rfl⟩
    · intro p hp
      simp only [diag, Finset.mem_filter] at hp
      rw [hp.2, sub_self]
      simp only [mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_one]
      ring
  have hupper :
      ∑ p ∈ upper,
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          ∫ t in (0 : ℝ)..T, Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) =
      ∑ p ∈ upper, offDiagTerm T p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [upper, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hd := log_sub_ne_zero hp.1.1.1 hp.1.2.1 (by omega : p.1 ≠ p.2)
    rw [integral_cos_mul T _ hd]
    rfl
  have hlower :
      ∑ p ∈ lower,
        OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
          ∫ t in (0 : ℝ)..T, Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) =
      ∑ p ∈ upper, offDiagTerm T p := by
    have h1 :
        ∑ p ∈ lower,
          OMA.S_mo_431751.primeCoefficient p.1 * OMA.S_mo_431751.primeCoefficient p.2 *
            ∫ t in (0 : ℝ)..T, Real.cos (t * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ))) =
        ∑ p ∈ lower, offDiagTerm T p := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [lower, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hd := log_sub_ne_zero hp.1.1.1 hp.1.2.1 (by omega : p.1 ≠ p.2)
      rw [integral_cos_mul T _ hd]
      rfl
    rw [h1]
    apply Finset.sum_bij (fun p _ => p.swap)
    · intro p hp
      simp only [lower, upper, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [lower, upper, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _
      exact (offDiagTerm_swap T p).symm
  rw [hdiag, hupper, hlower]
  ring

private theorem upper_eq_close_add_far (N : ℕ) (T : ℝ) :
    ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2), offDiagTerm T p =
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2 ∧ p.2 ≤ 2 * p.1),
        offDiagTerm T p) +
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => 2 * p.1 < p.2),
        offDiagTerm T p) := by
  have hdisj :
      Disjoint
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2 ∧ p.2 ≤ 2 * p.1))
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => 2 * p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · intro ⟨hp, hlt⟩
    by_cases hle : p.2 ≤ 2 * p.1
    · exact Or.inl ⟨hp, hlt, hle⟩
    · exact Or.inr ⟨hp, by omega⟩
  · rintro (⟨hp, hlt, _⟩ | ⟨hp, hgt⟩)
    · exact ⟨hp, hlt⟩
    · exact ⟨hp, by omega⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_431751.main := by
  intro h1 h2
  rcases h1 with ⟨C1, N1, hN1⟩
  rcases h2 with ⟨C2, N2, hN2⟩
  let C : ℝ := 2 * ((C1 : ℝ) + (C2 : ℝ)) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, Filter.eventually_atTop.mpr ⟨max (max N1 N2) 2, fun N hN T hT => ?_⟩⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ 2)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ 2)) hN
  have hN2ge : 2 ≤ N := le_trans (le_max_right _ 2) hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) ^ 3 :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) 3
  have hb1 := hN1 N hN1' T hT
  have hb2 := hN2 N hN2' T hT
  rw [meanSquareError_eq_two_mul_upper, upper_eq_close_add_far, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htri := abs_add_le
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2 ∧ p.2 ≤ 2 * p.1),
      offDiagTerm T p)
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => 2 * p.1 < p.2),
      offDiagTerm T p)
  have hb1' :
      |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2 ∧ p.2 ≤ 2 * p.1),
        offDiagTerm T p| ≤ (C1 : ℝ) * Real.log (N : ℝ) ^ 3 := hb1
  have hb2' :
      |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => 2 * p.1 < p.2),
        offDiagTerm T p| ≤ (C2 : ℝ) * Real.log (N : ℝ) ^ 3 := hb2
  dsimp [C]
  linarith

end OMA.R_mo_431751_R1
