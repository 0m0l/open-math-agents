import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1

/-!
# The period and principal-logarithm cases of three-dimensional Schanuel

A nontrivial integer relation among the exponentials produces a nonzero multiple of
the period. Deleting a coordinate with nonzero coefficient leaves an independent pair:
any second relation can be combined with the first to cancel the period.
In the other case divide all three inputs by a common positive integer to put them
in the principal strip. The new exponentials are roots of the old ones, so this
change costs no transcendence degree. The two lower bounds below remain conjectural.
-/
open IntermediateField Complex
open scoped BigOperators
namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R2

theorem integer_rel {n : ℕ} {z : Fin n → ℂ} (hz : LinearIndependent ℚ z)
    (c : Fin n → ℤ) (h : ∑ i, (c i : ℂ) * z i = 0) (i : Fin n) : c i = 0 := by
  have hr : ∑ j, (c j : ℚ) • z j = 0 := by simpa [Rat.smul_def] using h
  exact_mod_cast Fintype.linearIndependent_iff.mp hz (fun j => (c j : ℚ)) hr i

theorem period_of_product {n : ℕ} (z : Fin n → ℂ) (c : Fin n → ℤ)
    (h : ∏ i, (exp (z i))^(c i) = 1) :
    ∃ k : ℤ, ∑ i, (c i : ℂ) * z i = k * (2 * Real.pi * I) := by
  apply exp_eq_one_iff.mp
  simpa only [exp_sum, exp_int_mul] using h

theorem delete_relation {z : Fin 3 → ℂ} (hz : LinearIndependent ℚ z) (c : Fin 3 → ℤ)
    (j : Fin 3) (hj : c j ≠ 0) (k : ℤ) (hk : k ≠ 0)
    (hc : ∑ i, (c i : ℂ) * z i = k * (2 * Real.pi * I)) :
    ∀ b : Fin 2 → ℤ, (∏ i, exp (z (j.succAbove i)) ^ b i) = 1 → ∀ i, b i = 0 := by
  intro b hb
  obtain ⟨l,hl⟩ := period_of_product (z ∘ j.succAbove) b hb
  let d : Fin 3 → ℤ := j.insertNth 0 b
  have hd : ∑ i, (d i : ℂ) * z i = l * (2 * Real.pi * I) := by
    rw [Fin.sum_univ_succAbove _ j]
    simpa [d, Function.comp_def] using hl
  have hzero : ∑ i, (((k * d i - l * c i : ℤ) : ℂ) * z i) = 0 := by
    push_cast
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hd]
    ring
  have rel := integer_rel hz (fun i => k * d i - l * c i) hzero
  have hl0 : l = 0 := by
    have h := rel j
    simpa [d,hj] using h
  intro i
  have h := rel (j.succAbove i)
  simpa [d,hl0,hk] using h

theorem nonzero_period_mem {n : ℕ} (z : Fin n → ℂ) (c : Fin n → ℤ) (k : ℤ)
    (hk : k ≠ 0) (hc : ∑ i, (c i : ℂ) * z i = k * (2 * Real.pi * I)) :
    2 * (Real.pi : ℂ) * I ∈ adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)) := by
  let K := adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))
  have hs : ∑ i, (c i : ℂ) * z i ∈ K := K.sum_mem fun j _ =>
    K.mul_mem (K.intCast_mem _) (subset_adjoin _ _ (Or.inl ⟨j,rfl⟩))
  have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd := K.div_mem hs (K.intCast_mem k)
  rwa [hc, mul_div_cancel_left₀ _ hkn] at hd


/-- Scaling puts all logarithms simultaneously inside the principal strip. -/
theorem principal_scale {n : ℕ} (z : Fin n → ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, log (exp (z i / N)) = z i / N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 + ∑ i, |(z i).im|)
  have hs := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ => abs_nonneg (z i).im
  have hpos : 0 < (N : ℝ) := by linarith
  refine ⟨N, by exact_mod_cast hpos, ?_⟩
  intro i
  have hi := Finset.single_le_sum (f := fun j => |(z j).im|)
    (fun j _ => abs_nonneg (z j).im) (Finset.mem_univ i)
  have habs : |(z i).im| < N := by linarith
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  have ha : -1 < (z i).im / N := (lt_div_iff₀ hpos).mpr (by linarith)
  have hb : (z i).im / N < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  apply Complex.log_exp <;> rw [Complex.div_natCast_im] <;> linarith [Real.pi_gt_three]

theorem pow_exchange (w : ℂ) (c : ℤ) (N : ℕ) : (w ^ N) ^ c = (w ^ c) ^ N := by
  simp only [← zpow_natCast, ← zpow_mul, mul_comm]

theorem field_mono (A B : IntermediateField ℚ ℂ) (h : A ≤ B) :
    Algebra.trdeg ℚ A ≤ Algebra.trdeg ℚ B :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

theorem power_mem_closure (K : IntermediateField ℚ ℂ) {x : ℂ} {N : ℕ}
    (hN : 0 < N) (hx : x^N ∈ K) : x ∈ algebraicClosure K ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow hN
  exact isIntegral_algebraMap (x := (⟨x^N,hx⟩ : K))

theorem closure_trdeg (K : IntermediateField ℚ ℂ) :
    Algebra.trdeg ℚ ((algebraicClosure K ℂ).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
  have ht := trdeg_add_eq ℚ K (A := algebraicClosure K ℂ)
  rw [trdeg_eq_zero (R := K) (A := algebraicClosure K ℂ), add_zero] at ht
  exact ht.symm

/-- Two multiplicatively independent numbers, with the exponential period retained. -/
def H1 : Prop := ∀ w : Fin 2 → ℂ, (∀ i, w i ≠ 0) →
    (∀ c : Fin 2 → ℤ, (∏ i, w i ^ c i) = 1 → ∀ i, c i = 0) →
    ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (adjoin ℚ (insert (2 * (Real.pi : ℂ) * I) (Set.range w ∪ Set.range (log ∘ w))))

/-- Three multiplicatively independent numbers and their principal logarithms. -/
def H2 : Prop := ∀ w : Fin 3 → ℂ, (∀ i, w i ≠ 0) →
    (∀ c : Fin 3 → ℤ, (∏ i, w i ^ c i) = 1 → ∀ i, c i = 0) →
    ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (adjoin ℚ (Set.range w ∪ Set.range (log ∘ w)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H2 := by
  intro hpair htriple z hz
  let K := adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))
  have hzmem (i) : z i ∈ K := subset_adjoin _ _ (Or.inl ⟨i,rfl⟩)
  have hemem (i) : exp (z i) ∈ K := subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)
  by_cases hi : ∀ c : Fin 3 → ℤ, (∏ i, exp (z i)^c i) = 1 → ∀ i, c i = 0
  · obtain ⟨N,hN,hlog⟩ := principal_scale z
    let w : Fin 3 → ℂ := fun i => exp (z i / N)
    have hpow (i) : w i ^ N = exp (z i) := by
      rw [show w i = exp (z i / N) from rfl, ← Complex.exp_nat_mul]
      congr 1
      have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hn]
    have hw := htriple w (fun _ => exp_ne_zero _) (by
      intro c hc
      apply hi c
      simp_rw [← hpow, pow_exchange, Finset.prod_pow, hc, one_pow])
    let F := (algebraicClosure K ℂ).restrictScalars ℚ
    have hle : adjoin ℚ (Set.range w ∪ Set.range (log ∘ w)) ≤ F := by
      apply adjoin_le_iff.mpr
      rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact power_mem_closure K hN ((hpow i).symm ▸ hemem i)
      · change log (exp (z i / N)) ∈ algebraicClosure K ℂ
        rw [hlog]
        apply power_mem_closure K (N := 1) (by decide)
        simpa using K.div_mem (hzmem i) (K.natCast_mem N)
    exact (hw.trans (field_mono _ F hle)).trans_eq (closure_trdeg K)
  · push Not at hi
    obtain ⟨c,hc,j,hj⟩ := hi
    obtain ⟨k,hk⟩ := period_of_product z c hc
    have hk0 : k ≠ 0 := fun H => hj (integer_rel hz c (by simpa [H] using hk) j)
    have hp := nonzero_period_mem z c k hk0 hk
    let w : Fin 2 → ℂ := fun i => exp (z (j.succAbove i))
    have hw := hpair w (fun _ => exp_ne_zero _) (delete_relation hz c j hj k hk0 hk)
    apply hw.trans
    apply field_mono _ K (adjoin_le_iff.mpr ?_)
    rintro x (rfl | (⟨i,rfl⟩ | ⟨i,rfl⟩))
    · exact hp
    · exact hemem _
    · change log (exp (z (j.succAbove i))) ∈ K
      obtain ⟨l,hl⟩ := log_exp_exists (z (j.succAbove i))
      rw [hl]
      exact K.add_mem (hzmem _) (K.mul_mem (K.intCast_mem l) hp)

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R2
