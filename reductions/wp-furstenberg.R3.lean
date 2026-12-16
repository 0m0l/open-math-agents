import OMAStatements.S_wp_furstenberg

/-! Lacunary correlation obstruction. Pairwise differences on the
antichain 2^(B-i) 3^i strip down to 3^d - 2^d by invariance.
A nonzero coefficient forces relatively dense positive correlations. -/
namespace OMA.R_wp_furstenberg_R3
open OMA.S_wp_furstenberg MeasureTheory Finset ComplexConjugate

theorem separated (P : ℕ → Prop)
    (gaps : ∀ L : ℕ, ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a+L → P d)
    (m : ℕ) : ∃ S : Finset ℕ, S.card = m ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → P (j-i) := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨S,hS,h⟩ := ih
    let B := S.sup id
    have bd (i : ℕ) (hi : i ∈ S) : i ≤ B := le_sup (f := id) hi
    obtain ⟨a,ha⟩ := gaps (B+1)
    let x := a+(B+1)
    have hx : x ∉ S := fun hi => by have := bd x hi; unfold x at *; omega
    refine ⟨insert x S,by rw [card_insert_of_notMem hx,hS],?_⟩
    intro i hi j hj hij
    have hj' : j ≤ x := by
      rcases mem_insert.mp hj with rfl|hj
      · exact le_rfl
      · have := bd j hj; unfold x; omega
    have hi' := (mem_insert.mp hi).resolve_left (ne_of_lt (hij.trans_le hj'))
    rcases mem_insert.mp hj with rfl|hj
    · have := bd i hi'
      apply ha <;> unfold x <;> omega
    · exact h i hi' j hj hij

theorem strip (μ : Measure Circle1) {r : ℕ} (hr : MeasurePreserving (mulBy r) μ μ)
    (k : ℤ) (a : ℕ) :
    (∫ x, fourier (k * (r : ℤ)^a) x ∂μ) = ∫ x, fourier k x ∂μ := by
  have hp := hr.iterate a
  unfold mulBy at hp
  rw [smul_iterate] at hp
  have h := integral_map (μ := μ) hp.measurable.aemeasurable
    ((fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable)
  rw [hp.map_eq] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  simp only [fourier_apply,mul_smul,← Nat.cast_pow,natCast_zsmul]

theorem stripBoth (μ : Measure Circle1) (h₂ : MeasurePreserving (mulBy 2) μ μ)
    (h₃ : MeasurePreserving (mulBy 3) μ μ) (k : ℤ) (a b : ℕ) :
    (∫ x, fourier (k * 2^a * 3^b) x ∂μ) = ∫ x, fourier k x ∂μ := by
  simpa using (strip μ h₃ (k * 2^a) b).trans (by simpa using strip μ h₂ k a)

theorem squareMean (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (g : Circle1 → ℂ) (hg : Continuous g) :
    ‖∫ x, g x ∂μ‖^2 ≤ (∫ x, g x * conj (g x) ∂μ).re := by
  let c := ‖∫ x, g x ∂μ‖
  have h := hg.norm.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun x => ‖g x‖^2) μ := (hg.norm.pow 2).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hi := integral_mono (h.const_mul (2*c)) (hsq.add (integrable_const (c^2)))
    (show (fun x => 2*c * ‖g x‖) ≤ (fun x => ‖g x‖^2) + (fun _ => c^2) from
      fun x => by change 2*c*‖g x‖ ≤ ‖g x‖^2+c^2; nlinarith [sq_nonneg (c-‖g x‖)])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add hsq (integrable_const _),integral_const] at hi
  have hk : c ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm _
  simp only [probReal_univ,one_smul] at hi
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.ofReal_re]
  change c^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ c by unfold c; positivity)]

theorem gram (μ : Measure Circle1) [IsProbabilityMeasure μ] (S : Finset ℕ)
    (f : ℕ → ℤ) (z : ℂ)
    (hz : ∀ i ∈ S, (∫ x, fourier (f i) x ∂μ) = z)
    (ε : ℝ) (he : 0 ≤ ε)
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∫ x, fourier (f i - f j) x ∂μ).re ≤ ε) :
    (S.card : ℝ)^2 * ‖z‖^2 ≤ S.card * (1 + S.card * ε) := by
  let g := fun x : Circle1 => ∑ i ∈ S, fourier (f i) x
  have hint (k : ℤ) : Integrable (fourier k) μ :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := squareMean μ g (by unfold g; fun_prop)
  have mean : (∫ x, g x ∂μ) = (S.card : ℂ) * z := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hint (f i)),sum_congr rfl hz]
    simp
  have prod (x : Circle1) : g x * conj (g x) =
      ∑ i ∈ S, ∑ j ∈ S, fourier (f i - f j) x := by
    simp only [g, map_sum, sum_mul, mul_sum, sub_eq_add_neg, fourier_add, fourier_neg]
    rw [sum_comm]
  rw [mean,norm_mul,Complex.norm_natCast,mul_pow] at h
  apply h.trans
  simp_rw [prod]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint (f i - f j))),
    Complex.re_sum]
  apply le_trans _ (show (∑ _i ∈ S, (1 + S.card * ε)) ≤ _ by simp; exact le_of_eq (by ring))
  apply sum_le_sum
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hint (f i - f j)),Complex.re_sum]
  calc
    _ ≤ ∑ j ∈ S, ((if i = j then (1:ℝ) else 0) + ε) := by
      apply sum_le_sum
      intro j hj
      by_cases e : i = j
      · subst j
        simp [he]
      · simpa [e] using ho i hi j hj e
    _ = _ := by simp [sum_add_distrib,hi]

theorem gapCriterion (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (k : ℤ) (ε : ℝ) (he : 0 ≤ ε)
    (hg : ∀ L : ℕ, ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a+L →
      (∫ x, fourier (k*(3^d-2^d)) x ∂μ).re ≤ ε) :
    ‖∫ x, fourier k x ∂μ‖^2 ≤ ε := by
  by_contra! h
  let w := ‖∫ x, fourier k x ∂μ‖^2
  have hw : 0 < w-ε := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(w-ε))
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  obtain ⟨S,hS,hg'⟩ := separated _ hg m
  let B := S.sup id
  let f := fun i : ℕ => k * 2^(B-i) * 3^i
  have ht (i : ℕ) (hi : i ∈ S) (j : ℕ) (_hj : j ∈ S) (hij : j < i) :
      (∫ x, fourier (f i - f j) x ∂μ).re ≤ ε := by
    have hb : i ≤ B := le_sup (f := id) hi
    have eq : f i - f j = k*(3^(i-j)-2^(i-j))*2^(B-i)*3^j := by
      unfold f
      rw [show B-j = i-j+(B-i) by omega, pow_add,
        show (3:ℤ)^i = 3^(i-j)*3^j by rw [← pow_add,Nat.sub_add_cancel hij.le]]
      ring
    rw [eq,stripBoth μ h₂ h₃]
    exact hg' j _hj i hi hij
  have ho (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
      (∫ x, fourier (f i - f j) x ∂μ).re ≤ ε := by
    rcases lt_or_gt_of_ne hne with l|l
    · rw [← neg_sub (f j) (f i)]
      simp only [fourier_neg,integral_conj,Complex.conj_re]
      exact ht j hj i hi l
    exact ht i hi j hj l
  have q := gram μ S f _ (fun i _ => stripBoth μ h₂ h₃ k (B-i) i) ε he ho
  rw [hS] at q
  have lt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hw).mp hm) hm0
  change (m : ℝ)^2*w ≤ _ at q
  linarith

/-- Fourier uniqueness against Haar, separated from the dynamical step. -/
def H1 : Prop := ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
  (∀ k : ℤ, k ≠ 0 → (∫ x, fourier k x ∂μ) = 0) → μ = volume

/-- Arbitrarily long one-sided small-correlation blocks. The block can
start anywhere; no decay estimate or control of negative peaks is required. -/
def H2 : Prop := ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
  MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
  (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
    μ A = 0 ∨ μ Aᶜ = 0) →
  (¬∃ S : Set Circle1, S.Countable ∧ μ Sᶜ = 0) →
  ∀ k : ℤ, k ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∀ L : ℕ, ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
      (∫ x, fourier (k*(3^d-2^d)) x ∂μ).re ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_wp_furstenberg.main := by
  intro h₁ h₂ μ hp h2 h3 herg
  by_cases ha : ∃ S : Set Circle1, S.Countable ∧ μ Sᶜ = 0
  · exact Or.inr ha
  left
  apply h₁ μ hp
  intro k hk
  by_contra h
  have pos := sq_pos_of_pos (norm_pos_iff.mpr h)
  have half := half_pos pos
  exact (not_le.mpr (half_lt_self pos))
    (gapCriterion μ h2 h3 k _ half.le (h₂ μ hp h2 h3 herg ha k hk _ half))

end OMA.R_wp_furstenberg_R3
