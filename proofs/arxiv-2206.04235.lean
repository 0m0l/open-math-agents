import OMAStatements.S_arxiv_2206_04235
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.Deep2206

noncomputable def nu (q : unitInterval) : Measure (ℤ × ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ × ℤ => bernoulliMeasure true false q

lemma berT (q : unitInterval) : bernoulliMeasure true false q {true} = ENNReal.ofReal q := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
  rw [show (q : ℝ) = ((unitInterval.toNNReal q : NNReal) : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]

lemma berF (q : unitInterval) : bernoulliMeasure true false q {false} = ENNReal.ofReal (1 - q) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
  rw [← unitInterval.coe_symm_eq,
    show ((unitInterval.symm q : unitInterval) : ℝ) = ((unitInterval.toNNReal (unitInterval.symm q) : NNReal) : ℝ) from rfl,
    ENNReal.ofReal_coe_nnreal]

lemma nu_eval (q : unitInterval) (z : ℤ × ℤ) : nu q {ω | ω z = true} = ENNReal.ofReal q := by
  have : {ω : ℤ × ℤ → Bool | ω z = true} = Set.pi (↑({z} : Finset (ℤ × ℤ))) (fun _ => {true}) := by
    ext ω; simp
  rw [this, nu, Measure.infinitePi_pi (μ := fun _ => bernoulliMeasure true false q) (fun _ _ => measurableSet_singleton _),
    Finset.prod_singleton]
  exact berT q

noncomputable def cyl (x t : ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  insert (x, t) (insert (x + (n+1), t+1) (insert (x - (n+1), t+1)
    ((Finset.Ioo (-((n:ℤ)+1)) ((n:ℤ)+1)).image (fun y => (x + y, t + 1)))))

def sets (x t : ℤ) (n : ℕ) (z : ℤ × ℤ) : Set Bool :=
  if z = (x, t) ∨ z = (x + (n+1), t+1) ∨ z = (x - (n+1), t+1) then {true} else {false}

def E (x t : ℤ) (n : ℕ) : Set (ℤ × ℤ → Bool) :=
  {ω | ω (x, t) = true ∧ ω (x + (n+1), t+1) = true ∧ ω (x - (n+1), t+1) = true ∧
    ∀ y : ℤ, |y| < (n:ℤ) + 1 → ω (x + y, t + 1) = false}

lemma E_eq (x t : ℤ) (n : ℕ) : E x t n = Set.pi ↑(cyl x t n) (sets x t n) := by
  ext ω
  simp only [E, cyl, sets, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_image,
    Set.mem_insert_iff, Finset.coe_Ioo, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    rcases hz with rfl | rfl | rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · have hne : ¬ ((x + y, t + 1) = (x, t) ∨ (x + y, t + 1) = (x + (n+1), t+1) ∨
          (x + y, t + 1) = (x - (n+1), t+1)) := by
        simp only [Prod.mk.injEq]; omega
      rw [if_neg hne]
      simp only [Set.mem_singleton_iff]
      exact h4 y (abs_lt.mpr ⟨hy1, hy2⟩)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h (x, t) (Or.inl rfl)
    · simpa using h (x + (n+1), t+1) (Or.inr (Or.inl rfl))
    · simpa using h (x - (n+1), t+1) (Or.inr (Or.inr (Or.inl rfl)))
    · intro y hy
      have hy' := abs_lt.mp hy
      have hm := h (x + y, t + 1) (Or.inr (Or.inr (Or.inr ⟨y, ⟨hy'.1, hy'.2⟩, rfl⟩)))
      have hne : ¬ ((x + y, t + 1) = (x, t) ∨ (x + y, t + 1) = (x + (n+1), t+1) ∨
          (x + y, t + 1) = (x - (n+1), t+1)) := by
        simp only [Prod.mk.injEq]; omega
      rw [if_neg hne] at hm
      simpa using hm

lemma nu_E (q : unitInterval) (x t : ℤ) (n : ℕ) :
    nu q (E x t n) = ENNReal.ofReal q ^ 3 * ENNReal.ofReal (1 - q) ^ (2 * n + 1) := by
  rw [E_eq, nu, Measure.infinitePi_pi (μ := fun _ => bernoulliMeasure true false q) (fun _ _ => (Set.toFinite _).measurableSet), cyl]
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_image]
  · have hc : ∀ y ∈ Finset.Ioo (-((n:ℤ)+1)) ((n:ℤ)+1),
        bernoulliMeasure true false q (sets x t n (x + y, t + 1)) = ENNReal.ofReal (1 - q) := by
      intro y hy
      rw [Finset.mem_Ioo] at hy
      have hne : ¬ ((x + y, t + 1) = (x, t) ∨ (x + y, t + 1) = (x + (n+1), t+1) ∨
          (x + y, t + 1) = (x - (n+1), t+1)) := by
        simp only [Prod.mk.injEq]; omega
      rw [sets, if_neg hne, berF]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Int.card_Ioo]
    simp only [sets, true_or, or_true, if_true, berT]
    have : (((n:ℤ) + 1 - -((n:ℤ) + 1) - 1).toNat) = 2 * n + 1 := by omega
    rw [this]
    ring
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    omega
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_or, not_exists, not_and]
    (try and_intros) <;> intros <;> omega
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_or, not_exists, not_and]
    (try and_intros) <;> intros <;> omega
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_or, not_exists, not_and]
    (try and_intros) <;> intros <;> omega


def Tω (x t : ℤ) : Set (ℤ × ℤ → Bool) :=
  {ω | ω (x, t) = true ∧ ∃ d : ℕ, 0 < d ∧ ω (x + d, t + 1) = true ∧ ω (x - d, t + 1) = true ∧
    ∀ y : ℤ, |y| < d → ω (x + y, t + 1) = false}

lemma T_eq (x t : ℤ) : Tω x t = ⋃ n : ℕ, E x t n := by
  ext ω
  simp only [Tω, E, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, d, hd, h1, h2, h3⟩
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    push_cast at h1 h2 h3
    exact ⟨n, h0, h1, h2, h3⟩
  · rintro ⟨n, h0, h1, h2, h3⟩
    refine ⟨h0, n + 1, by omega, ?_, ?_, ?_⟩ <;> push_cast <;> assumption

lemma E_disj (x t : ℤ) : Pairwise (fun n m => Disjoint (E x t n) (E x t m)) := by
  have key : ∀ n m : ℕ, n < m → Disjoint (E x t n) (E x t m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1, _, _⟩ ⟨_, _, _, h4⟩
    have hlt : |((n:ℤ) + 1)| < (m:ℤ) + 1 := by
      rw [abs_of_pos (by positivity)]; omega
    have := h4 ((n:ℤ)+1) hlt
    rw [h1] at this
    simp at this
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact key n m h
  · exact (key m n h).symm

lemma nu_T (q : unitInterval) (x t : ℤ) :
    nu q (Tω x t) = ∑' n : ℕ, ENNReal.ofReal q ^ 3 * ENNReal.ofReal (1 - q) ^ (2 * n + 1) := by
  rw [T_eq, measure_iUnion (E_disj x t) (fun n => by
    rw [E_eq]; exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => (Set.toFinite _).measurableSet))]
  congr 1
  ext n
  exact nu_E q x t n

lemma tsum_val (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    ∑' n : ℕ, ENNReal.ofReal p ^ 3 * ENNReal.ofReal (1 - p) ^ (2 * n + 1) =
      ENNReal.ofReal (p ^ 2 * (1 - p) / (2 - p)) := by
  have hr0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
  have hr1 : (1 - p) ^ 2 < 1 := by nlinarith
  have hterm : ∀ n : ℕ, ENNReal.ofReal p ^ 3 * ENNReal.ofReal (1 - p) ^ (2 * n + 1) =
      ENNReal.ofReal (p ^ 3 * (1 - p) * ((1 - p) ^ 2) ^ n) := by
    intro n
    have : p ^ 3 * (1 - p) * ((1 - p) ^ 2) ^ n = p ^ 3 * (1 - p) ^ (2 * n + 1) := by
      rw [← pow_mul, pow_succ]; ring
    rw [this, ENNReal.ofReal_mul (pow_pos h0 3).le, ENNReal.ofReal_pow h0.le,
      ENNReal.ofReal_pow (by linarith)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (mul_nonneg (pow_pos h0 3).le (by linarith)) (pow_nonneg hr0 _))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1]
  congr 1
  have : (2 - p) ≠ 0 := by linarith
  have : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

lemma theta_zero (e : OMA.S_arxiv_2206_04235.Env) (z : ℤ × ℤ) :
    OMA.S_arxiv_2206_04235.theta e z = 0 ↔ e.2.1 z = true := by
  unfold OMA.S_arxiv_2206_04235.theta
  split_ifs <;> simp_all

end OMA.Deep2206

open MeasureTheory ProbabilityTheory OMA.Deep2206 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04235.main := by
  intro p ε hp0 hp1 x t
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have h2ne : (2 : ℝ) - p ≠ 0 := by linarith
  have hA : {e : OMA.S_arxiv_2206_04235.Env | e.1 (x, t) = true} =
      {ω : ℤ × ℤ → Bool | ω (x, t) = true} ×ˢ Set.univ := by
    ext e; simp
  have hOm : MeasurableSet {ω : ℤ × ℤ → Bool | ω (x, t) = true} :=
    measurableSet_eq_fun (measurable_pi_apply (x, t)) measurable_const
  have hAm : MeasurableSet {e : OMA.S_arxiv_2206_04235.Env | e.1 (x, t) = true} := by
    rw [hA]; exact hOm.prod MeasurableSet.univ
  have hμA : OMA.S_arxiv_2206_04235.envLaw p ε {e | e.1 (x, t) = true} = ENNReal.ofReal p := by
    rw [hA, OMA.S_arxiv_2206_04235.envLaw, Measure.prod_prod, measure_univ, mul_one]
    exact nu_eval p (x, t)
  have hAB : {e : OMA.S_arxiv_2206_04235.Env | e.1 (x, t) = true} ∩
      {e | OMA.S_arxiv_2206_04235.tie e x t} = Tω x t ×ˢ Set.univ := by
    ext e; simp [OMA.S_arxiv_2206_04235.tie, Tω]
  have hAB2 : {e : OMA.S_arxiv_2206_04235.Env | e.1 (x, t) = true} ∩
      {e | OMA.S_arxiv_2206_04235.tie e x t ∧ OMA.S_arxiv_2206_04235.theta e (x, t) = 0} =
      Tω x t ×ˢ ({k : ℤ × ℤ → Bool | k (x, t) = true} ×ˢ Set.univ) := by
    ext e; simp [OMA.S_arxiv_2206_04235.tie, Tω, theta_zero]; tauto
  have hX : (0 : ℝ) ≤ p ^ 2 * (1 - p) / (2 - p) := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · linarith
  have hY : (0 : ℝ) ≤ (p : ℝ)⁻¹ := (inv_pos.mpr hp0).le
  refine ⟨?_, ?_⟩
  · rw [cond_apply hAm, hAB, hμA, OMA.S_arxiv_2206_04235.envLaw, Measure.prod_prod, measure_univ,
      mul_one]
    change (ENNReal.ofReal p)⁻¹ * nu p (Tω x t) = _
    rw [nu_T, tsum_val p hp0 hp1, ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul hY]
    congr 1
    field_simp
  · rw [cond_apply hAm, hAB2, hμA, OMA.S_arxiv_2206_04235.envLaw, Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one]
    change (ENNReal.ofReal p)⁻¹ * (nu p (Tω x t) * nu ε {k | k (x, t) = true}) = _
    rw [nu_T, tsum_val p hp0 hp1, nu_eval, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hY]
    congr 1
    field_simp
