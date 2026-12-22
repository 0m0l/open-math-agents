import OMAStatements.S_erdos_524
import Mathlib

open OMA.S_erdos_524
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace OMA.Erdos524

private noncomputable def μ : Measure ℝ := volume.restrict (Ico 0 1)

private lemma μ_eq : μ = volume.restrict (Ioo 0 1) := by
  apply Measure.restrict_congr_set
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    simp [ae_iff]
  filter_upwards [h] with t ht
  change (0 ≤ t ∧ t < 1) = (0 < t ∧ t < 1)
  simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), ht, or_false]

private instance : IsProbabilityMeasure μ :=
  ⟨by simp [μ, Real.volume_Ico]⟩

private noncomputable def bit (i : ℕ) (t : ℝ) : Bool := digit t (i + 1) == 1

private lemma bit_measurable (i : ℕ) : Measurable (bit i) :=
  (measurable_of_countable (fun a : ℕ => a % 2 == 1)).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private def word (n : ℕ) (a : Fin (2 ^ n)) (i : Fin n) : Bool :=
  ((a : ℕ) / 2 ^ (n - (i + 1))) % 2 == 1

private lemma word_bijective (n : ℕ) : Function.Bijective (word n) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  induction n with
  | zero =>
    intro a b _
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp at ha hb
    omega
  | succ n ih =>
    intro a b h
    have ha : (a : ℕ) / 2 < 2 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [pow_succ] using a.isLt
    have hb : (b : ℕ) / 2 < 2 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [pow_succ] using b.isLt
    have hab := @ih ⟨_, ha⟩ ⟨_, hb⟩ (by
      funext i
      have hh := congrFun h i.castSucc
      simpa [word, Nat.div_div_eq_div_mul, show n + 1 - ((i : ℕ) + 1) =
        n - ((i : ℕ) + 1) + 1 by omega, pow_succ, mul_comm] using hh)
    have hdiv : (a : ℕ) / 2 = (b : ℕ) / 2 := congrArg Fin.val hab
    have hlast := congrFun h (Fin.last n)
    simp only [word, Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one] at hlast
    have hlast' : (a : ℕ) % 2 = 1 ↔ (b : ℕ) % 2 = 1 := by
      simpa only [beq_iff_eq] using (iff_of_eq (congrArg (fun x : Bool => x = true) hlast))
    have ham := Nat.mod_lt (a : ℕ) (by decide : 0 < 2)
    have hbm := Nat.mod_lt (b : ℕ) (by decide : 0 < 2)
    have hm : (a : ℕ) % 2 = (b : ℕ) % 2 := by
      by_cases h₁ : (a : ℕ) % 2 = 1
      · have := hlast'.mp h₁
        omega
      · by_contra hn
        have h₂ : (b : ℕ) % 2 = 1 := by omega
        exact h₁ (hlast'.mpr h₂)
    apply Fin.ext
    omega

private lemma floor_dyadic (t : ℝ) {k n : ℕ} (h : k ≤ n) :
    ⌊(2 : ℝ) ^ k * t⌋₊ = ⌊(2 : ℝ) ^ n * t⌋₊ / 2 ^ (n - k) := by
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  have he : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [he, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

private lemma floor_cell (n : ℕ) (a : Fin (2 ^ n)) :
    μ {t | ⌊(2 : ℝ) ^ n * t⌋₊ = (a : ℕ)} =
      ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have ha : (a : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast a.isLt
  have hs : {t | ⌊(2 : ℝ) ^ n * t⌋₊ = (a : ℕ)} ∩ Ico 0 1 =
      Ico ((a : ℝ) / 2 ^ n) (((a : ℝ) + 1) / 2 ^ n) := by
    ext t
    change (⌊(2 : ℝ) ^ n * t⌋₊ = (a : ℕ) ∧ (0 ≤ t ∧ t < 1)) ↔
      (a : ℝ) / 2 ^ n ≤ t ∧ t < ((a : ℝ) + 1) / 2 ^ n
    constructor
    · rintro ⟨hf, ht, _⟩
      rcases (Nat.floor_eq_iff (mul_nonneg hpos.le ht)).1 hf with ⟨hl, hu⟩
      exact ⟨(div_le_iff₀ hpos).2 (by simpa [mul_comm] using hl),
        (lt_div_iff₀ hpos).2 (by simpa [mul_comm] using hu)⟩
    · rintro ⟨hl, hu⟩
      have ht : 0 ≤ t := (by positivity : 0 ≤ (a : ℝ) / 2 ^ n).trans hl
      refine ⟨(Nat.floor_eq_iff (mul_nonneg hpos.le ht)).2 ⟨?_, ?_⟩, ht, ?_⟩
      · simpa [mul_comm] using (div_le_iff₀ hpos).1 hl
      · simpa [mul_comm] using (lt_div_iff₀ hpos).1 hu
      · exact hu.trans_le ((div_le_iff₀ hpos).2 (by simpa using ha))
  rw [μ, Measure.restrict_apply, hs, Real.volume_Ico, ← sub_div]
  have h : ((a : ℝ) + 1 - (a : ℝ)) / 2 ^ n = ((2 : ℝ)⁻¹) ^ n := by
    rw [add_sub_cancel_left, one_div, inv_pow]
  rw [h, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  · norm_num
  · exact (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
      (measurableSet_singleton (a : ℕ))

private noncomputable def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fair, Measure.count_apply_finite]

private instance : IsProbabilityMeasure fair := by
  constructor
  rw [fair, Measure.smul_apply, Measure.count_apply_finite _ (Set.toFinite _)]
  norm_num
  change (2 : ℝ≥0∞)⁻¹ * 2 = 1
  exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by simp)

private lemma prefix_law (n : ℕ) :
    Measure.map (fun t (i : Fin n) => bit i t) μ =
      Measure.pi (fun _ : Fin n => fair) := by
  apply Measure.ext_of_singleton
  intro b
  obtain ⟨a, rfl⟩ := (word_bijective n).surjective b
  have hm : Measurable (fun t (i : Fin n) => bit i t) :=
    measurable_pi_lambda _ fun i => bit_measurable i
  rw [Measure.pi_singleton, Measure.map_apply hm (measurableSet_singleton _)]
  simp only [fair_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← floor_cell n a]
  apply measure_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico 0 1)
    measurableSet_Ico] with t ht
  have hlt : ⌊(2 : ℝ) ^ n * t⌋₊ < 2 ^ n := by
    apply (Nat.floor_lt (mul_nonneg (by positivity) ht.1)).2
    push_cast
    simpa using mul_lt_mul_of_pos_left ht.2 (by positivity : (0 : ℝ) < 2 ^ n)
  let c : Fin (2 ^ n) := ⟨_, hlt⟩
  have hc : (fun i : Fin n => bit i t) = word n c := by
    funext i
    simp [bit, digit, word, c, floor_dyadic t (Nat.succ_le_of_lt i.isLt)]
  change ((fun i : Fin n => bit i t) = word n a) = ((c : ℕ) = (a : ℕ))
  rw [hc]
  exact propext ⟨fun h => congrArg Fin.val ((word_bijective n).injective h),
    fun h => congrArg (word n) (Fin.ext h)⟩

private lemma bit_law (i : ℕ) : Measure.map (bit i) μ = fair := by
  let j : Fin (i + 1) := Fin.last i
  have hm : Measurable (fun t (k : Fin (i + 1)) => bit k t) :=
    measurable_pi_lambda _ fun k => bit_measurable k
  have hh : bit i = (fun w : Fin (i + 1) → Bool => w j) ∘
      (fun t (k : Fin (i + 1)) => bit k t) := rfl
  rw [hh, ← Measure.map_map (measurable_pi_apply j) hm, prefix_law]
  exact (measurePreserving_eval _ j).map_eq

private lemma bit_indep : iIndepFun bit μ := by
  rw [iIndepFun_iff_finset]
  intro s
  let n := s.sup id + 1
  let e (i : s) : Fin n := ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg Fin.val h)
  suffices hh : iIndepFun (fun (i : Fin n) => bit i) μ by
    have hh' := hh.precomp (g := e) he
    exact hh'
  exact (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin n => (bit_measurable i).aemeasurable)).2 (by simp_rw [prefix_law, bit_law])

private def sign (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def coeff (i : ℕ) (t : ℝ) : ℝ := sign (bit i t)

private lemma coeff_eq (i : ℕ) (t : ℝ) :
    coeff i t = (-1 : ℝ) ^ digit t (i + 1) := by
  have h : digit t (i + 1) < 2 := Nat.mod_lt _ (by decide)
  have he : digit t (i + 1) = 0 ∨ digit t (i + 1) = 1 := by omega
  rcases he with he | he <;> simp [coeff, sign, bit, he]

private lemma abs_coeff (i : ℕ) (t : ℝ) : |coeff i t| = 1 := by
  rw [coeff_eq, abs_pow]
  norm_num

private noncomputable def P (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ i ∈ range n, coeff i t * x ^ (i + 1)

private lemma P_eq (n : ℕ) (t x : ℝ) :
    P n t x = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ digit t k * x ^ k := by
  unfold P
  simp_rw [coeff_eq]
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · simp

private lemma P_bound (n : ℕ) (t x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |P n t x| ≤ n := by
  have h : |x| ≤ 1 := abs_le.mpr hx
  calc
    |P n t x| ≤ ∑ i ∈ range n, |coeff i t * x ^ (i + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [abs_mul, abs_coeff, one_mul, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) h
    _ = n := by simp

private lemma inner_sup (n : ℕ) (t x : ℝ) :
    (⨆ _ : x ∈ Set.Icc (-1 : ℝ) 1, |P n t x|) =
      if x ∈ Set.Icc (-1 : ℝ) 1 then |P n t x| else 0 := by
  split_ifs with h
  · exact ciSup_pos h
  · rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun hx => h hx⟩, Real.sSup_empty]

private lemma M_eq (n : ℕ) (t : ℝ) :
    M n t = ⨆ x : ℝ, if x ∈ Set.Icc (-1 : ℝ) 1 then |P n t x| else 0 := by
  unfold M
  simp_rw [← P_eq, inner_sup]

private lemma P_le_M (n : ℕ) (t x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |P n t x| ≤ M n t := by
  rw [M_eq]
  apply le_ciSup_of_le (c := x)
  · refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    change (if y ∈ Set.Icc (-1 : ℝ) 1 then |P n t y| else 0) ≤ (n : ℝ)
    split_ifs with hy
    · exact P_bound n t y hy
    · positivity
  · simp [hx]

private lemma M_le (n : ℕ) (t B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P n t x| ≤ B) : M n t ≤ B := by
  rw [M_eq]
  apply ciSup_le
  intro x
  split_ifs with hx
  · exact h x hx
  · exact hB


private lemma bits_law {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : Function.Injective f) :
    Measure.map (fun t i => bit (f i) t) μ = Measure.pi (fun _ : ι => fair) := by
  simpa only [bit_law] using
    (bit_indep.precomp hf).map_fun_eq_pi_map (fun i => (bit_measurable (f i)).aemeasurable)

/-- Abel summation bounds a polynomial on the unit interval by the maximum of its partial sums. -/
private lemma abel_bound (a : ℕ → ℝ) (n : ℕ) (r B : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hB : 0 ≤ B) (h : ∀ k ≤ n, |∑ i ∈ range k, a i| ≤ B) :
    |∑ i ∈ range n, a i * r ^ i| ≤ B := by
  cases n with
  | zero => simpa using hB
  | succ n =>
    have hf (i : ℕ) : 0 ≤ r ^ i - r ^ (i + 1) := by
      rw [pow_succ (n := i)]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) hr')
    have he := Finset.sum_range_by_parts (fun i => r ^ i) a (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at he
    simp_rw [mul_comm (a _)]
    rw [he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    calc
      _ ≤ |r ^ n * ∑ i ∈ range (n + 1), a i| +
          ∑ i ∈ range n, |-( (r ^ (i + 1) - r ^ i) *
            ∑ j ∈ range (i + 1), a j)| := by
        exact (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ r ^ n * B + ∑ i ∈ range n, (r ^ i - r ^ (i + 1)) * B := by
        apply add_le_add
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
          exact mul_le_mul_of_nonneg_left (h _ le_rfl) (by positivity)
        · apply Finset.sum_le_sum
          intro i hi
          rw [← neg_mul, neg_sub, abs_mul, abs_of_nonneg (hf i)]
          exact mul_le_mul_of_nonneg_left (h _ (by have := Finset.mem_range.mp hi; omega)) (hf i)
      _ ≤ B := by
        rw [← Finset.sum_mul, ← add_mul, Finset.sum_range_sub' (fun i => r ^ i)]
        simp

private def step (b : Bool) : ℤ := if b then -1 else 1

private lemma step_cast (b : Bool) : (step b : ℝ) = sign b := by
  cases b <;> norm_num [step, sign]

private def walk {n : ℕ} (w : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if (i : ℕ) < k then step (w i) else 0

private def stay (n : ℕ) (R x : ℤ) : Set (Fin n → Bool) :=
  {w | ∀ k ≤ n, |x + walk w k| ≤ R}

private noncomputable def ν (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ => fair)

private instance (n : ℕ) : IsProbabilityMeasure (ν n) := by
  unfold ν
  infer_instance

private noncomputable def survival (n : ℕ) (R x : ℤ) : ℝ :=
  (ν n (stay n R x)).toReal

private lemma walk_zero {n : ℕ} (w : Fin n → Bool) : walk w 0 = 0 := by
  simp [walk]

private lemma walk_succ {n : ℕ} (w : Fin (n + 1) → Bool) (k : ℕ) :
    walk w (k + 1) = step (w 0) + walk (fun i : Fin n => w i.succ) k := by
  simp [walk, Fin.sum_univ_succ]

private lemma stay_succ {n : ℕ} {R x : ℤ} (w : Fin (n + 1) → Bool) :
    w ∈ stay (n + 1) R x ↔
      |x| ≤ R ∧ (fun i : Fin n => w i.succ) ∈ stay n R (x + step (w 0)) := by
  change (∀ k ≤ n + 1, |x + walk w k| ≤ R) ↔ _
  constructor
  · intro h
    refine ⟨by simpa [walk_zero] using h 0 (Nat.zero_le _), ?_⟩
    intro k hk
    simpa [walk_succ, add_assoc] using h (k + 1) (Nat.succ_le_succ hk)
  · rintro ⟨hx, h⟩ k hk
    cases k with
    | zero => simpa [walk_zero] using hx
    | succ k =>
      simpa [walk_succ, add_assoc] using h k (Nat.le_of_succ_le_succ hk)

private lemma survival_zero (R x : ℤ) :
    survival 0 R x = if |x| ≤ R then 1 else 0 := by
  have he : stay 0 R x = if |x| ≤ R then univ else ∅ := by
    ext w
    simp only [stay, Set.mem_ofPred_eq, Nat.le_zero_eq, forall_eq, walk_zero, add_zero]
    split_ifs <;> simp_all
  rw [survival, he]
  split_ifs <;> simp

private lemma survival_succ (n : ℕ) (R x : ℤ) :
    survival (n + 1) R x =
      if |x| ≤ R then (survival n R (x + 1) + survival n R (x - 1)) / 2 else 0 := by
  classical
  split_ifs with h
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) 0
    have hm : Measure.map e (ν (n + 1)) = fair.prod (ν n) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => fair) 0).map_eq
    let A : Set (Bool × (Fin n → Bool)) := {false} ×ˢ stay n R (x + 1)
    let B : Set (Bool × (Fin n → Bool)) := {true} ×ˢ stay n R (x - 1)
    have hpre : e ⁻¹' (A ∪ B) = stay (n + 1) R x := by
      ext w
      have he : e w = (w 0, fun i : Fin n => w i.succ) := by
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
        rfl
      rw [Set.mem_preimage, he, stay_succ]
      cases hb : w 0 <;> simp [A, B, h, step, sub_eq_add_neg]
    have hd : Disjoint A B := by
      refine Set.disjoint_left.mpr ?_
      rintro ⟨b, v⟩ hb hc
      have hb' : b = false := hb.1
      have hc' : b = true := hc.1
      simp_all
    rw [survival, ← hpre, ← Measure.map_apply e.measurable MeasurableSet.of_discrete, hm,
      measure_union hd MeasurableSet.of_discrete]
    simp only [A, B, Measure.prod_prod, fair_singleton]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, survival]
    ring
  · have he : stay (n + 1) R x = ∅ := by
      ext w
      simp [stay_succ, h]
    simp [survival, he]

private lemma survival_nonneg (n : ℕ) (R x : ℤ) : 0 ≤ survival n R x :=
  ENNReal.toReal_nonneg

private lemma survival_maximal (n : ℕ) (R x : ℤ) (hR : 0 < R) :
    1 - survival n R x ≤ ((x : ℝ)^2 + n) / (R : ℝ)^2 := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  induction n generalizing x with
  | zero =>
    rw [survival_zero]
    split_ifs with hx
    · norm_num
      positivity
    · have hx' : (R : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast (lt_of_not_ge hx).le
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [sq_abs (x : ℝ), sq_nonneg ((x : ℝ))]
  | succ n ih =>
    rw [survival_succ]
    split_ifs with hx
    · have h₁ := ih (x + 1)
      have h₂ := ih (x - 1)
      push_cast at h₁ h₂ ⊢
      field_simp [hR'.ne'] at h₁ h₂ ⊢
      nlinarith
    · have hx' : (R : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast (lt_of_not_ge hx).le
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [sq_abs (x : ℝ), Nat.cast_nonneg (α := ℝ) (n + 1)]


private lemma survival_cos (n : ℕ) (R x : ℤ) (hR : 0 ≤ R) :
    (Real.cos (Real.pi / (2 * ((R : ℝ) + 1)))) ^ n *
        (if |x| ≤ R then Real.cos ((x : ℝ) * (Real.pi / (2 * ((R : ℝ) + 1)))) else 0)
      ≤ survival n R x := by
  let θ := Real.pi / (2 * ((R : ℝ) + 1))
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθR : ((R : ℝ) + 1) * θ = Real.pi / 2 := by
    dsimp [θ]
    field_simp
  have hboundary (y : ℤ) (hy : |y| ≤ R + 1) :
      (if |y| ≤ R then Real.cos ((y : ℝ) * θ) else 0) = Real.cos ((y : ℝ) * θ) := by
    split_ifs with h
    · rfl
    · have he : |y| = R + 1 := by omega
      have hy' : y = R + 1 ∨ y = -(R + 1) := by
        rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rcases hy' with hy' | hy'
      · simp [hy', hθR, Real.cos_pi_div_two]
      · rw [hy', Int.cast_neg, Int.cast_add, Int.cast_one, neg_mul, Real.cos_neg, hθR,
          Real.cos_pi_div_two]
  change Real.cos θ ^ n * (if |x| ≤ R then Real.cos ((x : ℝ) * θ) else 0) ≤ _
  induction n generalizing x with
  | zero =>
    rw [survival_zero, pow_zero, one_mul]
    split_ifs
    · exact Real.cos_le_one _
    · exact le_rfl
  | succ n ih =>
    rw [survival_succ]
    split_ifs with hx
    · have h₁ := ih (x + 1)
      have h₂ := ih (x - 1)
      rw [hboundary _ (by have := abs_add_le x (1 : ℤ); norm_num at this; omega)] at h₁
      rw [hboundary _ (by have := abs_sub x (1 : ℤ); norm_num at this; omega)] at h₂
      push_cast at h₁ h₂
      rw [add_mul, one_mul, Real.cos_add] at h₁
      rw [sub_mul, one_mul, Real.cos_sub] at h₂
      rw [pow_succ]
      nlinarith
    · simp

private lemma survival_lower (n L d : ℕ) (hnd : n ≤ L * d) (hd : 0 < d)
    (R : ℤ) (hR : 0 ≤ R) (hbig : 64 * (d : ℝ) ≤ ((R : ℝ)+1)^2) :
    (7 / 8 : ℝ) ^ L ≤ survival n R 0 := by
  let θ := Real.pi / (2 * ((R : ℝ) + 1))
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 2 / ((R : ℝ) + 1) := by
    dsimp [θ]
    have hpos : 0 < (R : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [Real.pi_lt_four]
  have hc : 1 - 1 / (8 * (d : ℝ)) ≤ Real.cos θ := by
    have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    have hs : θ ^ 2 ≤ (2 / ((R : ℝ) + 1)) ^ 2 := by gcongr
    have hh : (2 / ((R : ℝ) + 1)) ^ 2 / 2 ≤ 1 / (8 * (d : ℝ)) := by
      rw [div_pow, show (2 : ℝ)^2 / ((R : ℝ) + 1)^2 / 2 =
        2 / ((R : ℝ) + 1)^2 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hh : 0 ≤ Real.cos θ := by
    apply le_trans _ hc
    suffices (1 : ℝ) / (8 * d) ≤ 1 by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp (k : ℕ) : 1 - k * (1 - Real.cos θ) ≤ Real.cos θ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih hh
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1 - Real.cos θ))]
  have hdcos : (7 / 8 : ℝ) ≤ Real.cos θ ^ d := by
    apply le_trans _ (hp d)
    have hdp : 0 < (d : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left hc hdp.le
    have he : (d : ℝ) * (1 / (8 * (d : ℝ))) = 1 / 8 := by field_simp
    rw [mul_sub, he] at hh
    linarith
  calc
    (7 / 8 : ℝ) ^ L ≤ (Real.cos θ ^ d) ^ L := by gcongr
    _ = Real.cos θ ^ (L * d) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ Real.cos θ ^ n := pow_le_pow_of_le_one hh (Real.cos_le_one _) hnd
    _ ≤ survival n R 0 := by simpa [θ, hR] using survival_cos n R 0 hR

private lemma bit_block_indep {ι : Type*} (D : ι → Set ℕ) (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (E : ι → Set ℝ)
    (hE : ∀ j, MeasurableSet[⨆ i ∈ D j,
        (MeasurableSpace.comap (bit i) inferInstance)] (E j)) :
    iIndepSet E μ := by
  classical
  let m (i : ℕ) := MeasurableSpace.comap (bit i) inferInstance
  have hm (i : ℕ) : m i ≤ (inferInstance : MeasurableSpace ℝ) := MeasurableSpace.comap_le_iff_le_map.mpr (bit_measurable i)
  have hme (j : ι) : MeasurableSet (E j) := (iSup₂_le fun i _ => hm i) _ (hE j)
  apply (iIndepSet_iff_meas_biInter hme).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    let U : Set ℕ := ⋃ k ∈ s, D k
    have hd : Disjoint (D j) U := by
      apply Set.disjoint_left.mpr
      intro i hi hu
      simp only [U, Set.mem_iUnion, exists_prop] at hu
      obtain ⟨k, hk, hik⟩ := hu
      exact Set.disjoint_left.mp (hD (show j ≠ k from fun he => hj (he ▸ hk))) hi hik
    have hind := indep_iSup_of_disjoint hm bit_indep.iIndep hd
    have hsub (k : ι) (hk : k ∈ s) :
        (⨆ i ∈ D k, m i) ≤ ⨆ i ∈ U, m i := by
      apply iSup₂_le
      intro i hi
      exact le_iSup_of_le i (le_iSup_of_le (by exact Set.mem_iUnion₂.mpr ⟨k, hk, hi⟩) le_rfl)
    have hi : MeasurableSet[⨆ i ∈ U, m i] (⋂ k ∈ s, E k) :=
      s.measurableSet_biInter fun k hk => hsub k hk _ (hE k)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih]
    simpa using hind (E j) _ (hE j) hi

private lemma block_measurable {ι : Type*} [Finite ι] (f : ι → ℕ) {D : Set ℕ}
    (hD : ∀ i, f i ∈ D) (A : Set (ι → Bool)) :
    MeasurableSet[⨆ i ∈ D, MeasurableSpace.comap (bit i) inferInstance]
      ((fun t i => bit (f i) t) ⁻¹' A) := by
  let mD : MeasurableSpace ℝ := ⨆ i ∈ D, MeasurableSpace.comap (bit i) inferInstance
  have hm : @Measurable ℝ (ι → Bool) mD _ (fun t i => bit (f i) t) := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.of_comap_le
      (le_iSup_of_le (f i) (le_iSup_of_le (hD i) le_rfl))
  exact hm MeasurableSet.of_discrete

private def parityIndex (p a : ℕ) (i : ℕ) : ℕ := 2 * (a + i) + p

private noncomputable def good (p a d : ℕ) (R : ℤ) : Set ℝ :=
  (fun t (i : Fin d) => bit (parityIndex p a i) t) ⁻¹' stay d R 0

private lemma good_measure (p a d : ℕ) (R : ℤ) :
    (μ (good p a d R)).toReal = survival d R 0 := by
  have hf : Function.Injective (fun i : Fin d => parityIndex p a i) := by
    intro i j h
    apply Fin.ext
    dsimp [parityIndex] at h
    omega
  have hm : Measurable (fun t (i : Fin d) => bit (parityIndex p a i) t) :=
    measurable_pi_lambda _ fun _ => bit_measurable _
  rw [good, ← Measure.map_apply hm MeasurableSet.of_discrete, bits_law _ hf]
  rfl

private lemma sum_walk {d : ℕ} (f : ℕ → Bool) (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ range k, step (f i)) = walk (fun i : Fin d => f i) k := by
  symm
  unfold walk
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_range.mp hi).trans_le hk⟩ : Fin d))
  · intro i hi
    simp [Finset.mem_range.mp hi]
  · intro i hi j hj h
    exact congrArg Fin.val h
  · intro i hi
    exact ⟨i, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩
  · simp

private lemma good_bound {p a d : ℕ} {R : ℤ} {t : ℝ} (ht : t ∈ good p a d R)
    (k : ℕ) (hk : k ≤ d) :
    |∑ i ∈ range k, coeff (parityIndex p a i) t| ≤ (R : ℝ) := by
  have h := ht k hk
  rw [zero_add, ← sum_walk (fun i => bit (parityIndex p a i) t) k hk] at h
  have hh : |((∑ i ∈ range k, step (bit (parityIndex p a i) t) : ℤ) : ℝ)| ≤
    (R : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_sum, step_cast, coeff] using hh


private lemma good_measurable (p a d : ℕ) (R : ℤ) :
    MeasurableSet (good p a d R) :=
  (measurable_pi_lambda _ fun _ => bit_measurable _) MeasurableSet.of_discrete

private lemma good_product (a d : ℕ) (R : ℤ) :
    μ (good 0 a d R ∩ good 1 a d R) = μ (good 0 a d R) * μ (good 1 a d R) := by
  let m (i : ℕ) := MeasurableSpace.comap (bit i) inferInstance
  let D (p : ℕ) : Set ℕ := Set.range (fun i : Fin d => parityIndex p a i)
  have hd : Disjoint (D 0) (D 1) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    simp [parityIndex] at h
    omega
  have hm (i : ℕ) : m i ≤ (inferInstance : MeasurableSpace ℝ) := MeasurableSpace.comap_le_iff_le_map.mpr (bit_measurable i)
  have h₀ : MeasurableSet[⨆ i ∈ D 0, m i] (good 0 a d R) :=
    block_measurable (fun i : Fin d => parityIndex 0 a i) (fun i => show parityIndex 0 a i ∈ D 0 from Set.mem_range_self i) _
  have h₁ : MeasurableSet[⨆ i ∈ D 1, m i] (good 1 a d R) :=
    block_measurable (fun i : Fin d => parityIndex 1 a i) (fun i => show parityIndex 1 a i ∈ D 1 from Set.mem_range_self i) _
  simpa using indep_iSup_of_disjoint hm bit_indep.iIndep hd _ _ h₀ h₁

private lemma good_compl (p a d : ℕ) (R : ℤ) (hR : 0 < R) :
    μ (good p a d R)ᶜ ≤ ENNReal.ofReal ((d : ℝ) / (R : ℝ)^2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
  rw [measure_compl (good_measurable ..) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one, good_measure]
  simpa using survival_maximal d R 0 hR

private lemma pair_polynomial (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ i ∈ range (2 * n), a i * x ^ (i + 1)) =
      x * (∑ i ∈ range n, a (2 * i) * (x^2)^i) +
        x^2 * (∑ i ∈ range n, a (2 * i + 1) * (x^2)^i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [pow_succ x (2*n+1), pow_succ x (2*n), ← pow_mul]
    ring

private lemma M_pair_bound (n : ℕ) (t B : ℝ) (hB : 0 ≤ B)
    (he : ∀ k ≤ n, |∑ i ∈ range k, coeff (2*i) t| ≤ B)
    (ho : ∀ k ≤ n, |∑ i ∈ range k, coeff (2*i+1) t| ≤ B) :
    M (2*n) t ≤ 2*B := by
  apply M_le _ _ _ (by positivity)
  intro x hx
  have hx' : |x| ≤ 1 := abs_le.mpr hx
  have hr : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have h₀ := abel_bound (fun i => coeff (2*i) t) n (x^2) B (sq_nonneg _) hr hB he
  have h₁ := abel_bound (fun i => coeff (2*i+1) t) n (x^2) B (sq_nonneg _) hr hB ho
  rw [P, pair_polynomial]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
  nlinarith [mul_le_mul_of_nonneg_left h₀ (abs_nonneg x),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_right hx' hB, mul_le_mul_of_nonneg_right hr hB]

private def L (j : ℕ) := Nat.log 2 (j + 2) + 1
private def N (j : ℕ) := L j * 4 ^ (j^2)
private def R (j : ℕ) : ℤ := 8 * 2 ^ (j^2)

private lemma L_pos (j : ℕ) : 0 < L j := Nat.succ_pos _
private lemma L_mono : Monotone L := fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right (by omega))
private lemma N_mono : StrictMono N := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold N
  refine (Nat.mul_le_mul_right _ (L_mono (Nat.le_succ j))).trans_lt ?_
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide) (by exact Nat.pow_lt_pow_left (by omega) (by decide))) (L_pos _)

private lemma R_pos (j : ℕ) : 0 < R j := by unfold R; positivity

private noncomputable def fresh (j : ℕ) : Set ℝ :=
  good 0 (N j) (N (j+1) - N j) (R (j+1)) ∩
    good 1 (N j) (N (j+1) - N j) (R (j+1))

private lemma fresh_measurable (j : ℕ) : MeasurableSet (fresh j) :=
  (good_measurable ..).inter (good_measurable ..)

private lemma fresh_indep : iIndepSet fresh μ := by
  let D (j : ℕ) : Set ℕ := Set.Ico (2*N j) (2*N (j+1))
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have h' := N_mono.monotone (show _ + 1 ≤ _ from Nat.succ_le_of_lt h)
      exact Set.disjoint_left.mpr fun x hx hy => by
        have hx' := (Set.mem_Ico.mp hx).2
        have hy' := (Set.mem_Ico.mp hy).1
        omega
    · have h' := N_mono.monotone (show _ + 1 ≤ _ from Nat.succ_le_of_lt h)
      exact Set.disjoint_left.mpr fun x hx hy => by
        have hx' := (Set.mem_Ico.mp hx).1
        have hy' := (Set.mem_Ico.mp hy).2
        omega
  apply bit_block_indep D hd
  intro j
  have hindex (p : ℕ) (hp : p ≤ 1) (i : Fin (N (j+1) - N j)) :
      parityIndex p (N j) i ∈ D j := by
    have hi := i.isLt
    simp only [D, Set.mem_Ico, parityIndex]
    omega
  exact (block_measurable _ (hindex 0 (by decide)) _).inter
    (block_measurable _ (hindex 1 (by decide)) _)

private lemma fresh_harmonic (j : ℕ) :
    ENNReal.ofReal ((1 : ℝ) / (2 * (j + 3))) ≤ μ (fresh j) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
  rw [fresh, good_product, ENNReal.toReal_mul, good_measure, good_measure]
  let k := j + 1
  have hd : (7 / 8 : ℝ)^L k ≤ survival (N k - N j) (R k) 0 :=
    survival_lower _ _ (4 ^ (k^2)) (by exact Nat.sub_le ..) (by positivity) _ (R_pos k).le
      (by unfold R; push_cast; rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm 2, pow_mul]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k^2)])
  have hratio : (1 / (2 * (j + 3)) : ℝ) ≤ (1/2 : ℝ)^L k := by
    rw [div_pow, one_pow, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
    have hh := Nat.pow_log_le_self 2 (x := k + 2) (by omega)
    rw [L, pow_succ]
    dsimp [k] at *
    exact_mod_cast (show 2 ^ Nat.log 2 (j+1+2) * 2 ≤ 2 * (j+3) by omega)
  calc
    _ ≤ (1/2 : ℝ)^L k := hratio
    _ ≤ (7/8 : ℝ)^L k * (7/8 : ℝ)^L k := by
      rw [← mul_pow]
      gcongr
      norm_num
    _ ≤ _ := mul_le_mul hd hd (by positivity) (survival_nonneg ..)

private lemma fresh_frequently : ∀ᵐ t ∂μ, ∃ᶠ j in atTop, t ∈ fresh j := by
  have hs : (∑' j, μ (fresh j)) = ∞ := by
    by_contra hn
    let a (j : ℕ) : ℝ≥0 := ⟨(1 : ℝ) / (2 * (j + 3)), by positivity⟩
    have hh : (∑' j, (a j : ℝ≥0∞)) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (lt_top_iff_ne_top.mpr hn))
      intro j
      rw [← ENNReal.ofReal_coe_nnreal]
      exact fresh_harmonic j
    have hsum : Summable (fun j : ℕ => (1 : ℝ) / (2 * (j + 3))) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hh)
    have hbad : Summable (fun j : ℕ => ((j + 3 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      refine (hsum.mul_left 2).congr ?_
      intro j
      push_cast
      rw [Real.rpow_neg_one]
      field_simp
    have hno := (Real.summable_nat_rpow (p := (-1 : ℝ))).mp
      ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ)^(-1 : ℝ)) 3).mp hbad)
    norm_num at hno
  have hh : limsup fresh atTop ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup fresh_measurable)).2
      (measure_limsup_eq_one fresh_measurable fresh_indep hs)
  filter_upwards [hh] with t ht
  exact (mem_limsup_iff_frequently_mem).1 ht

private lemma old_eventually (p : ℕ) :
    ∀ᵐ t ∂μ, ∀ᶠ j in atTop, t ∈ good p 0 (N j) (R (j+1)) := by
  have h (j : ℕ) : (N j : ℝ)/(R (j+1) : ℝ)^2 ≤ (1/2 : ℝ)^j := by
    unfold N R
    push_cast
    have hl : (L j : ℝ) ≤ (2 : ℝ)^(j+2) := by
      have hh := Nat.log_le_self 2 (j+2)
      have hh' : j + 3 ≤ 2 ^ (j+2) := by
        clear hh
        induction j with
        | zero => decide
        | succ j ih =>
          rw [show j + 1 + 2 = (j+2)+1 by omega, pow_succ]
          omega
      exact_mod_cast (Nat.succ_le_succ hh).trans hh'
    have hfour (k : ℕ) : (4 : ℝ)^k = ((2 : ℝ)^k)^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hpow : (4 : ℝ)^((j+1)^2) = 4^(j^2) * 4^(2*j+1) := by
      rw [← pow_add]
      congr 1
      ring
    rw [mul_pow, ← hfour, hpow, div_pow, one_pow,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have haux : (L j : ℝ)*2^j ≤ 4^(2*j+1) := by
      calc
        _ ≤ (2 : ℝ)^(j+2)*2^j := mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ (4 : ℝ)^(2*j+1) := by
          rw [← pow_add, hfour, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ = ((L j : ℝ)*2^j)*4^(j^2) := by ring
      _ ≤ 4^(2*j+1)*4^(j^2) := by gcongr
      _ ≤ 8^2 * (4^(j^2) * 4^(2*j+1)) := by
        rw [mul_comm (4^(2*j+1) : ℝ)]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hs : (∑' j, μ (good p 0 (N j) (R (j+1)))ᶜ) ≠ ∞ := by
    let a (j : ℕ) : ℝ≥0 := ⟨(1/2 : ℝ)^j, by positivity⟩
    have ha : Summable a := NNReal.summable_coe.mp
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_)
      (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr ha)))
    intro j
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (good_compl p 0 (N j) _ (R_pos _)).trans (ENNReal.ofReal_le_ofReal (h j))
  filter_upwards [ae_eventually_notMem hs] with t ht
  simpa using ht


private lemma loglog_upper (j : ℕ) :
    Real.log (Real.log ((2 * N j : ℕ) : ℝ)) ≤ 4 * L j := by
  let A : ℝ := 2 ^ L j
  have ha : 0 < A := by dsimp [A]; positivity
  have ha2 : 2 ≤ A := by
    dsimp [A]
    conv_lhs => rw [← pow_one (2 : ℝ)]
    exact pow_le_pow_right₀ (by norm_num) (L_pos j)
  have hj : (j : ℝ) ≤ A := by
    dsimp [A, L]
    exact_mod_cast (Nat.le_add_right j 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+2)).le
  have hl : (L j : ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast (show L j ≤ 2 ^ L j from Nat.lt_two_pow_self.le)
  have hlp : 0 < (L j : ℝ) := by exact_mod_cast L_pos _
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog : Real.log ((2 * N j : ℕ) : ℝ) ≤ 4*A^2 := by
    unfold N
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hlp.ne' (by positivity),
      Real.log_pow]
    have hLj := Real.log_le_sub_one_of_pos hlp
    push_cast
    have h := mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (j : ℝ))
    nlinarith [sq_nonneg (A - (j : ℝ)), mul_nonneg (sub_nonneg.mpr hj) (by positivity : 0 ≤ (j:ℝ)),
      mul_nonneg (sub_nonneg.mpr ha2) ha.le]
  have hlogp : 0 < Real.log ((2 * N j : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2 * N j by
      have : 0 < N j := Nat.mul_pos (L_pos j) (by positivity)
      omega)
  calc
    _ ≤ Real.log (4*A^2) := Real.log_le_log hlogp hlog
    _ ≤ 4 * L j := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      dsimp [A]
      rw [Real.log_pow]
      have h := mul_le_mul_of_nonneg_left hlog2 hlp.le
      have hL : (1 : ℝ) ≤ L j := by exact_mod_cast L_pos j
      linarith

private lemma loglog_pos {j : ℕ} (hj : 1 ≤ j) :
    0 < Real.log (Real.log ((2 * N j : ℕ) : ℝ)) := by
  apply Real.log_pos
  have hNp : 0 < N j := Nat.mul_pos (L_pos j) (by positivity)
  apply (Real.lt_log_iff_exp_lt (by positivity : 0 < ((2 * N j : ℕ) : ℝ))).2
  apply Real.exp_one_lt_three.trans_le
  have hn := N_mono.monotone hj
  have : 3 ≤ 2 * N j := by
    have : 2 ≤ N 1 := by decide
    omega
  exact_mod_cast this

private lemma fresh_and_old_bound (j : ℕ) (t : ℝ)
    (h : t ∈ fresh j) (h₀ : t ∈ good 0 0 (N j) (R (j+1)))
    (h₁ : t ∈ good 1 0 (N j) (R (j+1))) :
    M (2*N (j+1)) t ≤ 4 * (R (j+1) : ℝ) := by
  have hs (p : ℕ) (hp : t ∈ good p 0 (N j) (R (j+1)))
      (hp' : t ∈ good p (N j) (N (j+1)-N j) (R (j+1)))
      (k : ℕ) (hk : k ≤ N (j+1)) :
      |∑ i ∈ range k, coeff (2*i+p) t| ≤ 2 * (R (j+1) : ℝ) := by
    by_cases hkj : k ≤ N j
    · have hh := good_bound hp k hkj
      simp only [parityIndex, zero_add] at hh
      have hR : 0 ≤ (R (j+1) : ℝ) := by exact_mod_cast (R_pos _).le
      linarith
    · rw [show k = N j + (k-N j) by omega, Finset.sum_range_add]
      have hh := good_bound hp (N j) le_rfl
      have hh' := good_bound hp' (k-N j) (Nat.sub_le_sub_right hk _)
      simp only [parityIndex, zero_add] at hh hh'
      exact (abs_add_le ..).trans (by linarith)
  have hR : 0 ≤ (R (j+1) : ℝ) := by exact_mod_cast (R_pos _).le
  have hh := M_pair_bound (N (j+1)) t (2*(R (j+1) : ℝ)) (by positivity)
    (by simpa using hs 0 h₀ h.1) (hs 1 h₁ h.2)
  linarith

private lemma upper : ∃ C : ℝ, ∀ᵐ t ∂μ, ∃ᶠ n : ℕ in atTop,
    M n t ≤ C * ((n : ℝ) / Real.log (Real.log n)) ^ ((1 : ℝ) / 2) := by
  refine ⟨64, ?_⟩
  filter_upwards [fresh_frequently, old_eventually 0, old_eventually 1] with t hf ho₀ ho₁
  have hh := hf.and_eventually (ho₀.and ho₁)
  apply frequently_atTop.2
  intro m
  obtain ⟨j, hj, hj'⟩ := frequently_atTop.1 hh m
  refine ⟨2 * N (j+1), ?_, ?_⟩
  · have hn : m ≤ N (j+1) := by
      have hmono : ∀ i, i ≤ N i := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          have h : N i < N (i+1) := N_mono (Nat.lt_succ_self i)
          omega
      exact hj.trans ((Nat.le_succ j).trans (hmono _))
    omega
  · have hab := fresh_and_old_bound j t hj'.1 hj'.2.1 hj'.2.2
    refine hab.trans ?_
    let k := j + 1
    change 4 * (R k : ℝ) ≤ 64 *
      (((2 * N k : ℕ) : ℝ) / Real.log (Real.log ((2 * N k : ℕ) : ℝ))) ^ ((1 : ℝ) / 2)
    rw [← Real.sqrt_eq_rpow]
    have hlog := loglog_upper k
    have hp := loglog_pos (j := k) (by dsimp [k]; omega)
    have hL : 0 < (L k : ℝ) := by exact_mod_cast L_pos _
    have hfour : (4 : ℝ)^(k^2) = ((2 : ℝ)^(k^2))^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hsq : ((2 : ℝ)^(k^2) / 2)^2 ≤
        ((2 * N k : ℕ) : ℝ) / Real.log (Real.log ((2 * N k : ℕ) : ℝ)) := by
      apply (le_div_iff₀ hp).2
      conv_rhs => unfold N
      push_cast at hlog ⊢
      rw [hfour]
      have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg ((2 : ℝ)^(k^2)/2))
      nlinarith [mul_nonneg hL.le (sq_nonneg ((2 : ℝ)^(k^2)))]
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h
    unfold R
    push_cast at h ⊢
    linarith


private lemma uniform_word (n : ℕ) (s : Set (Fin n → Bool)) :
    ν n s = (2 : ℝ≥0∞)⁻¹ ^ n * (s.ncard : ℝ≥0∞) := by
  have he : ν n = ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.count := by
    apply Measure.ext_of_singleton
    intro w
    simp [ν, Measure.pi_singleton, fair_singleton, Measure.count_apply_finite]
  rw [he, Measure.smul_apply, Measure.count_apply_finite _ (Set.toFinite _)]
  rw [Set.ncard_eq_toFinset_card s (Set.toFinite s), smul_eq_mul]

private lemma central_upper (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4^m ≤ 1 / Real.sqrt (m+1) := by
  let p (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k
  have pnonneg (k : ℕ) : 0 ≤ p k := by dsimp [p]; positivity
  have h (k : ℕ) : (p k)^2 * (k+1) ≤ 1 := by
    induction k with
    | zero => norm_num [p]
    | succ k ih =>
      have hrec : p (k+1) * (2*(k : ℝ)+2) = p k * (2*k+1) := by
        have hrec := Nat.succ_mul_centralBinom_succ k
        have hr : ((k : ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
            2 * (2*(k : ℝ)+1) * (Nat.centralBinom k : ℝ) := by exact_mod_cast hrec
        simp only [p, pow_succ (n := k)]
        field_simp
        linarith
      have ha : (2*(k:ℝ)+1)^2 * ((k:ℝ)+2) ≤ (2*(k:ℝ)+2)^2 * ((k:ℝ)+1) := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg (p k))
      have hc := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(k:ℝ)+2))
      have he := congrArg (fun x : ℝ => x^2 * ((k:ℝ)+2)) hrec
      have hpos : 0 < (2*(k:ℝ)+2)^2 := by positivity
      apply le_of_mul_le_mul_left ?_ hpos
      push_cast
      nlinarith only [hb, hc, he]
  change p m ≤ _
  have hs : 0 < Real.sqrt ((m:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have he := Real.sq_sqrt (show 0 ≤ (m : ℝ)+1 by positivity)
  apply (le_div_iff₀ hs).2
  have hh : (p m * Real.sqrt ((m:ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, he]
    exact h m
  nlinarith

private def support {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i = true

private lemma support_injective (n : ℕ) : Function.Injective (@support n) := by
  intro u v h
  funext i
  have hi := congrArg (fun s : Finset (Fin n) => i ∈ s) h
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

private noncomputable def score {n : ℕ} (a : Fin n → ℝ) (z : ℝ) (w : Fin n → Bool) :=
  z + ∑ i, sign (w i) * a i

private lemma score_support {n : ℕ} (a : Fin n → ℝ) (z : ℝ) (w : Fin n → Bool) :
    score a z w = z + (∑ i, a i) - 2 * ∑ i ∈ support w, a i := by
  unfold score
  have he (i : Fin n) : sign (w i) * a i = a i - 2 * (if w i = true then a i else 0) := by
    cases w i
    · simp [sign]
    · simp [sign]; ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, support]
  ring

private lemma score_gap {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, (1/4 : ℝ) ≤ a i)
    (z : ℝ) {u v : Fin n → Bool} (h : support u ⊂ support v) :
    score a z v + 1/2 ≤ score a z u := by
  have hne : (support v \ support u).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt h)
  obtain ⟨i, hi⟩ := hne
  have hb : (1/4 : ℝ) ≤ ∑ j ∈ support v \ support u, a j :=
    (ha i).trans (Finset.single_le_sum (f := a) (fun j _ => (by norm_num : (0:ℝ) ≤ 1/4).trans (ha j)) hi)
  have hh := Finset.sum_sdiff h.le (f := a)
  rw [score_support, score_support]
  linarith

private lemma small_ball (m T : ℕ) (a : Fin (2*m) → ℝ) (ha : ∀ i, (1/4 : ℝ) ≤ a i) (z : ℝ) :
    ν (2*m) {w | |score a z w| ≤ T} ≤
      ENNReal.ofReal ((8*(T:ℝ)+1) / Real.sqrt (m+1)) := by
  classical
  let A (b : Fin (8*T+1)) : Set (Fin (2*m) → Bool) :=
    {w | |score a z w| ≤ (T : ℝ) ∧ ⌊4 * (score a z w + T)⌋₊ = (b : ℕ)}
  have hcover : {w | |score a z w| ≤ (T : ℝ)} ⊆ ⋃ b, A b := by
    intro w hw
    change |score a z w| ≤ (T : ℝ) at hw
    have hu : 4 * (score a z w + T) < ((8*T+1 : ℕ) : ℝ) := by
      push_cast
      have := (abs_le.mp hw).2
      linarith
    have hl : 0 ≤ 4 * (score a z w + T) := by
      have := (abs_le.mp hw).1
      linarith
    exact Set.mem_iUnion.mpr ⟨⟨_, (Nat.floor_lt hl).2 hu⟩, hw, rfl⟩
  have hcard (b : Fin (8*T+1)) : (A b).ncard ≤ Nat.centralBinom m := by
    let B := (A b).toFinite.toFinset.image support
    have hb : IsAntichain (· ⊆ ·) (↑B : Set (Finset (Fin (2*m)))) := by
      intro U hU V hV hne hUV
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hV
      have hu' : u ∈ A b := (Set.Finite.mem_toFinset (Set.toFinite (A b))).1 hu
      have hv' : v ∈ A b := (Set.Finite.mem_toFinset (Set.toFinite (A b))).1 hv
      have hUn : 0 ≤ 4 * (score a z u + T) := by have := (abs_le.mp hu'.1).1; linarith
      have hVn : 0 ≤ 4 * (score a z v + T) := by have := (abs_le.mp hv'.1).1; linarith
      have huf := (Nat.floor_eq_iff hUn).1 hu'.2
      have hvf := (Nat.floor_eq_iff hVn).1 hv'.2
      have hgap := score_gap a ha z (lt_of_le_of_ne hUV hne)
      linarith [huf.2, hvf.1]
    have h := hb.sperner
    rw [Finset.card_image_of_injective _ (support_injective _)] at h
    rw [Set.ncard_eq_toFinset_card (A b) (Set.toFinite (A b))]
    simpa only [B, Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.centralBinom] using h
  have hsingle (b : Fin (8*T+1)) :
      ν (2*m) (A b) ≤ ENNReal.ofReal (1 / Real.sqrt (m+1)) := by
    rw [uniform_word]
    apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast, inv_pow, ← div_eq_inv_mul]
    have he : (2 : ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
    rw [he]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard b) (by positivity)).trans
      (central_upper m)
  calc
    _ ≤ ν (2*m) (⋃ b, A b) := measure_mono hcover
    _ ≤ ∑' b, ν (2*m) (A b) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin (8*T+1), ENNReal.ofReal (1 / Real.sqrt (m+1)) :=
      ENNReal.tsum_le_tsum hsingle
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      ring


private lemma polynomial_small_ball (m n T : ℕ) (hm : 2*m ≤ n) (x : ℝ)
    (hx : ∀ i < 2*m, (1/4 : ℝ) ≤ x^(i+1)) :
    μ {t | |P n t x| ≤ T} ≤ ENNReal.ofReal ((8*(T:ℝ)+1) / Real.sqrt (m+1)) := by
  let d := n-2*m
  let f : Fin d ⊕ Fin (2*m) → ℕ := Sum.elim (fun i => 2*m+(i:ℕ)) Fin.val
  have hf : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · congr
      exact Fin.ext (by omega)
    · have h' := ‹Fin (2*m)›.isLt
      omega
    · have h' := ‹Fin (2*m)›.isLt
      omega
    · congr
      exact Fin.ext h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin (2*m) => Bool)
  let a (i : Fin (2*m)) := x^((i:ℕ)+1)
  let z (u : Fin d → Bool) := ∑ i : Fin d, sign (u i) * x^(2*m+(i:ℕ)+1)
  let A : Set ((Fin d → Bool) × (Fin (2*m) → Bool)) :=
    {uv | |score a (z uv.1) uv.2| ≤ T}
  have he : (fun t => e (fun i => bit (f i) t)) ⁻¹' A = {t | |P n t x| ≤ T} := by
    ext t
    have hh : score a (z (fun i : Fin d => bit (f (.inl i)) t))
        (fun i : Fin (2*m) => bit (f (.inr i)) t) = P n t x := by
      unfold score z a
      simp only [f, Sum.elim_inl, Sum.elim_inr]
      change (∑ i : Fin d, (fun i : ℕ => coeff (2*m+i) t * x^(2*m+i+1)) i) +
        (∑ i : Fin (2*m), (fun i : ℕ => coeff i t * x^(i+1)) i) = P n t x
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => coeff (2*m+i) t * x^(2*m+i+1)),
        Fin.sum_univ_eq_sum_range (fun i : ℕ => coeff i t * x^(i+1)), P]
      conv_rhs => rw [show n = 2*m + d by dsimp [d]; omega, Finset.sum_range_add]
      ring
    change (|score a (z (fun i : Fin d => bit (f (.inl i)) t))
        (fun i : Fin (2*m) => bit (f (.inr i)) t)| ≤ T) ↔ _
    rw [hh]
    rfl
  have hmap : Measure.map (fun t => e (fun i => bit (f i) t)) μ =
      (ν d).prod (ν (2*m)) := by
    change (Measure.map (e ∘ fun t i => bit (f i) t) μ) = _
    rw [← Measure.map_map e.measurable (measurable_pi_lambda _ fun _ => bit_measurable _),
      bits_law _ hf]
    exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin (2*m) => fair)).map_eq
  have hme : Measurable (fun t => e (fun i => bit (f i) t)) :=
    e.measurable.comp (measurable_pi_lambda _ fun _ => bit_measurable _)
  rw [← he, ← Measure.map_apply hme MeasurableSet.of_discrete,
    hmap, Measure.prod_apply MeasurableSet.of_discrete]
  calc
    _ ≤ ∫⁻ _ : Fin d → Bool, ENNReal.ofReal ((8*(T:ℝ)+1) / Real.sqrt (m+1)) ∂ν d := by
      apply lintegral_mono
      intro u
      exact small_ball m T a (fun i => hx _ i.isLt) (z u)
    _ = _ := by simp

private def lowerN (B j : ℕ) := 2 ^ ((2*B)*(j+1))
private def lowerM (B j : ℕ) := 2 ^ ((2*B-1)*(j+1))
private def lowerT (B j : ℕ) := 2 ^ ((B-1)*(j+1))
private noncomputable def lowerX (B j : ℕ) : ℝ :=
  Real.exp (-(1 : ℝ) / (2 * lowerM B j))

private lemma lowerM_pos (B j : ℕ) : 0 < (lowerM B j : ℝ) := by unfold lowerM; positivity
private lemma lowerT_pos (B j : ℕ) : 0 < (lowerT B j : ℝ) := by unfold lowerT; positivity

private lemma lowerX_mem (B j : ℕ) : lowerX B j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (by have := lowerM_pos B j; positivity))⟩

private lemma lower_exp (B j i : ℕ) :
    lowerX B j ^ i = Real.exp (-(i : ℝ) / (2 * lowerM B j)) := by
  rw [lowerX, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma lower_size {B : ℕ} (hB : 0 < B) (j : ℕ) :
    lowerN B j = 2 * lowerM B j * 2^j := by
  unfold lowerN lowerM
  conv_rhs =>
    congr
    · congr
      · rw [← pow_one (2 : ℕ)]
  rw [← pow_add, ← pow_add]
  congr 1
  have he : 2*B-1+1 = 2*B := by omega
  calc
    _ = ((2*B-1)+1)*(j+1) := by rw [he]
    _ = _ := by ring

private lemma lower_bad_bound {B : ℕ} (hB : 0 < B) (j : ℕ) :
    μ {t | |P (lowerN B j) t (lowerX B j)| ≤ (lowerT B j : ℝ)+1} ≤
      ENNReal.ofReal (17 * (Real.sqrt 2)⁻¹ ^ j) := by
  have hsize := lower_size hB j
  have hm : 2 * lowerM B j ≤ lowerN B j := by
    rw [hsize]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hw (i : ℕ) (hi : i < 2*lowerM B j) : (1/4 : ℝ) ≤ lowerX B j ^ (i+1) := by
    rw [lower_exp]
    have hmp := lowerM_pos B j
    have h₀ : (-1 : ℝ) ≤ -(↑(i+1) : ℝ) / (2 * lowerM B j) := by
      apply (le_div_iff₀ (by positivity)).2
      have hh : ((i+1 : ℕ) : ℝ) ≤ 2 * lowerM B j := by exact_mod_cast hi
      linarith
    apply le_trans _ (Real.exp_le_exp.mpr h₀)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_three]
  have hb := polynomial_small_ball _ _ (lowerT B j+1) hm _ hw
  push_cast at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have htp := lowerT_pos B j
  have hmp := lowerM_pos B j
  have hT : (1 : ℝ) ≤ lowerT B j := by
    unfold lowerT
    exact_mod_cast (show 1 ≤ (2:ℕ)^((B-1)*(j+1)) from Nat.one_le_pow _ _ (by decide))
  have he : (lowerM B j : ℝ) = (lowerT B j : ℝ)^2 * (2 : ℝ)^(j+1) := by
    unfold lowerM lowerT
    push_cast
    rw [← pow_mul, ← pow_add]
    congr 1
    have h₁ : 2*B-1 = 2*(B-1)+1 := by omega
    rw [h₁]
    ring
  have hsq : Real.sqrt (lowerM B j) = (lowerT B j : ℝ) * (Real.sqrt 2)^(j+1) := by
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htp.le]
    congr 1
    induction j + 1 with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  calc
    _ ≤ (17 * (lowerT B j : ℝ)) / Real.sqrt (lowerM B j) := by
      gcongr <;> linarith
    _ = 17 * (Real.sqrt 2)⁻¹ ^ (j+1) := by
      rw [hsq, inv_pow]
      field_simp
    _ ≤ 17 * (Real.sqrt 2)⁻¹ ^ j := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))) (Nat.le_succ _)

private lemma lower_eval_eventually (B : ℕ) (hB : 0 < B) :
    ∀ᵐ t ∂μ, ∀ᶠ j in atTop,
      (lowerT B j : ℝ)+1 < |P (lowerN B j) t (lowerX B j)| := by
  let E (j : ℕ) := {t | |P (lowerN B j) t (lowerX B j)| ≤ (lowerT B j : ℝ)+1}
  let a (j : ℕ) : ℝ≥0 := ⟨17 * (Real.sqrt 2)⁻¹ ^ j, by positivity⟩
  have ha : Summable a := NNReal.summable_coe.mp
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
      (inv_lt_one_of_one_lt₀ (Real.one_lt_sqrt_two))).mul_left 17)
  have hs : (∑' j, μ (E j)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_)
      (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr ha)))
    intro j
    rw [← ENNReal.ofReal_coe_nnreal]
    exact lower_bad_bound hB j
  filter_upwards [ae_eventually_notMem hs] with t ht
  exact ht.mono fun j h => lt_of_not_ge h


private lemma polynomial_tail (n m : ℕ) (hm : m ≤ n) (t x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |P n t x - P m t x| ≤ (n : ℝ) * x^m := by
  have he : P n t x - P m t x =
      ∑ i ∈ range (n-m), coeff (m+i) t * x^(m+i+1) := by
    unfold P
    conv_lhs =>
      congr
      · rw [show n = m + (n-m) by omega, Finset.sum_range_add]
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n-m), x^m := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_coeff, one_mul, abs_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one hx hx' (by omega)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n m) (by positivity)

private lemma lower_tail_eventually (B : ℕ) (hB : 0 < B) :
    ∀ᶠ j in atTop, ∀ n : ℕ, lowerN B j ≤ n → n < lowerN B (j+1) →
      ∀ t : ℝ, |P n t (lowerX B j) - P (lowerN B j) t (lowerX B j)| < 1 := by
  let c : ℝ := 2 ^ (4*B)
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*B)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have ht' : Tendsto (fun j : ℕ => c * (((2:ℝ)^j)^(2*B) * Real.exp (-(2:ℝ)^j)))
      atTop (𝓝 0) := by simpa using ht.const_mul c
  have hev := ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hev] with j hj n hn hn' t
  refine (polynomial_tail n (lowerN B j) hn t _ (Real.exp_pos _).le
    (lowerX_mem B j).2).trans_lt ?_
  have hratio : (lowerN B j : ℝ) / (2 * lowerM B j) = (2:ℝ)^j := by
    rw [lower_size hB]
    push_cast
    field_simp [ne_of_gt (lowerM_pos B j)]
  have he : (lowerN B (j+1) : ℝ) = c * ((2:ℝ)^j)^(2*B) := by
    unfold lowerN
    dsimp [c]
    push_cast
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  change (n : ℝ) * lowerX B j ^ lowerN B j < 1
  rw [lower_exp, neg_div, hratio]
  have hnle : (n : ℝ) ≤ (lowerN B (j+1) : ℝ) := by exact_mod_cast hn'.le
  refine (mul_le_mul_of_nonneg_right hnle (Real.exp_pos _).le).trans_lt ?_
  rw [he, mul_assoc]
  exact hj

private lemma block_ratio (B : ℕ) (hB : 0 < B) (s : ℝ) (hs : 0 < (B : ℝ)-1-2*B*s) :
    Tendsto (fun j : ℕ => (lowerT B j : ℝ) / (lowerN B (j+1) : ℝ)^s) atTop atTop := by
  let α : ℝ := (B:ℝ)-1-2*B*s
  let β : ℝ := (B:ℝ)-1-4*B*s
  have he (j : ℕ) : (lowerT B j : ℝ) / (lowerN B (j+1) : ℝ)^s =
      (2:ℝ)^β * ((2:ℝ)^α)^j := by
    unfold lowerT lowerN
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hB]
    push_cast
    dsimp [α, β]
    ring
  have ha : 1 < (2:ℝ)^α := Real.one_lt_rpow (by norm_num) hs
  exact ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop
    (Real.rpow_pos_of_pos (by norm_num) _)).congr (fun j => (he j).symm)

private lemma lower_index {B : ℕ} (hB : 0 < B) {J n : ℕ} (hn : lowerN B J ≤ n) :
    ∃ j ≥ J, lowerN B j ≤ n ∧ n < lowerN B (j+1) := by
  let b := 2 ^ (2*B)
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have hN (i : ℕ) : lowerN B i = b^(i+1) := by unfold lowerN b; rw [pow_mul]
  have hnp : n ≠ 0 := by
    have hh : 0 < lowerN B J := by unfold lowerN; positivity
    omega
  have hJ : J+1 ≤ Nat.log b n := Nat.le_log_of_pow_le hb (hN J ▸ hn)
  let j := Nat.log b n - 1
  have he : j+1 = Nat.log b n := by dsimp [j]; omega
  refine ⟨j, by omega, ?_, ?_⟩
  · rw [hN, he]
    exact Nat.pow_log_le_self _ hnp
  · rw [hN, he]
    exact Nat.lt_pow_succ_log_self hb n

private lemma lower : ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => M n t / (n : ℝ)^((1 : ℝ)/2-ε)) atTop atTop := by
  have hcount (B : ℕ) : ∀ᵐ t ∂μ, 0 < B → ∀ᶠ j in atTop,
      (lowerT B j : ℝ)+1 < |P (lowerN B j) t (lowerX B j)| := by
    by_cases hB : 0 < B
    · simpa [hB] using lower_eval_eventually B hB
    · simp [hB]
  filter_upwards [ae_all_iff.2 hcount] with t ht
  intro ε hε
  let δ := min ε (1/4)
  let s := (1:ℝ)/2 - δ
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hs : 0 ≤ s := by dsimp [s, δ]; linarith [min_le_right ε (1/4 : ℝ)]
  obtain ⟨B, hB⟩ := exists_nat_gt (1/(2*δ))
  have hBp : 0 < B := by exact_mod_cast (by positivity : 0 < 1/(2*δ)).trans hB
  have hα : 0 < (B:ℝ)-1-2*B*s := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*δ)).1 hB
    dsimp [s]
    nlinarith
  apply tendsto_atTop.2
  intro A
  have hr := (tendsto_atTop.1 (block_ratio B hBp s hα)) A
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((ht B hBp).and ((lower_tail_eventually B hBp).and hr))
  apply eventually_atTop.2
  refine ⟨lowerN B J, ?_⟩
  intro n hn
  obtain ⟨j, hj, hjn, hn'⟩ := lower_index hBp hn
  obtain ⟨hlarge, htail, hratio⟩ := hJ j hj
  have hT : (lowerT B j : ℝ) ≤ M n t := by
    have hp := P_le_M n t _ (lowerX_mem B j)
    have htail' := htail n hjn hn' t
    have he := abs_add_le (P n t (lowerX B j)) (P (lowerN B j) t (lowerX B j) - P n t (lowerX B j))
    rw [show P n t (lowerX B j) + (P (lowerN B j) t (lowerX B j) - P n t (lowerX B j)) =
      P (lowerN B j) t (lowerX B j) by ring, abs_sub_comm] at he
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have hn0 : 0 < lowerN B j := by unfold lowerN; positivity
    exact_mod_cast (show 1 ≤ n by omega)
  have hden : (n : ℝ)^((1:ℝ)/2-ε) ≤ (lowerN B (j+1) : ℝ)^s :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [s, δ]; linarith [min_le_left ε (1/4 : ℝ)])).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn'.le) hs)
  refine hratio.trans ?_
  apply div_le_div_of_nonneg_left (lowerT_pos B j).le (Real.rpow_pos_of_pos (by linarith) _) at hden
  exact hden.trans (div_le_div_of_nonneg_right hT (by positivity))

end OMA.Erdos524

theorem OMA.solution : type_of% @OMA.S_erdos_524.main := by
  rw [← OMA.Erdos524.μ_eq]
  exact ⟨OMA.Erdos524.upper, OMA.Erdos524.lower⟩
