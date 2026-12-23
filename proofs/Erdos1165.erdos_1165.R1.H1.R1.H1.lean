import OMAReductions.R_Erdos1165_erdos_1165_R1_H1_R1
import Mathlib

/-!
# Uniform probability of a three-way favourite-site tie

At local-time height `m`, a walk that avoids the current favourites can produce a new
favourite before the height increases. Last-exit decomposition and the planar heat kernel
bound give an escape probability at least a constant times `1 / √m`, even with two sites
to avoid. Two successive escapes yield a conditional tie probability at least a constant
times `1 / m`, and iteration across a doubling window gives a uniform lower bound.

The binomial heat-kernel estimates and the independent-block estimate for large local
times are adapted from `Erdos1166.erdos_1166.variants.erdos_taylor.R1.H3`.
-/

open Erdos1165 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Function

namespace OMA.E1165Escape

def maxLocalTime {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.range (n + 1)).sup fun k ↦ localTime X n ω (position X k ω)

/-- Every site has local time at most the maximal local time. -/
theorem localTime_le_maxLocalTime {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    (x : ℤ × ℤ) : localTime X n ω x ≤ maxLocalTime X n ω := by
  by_cases h : localTime X n ω x = 0
  · rw [h]
    exact Nat.zero_le _
  · have hpos : 0 < ((Finset.range (n + 1)).filter fun k ↦ position X k ω = x).card :=
      Nat.pos_of_ne_zero h
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hk
    rw [← hk.2]
    exact Finset.le_sup (f := fun j ↦ localTime X n ω (position X j ω)) hk.1

/-- A site is a favourite site at time `n` if and only if its local time equals the maximal local
time. -/
theorem mem_favouriteSites_iff {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    (x : ℤ × ℤ) : x ∈ favouriteSites X n ω ↔ localTime X n ω x = maxLocalTime X n ω := by
  constructor
  · intro hx
    refine le_antisymm (localTime_le_maxLocalTime X n ω x) ?_
    exact Finset.sup_le fun k _ ↦ hx _
  · intro h
    show ∀ y, localTime X n ω y ≤ localTime X n ω x
    intro y
    rw [h]
    exact localTime_le_maxLocalTime X n ω y

end OMA.E1165Escape

namespace OMA.E1165Escape

/-- Partial sums of a step sequence. -/
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

/-- Number of visits to the origin at times `0, …, n`. -/
def visits (y : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦ pos y t = 0).card

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` coordinates. -/
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

lemma visits_congr {y y' : ℕ → ℤ × ℤ} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    visits y n = visits y' n := by
  unfold visits
  congr 1
  refine Finset.filter_congr fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [pos_congr h (by omega)]

/-- extension by zero of a finite window -/
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

/-- fixed-time Markov property: shifting does not change probabilities -/
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

end OMA.E1165Escape

namespace OMA.E1165Escape

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

/-- independence of disjoint blocks, combined with the Markov property -/
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

end OMA.E1165Escape

namespace OMA.E1165Escape

/-- number of `±1` paths of length `t` ending at `u` -/
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

/-- the 2D count factorizes after the 45 degree rotation -/
lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

end OMA.E1165Escape

namespace OMA.E1165Escape

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

/-- the return probability bound, in counting form -/
lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring

end OMA.E1165Escape

namespace OMA.E1165Escape

lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

/-- return probability, as a real number -/
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = 0}).toReal

lemma u_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

end OMA.E1165Escape
namespace OMA.E1165Escape

def NoRet (m : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ s, 1 ≤ s → s ≤ m → pos y s ≠ 0}

def FR (t : ℕ) : Set (ℕ → ℤ × ℤ) := {y | pos y t = 0 ∧ ∀ s, 1 ≤ s → s < t → pos y s ≠ 0}

def Vis (n k : ℕ) : Set (ℕ → ℤ × ℤ) := {y | k ≤ visits y n}

lemma det_noRet (m : ℕ) : Det m (NoRet m) := fun y y' h hy s h1 h2 ↦ by
  rw [← pos_congr h h2]; exact hy s h1 h2

lemma det_FR (t : ℕ) : Det t (FR t) := fun y y' h hy ↦
  ⟨by rw [← pos_congr h le_rfl]; exact hy.1,
   fun s h1 h2 ↦ by rw [← pos_congr h h2.le]; exact hy.2 s h1 h2⟩

lemma det_vis (n k : ℕ) : Det n (Vis n k) := fun y y' h hy ↦ by
  simp only [Vis, Set.mem_ofPred_eq] at hy ⊢
  rw [← visits_congr h]; exact hy

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]

lemma pos_sh (y : ℕ → ℤ × ℤ) {t : ℕ} (ht : pos y t = 0) (s : ℕ) :
    pos (sh t y) s = pos y (t + s) := by
  rw [pos_shift, ht, zero_add]

lemma sum_pairs (u : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range (2 * M + 1), u t =
      u 0 + ∑ j ∈ Finset.range M, (u (2 * j + 1) + u (2 * j + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring_nf

noncomputable def q {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ NoRet m}).toReal

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q_nonneg (m : ℕ) : 0 ≤ q X m := ENNReal.toReal_nonneg

lemma q_le_one (m : ℕ) : q X m ≤ 1 := by
  unfold q
  calc (ℙ {ω | path X ω ∈ NoRet m}).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) prob_le_one
    _ = 1 := by simp

lemma q_anti : Antitone (q X) := by
  intro a b hab
  unfold q
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω s h1 h2 ↦ ?_)
  exact hω s h1 (h2.trans hab)


end OMA.E1165Escape

namespace OMA.E1165Escape.Blocks
open OMA.E1165Escape

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma meas_block (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

/-- the return probability lower bound, in counting form -/
lemma prob_pos_ge (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

end OMA.E1165Escape.Blocks

namespace OMA.E1165Escape.Blocks
open OMA.E1165Escape Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma cb_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma u_even_ge (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := prob_pos_ge hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, c_even, pow_mul] at h'
  norm_num at h'
  refine (cb_sq_ge j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

lemma green_ge (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    Real.log (M + 1) / π ≤ ∑ t ∈ Finset.range (2 * M + 1), u X t := by
  have hpi := Real.pi_pos
  rw [sum_pairs]
  have h0 : 1 ≤ u X 0 := by
    have hu : u X 0 = 1 := by
      unfold u
      have : {ω | pos (path X ω) 0 = 0} = Set.univ := by
        ext ω; simp [pos_zero]
      rw [this, measure_univ]; simp
    rw [hu]
  have hs : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range M, (u X (2 * j + 1) + u X (2 * j + 2)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := u_even_ge hX (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
    linarith [u_nonneg X (2 * j + 1)]
  have hH : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) =
      ((harmonic (M + 1) : ℝ) - 1) / π := by
    rw [harmonic, Finset.sum_range_succ', Rat.cast_add, Rat.cast_sum]
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, zero_add, inv_one, add_sub_cancel_right]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hlog := log_add_one_le_harmonic (M + 1)
  have hcast : Real.log ((M : ℝ) + 1) ≤ Real.log (((M + 1 + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have e : Real.log (M + 1) / π ≤ 1 + ((harmonic (M + 1) : ℝ) - 1) / π := by
    have h1 : Real.log (M + 1) / π ≤ (harmonic (M + 1) : ℝ) / π := by
      gcongr; exact hcast.trans hlog
    have h2 : (harmonic (M + 1) : ℝ) / π = ((harmonic (M + 1) : ℝ) - 1) / π + 1 / π := by ring
    have h3 : 1 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    linarith
  linarith

lemma lastexit_le (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1),
      ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)} ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) fun t ↦
      {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq] at h1 h3
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · apply h2 (b - a) (by omega) (by omega)
      rw [pos_sh _ h1, show a + (b - a) = b by omega]; exact h3
    · apply h4 (a - b) (by omega) (by omega)
      rw [pos_sh _ h3, show b + (a - b) = a by omega]; exact h1
  calc ∑ t ∈ Finset.range (n + 1),
        ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)}
      = ∑ t ∈ Finset.range (n + 1),
          ℙ {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} :=
        Finset.sum_congr rfl fun t _ ↦ (prob_block hX (det_pos t 0) (det_noRet (n - t))).symm
    _ = ℙ (⋃ t ∈ Finset.range (n + 1),
          {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)}) :=
        (measure_biUnion_finset hdisj fun t _ ↦ meas_block hX (det_pos t 0)
          (det_noRet (n - t))).symm
    _ ≤ 1 := prob_le_one

lemma q_green (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    q X n * ∑ t ∈ Finset.range (n + 1), u X t ≤ 1 := by
  have h := lastexit_le hX n
  have hne : ∀ t ∈ Finset.range (n + 1), ℙ {ω | pos (path X ω) t = 0} *
      ℙ {ω | path X ω ∈ NoRet (n - t)} ≠ ⊤ := fun t _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum hne] at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul] at h'
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_) h'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (q_anti (Nat.sub_le n t)) (u_nonneg X t)

/-- the upper bound on the escape probability at even times -/
lemma q_le (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    q X (2 * M) * Real.log (M + 1) ≤ π := by
  have hpi := Real.pi_pos
  have h1 := q_green hX (2 * M)
  have h2 := green_ge hX M
  have h3 : q X (2 * M) * (Real.log (M + 1) / π) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (q_nonneg _)) h1
  have e : q X (2 * M) * Real.log (M + 1) = q X (2 * M) * (Real.log (M + 1) / π) * π := by
    rw [mul_assoc, div_mul_cancel₀ _ hpi.ne']
  rw [e]
  nlinarith

end OMA.E1165Escape.Blocks

namespace OMA.E1165Escape.Blocks
open OMA.E1165Escape Real

lemma visits_sh_le (y : ℕ → ℤ × ℤ) {t n N : ℕ} (ht : 1 ≤ t) (hp : pos y t = 0)
    (hN : t + n ≤ N) : visits (sh t y) n + 1 ≤ visits y N := by
  unfold visits
  set V := (Finset.range (N + 1)).filter fun a ↦ pos y a = 0
  have h0 : 0 ∈ V := Finset.mem_filter.mpr ⟨by simp, pos_zero y⟩
  have hc := Finset.card_erase_of_mem h0
  have hle : ((Finset.range (n + 1)).filter fun a ↦ pos (sh t y) a = 0).card ≤ (V.erase 0).card := by
    refine Finset.card_le_card_of_injOn (fun a ↦ t + a) ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp ha'.1
      refine Finset.mem_erase.mpr ⟨show t + a ≠ 0 by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (show t + a < N + 1 by omega), ?_⟩⟩
      show pos y (t + a) = 0
      rw [← pos_sh y hp]; exact ha'.2
    · intro a _ b _ hab
      have : t + a = t + b := hab
      omega
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

lemma det_compl {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) : Det m Aᶜ :=
  fun y y' h hy hy' ↦ hy (hA y' y (fun i hi ↦ (h i hi).symm) hy')

lemma sh_sh (a b : ℕ) (y : ℕ → ℤ × ℤ) : sh a (sh b y) = sh (b + a) y :=
  funext fun i ↦ by simp [sh, add_assoc]

/-- no block of length `M` among the first `N` blocks has `v` visits to its start -/
def Bad (M v N : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ i < N, sh (i * M) y ∉ Vis M v}

lemma det_bad (M v N : ℕ) : Det (N * M) (Bad M v N) := by
  intro y y' h hy i hi hv
  apply hy i hi
  refine det_vis M v _ _ (fun j hj ↦ ?_) hv
  simp only [sh]
  have : i * M + j < N * M := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  exact (h _ this).symm

lemma bad_succ (M v N : ℕ) :
    Bad M v (N + 1) = {y | y ∈ (Vis M v)ᶜ ∧ sh M y ∈ Bad M v N} := by
  ext y
  simp only [Bad, Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have := h 0 (by omega)
      rwa [Nat.zero_mul, sh_zero] at this
    rw [sh_sh, show M + i * M = (i + 1) * M by ring]
    exact h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · rw [Nat.zero_mul, sh_zero]; exact h0
    · have := h i (by omega)
      rwa [sh_sh, show M + i * M = (i + 1) * M by ring] at this

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma prob_bad (hX : IsSimpleRandomWalkSteps X) (M v : ℕ) :
    ∀ N, ℙ {ω | path X ω ∈ Bad M v N} = ℙ {ω | path X ω ∈ (Vis M v)ᶜ} ^ N
  | 0 => by
    have : {ω | path X ω ∈ Bad M v 0} = Set.univ := by
      ext ω; simp [Bad]
    rw [this, measure_univ, pow_zero]
  | N + 1 => by
    rw [bad_succ, pow_succ', ← prob_bad hX M v N]
    exact prob_block hX (det_compl (det_vis M v)) (det_bad M v N)

omit [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma bad_of_max (n M v N : ℕ) (hNM : N * M ≤ n) :
    {ω | maxLocalTime X n ω < v} ⊆ {ω | path X ω ∈ Bad M v N} := by
  intro ω hω i hi hv
  simp only [Set.mem_ofPred_eq] at hω
  simp only [Vis, Set.mem_ofPred_eq] at hv
  have hiM : i * M + M ≤ n := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  have h1 : visits (sh (i * M) (path X ω)) M ≤ localTime X n ω (position X (i * M) ω) := by
    unfold visits localTime
    refine Finset.card_le_card_of_injOn (fun a ↦ i * M + a) ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp ha'.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show i * M + a < n + 1 by omega), ?_⟩
      show pos (path X ω) (i * M + a) = pos (path X ω) (i * M)
      have e := pos_shift (path X ω) (i * M) a
      rw [ha'.2, add_zero] at e
      exact e
    · intro a _ b _ hab
      have : i * M + a = i * M + b := hab
      omega
  have h2 : localTime X n ω (position X (i * M) ω) ≤ maxLocalTime X n ω :=
    Finset.le_sup (f := fun k ↦ localTime X n ω (position X k ω))
      (Finset.mem_range.mpr (by omega))
  omega

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma compl_noRet (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ℙ {ω | path X ω ∈ NoRet n}ᶜ = ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} := by
  have hU : {ω | path X ω ∈ NoRet n}ᶜ = ⋃ t ∈ Finset.Icc 1 n, {ω | path X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, NoRet, Set.mem_iUnion, FR,
      Finset.mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ pos (path X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n)) fun t ↦ {ω | path X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
  rw [hU, measure_biUnion_finset hdisj fun t _ ↦ by rw [path_eq]; exact det_meas hX (det_FR t) 0]

lemma renewal_lower (hX : IsSimpleRandomWalkSteps X) (s : ℕ) :
    ∀ k, ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k ≤ ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)}
  | 0 => by
    have : {ω | path X ω ∈ Vis (0 * s) (0 + 1)} = Set.univ := by
      ext ω
      simp only [Vis, Set.mem_ofPred_eq, Set.mem_univ, iff_true, visits]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, pos_zero _⟩⟩
    rw [this, measure_univ, pow_zero]
  | k + 1 => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 s)) fun t ↦
        {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      simp only [FR, Set.mem_ofPred_eq] at h1 h2
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
      · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
    calc ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ (k + 1)
        = ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k := pow_succ' _ _
      _ ≤ ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)} := by
          gcongr; exact renewal_lower hX s k
      _ = ∑ t ∈ Finset.Icc 1 s,
            ℙ {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
          rw [compl_noRet hX, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦
            (prob_block hX (det_FR t) (det_vis (k * s) (k + 1))).symm
      _ = ℙ (⋃ t ∈ Finset.Icc 1 s,
            {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)}) :=
          (measure_biUnion_finset hdisj fun t _ ↦
            meas_block hX (det_FR t) (det_vis _ _)).symm
      _ ≤ ℙ {ω | path X ω ∈ Vis ((k + 1) * s) (k + 1 + 1)} := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨t, ht, h1, h2⟩ := Set.mem_iUnion₂.mp hω
          have ht' := Finset.mem_Icc.mp ht
          simp only [Vis, Set.mem_ofPred_eq] at h2 ⊢
          have := visits_sh_le (path X ω) ht'.1 h1.1
            (show t + k * s ≤ (k + 1) * s by nlinarith)
          omega

/-- the master estimate: independent blocks of `k` excursions of length `s` -/
lemma master (hX : IsSimpleRandomWalkSteps X) (n s k N : ℕ) (h : N * (k * s) ≤ n) :
    ℙ {ω | maxLocalTime X n ω < k + 1} ≤
      ENNReal.ofReal ((1 - (1 - q X s) ^ k) ^ N) := by
  refine (measure_mono (bad_of_max n (k * s) (k + 1) N h)).trans ?_
  rw [prob_bad hX]
  have hmV : MeasurableSet {ω | path X ω ∈ Vis (k * s) (k + 1)} := by
    rw [path_eq]; exact det_meas hX (det_vis _ _) 0
  have hmN : MeasurableSet {ω | path X ω ∈ NoRet s} := by
    rw [path_eq]; exact det_meas hX (det_noRet s) 0
  have e1 : ℙ {ω | path X ω ∈ (Vis (k * s) (k + 1))ᶜ} =
      1 - ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)} := prob_compl_eq_one_sub hmV
  have e2 : ℙ {ω | path X ω ∈ NoRet s}ᶜ = ENNReal.ofReal (1 - q X s) := by
    rw [prob_compl_eq_one_sub hmN]
    unfold q
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hq1 := q_le_one (X := X) s
  have hq0 := q_nonneg (X := X) s
  have hr : (1 - q X s) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [e1, ENNReal.ofReal_pow (by linarith [pow_nonneg (show 0 ≤ 1 - q X s by linarith) k]),
    ENNReal.ofReal_sub _ (pow_nonneg (by linarith) k), ENNReal.ofReal_one]
  gcongr
  rw [ENNReal.ofReal_pow (by linarith), ← e2]
  exact renewal_lower hX s k

end OMA.E1165Escape.Blocks
namespace OMA.E1165Escape.Blocks
open Real

lemma one_sub_ge_exp {x : ℝ} (h1 : x < 1) : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [div_add_one hp.ne', show x + (1 - x) = 1 by ring]
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := by
        gcongr
    _ = 1 - x := by rw [one_div, inv_inv]


end OMA.E1165Escape.Blocks

namespace OMA.E1165Escape

abbrev Site := ℤ × ℤ
abbrev Path := ℕ → Site

noncomputable def stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps

lemma step_count : (Measure.count : Measure Site) steps = 4 := by
  rw [steps_eq, Measure.count_apply_finset]
  rfl

instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [step_count]; norm_num)
    (by rw [step_count]; exact ENNReal.ofNat_ne_top)

noncomputable def law : Measure Path := Measure.infinitePi (fun _ : ℕ => stepLaw)

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => stepLaw)))

noncomputable local instance : MeasureSpace Path := ⟨law⟩

local instance : IsProbabilityMeasure (ℙ : Measure Path) := inferInstanceAs (IsProbabilityMeasure law)

abbrev coord (i : ℕ) (w : Path) := w i

lemma walk : IsSimpleRandomWalkSteps coord := by
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).mpr
    change law.map id = Measure.infinitePi (fun i : ℕ => law.map (coord i))
    rw [Measure.map_id]
    exact congrArg Measure.infinitePi (funext fun i => (Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i).symm)
  · intro i
    exact Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i

lemma prob_block_law {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    law {w | w ∈ A ∧ sh t w ∈ B} = law A * law B :=
  prob_block walk hA hB

lemma measurable_det {t : ℕ} {A : Set Path} (hA : Det t A) : MeasurableSet A := by
  let cut (w : Path) (i : Fin t) := w i
  have he : A = cut ⁻¹' {x | ext t x ∈ A} := by
    ext w
    exact ⟨hA _ _ (fun i hi => by simp [ext, cut, hi]),
      hA _ _ (fun i hi => by simp [ext, cut, hi])⟩
  rw [he]
  exact (measurable_pi_lambda _ fun i => measurable_pi_apply i.val) MeasurableSet.of_discrete

lemma det_localTime {w v : Path} {k n : ℕ} (h : ∀ i < n, w i = v i) (hk : k ≤ n)
    (x : Site) : localTime coord k w x = localTime coord k v x := by
  unfold localTime
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [show position coord j w = position coord j v from
    pos_congr h ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)]

lemma det_peak {w v : Path} {k n : ℕ} (h : ∀ i < n, w i = v i) (hk : k ≤ n) :
    maxLocalTime coord k w = maxLocalTime coord k v := by
  apply Finset.sup_congr rfl
  intro j hj
  rw [show position coord j w = position coord j v from
    pos_congr h ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk), det_localTime h hk]

lemma cast_log_pow_two (j : ℕ) : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

/-- A block of `2^(36*j)` steps reaches height `j²` with probability at least one half. -/
lemma peak_half (j : ℕ) (hj : 1 ≤ j) :
    (1 / 2 : ℝ≥0∞) ≤ law {w | j ^ 2 ≤ maxLocalTime coord (2 ^ (36 * j)) w} := by
  let s : ℕ := 2 * 2 ^ (32 * j)
  let k := j ^ 2
  let N := 2 ^ j
  let L : ℕ := 2 ^ (36 * j)
  have hs : N * (k * s) ≤ L := by
    have hk : k ≤ 2 ^ (2 * j) := by
      rw [pow_mul, pow_right_comm]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)).le _
    calc N * (k * s) ≤ 2 ^ j * (2 ^ (2 * j) * (2 * 2 ^ (32 * j))) := by
          dsimp [N, s]
          gcongr
      _ = 2 ^ (35 * j + 1) := by
          rw [← pow_succ' 2 (32 * j), ← pow_add, ← pow_add]
          congr 1
          omega
      _ ≤ L := Nat.pow_le_pow_right (by decide) (by omega)
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hq := Blocks.q_le walk (2 ^ (32 * j))
  change q coord s * Real.log (((2 ^ (32 * j) : ℕ) : ℝ) + 1) ≤ Real.pi at hq
  have hlog : 16 * (j : ℝ) ≤ Real.log (((2 ^ (32 * j) : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (Real.log_le_log (x := ((2 ^ (32 * j) : ℕ) : ℝ))
      (by positivity) (by linarith))
    rw [cast_log_pow_two]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have hq0 : 0 ≤ q coord s := q_nonneg _
  have hqj : q coord s * (4 * j) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog hq0
    linarith [Real.pi_lt_four]
  have hq4 : q coord s ≤ 1 / 4 := by nlinarith
  have hbase : 0 ≤ 1 - q coord s := by linarith
  have hkey : q coord s / (1 - q coord s) * (k : ℝ) ≤ (j : ℝ) / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_right hqj (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    dsimp [k]
    push_cast
    nlinarith
  have hsmall : (N : ℝ)⁻¹ ≤ (1 - q coord s) ^ k := by
    calc (N : ℝ)⁻¹ = Real.exp (-(j * Real.log 2)) := by
          dsimp [N]
          rw [Real.exp_neg, ← cast_log_pow_two, Real.exp_log (by positivity)]
      _ ≤ Real.exp (-(q coord s / (1 - q coord s)) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [Real.log_two_gt_d9]
      _ = (Real.exp (-(q coord s / (1 - q coord s)))) ^ k := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (1 - q coord s) ^ k := by
          gcongr
          exact Blocks.one_sub_ge_exp (by linarith)
  have hpow : (1 - (1 - q coord s) ^ k) ^ N ≤ 1 / 2 := by
    let p : ℝ := (1 - q coord s) ^ k
    have hp : 0 ≤ p := pow_nonneg hbase _
    have hp1 : p ≤ 1 := pow_le_one₀ hbase (by linarith)
    have hN : (0 : ℝ) < N := by dsimp [N]; positivity
    have hNp : 1 ≤ p * N := (inv_le_iff_one_le_mul₀ hN).mp hsmall
    calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := by
          gcongr
          linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-(p * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb : law {w | maxLocalTime coord L w < k + 1} ≤ (1 / 2 : ℝ≥0∞) := by
    refine (Blocks.master walk L s k N hs).trans ((ENNReal.ofReal_le_ofReal hpow).trans_eq ?_)
    norm_num [ENNReal.ofReal_div_of_pos]
  let B : Set Path := {w | j ^ 2 ≤ maxLocalTime coord L w}
  have hB : MeasurableSet B := measurable_det (fun w v h hw => by
    change j ^ 2 ≤ maxLocalTime coord L v
    rwa [← det_peak h le_rfl])
  have hbc : law Bᶜ ≤ 1 / 2 := hb.trans' (measure_mono fun w hw => by
    change ¬ j ^ 2 ≤ maxLocalTime coord L w at hw
    change maxLocalTime coord L w < k + 1
    omega)
  change _ ≤ law B
  rw [← compl_compl B, prob_compl_eq_one_sub hB.compl]
  exact (by norm_num : (1 / 2 : ℝ≥0∞) = 1 - 1 / 2).le.trans (tsub_le_tsub_left hbc 1)

/- ### Heat kernel and reflection of the increment law -/

noncomputable def pr (A : Set Path) : ℝ := (law A).toReal

lemma pr_le_one (A : Set Path) : pr A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := law) (s := A)))

lemma pr_mono {A B : Set Path} (h : A ⊆ B) : pr A ≤ pr B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

lemma pr_block {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    pr {w | w ∈ A ∧ sh t w ∈ B} = pr A * pr B := by
  simp [pr, prob_block_law hA hB, ENNReal.toReal_mul]

lemma pr_union_finset {ι : Type*} (I : Finset ι) (A : ι → Set Path) :
    pr (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, pr (A i) := by
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top law (A i))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top law (A i)))
    (measure_biUnion_finset_le I A)

lemma pr_union (A B : Set Path) : pr (A ∪ B) ≤ pr A + pr B := by
  rw [pr, pr, pr, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le _ _)

lemma c_even_le (j : ℕ) (u : ℤ) : c (2 * j) u ≤ j.centralBinom := by
  by_cases hn : u < -((2 * j : ℕ) : ℤ)
  · simp [c_neg _ _ hn]
  by_cases h : u % 2 = 0
  · let i := ((u + (2 * j : ℕ)) / 2).toNat
    have hi : 2 * (i : ℤ) - (2 * j : ℕ) = u := by dsimp [i]; omega
    rw [← hi, c_choose]
    exact Nat.choose_le_centralBinom _ _
  · rw [c_odd _ _ (by omega)]
    exact Nat.zero_le _

lemma c_odd_le (j : ℕ) (v : ℤ) : c (2 * j + 1) v ≤ 2 * j.centralBinom := by
  rw [c]
  simpa only [two_mul] using Nat.add_le_add (c_even_le j (v - 1)) (c_even_le j (v + 1))

lemma heat_bound (t : ℕ) (x : Site) : pr {w | pos w t = x} ≤ 2 / ((t : ℝ) + 1) := by
  obtain ⟨a, b⟩ := x
  have h := prob_pos_le walk t a b
  have ht := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_mul,
    show (4 : ℝ≥0∞).toReal = 4 by norm_num] at ht
  change pr {w | pos w t = (a,b)} * (4 : ℝ) ^ t ≤ _ at ht
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · by_cases hj : j = 0
    · subst j; norm_num; linarith [pr_le_one {w | pos w 0 = (a,b)}]
    have hp : pr {w | pos w (2*j) = (a,b)} ≤ (j.centralBinom : ℝ)^2 / 16^j := by
      rw [le_div_iff₀ (by positivity)]; rw [pow_mul] at ht; norm_num at ht
      refine ht.trans ?_
      have h₁ : (c (2*j) (a+b) : ℝ) ≤ j.centralBinom := by exact_mod_cast c_even_le j (a+b)
      have h₂ : (c (2*j) (a-b) : ℝ) ≤ j.centralBinom := by exact_mod_cast c_even_le j (a-b)
      simpa [pow_two] using mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine hp.trans ((cb_sq_le j (by omega)).trans ?_)
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · by_cases hj : j = 0
    · subst j; norm_num; exact pr_le_one _
    have hp : pr {w | pos w (2*j+1) = (a,b)} ≤ (j.centralBinom : ℝ)^2 / 16^j := by
      rw [le_div_iff₀ (by positivity)]
      rw [pow_succ, pow_mul] at ht; norm_num at ht
      have h₁ : (c (2*j+1) (a+b) : ℝ) ≤ 2 * j.centralBinom := by exact_mod_cast c_odd_le j (a+b)
      have h₂ : (c (2*j+1) (a-b) : ℝ) ≤ 2 * j.centralBinom := by exact_mod_cast c_odd_le j (a-b)
      have hmul := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (show (0 : ℝ) ≤ 2 * j.centralBinom by positivity)
      nlinarith only [ht, hmul]
    refine hp.trans ((cb_sq_le j (by omega)).trans ?_)
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma neg_step (x : Site) : -x ∈ steps ↔ x ∈ steps := by
  have h (y : Site) : y ∈ steps → -y ∈ steps := by
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl) <;> norm_num
  exact ⟨fun hx => neg_neg x ▸ h (-x) hx, h x⟩

lemma map_neg_step : stepLaw.map (fun x : Site => -x) = stepLaw := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (Measurable.of_discrete (f := fun x : Site => -x)) (measurableSet_singleton x)]
  have he : (fun y : Site => -y) ⁻¹' ({x} : Set Site) = {-x} := by
    ext y; simp
  rw [he]
  unfold stepLaw
  simp only [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, step_count]
  by_cases hx : x ∈ steps
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx),
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ((neg_step x).mpr hx)),
      Measure.count_singleton, Measure.count_singleton]
  · have key (z : Site) (hz : z ∉ steps) : steps ∩ {z} = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact ⟨fun ⟨hy,he⟩ => hz (he ▸ hy), False.elim⟩
    rw [key x hx, key (-x) (fun h => hx ((neg_step x).mp h))]

lemma map_neg : law.map (fun w : Path => fun i => -w i) = law := by
  unfold law
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => stepLaw)
    (f := fun _ (x : Site) => -x) (fun _ => Measurable.of_discrete)]
  simp only [map_neg_step]

lemma pos_neg (w : Path) (t : ℕ) : pos (fun i => -w i) t = -pos w t := by
  simp [pos]

def avoid (z : Site) (t : ℕ) : Set Path :=
  {w | ∀ k, 1 ≤ k → k ≤ t → pos w k ≠ 0 ∧ pos w k ≠ z}

lemma det_avoid (z : Site) (t : ℕ) : Det t (avoid z t) := by
  intro w v h hw k hk hkt
  rw [← pos_congr h hkt]
  exact hw k hk hkt

lemma pr_avoid_neg (z : Site) (t : ℕ) : pr (avoid (-z) t) = pr (avoid z t) := by
  have he : (fun w : Path => fun i => -w i) ⁻¹' avoid z t = avoid (-z) t := by
    ext w
    simp [avoid, pos_neg, neg_eq_iff_eq_neg]
  unfold pr
  have hm : Measurable (fun w : Path => fun i => -w i) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).neg
  rw [← he, ← Measure.map_apply hm (measurable_det (det_avoid z t)), map_neg]

lemma pr_avoid_anti (z : Site) : Antitone (fun t => pr (avoid z t)) :=
  fun _ _ h => pr_mono fun _ hw k hk hkt => hw k hk (hkt.trans h)

/- ### Escape from one or two sites -/

/-- Decompose according to the last visit to `0` or `z` before the time horizon. -/
lemma last_taboo (z : Site) (N : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (N + 1),
      (pr {w | pos w k = 0} + pr {w | pos w k = z}) * pr (avoid z (N - k)) := by
  let A (k : ℕ) : Set Path := {w | pos w k = 0 ∧ sh k w ∈ avoid z (N - k)}
  let B (k : ℕ) : Set Path := {w | pos w k = z ∧ sh k w ∈ avoid (-z) (N - k)}
  have hcover : (⋃ k ∈ Finset.range (N + 1), A k ∪ B k) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    classical
    let s := (Finset.range (N + 1)).filter (fun k => pos w k = 0 ∨ pos w k = z)
    have hs : s.Nonempty := ⟨0, by simp [s, pos_zero]⟩
    let k := s.max' hs
    have hk : k ∈ s := Finset.max'_mem s hs
    have hkm := Finset.mem_filter.mp hk
    have hlast (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N - k) :
        pos w (k + j) ≠ 0 ∧ pos w (k + j) ≠ z := by
      have hkN := Finset.mem_range.mp hkm.1
      refine not_or.mp (fun h => ?_)
      have hmem : k + j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have := Finset.le_max' s _ hmem
      omega
    refine Set.mem_iUnion₂.mpr ⟨k, hkm.1, ?_⟩
    rcases hkm.2 with h | h
    · refine Or.inl ⟨h, fun j hj hjn => ?_⟩
      simpa [pos_shift, h] using hlast j hj hjn
    · refine Or.inr ⟨h, fun j hj hjn => ?_⟩
      have hl := hlast j hj hjn
      rw [pos_shift, h] at hl
      refine ⟨fun hz => hl.2 (by simp [hz]), fun hz => hl.1 (by simp [hz])⟩
  have hau (k : ℕ) : pr (A k) = pr {w | pos w k = 0} * pr (avoid z (N - k)) :=
    pr_block (det_pos k 0) (det_avoid z (N - k))
  have hbu (k : ℕ) : pr (B k) = pr {w | pos w k = z} * pr (avoid z (N - k)) := by
    change pr {w | w ∈ {v | pos v k = z} ∧ sh k w ∈ avoid (-z) (N - k)} = _
    rw [pr_block (det_pos k z) (det_avoid (-z) (N - k)), pr_avoid_neg]
  calc 1 = pr (⋃ k ∈ Finset.range (N + 1), A k ∪ B k) := by rw [hcover, pr, measure_univ, ENNReal.toReal_one]
    _ ≤ ∑ k ∈ Finset.range (N + 1), pr (A k ∪ B k) := pr_union_finset _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [add_mul, ← hau, ← hbu]
      exact pr_union _ _

lemma tab_heat (z : Site) (k : ℕ) :
    pr {w | pos w k = 0} + pr {w | pos w k = z} ≤ 4 / ((k : ℝ) + 1) := by
  linarith [heat_bound k 0, heat_bound k z, show (4 : ℝ) / (k + 1) =
    2 / (k + 1) + 2 / (k + 1) by ring]

lemma tab_green (z : Site) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (pr {w | pos w k = 0} + pr {w | pos w k = z})) ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  calc _ ≤ ∑ k ∈ Finset.range (N + 1), 4 / ((k : ℝ) + 1) :=
      Finset.sum_le_sum fun k _ => tab_heat z k
    _ = 4 * (harmonic (N + 1) : ℝ) := by
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [div_eq_mul_inv]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (N + 1)
      push_cast at h
      linarith

lemma escape_prob (z : Site) (j : ℕ) (hj : 1 ≤ j) :
    1 / (2000 * (j : ℝ)) ≤ pr (avoid z (2 ^ (160 * j))) := by
  let t : ℕ := 2 ^ (160 * j)
  let N := 16 * t
  let g (k : ℕ) := pr {w | pos w k = 0} + pr {w | pos w k = z}
  let R := pr (avoid z t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsplit : N + 1 = (15 * t + 1) + t := by dsimp [N]; omega
  have hlast := last_taboo z N
  change 1 ≤ ∑ k ∈ Finset.range (N + 1), g k * pr (avoid z (N - k)) at hlast
  rw [hsplit, Finset.sum_range_add] at hlast
  have hearly : (∑ k ∈ Finset.range (15 * t + 1), g k * pr (avoid z (N - k))) ≤
      R * (∑ k ∈ Finset.range (N + 1), g k) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => by
        exact mul_nonneg hR (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    rw [mul_comm R]
    refine mul_le_mul_of_nonneg_left (pr_avoid_anti z ?_)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have := Finset.mem_range.mp hk
    dsimp [N]; omega
  have hlate : (∑ k ∈ Finset.range t, g (15 * t + 1 + k) *
      pr (avoid z (N - (15 * t + 1 + k)))) ≤ 1 / 2 := by
    calc _ ≤ ∑ _k ∈ Finset.range t, 4 / (15 * (t : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc _ ≤ g _ * 1 := mul_le_mul_of_nonneg_left (pr_le_one _)
                (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            _ ≤ _ := by
                rw [mul_one]
                refine (tab_heat z _).trans ?_
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                push_cast
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ 1 / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have htr : (0 : ℝ) < t := by exact_mod_cast ht
          field_simp
          linarith
  have hlog : Real.log ((N : ℝ) + 1) ≤ 165 * (j : ℝ) := by
    have hx : (N : ℝ) + 1 ≤ (32 : ℝ) * (t : ℝ) := by
      have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
      dsimp [N]; push_cast; linarith
    refine (Real.log_le_log (by positivity) hx).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
      Real.log_pow]
    dsimp [t]
    rw [cast_log_pow_two]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  have hgr : ∑ k ∈ Finset.range (N + 1), g k ≤ 1000 * (j : ℝ) := by
    exact (tab_green z N).trans (by linarith)
  have hh := mul_le_mul_of_nonneg_left hgr hR
  change _ ≤ R
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

def box (L : ℕ) (x : Site) : Finset Site :=
  (Finset.Icc (x.1 - L) (x.1 + L)) ×ˢ (Finset.Icc (x.2 - L) (x.2 + L))

lemma box_mem (L : ℕ) (x y : Site) : y ∈ box L x ↔
    |y.1 - x.1| ≤ (L : ℤ) ∧ |y.2 - x.2| ≤ (L : ℤ) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

lemma box_card (L : ℕ) (x : Site) : (box L x).card = (2 * L + 1) ^ 2 := by
  have h (a : ℤ) : (Finset.Icc (a - L) (a + L)).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_product, h, h, pow_two]

def closeTo (z : Site) (L t : ℕ) : Set Path :=
  {w | pos w t ∈ (box L 0 ∪ box L z)}

lemma det_close (z : Site) (L t : ℕ) : Det t (closeTo z L t) := by
  intro w v h hw
  change pos v t ∈ box L 0 ∪ box L z
  rw [← pos_congr h le_rfl]
  exact hw

lemma close_bound (z : Site) (L t : ℕ) :
    pr (closeTo z L t) ≤ 4 * (2 * (L : ℝ) + 1) ^ 2 / ((t : ℝ) + 1) := by
  classical
  let F := box L 0 ∪ box L z
  have heq : closeTo z L t = ⋃ x ∈ F, {w | pos w t = x} := by
    ext w
    simp [F, closeTo]
  rw [heq]
  refine (pr_union_finset F _).trans ?_
  calc _ ≤ ∑ _x ∈ F, 2 / ((t : ℝ) + 1) := Finset.sum_le_sum fun x _ => heat_bound t x
    _ ≤ _ := by
      have hc : F.card ≤ 2 * (2 * L + 1) ^ 2 := by
        have := Finset.card_union_le (box L 0) (box L z)
        rw [box_card, box_card] at this
        dsimp [F]
        linarith
      have hc' : (F.card : ℝ) ≤ 2 * (2 * (L : ℝ) + 1) ^ 2 := by exact_mod_cast hc
      rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (2 * (2 * (L : ℝ) + 1) ^ 2) * (2 / ((t : ℝ) + 1)) := by gcongr
        _ = _ := by ring

lemma separation_prob (z : Site) (j : ℕ) (hj : 1 ≤ j) :
    1 / (4000 * (j : ℝ)) ≤ pr (avoid z (2 ^ (160 * j)) \ closeTo z (2 ^ (36 * j)) (2 ^ (160 * j))) := by
  let t : ℕ := 2 ^ (160 * j)
  let L : ℕ := 2 ^ (36 * j)
  have hL : (1 : ℝ) ≤ L := by dsimp [L]; push_cast; exact one_le_pow₀ (by norm_num)
  have hnum : 144000 * (j : ℝ) * (L : ℝ) ^ 2 ≤ t := by
    have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    dsimp [L, t]
    push_cast
    calc _ ≤ (2 : ℝ) ^ (18 : ℕ) * 2 ^ j * (2 ^ (36 * j)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (18 + j + (36 * j) * 2) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (160 * j) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hc : pr (closeTo z L t) ≤ 1 / (4000 * (j : ℝ)) := by
    refine (close_bound z L t).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (2 * (L : ℝ) + 1) ^ 2 ≤ 9 * (L : ℝ) ^ 2 := by
      calc _ ≤ (3 * (L : ℝ)) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have hf := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16000 * (j : ℝ) by positivity)
    nlinarith only [hnum, hf]
  have he := escape_prob z j hj
  have hs : avoid z t ⊆ (avoid z t \ closeTo z L t) ∪ closeTo z L t := by
    intro w hw
    by_cases h : w ∈ closeTo z L t
    · exact Or.inr h
    · exact Or.inl ⟨hw, h⟩
  have h := (pr_mono hs).trans (pr_union _ _)
  change _ ≤ pr (avoid z t \ closeTo z L t)
  have hEq : 1 / (2000 * (j : ℝ)) = 2 * (1 / (4000 * (j : ℝ))) := by ring
  change 1 / (2000 * (j : ℝ)) ≤ pr (avoid z t) at he
  linarith

/- ### A fresh block after the escape -/

def legal (L : ℕ) : Set Path := {w | ∀ i < L, w i ∈ steps}

lemma legal_det (L : ℕ) : Det L (legal L) := by
  intro w v h hw i hi
  rw [← h i hi]
  exact hw i hi

lemma ae_legal : ∀ᵐ w ∂law, ∀ i : ℕ, w i ∈ steps := by
  rw [ae_all_iff]
  intro i
  have h := prob_step walk i stepsᶜ
  rw [Set.inter_compl_self, measure_empty, mul_zero] at h
  exact ae_iff.mpr h

lemma peakLegal_half (j : ℕ) (hj : 1 ≤ j) :
    (1 / 2 : ℝ≥0∞) ≤ law ({w | j^2 ≤ maxLocalTime coord (2 ^ (36*j)) w} ∩ legal (2 ^ (36*j))) := by
  refine (peak_half j hj).trans_eq (measure_congr ?_)
  filter_upwards [ae_legal] with w hw
  apply propext
  exact ⟨fun h => ⟨h, fun i _ => hw i⟩, fun h => h.1⟩

lemma displacement {w : Path} {L : ℕ} (hw : w ∈ legal L) (k : ℕ) (hk : k ≤ L) :
    |(pos w k).1| ≤ (k : ℤ) ∧ |(pos w k).2| ≤ (k : ℤ) := by
  induction k with
  | zero => simp [pos_zero]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have he (v : Site) (hv : v ∈ steps) : |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
      simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨h3,h4⟩ := he (w k) (hw k (by omega))
    rw [pos_succ]
    constructor
    · change |(pos w k).1 + (w k).1| ≤ _
      exact (abs_add_le ..).trans (by omega)
    · change |(pos w k).2 + (w k).2| ≤ _
      exact (abs_add_le ..).trans (by omega)

def safe (j : ℕ) (z : Site) : Set Path :=
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  {w | w ∈ avoid z t \ closeTo z L t ∧
    sh t w ∈ {v | j^2 ≤ maxLocalTime coord L v} ∩ legal L}

lemma det_peak_ge (L m : ℕ) : Det L {w | m ≤ maxLocalTime coord L w} := by
  intro w v h hw
  change m ≤ maxLocalTime coord L v
  rwa [← det_peak h le_rfl]

lemma safe_det (j : ℕ) (z : Site) : Det (2^(160*j) + 2^(36*j)) (safe j z) := by
  intro w v h hw
  have hfirst : ∀ i < 2^(160*j), w i = v i := fun i hi => h i
    (hi.trans_le (Nat.le_add_right _ _))
  refine ⟨⟨det_avoid _ _ _ _ (hfirst) hw.1.1,
    fun hv => hw.1.2 (det_close _ _ _ _ _ (fun i hi => (hfirst i hi).symm) hv)⟩, ?_⟩
  have he : ∀ i < 2^(36*j), sh (2^(160*j)) w i = sh (2^(160*j)) v i :=
    fun i hi => h _ (by omega)
  exact ⟨det_peak_ge _ _ _ _ he hw.2.1, legal_det _ _ _ he hw.2.2⟩

lemma safe_prob (j : ℕ) (hj : 1 ≤ j) (z : Site) :
    ENNReal.ofReal (1 / (8000 * (j : ℝ))) ≤ law (safe j z) := by
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  have hA : Det t (avoid z t \ closeTo z L t) := by
    intro w v h hw
    exact ⟨det_avoid _ _ _ _ h hw.1, fun hv => hw.2 (det_close _ _ _ _ _ (fun i hi => (h i hi).symm) hv)⟩
  have hB : Det L ({v | j^2 ≤ maxLocalTime coord L v} ∩ legal L) :=
    fun w v h hw => ⟨det_peak_ge _ _ _ _ h hw.1, legal_det _ _ _ h hw.2⟩
  unfold safe
  dsimp only
  rw [prob_block_law hA hB]
  have hh := ENNReal.ofReal_le_ofReal (separation_prob z j hj)
  rw [pr, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  have hm := mul_le_mul' hh (peakLegal_half j hj)
  refine le_trans ?_ hm
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    norm_num [ENNReal.ofReal_div_of_pos], ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

lemma safe_avoid (j : ℕ) (z : Site) {w : Path} (hw : w ∈ safe j z) :
    w ∈ avoid z (2 ^ (160*j) + 2 ^ (36*j)) := by
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  intro k hk hkn
  by_cases hkt : k ≤ t
  · exact hw.1.1 k hk hkt
  have hdist := displacement hw.2.2 (k - t) (show k - t ≤ L by omega)
  have hshift : pos w k = pos w t + pos (sh t w) (k - t) := by
    conv_lhs => rw [show k = t + (k-t) by omega]
    exact pos_shift w t _
  have hn : pos w t ∉ box L 0 ∪ box L z := hw.1.2
  have hb (x : Site) (he : pos w k = x) : pos w t ∈ box L x := by
    have heq : pos w t - x = -pos (sh t w) (k - t) := by rw [← he, hshift]; abel
    rw [box_mem]
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change (pos w t).1 - x.1 = -(pos (sh t w) (k-t)).1 at h1
    change (pos w t).2 - x.2 = -(pos (sh t w) (k-t)).2 at h2
    rw [h1, h2, abs_neg, abs_neg]
    exact ⟨hdist.1.trans (by omega), hdist.2.trans (by omega)⟩
  exact ⟨fun he => hn (Finset.mem_union_left _ (hb 0 he)),
    fun he => hn (Finset.mem_union_right _ (hb z he))⟩

/- ### Local times before the next record -/

abbrev peak (w : Path) (n : ℕ) := maxLocalTime coord n w
abbrev localTimeAt (w : Path) (n : ℕ) (x : Site) := localTime coord n w x

def levelSet (w : Path) (n m : ℕ) : Set Site := {x | m ≤ localTimeAt w n x}

lemma local_succ (w : Path) (n : ℕ) (x : Site) :
    localTimeAt w (n + 1) x = localTimeAt w n x + if pos w (n + 1) = x then 1 else 0 := by
  unfold localTimeAt localTime
  rw [Finset.range_add_one (n := n + 1)]
  split_ifs with h
  · have hh : position coord (n + 1) w = x := h
    rw [Finset.filter_insert, if_pos hh, Finset.card_insert_of_notMem]
    simp
  · have hh : position coord (n + 1) w ≠ x := h
    rw [Finset.filter_insert, if_neg hh, add_zero]

lemma local_mono (w : Path) (x : Site) : Monotone (fun n => localTimeAt w n x) := by
  intro n k h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

lemma peak_mono (w : Path) : Monotone (peak w) :=
  fun _ _ h => Finset.sup_le fun _ _ => (local_mono w _ h).trans (localTime_le_maxLocalTime _ _ _ _)

lemma peak_zero (w : Path) : peak w 0 = 1 := by
  have hz : ({0} : Finset ℕ).filter (fun k => position coord k w = 0) = {0} := by
    rw [Finset.filter_singleton, if_pos (position_zero coord w)]
  simp only [peak, maxLocalTime, zero_add, Finset.range_one, Finset.sup_singleton,
    position_zero, localTime, hz, Finset.card_singleton]

lemma peak_succ (w : Path) (n : ℕ) : peak w (n + 1) ≤ peak w n + 1 := by
  refine Finset.sup_le fun i _ => ?_
  change localTimeAt w (n + 1) (pos w i) ≤ _
  rw [local_succ]
  have hh : localTimeAt w n (pos w i) ≤ peak w n := localTime_le_maxLocalTime coord n w _
  split_ifs <;> omega

lemma level_nonempty (w : Path) (n m : ℕ) (hm : m ≤ peak w n) : (levelSet w n m).Nonempty := by
  by_contra h
  have hz : ∀ x : Site, localTimeAt w n x < m := fun x =>
    lt_of_not_ge (fun hx => h ⟨x, hx⟩)
  have hm0 := hz 0
  have hg : peak w n ≤ m - 1 := Finset.sup_le fun i _ => by
    change localTimeAt w n (pos w i) ≤ _
    have := hz (pos w i)
    omega
  omega

lemma level_favourite {w : Path} {n m : ℕ} (h : peak w n = m) :
    levelSet w n m = favouriteSites coord n w := by
  ext x
  rw [mem_favouriteSites_iff]
  change _ ↔ localTimeAt w n x = peak w n
  rw [h]
  exact ⟨fun hx => le_antisymm (h ▸ localTime_le_maxLocalTime coord n w x) hx, fun hx => hx.ge⟩

lemma level_mono (w : Path) (m : ℕ) : Monotone (fun n => levelSet w n m) :=
  fun _ _ h x hx => hx.trans (local_mono w x h)

lemma level_succ (w : Path) (n m : ℕ) :
    levelSet w (n + 1) m ⊆ insert (pos w (n + 1)) (levelSet w n m) := by
  intro x hx
  change m ≤ localTimeAt w (n + 1) x at hx
  rw [local_succ] at hx
  by_cases h : pos w (n + 1) = x
  · exact Or.inl h.symm
  · exact Or.inr (show m ≤ localTimeAt w n x by simpa [h] using hx)

lemma level_zero (w : Path) (m : ℕ) (hm : 1 ≤ m) : levelSet w 0 m ⊆ {pos w 0} := by
  intro x hx
  change m ≤ localTimeAt w 0 x at hx
  by_contra h
  have he : pos w 0 ≠ x := fun he => h (Set.mem_singleton_iff.mpr he.symm)
  have hz : localTimeAt w 0 x = 0 := by simp [localTime, show position coord 0 w ≠ x from he]
  omega

def atLevel (w : Path) (m k n : ℕ) : Prop := peak w n = m ∧ (k : ℕ∞) ≤ (levelSet w n m).encard

def firstLevel (w : Path) (m k n : ℕ) : Prop :=
  atLevel w m k n ∧ ∀ t < n, ¬ atLevel w m k t

lemma firstLevel_exact {w : Path} {m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h : firstLevel w m k n) : (levelSet w n m).encard = k ∧ pos w n ∈ levelSet w n m := by
  cases n with
  | zero =>
    have hs := level_zero w m hm
    have hb : (levelSet w 0 m).encard ≤ 1 := (Set.encard_le_encard hs).trans_eq (Set.encard_singleton _)
    have hk' : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
    have he := le_antisymm (hb.trans hk') h.1.2
    obtain ⟨x,hx⟩ := Set.one_le_encard_iff_nonempty.mp (hk'.trans h.1.2)
    exact ⟨he, (Set.mem_singleton_iff.mp (hs hx)) ▸ hx⟩
  | succ n =>
    have hbefore : (levelSet w n m).encard < (k : ℕ∞) := by
      by_contra! hcon
      apply h.2 n (by omega)
      refine ⟨le_antisymm ((peak_mono w (by omega : n ≤ n + 1)).trans_eq h.1.1) ?_, hcon⟩
      have hk' : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
      obtain ⟨x,hx⟩ := Set.one_le_encard_iff_nonempty.mp (hk'.trans hcon)
      exact hx.trans (localTime_le_maxLocalTime _ _ _ _)
    have hkpred : (levelSet w n m).encard ≤ ((k - 1 : ℕ) : ℕ∞) := by
      have he : ((k - 1 : ℕ) : ℕ∞) + 1 = k := by
        exact_mod_cast (show k - 1 + 1 = k by omega)
      exact (ENat.lt_add_one_iff (by simp)).mp (he ▸ hbefore)
    have hle := (Set.encard_le_encard (level_succ w n m)).trans (Set.encard_insert_le _ _)
    refine ⟨le_antisymm (hle.trans ?_) h.1.2, ?_⟩
    · have he : ((k - 1 : ℕ) : ℕ∞) + 1 = k := by
        exact_mod_cast (show k - 1 + 1 = k by omega)
      rw [← he]
      gcongr
    · by_contra hp
      have hsub : levelSet w (n + 1) m ⊆ levelSet w n m := by
        intro x hx
        rcases level_succ w n m hx with he | hx'
        · exact False.elim (hp (he ▸ hx))
        · exact hx'
      exact (not_le_of_gt hbefore) (h.1.2.trans (Set.encard_le_encard hsub))

lemma level_pair {w : Path} {m k n : ℕ} (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    (h : firstLevel w m k n) : ∃ z : Site, levelSet w n m = {pos w n, pos w n + z} := by
  have he := firstLevel_exact hm (by omega : 1 ≤ k) h
  rcases hk with rfl | rfl
  · obtain ⟨x,hx⟩ := Set.encard_eq_one.mp he.1
    have hp : pos w n = x := by simpa [hx] using he.2
    exact ⟨0, by simp [hx, hp]⟩
  · obtain ⟨x,y,hne,hxy⟩ := Set.encard_eq_two.mp he.1
    have hp : pos w n = x ∨ pos w n = y := by simpa [hxy] using he.2
    rcases hp with heq | heq
    · refine ⟨y - pos w n, ?_⟩
      rw [hxy, heq, show x + (y - x) = y by abel]
    · refine ⟨x - pos w n, ?_⟩
      rw [hxy, heq, show y + (x - y) = x by abel]
      ext u; simp [or_comm]

lemma shift_local (w : Path) (n s : ℕ) (x : Site) :
    localTimeAt (sh n w) s x ≤ localTimeAt w (n + s) (pos w n + x) := by
  unfold localTimeAt localTime
  refine Finset.card_le_card_of_injOn (fun i => n + i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨by omega, ?_⟩
  change pos w (n + i) = pos w n + x
  rw [pos_shift, show pos (sh n w) i = x from hi.2]

lemma avoid_frozen {w : Path} {n : ℕ} {z : Site} {D : ℕ} (h : sh n w ∈ avoid z D)
    {x : Site} (hx : x ∈ ({pos w n, pos w n + z} : Set Site)) (k : ℕ) (hk : k ≤ D) :
    localTimeAt w (n + k) x = localTimeAt w n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, local_succ, if_neg, add_zero, ih (by omega)]
    intro he
    rw [Nat.add_assoc, pos_shift w n (k+1)] at he
    rcases hx with hx | hx
    · have he' : pos w n + pos (sh n w) (k+1) = pos w n + 0 :=
        he.trans (hx.trans (add_zero _).symm)
      exact (h (k+1) (by omega) hk).1 (add_left_cancel he')
    · have hxx : x = pos w n + z := hx
      rw [hxx] at he
      exact (h (k+1) (by omega) hk).2 (add_left_cancel he)

lemma safe_advances {w : Path} {m n j k : ℕ} {z : Site} (hm : 1 ≤ m) (hmj : m ≤ j^2)
    (hle : atLevel w m k n) (hset : levelSet w n m = {pos w n, pos w n + z})
    (hs : sh n w ∈ safe j z) : ∃ r, atLevel w m (k + 1) r := by
  classical
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  let D := t + L
  let F : Set Site := levelSet w n m
  have hf (x : Site) (hx : x ∈ F) (s : ℕ) (hsD : s ≤ D) : localTimeAt w (n+s) x = localTimeAt w n x :=
    avoid_frozen (safe_avoid j z hs) (hset ▸ hx) s hsD
  have hh : m ≤ peak (sh t (sh n w)) L := hmj.trans hs.2.1
  obtain ⟨x,hx⟩ := level_nonempty (sh t (sh n w)) L m hh
  have hv := (show m ≤ localTimeAt (sh t (sh n w)) L x from hx).trans
    (shift_local (sh n w) t L x)
  have hv' := hv.trans (shift_local w n (t+L) (pos (sh n w) t + x))
  have hnot : pos w n + (pos (sh n w) t + x) ∉ F := by
    intro hmem
    -- The fresh block contains no visit to either of the already level-m sites.
    obtain ⟨s, hsx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < m) (show m ≤ localTimeAt (sh t (sh n w)) L x from hx))
    rw [Finset.mem_filter, Finset.mem_range] at hsx
    have hpos : pos (sh n w) (t + s) = pos (sh n w) t + x := by
      rw [pos_shift, show pos (sh t (sh n w)) s = x from hsx.2]
    have ht : 0 < t := by dsimp [t]; positivity
    have hz := safe_avoid j z hs (t + s) (by omega)
      (show t + s ≤ t + L by omega)
    change _ ∈ levelSet w n m at hmem
    have he := hset ▸ hmem
    rcases he with he | he
    · have he' : pos w n + (pos (sh n w) t + x) = pos w n := he
      exact hz.1 (hpos.trans (add_left_cancel (he'.trans (add_zero _).symm)))
    · have he' : pos w n + (pos (sh n w) t + x) = pos w n + z := he
      exact hz.2 (hpos.trans (add_left_cancel he'))
  let P (s : ℕ) := ∃ y ∉ F, m ≤ localTimeAt w (n + s) y
  have hex : ∃ s, P s := ⟨D, _, hnot, hv'⟩
  let s := Nat.find hex
  have hsD : s ≤ D := Nat.find_min' hex ⟨_,hnot,hv'⟩
  have hs0 : 0 < s := by
    by_contra! h
    have h' : s = 0 := by omega
    obtain ⟨y,hy,hym⟩ := Nat.find_spec hex
    change m ≤ localTimeAt w (n+s) y at hym
    rw [h', Nat.add_zero] at hym
    exact hy hym
  obtain ⟨y,hy,hym⟩ := Nat.find_spec hex
  have hcap (u : Site) : localTimeAt w (n + s) u ≤ m := by
    by_cases hu : u ∈ F
    · rw [hf u hu s hsD]
      exact (localTime_le_maxLocalTime coord n w _).trans_eq hle.1
    · have hprev : localTimeAt w (n + (s - 1)) u < m := by
        by_contra! hh'
        exact Nat.find_min hex (show s - 1 < s by omega) ⟨u,hu,hh'⟩
      rw [show n + s = n + (s-1) + 1 by omega, local_succ]
      split_ifs <;> omega
  refine ⟨n+s, le_antisymm (Finset.sup_le fun _ _ => hcap _) (hym.trans
    (localTime_le_maxLocalTime _ _ _ _)), ?_⟩
  have hsub : insert y F ⊆ levelSet w (n+s) m := by
    intro u hu
    rcases hu with rfl | hu
    · exact hym
    · exact level_mono w m (by omega : n ≤ n+s) hu
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem hy]
  exact add_le_add_left hle.2 1

/- ### Conditioning at the first time a level has a given number of favourites -/

lemma level_congr {w v : Path} {n t m : ℕ} (h : ∀ i < n, w i = v i) (ht : t ≤ n) :
    levelSet w t m = levelSet v t m := by
  ext x
  change (m ≤ localTimeAt w t x) ↔ (m ≤ localTimeAt v t x)
  rw [show localTimeAt w t x = localTimeAt v t x from det_localTime h ht x]

lemma atLevel_congr {w v : Path} {n t m k : ℕ} (h : ∀ i < n, w i = v i) (ht : t ≤ n) :
    atLevel w m k t ↔ atLevel v m k t := by
  unfold atLevel
  rw [show peak w t = peak v t from det_peak h ht, level_congr h ht]

def stage (m k : ℕ) : Set Path := {w | ∃ n, atLevel w m k n}

def clean (a m : ℕ) : Set Path := {w | ∀ l, a ≤ l → l < m → w ∉ stage l 3}

lemma stage_meas (m k : ℕ) : MeasurableSet (stage m k) := by
  have he : stage m k = ⋃ n : ℕ, {w | atLevel w m k n} := by ext w; simp [stage]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurable_det (fun _ _ h hw => (atLevel_congr h le_rfl).mp hw)

lemma clean_meas (a m : ℕ) : MeasurableSet (clean a m) := by
  have he : clean a m = ⋂ l : ℕ, ⋂ (_ : a ≤ l), ⋂ (_ : l < m), (stage l 3)ᶜ := by
    ext w; simp [clean]
  rw [he]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (stage_meas l 3).compl

lemma clean_prefix {w v : Path} {a m n : ℕ} (h : ∀ i < n, w i = v i)
    (hw : w ∈ clean a m) (hp : peak v n = m) : v ∈ clean a m := by
  intro l hal hlm ⟨t, ht⟩
  have htn : t < n := by
    by_contra! hnt
    have hle := peak_mono v hnt
    rw [hp, ht.1] at hle
    exact (not_le_of_gt hlm) hle
  exact hw l hal hlm ⟨t, (atLevel_congr h htn.le).mpr ht⟩

def slice (a m k : ℕ) (i : ℕ × Site) : Set Path :=
  {w | w ∈ clean a m ∧ firstLevel w m k i.1 ∧ levelSet w i.1 m = {pos w i.1, pos w i.1 + i.2}}

lemma slice_det (a m k : ℕ) (i : ℕ × Site) : Det i.1 (slice a m k i) := by
  intro w v h hw
  have ht := (atLevel_congr h le_rfl).mp hw.2.1.1
  refine ⟨clean_prefix h hw.1 ht.1, ⟨ht, fun t htn ht' => hw.2.1.2 t htn
    ((atLevel_congr h htn.le).mpr ht')⟩, ?_⟩
  rw [← level_congr h le_rfl, ← pos_congr h le_rfl]
  exact hw.2.2

lemma pair_same {x y z : Site} (h : ({x, x+y} : Set Site) = {x, x+z}) : y = z := by
  have h1 : x+y ∈ ({x, x+z} : Set Site) := h ▸ (Or.inr rfl : x+y ∈ ({x, x+y} : Set Site))
  have h2 : x+z ∈ ({x, x+y} : Set Site) := h.symm ▸ (Or.inr rfl : x+z ∈ ({x, x+z} : Set Site))
  rcases h1 with h1 | h1
  · have hy : x+y = x := h1
    rcases h2 with h2 | h2
    · have hz : x+z = x := h2
      exact add_left_cancel (hy.trans hz.symm)
    · have hz : x+z = x+y := h2
      exact (add_left_cancel hz).symm
  · have he : x+y = x+z := h1
    exact add_left_cancel he

lemma slice_disjoint (a m k : ℕ) : Pairwise (Disjoint on slice a m k) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun w hi hj => hij ?_
  have hi' := hi.2.1
  have hj' := hj.2.1
  have hn : i.1 = j.1 := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => hi'.2 _ h hj'.1)
    · exact le_of_not_gt (fun h => hj'.2 _ h hi'.1)
  have hjs := hj.2.2
  rw [← hn] at hjs
  have he := hi.2.2.symm.trans hjs
  exact Prod.ext hn (pair_same he)

lemma slice_cover (a m k : ℕ) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2) :
    (⋃ i, slice a m k i) = clean a m ∩ stage m k := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨hi.1, ⟨i.1, hi.2.1.1⟩⟩
  · rintro ⟨hc,hs⟩
    change ∃ n, atLevel w m k n at hs
    let n := Nat.find hs
    have hf : firstLevel w m k n := ⟨Nat.find_spec hs, fun _ ht => Nat.find_min hs ht⟩
    obtain ⟨z,hz⟩ := level_pair hm hk hf
    exact Set.mem_iUnion.mpr ⟨(n,z), hc, hf, hz⟩

noncomputable def rate (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / (8000 * (j : ℝ)))

/-- Partition by the first time and relative positions of the current favourites. -/
lemma stage_lower (a m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j^2) (hj : 1 ≤ j)
    (hk : k = 1 ∨ k = 2) :
    rate j * law (clean a m ∩ stage m k) ≤ law (clean a m ∩ stage m (k+1)) := by
  let A := slice a m k
  let B (i : ℕ × Site) : Set Path := {w | w ∈ A i ∧ sh i.1 w ∈ safe j i.2}
  have hA (i : ℕ × Site) : MeasurableSet (A i) := measurable_det (slice_det a m k i)
  have hB (i : ℕ × Site) : MeasurableSet (B i) := by
    apply measurable_det (t := i.1 + (2^(160*j) + 2^(36*j)))
    intro w v h hw
    refine ⟨slice_det _ _ _ _ _ _ (fun l hl => h l (hl.trans_le (Nat.le_add_right _ _))) hw.1,
      safe_det _ _ _ _ (fun l hl => h _ (Nat.add_lt_add_left hl i.1)) hw.2⟩
  have hAd : Pairwise (Disjoint on A) := slice_disjoint a m k
  have hBd : Pairwise (Disjoint on B) := fun i l h =>
    (hAd h).mono (fun _ hw => hw.1) (fun _ hw => hw.1)
  have hs : (⋃ i, B i) ⊆ clean a m ∩ stage m (k+1) := by
    intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    exact ⟨hi.1.1, safe_advances hm hmj hi.1.2.1.1 hi.1.2.2 hi.2⟩
  have he : (⋃ i, A i) = clean a m ∩ stage m k := slice_cover a m k hm hk
  rw [← he, measure_iUnion hAd hA, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans ((measure_iUnion hBd hB).symm.trans_le (measure_mono hs))
  rw [show law (B i) = law (A i) * law (safe j i.2) from
    prob_block_law (slice_det a m k i) (safe_det j i.2)]
  calc rate j * law (A i) ≤ law (safe j i.2) * law (A i) :=
        mul_le_mul' (safe_prob j hj i.2) le_rfl
    _ = _ := mul_comm _ _

lemma ae_reach (m : ℕ) : ∀ᵐ w ∂law, ∃ n, m ≤ peak w n := by
  let s : ℕ := 2 * 2^32
  let Q : Set Path := {w | ¬ ∃ n, m ≤ peak w n}
  let r : ℝ := 1 - (1 - q coord s)^m
  have hq := Blocks.q_le walk (2^32)
  have hq0 : 0 ≤ q coord s := q_nonneg _
  have hq1 : q coord s < 1 := by
    change q coord s * Real.log (((2^32 : ℕ) : ℝ) + 1) ≤ Real.pi at hq
    have hl : 16 ≤ Real.log (((2^32 : ℕ) : ℝ) + 1) := by
      refine le_trans ?_ (Real.log_le_log (x := ((2^32 : ℕ) : ℝ)) (by positivity) (by linarith))
      rw [cast_log_pow_two]
      norm_num
      linarith [Real.log_two_gt_d9]
    have := mul_le_mul_of_nonneg_left hl hq0
    linarith [Real.pi_lt_four]
  have hr0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hr1 : r < 1 := by dsimp [r]; linarith [pow_pos (show 0 < 1 - q coord s by linarith) m]
  have h (N : ℕ) : pr Q ≤ r^N := by
    have hsub : Q ⊆ {w | peak w (N * (m*s)) < m+1} := by
      intro w hw
      change peak w (N * (m*s)) < m+1
      exact lt_of_not_ge (fun hh => hw ⟨_, (Nat.le_succ m).trans hh⟩)
    have hh := (measure_mono hsub).trans (Blocks.master walk _ s m N le_rfl)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (pow_nonneg hr0 _)] at hreal
  have hzero := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) h
  have hQ : pr Q = 0 := le_antisymm hzero ENNReal.toReal_nonneg
  apply ae_iff.mpr
  exact ((ENNReal.toReal_eq_zero_iff (law Q)).mp hQ).resolve_right (measure_ne_top _ _)

lemma ae_stage_one (m : ℕ) (hm : 1 ≤ m) : ∀ᵐ w ∂law, w ∈ stage m 1 := by
  filter_upwards [ae_reach m] with w hw
  classical
  let n := Nat.find hw
  have hn : m ≤ peak w n := Nat.find_spec hw
  have heq : peak w n = m := by
    apply le_antisymm _ hn
    cases h : n with
    | zero => rw [peak_zero]; exact hm
    | succ k =>
      have hp : peak w k < m := lt_of_not_ge (Nat.find_min hw (by omega : k < n))
      exact (peak_succ w k).trans (by omega)
  have hs := level_nonempty w n m hn
  exact ⟨n, heq, Set.one_le_encard_iff_nonempty.mpr hs⟩

/-- Two escapes give the conditional success probability at a single height. -/
lemma clean_contract (a m j : ℕ) (ha : a ≤ m) (hm : 1 ≤ m) (hmj : m ≤ j^2) (hj : 1 ≤ j) :
    pr (clean a (m+1)) ≤ (1 - (1 / (8000 * (j : ℝ)))^2) * pr (clean a m) := by
  let p : ℝ := 1 / (8000 * (j : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have he : law (clean a m ∩ stage m 1) = law (clean a m) := by
    apply measure_congr
    filter_upwards [ae_stage_one m hm] with w hw
    exact propext ⟨fun h => h.1, fun h => ⟨h,hw⟩⟩
  have h1 := stage_lower a m 1 j hm hmj hj (Or.inl rfl)
  rw [he] at h1
  have h2 := stage_lower a m 2 j hm hmj hj (Or.inr rfl)
  have hb : rate j * (rate j * law (clean a m)) ≤ law (clean a m ∩ stage m 3) :=
    (mul_le_mul' le_rfl h1).trans h2
  have hbr := ENNReal.toReal_mono (measure_ne_top _ _) hb
  have hp0' : 0 ≤ (1 : ℝ) / (8000 * (j : ℝ)) := hp0
  simp only [ENNReal.toReal_mul, rate, ENNReal.toReal_ofReal hp0'] at hbr
  change p * (p * pr (clean a m)) ≤ pr (clean a m ∩ stage m 3) at hbr
  have hs : clean a (m+1) = clean a m \ stage m 3 := by
    ext w
    constructor
    · intro hw
      exact ⟨fun l hl hlt => hw l hl (by omega), hw m ha (by omega)⟩
    · rintro ⟨hw, hnm⟩ l hl hlt
      by_cases heq : l = m
      · simpa [heq] using hnm
      · exact hw l hl (by omega)
  have hs' : clean a (m+1) = clean a m \ (clean a m ∩ stage m 3) := by
    rw [hs]
    ext w; simp
  have hd : pr (clean a (m+1)) = pr (clean a m) - pr (clean a m ∩ stage m 3) := by
    rw [hs', pr, measure_sdiff Set.inter_subset_left ((clean_meas a m).inter (stage_meas m 3)).nullMeasurableSet
      (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) (measure_ne_top _ _)]
    rfl
  rw [hd]
  change _ ≤ (1 - p^2) * pr (clean a m)
  nlinarith only [hbr]

/- ### Iteration across the local-time window -/

lemma shell (a : ℕ) (ha : 1 ≤ a) :
    pr (clean a (2*a)) ≤ Real.exp (-(1 / 512000000 : ℝ)) := by
  let j := (2*a).sqrt + 1
  let p : ℝ := 1 / (8000 * (j : ℝ))
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsq : 2*a ≤ j ^ 2 := (Nat.lt_succ_sqrt' (2*a)).le
  have hsq' : j ^ 2 ≤ 8*a := by
    have hs : 1 ≤ (2*a).sqrt := Nat.sqrt_pos.mpr (by omega)
    have hb : j ≤ 2 * (2*a).sqrt := by dsimp [j]; omega
    calc j ^ 2 ≤ (2 * (2*a).sqrt)^2 := Nat.pow_le_pow_left hb 2
      _ = 4 * (2*a).sqrt ^ 2 := by ring
      _ ≤ 4 * (2*a) := Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)
      _ = 8*a := by ring
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpa : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    linarith
  have hp2 : 0 ≤ 1 - p^2 := by nlinarith
  have hb (r : ℕ) (hr : r ≤ a) : pr (clean a (a+r)) ≤ (1-p^2)^r := by
    induction r with
    | zero => rw [pow_zero]; exact pr_le_one _
    | succ r ih =>
      rw [pow_succ']
      have hc := clean_contract a (a+r) j (by omega) (by omega) (by omega) hj
      exact hc.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hp2)
  have hpa' : (1 / 512000000 : ℝ) ≤ p^2 * (a : ℝ) := by
    have hsqR : (j : ℝ)^2 ≤ 8 * (a : ℝ) := by exact_mod_cast hsq'
    dsimp [p]
    rw [div_pow, one_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hsqR]
  calc pr (clean a (2*a)) ≤ (1-p^2)^a := by simpa [two_mul] using hb a le_rfl
    _ ≤ (Real.exp (-(p^2)))^a := by
      gcongr
      linarith [Real.add_one_le_exp (-(p^2))]
    _ = Real.exp (-(p^2 * (a : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end OMA.E1165Escape

open OMA.E1165Escape in
theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_R1_H1_R1.H1 := by
  let c : ℝ := 1 - Real.exp (-(1 / 512000000 : ℝ))
  refine ⟨c, fun a => 2 * max a 1, by
    dsimp [c]; have := Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 512000000 : ℝ) < 0)
    linarith, fun a => by
      change a ≤ 2 * max a 1
      have := le_max_left a 1
      omega, ?_⟩
  intro a
  let A := max a 1
  let W : Set Path := {w | ∃ m ∈ Finset.Icc a (2*A), ∃ n,
    peak w n = m ∧ (3 : ℕ∞) ≤ (favouriteSites coord n w).encard}
  change ENNReal.ofReal c ≤ law W
  have hA : 1 ≤ A := le_max_right _ _
  have hs : (clean A (2*A))ᶜ ⊆ W := by
    classical
    intro w hw
    change ¬ (∀ l, A ≤ l → l < 2*A → w ∉ stage l 3) at hw
    push Not at hw
    obtain ⟨m,hm,hm',n,hn,ht⟩ := hw
    refine ⟨m, Finset.mem_Icc.mpr ⟨(le_max_left a 1).trans hm, hm'.le⟩, n, hn, ?_⟩
    rwa [← level_favourite hn]
  have hc : c ≤ pr ((clean A (2*A))ᶜ) := by
    have hf := shell A hA
    rw [pr, prob_compl_eq_one_sub (clean_meas A (2*A)),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact sub_le_sub_left hf 1
  have h := ENNReal.ofReal_le_ofReal (hc.trans (pr_mono hs))
  rwa [pr, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
