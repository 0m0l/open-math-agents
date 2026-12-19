import OMAReductions.R_Erdos1165_erdos_1165_R1_H1_R1
import Mathlib

-- Step Erdos1165.erdos_1165.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1165.erdos_1165.R1.H1.R1
-- Credit: @illya-naumov
-- Finite path counting, cylinder measures, and return probability upper bounds
-- (walks, pos, restr, Z, N, E, first, last, map_restr, measure_cyl, card_split,
-- Z_even_ge, central_ge, partial_ge, r_anti, r_mul_le, low_visits_le, no_return_dyadic)
-- are adapted from proofs/Erdos1165.erdos_1165.R1.H2.R1.H1.lean (authored by LordMike, Apache 2.0).

/-!
Asymptotic mixing of 3-way favourite-site tie avoidance across separated local-time
windows for the 2D simple random walk, proved via elementary return-probability
bounds, dyadic block lower bounds on peak local time, and strong Markov cylinder shifting.
-/

namespace OMA.Mixing

open MeasureTheory Filter Finset
open scoped ENNReal Topology

abbrev Path := ℕ → ℤ × ℤ

noncomputable def μ : Measure Path :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)

def coord : ℕ → Path → ℤ × ℤ := fun k s => s k

def shift (t : ℕ) (w : Path) : Path := fun i => w (t + i)

def peak (n : ℕ) (w : Path) : ℕ :=
  (Finset.range (n + 1)).sup fun i => Erdos1165.localTime coord n w (Erdos1165.position coord i w)

def hit (m k : ℕ) : Set Path :=
  {w | ∃ n, peak n w = m ∧ (k : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard}

def miss (a b : ℕ) : Set Path :=
  {w | ¬ ∃ m ∈ Finset.Icc a b, w ∈ hit m 3}

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def walks (L : ℕ) : Finset (Fin L → ℤ × ℤ) := Fintype.piFinset fun _ => stepsF

def pos {L : ℕ} (w : Fin L → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < k), w i

def restr (L : ℕ) (s : Path) : Fin L → ℤ × ℤ := fun i => s i

def Z (L : ℕ) : ℕ := ((walks L).filter fun w => pos w L = 0).card

def N (t : ℕ) : ℕ :=
  ((walks t).filter fun w : Fin t → ℤ × ℤ => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos w k ≠ (0 : ℤ × ℤ)).card

def E (L j : ℕ) : Finset (Fin L → ℤ × ℤ) :=
  (walks L).filter fun w : Fin L → ℤ × ℤ =>
    pos w j = 0 ∧ ∀ k ∈ Finset.Ioc j L, pos w k ≠ (0 : ℤ × ℤ)

def first (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) : Fin j → ℤ × ℤ := fun i => w (Fin.castAdd t i)

def last (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) : Fin t → ℤ × ℤ := fun i => w (Fin.natAdd j i)

/- Measure of cylinder events and shift independence -/

private theorem steps_eq : Erdos1165.steps = (stepsF : Set (ℤ × ℤ)) := by
  ext x
  simp [Erdos1165.steps, stepsF]

private theorem isProb_step :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) Erdos1165.steps) := by
  have h4 : Measure.count Erdos1165.steps = 4 := by
    rw [steps_eq, Measure.count_apply_finset]
    rfl
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [h4]; norm_num)
    (by rw [h4]; exact ENNReal.ofNat_ne_top)

private lemma isProb_μ : IsProbabilityMeasure μ := by
  have := isProb_step
  unfold μ
  infer_instance

private theorem cond_singleton (x : ℤ × ℤ) :
    ProbabilityTheory.cond Measure.count Erdos1165.steps {x} =
      if x ∈ stepsF then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete Measure.count, steps_eq,
    Measure.count_apply_finset]
  have h4 : stepsF.card = 4 := rfl
  rw [h4]
  split_ifs with hx
  · have : (stepsF : Set (ℤ × ℤ)) ∩ {x} = {x} := Set.inter_eq_right.mpr (by simpa using hx)
    rw [this, Measure.count_singleton]
    simp
  · have : (stepsF : Set (ℤ × ℤ)) ∩ {x} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hy rfl
      exact hx hy
    rw [this]
    simp

private theorem map_restr_aux2 (L : ℕ) (w : Fin L → ℤ × ℤ) :
    restr L ⁻¹' {w} =
      Set.pi ((Finset.range L : Finset ℕ) : Set ℕ)
        (fun k => {if h : k < L then w ⟨k, h⟩ else 0}) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro rfl k hk
    simp [restr, hk]
  · intro h
    funext i
    have := h i i.isLt
    simpa [restr, i.isLt] using this

private theorem map_restr (L : ℕ) :
    μ.map (restr L) =
      (4 ^ L : ℝ≥0∞)⁻¹ • Measure.count.restrict (walks L : Set (Fin L → ℤ × ℤ)) := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have := isProb_step
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton w), map_restr_aux2, μ,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton w), smul_eq_mul]
  rw [← Fin.prod_univ_eq_prod_range (fun k => ProbabilityTheory.cond Measure.count Erdos1165.steps
    {if h : k < L then w ⟨k, h⟩ else 0}) L]
  have hterm : ∀ i : Fin L, ProbabilityTheory.cond Measure.count Erdos1165.steps
      {if h : (i : ℕ) < L then w ⟨i, h⟩ else 0} = if w i ∈ stepsF then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro i
    rw [dif_pos i.isLt, cond_singleton]
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  by_cases hw : w ∈ walks L
  · have hall : ∀ i : Fin L, w i ∈ stepsF := Fintype.mem_piFinset.mp hw
    rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.inv_pow]
    have : ({w} : Set (Fin L → ℤ × ℤ)) ∩ (walks L : Set _) = {w} :=
      Set.inter_eq_left.mpr (by simpa using hw)
    rw [this, Measure.count_singleton, mul_one]
  · have hex : ∃ i : Fin L, w i ∉ stepsF := by
      by_contra hc
      push Not at hc
      exact hw (Fintype.mem_piFinset.mpr hc)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    have : ({w} : Set (Fin L → ℤ × ℤ)) ∩ (walks L : Set _) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hw
    rw [this]
    simp

private theorem measure_cyl (L : ℕ) (P : (Fin L → ℤ × ℤ) → Prop) [DecidablePred P] :
    μ {s | P (restr L s)} = (((walks L).filter P).card : ℝ≥0∞) / 4 ^ L := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hset : {s | P (restr L s)} = restr L ⁻¹' {w | P w} := rfl
  rw [hset, ← Measure.map_apply hmeas MeasurableSet.of_discrete, map_restr, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul]
  have : {w | P w} ∩ (walks L : Set (Fin L → ℤ × ℤ)) = (((walks L).filter P : Finset _) : Set _) := by
    ext w
    simp [and_comm]
  rw [this, Measure.count_apply_finset, div_eq_mul_inv, mul_comm]

private theorem measure_not_walks (L : ℕ) : μ {s | restr L s ∉ walks L} = 0 := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hset : {s | restr L s ∉ walks L} = restr L ⁻¹' (walks L : Set (Fin L → ℤ × ℤ))ᶜ := rfl
  rw [hset, ← Measure.map_apply hmeas MeasurableSet.of_discrete, map_restr, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self, measure_empty,
    smul_eq_mul, mul_zero]

private theorem measurable_restr (L : ℕ) : Measurable (restr L) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.1

private theorem measurable_shift (t : ℕ) : Measurable (shift t) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (t + i)

private theorem measurableSet_cyl (L : ℕ) (P : (Fin L → ℤ × ℤ) → Prop) :
    MeasurableSet {s | P (restr L s)} :=
  (measurable_restr L) MeasurableSet.of_discrete

private theorem measure_restr_eq_inter_shift (t : ℕ) (v : Fin t → ℤ × ℤ)
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | restr t w = v} ∩ shift t ⁻¹' B) = μ {w | restr t w = v} * μ B := by
  have := isProb_step
  have := isProb_μ
  let ν : Measure Path := μ.restrict {w | restr t w = v}
  have hdisj : ∀ (s : Finset ℕ), Disjoint (Finset.range t) (s.image (t + ·)) := by
    intro s
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_image] at hk2
    obtain ⟨j, _, rfl⟩ := hk2
    omega
  have hbox : ∀ (s : Finset ℕ) (u : ℕ → Set (ℤ × ℤ)),
      (∀ i, MeasurableSet (u i)) →
      ν (shift t ⁻¹' (Set.pi s u)) = μ {w | restr t w = v} * ∏ i ∈ s,
        ProbabilityTheory.cond Measure.count Erdos1165.steps (u i) := by
    intro s u hu
    have hpre : {w | restr t w = v} ∩ shift t ⁻¹' (Set.pi s u) =
        Set.pi ((Finset.range t ∪ s.image (t + ·) : Finset ℕ) : Set ℕ)
          (fun k => if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.coe_union,
        Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_image, shift]
      constructor
      · rintro ⟨hv, hw⟩ k (hk | ⟨j, hj, rfl⟩)
        · rw [if_pos hk, dif_pos hk]
          rw [Set.mem_ofPred_eq] at hv
          simp [← hv, restr]
        · rw [if_neg (by omega), Nat.add_sub_cancel_left]
          exact hw j hj
      · intro h
        refine ⟨?_, ?_⟩
        · funext i
          have := h i (Or.inl i.isLt)
          rw [if_pos i.isLt, dif_pos i.isLt] at this
          simpa [restr] using this
        · intro j hj
          have := h (t + j) (Or.inr ⟨j, hj, rfl⟩)
          rw [if_neg (by omega), Nat.add_sub_cancel_left] at this
          exact this
    rw [Measure.restrict_apply (measurable_shift t (MeasurableSet.pi s.countable_toSet fun _ _ => hu _)),
      Set.inter_comm, hpre, μ, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    rw [Finset.prod_union (hdisj s)]
    have h1 : ∏ k ∈ Finset.range t, ProbabilityTheory.cond Measure.count Erdos1165.steps
        (if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) =
        μ {w | restr t w = v} := by
      have hsetv : {w | restr t w = v} = restr t ⁻¹' {v} := rfl
      rw [hsetv, map_restr_aux2, μ, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos hk]
    have h2 : ∏ k ∈ s.image (t + ·), ProbabilityTheory.cond Measure.count Erdos1165.steps
        (if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) =
        ∏ i ∈ s, ProbabilityTheory.cond Measure.count Erdos1165.steps (u i) := by
      rw [Finset.prod_image (fun a _ b _ h => by omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [h1, h2]
    rfl
  have hmap : (ν.map (shift t)) = μ {w | restr t w = v} • μ := by
    by_cases hc : μ {w | restr t w = v} = 0
    · rw [hc, zero_smul]
      ext E hE
      rw [Measure.map_apply (measurable_shift t) hE]
      have : ν (shift t ⁻¹' E) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      have huniv : ν Set.univ = 0 := by
        simp [ν, Measure.restrict_apply, hc]
      exact le_antisymm (this.trans_eq huniv) bot_le
    · have hne_top : μ {w | restr t w = v} ≠ ∞ := measure_ne_top μ _
      let c := μ {w | restr t w = v}
      have hinv : (c⁻¹ • (ν.map (shift t))) = μ := by
        unfold μ
        apply Measure.eq_infinitePi
        intro s u hu
        rw [Measure.smul_apply, Measure.map_apply (measurable_shift t)
          (MeasurableSet.pi s.countable_toSet fun _ _ => hu _), smul_eq_mul, hbox s u hu]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc hne_top, one_mul]
      calc ν.map (shift t)
          = c • (c⁻¹ • (ν.map (shift t))) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hc hne_top, one_smul]
        _ = c • μ := by rw [hinv]
  have heq : μ ({w | restr t w = v} ∩ shift t ⁻¹' B) = (ν.map (shift t)) B := by
    rw [Measure.map_apply (measurable_shift t) hB, Measure.restrict_apply (measurable_shift t hB),
      Set.inter_comm]
  rw [heq, hmap, Measure.smul_apply, smul_eq_mul]

private theorem measure_cyl_inter_shift (t : ℕ) (P : (Fin t → ℤ × ℤ) → Prop)
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | P (restr t w)} ∩ shift t ⁻¹' B) = μ {w | P (restr t w)} * μ B := by
  classical
  let F : Finset (Fin t → ℤ × ℤ) := (walks t).filter P
  have hzero1 : μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) = 0 := by
    refine measure_mono_null ?_ (measure_not_walks t)
    intro w hw
    exact hw.1.2
  have hzero2 : μ {w | P (restr t w) ∧ restr t w ∉ walks t} = 0 :=
    measure_mono_null (fun w hw => hw.2) (measure_not_walks t)
  have hunion1 : {w | P (restr t w)} ∩ shift t ⁻¹' B =
      ({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
        (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      F, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hb⟩
      by_cases hw : restr t w ∈ walks t
      · exact Or.inr ⟨restr t w, ⟨hw, hp⟩, rfl, hb⟩
      · exact Or.inl ⟨⟨hp, hw⟩, hb⟩
    · rintro (⟨⟨hp, _⟩, hb⟩ | ⟨v, ⟨_, hp⟩, rfl, hb⟩) <;> exact ⟨hp, hb⟩
  have hunion2 : {w | P (restr t w)} =
      {w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, F, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hw : restr t w ∈ walks t
      · exact Or.inr ⟨restr t w, ⟨hw, hp⟩, rfl⟩
      · exact Or.inl ⟨hp, hw⟩
    · rintro (⟨hp, _⟩ | ⟨v, ⟨_, hp⟩, rfl⟩) <;> exact hp
  have hd1 : (↑F : Set (Fin t → ℤ × ℤ)).PairwiseDisjoint
      (fun v => {w | restr t w = v} ∩ shift t ⁻¹' B) := by
    intro v1 _ v2 _ hne
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    exact hne (hw1.1.symm.trans hw2.1)
  have hd2 : (↑F : Set (Fin t → ℤ × ℤ)).PairwiseDisjoint (fun v => {w | restr t w = v}) := by
    intro v1 _ v2 _ hne
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    exact hne (hw1.symm.trans hw2)
  have hm1 : μ ({w | P (restr t w)} ∩ shift t ⁻¹' B) =
      ∑ v ∈ F, μ ({w | restr t w = v} ∩ shift t ⁻¹' B) := by
    rw [hunion1]
    have hle : μ (({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
        (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B))) ≤
        μ (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) :=
      (measure_union_le _ _).trans (by rw [hzero1, zero_add])
    have hge : μ (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) ≤
        μ (({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
          (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B))) :=
      measure_mono Set.subset_union_right
    rw [le_antisymm hle hge,
      measure_biUnion_finset hd1 (fun v _ => (measurableSet_cyl t (· = v)).inter (measurable_shift t hB))]
  have hm2 : μ {w | P (restr t w)} = ∑ v ∈ F, μ {w | restr t w = v} := by
    rw [hunion2]
    have hle : μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v})) ≤
        μ (⋃ v ∈ F, {w | restr t w = v}) :=
      (measure_union_le _ _).trans (by rw [hzero2, zero_add])
    have hge : μ (⋃ v ∈ F, {w | restr t w = v}) ≤
        μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v})) :=
      measure_mono Set.subset_union_right
    rw [le_antisymm hle hge,
      measure_biUnion_finset hd2 (fun v _ => measurableSet_cyl t (· = v))]
  rw [hm1, hm2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => measure_restr_eq_inter_shift t v hB

private theorem measure_shift_preimage (t : ℕ) {B : Set Path} (hB : MeasurableSet B) :
    μ (shift t ⁻¹' B) = μ B := by
  have := isProb_μ
  have h := measure_cyl_inter_shift t (fun _ => True) hB
  simp only [Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at h
  exact h

/- Finite path combinatorics and exact return probabilities -/

private theorem card_walks (L : ℕ) : (walks L).card = 4 ^ L := by
  rw [walks, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

private theorem card_split (j t : ℕ) (P : (Fin j → ℤ × ℤ) → Prop) (Q : (Fin t → ℤ × ℤ) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((walks (j + t)).filter fun w => P (first j t w) ∧ Q (last j t w)).card =
      ((walks j).filter P).card * ((walks t).filter Q).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij' (fun p => Fin.append p.1 p.2) (fun w => (first j t w, last j t w))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have hf : first j t (Fin.append p.1 p.2) = p.1 := by funext i; simp [first]
    have hl : last j t (Fin.append p.1 p.2) = p.2 := by funext i; simp [last]
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hf, hl]
    refine ⟨?_, h2, h4⟩
    rw [walks, Fintype.mem_piFinset] at h1 h3 ⊢
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using h1 a
    · simpa using h3 b
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq]
    rw [walks, Fintype.mem_piFinset] at h1
    refine ⟨⟨?_, h2⟩, ?_, h3⟩
    · rw [walks, Fintype.mem_piFinset]; intro i; exact h1 _
    · rw [walks, Fintype.mem_piFinset]; intro i; exact h1 _
  · intro p _
    exact Prod.ext (funext fun i => by simp [first]) (funext fun i => by simp [last])
  · intro w _
    exact Fin.append_castAdd_natAdd

private theorem pos_first (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) (k : ℕ) (hk : k ≤ j) :
    pos w k = pos (first j t w) k := by
  unfold pos first
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have h0 : ∑ i : Fin t, (if ((Fin.natAdd j i : Fin (j + t)) : ℕ) < k then w (Fin.natAdd j i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    simp only [Fin.val_natAdd]
    omega
  rw [h0, add_zero]
  rfl

private theorem pos_last (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) (k : ℕ) :
    pos w (j + k) = pos (first j t w) j + pos (last j t w) k := by
  unfold pos first last
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos, if_pos i.isLt]
    simp only [Fin.val_castAdd]
    omega
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd]
    by_cases h : (i : ℕ) < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

private theorem pos_restr (L k : ℕ) (hk : k ≤ L) (s : Path) :
    Erdos1165.position coord k s = pos (restr L s) k := by
  unfold Erdos1165.position pos restr coord
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then s i else 0) L,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

private theorem card_E (L j : ℕ) (hj : j ≤ L) : (E L j).card = Z j * N (L - j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  have hE : E (j + t) j = (walks (j + t)).filter fun w : Fin (j + t) → ℤ × ℤ =>
      pos (first j t w) j = 0 ∧
        ∀ k ∈ Finset.Icc (1 : ℕ) t, pos (last j t w) k ≠ (0 : ℤ × ℤ) := by
    unfold E
    refine Finset.filter_congr fun w _ => ?_
    rw [pos_first j t w j le_rfl]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun k hk => ?_⟩
      have hk' := Finset.mem_Icc.mp hk
      have := h (j + k) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rwa [pos_last, h0, zero_add] at this
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun k hk => ?_⟩
      have hk' := Finset.mem_Ioc.mp hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk'.1
      have := h (k' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show j + k' + 1 = j + (k' + 1) by omega, pos_last, h0, zero_add]
      exact this
  rw [hE, card_split j t (fun u => pos u j = 0)
    (fun v => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos v k ≠ (0 : ℤ × ℤ))]
  rfl

private theorem E_disj (L : ℕ) : ((Finset.range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (E L) := by
  have key : ∀ j j', j < j' → j' ≤ L → Disjoint (E L j) (E L j') := by
    intro j j' hjj' hj'
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [E, Finset.mem_filter] at hw hw'
    exact hw.2.2 j' (Finset.mem_Ioc.mpr ⟨hjj', hj'⟩) hw'.2.1
  intro j hj j' hj' hne
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key j j' h (by omega)
  · exact (key j' j h (by omega)).symm

private theorem sum_ZN_eq (L : ℕ) : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) = 4 ^ L := by
  have h1 : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) =
      ∑ j ∈ Finset.range (L + 1), (E L j).card := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [card_E L j (by simpa [Nat.lt_succ_iff] using hj)]
  rw [h1, ← Finset.card_biUnion (E_disj L), ← card_walks L]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_range, E, Finset.mem_filter]
  constructor
  · rintro ⟨j, _, hw, _, _⟩
    exact hw
  · intro hw
    let S := (Finset.range (L + 1)).filter (fun k => pos w k = 0)
    have h0 : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ L), by simp [pos]⟩
    let j := S.max' ⟨0, h0⟩
    have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj_mem
    refine ⟨j, hj_mem.1, hw, hj_mem.2, fun k hk hpk => ?_⟩
    have hk' := Finset.mem_Ioc.mp hk
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpk⟩
    have hle : k ≤ j := Finset.le_max' S k hkS
    omega

private theorem sum_ZN_le (L : ℕ) : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) ≤ 4 ^ L :=
  (sum_ZN_eq L).le

private theorem N_succ_le (t : ℕ) : N (t + 1) ≤ 4 * N t := by
  have h := card_split t 1 (fun u => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos u k ≠ (0 : ℤ × ℤ))
    (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), card_walks] at h
  have h4 : N t * 4 ^ 1 = 4 * N t := by ring
  rw [← h4]
  refine le_trans ?_ (le_of_eq h)
  unfold N
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, fun k hk => ?_, trivial⟩
  have hk' := Finset.mem_Icc.mp hk
  rw [← pos_first t 1 w k hk'.2]
  exact hw.2 k (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩)

private theorem r_anti : Antitone fun m : ℕ => (N m : ℝ) / 4 ^ m := by
  refine antitone_nat_of_succ_le fun m => ?_
  have h : (N (m + 1) : ℝ) ≤ 4 * N m := by exact_mod_cast N_succ_le m
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) m]

private def decouplePhi (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) : Fin L → ℤ × ℤ :=
  fun i => if i ∈ p.1 then (if i ∈ p.2 then (1, 0) else (0, 1))
    else (if i ∈ p.2 then (0, -1) else (-1, 0))

private def decouplePsi (L : ℕ) (w : Fin L → ℤ × ℤ) : Finset (Fin L) × Finset (Fin L) :=
  (Finset.univ.filter fun i => (w i).1 + (w i).2 = 1,
   Finset.univ.filter fun i => (w i).1 - (w i).2 = 1)

private theorem decouple_mem_walks (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    decouplePhi L p ∈ walks L := by
  rw [walks, Fintype.mem_piFinset]
  intro i
  unfold decouplePhi
  simp only [stepsF, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp

private theorem decouple_left_inv (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    decouplePsi L (decouplePhi L p) = p := by
  ext i <;>
    (simp only [decouplePsi, Finset.mem_filter, Finset.mem_univ, true_and];
      dsimp only [decouplePhi];
      by_cases h1 : i ∈ p.1 <;> by_cases h2 : i ∈ p.2 <;> simp [h1, h2])

private theorem decouple_right_inv (L : ℕ) {w : Fin L → ℤ × ℤ} (hw : w ∈ walks L) :
    decouplePhi L (decouplePsi L w) = w := by
  rw [walks, Fintype.mem_piFinset] at hw
  funext i
  have hi := hw i
  simp only [stepsF, Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [decouplePhi, decouplePsi, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hi with h | h | h | h <;> rw [h] <;> simp

private theorem decouple_pos_zero_iff (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    pos (decouplePhi L p) L = 0 ↔ 2 * p.1.card = L ∧ 2 * p.2.card = L := by
  have hp : pos (decouplePhi L p) L = ∑ i : Fin L, decouplePhi L p i := by
    unfold pos
    congr 1
    rw [Finset.filter_true_of_mem]
    intro i _
    exact i.2
  have sum_bool : ∀ (A : Finset (Fin L)),
      ∑ i : Fin L, (if i ∈ A then (1 : ℤ) else -1) = 2 * (A.card : ℤ) - L := by
    intro A
    have h1 : ∀ i : Fin L, (if i ∈ A then (1 : ℤ) else -1) = 2 * (if i ∈ A then (1 : ℤ) else 0) - 1 := by
      intro i; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have f1 : ∑ i : Fin L, (decouplePhi L p i).1 + ∑ i : Fin L, (decouplePhi L p i).2 =
      2 * (p.1.card : ℤ) - L := by
    rw [← sum_bool p.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold decouplePhi
    split_ifs <;> simp
  have f2 : ∑ i : Fin L, (decouplePhi L p i).1 - ∑ i : Fin L, (decouplePhi L p i).2 =
      2 * (p.2.card : ℤ) - L := by
    rw [← sum_bool p.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold decouplePhi
    split_ifs <;> simp
  rw [hp]
  constructor
  · intro h0
    have hfst : ∑ i : Fin L, (decouplePhi L p i).1 = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst h0
    have hsnd : ∑ i : Fin L, (decouplePhi L p i).2 = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd h0
    rw [hfst, hsnd] at f1 f2
    omega
  · rintro ⟨h1, h2⟩
    have h1z : (2 * (p.1.card : ℤ) - L) = 0 := by omega
    have h2z : (2 * (p.2.card : ℤ) - L) = 0 := by omega
    rw [h1z] at f1
    rw [h2z] at f2
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.fst_zero]; omega
    · simp only [Prod.snd_sum, Prod.snd_zero]; omega

private theorem Z_odd (n : ℕ) : Z (2 * n + 1) = 0 := by
  unfold Z
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpos
  have hw' := decouple_right_inv (2 * n + 1) hw
  rw [← hw', decouple_pos_zero_iff] at hpos
  omega

private theorem Z_even (n : ℕ) : Z (2 * n) = n.centralBinom ^ 2 := by
  let S : Finset (Finset (Fin (2 * n))) := (Finset.univ : Finset (Fin (2 * n))).powersetCard n
  have hSc : S.card = n.centralBinom := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.centralBinom_eq_two_mul_choose]
  have hc : (S ×ˢ S).card = n.centralBinom ^ 2 := by
    rw [Finset.card_product, hSc, sq]
  rw [← hc]
  unfold Z
  refine Finset.card_nbij' (decouplePsi (2 * n)) (decouplePhi (2 * n)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    have hw' := decouple_right_inv (2 * n) hw.1
    have hpos := hw.2
    rw [← hw', decouple_pos_zero_iff] at hpos
    simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨decouple_mem_walks (2 * n) p, ?_⟩
    rw [decouple_pos_zero_iff]
    omega
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    exact decouple_right_inv (2 * n) hw.1
  · intro p _
    exact decouple_left_inv (2 * n) p

private theorem central_ge (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) * 16 ^ (n + 1) ≤ (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by
      have e : (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) =
          4 * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      rw [e, hrec, pow_succ]
      nlinarith [ih, Nat.zero_le (n.centralBinom ^ 2)]
    exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos n)

private theorem central_le (n : ℕ) : (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hkey : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have e1 : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) =
          (2 * n + 3) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      rw [e1, hrec]
      have e2 : (2 * n + 3) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 =
          (4 * (2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2) := by ring
      rw [e2, pow_succ]
      have hpoly : 4 * (2 * n + 1) * (2 * n + 3) ≤ 16 * (n + 1) ^ 2 := by nlinarith
      calc (4 * (2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2)
          ≤ (16 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul hpoly ih
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    exact Nat.le_of_mul_le_mul_left hkey (by positivity)

private theorem Z_even_div_le (k : ℕ) : (Z (2 * k) : ℝ) / 4 ^ (2 * k) ≤ 1 / (2 * (k : ℝ) + 1) := by
  rw [Z_even]
  have h1 : ((2 * k + 1 : ℕ) : ℝ) * (k.centralBinom : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by
    exact_mod_cast central_le k
  have h4 : (4 : ℝ) ^ (2 * k) = 16 ^ k := by rw [pow_mul]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h1 ⊢
  linarith

private theorem partial_ge_aux1 (n : ℕ) :
    (1 : ℝ) / (4 * ((n : ℝ) + 1)) ≤ (Z (2 * (n + 1)) : ℝ) / 4 ^ (2 * (n + 1)) := by
  have h1 : (16 : ℝ) ^ (n + 1) ≤ 4 * ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) ^ 2 := by
    exact_mod_cast central_ge (n + 1) (by omega)
  have h2 : ((n + 1).centralBinom : ℝ) ^ 2 ≤ (Z (2 * (n + 1)) : ℝ) := by
    exact_mod_cast (by rw [Z_even] : (n + 1).centralBinom ^ 2 ≤ Z (2 * (n + 1)))
  have h4 : (4 : ℝ) ^ (2 * (n + 1)) = 16 ^ (n + 1) := by
    rw [pow_mul]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h1
  have h5 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by positivity
  calc (1 : ℝ) * 16 ^ (n + 1) ≤ 4 * ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) ^ 2 := by linarith
    _ ≤ 4 * ((n : ℝ) + 1) * (Z (2 * (n + 1)) : ℝ) := mul_le_mul_of_nonneg_left h2 h5
    _ = (Z (2 * (n + 1)) : ℝ) * (4 * ((n : ℝ) + 1)) := by ring

private theorem partial_ge (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 : ℝ) / (4 * ((n : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 * m + 1), (Z j : ℝ) / 4 ^ j := by
  calc ∑ n ∈ Finset.range m, (1 : ℝ) / (4 * ((n : ℝ) + 1))
      ≤ ∑ n ∈ Finset.range m, (Z (2 * (n + 1)) : ℝ) / 4 ^ (2 * (n + 1)) :=
        Finset.sum_le_sum fun n _ => partial_ge_aux1 n
    _ = ∑ j ∈ (Finset.range m).image (fun n : ℕ => 2 * (n + 1)), (Z j : ℝ) / 4 ^ j := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simp only at h
        omega
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), (Z j : ℝ) / 4 ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
          obtain ⟨n, hn, rfl⟩ := hj
          omega
        · intro j _ _
          positivity

private theorem r_mul_le (L : ℕ) :
    (N L : ℝ) / 4 ^ L * ∑ j ∈ Finset.range (L + 1), (Z j : ℝ) / 4 ^ j ≤ 1 := by
  have key : ∀ j ∈ Finset.range (L + 1),
      (N L : ℝ) / 4 ^ L * ((Z j : ℝ) / 4 ^ j) ≤ ((Z j * N (L - j) : ℕ) : ℝ) / 4 ^ L := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := r_anti (Nat.sub_le L j)
    have h2 : (0 : ℝ) ≤ (Z j : ℝ) / 4 ^ j := by positivity
    have h3 : (4 : ℝ) ^ L = 4 ^ (L - j) * 4 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjL]
    calc (N L : ℝ) / 4 ^ L * ((Z j : ℝ) / 4 ^ j)
        ≤ (N (L - j) : ℝ) / 4 ^ (L - j) * ((Z j : ℝ) / 4 ^ j) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ((Z j * N (L - j) : ℕ) : ℝ) / 4 ^ L := by
          rw [h3, Nat.cast_mul]
          field_simp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h5 : (((∑ j ∈ Finset.range (L + 1), Z j * N (L - j) : ℕ)) : ℝ) ≤ 4 ^ L := by
    exact_mod_cast sum_ZN_le L
  exact (div_le_one (by positivity)).mpr h5

private theorem no_return_dyadic (a : ℕ) :
    ((N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a)) * (a : ℝ) ≤ 8 := by
  let n : ℕ := 2 ^ a
  let R := (N (2 * n) : ℝ) / 4 ^ (2 * n)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have log_le := log_add_one_le_harmonic n
  have hlog : (a : ℝ) * Real.log 2 ≤ (harmonic n : ℝ) := by
    rw [← Real.log_pow]
    apply le_trans _ log_le
    apply Real.log_le_log (by positivity)
    simp [n]
  have harm : (harmonic n : ℝ) / 4 = ∑ k ∈ Finset.range n, (1 : ℝ) / (4 * ((k : ℝ) + 1)) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add_one,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    field_simp
  have HG : (a : ℝ) / 8 ≤ ∑ j ∈ Finset.range (2 * n + 1), (Z j : ℝ) / 4 ^ j := by
    apply le_trans _ (partial_ge n)
    rw [← harm]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg a)
    linarith
  have hb := mul_le_mul_of_nonneg_left HG hR
  have hc : R * (∑ j ∈ Finset.range (2 * n + 1), (Z j : ℝ) / 4 ^ j) ≤ 1 := r_mul_le _
  change R * a ≤ 8
  linarith

private theorem harmonic_two_pow_le (m : ℕ) : (harmonic (2 ^ m) : ℝ) ≤ m + 1 := by
  induction m with
  | zero => norm_num [harmonic]
  | succ m ih =>
    have hsplit : harmonic (2 ^ (m + 1)) = harmonic (2 ^ m) +
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / (k + 1) := by
      simp only [harmonic]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [one_div]
    have hcast : (harmonic (2 ^ (m + 1)) : ℝ) = (harmonic (2 ^ m) : ℝ) +
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [hsplit]
      push_cast
      rfl
    have hterm : ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      have hle : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / (2 ^ m : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkm : (2 ^ m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ^ m ≤ k + 1)
        exact one_div_le_one_div_of_le (by positivity) hkm
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
        rw [pow_succ]; omega, nsmul_eq_mul, mul_one_div]
      push_cast
      rw [div_self (by positivity)]
    rw [hcast]
    push_cast
    linarith

private theorem sum_Z_tail_le (s : ℕ) :
    ∑ j ∈ Finset.Ioc s (2 * s), (Z j : ℝ) / 4 ^ j ≤ 1 / 2 := by
  have hsub : ∑ j ∈ Finset.Ioc s (2 * s), (Z j : ℝ) / 4 ^ j ≤
      ∑ k ∈ Finset.Ioc (s / 2) s, (Z (2 * k) : ℝ) / 4 ^ (2 * k) := by
    have himg : ∑ k ∈ Finset.Ioc (s / 2) s, (Z (2 * k) : ℝ) / 4 ^ (2 * k) =
        ∑ j ∈ (Finset.Ioc (s / 2) s).image (2 * ·), (Z j : ℝ) / 4 ^ j := by
      rw [Finset.sum_image]
      intro a _ b _ h; simp only at h; omega
    rw [himg]
    have hsplit : Finset.Ioc s (2 * s) =
        (Finset.Ioc s (2 * s)).filter Even ∪ (Finset.Ioc s (2 * s)).filter (fun j => ¬ Even j) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hodd : ∑ j ∈ (Finset.Ioc s (2 * s)).filter (fun j => ¬ Even j), (Z j : ℝ) / 4 ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hj.2
      rw [Z_odd, Nat.cast_zero, zero_div]
    rw [hodd, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ioc] at hj
    obtain ⟨k, rfl⟩ := hj.2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by ring⟩
  refine hsub.trans ?_
  have hle : ∀ k ∈ Finset.Ioc (s / 2) s,
      (Z (2 * k) : ℝ) / 4 ^ (2 * k) ≤ 1 / ((s : ℝ) + 2) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    refine (Z_even_div_le k).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (by omega : s + 2 ≤ 2 * k + 1)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : (s - s / 2) * 2 ≤ 1 * (s + 2) := by omega
  exact_mod_cast hnum

private theorem N_dyadic_lower (K : ℕ) :
    1 / (2 * ((K : ℝ) + 2)) ≤ (N (2 ^ K) : ℝ) / 4 ^ (2 ^ K) := by
  let s : ℕ := 2 ^ K
  have hs_pos : 0 < s := by positivity
  have hsum1 : ∑ j ∈ Finset.range (2 * s + 1),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) = 1 := by
    have key : ∀ j ∈ Finset.range (2 * s + 1),
        ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) =
          ((Z j * N (2 * s - j) : ℕ) : ℝ) / 4 ^ (2 * s) := by
      intro j hj
      have hjL : j ≤ 2 * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h4 : (4 : ℝ) ^ (2 * s) = 4 ^ j * 4 ^ (2 * s - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjL]
      rw [h4, Nat.cast_mul]
      field_simp
    rw [Finset.sum_congr rfl key, ← Finset.sum_div, ← Nat.cast_sum, sum_ZN_eq,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  have hsplit : Finset.range (2 * s + 1) = Finset.range (s + 1) ∪ Finset.Ioc s (2 * s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ioc s (2 * s)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hsum1
  have hleft : ∑ j ∈ Finset.range (s + 1),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) ≤
      ((N s : ℝ) / 4 ^ s) * ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjL : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hanti := r_anti (show s ≤ 2 * s - j by omega)
    rw [mul_comm ((N s : ℝ) / 4 ^ s)]
    exact mul_le_mul_of_nonneg_left hanti (by positivity)
  have hright : ∑ j ∈ Finset.Ioc s (2 * s),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) ≤ 1 / 2 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_Z_tail_le s)
    have hN1 : (N (2 * s - j) : ℝ) / 4 ^ (2 * s - j) ≤ 1 := by
      have : N (2 * s - j) ≤ 4 ^ (2 * s - j) := by
        rw [← card_walks]; exact Finset.card_filter_le _ _
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
    exact mul_le_of_le_one_right (by positivity) hN1
  have hZsum : ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j ≤ (K : ℝ) + 2 := by
    have hsub : ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j ≤
        ∑ k ∈ Finset.range (s + 1), (Z (2 * k) : ℝ) / 4 ^ (2 * k) := by
      have himg : ∑ k ∈ Finset.range (s + 1), (Z (2 * k) : ℝ) / 4 ^ (2 * k) =
          ∑ j ∈ (Finset.range (s + 1)).image (2 * ·), (Z j : ℝ) / 4 ^ j := by
        rw [Finset.sum_image]
        intro a _ b _ h; simp only at h; omega
      rw [himg]
      have hsp : Finset.range (s + 1) =
          (Finset.range (s + 1)).filter Even ∪ (Finset.range (s + 1)).filter (fun j => ¬ Even j) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      conv_lhs => rw [hsp]
      rw [Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have hodd : ∑ j ∈ (Finset.range (s + 1)).filter (fun j => ¬ Even j), (Z j : ℝ) / 4 ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hj.2
        rw [Z_odd, Nat.cast_zero, zero_div]
      rw [hodd, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨k, rfl⟩ := hj.2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by ring⟩
    refine hsub.trans ?_
    rw [Finset.sum_range_succ']
    have hZ0 : (Z (2 * 0) : ℝ) / 4 ^ (2 * 0) = 1 := by
      rw [show (2 * 0 : ℕ) = 0 from rfl, pow_zero, div_one, Nat.cast_eq_one,
        show (0 : ℕ) = 2 * 0 from rfl, Z_even]
      decide
    rw [hZ0]
    have htail : ∑ k ∈ Finset.range s, (Z (2 * (k + 1)) : ℝ) / 4 ^ (2 * (k + 1)) ≤
        (harmonic s : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add_one]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [inv_eq_one_div]
      refine (Z_even_div_le (k + 1)).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith
    have hhm : (harmonic s : ℝ) ≤ (K : ℝ) + 1 := harmonic_two_pow_le K
    linarith
  have hprod : 1 / 2 ≤ ((N s : ℝ) / 4 ^ s) * ((K : ℝ) + 2) := by
    have hNnn : (0 : ℝ) ≤ (N s : ℝ) / 4 ^ s := by positivity
    have h1 : 1 / 2 ≤ ((N s : ℝ) / 4 ^ s) * ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hZsum hNnn)
  rw [div_le_iff₀ (by positivity)]
  linarith

/- Dyadic local-time tail bound from R1.H2.R1.H1 -/

private def visits (x : ℕ → ℤ × ℤ) (j : ℕ) : ℕ := ((Finset.range j).filter (fun k => x k = 0)).card

private theorem visits_mono (x : ℕ → ℤ × ℤ) : Monotone (visits x) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem visits_lt {x : ℕ → ℤ × ℤ} {j k : ℕ} (h : j < k) (hx : x j = 0) :
    visits x j < visits x k := by
  have hs : visits x (j + 1) = visits x j + 1 := by
    simp [visits, Finset.range_add_one, Finset.filter_insert, hx]
  have := visits_mono x (show j + 1 ≤ k from h)
  omega

private theorem long_gap (x : ℕ → ℤ × ℤ) (h0 : x 0 = 0) {m t H : ℕ}
    (hH : m * t ≤ H) (hM : visits x (H + 1) ≤ m) :
    ∃ i ∈ Finset.range m, ∃ j ∈ Finset.range (H + 1), visits x j = i ∧ x j = 0 ∧
      ∀ k ∈ Finset.Icc 1 t, x (j + k) ≠ 0 := by
  by_contra! h
  have reach : ∀ i ≤ m, ∃ j ≤ i * t, x j = 0 ∧ i ≤ visits x j := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, by simp, h0, Nat.zero_le _⟩
    | succ i ih =>
      intro hi
      obtain ⟨j, hj, hz, hn⟩ := ih (by omega)
      have jH : j ≤ H := hj.trans ((Nat.mul_le_mul_right t (by omega : i ≤ m)).trans hH)
      have count := visits_lt (show j < H + 1 by omega) hz
      obtain ⟨k, hk, ret⟩ := h (visits x j) (Finset.mem_range.mpr (by omega)) j
        (Finset.mem_range.mpr (by omega)) rfl hz
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      exact ⟨j + k, by rw [Nat.succ_mul]; omega, ret,
        Nat.succ_le_of_lt (hn.trans_lt (visits_lt (by omega) hz))⟩
  obtain ⟨j, hj, hz, hn⟩ := reach m le_rfl
  have := visits_lt (show j < H + 1 by omega) hz
  omega

private def visitEvent (i j : ℕ) : Set Path :=
  {s | visits (fun k => Erdos1165.position coord k s) j = i ∧ Erdos1165.position coord j s = 0}

private def wordVisit (i j : ℕ) (w : Fin j → ℤ × ℤ) : Prop :=
  visits (pos w) j = i ∧ pos w j = 0

private theorem visit_prefix (i j : ℕ) (s : Path) :
    s ∈ visitEvent i j ↔ wordVisit i j (restr j s) := by
  have h : visits (fun k => Erdos1165.position coord k s) j = visits (pos (restr j s)) j := by
    unfold visits
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact congrArg (· = 0) (pos_restr j k (Nat.le_of_lt (Finset.mem_range.mp hk)) s) |>.to_iff
  change (_ = i ∧ _ = 0) ↔ (_ = i ∧ _ = 0)
  rw [h, pos_restr j j le_rfl]

private def gap (j t : ℕ) : Set Path :=
  {s | ∀ k ∈ Finset.Icc 1 t, Erdos1165.position coord (j + k) s ≠ Erdos1165.position coord j s}

private theorem visit_measurable (i j : ℕ) : MeasurableSet (visitEvent i j) := by
  have h : visitEvent i j = restr j ⁻¹' {w | wordVisit i j w} := Set.ext (visit_prefix i j)
  rw [h]
  exact (measurable_restr j) MeasurableSet.of_discrete

private theorem gap_joint (i j t : ℕ) :
    μ (visitEvent i j ∩ gap j t) = μ (visitEvent i j) * ENNReal.ofReal ((N t : ℝ) / 4 ^ t) := by
  classical
  let P := wordVisit i j
  let Q := fun (w : Fin t → ℤ × ℤ) => ∀ k ∈ Finset.Icc 1 t, pos w k ≠ 0
  have eq₁ : visitEvent i j = {s : Path | P (restr j s)} := Set.ext (visit_prefix i j)
  have eq₂ : visitEvent i j ∩ gap j t =
      {s : Path | (fun w => P (first j t w) ∧ Q (last j t w)) (restr (j + t) s)} := by
    ext s
    change (s ∈ visitEvent i j ∧ _) ↔ (_ ∧ _)
    rw [visit_prefix]
    apply and_congr Iff.rfl
    apply forall_congr'; intro k
    apply forall_congr'; intro hk
    have hk' := Finset.mem_Icc.mp hk
    change Erdos1165.position coord (j + k) s ≠ Erdos1165.position coord j s ↔ _
    rw [pos_restr (j + t) (j + k) (by omega), pos_restr (j + t) j (by omega),
      pos_last, pos_first j t _ j le_rfl]
    simp
  rw [eq₂, eq₁, measure_cyl (j + t) (fun w => P (first j t w) ∧ Q (last j t w)),
    measure_cyl j P, card_split j t P Q]
  change (↑(_ * N t) : ℝ≥0∞) / 4 ^ (j + t) = _ * _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), Nat.cast_mul, pow_add]
  norm_num only [ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (a := (4 : ℝ≥0∞) ^ j) (b := (4 : ℝ≥0∞) ^ t)
    (Or.inl (pow_ne_zero _ (by norm_num))) (Or.inr (pow_ne_zero _ (by norm_num)))]
  ac_rfl

private theorem one_visit (i H : ℕ) : ∑ j ∈ Finset.range (H + 1), μ (visitEvent i j) ≤ 1 := by
  classical
  have := isProb_μ
  have hd : (↑(Finset.range (H + 1)) : Set ℕ).PairwiseDisjoint (visitEvent i) := by
    intro j _ k _ hne
    apply Set.disjoint_left.mpr
    rintro s ⟨hj, hz⟩ ⟨hk, hw⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have := visits_lt (x := fun l => Erdos1165.position coord l s) h hz
      omega
    · have := visits_lt (x := fun l => Erdos1165.position coord l s) h hw
      omega
  rw [← measure_biUnion_finset hd (fun j _ => visit_measurable i j)]
  exact prob_le_one

private theorem low_visits_le (m t H : ℕ) (ht : m * t ≤ H) :
    μ {s | Erdos1165.localTime coord H s (0, 0) ≤ m} ≤
      m * ENNReal.ofReal ((N t : ℝ) / 4 ^ t) := by
  classical
  let q := ENNReal.ofReal ((N t : ℝ) / 4 ^ t)
  let U (i : ℕ) := ⋃ j ∈ Finset.range (H + 1), visitEvent i j ∩ gap j t
  have each (i : ℕ) : μ (U i) ≤ q := calc
    μ (U i) ≤ ∑ j ∈ Finset.range (H + 1), μ (visitEvent i j ∩ gap j t) :=
      measure_biUnion_finset_le _ _
    _ = (∑ j ∈ Finset.range (H + 1), μ (visitEvent i j)) * q := by
      simp only [gap_joint, Finset.sum_mul, q]
    _ ≤ 1 * q := by gcongr; exact one_visit i H
    _ = q := one_mul _
  have sub : {s | Erdos1165.localTime coord H s (0, 0) ≤ m} ⊆ ⋃ i ∈ Finset.range m, U i := by
    intro s hs
    let x := fun k => Erdos1165.position coord k s
    have h0 : x 0 = 0 := by simp [x, Erdos1165.position]
    obtain ⟨i, hi, j, hj, r, hz, hgap⟩ := long_gap x h0 ht hs
    refine Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, ⟨r, hz⟩, ?_⟩⟩
    intro k hk
    change x (j + k) ≠ x j
    rw [hz]
    exact hgap k hk
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ ∑ i ∈ Finset.range m, μ (U i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, q := Finset.sum_le_sum fun i _ => each i
    _ = _ := by simp [q]

private theorem localTime_dyadic_tail {m : ℕ} (hm : 2 ≤ m) :
    μ {s | Erdos1165.localTime coord (2 ^ (m ^ 3)) s (0, 0) ≤ m} ≤
      ENNReal.ofReal (32 / (m : ℝ) ^ 2) := by
  let a := m ^ 3 / 2
  have hcube : 2 * m + 2 ≤ m ^ 3 := by
    nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul_right (m ^ 2) hm]
  have ha : a + (m + 1) ≤ m ^ 3 := by dsimp [a]; omega
  have ht : m * (2 * 2 ^ a) ≤ 2 ^ (m ^ 3) := calc
    m * (2 * 2 ^ a) ≤ 2 ^ m * (2 * 2 ^ a) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le
    _ = 2 ^ (a + (m + 1)) := by rw [pow_add, pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ha
  have bound := low_visits_le m (2 * 2 ^ a) (2 ^ (m ^ 3)) ht
  refine bound.trans ?_
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  apply ENNReal.ofReal_le_ofReal
  have key := no_return_dyadic a
  let R := (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a)
  change R * (a : ℝ) ≤ 8 at key
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hfour : m ^ 3 ≤ 4 * a := by dsimp [a]; omega
  have hfour' : (m : ℝ) ^ 3 ≤ 4 * (a : ℝ) := by exact_mod_cast hfour
  change (m : ℝ) * R ≤ 32 / (m : ℝ) ^ 2
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [key, mul_le_mul_of_nonneg_left hfour' hr]

/- Cylinder properties, exact returns, and block independence -/

private theorem position_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) :
    Erdos1165.position coord k w₁ = Erdos1165.position coord k w₂ := by
  rw [pos_restr t k hk w₁, pos_restr t k hk w₂, h]

private theorem localTime_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) (x : ℤ × ℤ) :
    Erdos1165.localTime coord k w₁ x = Erdos1165.localTime coord k w₂ x := by
  unfold Erdos1165.localTime
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have hi' : i ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
  rw [position_congr h hi']

private theorem peak_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) : peak k w₁ = peak k w₂ := by
  unfold peak
  refine Finset.sup_congr rfl fun i hi => ?_
  have hi' : i ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
  rw [position_congr h hi', localTime_congr h hk]

private theorem favouriteSites_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) :
    Erdos1165.favouriteSites coord k w₁ = Erdos1165.favouriteSites coord k w₂ := by
  ext x
  simp only [Erdos1165.favouriteSites, Set.mem_ofPred_eq, localTime_congr h hk]

private def extPath {t : ℕ} (v : Fin t → ℤ × ℤ) : Path :=
  fun i => if h : i < t then v ⟨i, h⟩ else 0

private theorem restr_extPath {t : ℕ} (v : Fin t → ℤ × ℤ) : restr t (extPath v) = v := by
  funext i
  simp [restr, extPath, i.isLt]

private theorem measurableSet_of_restr_congr (t : ℕ) (Q : Path → Prop)
    (hQ : ∀ w₁ w₂, restr t w₁ = restr t w₂ → (Q w₁ ↔ Q w₂)) :
    MeasurableSet {w | Q w} := by
  have heq : {w | Q w} = {w | Q (extPath (restr t w))} := by
    ext w
    exact hQ w (extPath (restr t w)) (restr_extPath (restr t w)).symm
  rw [heq]
  exact measurableSet_cyl t (fun v => Q (extPath v))

private theorem measure_inter_shift_of_restr_congr (t : ℕ) (Q : Path → Prop)
    (hQ : ∀ w₁ w₂, restr t w₁ = restr t w₂ → (Q w₁ ↔ Q w₂))
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | Q w} ∩ shift t ⁻¹' B) = μ {w | Q w} * μ B := by
  have heq : {w | Q w} = {w | Q (extPath (restr t w))} := by
    ext w
    exact hQ w (extPath (restr t w)) (restr_extPath (restr t w)).symm
  rw [heq]
  exact measure_cyl_inter_shift t (fun v => Q (extPath v)) hB

private theorem restr_le_eq {t u : ℕ} (htu : t ≤ u) {w₁ w₂ : Path} (h : restr u w₁ = restr u w₂) :
    restr t w₁ = restr t w₂ := by
  funext i
  have hi : (i : ℕ) < u := lt_of_lt_of_le i.isLt htu
  have := congrFun h ⟨i.1, hi⟩
  simpa [restr] using this

private def exactReturn : ℕ → ℕ → Path → Prop
  | 0, t, _ => t = 0
  | m + 1, t, w => ∃ u < t, exactReturn m u w ∧
      Erdos1165.position coord t w = 0 ∧
      ∀ v ∈ Finset.Ioo u t, Erdos1165.position coord v w ≠ 0

private theorem exactReturn_pos_zero {m t : ℕ} {w : Path} (h : exactReturn m t w) :
    Erdos1165.position coord t w = 0 := by
  cases m with
  | zero =>
    subst h
    simp [Erdos1165.position]
  | succ m =>
    obtain ⟨_, _, _, h0, _⟩ := h
    exact h0

private theorem exactReturn_congr (m t : ℕ) (w₁ w₂ : Path) (h : restr t w₁ = restr t w₂) :
    exactReturn m t w₁ ↔ exactReturn m t w₂ := by
  induction m generalizing t with
  | zero => simp [exactReturn]
  | succ m ih =>
    constructor
    · rintro ⟨u, hut, hu, h0, hne⟩
      have hu' : restr u w₁ = restr u w₂ := restr_le_eq hut.le h
      refine ⟨u, hut, (ih u hu').mp hu, ?_, ?_⟩
      · rw [← position_congr h le_rfl]; exact h0
      · intro v hv
        rw [Finset.mem_Ioo] at hv
        rw [← position_congr h hv.2.le]
        exact hne v (Finset.mem_Ioo.mpr hv)
    · rintro ⟨u, hut, hu, h0, hne⟩
      have hu' : restr u w₁ = restr u w₂ := restr_le_eq hut.le h
      refine ⟨u, hut, (ih u hu').mpr hu, ?_, ?_⟩
      · rw [position_congr h le_rfl]; exact h0
      · intro v hv
        rw [Finset.mem_Ioo] at hv
        rw [position_congr h hv.2.le]
        exact hne v (Finset.mem_Ioo.mpr hv)

private theorem exactReturn_disj (m : ℕ) {t₁ t₂ : ℕ} {w : Path}
    (h1 : exactReturn m t₁ w) (h2 : exactReturn m t₂ w) : t₁ = t₂ := by
  induction m generalizing t₁ t₂ with
  | zero =>
    change t₁ = 0 at h1
    change t₂ = 0 at h2
    omega
  | succ m ih =>
    obtain ⟨u₁, hu₁, hm₁, hz₁, hne₁⟩ := h1
    obtain ⟨u₂, hu₂, hm₂, hz₂, hne₂⟩ := h2
    have hu : u₁ = u₂ := ih hm₁ hm₂
    subst hu
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hne₂ t₁ (Finset.mem_Ioo.mpr ⟨hu₁, hlt⟩) hz₁
    · exact hne₁ t₂ (Finset.mem_Ioo.mpr ⟨hu₂, hlt⟩) hz₂

private theorem localTime_mono {w : Path} {n m : ℕ} (hnm : n ≤ m) (x : ℤ × ℤ) :
    Erdos1165.localTime coord n w x ≤ Erdos1165.localTime coord m w x := by
  unfold Erdos1165.localTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hnm)))

private theorem localTime_zero (w : Path) : Erdos1165.localTime coord 0 w 0 = 1 := by
  unfold Erdos1165.localTime
  rw [show Finset.range (0 + 1) = {0} from rfl, Finset.filter_singleton,
    if_pos (Erdos1165.position_zero coord w), Finset.card_singleton]

private theorem localTime_succ_le {w : Path} (n : ℕ) (x : ℤ × ℤ) :
    Erdos1165.localTime coord (n + 1) w x ≤ Erdos1165.localTime coord n w x + 1 := by
  unfold Erdos1165.localTime
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro h
    omega
  · exact Nat.le_succ _

private theorem localTime_lt_of_lt_pos {w : Path} {u v : ℕ} (huv : u < v)
    (hv : Erdos1165.position coord v w = 0) :
    Erdos1165.localTime coord u w 0 < Erdos1165.localTime coord v w 0 := by
  unfold Erdos1165.localTime
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ huv.le)))]
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self v), hv⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, not_and]
  intro h
  omega

private theorem localTime_ge_exactReturn_aux (m H : ℕ) {w : Path}
    (h : m + 1 ≤ Erdos1165.localTime coord H w 0) :
    ∃ t ≤ H, exactReturn m t w ∧ Erdos1165.localTime coord t w 0 = m + 1 := by
  induction m generalizing H with
  | zero => exact ⟨0, Nat.zero_le H, rfl, localTime_zero w⟩
  | succ m ih =>
    let S := (Finset.range (H + 1)).filter fun t => m + 2 ≤ Erdos1165.localTime coord t w 0
    have hH : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self H), h⟩
    let t := S.min' ⟨H, hH⟩
    have ht_mem : t ∈ S := Finset.min'_mem S ⟨H, hH⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht_mem
    have ht_le_H : t ≤ H := Nat.lt_succ_iff.mp ht_mem.1
    have ht_ge : m + 2 ≤ Erdos1165.localTime coord t w 0 := ht_mem.2
    have h0_lt : Erdos1165.localTime coord 0 w 0 = 1 := localTime_zero w
    have ht_pos : 0 < t := by
      by_contra h0
      have htz : t = 0 := by omega
      rw [htz, h0_lt] at ht_ge
      omega
    have hpred_lt : Erdos1165.localTime coord (t - 1) w 0 < m + 2 := by
      by_contra hbad
      push Not at hbad
      have hmem : t - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hbad⟩
      have hmin := Finset.min'_le S (t - 1) hmem
      omega
    have hstep := localTime_succ_le (w := w) (t - 1) 0
    rw [Nat.sub_add_cancel ht_pos] at hstep
    have hpred_eq : Erdos1165.localTime coord (t - 1) w 0 = m + 1 := by omega
    have ht_eq : Erdos1165.localTime coord t w 0 = m + 2 := by omega
    have ht_pos_zero : Erdos1165.position coord t w = 0 := by
      by_contra hnz
      have heq : Erdos1165.localTime coord t w 0 = Erdos1165.localTime coord (t - 1) w 0 := by
        unfold Erdos1165.localTime
        conv_lhs => rw [show t + 1 = (t - 1 + 1) + 1 by omega, Finset.range_add_one,
          Finset.filter_insert]
        rw [if_neg (by rw [Nat.sub_add_cancel ht_pos]; exact hnz)]
      omega
    obtain ⟨u, hu_le, hu_ret, hu_eq⟩ := ih (t - 1) (le_of_eq hpred_eq.symm)
    refine ⟨t, ht_le_H, ⟨u, by omega, hu_ret, ht_pos_zero, fun v hv hvz => ?_⟩, ht_eq⟩
    rw [Finset.mem_Ioo] at hv
    have hlt := localTime_lt_of_lt_pos hv.1 hvz
    have hle := localTime_mono (w := w) (show v ≤ t - 1 by omega) 0
    omega

private theorem localTime_ge_exactReturn {m H : ℕ} {w : Path}
    (h : m + 1 ≤ Erdos1165.localTime coord H w 0) : ∃ t ≤ H, exactReturn m t w :=
  let ⟨t, ht, hret, _⟩ := localTime_ge_exactReturn_aux m H h
  ⟨t, ht, hret⟩

private theorem exactReturn_le_localTime {m t H : ℕ} {w : Path}
    (h : exactReturn m t w) (ht : t ≤ H) : m + 1 ≤ Erdos1165.localTime coord H w 0 := by
  have h1 : m + 1 ≤ Erdos1165.localTime coord t w 0 := by
    induction m generalizing t with
    | zero =>
      change t = 0 at h
      subst h
      rw [localTime_zero]
    | succ m ih =>
      obtain ⟨u, hut, hu, h0, _⟩ := h
      have hlt := localTime_lt_of_lt_pos hut h0
      have hih := ih hu
      omega
  exact h1.trans (localTime_mono ht 0)

private theorem position_shift (t k : ℕ) (w : Path) :
    Erdos1165.position coord (t + k) w =
      Erdos1165.position coord t w + Erdos1165.position coord k (shift t w) := by
  unfold Erdos1165.position shift coord
  rw [Finset.sum_range_add]

private theorem measure_avoid_zero (H : ℕ) :
    μ {w | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} =
      ENNReal.ofReal ((N H : ℝ) / 4 ^ H) := by
  classical
  have heq : {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} =
      {w : Path | (fun v : Fin H → ℤ × ℤ => ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0) (restr H w)} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun k hk => ?_
    rw [pos_restr H k (Finset.mem_Icc.mp hk).2 w]
  rw [heq, measure_cyl H (fun v => ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0)]
  have hcard : ((walks H).filter (fun v : Fin H → ℤ × ℤ =>
      ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0)).card = N H := by
    unfold N
    convert rfl
  rw [hcard, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]

private theorem measure_return_within (H : ℕ) :
    μ {w | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0} =
      ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H) := by
  have := isProb_μ
  have hmeas : MeasurableSet {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} := by
    refine measurableSet_of_restr_congr H _ fun w₁ w₂ h => ?_
    refine forall₂_congr fun k hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  have hcompl : {w : Path | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0} =
      {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0}ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas, measure_avoid_zero H]
  have hle1 : (N H : ℝ) / 4 ^ H ≤ 1 := by
    have : N H ≤ 4 ^ H := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity)]

private def returnSet (m H : ℕ) : Set Path :=
  ⋃ t ∈ Finset.range (H + 1), {w | exactReturn m t w}

private theorem returnSet_measurable (m H : ℕ) : MeasurableSet (returnSet m H) :=
  Finset.measurableSet_biUnion _ fun t _ => measurableSet_of_restr_congr t _ (exactReturn_congr m t)

private theorem return_prob_upper (m H : ℕ) :
    μ (returnSet m H) ≤ ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ m) := by
  have hNle : (N H : ℝ) / 4 ^ H ≤ 1 := by
    have : N H ≤ 4 ^ H := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  have hnonneg : 0 ≤ 1 - (N H : ℝ) / 4 ^ H := by linarith
  let Ret := {w : Path | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0}
  have hRet_meas : MeasurableSet Ret := by
    refine measurableSet_of_restr_congr H _ fun w₁ w₂ h => ?_
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  induction m with
  | zero =>
    have := isProb_μ
    rw [pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ m ih =>
    have hsub : returnSet (m + 1) H ⊆
        ⋃ u ∈ Finset.range (H + 1), ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := by
      intro w hw
      simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨t, ht, u, hut, hu, h0, _⟩ := hw
      refine ⟨u, by omega, hu, ?_⟩
      refine ⟨t - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hpos := position_shift u (t - u) w
      rw [Nat.add_sub_cancel' hut.le, exactReturn_pos_zero hu, zero_add] at hpos
      rw [← hpos, h0]
    have h1 : μ (returnSet (m + 1) H) ≤
        ∑ u ∈ Finset.range (H + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have h2 : ∑ u ∈ Finset.range (H + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) =
        (∑ u ∈ Finset.range (H + 1), μ {w | exactReturn m u w}) * μ Ret := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ =>
        measure_inter_shift_of_restr_congr u _ (exactReturn_congr m u) hRet_meas
    have hdisj : (↑(Finset.range (H + 1)) : Set ℕ).PairwiseDisjoint (fun u => {w | exactReturn m u w}) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1 hw2)
    have h3 : ∑ u ∈ Finset.range (H + 1), μ {w | exactReturn m u w} = μ (returnSet m H) := by
      rw [returnSet, measure_biUnion_finset hdisj fun u _ =>
        measurableSet_of_restr_congr u _ (exactReturn_congr m u)]
    rw [h2, h3, measure_return_within H] at h1
    refine h1.trans ?_
    calc μ (returnSet m H) * ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H)
        ≤ ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ m) * ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H) :=
          mul_le_mul_of_nonneg_right ih bot_le
      _ = ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hnonneg m), pow_succ]

private theorem return_prob_lower (m s : ℕ) :
    ENNReal.ofReal ((1 - (N s : ℝ) / 4 ^ s) ^ m) ≤ μ (returnSet m (m * s)) := by
  have hNle : (N s : ℝ) / 4 ^ s ≤ 1 := by
    have : N s ≤ 4 ^ s := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  have hnonneg : 0 ≤ 1 - (N s : ℝ) / 4 ^ s := by linarith
  let Ret := {w : Path | ∃ k ∈ Finset.Icc 1 s, Erdos1165.position coord k w = 0}
  have hRet_meas : MeasurableSet Ret := by
    refine measurableSet_of_restr_congr s _ fun w₁ w₂ h => ?_
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  induction m with
  | zero =>
    have := isProb_μ
    rw [pow_zero, ENNReal.ofReal_one, Nat.zero_mul]
    have huniv : returnSet 0 0 = Set.univ := by
      ext w
      simp [returnSet, exactReturn]
    rw [huniv, measure_univ]
  | succ m ih =>
    have hsub : ⋃ u ∈ Finset.range (m * s + 1), ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) ⊆
        returnSet (m + 1) ((m + 1) * s) := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_preimage] at hw
      obtain ⟨u, hu, hret_u, k, hk, hk0⟩ := hw
      let K := (Finset.Icc 1 s).filter fun j => Erdos1165.position coord j (shift u w) = 0
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hk, hk0⟩
      let k₀ := K.min' ⟨k, hkK⟩
      have hk₀_mem : k₀ ∈ K := Finset.min'_mem K ⟨k, hkK⟩
      simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk₀_mem
      have ht_le : u + k₀ ≤ (m + 1) * s := by
        rw [Nat.succ_mul]
        omega
      simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨u + k₀, by omega, u, by omega, hret_u, ?_, ?_⟩
      · rw [position_shift, exactReturn_pos_zero hret_u, zero_add]
        exact hk₀_mem.2
      · intro v hv hv0
        rw [Finset.mem_Ioo] at hv
        have hv' : Erdos1165.position coord (v - u) (shift u w) = 0 := by
          have := position_shift u (v - u) w
          rw [Nat.add_sub_cancel' hv.1.le, exactReturn_pos_zero hret_u, zero_add] at this
          rw [← this, hv0]
        have hv_mem : v - u ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv'⟩
        have hmin := Finset.min'_le K (v - u) hv_mem
        omega
    have hdisj : (↑(Finset.range (m * s + 1)) : Set ℕ).PairwiseDisjoint
        (fun u => {w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1.1 hw2.1)
    have hmeas_piece : ∀ u ∈ Finset.range (m * s + 1),
        MeasurableSet ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := fun u _ =>
      (measurableSet_of_restr_congr u _ (exactReturn_congr m u)).inter (measurable_shift u hRet_meas)
    have h1 : (∑ u ∈ Finset.range (m * s + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret)) ≤
        μ (returnSet (m + 1) ((m + 1) * s)) := by
      rw [← measure_biUnion_finset hdisj hmeas_piece]
      exact measure_mono hsub
    have h2 : ∑ u ∈ Finset.range (m * s + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) =
        (∑ u ∈ Finset.range (m * s + 1), μ {w | exactReturn m u w}) * μ Ret := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ =>
        measure_inter_shift_of_restr_congr u _ (exactReturn_congr m u) hRet_meas
    have hdisj0 : (↑(Finset.range (m * s + 1)) : Set ℕ).PairwiseDisjoint (fun u => {w | exactReturn m u w}) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1 hw2)
    have h3 : ∑ u ∈ Finset.range (m * s + 1), μ {w | exactReturn m u w} = μ (returnSet m (m * s)) := by
      rw [returnSet, measure_biUnion_finset hdisj0 fun u _ =>
        measurableSet_of_restr_congr u _ (exactReturn_congr m u)]
    rw [h2, h3, measure_return_within s] at h1
    refine le_trans ?_ h1
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hnonneg m)]
    exact mul_le_mul_of_nonneg_right ih bot_le

private theorem block_indep (L₀ M k : ℕ) :
    μ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' {w : Path | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}) =
      (μ {w : Path | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}) ^ k := by
  let E : Set Path := {w | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}
  have hE_congr : ∀ w₁ w₂, restr L₀ w₁ = restr L₀ w₂ → (w₁ ∈ E ↔ w₂ ∈ E) := by
    intro w₁ w₂ h
    simp only [E, Set.mem_ofPred_eq, localTime_congr h le_rfl]
  have hE_meas : MeasurableSet E := measurableSet_of_restr_congr L₀ _ hE_congr
  induction k with
  | zero =>
    have := isProb_μ
    simp [measure_univ]
  | succ k ih =>
    have hsplit : ⋂ b ∈ Finset.range (k + 1), shift (b * L₀) ⁻¹' E =
        (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) ∩ shift (k * L₀) ⁻¹' E := by
      ext w
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun b hb => h b (Nat.lt_succ_of_lt hb), h k (Nat.lt_succ_self k)⟩
      · rintro ⟨h1, h2⟩ b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact h1 b hlt
        · exact h2
    have hcongr : ∀ w₁ w₂, restr (k * L₀) w₁ = restr (k * L₀) w₂ →
        (w₁ ∈ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) ↔
         w₂ ∈ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E)) := by
      intro w₁ w₂ h
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
      refine forall₂_congr fun b hb => ?_
      refine hE_congr _ _ ?_
      funext i
      have hidx : b * L₀ + (i : ℕ) < k * L₀ := by
        have h1 : b + 1 ≤ k := hb
        calc b * L₀ + (i : ℕ) < b * L₀ + L₀ := Nat.add_lt_add_left i.isLt _
          _ = (b + 1) * L₀ := by ring
          _ ≤ k * L₀ := Nat.mul_le_mul_right L₀ h1
      have := congrFun h ⟨b * L₀ + i.1, hidx⟩
      simpa [restr, shift] using this
    rw [hsplit]
    change μ ({w | w ∈ ⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E} ∩ shift (k * L₀) ⁻¹' E) = _
    rw [measure_inter_shift_of_restr_congr (k * L₀) _ hcongr hE_meas]
    change μ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) * μ E = _
    rw [ih, pow_succ]

/- Peak local time properties and dyadic Step B bounds -/

private theorem localTime_pos {n i : ℕ} {w : Path} (hi : i ≤ n) :
    1 ≤ Erdos1165.localTime coord n w (Erdos1165.position coord i w) := by
  unfold Erdos1165.localTime
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩

private theorem localTime_le_peak (n : ℕ) (w : Path) (x : ℤ × ℤ) :
    Erdos1165.localTime coord n w x ≤ peak n w := by
  by_cases h0 : Erdos1165.localTime coord n w x = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < Erdos1165.localTime coord n w x := Nat.pos_of_ne_zero h0
    unfold Erdos1165.localTime at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [← hi.2]
    exact Finset.le_sup (f := fun j => Erdos1165.localTime coord n w (Erdos1165.position coord j w))
      (Finset.mem_range.mpr hi.1)

private theorem peak_ge_localTime_zero (n : ℕ) (w : Path) :
    Erdos1165.localTime coord n w 0 ≤ peak n w :=
  localTime_le_peak n w 0

private theorem peak_mono {n m : ℕ} (hnm : n ≤ m) (w : Path) : peak n w ≤ peak m w := by
  unfold peak
  refine Finset.sup_le fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact (localTime_mono hnm _).trans (localTime_le_peak m w _)

private theorem peak_le_succ (n : ℕ) (w : Path) : peak n w ≤ n + 1 := by
  unfold peak
  refine Finset.sup_le fun i _ => ?_
  unfold Erdos1165.localTime
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private theorem peak_pos (n : ℕ) (w : Path) : 1 ≤ peak n w :=
  (localTime_pos (Nat.zero_le n)).trans (localTime_le_peak n w _)

private theorem favouriteSites_iff_localTime_eq_peak {n : ℕ} {w : Path} {x : ℤ × ℤ} :
    x ∈ Erdos1165.favouriteSites coord n w ↔ Erdos1165.localTime coord n w x = peak n w := by
  constructor
  · intro hx
    refine le_antisymm (localTime_le_peak n w x) ?_
    unfold peak
    refine Finset.sup_le fun i _ => hx (Erdos1165.position coord i w)
  · intro hx y
    rw [hx]
    exact localTime_le_peak n w y

private theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos1 : 0 < 1 + 2 * x := by linarith
  have h2 : Real.exp (-(2 * x)) ≤ (1 + 2 * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 h1
  have h3 : 1 ≤ (1 + 2 * x) * (1 - x) := by
    have : (1 + 2 * x) * (1 - x) - 1 = x * (1 - 2 * x) := by ring
    have hnn : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    linarith
  have h4 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' hpos1]
    exact h3
  exact h2.trans h4

private theorem exp_neg_nat_le_half_pow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have heq : Real.exp (-(n : ℝ)) = ((Real.exp 1)⁻¹) ^ n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact pow_le_pow_left₀ (by positivity) hinv n

private theorem exp_nat_le_four_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (4 : ℝ) ^ n := by
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have heq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le he n

private theorem two_pow_ge_const_mul_sq {r : ℕ} (hr : 30 ≤ r) : 393280 * r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hpoly : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    calc 393280 * (r + 1) ^ 2 ≤ 393280 * (2 * r ^ 2) := Nat.mul_le_mul_left _ hpoly
      _ = 2 * (393280 * r ^ 2) := by ring
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by rw [pow_succ']

private def dyadicBad (r : ℕ) : Set Path :=
  {w | ∃ k, 2 ^ r ≤ Erdos1165.localTime coord k w 0 ∧ peak k w ≤ 3 * 2 ^ r}

private theorem dyadicBad_measurable (r : ℕ) : MeasurableSet (dyadicBad r) := by
  have heq : dyadicBad r =
      ⋃ k : ℕ, {w | 2 ^ r ≤ Erdos1165.localTime coord k w 0 ∧ peak k w ≤ 3 * 2 ^ r} := by
    ext w
    simp [dyadicBad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [localTime_congr h le_rfl, peak_congr h le_rfl]

private theorem dyadicBad_bound {r : ℕ} (hr : 30 ≤ r) :
    μ (dyadicBad r) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r) := by
  let M : ℕ := 2 ^ r
  let d : ℕ := M / (32 * r)
  let L₀ : ℕ := 2 ^ d
  let N_r : ℕ := L₀ * L₀
  have hbig : 393280 * r ^ 2 ≤ M := two_pow_ge_const_mul_sq hr
  have hd_ge_num : 6145 * r ≤ d := by
    dsimp [d]
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 6145 * r * (32 * r) = 196640 * r ^ 2 := by ring
      _ ≤ 393280 * r ^ 2 := by nlinarith
      _ ≤ M := hbig
  have hNr_pow : N_r = 2 ^ (2 * d) := by
    dsimp [N_r, L₀]
    rw [← pow_add, two_mul]
  have hsub : dyadicBad r ⊆
      {w | M ≤ Erdos1165.localTime coord N_r w 0} ∪ {w | peak N_r w ≤ 3 * M} := by
    intro w hw
    obtain ⟨k, hk1, hk2⟩ := hw
    by_cases hkn : k ≤ N_r
    · exact Or.inl (hk1.trans (localTime_mono hkn 0))
    · exact Or.inr ((peak_mono (by omega : N_r ≤ k) w).trans hk2)
  have hpart1 : μ {w | M ≤ Erdos1165.localTime coord N_r w 0} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    have hM1 : M = (M - 1) + 1 := by
      have : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hsub1 : {w | M ≤ Erdos1165.localTime coord N_r w 0} ⊆ returnSet (M - 1) N_r := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [hM1] at hw
      obtain ⟨t, ht, hret⟩ := localTime_ge_exactReturn hw
      exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (by omega), hret⟩
    refine (measure_mono hsub1).trans ((return_prob_upper (M - 1) N_r).trans (ENNReal.ofReal_le_ofReal ?_))
    have hNlow : 1 / (2 * ((2 * d : ℕ) : ℝ) + 4) ≤ (N N_r : ℝ) / 4 ^ N_r := by
      rw [hNr_pow]
      have h := N_dyadic_lower (2 * d)
      refine le_trans ?_ h
      apply le_of_eq
      push_cast
      ring
    have hden : 2 * ((2 * d : ℕ) : ℝ) + 4 ≤ (M : ℝ) / (4 * (r : ℝ)) := by
      have hd_le : (d : ℝ) ≤ (M : ℝ) / (32 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self M (32 * r)
      have h4_le : (4 : ℝ) ≤ (M : ℝ) / (8 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 4 * (8 * r) ≤ M := by nlinarith
        exact_mod_cast this
      have h4d : 2 * ((2 * d : ℕ) : ℝ) ≤ (M : ℝ) / (8 * (r : ℝ)) := by
        push_cast
        have hdiv : (M : ℝ) / (8 * (r : ℝ)) = 4 * ((M : ℝ) / (32 * (r : ℝ))) := by ring
        linarith
      have hadd : (M : ℝ) / (8 * (r : ℝ)) + (M : ℝ) / (8 * (r : ℝ)) = (M : ℝ) / (4 * (r : ℝ)) := by ring
      linarith
    have hNlow2 : 4 * (r : ℝ) / (M : ℝ) ≤ (N N_r : ℝ) / 4 ^ N_r := by
      refine le_trans ?_ hNlow
      have h1 : 4 * (r : ℝ) / (M : ℝ) = 1 / ((M : ℝ) / (4 * (r : ℝ))) := by
        field_simp
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity) hden
    have hNle1 : (N N_r : ℝ) / 4 ^ N_r ≤ 1 := by
      have : N N_r ≤ 4 ^ N_r := by rw [← card_walks]; exact Finset.card_filter_le _ _
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
    have hbase : 1 - (N N_r : ℝ) / 4 ^ N_r ≤ Real.exp (-(4 * (r : ℝ) / (M : ℝ))) :=
      (show 1 - (N N_r : ℝ) / 4 ^ N_r ≤ 1 - 4 * (r : ℝ) / (M : ℝ) by linarith).trans
        (one_sub_le_exp_neg _)
    have hnonneg : 0 ≤ 1 - (N N_r : ℝ) / 4 ^ N_r := by linarith
    have hpow : (1 - (N N_r : ℝ) / 4 ^ N_r) ^ (M - 1) ≤
        (Real.exp (-(4 * (r : ℝ) / (M : ℝ)))) ^ (M - 1) :=
      pow_le_pow_left₀ hnonneg hbase (M - 1)
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]
    have hexp_le : ((M - 1 : ℕ) : ℝ) * (-(4 * (r : ℝ) / (M : ℝ))) ≤ -(r : ℝ) := by
      have hM2 : 2 ≤ M := by
        have : 393280 * 30 ^ 2 ≤ M := le_trans (by nlinarith) hbig
        omega
      have hM_half : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
        have : M ≤ 2 * (M - 1) := by omega
        have : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpos_frac : 0 ≤ 4 * (r : ℝ) / (M : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hM_half hpos_frac
      have hsimp : (M : ℝ) / 2 * (4 * (r : ℝ) / (M : ℝ)) = 2 * (r : ℝ) := by
        have hMne : (M : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_nat_le_half_pow r)
  have hpart2 : μ {w | peak N_r w ≤ 3 * M} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    let E_blk : Set Path := {w | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}
    have hsub2 : {w | peak N_r w ≤ 3 * M} ⊆ ⋂ b ∈ Finset.range L₀, shift (b * L₀) ⁻¹' E_blk := by
      intro w hw
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, E_blk, Set.mem_ofPred_eq]
      intro b hb
      let x := Erdos1165.position coord (b * L₀) w
      have hle_x : Erdos1165.localTime coord L₀ (shift (b * L₀) w) 0 ≤
          Erdos1165.localTime coord N_r w x := by
        unfold Erdos1165.localTime
        refine Finset.card_le_card_of_injOn (fun i => b * L₀ + i) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
          have hbound : b * L₀ + i < N_r + 1 := by
            have h1 : b + 1 ≤ L₀ := hb
            calc b * L₀ + i ≤ b * L₀ + L₀ := by omega
              _ = (b + 1) * L₀ := by ring
              _ ≤ L₀ * L₀ := Nat.mul_le_mul_right L₀ h1
              _ < N_r + 1 := Nat.lt_succ_self N_r
          refine ⟨hbound, ?_⟩
          rw [position_shift, hi.2, add_zero]
        · intro i₁ _ i₂ _ h
          dsimp only at h
          omega
      exact hle_x.trans ((localTime_le_peak N_r w x).trans hw)
    have hindep := block_indep L₀ M L₀
    have hmeas_inter := (measure_mono hsub2).trans_eq hindep
    let s : ℕ := L₀ / (3 * M)
    let a : ℕ := d - r - 3
    have hs_mul : (3 * M) * s ≤ L₀ := Nat.mul_div_le L₀ (3 * M)
    have hs_ge_pow : 2 * 2 ^ a ≤ s := by
      have h3M : 3 * M ≤ 2 ^ (r + 2) := by
        dsimp [M]
        rw [pow_add]
        norm_num
        omega
      have hmul : (3 * M) * (2 * 2 ^ a) ≤ L₀ := calc
        (3 * M) * (2 * 2 ^ a) ≤ 2 ^ (r + 2) * (2 * 2 ^ a) := Nat.mul_le_mul_right _ h3M
        _ = 2 ^ (a + r + 3) := by rw [pow_add, pow_add]; ring
        _ ≤ L₀ := by
            dsimp [L₀, a]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have ha_ge : (M : ℝ) / (64 * (r : ℝ)) ≤ (a : ℝ) := by
      have h1 : M ≤ a * (64 * r) := by
        have h2 : M ≤ 32 * r * (d + 1) := by
          dsimp [d]
          have := Nat.lt_div_mul_add (a := M) (by omega : 0 < 32 * r)
          nlinarith
        have hdr : 2 * r + 7 ≤ d := by linarith
        have hsub_eq : d - r - 3 + (r + 3) = d := by
          rw [Nat.sub_sub]
          exact Nat.sub_add_cancel (by linarith)
        have h4 : d + 1 ≤ 2 * (d - r - 3) := by linarith
        calc M ≤ 32 * r * (d + 1) := h2
          _ ≤ 32 * r * (2 * (d - r - 3)) := Nat.mul_le_mul_left _ h4
          _ = a * (64 * r) := by dsimp [a]; ring
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast h1
    have ha_pos : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_ge
    have hNs_le : (N s : ℝ) / 4 ^ s ≤ 512 * (r : ℝ) / (M : ℝ) := by
      have h1 : (N s : ℝ) / 4 ^ s ≤ (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a) := r_anti hs_ge_pow
      have h2 : (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a) ≤ 8 / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        exact no_return_dyadic a
      have h3 : 8 / (a : ℝ) ≤ 512 * (r : ℝ) / (M : ℝ) := by
        have : 8 / (a : ℝ) ≤ 8 / ((M : ℝ) / (64 * (r : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_ge
        refine this.trans_eq ?_
        field_simp
        ring
      exact h1.trans (h2.trans h3)
    have h512_le : 512 * (r : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1024 * (r : ℝ)) ≤ (M : ℝ) := by exact_mod_cast (by nlinarith : 1024 * r ≤ M)
      linarith
    have hNs_nonneg : 0 ≤ (N s : ℝ) / 4 ^ s := by positivity
    have hNs_half : (N s : ℝ) / 4 ^ s ≤ 1 / 2 := hNs_le.trans h512_le
    have hp_low : Real.exp (-(3072 * (r : ℝ))) ≤ (1 - (N s : ℝ) / 4 ^ s) ^ (3 * M) := by
      have h1 : Real.exp (-(2 * ((N s : ℝ) / 4 ^ s))) ≤ 1 - (N s : ℝ) / 4 ^ s :=
        exp_neg_two_mul_le_one_sub hNs_nonneg hNs_half
      have h2 : Real.exp (-(2 * (512 * (r : ℝ) / (M : ℝ)))) ≤ 1 - (N s : ℝ) / 4 ^ s := by
        refine le_trans (Real.exp_le_exp.mpr ?_) h1
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (3 * M)
      refine le_trans ?_ hpow
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hMne : (M : ℝ) ≠ 0 := by positivity
      have heq : ((3 * M : ℕ) : ℝ) * (-(2 * (512 * (r : ℝ) / (M : ℝ)))) = -(3072 * (r : ℝ)) := by
        push_cast
        field_simp
        ring
      exact le_of_eq heq.symm
    have hblk_le : μ E_blk ≤ ENNReal.ofReal (1 - Real.exp (-(3072 * (r : ℝ)))) := by
      have hsub_ret : returnSet (3 * M) ((3 * M) * s) ⊆ E_blkᶜ := by
        intro w hw
        simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hw
        obtain ⟨t, ht, hret⟩ := hw
        have hlt := exactReturn_le_localTime hret (show t ≤ L₀ by omega)
        simp only [Set.mem_compl_iff, E_blk, Set.mem_ofPred_eq, not_le]
        omega
      have hmeas_E : MeasurableSet E_blk := by
        refine measurableSet_of_restr_congr L₀ _ fun w₁ w₂ h => ?_
        rw [localTime_congr h le_rfl]
      have := isProb_μ
      have hcompl : μ E_blk = 1 - μ E_blkᶜ := by
        rw [prob_compl_eq_one_sub hmeas_E, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [hcompl]
      have hlow_prob : ENNReal.ofReal (Real.exp (-(3072 * (r : ℝ)))) ≤ μ E_blkᶜ := by
        refine (ENNReal.ofReal_le_ofReal hp_low).trans ?_
        exact (return_prob_lower (3 * M) s).trans (measure_mono hsub_ret)
      have hsub2' : 1 - μ E_blkᶜ ≤ 1 - ENNReal.ofReal (Real.exp (-(3072 * (r : ℝ)))) :=
        tsub_le_tsub_left hlow_prob 1
      refine hsub2'.trans_eq ?_
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    refine hmeas_inter.trans ?_
    calc (μ E_blk) ^ L₀
        ≤ (ENNReal.ofReal (1 - Real.exp (-(3072 * (r : ℝ))))) ^ L₀ :=
          pow_le_pow_left' hblk_le L₀
      _ = ENNReal.ofReal ((1 - Real.exp (-(3072 * (r : ℝ)))) ^ L₀) := by
          rw [ENNReal.ofReal_pow (by linarith [Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r] : -(3072 * (r : ℝ)) ≤ 0)])]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 - Real.exp (-(3072 * (r : ℝ)))) ^ L₀ ≤
              (Real.exp (-Real.exp (-(3072 * (r : ℝ))))) ^ L₀ :=
            pow_le_pow_left₀
              (by linarith [Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r] : -(3072 * (r : ℝ)) ≤ 0)])
              (one_sub_le_exp_neg _) L₀
          refine h1.trans ?_
          rw [← Real.exp_nat_mul]
          have hbig_L₀ : (r : ℝ) ≤ (L₀ : ℝ) * Real.exp (-(3072 * (r : ℝ))) := by
            have hd_big : 6144 * r + r ≤ d := by omega
            have hL0_pow : (4 : ℝ) ^ (3072 * r) * (r : ℝ) ≤ (L₀ : ℝ) := by
              have h4 : (4 : ℝ) ^ (3072 * r) = (2 : ℝ) ^ (6144 * r) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
                ring_nf
              have hr_pow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
                exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
              have h2d : (2 : ℝ) ^ (6144 * r) * (2 : ℝ) ^ r ≤ (L₀ : ℝ) := by
                rw [← pow_add]
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd_big
              calc (4 : ℝ) ^ (3072 * r) * (r : ℝ)
                  ≤ (2 : ℝ) ^ (6144 * r) * (2 : ℝ) ^ r := by
                    rw [h4]
                    exact mul_le_mul_of_nonneg_left hr_pow (by positivity)
                _ ≤ (L₀ : ℝ) := h2d
            have hexp_le : Real.exp (3072 * (r : ℝ)) ≤ (4 : ℝ) ^ (3072 * r) := by
              have := exp_nat_le_four_pow (3072 * r)
              simpa [Nat.cast_mul, Nat.cast_ofNat] using this
            have hmul : Real.exp (3072 * (r : ℝ)) * (r : ℝ) ≤ (L₀ : ℝ) :=
              (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg r)).trans hL0_pow
            rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
            nlinarith
          have hexp_neg : (L₀ : ℝ) * (-Real.exp (-(3072 * (r : ℝ)))) ≤ -(r : ℝ) := by linarith
          exact (Real.exp_le_exp.mpr hexp_neg).trans (exp_neg_nat_le_half_pow r)
  calc μ (dyadicBad r)
      ≤ μ ({w | M ≤ Erdos1165.localTime coord N_r w 0} ∪ {w | peak N_r w ≤ 3 * M}) :=
        measure_mono hsub
    _ ≤ μ {w | M ≤ Erdos1165.localTime coord N_r w 0} + μ {w | peak N_r w ≤ 3 * M} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) + ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/- Origin and box tail bounds for Step B -/

private def originBad (M T₀ : ℕ) : Set Path :=
  {w | ∃ k, M ≤ Erdos1165.localTime coord k w 0 ∧
    peak k w ≤ Erdos1165.localTime coord k w 0 + T₀}

private theorem originBad_measurable (M T₀ : ℕ) : MeasurableSet (originBad M T₀) := by
  have heq : originBad M T₀ =
      ⋃ k : ℕ, {w | M ≤ Erdos1165.localTime coord k w 0 ∧
        peak k w ≤ Erdos1165.localTime coord k w 0 + T₀} := by
    ext w
    simp [originBad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [localTime_congr h le_rfl, peak_congr h le_rfl]

private theorem originBad_bound (T₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, μ (originBad M₀ T₀) < ENNReal.ofReal ε := by
  have htend : Tendsto (fun r : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ r) atTop (nhds 0) := by
    have h0 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 4
  obtain ⟨r₁, hr₁⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let r₀ := max r₁ (max 30 T₀)
  have hr₀_ge_r₁ : r₁ ≤ r₀ := le_max_left _ _
  have hr₀_ge_30 : 30 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₀_ge_T₀ : T₀ ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hpow_T₀ : T₀ ≤ 2 ^ r₀ := hr₀_ge_T₀.trans (Nat.lt_two_pow_self (n := r₀)).le
  have h4_lt : (4 : ℝ) * (1 / 2 : ℝ) ^ r₀ < ε := by
    have hle : (1 / 2 : ℝ) ^ r₀ ≤ (1 / 2 : ℝ) ^ r₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr₀_ge_r₁
    linarith
  refine ⟨2 ^ r₀, ?_⟩
  have hsub : originBad (2 ^ r₀) T₀ ⊆ ⋃ n : ℕ, dyadicBad (r₀ + n) := by
    intro w hw
    obtain ⟨k, hk1, hk2⟩ := hw
    let r := Nat.log 2 (Erdos1165.localTime coord k w 0)
    have hlt_pos : 0 < Erdos1165.localTime coord k w 0 :=
      lt_of_lt_of_le (by positivity) hk1
    have hlow : 2 ^ r ≤ Erdos1165.localTime coord k w 0 := Nat.pow_log_le_self 2 hlt_pos.ne'
    have hhigh : Erdos1165.localTime coord k w 0 < 2 ^ (r + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hr_ge : r₀ ≤ r := Nat.le_log_of_pow_le (by norm_num) hk1
    have hT₀_le : T₀ ≤ 2 ^ r := hpow_T₀.trans (Nat.pow_le_pow_right (by norm_num) hr_ge)
    have hpeak : peak k w ≤ 3 * 2 ^ r := by
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      omega
    refine Set.mem_iUnion.mpr ⟨r - r₀, ?_⟩
    rw [show r₀ + (r - r₀) = r by omega]
    exact ⟨k, hlow, hpeak⟩
  have hsum_le : μ (originBad (2 ^ r₀) T₀) ≤ ∑' n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
    exact dyadicBad_bound (by omega)
  have heval : (∑' n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n))) =
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ r₀) := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n)) =
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r₀) * ((1 / 2 : ℝ≥0∞) ^ n) := by
      intro n
      rw [pow_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 := by
      have hhalf : (1 : ℝ≥0∞) - 1 / 2 = (2 : ℝ≥0∞)⁻¹ := by
        conv_lhs => arg 1; rw [← ENNReal.inv_two_add_inv_two]
        rw [one_div, ENNReal.add_sub_cancel_right (by simp)]
      rw [hhalf, inv_inv, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (hsum_le.trans_eq heval).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr h4_lt

private def box (T₀ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(T₀ : ℤ)) T₀) ×ˢ (Finset.Icc (-(T₀ : ℤ)) T₀)

private def G_bad (S T₀ : ℕ) : Set Path :=
  {w' | ∃ k, S - T₀ ≤ peak k w' ∧ ∃ z ∈ box T₀,
    peak k w' ≤ Erdos1165.localTime coord k w' z + T₀}

private theorem G_bad_measurable (S T₀ : ℕ) : MeasurableSet (G_bad S T₀) := by
  have heq : G_bad S T₀ =
      ⋃ k : ℕ, {w' | S - T₀ ≤ peak k w' ∧ ∃ z ∈ box T₀,
        peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} := by
    ext w'; simp [G_bad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [peak_congr h le_rfl]
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rw [localTime_congr h le_rfl]

private def firstHit (z : ℤ × ℤ) (t : ℕ) (w : Path) : Prop :=
  Erdos1165.position coord t w = z ∧ ∀ i < t, Erdos1165.position coord i w ≠ z

private theorem firstHit_congr (z : ℤ × ℤ) (t : ℕ) (w₁ w₂ : Path)
    (h : restr t w₁ = restr t w₂) : firstHit z t w₁ ↔ firstHit z t w₂ := by
  simp only [firstHit]
  rw [position_congr h le_rfl]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [position_congr h hi.le]

private theorem firstHit_disj (z : ℤ × ℤ) {t₁ t₂ : ℕ} {w : Path}
    (h1 : firstHit z t₁ w) (h2 : firstHit z t₂ w) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h2.2 t₁ hlt h1.1
  · exact h1.2 t₂ hlt h2.1

private theorem localTime_shift_firstHit {z : ℤ × ℤ} {t₀ k' : ℕ} {w : Path}
    (hfirst : firstHit z t₀ w) :
    Erdos1165.localTime coord (t₀ + k') w z = Erdos1165.localTime coord k' (shift t₀ w) 0 := by
  unfold Erdos1165.localTime
  refine Finset.card_nbij' (fun i => i - t₀) (fun r => t₀ + r) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hge : t₀ ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hfirst.2 i hlt hi.2
    refine ⟨by omega, ?_⟩
    have hpos := position_shift t₀ (i - t₀) w
    rw [Nat.add_sub_cancel' hge, hfirst.1] at hpos
    have heq : Erdos1165.position coord (i - t₀) (shift t₀ w) + z = z := by
      rw [add_comm, ← hpos, hi.2]
    exact add_eq_right.mp heq
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨by omega, ?_⟩
    rw [position_shift, hfirst.1, hr.2, add_zero]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    have hge : t₀ ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hfirst.2 i hlt hi.2
    exact Nat.add_sub_cancel' hge
  · intro r _
    exact Nat.add_sub_cancel_left t₀ r

private theorem peak_shift_le {t₀ k' : ℕ} {w : Path} :
    peak k' (shift t₀ w) ≤ peak (t₀ + k') w := by
  unfold peak
  refine Finset.sup_le fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hle : Erdos1165.localTime coord k' (shift t₀ w) (Erdos1165.position coord r (shift t₀ w)) ≤
      Erdos1165.localTime coord (t₀ + k') w (Erdos1165.position coord (t₀ + r) w) := by
    unfold Erdos1165.localTime
    refine Finset.card_le_card_of_injOn (fun j => t₀ + j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [position_shift, position_shift, hj.2]
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
  exact hle.trans (localTime_le_peak (t₀ + k') w _)

private theorem G_bad_bound (T₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, 2 * T₀ + 1 ≤ S₀ ∧ ∀ S, S₀ ≤ S → μ (G_bad S T₀) < ENNReal.ofReal ε := by
  have h0_mem : (0 : ℤ × ℤ) ∈ box T₀ := by
    simp [box]
  have hbox_pos : 0 < (box T₀).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hbox_r_pos : (0 : ℝ) < ((box T₀).card : ℝ) := by positivity
  obtain ⟨M₀, hM₀⟩ := originBad_bound T₀ (div_pos (half_pos hε) hbox_r_pos)
  refine ⟨2 * T₀ + max M₀ 1, by omega, fun S hS => ?_⟩
  have hEz : ∀ z ∈ box T₀,
      μ {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} ≤
        ENNReal.ofReal ((ε / 2) / ((box T₀).card : ℝ)) := by
    intro z _
    let E_z : Set Path :=
      {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀}
    have hsub : E_z ⊆
        ⋃ t₀ : ℕ, ({w' | firstHit z t₀ w'} ∩ shift t₀ ⁻¹' originBad M₀ T₀) := by
      intro w' hw'
      obtain ⟨k, hk1, hk2⟩ := hw'
      have hloc_ge : 1 ≤ Erdos1165.localTime coord k w' z := by omega
      have hne : ((Finset.range (k + 1)).filter fun t => Erdos1165.position coord t w' = z).Nonempty :=
        Finset.card_pos.mp hloc_ge
      let Tset := (Finset.range (k + 1)).filter fun t => Erdos1165.position coord t w' = z
      let t₀ := Tset.min' hne
      have ht₀_mem : t₀ ∈ Tset := Finset.min'_mem Tset hne
      simp only [Tset, Finset.mem_filter, Finset.mem_range] at ht₀_mem
      have hfirst : firstHit z t₀ w' := by
        refine ⟨ht₀_mem.2, fun i hit hiz => ?_⟩
        have hi_mem : i ∈ Tset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hiz⟩
        have hmin := Finset.min'_le Tset i hi_mem
        omega
      let k' := k - t₀
      have hk_eq : k = t₀ + k' := by omega
      have hloc_shift : Erdos1165.localTime coord k' (shift t₀ w') 0 =
          Erdos1165.localTime coord k w' z := by
        rw [hk_eq, localTime_shift_firstHit hfirst]
      have hpeak_shift : peak k' (shift t₀ w') ≤ peak k w' := by
        rw [hk_eq]
        exact peak_shift_le
      refine Set.mem_iUnion.mpr ⟨t₀, hfirst, ?_⟩
      refine ⟨by omega, ?_⟩
      omega
    have hmeas_sum : μ E_z ≤
        (∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'}) * μ (originBad M₀ T₀) := by
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ t₀ : ℕ, μ ({w' | firstHit z t₀ w'} ∩ shift t₀ ⁻¹' originBad M₀ T₀) =
          μ {w' | firstHit z t₀ w'} * μ (originBad M₀ T₀) := fun t₀ =>
        measure_inter_shift_of_restr_congr t₀ _ (firstHit_congr z t₀) (originBad_measurable M₀ T₀)
      simp_rw [hterm, ENNReal.tsum_mul_right]
      exact le_rfl
    have hsum1 : ∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'} ≤ 1 := by
      have := isProb_μ
      have hpart : ∀ n : ℕ, ∑ t₀ ∈ Finset.range n, μ {w' | firstHit z t₀ w'} ≤ 1 := by
        intro n
        have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun t₀ => {w' | firstHit z t₀ w'}) := by
          intro t₁ _ t₂ _ hne
          apply Set.disjoint_left.mpr
          intro w hw1 hw2
          exact hne (firstHit_disj z hw1 hw2)
        rw [← measure_biUnion_finset hd fun t₀ _ =>
          measurableSet_of_restr_congr t₀ _ (firstHit_congr z t₀)]
        exact prob_le_one
      exact ENNReal.tsum_le_of_sum_range_le hpart
    refine hmeas_sum.trans ?_
    calc (∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'}) * μ (originBad M₀ T₀)
        ≤ 1 * μ (originBad M₀ T₀) := mul_le_mul_of_nonneg_right hsum1 bot_le
      _ = μ (originBad M₀ T₀) := one_mul _
      _ ≤ ENNReal.ofReal ((ε / 2) / ((box T₀).card : ℝ)) := hM₀.le
  have hG_sub : G_bad S T₀ ⊆ ⋃ z ∈ box T₀,
      {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} := by
    intro w' hw'
    obtain ⟨k, hk1, z, hz, hk2⟩ := hw'
    exact Set.mem_iUnion₂.mpr ⟨z, hz, k, hk1, hk2⟩
  have hG_le : μ (G_bad S T₀) ≤ ∑ z ∈ box T₀,
      μ {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} :=
    (measure_mono hG_sub).trans (measure_biUnion_finset_le _ _)
  have hG_le2 : μ (G_bad S T₀) ≤ ENNReal.ofReal (ε / 2) := by
    refine hG_le.trans ((Finset.sum_le_sum fun z hz => hEz z hz).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hne : ((box T₀).card : ℝ) ≠ 0 := hbox_r_pos.ne'
    field_simp
    rfl
  exact hG_le2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

/- Step C: strong Markov decoupling and main theorem -/

private theorem measurableSet_hit_three (m : ℕ) : MeasurableSet (hit m 3) := by
  have heq : hit m 3 =
      ⋃ n : ℕ, {w : Path | peak n w = m ∧ (3 : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard} := by
    ext w; simp [hit]
  rw [heq]
  refine MeasurableSet.iUnion fun n => measurableSet_of_restr_congr n _ fun w₁ w₂ h => ?_
  rw [peak_congr h le_rfl, favouriteSites_congr h le_rfl]

private theorem measurableSet_miss (a b : ℕ) : MeasurableSet (miss a b) := by
  have heq : miss a b = (⋃ m ∈ Finset.Icc a b, hit m 3)ᶜ := by
    ext w
    simp [miss]
  rw [heq]
  exact (Finset.measurableSet_biUnion _ fun m _ => measurableSet_hit_three m).compl

private def preLocalTime (t : ℕ) (w : Path) (z : ℤ × ℤ) : ℕ :=
  ((Finset.range t).filter fun i => Erdos1165.position coord i w = z).card

private theorem preLocalTime_le (t : ℕ) (w : Path) (z : ℤ × ℤ) :
    preLocalTime t w z ≤ t :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private theorem preLocalTime_pos_mem_box {t T₀ : ℕ} (ht : t ≤ T₀) {w : Path}
    (hw : restr t w ∈ walks t) {z : ℤ × ℤ} (hz : 0 < preLocalTime t w z) :
    z ∈ box T₀ := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hz
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [walks, Fintype.mem_piFinset] at hw
  have hbound : ∀ n ≤ t,
      |(Erdos1165.position coord n w).1| ≤ (n : ℤ) ∧
      |(Erdos1165.position coord n w).2| ≤ (n : ℤ) := by
    intro n hn
    induction n with
    | zero => simp [Erdos1165.position]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hstep := hw ⟨n, by omega⟩
      change w n ∈ stepsF at hstep
      simp only [stepsF, Finset.mem_insert, Finset.mem_singleton] at hstep
      have hstep_abs : |(w n).1| ≤ 1 ∧ |(w n).2| ≤ 1 := by
        rcases hstep with h | h | h | h <;> rw [h] <;> decide
      rw [Erdos1165.position_succ]
      simp only [coord, Prod.fst_add, Prod.snd_add]
      refine ⟨?_, ?_⟩
      · calc |(Erdos1165.position coord n w).1 + (w n).1|
            ≤ |(Erdos1165.position coord n w).1| + |(w n).1| := abs_add_le _ _
          _ ≤ (n : ℤ) + 1 := add_le_add h1 hstep_abs.1
          _ = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      · calc |(Erdos1165.position coord n w).2 + (w n).2|
            ≤ |(Erdos1165.position coord n w).2| + |(w n).2| := abs_add_le _ _
          _ ≤ (n : ℤ) + 1 := add_le_add h2 hstep_abs.2
          _ = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  obtain ⟨h1, h2⟩ := hbound i hi.1.le
  rw [hi.2] at h1 h2
  have hiT : (i : ℤ) ≤ (T₀ : ℤ) := by exact_mod_cast (hi.1.le.trans ht)
  simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le] at h1 h2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem localTime_split_zero {t k : ℕ} {w : Path}
    (ht : Erdos1165.position coord t w = 0) (z : ℤ × ℤ) :
    Erdos1165.localTime coord (t + k) w z =
      preLocalTime t w z + Erdos1165.localTime coord k (shift t w) z := by
  unfold Erdos1165.localTime preLocalTime
  have hrange : Finset.range (t + k + 1) = Finset.range t ∪ Finset.Ico t (t + k + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + k + 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hrange, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]
  congr 1
  refine Finset.card_nbij' (fun i => i - t) (fun r => t + r) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨⟨hit, hik⟩, hip⟩
    refine ⟨Nat.sub_lt_left_of_lt_add hit (by omega), ?_⟩
    have hpos := position_shift t (i - t) w
    rw [Nat.add_sub_cancel' hit, ht, zero_add] at hpos
    rw [← hpos, hip]
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    rcases hr with ⟨hrk, hrp⟩
    refine ⟨⟨Nat.le_add_right t r, by omega⟩, ?_⟩
    rw [position_shift, ht, zero_add, hrp]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    exact Nat.add_sub_cancel' hi.1.1
  · intro r _
    exact Nat.add_sub_cancel_left t r

private theorem shift_miss_equiv {t T₀ S U : ℕ} (ht : t ≤ T₀) (hS : T₀ + 2 ≤ S)
    {w : Path} (hw_walks : restr t w ∈ walks t) (hw_pos : Erdos1165.position coord t w = 0)
    (hw_good : shift t w ∉ G_bad S T₀) :
    w ∈ miss S U ↔ shift t w ∈ miss S U := by
  have hagree : ∀ k : ℕ, S - T₀ ≤ peak k (shift t w) →
      peak (t + k) w = peak k (shift t w) ∧
      Erdos1165.favouriteSites coord (t + k) w = Erdos1165.favouriteSites coord k (shift t w) := by
    intro k hk_ge
    have hstrict : ∀ z, 0 < preLocalTime t w z →
        Erdos1165.localTime coord (t + k) w z < peak k (shift t w) := by
      intro z hz
      have hbox : z ∈ box T₀ := preLocalTime_pos_mem_box ht hw_walks hz
      have hlt : Erdos1165.localTime coord k (shift t w) z + T₀ < peak k (shift t w) := by
        by_contra hbad
        push Not at hbad
        exact hw_good ⟨k, hk_ge, z, hbox, hbad⟩
      rw [localTime_split_zero hw_pos z]
      have hpre := (preLocalTime_le t w z).trans ht
      omega
    have hle_all : ∀ z, Erdos1165.localTime coord (t + k) w z ≤ peak k (shift t w) := by
      intro z
      by_cases hz : 0 < preLocalTime t w z
      · exact (hstrict z hz).le
      · have hz0 : preLocalTime t w z = 0 := by omega
        rw [localTime_split_zero hw_pos z, hz0, zero_add]
        exact localTime_le_peak k (shift t w) z
    have hpeak_eq : peak (t + k) w = peak k (shift t w) := by
      refine le_antisymm ?_ peak_shift_le
      unfold peak
      exact Finset.sup_le fun i _ => hle_all _
    have hfav_eq : Erdos1165.favouriteSites coord (t + k) w =
        Erdos1165.favouriteSites coord k (shift t w) := by
      ext z
      rw [favouriteSites_iff_localTime_eq_peak, favouriteSites_iff_localTime_eq_peak, hpeak_eq]
      constructor
      · intro hz
        by_cases hpos : 0 < preLocalTime t w z
        · exact absurd hz (hstrict z hpos).ne
        · have hz0 : preLocalTime t w z = 0 := by omega
          rwa [localTime_split_zero hw_pos z, hz0, zero_add] at hz
      · intro hz
        by_cases hpos : 0 < preLocalTime t w z
        · have hlt := hstrict z hpos
          have hge : Erdos1165.localTime coord k (shift t w) z ≤
              Erdos1165.localTime coord (t + k) w z := by
            rw [localTime_split_zero hw_pos z]
            omega
          omega
        · have hz0 : preLocalTime t w z = 0 := by omega
          rw [localTime_split_zero hw_pos z, hz0, zero_add]
          exact hz
    exact ⟨hpeak_eq, hfav_eq⟩
  have hhit : ∀ m ∈ Finset.Icc S U, w ∈ hit m 3 ↔ shift t w ∈ hit m 3 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    constructor
    · rintro ⟨n, hn_peak, hn_fav⟩
      have htn : t ≤ n := by
        by_contra hlt
        push Not at hlt
        have := peak_le_succ n w
        omega
      have hnk : n = t + (n - t) := (Nat.add_sub_cancel' htn).symm
      rw [hnk] at hn_peak hn_fav
      have hpeak_le : peak (t + (n - t)) w ≤ T₀ + peak (n - t) (shift t w) := by
        unfold peak
        refine Finset.sup_le fun i _ => ?_
        rw [localTime_split_zero hw_pos _]
        have h1 : preLocalTime t w (Erdos1165.position coord i w) ≤ T₀ :=
          (preLocalTime_le t w _).trans ht
        have h2 : Erdos1165.localTime coord (n - t) (shift t w) (Erdos1165.position coord i w) ≤
            peak (n - t) (shift t w) :=
          localTime_le_peak (n - t) (shift t w) _
        exact Nat.add_le_add h1 h2
      have hk_ge : S - T₀ ≤ peak (n - t) (shift t w) := by
        have hS_le : S ≤ peak (t + (n - t)) w := by rw [hn_peak]; exact hm.1
        omega
      obtain ⟨hp_eq, hf_eq⟩ := hagree (n - t) hk_ge
      rw [hp_eq] at hn_peak
      rw [hf_eq] at hn_fav
      exact ⟨n - t, hn_peak, hn_fav⟩
    · rintro ⟨k, hk_peak, hk_fav⟩
      have hk_ge : S - T₀ ≤ peak k (shift t w) := by
        have hS_le : S ≤ peak k (shift t w) := by rw [hk_peak]; exact hm.1
        omega
      obtain ⟨hp_eq, hf_eq⟩ := hagree k hk_ge
      refine ⟨t + k, ?_, ?_⟩
      · rw [hp_eq, hk_peak]
      · rw [hf_eq]
        exact hk_fav
  simp only [miss, Set.mem_ofPred_eq, not_iff_not]
  exact exists_congr fun m => and_congr_right fun hm => hhit m hm

private theorem exists_N_cut (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_cut : ℕ, μ {w | peak N_cut w ≤ a} < ENNReal.ofReal δ := by
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (32 / δ)
  let m : ℕ := max m_raw (max a 2)
  have hm_2 : 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_a : a ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_eps : 32 / (m : ℝ) ^ 2 < δ := by
    have hm_gt : 32 / δ < (m : ℝ) := lt_of_lt_of_le hm_raw (by exact_mod_cast le_max_left _ _)
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : 32 / (m : ℝ) < δ := (div_lt_iff₀ hm_pos).mpr (by
      rw [div_lt_iff₀ hδ] at hm_gt
      linarith)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hm_pos h2).trans_lt h1
  refine ⟨2 ^ (m ^ 3), ?_⟩
  have hsub : {w : Path | peak (2 ^ (m ^ 3)) w ≤ a} ⊆
      {w : Path | Erdos1165.localTime coord (2 ^ (m ^ 3)) w (0, 0) ≤ m} := by
    intro w hw
    exact (peak_ge_localTime_zero (2 ^ (m ^ 3)) w).trans (hw.trans hm_a)
  exact (measure_mono hsub).trans_lt ((localTime_dyadic_tail hm_2).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hm_eps))

private theorem exists_T0_stop (N_cut : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℕ, N_cut ≤ T₀ ∧
      μ (⋃ t ∈ Finset.Icc N_cut T₀,
        {w : Path | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
          ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0})ᶜ < ENNReal.ofReal δ := by
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (32 / δ)
  let m : ℕ := max m_raw (max N_cut 2)
  have hm_2 : 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_N : N_cut ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_eps : 32 / (m : ℝ) ^ 2 < δ := by
    have hm_gt : 32 / δ < (m : ℝ) := lt_of_lt_of_le hm_raw (by exact_mod_cast le_max_left _ _)
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : 32 / (m : ℝ) < δ := (div_lt_iff₀ hm_pos).mpr (by
      rw [div_lt_iff₀ hδ] at hm_gt
      linarith)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hm_pos h2).trans_lt h1
  let T₀ : ℕ := 2 ^ (m ^ 3)
  have hNT₀ : N_cut ≤ T₀ := by
    have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    exact hm_N.trans (h1.trans (Nat.lt_two_pow_self (n := m ^ 3)).le)
  let F : ℕ → Set Path := fun t =>
    {w | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
      ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0}
  refine ⟨T₀, hNT₀, ?_⟩
  have hsub : (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ ⊆
      {w | restr T₀ w ∉ walks T₀} ∪ {w | Erdos1165.localTime coord T₀ w (0, 0) ≤ m} := by
    intro w hw
    by_cases hwk : restr T₀ w ∈ walks T₀
    · refine Or.inr ?_
      have hno : ∀ t ∈ Finset.Icc N_cut T₀, Erdos1165.position coord t w ≠ 0 := by
        intro t ht ht0
        let K := (Finset.Icc N_cut T₀).filter fun u => Erdos1165.position coord u w = 0
        have htK : t ∈ K := Finset.mem_filter.mpr ⟨ht, ht0⟩
        let t_min := K.min' ⟨t, htK⟩
        have htmin_mem : t_min ∈ K := Finset.min'_mem K ⟨t, htK⟩
        simp only [K, Finset.mem_filter, Finset.mem_Icc] at htmin_mem
        have hwalks_min : restr t_min w ∈ walks t_min := by
          rw [walks, Fintype.mem_piFinset] at hwk ⊢
          intro i
          exact hwk ⟨i.1, lt_of_lt_of_le i.isLt htmin_mem.1.2⟩
        have hmem_F : w ∈ F t_min := by
          refine ⟨hwalks_min, htmin_mem.2, fun u hu hu0 => ?_⟩
          rw [Finset.mem_Ico] at hu
          have hu_mem : u ∈ K := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hu.1, by omega⟩, hu0⟩
          have hmin := Finset.min'_le K u hu_mem
          omega
        exact hw (Set.mem_iUnion₂.mpr ⟨t_min, Finset.mem_Icc.mpr htmin_mem.1, hmem_F⟩)
      have hlt_sub : (Finset.range (T₀ + 1)).filter (fun t => Erdos1165.position coord t w = (0, 0)) ⊆
          Finset.range N_cut := by
        intro t ht
        rw [Finset.mem_filter, Finset.mem_range] at ht
        rw [Finset.mem_range]
        by_contra hge
        exact hno t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ht.2
      have hcard : Erdos1165.localTime coord T₀ w (0, 0) ≤ N_cut :=
        (Finset.card_le_card hlt_sub).trans (by rw [Finset.card_range])
      exact hcard.trans hm_N
    · exact Or.inl hwk
  have hle : μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ ≤
      μ {w | restr T₀ w ∉ walks T₀} + μ {w | Erdos1165.localTime coord T₀ w (0, 0) ≤ m} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [measure_not_walks T₀, zero_add] at hle
  exact hle.trans_lt ((localTime_dyadic_tail hm_2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hm_eps))

theorem h2_proof : OMA.R_Erdos1165_erdos_1165_R1_H1_R1.H2 := by
  intro j a hja ε hε
  have := isProb_μ
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨N_cut, hN_peak⟩ := exists_N_cut a hε8
  let E_N : Set Path :=
    {w | ¬ ∃ n ≤ N_cut, ∃ m ∈ Finset.Icc j a,
      peak n w = m ∧ (3 : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard}
  have hEN_congr : ∀ w₁ w₂, restr N_cut w₁ = restr N_cut w₂ → (w₁ ∈ E_N ↔ w₂ ∈ E_N) := by
    intro w₁ w₂ h
    simp only [E_N, Set.mem_ofPred_eq, not_iff_not]
    refine exists_congr fun n => and_congr_right fun hn =>
      exists_congr fun m => and_congr_right fun _ => ?_
    rw [peak_congr h hn, favouriteSites_congr h hn]
  have hEN_meas : MeasurableSet E_N := measurableSet_of_restr_congr N_cut _ hEN_congr
  have hmiss_sub_EN : miss j a ⊆ E_N := by
    intro w hw ⟨n, _, m, hm, hnp, hnf⟩
    exact hw ⟨m, hm, n, hnp, hnf⟩
  have hEN_sub_miss : E_N ⊆ miss j a ∪ {w | peak N_cut w ≤ a} := by
    intro w hw
    by_cases hp : peak N_cut w ≤ a
    · exact Or.inr hp
    · refine Or.inl fun ⟨m, hm, n, hnp, hnf⟩ => ?_
      have hm_le : m ≤ a := (Finset.mem_Icc.mp hm).2
      have hn_le : n ≤ N_cut := by
        by_contra hgt
        push Not at hgt
        have := peak_mono (by omega : N_cut ≤ n) w
        omega
      exact hw ⟨n, hn_le, m, hm, hnp, hnf⟩
  have hEN_le : μ E_N ≤ μ (miss j a) + ENNReal.ofReal (ε / 8) := by
    refine (measure_mono hEN_sub_miss).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add le_rfl hN_peak.le
  obtain ⟨T₀, hNT₀, hBad_stop⟩ := exists_T0_stop N_cut hε8
  let F : ℕ → Set Path := fun t =>
    {w | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
      ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0}
  have hF_congr : ∀ t, ∀ w₁ w₂, restr t w₁ = restr t w₂ → (w₁ ∈ F t ↔ w₂ ∈ F t) := by
    intro t w₁ w₂ h
    simp only [F, Set.mem_ofPred_eq, h]
    refine and_congr_right fun _ => ?_
    rw [position_congr h le_rfl]
    refine and_congr_right fun _ => forall₂_congr fun u hu => ?_
    rw [position_congr h (Finset.mem_Ico.mp hu).2.le]
  have hF_disj : (↑(Finset.Icc N_cut T₀) : Set ℕ).PairwiseDisjoint F := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hw2.2.2 t₁ (Finset.mem_Ico.mpr ⟨ht₁.1, hlt⟩) hw1.2.1
    · exact hw1.2.2 t₂ (Finset.mem_Ico.mpr ⟨ht₂.1, hlt⟩) hw2.2.1
  obtain ⟨S₀, hS₀_ge, hS₀_bound⟩ := G_bad_bound T₀ hε8
  let S : ℕ := max a (max (T₀ + 2) S₀)
  have haS : a ≤ S := le_max_left _ _
  have hST₀ : T₀ + 2 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSS₀ : S₀ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hG_lt : μ (G_bad S T₀) < ENNReal.ofReal (ε / 8) := hS₀_bound S hSS₀
  refine ⟨S, haS, fun U hSU => ?_⟩
  have hstep_union : μ (miss j a ∩ miss S U) ≤
      (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t ∩ miss S U)) +
        μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
    have hsub1 : miss j a ∩ miss S U ⊆
        (⋃ t ∈ Finset.Icc N_cut T₀, (E_N ∩ F t ∩ miss S U)) ∪
          (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
      intro w ⟨hw1, hw2⟩
      by_cases hF : w ∈ ⋃ t ∈ Finset.Icc N_cut T₀, F t
      · rw [Set.mem_iUnion₂] at hF
        obtain ⟨t, ht, hwt⟩ := hF
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, ⟨hmiss_sub_EN hw1, hwt⟩, hw2⟩)
      · exact Or.inr hF
    refine (measure_mono hsub1).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add (measure_biUnion_finset_le _ _) le_rfl
  have hterm_le : ∀ t ∈ Finset.Icc N_cut T₀,
      μ (E_N ∩ F t ∩ miss S U) ≤
        μ (E_N ∩ F t) * μ (miss S U) + μ (F t) * μ (G_bad S T₀) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hsub_t : E_N ∩ F t ∩ miss S U ⊆
        ((E_N ∩ F t) ∩ shift t ⁻¹' miss S U) ∪ (F t ∩ shift t ⁻¹' G_bad S T₀) := by
      intro w ⟨⟨hwE, hwF⟩, hwM⟩
      by_cases hbad : shift t w ∈ G_bad S T₀
      · exact Or.inr ⟨hwF, hbad⟩
      · refine Or.inl ⟨⟨hwE, hwF⟩, ?_⟩
        exact (shift_miss_equiv ht.2 hST₀ hwF.1 hwF.2.1 hbad).mp hwM
    have hEF_congr : ∀ w₁ w₂, restr t w₁ = restr t w₂ →
        (w₁ ∈ E_N ∩ F t ↔ w₂ ∈ E_N ∩ F t) := by
      intro w₁ w₂ h
      exact and_congr (hEN_congr w₁ w₂ (restr_le_eq ht.1 h)) (hF_congr t w₁ w₂ h)
    have h1 : μ ((E_N ∩ F t) ∩ shift t ⁻¹' miss S U) = μ (E_N ∩ F t) * μ (miss S U) :=
      measure_inter_shift_of_restr_congr t _ hEF_congr (measurableSet_miss S U)
    have h2 : μ (F t ∩ shift t ⁻¹' G_bad S T₀) = μ (F t) * μ (G_bad S T₀) :=
      measure_inter_shift_of_restr_congr t _ (hF_congr t) (G_bad_measurable S T₀)
    refine (measure_mono hsub_t).trans ((measure_union_le _ _).trans ?_)
    rw [h1, h2]
  have hsum_EF : ∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t) ≤ μ E_N := by
    have hd : (↑(Finset.Icc N_cut T₀) : Set ℕ).PairwiseDisjoint (fun t => E_N ∩ F t) := by
      intro t₁ ht₁ t₂ ht₂ hne
      exact (hF_disj ht₁ ht₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    have hm : ∀ t ∈ Finset.Icc N_cut T₀, MeasurableSet (E_N ∩ F t) := fun t _ =>
      hEN_meas.inter (measurableSet_of_restr_congr t _ (hF_congr t))
    rw [← measure_biUnion_finset hd hm]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  have hsum_F : ∑ t ∈ Finset.Icc N_cut T₀, μ (F t) ≤ 1 := by
    have hm : ∀ t ∈ Finset.Icc N_cut T₀, MeasurableSet (F t) := fun t _ =>
      measurableSet_of_restr_congr t _ (hF_congr t)
    rw [← measure_biUnion_finset hF_disj hm]
    exact prob_le_one
  calc μ (miss j a ∩ miss S U)
      ≤ (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t ∩ miss S U)) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := hstep_union
    _ ≤ (∑ t ∈ Finset.Icc N_cut T₀, (μ (E_N ∩ F t) * μ (miss S U) + μ (F t) * μ (G_bad S T₀))) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ :=
        add_le_add (Finset.sum_le_sum hterm_le) le_rfl
    _ = (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t)) * μ (miss S U) +
          (∑ t ∈ Finset.Icc N_cut T₀, μ (F t)) * μ (G_bad S T₀) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ μ E_N * μ (miss S U) + 1 * ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        gcongr
    _ ≤ (μ (miss j a) + ENNReal.ofReal (ε / 8)) * μ (miss S U) +
          ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        rw [one_mul]
        gcongr
    _ ≤ μ (miss j a) * μ (miss S U) + ENNReal.ofReal (ε / 8) * 1 +
          ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        rw [add_mul]
        gcongr
        exact prob_le_one
    _ ≤ μ (miss j a) * μ (miss S U) + ENNReal.ofReal ε := by
        rw [mul_one, add_assoc, add_assoc]
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end OMA.Mixing

theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_R1_H1_R1.H2 := OMA.Mixing.h2_proof
