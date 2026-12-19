import OMAStatements.S_mo_255240
import Mathlib

namespace OMA.MO255240

open Filter Topology OMA.S_mo_255240

variable {n : ℕ}

/-- objective -/
def obj (c p : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, p i j * c i j

/-- bound for the objective -/
def Cc (c : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, |c i j|

lemma Cc_nonneg (c : Fin n → Fin n → ℝ) : 0 ≤ Cc c :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

lemma abs_obj_le (c p : Fin n → Fin n → ℝ) (h0 : ∀ i j, 0 ≤ p i j) (h1 : ∀ i j, p i j ≤ 1) :
    |obj c p| ≤ Cc c := by
  unfold obj Cc
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 i j)]
  calc p i j * |c i j| ≤ 1 * |c i j| := mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
    _ = |c i j| := one_mul _

lemma le_one_of_mem {x α β : Fin n → ℝ} (hα : IsProb α) {p : Fin n → Fin n → ℝ}
    (hp : p ∈ M x α β) (i j : Fin n) : p i j ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  calc p i j ≤ ∑ j, p i j := Finset.single_le_sum (fun k _ => h3 i k) (Finset.mem_univ j)
    _ = α i := h1 i
    _ ≤ ∑ i, α i := Finset.single_le_sum (fun k _ => hα.1 k) (Finset.mem_univ i)
    _ = 1 := hα.2

lemma bddAbove_img (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (α β : Fin n → ℝ) (hα : IsProb α) :
    BddAbove ((fun p : Fin n → Fin n → ℝ => ∑ i, ∑ j, p i j * c i j) '' M x α β) := by
  refine ⟨Cc c, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans (abs_obj_le c p hp.2.2.1 (le_one_of_mem hα hp))

lemma obj_le_P {x : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {α β : Fin n → ℝ} (hα : IsProb α)
    {p : Fin n → Fin n → ℝ} (hp : p ∈ M x α β) : obj c p ≤ P x c α β :=
  le_csSup (bddAbove_img x c α β hα) ⟨p, hp, rfl⟩

lemma exists_near_P {x : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {α β : Fin n → ℝ}
    (hne : (M x α β).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ M x α β, P x c α β - ε < obj c p := by
  have h : P x c α β - ε <
      sSup ((fun p : Fin n → Fin n → ℝ => ∑ i, ∑ j, p i j * c i j) '' M x α β) := by
    unfold P
    linarith
  obtain ⟨_, ⟨p, hp, rfl⟩, h'⟩ := exists_lt_of_lt_csSup (hne.image _) h
  exact ⟨p, hp, h'⟩

lemma abs_P_le {x : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {α β : Fin n → ℝ} (hα : IsProb α)
    (hne : (M x α β).Nonempty) : |P x c α β| ≤ Cc c := by
  rw [abs_le]
  constructor
  · obtain ⟨p, hp⟩ := hne
    have h1 := obj_le_P (c := c) hα hp
    have h2 := abs_obj_le c p hp.2.2.1 (le_one_of_mem hα hp)
    have h3 := neg_abs_le (obj c p)
    linarith
  · apply csSup_le (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    exact (le_abs_self _).trans (abs_obj_le c p hp.2.2.1 (le_one_of_mem hα hp))

lemma lin0 (a b d : Fin n → ℝ) (r : ℝ) :
    ∑ j, (a j + r * (b j - d j)) = ∑ j, a j + r * (∑ j, b j - ∑ j, d j) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma lin1 (a b d w : Fin n → ℝ) (r : ℝ) :
    ∑ j, (a j + r * (b j - d j)) * w j =
      ∑ j, a j * w j + r * (∑ j, b j * w j - ∑ j, d j * w j) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma obj_lin (c a b d : Fin n → Fin n → ℝ) (r : ℝ) :
    obj c (fun i j => a i j + r * (b i j - d i j)) = obj c a + r * (obj c b - obj c d) := by
  unfold obj
  rw [← lin0 (fun i => ∑ j, a i j * c i j) (fun i => ∑ j, b i j * c i j)
    (fun i => ∑ j, d i j * c i j) r]
  exact Finset.sum_congr rfl fun i _ => lin1 (a i) (b i) (d i) (c i) r

lemma cont_coord (i j : Fin n) : Continuous fun p : Fin n → Fin n → ℝ => p i j :=
  (continuous_apply j).comp (continuous_apply i)

lemma cont_obj (c : Fin n → Fin n → ℝ) : Continuous (obj c) := by
  unfold obj
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (cont_coord i j).mul continuous_const

/-- closed conditions: nonnegativity and the homogeneous martingale constraint -/
def T (x : Fin n → ℝ) : Set (Fin n → Fin n → ℝ) :=
  {p | (∀ i j, 0 ≤ p i j) ∧ ∀ i, ∑ j, p i j * x j = (∑ j, p i j) * x i}

lemma isClosed_T (x : Fin n → ℝ) : IsClosed (T x) := by
  have h1 : IsClosed {p : Fin n → Fin n → ℝ | ∀ i j, 0 ≤ p i j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (cont_coord i j)
  have h2 : IsClosed {p : Fin n → Fin n → ℝ | ∀ i, ∑ j, p i j * x j = (∑ j, p i j) * x i} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_eq ?_ ?_
    · exact continuous_finset_sum _ fun j _ => (cont_coord i j).mul continuous_const
    · exact (continuous_finset_sum _ fun j _ => cont_coord i j).mul continuous_const
  exact h1.inter h2

lemma mem_T_of_mem {x α β : Fin n → ℝ} {p : Fin n → Fin n → ℝ} (hp : p ∈ M x α β) : p ∈ T x := by
  refine ⟨hp.2.2.1, fun i => ?_⟩
  rw [hp.2.2.2 i, hp.1 i]

/-- one-sided uniform continuity of the value -/
lemma UC (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ α β α' β' : Fin n → ℝ, IsProb α → IsProb α' →
      (M x α β).Nonempty → (M x α' β').Nonempty →
      ‖((α - α', β - β') : (Fin n → ℝ) × (Fin n → ℝ))‖ < δ →
      P x c α β - P x c α' β' ≤ ε := by
  by_contra hcon
  push_neg at hcon
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose α β α' β' hα hα' hne hne' hlt hgt using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (hk k)
  choose p hp hpobj using fun k : ℕ =>
    exists_near_P (c := c) (hne k) (show (0 : ℝ) < ε / 4 by positivity)
  choose q hq using hne'
  set S : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 with hS
  have hScomp : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hpS : ∀ k, p k ∈ S := fun k i _ j _ =>
    ⟨(hp k).2.2.1 i j, le_one_of_mem (hα k) (hp k) i j⟩
  have hqS : ∀ k, q k ∈ S := fun k i _ j _ =>
    ⟨(hq k).2.2.1 i j, le_one_of_mem (hα' k) (hq k) i j⟩
  obtain ⟨⟨ps, qs⟩, hmem, φ, hφ, hlim⟩ :=
    (hScomp.prod hScomp).tendsto_subseq (x := fun k => (p k, q k)) (fun k => ⟨hpS k, hqS k⟩)
  have hlp : Tendsto (fun k => p (φ k)) atTop (𝓝 ps) :=
    (continuous_fst.tendsto (ps, qs)).comp hlim
  have hlq : Tendsto (fun k => q (φ k)) atTop (𝓝 qs) :=
    (continuous_snd.tendsto (ps, qs)).comp hlim
  have hpc : ∀ i j, Tendsto (fun k => p (φ k) i j) atTop (𝓝 (ps i j)) := fun i j =>
    ((cont_coord i j).tendsto ps).comp hlp
  have hqc : ∀ i j, Tendsto (fun k => q (φ k) i j) atTop (𝓝 (qs i j)) := fun i j =>
    ((cont_coord i j).tendsto qs).comp hlq
  have hz : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hrow : ∀ i, ∑ j, ps i j = ∑ j, qs i j := by
    intro i
    have h1 : Tendsto (fun k => ∑ j, p (φ k) i j - ∑ j, q (φ k) i j) atTop
        (𝓝 (∑ j, ps i j - ∑ j, qs i j)) :=
      (tendsto_finset_sum _ fun j _ => hpc i j).sub (tendsto_finset_sum _ fun j _ => hqc i j)
    have h2 : Tendsto (fun k => ∑ j, p (φ k) i j - ∑ j, q (φ k) i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hz
      rw [(hp (φ k)).1 i, (hq (φ k)).1 i]
      have e1 : ‖α (φ k) i - α' (φ k) i‖ ≤ ‖α (φ k) - α' (φ k)‖ :=
        norm_le_pi_norm (α (φ k) - α' (φ k)) i
      have e2 : ‖α (φ k) - α' (φ k)‖ ≤
          ‖((α (φ k) - α' (φ k), β (φ k) - β' (φ k)) : (Fin n → ℝ) × (Fin n → ℝ))‖ :=
        norm_fst_le ((α (φ k) - α' (φ k), β (φ k) - β' (φ k)) : (Fin n → ℝ) × (Fin n → ℝ))
      exact (e1.trans e2).trans (hlt (φ k)).le
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hcol : ∀ j, ∑ i, ps i j = ∑ i, qs i j := by
    intro j
    have h1 : Tendsto (fun k => ∑ i, p (φ k) i j - ∑ i, q (φ k) i j) atTop
        (𝓝 (∑ i, ps i j - ∑ i, qs i j)) :=
      (tendsto_finset_sum _ fun i _ => hpc i j).sub (tendsto_finset_sum _ fun i _ => hqc i j)
    have h2 : Tendsto (fun k => ∑ i, p (φ k) i j - ∑ i, q (φ k) i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hz
      rw [(hp (φ k)).2.1 j, (hq (φ k)).2.1 j]
      have e1 : ‖β (φ k) j - β' (φ k) j‖ ≤ ‖β (φ k) - β' (φ k)‖ :=
        norm_le_pi_norm (β (φ k) - β' (φ k)) j
      have e2 : ‖β (φ k) - β' (φ k)‖ ≤
          ‖((α (φ k) - α' (φ k), β (φ k) - β' (φ k)) : (Fin n → ℝ) × (Fin n → ℝ))‖ :=
        norm_snd_le ((α (φ k) - α' (φ k), β (φ k) - β' (φ k)) : (Fin n → ℝ) × (Fin n → ℝ))
      exact (e1.trans e2).trans (hlt (φ k)).le
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hpsT : ps ∈ T x :=
    (isClosed_T x).mem_of_tendsto hlp (Eventually.of_forall fun k => mem_T_of_mem (hp (φ k)))
  have hqsT : qs ∈ T x :=
    (isClosed_T x).mem_of_tendsto hlq (Eventually.of_forall fun k => mem_T_of_mem (hq (φ k)))
  have hps01 : ∀ i j, ps i j ∈ Set.Icc (0 : ℝ) 1 := fun i j =>
    hmem.1 i (Set.mem_univ i) j (Set.mem_univ j)
  have hqs01 : ∀ i j, qs i j ∈ Set.Icc (0 : ℝ) 1 := fun i j =>
    hmem.2 i (Set.mem_univ i) j (Set.mem_univ j)
  have hC := Cc_nonneg c
  have hops : |obj c ps| ≤ Cc c := abs_obj_le c ps (fun i j => (hps01 i j).1) (fun i j => (hps01 i j).2)
  have hoqs : |obj c qs| ≤ Cc c := abs_obj_le c qs (fun i j => (hqs01 i j).1) (fun i j => (hqs01 i j).2)
  set η : ℝ := min 1 (ε / (8 * (Cc c + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηC : 2 * Cc c * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (8 * (Cc c + 1)) := min_le_right _ _
    have h2 : 2 * Cc c * η ≤ 2 * Cc c * (ε / (8 * (Cc c + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * Cc c * (ε / (8 * (Cc c + 1))) ≤ ε / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have E1 : ∀ᶠ k in atTop, ∀ i j, (1 - η) * qs i j ≤ q (φ k) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h0 : qs i j = 0
    · refine Eventually.of_forall fun k => ?_
      rw [h0, mul_zero]
      exact (hq (φ k)).2.2.1 i j
    · have hpos : 0 < qs i j := lt_of_le_of_ne (hqs01 i j).1 (Ne.symm h0)
      have hlt' : (1 - η) * qs i j < qs i j := by nlinarith
      exact ((hqc i j).eventually_const_lt hlt').mono fun k hk => hk.le
  have E2 : ∀ᶠ k in atTop, obj c qs - ε / 8 < obj c (q (φ k)) :=
    (((cont_obj c).tendsto qs).comp hlq).eventually_const_lt (by linarith)
  have E3 : ∀ᶠ k in atTop, obj c (p (φ k)) < obj c ps + ε / 8 :=
    (((cont_obj c).tendsto ps).comp hlp).eventually_lt_const (by linarith)
  obtain ⟨k, h1, h2, h3⟩ := (E1.and (E2.and E3)).exists
  set t : Fin n → Fin n → ℝ := fun i j => q (φ k) i j + (1 - η) * (ps i j - qs i j) with ht
  have htM : t ∈ M x (α' (φ k)) (β' (φ k)) := by
    refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i => ?_⟩
    · rw [ht]
      simp only
      rw [lin0 (q (φ k) i) (ps i) (qs i) (1 - η), hrow i, sub_self, mul_zero, add_zero]
      exact (hq (φ k)).1 i
    · rw [ht]
      simp only
      rw [lin0 (fun i => q (φ k) i j) (fun i => ps i j) (fun i => qs i j) (1 - η), hcol j,
        sub_self, mul_zero, add_zero]
      exact (hq (φ k)).2.1 j
    · rw [ht]
      simp only
      have a1 := h1 i j
      have a2 : 0 ≤ (1 - η) * ps i j := mul_nonneg (by linarith) (hps01 i j).1
      nlinarith
    · rw [ht]
      simp only
      rw [lin1 (q (φ k) i) (ps i) (qs i) x (1 - η), hpsT.2 i, hqsT.2 i, hrow i, sub_self,
        mul_zero, add_zero]
      exact (hq (φ k)).2.2.2 i
  have hPt : obj c t ≤ P x c (α' (φ k)) (β' (φ k)) := obj_le_P (hα' (φ k)) htM
  have hobjt : obj c t = obj c (q (φ k)) + (1 - η) * (obj c ps - obj c qs) :=
    obj_lin c (q (φ k)) ps qs (1 - η)
  have hgt' := hgt (φ k)
  have hpo := hpobj (φ k)
  have hdiff : obj c ps - obj c qs ≤ 2 * Cc c := by
    have a1 := le_abs_self (obj c ps)
    have a2 := neg_abs_le (obj c qs)
    linarith
  have hmul : η * (obj c ps - obj c qs) ≤ η * (2 * Cc c) := mul_le_mul_of_nonneg_left hdiff hη0.le
  nlinarith

theorem sol (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) :
    ∃ f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ f (0, 0) = 0 ∧
      ∀ α β α' β' : Fin n → ℝ, IsProb α → IsProb β → IsProb α' → IsProb β' →
        (M x α β).Nonempty → (M x α' β').Nonempty →
        |P x c α β - P x c α' β'| ≤ f (α - α', β - β') := by
  set B : ℝ := 2 * Cc c + 1 with hB
  have hC := Cc_nonneg c
  have hBpos : 0 < B := by positivity
  have hpow : ∀ k : ℕ, 0 < B * (1 / 2 : ℝ) ^ k := fun k => by positivity
  choose δ hδpos hδ using fun k : ℕ => UC x c (hpow k)
  have hsum : Summable fun k : ℕ => 2 * B * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left (2 * B)
  have hterm_nonneg : ∀ (z : (Fin n → ℝ) × (Fin n → ℝ)) (k : ℕ),
      0 ≤ 2 * B * (1 / 2 : ℝ) ^ k * min 1 (‖z‖ / δ k) := fun z k => by
    have : 0 ≤ min 1 (‖z‖ / δ k) := le_min zero_le_one (div_nonneg (norm_nonneg _) (hδpos k).le)
    positivity
  have hterm_le : ∀ (z : (Fin n → ℝ) × (Fin n → ℝ)) (k : ℕ),
      2 * B * (1 / 2 : ℝ) ^ k * min 1 (‖z‖ / δ k) ≤ 2 * B * (1 / 2 : ℝ) ^ k := fun z k => by
    have h1 : min 1 (‖z‖ / δ k) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * B * (1 / 2 : ℝ) ^ k := by positivity
    nlinarith
  have hsumz : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      Summable fun k : ℕ => 2 * B * (1 / 2 : ℝ) ^ k * min 1 (‖z‖ / δ k) := fun z =>
    Summable.of_nonneg_of_le (hterm_nonneg z) (hterm_le z) hsum
  refine ⟨fun z => ∑' k : ℕ, 2 * B * (1 / 2 : ℝ) ^ k * min 1 (‖z‖ / δ k), ?_, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun k => ?_) hsum (fun k z => ?_)
    · exact continuous_const.mul (continuous_const.min (continuous_norm.div_const _))
    · rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg z k)]
      exact hterm_le z k
  · exact fun z => tsum_nonneg (hterm_nonneg z)
  · have h0 : ((0 : Fin n → ℝ), (0 : Fin n → ℝ)) = 0 := rfl
    simp [h0]
  · intro α β α' β' hα hβ hα' hβ' hne hne'
    set z : (Fin n → ℝ) × (Fin n → ℝ) := (α - α', β - β') with hz
    have hzneg : ‖((α' - α, β' - β) : (Fin n → ℝ) × (Fin n → ℝ))‖ = ‖z‖ := by
      rw [← norm_neg]
      simp [hz]
    have habs : ∀ k, ‖z‖ < δ k → |P x c α β - P x c α' β'| ≤ B * (1 / 2 : ℝ) ^ k := by
      intro k hk
      rw [abs_le]
      constructor
      · have := hδ k α' β' α β hα' hα hne' hne (by rw [hzneg]; exact hk)
        linarith
      · exact hδ k α β α' β' hα hα' hne hne' hk
    have hB' : |P x c α β - P x c α' β'| ≤ 2 * B := by
      have a1 := abs_P_le (c := c) hα hne
      have a2 := abs_P_le (c := c) hα' hne'
      have a3 := abs_sub (P x c α β) (P x c α' β')
      linarith
    show |P x c α β - P x c α' β'| ≤ ∑' k : ℕ, 2 * B * (1 / 2 : ℝ) ^ k * min 1 (‖z‖ / δ k)
    by_cases hall : ∀ k, ‖z‖ < δ k
    · have h0 : |P x c α β - P x c α' β'| ≤ 0 := by
        have hlim : Tendsto (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).const_mul B
          simpa using this
        exact ge_of_tendsto' hlim (fun k => habs k (hall k))
      exact h0.trans (tsum_nonneg (hterm_nonneg z))
    · push_neg at hall
      classical
      have hk0 : δ (Nat.find hall) ≤ ‖z‖ := Nat.find_spec hall
      have hmin : min 1 (‖z‖ / δ (Nat.find hall)) = 1 :=
        min_eq_left ((one_le_div (hδpos _)).mpr hk0)
      have hle := (hsumz z).le_tsum (Nat.find hall) (fun j _ => hterm_nonneg z j)
      rw [hmin, mul_one] at hle
      refine le_trans ?_ hle
      rcases Nat.eq_zero_or_pos (Nat.find hall) with h0 | hpos
      · rw [h0]
        simpa using hB'
      · obtain ⟨m, hm⟩ : ∃ m, Nat.find hall = m + 1 := ⟨Nat.find hall - 1, by omega⟩
        have hmlt : ‖z‖ < δ m := by
          by_contra hcon
          exact Nat.find_min hall (show m < Nat.find hall by omega) (not_lt.mp hcon)
        have h5 := habs m hmlt
        rw [hm, pow_succ]
        calc |P x c α β - P x c α' β'| ≤ B * (1 / 2 : ℝ) ^ m := h5
          _ = 2 * B * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by ring

end OMA.MO255240

theorem OMA.solution : type_of% @OMA.S_mo_255240.main := by
  intro n x c _
  exact OMA.MO255240.sol x c
