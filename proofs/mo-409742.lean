import OMAStatements.S_mo_409742
import Mathlib

open scoped unitInterval
open Topology Set Function Metric

namespace ThetaDisproof

/-- The three arc heights `-1, 0, 1` for the theta graph. -/
def arcHeight (j : Fin 3) : ℝ := (j : ℝ) - 1

/-- The `j`-th edge parametrization on `[0, 1]`. -/
def edge (j : Fin 3) (t : ℝ) : ℝ × ℝ := (t, arcHeight j * t * (1 - t))

/-- The closed `j`-th edge as a subset of `ℝ × ℝ`. -/
def closedEdge (j : Fin 3) : Set (ℝ × ℝ) := edge j '' Icc 0 1

/-- The theta graph as a subspace of `ℝ × ℝ`. -/
def ThetaSet : Set (ℝ × ℝ) := ⋃ j : Fin 3, closedEdge j

abbrev Theta : Type := ThetaSet

lemma edge_zero (j : Fin 3) : edge j 0 = (0, 0) := by
  simp [edge]

lemma edge_one (j : Fin 3) : edge j 1 = (1, 0) := by
  simp [edge]

lemma continuous_edge (j : Fin 3) : Continuous (edge j) := by
  unfold edge
  fun_prop

lemma isCompact_closedEdge (j : Fin 3) : IsCompact (closedEdge j) :=
  isCompact_Icc.image (continuous_edge j)

lemma isClosed_closedEdge (j : Fin 3) : IsClosed (closedEdge j) :=
  (isCompact_closedEdge j).isClosed

lemma isCompact_thetaSet : IsCompact ThetaSet :=
  isCompact_iUnion isCompact_closedEdge

lemma mem_theta_of_edge (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edge j t ∈ ThetaSet :=
  mem_iUnion.mpr ⟨j, t, ht, rfl⟩

lemma a_mem : ((0 : ℝ), (0 : ℝ)) ∈ ThetaSet := by
  rw [← edge_zero 0]
  exact mem_theta_of_edge 0 ⟨le_rfl, zero_le_one⟩

lemma b_mem : ((1 : ℝ), (0 : ℝ)) ∈ ThetaSet := by
  rw [← edge_one 0]
  exact mem_theta_of_edge 0 ⟨zero_le_one, le_rfl⟩

def ptA : Theta := ⟨(0, 0), a_mem⟩
def ptB : Theta := ⟨(1, 0), b_mem⟩

lemma ptA_ne_ptB : ptA ≠ ptB := by
  intro h
  have := congrArg (fun p : Theta => p.1.1) h
  norm_num [ptA, ptB] at this

lemma arcHeight_injective : Injective arcHeight := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [arcHeight] at h

lemma mem_theta_fst_mem_Icc (p : Theta) : p.1.1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, t, ht, h⟩ := mem_iUnion.mp p.2
  have := congrArg Prod.fst h
  simp only [edge] at this
  rwa [← this]

lemma mem_theta_snd_eq (p : Theta) :
    ∃ j : Fin 3, p.1 = edge j p.1.1 := by
  obtain ⟨j, t, _, h⟩ := mem_iUnion.mp p.2
  refine ⟨j, ?_⟩
  have h1 : t = p.1.1 := by
    have := congrArg Prod.fst h
    simpa [edge] using this
  rw [h1] at h
  exact h.symm

lemma edge_eq_imp_mem (j : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {k : Fin 3} {s : ℝ} (heq : edge k s = edge j t) : k = j ∧ s = t := by
  have hs : s = t := by simpa [edge] using congrArg Prod.fst heq
  subst hs
  have hpos : 0 < s * (1 - s) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have h2 : arcHeight k * (s * (1 - s)) = arcHeight j * (s * (1 - s)) := by
    have := congrArg Prod.snd heq
    simpa [edge, mul_assoc] using this
  have h3 : arcHeight k = arcHeight j := mul_right_cancel₀ hpos.ne' h2
  exact ⟨arcHeight_injective h3, rfl⟩

lemma isConnected_thetaSet : IsConnected ThetaSet := by
  refine ⟨⟨(0, 0), a_mem⟩, ?_⟩
  have h_edge : ∀ j : Fin 3, IsConnected (closedEdge j) := fun j =>
    (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image (edge j) (continuous_edge j).continuousOn
  have h_union : IsConnected (closedEdge 0 ∪ closedEdge 1 ∪ closedEdge 2) := by
    refine IsConnected.union ?_ ?_ (h_edge 2)
    · exact ⟨(0, 0), Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, edge_zero 0⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, edge_zero 2⟩⟩
    · refine IsConnected.union ?_ (h_edge 0) (h_edge 1)
      exact ⟨(0, 0), ⟨0, ⟨le_rfl, zero_le_one⟩, edge_zero 0⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, edge_zero 1⟩⟩
  have heq : ThetaSet = closedEdge 0 ∪ closedEdge 1 ∪ closedEdge 2 := by
    ext x
    simp only [ThetaSet, mem_iUnion, mem_union]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [heq]
  exact h_union.isPreconnected

instance : CompactSpace Theta := isCompact_iff_compactSpace.mp isCompact_thetaSet
instance : ConnectedSpace Theta := isConnected_iff_connectedSpace.mp isConnected_thetaSet

/-- Characteristic map for the two 0-cells (`ptA`, `ptB`). -/
def char0 (i : Fin 2) : PartialEquiv (Fin 0 → ℝ) Theta where
  toFun _ := if i = 0 then ptA else ptB
  invFun _ := Fin.elim0
  source := ball 0 1
  target := {if i = 0 then ptA else ptB}
  map_source' _ _ := mem_singleton _
  map_target' _ _ := by
    rw [Metric.mem_ball]
    have : (Fin.elim0 : Fin 0 → ℝ) = 0 := funext fun j => Fin.elim0 j
    simp [this]
  left_inv' _ _ := funext fun j => Fin.elim0 j
  right_inv' y hy := by
    simp only [mem_singleton_iff] at hy
    exact hy.symm

/-- Characteristic map for the three 1-cells (edges). -/
noncomputable def char1 (j : Fin 3) : PartialEquiv (Fin 1 → ℝ) Theta where
  toFun v :=
    if h : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 then
      ⟨edge j ((v 0 + 1) / 2), mem_theta_of_edge j h⟩
    else ptA
  invFun p _ := 2 * p.1.1 - 1
  source := ball 0 1
  target := (fun p : Theta => p.1) ⁻¹' (edge j '' Ioo 0 1)
  map_source' v hv := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    have h0 : |v 0| < 1 := by
      have := lt_of_le_of_lt (norm_le_pi_norm v 0) hv
      simpa [Real.norm_eq_abs] using this
    rw [abs_lt] at h0
    have hmem : (v 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
    have hmem' : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    simp only [mem_preimage, dif_pos hmem']
    exact ⟨(v 0 + 1) / 2, hmem, rfl⟩
  map_target' p hp := by
    obtain ⟨t, ht, h⟩ := hp
    have hp1 : p.1.1 = t := by simpa [edge] using congrArg Prod.fst h.symm
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro i
    fin_cases i
    rw [Real.norm_eq_abs, hp1, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  left_inv' v hv := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    have h0 : |v 0| < 1 := by
      have := lt_of_le_of_lt (norm_le_pi_norm v 0) hv
      simpa [Real.norm_eq_abs] using this
    rw [abs_lt] at h0
    have hmem' : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    ext i
    fin_cases i
    change 2 * ((if h : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 then
      (⟨edge j ((v 0 + 1) / 2), mem_theta_of_edge j h⟩ : Theta) else ptA).1.1) - 1 = v 0
    rw [dif_pos hmem']
    change 2 * ((v 0 + 1) / 2) - 1 = v 0
    ring
  right_inv' p hp := by
    obtain ⟨t, ht, h⟩ := hp
    have hp1 : p.1.1 = t := by simpa [edge] using congrArg Prod.fst h.symm
    have hcalc : (2 * p.1.1 - 1 + 1) / 2 = t := by linarith
    have hmem' : (2 * p.1.1 - 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [hcalc]; exact Ioo_subset_Icc_self ht
    apply Subtype.ext
    change (if h : (2 * p.1.1 - 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 then
      (⟨edge j ((2 * p.1.1 - 1 + 1) / 2), mem_theta_of_edge j h⟩ : Theta) else ptA).1 = p.1
    rw [dif_pos hmem']
    change edge j ((2 * p.1.1 - 1 + 1) / 2) = p.1
    rw [hcalc, h]

def thetaCell (n : ℕ) : Type :=
  match n with
  | 0 => Fin 2
  | 1 => Fin 3
  | _ + 2 => PEmpty

noncomputable def thetaMap : (n : ℕ) → thetaCell n → PartialEquiv (Fin n → ℝ) Theta
  | 0, i => char0 i
  | 1, j => char1 j
  | _ + 2, e => PEmpty.elim e

lemma char1_val_of_mem_closedBall (j : Fin 3) {v : Fin 1 → ℝ} (hv : v ∈ closedBall 0 1) :
    (char1 j v).1 = edge j ((v 0 + 1) / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have h0 : |v 0| ≤ 1 := by
    have := le_trans (norm_le_pi_norm v 0) hv
    simpa [Real.norm_eq_abs] using this
  have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rw [abs_le] at h0; constructor <;> linarith
  change (if h : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 then
    (⟨edge j ((v 0 + 1) / 2), mem_theta_of_edge j h⟩ : Theta) else ptA).1 = _
  rw [dif_pos hmem]

noncomputable instance cwTheta : CWComplex (Set.univ : Set Theta) where
  cell := thetaCell
  map := thetaMap
  source_eq n i := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact PEmpty.elim i
  continuousOn n i := by
    match n with
    | 0 => exact continuous_const.continuousOn
    | 1 =>
      let hi : Fin 3 := i
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk ?_ _
      have heq : (fun w : closedBall (0 : Fin 1 → ℝ) 1 => (thetaMap 1 i w.1).1) =
          fun w => edge hi ((w.1 0 + 1) / 2) :=
        funext fun w => char1_val_of_mem_closedBall i w.2
      have hc : Continuous fun w : closedBall (0 : Fin 1 → ℝ) 1 => edge hi ((w.1 0 + 1) / 2) :=
        (continuous_edge hi).comp
          (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).add continuous_const |>.div_const 2)
      exact hc.congr fun w => (congrFun heq w).symm
    | _ + 2 => exact PEmpty.elim i
  continuousOn_symm n i := by
    match n with
    | 0 => exact continuous_const.continuousOn
    | 1 =>
      refine Continuous.continuousOn ?_
      refine continuous_pi fun _ => ?_
      exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).sub continuous_const
    | _ + 2 => exact PEmpty.elim i
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    change Disjoint (thetaMap n₁ i₁ '' ball 0 1) (thetaMap n₂ i₂ '' ball 0 1)
    rw [Set.disjoint_left]
    rintro p hp₁ hp₂
    match n₁, i₁, n₂, i₂ with
    | 0, i₁, 0, i₂ =>
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      dsimp only [thetaCell] at i₁ i₂
      simp only [thetaMap, char0, PartialEquiv.coe_mk] at h
      have hij : i₁ ≠ i₂ := fun heq => hne (by subst heq; rfl)
      fin_cases i₁ <;> fin_cases i₂
      · exact hij rfl
      · exact ptA_ne_ptB h.symm
      · exact ptA_ne_ptB h
      · exact hij rfl
    | 0, i₁, 1, j₂ =>
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨v, hv, h⟩ := hp₂
      dsimp only [thetaCell] at i₁
      have hvb : v ∈ ball (0 : Fin 1 → ℝ) 1 := hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have h0 : |v 0| < 1 := by
        have := lt_of_le_of_lt (norm_le_pi_norm v 0) hv
        simpa [Real.norm_eq_abs] using this
      rw [abs_lt] at h0
      have hmem : (v 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
      have hfst := congrArg (fun q : Theta => q.1.1) h
      rw [show (thetaMap 1 j₂ v).1 = edge j₂ ((v 0 + 1) / 2) from
        char1_val_of_mem_closedBall j₂ (ball_subset_closedBall hvb)] at hfst
      change ((v 0 + 1) / 2) = (if i₁ = 0 then ptA else ptB).1.1 at hfst
      fin_cases i₁ <;> simp [ptA, ptB] at hfst <;> linarith [hmem.1, hmem.2]
    | 1, j₁, 0, i₂ =>
      obtain ⟨v, hv, h⟩ := hp₁
      obtain ⟨_, _, rfl⟩ := hp₂
      dsimp only [thetaCell] at i₂
      have hvb : v ∈ ball (0 : Fin 1 → ℝ) 1 := hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have h0 : |v 0| < 1 := by
        have := lt_of_le_of_lt (norm_le_pi_norm v 0) hv
        simpa [Real.norm_eq_abs] using this
      rw [abs_lt] at h0
      have hmem : (v 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
      have hfst := congrArg (fun q : Theta => q.1.1) h
      rw [show (thetaMap 1 j₁ v).1 = edge j₁ ((v 0 + 1) / 2) from
        char1_val_of_mem_closedBall j₁ (ball_subset_closedBall hvb)] at hfst
      change ((v 0 + 1) / 2) = (if i₂ = 0 then ptA else ptB).1.1 at hfst
      fin_cases i₂ <;> simp [ptA, ptB] at hfst <;> linarith [hmem.1, hmem.2]
    | 1, j₁, 1, j₂ =>
      obtain ⟨v₁, hv₁, h₁⟩ := hp₁
      obtain ⟨v₂, hv₂, h₂⟩ := hp₂
      have hm₂ : (v₂ 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hv₂
        have h0 : |v₂ 0| < 1 := by
          have := lt_of_le_of_lt (norm_le_pi_norm v₂ 0) hv₂
          simpa [Real.norm_eq_abs] using this
        rw [abs_lt] at h0; constructor <;> linarith
      have heq := congrArg Subtype.val (h₁.trans h₂.symm)
      rw [show (thetaMap 1 j₁ v₁).1 = edge j₁ ((v₁ 0 + 1) / 2) from
            char1_val_of_mem_closedBall j₁ (ball_subset_closedBall hv₁),
          show (thetaMap 1 j₂ v₂).1 = edge j₂ ((v₂ 0 + 1) / 2) from
            char1_val_of_mem_closedBall j₂ (ball_subset_closedBall hv₂)] at heq
      have hjk := (edge_eq_imp_mem j₂ hm₂ heq).1
      exact hne (by subst hjk; rfl)
    | _ + 2, e, _, _ => exact PEmpty.elim e
    | _, _, _ + 2, e => exact PEmpty.elim e
  mapsTo' n i := by
    match n with
    | 0 =>
      refine ⟨fun _ => ∅, fun v hv => ?_⟩
      exfalso
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have : v = 0 := funext fun j => Fin.elim0 j
      rw [this, norm_zero] at hv
      norm_num at hv
    | 1 =>
      refine ⟨fun m => match m with | 0 => (Finset.univ : Finset (Fin 2)) | _ + 1 => ∅, fun v hv => ?_⟩
      have hvs : v ∈ sphere (0 : Fin 1 → ℝ) 1 := hv
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have habs : |v 0| = 1 := by
        have hle : |v 0| ≤ 1 := by
          have := norm_le_pi_norm v 0
          rw [hv, Real.norm_eq_abs] at this; exact this
        by_contra hne
        have hpi : ‖v‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun k => by
          fin_cases k; simpa [Real.norm_eq_abs] using lt_of_le_of_ne hle hne
        linarith
      have hval : (thetaMap 1 i v).1 = edge i ((v 0 + 1) / 2) :=
        char1_val_of_mem_closedBall i (sphere_subset_closedBall hvs)
      rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
      · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨zero_lt_one,
          mem_iUnion.mpr ⟨(1 : Fin 2), mem_iUnion.mpr ⟨Finset.mem_univ (α := Fin 2) 1, 0, ?_, ?_⟩⟩⟩⟩
        · simp [Metric.mem_closedBall]
        · apply Subtype.ext; rw [hval, h1]; norm_num [thetaMap, char0, ptB, edge_one]
          exact (edge_one i).symm
      · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨zero_lt_one,
          mem_iUnion.mpr ⟨(0 : Fin 2), mem_iUnion.mpr ⟨Finset.mem_univ (α := Fin 2) 0, 0, ?_, ?_⟩⟩⟩⟩
        · simp [Metric.mem_closedBall]
        · apply Subtype.ext; rw [hval, h1]; norm_num [thetaMap, char0, ptA, edge_zero]
          exact (edge_zero i).symm
    | _ + 2 => exact PEmpty.elim i
  closed' A _ hA := by
    have hcov : ∀ p : Theta, ∃ j : Fin 3, p ∈ thetaMap 1 j '' closedBall 0 1 := by
      intro p
      obtain ⟨j, t, ht, hp⟩ := mem_iUnion.mp p.2
      refine ⟨j, fun _ => 2 * t - 1, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; fin_cases k; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
      · apply Subtype.ext
        rw [show (thetaMap 1 j (fun _ => 2 * t - 1)).1 = edge j (((2 * t - 1) + 1) / 2) from
          char1_val_of_mem_closedBall j (by
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
            intro k; fin_cases k; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2])]
        have hcalc : (2 * t - 1 + 1) / 2 = t := by ring
        rw [hcalc, hp]
    have hEq : A = ⋃ j : Fin 3, A ∩ thetaMap 1 j '' closedBall 0 1 := by
      ext p
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hp => let ⟨j, hj⟩ := hcov p; ⟨j, hp, hj⟩, fun ⟨_, hp, _⟩ => hp⟩
    rw [hEq]
    exact isClosed_iUnion_of_finite fun j => hA 1 j
  union' := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, t, ht, hp⟩ := mem_iUnion.mp p.2
    have hmem : (fun _ : Fin 1 => 2 * t - 1) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; fin_cases k; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
    refine ⟨1, j, fun _ => 2 * t - 1, hmem, ?_⟩
    apply Subtype.ext
    rw [show (thetaMap 1 j (fun _ => 2 * t - 1)).1 = edge j (((2 * t - 1) + 1) / 2) from
      char1_val_of_mem_closedBall j hmem]
    have hcalc : (2 * t - 1 + 1) / 2 = t := by ring
    rw [hcalc, hp]

lemma finite_cells_theta : Finite (Σ n, Topology.CWComplex.cell (Set.univ : Set Theta) n) := by
  let f : Fin 2 ⊕ Fin 3 → Σ n, thetaCell n :=
    Sum.elim (fun i => ⟨0, i⟩) (fun j => ⟨1, j⟩)
  refine Finite.of_surjective f ?_
  rintro ⟨n, c⟩
  match n with
  | 0 => exact ⟨Sum.inl c, rfl⟩
  | 1 => exact ⟨Sum.inr c, rfl⟩
  | _ + 2 => exact PEmpty.elim c

lemma cwFinite_theta : Topology.CWComplex.Finite (Set.univ : Set Theta) :=
  Topology.RelCWComplex.finite_of_finite_cells finite_cells_theta

/-- Local 3-branching property (topological invariant). -/
def HasThreeBranches {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∀ W : Set X, IsOpen W → x ∈ W → W ⊆ V →
      ∃ f : (W \ {x} : Set X) → Fin 3, Continuous f ∧ Surjective f

lemma hasThreeBranches_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (h : HasThreeBranches x) : HasThreeBranches (e x) := by
  obtain ⟨V, hVo, hxV, hV⟩ := h
  refine ⟨e '' V, e.isOpenMap V hVo, ⟨x, hxV, rfl⟩, fun W hWo hxW hWV => ?_⟩
  let W' : Set X := e ⁻¹' W
  have hW'o : IsOpen W' := hWo.preimage e.continuous
  have hW'V : W' ⊆ V := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hWV hz
    rwa [← e.injective hwe]
  obtain ⟨f, hf_cont, hf_surj⟩ := hV W' hW'o hxW hW'V
  let g : (W \ {e x} : Set Y) → (W' \ {x} : Set X) := fun y =>
    ⟨e.symm y.1, by
      refine ⟨by simpa [W'] using y.2.1, fun heq => y.2.2 ?_⟩
      simpa using congrArg e heq⟩
  have hg_cont : Continuous g := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨f ∘ g, hf_cont.comp hg_cont, fun k => ?_⟩
  obtain ⟨z, rfl⟩ := hf_surj k
  refine ⟨⟨e z.1, z.2.1, fun heq => z.2.2 (e.injective heq)⟩, ?_⟩
  change f (g ⟨e z.1, _⟩) = f z
  have hgz : g ⟨e z.1, z.2.1, fun heq => z.2.2 (e.injective heq)⟩ = z :=
    Subtype.ext (e.symm_apply_apply z.1)
  exact congrArg f hgz

lemma edge_snd_sign (j : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (j = 0 → (edge j t).2 < 0) ∧
    (j = 1 → (edge j t).2 = 0) ∧
    (j = 2 → 0 < (edge j t).2) := by
  have hp : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp only [edge, arcHeight]; norm_num; linarith
  · rintro rfl; simp [edge, arcHeight]
  · rintro rfl; simp only [edge, arcHeight]; norm_num; linarith

lemma hasThreeBranches_ptA : HasThreeBranches ptA := by
  refine ⟨{p : Theta | p.1.1 < 1 / 2},
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const,
    by norm_num [ptA], fun W hWo hxW hWV => ?_⟩
  let cls : (W \ {ptA} : Set Theta) → Fin 3 := fun p =>
    if p.1.1.2 < 0 then 0 else if p.1.1.2 = 0 then 1 else 2
  have hpos_fst : ∀ p : (W \ {ptA} : Set Theta), p.1.1.1 ∈ Ioo (0 : ℝ) 1 := by
    intro p
    have hI := mem_theta_fst_mem_Icc p.1
    have hlt : p.1.1.1 < 1 / 2 := hWV p.2.1
    have hne : p.1.1.1 ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := mem_theta_snd_eq p.1
      rw [h0, edge_zero] at hj
      exact p.2.2 (Subtype.ext hj)
    exact ⟨lt_of_le_of_ne hI.1 hne.symm, by linarith⟩
  have hcls_of_edge : ∀ (j : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
      (hm : (⟨edge j t, mem_theta_of_edge j (Ioo_subset_Icc_self ht)⟩ : Theta) ∈ W \ {ptA}),
      cls ⟨⟨edge j t, mem_theta_of_edge j (Ioo_subset_Icc_self ht)⟩, hm⟩ = j := by
    intro j t ht hm
    have hp : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    fin_cases j
    · have hlt : (edge 0 t).2 < 0 := by simp only [edge, arcHeight]; norm_num; linarith
      change (if (edge 0 t).2 < 0 then (0 : Fin 3) else if (edge 0 t).2 = 0 then 1 else 2) = 0
      exact if_pos hlt
    · have hz : (edge 1 t).2 = 0 := by simp [edge, arcHeight]
      change (if (edge 1 t).2 < 0 then (0 : Fin 3) else if (edge 1 t).2 = 0 then 1 else 2) = 1
      rw [if_neg (by rw [hz]; exact lt_irrefl 0), if_pos hz]
    · have hgt : 0 < (edge 2 t).2 := by simp only [edge, arcHeight]; norm_num; linarith
      change (if (edge 2 t).2 < 0 then (0 : Fin 3) else if (edge 2 t).2 = 0 then 1 else 2) = 2
      rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne']
  refine ⟨cls, ?_, ?_⟩
  · have hsnd_cont : Continuous fun q : (W \ {ptA} : Set Theta) => q.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hopen : ∀ k : Fin 3, IsOpen (cls ⁻¹' {k}) := by
      intro k
      fin_cases k
      · have heq : cls ⁻¹' {(0 : Fin 3)} = {q | q.1.1.2 < 0} := by
          ext q
          change (if q.1.1.2 < 0 then (0 : Fin 3) else if q.1.1.2 = 0 then 1 else 2) = 0 ↔ q.1.1.2 < 0
          split_ifs with h1 h2
          · exact ⟨fun _ => h1, fun _ => rfl⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
        exact heq ▸ isOpen_lt hsnd_cont continuous_const
      · have heq : cls ⁻¹' {(1 : Fin 3)} = {q | |q.1.1.2| < q.1.1.1 * (1 - q.1.1.1) / 2} := by
          ext q
          obtain ⟨kq, hkq⟩ := mem_theta_snd_eq q.1
          have htq := hpos_fst q
          have hpq : 0 < q.1.1.1 * (1 - q.1.1.1) := mul_pos htq.1 (sub_pos.mpr htq.2)
          have hsq := edge_snd_sign kq htq
          change (if q.1.1.2 < 0 then (0 : Fin 3) else if q.1.1.2 = 0 then 1 else 2) = 1 ↔
            |q.1.1.2| < q.1.1.1 * (1 - q.1.1.1) / 2
          fin_cases kq
          · have hlt : q.1.1.2 < 0 := by rw [hkq]; exact hsq.1 rfl
            have hval : q.1.1.2 = -(q.1.1.1 * (1 - q.1.1.1)) := by
              rw [hkq]; simp [edge, arcHeight]
            rw [if_pos hlt, hval, abs_neg, abs_of_pos hpq]
            exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
          · have heqz : q.1.1.2 = 0 := by rw [hkq]; exact hsq.2.1 rfl
            rw [heqz, if_neg (lt_irrefl _), if_pos rfl, abs_zero]
            exact ⟨fun _ => by linarith, fun _ => rfl⟩
          · have hgt : 0 < q.1.1.2 := by rw [hkq]; exact hsq.2.2 rfl
            have hval : q.1.1.2 = q.1.1.1 * (1 - q.1.1.1) := by
              rw [hkq]; simp [edge, arcHeight]; norm_num
            rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne', hval, abs_of_pos hpq]
            exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
        exact heq ▸ isOpen_lt (continuous_abs.comp hsnd_cont) (by fun_prop)
      · have heq : cls ⁻¹' {(2 : Fin 3)} = {q | 0 < q.1.1.2} := by
          ext q
          change (if q.1.1.2 < 0 then (0 : Fin 3) else if q.1.1.2 = 0 then 1 else 2) = 2 ↔ 0 < q.1.1.2
          split_ifs with h1 h2
          · exact ⟨fun h => absurd h (by decide), fun h => absurd (lt_trans h1 h) (lt_irrefl _)⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 h.ne'⟩
          · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), fun _ => rfl⟩
        exact heq ▸ isOpen_lt continuous_const hsnd_cont
    exact continuous_discrete_rng.mpr hopen
  · intro j
    have hcont_e : Continuous fun t : Icc (0 : ℝ) 1 =>
        (⟨edge j t.1, mem_theta_of_edge j t.2⟩ : Theta) :=
      ((continuous_edge j).comp continuous_subtype_val).subtype_mk _
    have hpre : IsOpen ((fun t : Icc (0 : ℝ) 1 =>
        (⟨edge j t.1, mem_theta_of_edge j t.2⟩ : Theta)) ⁻¹' W) := hWo.preimage hcont_e
    have h0mem : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈
        (fun t : Icc (0 : ℝ) 1 => (⟨edge j t.1, mem_theta_of_edge j t.2⟩ : Theta)) ⁻¹' W := by
      change (⟨edge j 0, mem_theta_of_edge j ⟨le_rfl, zero_le_one⟩⟩ : Theta) ∈ W
      have : (⟨edge j 0, mem_theta_of_edge j ⟨le_rfl, zero_le_one⟩⟩ : Theta) = ptA :=
        Subtype.ext (edge_zero j)
      rwa [this]
    rw [Metric.isOpen_iff] at hpre
    obtain ⟨δ, hδ, hball⟩ := hpre _ h0mem
    let t₀ : ℝ := min (δ / 2) (1 / 4)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_lt1⟩
    have ht₀_ball : (⟨t₀, Ioo_subset_Icc_self ht₀_Ioo⟩ : Icc (0 : ℝ) 1) ∈
        ball (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) δ := by
      rw [Metric.mem_ball]
      change dist t₀ 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have ht₀_W : (⟨edge j t₀, mem_theta_of_edge j (Ioo_subset_Icc_self ht₀_Ioo)⟩ : Theta) ∈ W :=
      hball ht₀_ball
    have ht₀_ne : (⟨edge j t₀, mem_theta_of_edge j (Ioo_subset_Icc_self ht₀_Ioo)⟩ : Theta) ≠ ptA := by
      intro h
      have := congrArg (fun q : Theta => q.1.1) h
      simp [edge, ptA] at this
      linarith
    exact ⟨⟨_, ht₀_W, ht₀_ne⟩, hcls_of_edge j ht₀_Ioo ⟨ht₀_W, ht₀_ne⟩⟩

lemma hasThreeBranches_ptB : HasThreeBranches ptB := by
  have hmem_flip : ∀ p : Theta, ((1 - p.1.1, p.1.2) : ℝ × ℝ) ∈ ThetaSet := fun p => by
    obtain ⟨j, t, ht, hp⟩ := mem_iUnion.mp p.2
    refine mem_iUnion.mpr ⟨j, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [← hp]; simp only [edge]; congr 1; ring
  let flip : Theta ≃ₜ Theta :=
    { toFun := fun p => ⟨(1 - p.1.1, p.1.2), hmem_flip p⟩
      invFun := fun p => ⟨(1 - p.1.1, p.1.2), hmem_flip p⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun p => Subtype.ext (by simp)
      continuous_toFun :=
        ((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  have hB : flip ptA = ptB := Subtype.ext (by simp [flip, ptA, ptB])
  rw [← hB]
  exact hasThreeBranches_homeomorph flip hasThreeBranches_ptA

lemma int_coe_addCircle_eq_zero (m : ℤ) : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

lemma coe_addCircle_ne_zero_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : AddCircle (1 : ℝ)) ≠ 0 := by
  intro ht0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ht0
  simp at hk
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [ht.1] : (0 : ℝ) < k)
  have hk1 : k < 1 := by exact_mod_cast (by linarith [ht.2] : (k : ℝ) < 1)
  omega

/-- On a bouquet of `n` circles, no non-basepoint has `HasThreeBranches`. -/
lemma not_hasThreeBranches_bouquet_of_ne (n : ℕ) {x : OMA.S_mo_409742.Bouquet n}
    (hx : x ≠ Quotient.mk _ (Sum.inl ())) : ¬ HasThreeBranches x := by
  intro ⟨V, hVo, hxV, hV⟩
  rcases Quotient.exists_rep x with ⟨rep, rfl⟩
  cases rep with
  | inl u => exact hx rfl
  | inr p =>
    obtain ⟨i, θ⟩ := p
    have hθ : θ ≠ 0 := fun h0 => hx <| Quotient.sound <| Or.inr ⟨h0, trivial⟩
    let ι : ℝ → OMA.S_mo_409742.Bouquet n := fun t => Quotient.mk _ (Sum.inr (i, (t : AddCircle (1 : ℝ))))
    have hι_cont : Continuous ι :=
      continuous_quotient_mk'.comp (continuous_inr.comp (continuous_const.prodMk continuous_quotient_mk'))
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective θ
    set s₀ : ℝ := t₀ - ⌊t₀⌋
    have ht₀_int : s₀ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, by linarith [Int.lt_floor_add_one t₀]⟩
      by_contra hle; push Not at hle
      have heq : t₀ = (⌊t₀⌋ : ℝ) := le_antisymm (by linarith) (Int.floor_le t₀)
      apply hθ
      rw [← ht₀, heq]
      exact int_coe_addCircle_eq_zero ⌊t₀⌋
    have hι_s₀ : ι s₀ = Quotient.mk _ (Sum.inr (i, θ)) := by
      change Quotient.mk _ (Sum.inr (i, ((t₀ - ⌊t₀⌋ : ℝ) : AddCircle (1 : ℝ)))) = _
      rw [← ht₀]
      congr 2
      have hsub : ((t₀ - (⌊t₀⌋ : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          (t₀ : AddCircle (1 : ℝ)) - ((⌊t₀⌋ : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [hsub, int_coe_addCircle_eq_zero ⌊t₀⌋, sub_zero]
    have hpreV : IsOpen (ι ⁻¹' V) := hVo.preimage hι_cont
    have hs₀_preV : s₀ ∈ ι ⁻¹' V := by simpa [hι_s₀] using hxV
    rw [Metric.isOpen_iff] at hpreV
    obtain ⟨ε₁, hε₁, hball⟩ := hpreV s₀ hs₀_preV
    let ε : ℝ := min ε₁ (min s₀ (1 - s₀))
    have hε : 0 < ε := lt_min hε₁ (lt_min ht₀_int.1 (sub_pos.mpr ht₀_int.2))
    let W : Set (OMA.S_mo_409742.Bouquet n) := ι '' Ioo (s₀ - ε) (s₀ + ε)
    have hsub_Ioo : Ioo (s₀ - ε) (s₀ + ε) ⊆ Ioo (0 : ℝ) 1 := fun u hu => by
      have h1 : ε ≤ s₀ := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : ε ≤ 1 - s₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hW_sub_V : W ⊆ V := by
      rintro _ ⟨u, hu, rfl⟩
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : ε ≤ ε₁ := min_le_left _ _
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hW_open : IsOpen W := by
      have hpre_eq : Quotient.mk (OMA.S_mo_409742.bouquetSetoid n) ⁻¹' W =
          Sum.inr '' ({i} ×ˢ (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (s₀ - ε) (s₀ + ε))) := by
        ext z
        cases z with
        | inl u =>
          simp only [mem_preimage, W, mem_image, mem_prod, mem_singleton_iff,
            reduceCtorEq, and_false, exists_false, iff_false, not_exists, not_and]
          intro t ht heq
          rcases Quotient.exact heq with h | ⟨ht0, _⟩
          · exact Sum.inr_ne_inl h
          · exact coe_addCircle_ne_zero_of_Ioo (hsub_Ioo ht) ht0
        | inr q =>
          obtain ⟨j, φ⟩ := q
          constructor
          · rintro ⟨t, ht, heq⟩
            have ht_ne0 := coe_addCircle_ne_zero_of_Ioo (hsub_Ioo ht)
            rcases Quotient.exact heq with h | ⟨h0, _⟩
            · have hinj := Sum.inr.inj h
              have hji : j = i := (Prod.ext_iff.mp hinj).1.symm
              have hφ : φ = (t : AddCircle (1 : ℝ)) := (Prod.ext_iff.mp hinj).2.symm
              exact ⟨(j, φ), ⟨hji, t, ht, hφ.symm⟩, rfl⟩
            · exact absurd h0 ht_ne0
          · rintro ⟨⟨j', φ'⟩, ⟨hj', t, ht, hφ'⟩, heq⟩
            have hinj := Sum.inr.inj heq
            have h1 : j' = j := (Prod.ext_iff.mp hinj).1
            have h2 : φ' = φ := (Prod.ext_iff.mp hinj).2
            subst h1 h2 hj' hφ'
            exact ⟨t, ht, rfl⟩
      have hopen_coe : IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (s₀ - ε) (s₀ + ε)) :=
        (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap _ isOpen_Ioo
      have hopen_pre : IsOpen (Quotient.mk (OMA.S_mo_409742.bouquetSetoid n) ⁻¹' W) := by
        rw [hpre_eq]; exact isOpenMap_inr _ ((isOpen_discrete _).prod hopen_coe)
      rw [isOpen_coinduced]
      exact hopen_pre
    obtain ⟨f, hf_cont, hf_surj⟩ := hV W hW_open ⟨s₀, ⟨by linarith, by linarith⟩, hι_s₀⟩ hW_sub_V
    have hι_ne : ∀ u ∈ Ioo (s₀ - ε) (s₀ + ε), u ≠ s₀ → ι u ≠ Quotient.mk _ (Sum.inr (i, θ)) := by
      intro u hu hne heq
      rw [← hι_s₀] at heq
      rcases Quotient.exact heq with h | ⟨hu0, _⟩
      · have hcoe : (u : AddCircle (1 : ℝ)) = (s₀ : AddCircle (1 : ℝ)) :=
          congrArg (fun z : Unit ⊕ (Fin n × AddCircle (1 : ℝ)) =>
            match z with | Sum.inl () => 0 | Sum.inr (_, c) => c) h
        have hsub : ((u - s₀ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          change (u : AddCircle (1 : ℝ)) - (s₀ : AddCircle (1 : ℝ)) = 0
          exact sub_eq_zero.mpr hcoe
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
        simp at hk
        have huI := hsub_Ioo hu
        have hk0 : k = 0 := by
          have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [huI.1, ht₀_int.2] : (-1 : ℝ) < k)
          have h2 : k < 1 := by exact_mod_cast (by linarith [huI.2, ht₀_int.1] : (k : ℝ) < 1)
          omega
        exact hne (by rw [hk0] at hk; simp at hk; linarith)
      · exact coe_addCircle_ne_zero_of_Ioo (hsub_Ioo hu) hu0
    let gL : Ioo (s₀ - ε) s₀ → (W \ {Quotient.mk _ (Sum.inr (i, θ))} : Set _) :=
      fun u => ⟨ι u.1, ⟨u.1, ⟨u.2.1, by linarith [u.2.2]⟩, rfl⟩,
        hι_ne u.1 ⟨u.2.1, by linarith [u.2.2]⟩ u.2.2.ne⟩
    let gR : Ioo s₀ (s₀ + ε) → (W \ {Quotient.mk _ (Sum.inr (i, θ))} : Set _) :=
      fun u => ⟨ι u.1, ⟨u.1, ⟨by linarith [u.2.1], u.2.2⟩, rfl⟩,
        hι_ne u.1 ⟨by linarith [u.2.1], u.2.2⟩ u.2.1.ne'⟩
    have hconst_of_preconn : ∀ {α : Type} [TopologicalSpace α] [PreconnectedSpace α]
        (h : α → Fin 3), Continuous h → ∀ u v : α, h u = h v := by
      intro α _ _ h hh u v
      by_contra hne
      have hcov : (Set.univ : Set α) ⊆ h ⁻¹' {h u} ∪ h ⁻¹' ({h u}ᶜ) := fun x _ => by
        simp
      have h1 : (Set.univ ∩ h ⁻¹' {h u}).Nonempty := ⟨u, mem_univ u, rfl⟩
      have h2 : (Set.univ ∩ h ⁻¹' ({h u}ᶜ)).Nonempty := ⟨v, mem_univ v, Ne.symm hne⟩
      obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_univ _ _
        ((isOpen_discrete _).preimage hh) ((isOpen_discrete _).preimage hh) hcov h1 h2
      exact hw2 hw1
    let uL : Ioo (s₀ - ε) s₀ := ⟨s₀ - ε / 2, by linarith, by linarith⟩
    let uR : Ioo s₀ (s₀ + ε) := ⟨s₀ + ε / 2, by linarith, by linarith⟩
    have hex_k : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := fun a b => by
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨k, hkL, hkR⟩ := hex_k (f (gL uL)) (f (gR uR))
    obtain ⟨y, hy⟩ := hf_surj k
    obtain ⟨⟨u, hu, hu_eq⟩, hy_ne⟩ := y.2
    have hu_ne : u ≠ s₀ := fun heq => hy_ne (mem_singleton_iff.mpr (by rw [← hu_eq, heq, hι_s₀]))
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · have hI : u ∈ Ioo (s₀ - ε) s₀ := ⟨hu.1, hlt⟩
      have : PreconnectedSpace (Ioo (s₀ - ε) s₀) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      have hconst := @hconst_of_preconn (Ioo (s₀ - ε) s₀) _ this (f ∘ gL)
        (hf_cont.comp ((hι_cont.comp continuous_subtype_val).subtype_mk _)) ⟨u, hI⟩ uL
      have heq_y : gL ⟨u, hI⟩ = y := Subtype.ext hu_eq
      exact hkL (hy.symm.trans ((congrArg f heq_y).symm.trans hconst))
    · have hI : u ∈ Ioo s₀ (s₀ + ε) := ⟨hgt, hu.2⟩
      have : PreconnectedSpace (Ioo s₀ (s₀ + ε)) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      have hconst := @hconst_of_preconn (Ioo s₀ (s₀ + ε)) _ this (f ∘ gR)
        (hf_cont.comp ((hι_cont.comp continuous_subtype_val).subtype_mk _)) ⟨u, hI⟩ uR
      have heq_y : gR ⟨u, hI⟩ = y := Subtype.ext hu_eq
      exact hkR (hy.symm.trans ((congrArg f heq_y).symm.trans hconst))

lemma theta_not_homeo_bouquet (n : ℕ) : IsEmpty (Theta ≃ₜ OMA.S_mo_409742.Bouquet n) := by
  refine ⟨fun e => ?_⟩
  have hA := hasThreeBranches_homeomorph e hasThreeBranches_ptA
  have hB := hasThreeBranches_homeomorph e hasThreeBranches_ptB
  by_cases ha : e ptA = Quotient.mk _ (Sum.inl ())
  · have hb : e ptB ≠ Quotient.mk _ (Sum.inl ()) :=
      fun hb => ptA_ne_ptB (e.injective (ha.trans hb.symm))
    exact not_hasThreeBranches_bouquet_of_ne n hb hB
  · exact not_hasThreeBranches_bouquet_of_ne n ha hA

/-- Underlying function for `wrapMap`. -/
noncomputable def wrapFun (j : Fin 3) (p : Theta) : AddCircle (1 : ℝ) :=
  match j with
  | 0 => if p.1.2 < 0 then (p.1.1 : AddCircle (1 : ℝ)) else 0
  | 1 => if p.1.2 = 0 then (p.1.1 : AddCircle (1 : ℝ)) else 0
  | 2 => if 0 < p.1.2 then (p.1.1 : AddCircle (1 : ℝ)) else 0

lemma wrapFun_edge (j k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wrapFun j ⟨edge k t, mem_theta_of_edge k ht⟩ = if k = j then (t : AddCircle (1 : ℝ)) else 0 := by
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl | rfl
    · fin_cases j <;> simp [wrapFun, edge_zero]
    · fin_cases j <;> simp [wrapFun, edge_one, AddCircle.coe_period (1 : ℝ)]
  · push Not at h
    have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩
    have hp : 0 < t * (1 - t) := mul_pos hIoo.1 (sub_pos.mpr hIoo.2)
    have hs0 : (edge 0 t).2 < 0 := by simp only [edge, arcHeight]; norm_num; linarith
    have hs1 : (edge 1 t).2 = 0 := by simp [edge, arcHeight]
    have hs2 : 0 < (edge 2 t).2 := by simp only [edge, arcHeight]; norm_num; linarith
    fin_cases j <;> fin_cases k
    · change (if (edge 0 t).2 < 0 then (t : AddCircle (1 : ℝ)) else 0) = (t : AddCircle (1 : ℝ))
      exact if_pos hs0
    · change (if (edge 1 t).2 < 0 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg (by rw [hs1]; exact lt_irrefl 0)
    · change (if (edge 2 t).2 < 0 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg (not_lt.mpr hs2.le)
    · change (if (edge 0 t).2 = 0 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg hs0.ne
    · change (if (edge 1 t).2 = 0 then (t : AddCircle (1 : ℝ)) else 0) = (t : AddCircle (1 : ℝ))
      exact if_pos hs1
    · change (if (edge 2 t).2 = 0 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg hs2.ne'
    · change (if 0 < (edge 0 t).2 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg (not_lt.mpr hs0.le)
    · change (if 0 < (edge 1 t).2 then (t : AddCircle (1 : ℝ)) else 0) = 0
      exact if_neg (by rw [hs1]; exact lt_irrefl 0)
    · change (if 0 < (edge 2 t).2 then (t : AddCircle (1 : ℝ)) else 0) = (t : AddCircle (1 : ℝ))
      exact if_pos hs2

/-- Wrapping map `Theta → AddCircle 1` sending edge `j` once around the circle and collapsing
the other two edges to `0`. -/
noncomputable def wrapMap (j : Fin 3) : C(Theta, AddCircle (1 : ℝ)) where
  toFun := wrapFun j
  continuous_toFun := by
    have h1 : ∀ k : Fin 3, ContinuousOn (wrapFun j) ((fun p : Theta => p.1) ⁻¹' closedEdge k) := by
      intro k
      have heq_on : ∀ p ∈ ((fun p : Theta => p.1) ⁻¹' closedEdge k),
          wrapFun j p = if k = j then (p.1.1 : AddCircle (1 : ℝ)) else 0 := by
        intro p hp
        obtain ⟨t, ht, hpt⟩ := hp
        have ht1 : p.1.1 = t := by simpa [edge] using congrArg Prod.fst hpt.symm
        have hp_eq : p = ⟨edge k t, mem_theta_of_edge k ht⟩ := Subtype.ext hpt.symm
        rw [hp_eq, wrapFun_edge j k ht, show (⟨edge k t, _⟩ : Theta).1.1 = t from rfl]
      refine ContinuousOn.congr ?_ heq_on
      by_cases hkj : k = j
      · simp only [hkj, ite_true]
        exact (continuous_quotient_mk'.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
      · simp only [hkj, ite_false]
        exact continuous_const.continuousOn
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have hcov : wrapFun j ⁻¹' s =
        ⋃ k : Fin 3, ((fun p : Theta => p.1) ⁻¹' closedEdge k) ∩ (wrapFun j ⁻¹' s) := by
      ext p; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun hp => let ⟨k, hk⟩ := mem_iUnion.mp p.2; ⟨k, hk, hp⟩, fun ⟨_, _, hp⟩ => hp⟩
    rw [hcov]
    exact isClosed_iUnion_of_finite fun k =>
      (h1 k).preimage_isClosed_of_isClosed ((isClosed_closedEdge k).preimage continuous_subtype_val) hs

lemma wrapMap_edge (j k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wrapMap j ⟨edge k t, mem_theta_of_edge k ht⟩ = if k = j then (t : AddCircle (1 : ℝ)) else 0 :=
  wrapFun_edge j k ht

lemma wrapMap_preimage_eq (j : Fin 3) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {p : Theta}
    (hp : wrapMap j p = (t₀ : AddCircle (1 : ℝ))) :
    p = ⟨edge j t₀, mem_theta_of_edge j (Ioo_subset_Icc_self ht₀)⟩ := by
  obtain ⟨k, hk⟩ := mem_theta_snd_eq p
  have htI := mem_theta_fst_mem_Icc p
  have hp_eq : p = ⟨edge k p.1.1, mem_theta_of_edge k htI⟩ := Subtype.ext hk
  rw [hp_eq, wrapMap_edge j k htI] at hp
  have ht₀_ne := coe_addCircle_ne_zero_of_Ioo ht₀
  by_cases hkj : k = j
  · subst hkj
    simp only [ite_true] at hp
    have hsub : ((p.1.1 - t₀ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      change (p.1.1 : AddCircle (1 : ℝ)) - (t₀ : AddCircle (1 : ℝ)) = 0
      exact sub_eq_zero.mpr hp
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    simp at hm
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [htI.1, ht₀.2] : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith [htI.2, ht₀.1] : (m : ℝ) < 1)
    have hm0 : m = 0 := by omega
    rw [hm0] at hm; simp at hm
    have heqt : p.1.1 = t₀ := by linarith
    exact Subtype.ext (by rw [hk, heqt])
  · simp [hkj] at hp
    exact absurd hp.symm ht₀_ne

/-- `Theta` has no proper deformation retract. -/
lemma no_proper_deformRetract (B : Set Theta) (H : C(I × Theta, Theta))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ B) (hB : ∀ b ∈ B, H (1, b) = b) :
    B = Set.univ := by
  by_contra hne
  have hB_eq : B = {x : Theta | H (1, x) = x} := by
    ext x; exact ⟨fun hx => hB x hx, fun hx => hx ▸ h1 x⟩
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact isClosed_eq (H.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Theta, p₀ ∉ B := by
    by_contra hall; push Not at hall; exact hne (eq_univ_of_forall hall)
  have hex_int : ∃ (j : Fin 3) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1),
      (⟨edge j t₀, mem_theta_of_edge j (Ioo_subset_Icc_self ht₀)⟩ : Theta) ∉ B := by
    obtain ⟨j, t, ht, hpt⟩ := mem_iUnion.mp p₀.2
    by_cases hend : t = 0 ∨ t = 1
    · have hc : Continuous fun s : Icc (0 : ℝ) 1 =>
          (⟨edge j s.1, mem_theta_of_edge j s.2⟩ : Theta) :=
        ((continuous_edge j).comp continuous_subtype_val).subtype_mk _
      have ho : IsOpen ((fun s : Icc (0 : ℝ) 1 =>
          (⟨edge j s.1, mem_theta_of_edge j s.2⟩ : Theta)) ⁻¹' Bᶜ) :=
        hB_closed.isOpen_compl.preimage hc
      have htm : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ (fun s : Icc (0 : ℝ) 1 =>
          (⟨edge j s.1, mem_theta_of_edge j s.2⟩ : Theta)) ⁻¹' Bᶜ := by
        change (⟨edge j t, mem_theta_of_edge j ht⟩ : Theta) ∉ B
        have heq : (⟨edge j t, mem_theta_of_edge j ht⟩ : Theta) = p₀ := Subtype.ext hpt
        rwa [heq]
      rw [Metric.isOpen_iff] at ho
      obtain ⟨δ, hδ, hb⟩ := ho _ htm
      rcases hend with rfl | rfl
      · let t₀ : ℝ := min (δ / 2) (1 / 2)
        have hI : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hδ) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        have hmem_b : (⟨t₀, Ioo_subset_Icc_self hI⟩ : Icc (0 : ℝ) 1) ∈
            ball (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) δ := by
          rw [Metric.mem_ball]; change dist t₀ 0 < δ
          rw [Real.dist_eq, sub_zero, abs_of_pos hI.1]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        exact ⟨j, t₀, hI, hb hmem_b⟩
      · let t₀ : ℝ := max (1 - δ / 2) (1 / 2)
        have hI : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
          max_lt (by linarith) (by norm_num)⟩
        have hmem_b : (⟨t₀, Ioo_subset_Icc_self hI⟩ : Icc (0 : ℝ) 1) ∈
            ball (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) δ := by
          rw [Metric.mem_ball]; change dist t₀ 1 < δ
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hI.2)]
          linarith [le_max_left (1 - δ / 2) (1 / 2)]
        exact ⟨j, t₀, hI, hb hmem_b⟩
    · push Not at hend
      have hI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 hend.1.symm, lt_of_le_of_ne ht.2 hend.2⟩
      refine ⟨j, t, hI, ?_⟩
      have heq : (⟨edge j t, mem_theta_of_edge j (Ioo_subset_Icc_self hI)⟩ : Theta) = p₀ :=
        Subtype.ext hpt
      rwa [heq]
  obtain ⟨j, t₀, ht₀, hnotB⟩ := hex_int
  let j' : Fin 3 := j + 1
  have hj'_ne : j' ≠ j := by fin_cases j <;> decide
  have hγ_mem : ∀ u : I, (if (u : ℝ) ≤ 1 / 2 then edge j (2 * u) else edge j' (2 - 2 * u)) ∈ ThetaSet := by
    intro u
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [if_pos hu]; exact mem_theta_of_edge j ⟨by linarith [u.2.1], by linarith⟩
    · rw [if_neg hu]; exact mem_theta_of_edge j' ⟨by linarith [u.2.2], by linarith⟩
  let γ : C(I, Theta) :=
    { toFun := fun u => ⟨if (u : ℝ) ≤ 1 / 2 then edge j (2 * u) else edge j' (2 - 2 * u), hγ_mem u⟩
      continuous_toFun :=
        Continuous.subtype_mk
          (Continuous.if_le
            ((continuous_edge j).comp (continuous_const.mul continuous_subtype_val))
            ((continuous_edge j').comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
            continuous_subtype_val continuous_const
            (fun u hu => by
              change edge j (2 * (u : ℝ)) = edge j' (2 - 2 * (u : ℝ))
              rw [show 2 * (u : ℝ) = 1 by linarith, show (2 : ℝ) - 1 = 1 by norm_num, edge_one, edge_one]))
          hγ_mem }
  have hγ0 : γ 0 = ptA := Subtype.ext (by
    change (if (0 : ℝ) ≤ 1 / 2 then edge j (2 * 0) else edge j' (2 - 2 * 0)) = (0, 0)
    norm_num [edge_zero])
  have hγ1 : γ 1 = ptA := Subtype.ext (by
    change (if (1 : ℝ) ≤ 1 / 2 then edge j (2 * 1) else edge j' (2 - 2 * 1)) = (0, 0)
    norm_num [edge_zero])
  let K : C(I × I, AddCircle (1 : ℝ)) :=
    (wrapMap j).comp (H.comp ((ContinuousMap.id I).prodMap γ))
  let K₀ : C(I, ℝ) :=
    { toFun := fun u => if (u : ℝ) ≤ 1 / 2 then 2 * u else 1
      continuous_toFun :=
        Continuous.if_le (continuous_const.mul continuous_subtype_val) continuous_const
          continuous_subtype_val continuous_const (fun u hu => by linarith) }
  have hK₀ : ∀ u : I, K (0, u) = (K₀ u : AddCircle (1 : ℝ)) := by
    intro u
    change wrapMap j (H (0, γ u)) = (K₀ u : AddCircle (1 : ℝ))
    rw [h0]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · have hγu : γ u = ⟨edge j (2 * u), mem_theta_of_edge j ⟨by linarith [u.2.1], by linarith⟩⟩ :=
        Subtype.ext (if_pos hu)
      rw [hγu, wrapMap_edge j j ⟨by linarith [u.2.1], by linarith⟩]
      change (if j = j then ((2 * (u : ℝ) : ℝ) : AddCircle (1 : ℝ)) else 0) =
        ((if (u : ℝ) ≤ 1 / 2 then 2 * (u : ℝ) else 1 : ℝ) : AddCircle (1 : ℝ))
      rw [if_pos rfl, if_pos hu]
    · have hγu : γ u = ⟨edge j' (2 - 2 * u), mem_theta_of_edge j' ⟨by linarith [u.2.2], by linarith⟩⟩ :=
        Subtype.ext (if_neg hu)
      rw [hγu, wrapMap_edge j j' ⟨by linarith [u.2.2], by linarith⟩]
      change (if j' = j then ((2 - 2 * (u : ℝ) : ℝ) : AddCircle (1 : ℝ)) else 0) =
        ((if (u : ℝ) ≤ 1 / 2 then 2 * (u : ℝ) else 1 : ℝ) : AddCircle (1 : ℝ))
      rw [if_neg hj'_ne, if_neg hu]
      exact (AddCircle.coe_period (1 : ℝ)).symm
  let cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let G : C(I × I, ℝ) := cov.liftHomotopy K K₀ hK₀
  have hG_lifts : ∀ s u : I, (G (s, u) : AddCircle (1 : ℝ)) = K (s, u) := fun s u =>
    congrFun (cov.liftHomotopy_lifts K K₀ hK₀) (s, u)
  have hG_zero : ∀ u : I, G (0, u) = K₀ u := cov.liftHomotopy_zero K K₀ hK₀
  let d : I → ℝ := fun s => G (s, 1) - G (s, 0)
  have hd_cont : Continuous d :=
    (G.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (G.continuous.comp (continuous_id.prodMk continuous_const))
  have hd_int : ∀ s : I, ∃ m : ℤ, d s = m := by
    intro s
    have hcoe : (d s : AddCircle (1 : ℝ)) = 0 := by
      change (G (s, 1) : AddCircle (1 : ℝ)) - (G (s, 0) : AddCircle (1 : ℝ)) = 0
      rw [hG_lifts, hG_lifts]
      change wrapMap j (H (s, γ 1)) - wrapMap j (H (s, γ 0)) = 0
      rw [hγ0, hγ1, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
    exact ⟨m, by simpa using hm.symm⟩
  have hd0 : d 0 = 1 := by
    simp only [d, hG_zero, K₀, ContinuousMap.coe_mk]
    norm_num
  have hd1 : d 1 = 1 := by
    by_contra hne1
    obtain ⟨m₁, hm₁⟩ := hd_int 1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hm_le : d 1 ≤ 0 := by
        have : m₁ < 1 := by exact_mod_cast (hm₁ ▸ hlt)
        have : m₁ ≤ 0 := by omega
        exact hm₁.symm ▸ (by exact_mod_cast this)
      have hmid : (1 / 2 : ℝ) ∈ d '' Icc 0 1 :=
        intermediate_value_Icc' (zero_le_one : (0 : I) ≤ 1) hd_cont.continuousOn
          ⟨by linarith, by linarith [hd0]⟩
      obtain ⟨s, _, hs⟩ := hmid
      obtain ⟨ms, hms⟩ := hd_int s
      have h1 : (0 : ℤ) < ms := by exact_mod_cast (by linarith : (0 : ℝ) < ms)
      have h2 : ms < 1 := by exact_mod_cast (by linarith : (ms : ℝ) < 1)
      omega
    · have hm_ge : 2 ≤ d 1 := by
        have : 1 < m₁ := by exact_mod_cast (hm₁ ▸ hgt)
        have : 2 ≤ m₁ := by omega
        exact hm₁.symm ▸ (by exact_mod_cast this)
      have hmid : (3 / 2 : ℝ) ∈ d '' Icc 0 1 :=
        intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) hd_cont.continuousOn
          ⟨by linarith [hd0], by linarith⟩
      obtain ⟨s, _, hs⟩ := hmid
      obtain ⟨ms, hms⟩ := hd_int s
      have h1 : (1 : ℤ) < ms := by exact_mod_cast (by linarith : (1 : ℝ) < ms)
      have h2 : ms < 2 := by exact_mod_cast (by linarith : (ms : ℝ) < 2)
      omega
  have hG1_avoid : ∀ u : I, ∀ m : ℤ, G (1, u) ≠ t₀ + m := by
    intro u m heq
    have hcoe : (G (1, u) : AddCircle (1 : ℝ)) = (t₀ : AddCircle (1 : ℝ)) := by
      rw [heq]
      change (t₀ : AddCircle (1 : ℝ)) + ((m : ℝ) : AddCircle (1 : ℝ)) = (t₀ : AddCircle (1 : ℝ))
      rw [int_coe_addCircle_eq_zero m, add_zero]
    rw [hG_lifts] at hcoe
    have hp := wrapMap_preimage_eq j ht₀ hcoe
    exact hnotB (hp ▸ h1 (γ u))
  let m₀ : ℤ := ⌊G (1, 0) - t₀⌋
  have hm₀_lo : t₀ + m₀ < G (1, 0) :=
    lt_of_le_of_ne (by linarith [Int.floor_le (G (1, 0) - t₀)]) (hG1_avoid 0 m₀).symm
  have hm₀_hi : G (1, 0) < t₀ + (m₀ + 1 : ℤ) := by
    push_cast; linarith [Int.lt_floor_add_one (G (1, 0) - t₀)]
  have hG1_cont : Continuous fun u : I => G (1, u) :=
    G.continuous.comp (continuous_const.prodMk continuous_id)
  have hG1_lo : t₀ + m₀ < G (1, 1) := by
    by_contra hle; push Not at hle
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc' (zero_le_one : (0 : I) ≤ 1) hG1_cont.continuousOn
      ⟨hle, hm₀_lo.le⟩
    exact hG1_avoid u m₀ hu
  have hG1_hi : G (1, 1) < t₀ + (m₀ + 1 : ℤ) := by
    by_contra hge; push Not at hge
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) hG1_cont.continuousOn
      ⟨hm₀_hi.le, hge⟩
    exact hG1_avoid u (m₀ + 1) hu
  push_cast at hG1_hi
  linarith [hd1]

end ThetaDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409742.main) := by
  intro h
  let : Topology.CWComplex (Set.univ : Set ThetaDisproof.Theta) := ThetaDisproof.cwTheta
  obtain ⟨n, B, H, ⟨e⟩, h0, h1, hB⟩ :=
    @h ThetaDisproof.Theta _ _ _ _ ThetaDisproof.cwTheta ThetaDisproof.cwFinite_theta
      (fun m hm => by
        match m with
        | 0 => omega
        | 1 => omega
        | _ + 2 => exact inferInstanceAs (IsEmpty PEmpty))
  have hBuniv : B = Set.univ := ThetaDisproof.no_proper_deformRetract B H h0 h1 hB
  let e' : ThetaDisproof.Theta ≃ₜ OMA.S_mo_409742.Bouquet n :=
    (Homeomorph.Set.univ ThetaDisproof.Theta).symm.trans ((Homeomorph.setCongr hBuniv.symm).trans e)
  exact (ThetaDisproof.theta_not_homeo_bouquet n).false e'
