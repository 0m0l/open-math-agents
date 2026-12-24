import OMAReductions.R_arxiv_1909_08373_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/349086
-- Credit: @mattdorman (finite theorem)
/-!
# Simultaneous marks for a finite family of finite directed cuts

The finite Lucchesi-Younger theorem below, through finitePair, is the
merged proof by @mattdorman in PR 349086 (arxiv-1909.08373.R1.H1),
with imports adjusted and the final theorem renamed for reuse.
The contraction and lifting argument follows it in FiniteDicutTests.
See also Gollin and Heuer, arXiv 1909.08373, Section 5.
-/

open scoped BigOperators
open OMA.S_arxiv_1909_08373

namespace LucchesiYounger

section FiniteVertices

/-- In a weakly connected digraph with a finite edge type, the vertex type is finite. -/
lemma finite_vertices_of_connected {V E : Type} [Finite E]
    (tail head : E → V) (hconn : (underlying tail head).Connected) : Finite V := by
  by_cases hV : Nonempty V
  · obtain ⟨r0⟩ := hV
    have hsurj : Function.Surjective (fun x : Option (E ⊕ E) =>
        match x with
        | none => r0
        | some (Sum.inl e) => tail e
        | some (Sum.inr e) => head e) := by
      intro v
      by_cases hv : v = r0
      · exact ⟨none, hv.symm⟩
      · obtain ⟨w⟩ := hconn.preconnected r0 v
        have hnil : ¬ w.Nil := by
          intro h
          exact hv h.eq.symm
        have hadj : (underlying tail head).Adj w.penultimate v := w.adj_penultimate hnil
        simp only [underlying, SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with ⟨e, _, h2⟩ | ⟨e, h1, _⟩
        · exact ⟨some (Sum.inr e), h2⟩
        · exact ⟨some (Sum.inl e), h1⟩
    exact Finite.of_surjective _ hsurj
  · rw [not_nonempty_iff] at hV
    infer_instance

end FiniteVertices

section CoreDefs

/-- A proper nonempty source set: no edge enters `X` from outside `X`. -/
def IsSourceSet {V E : Type} [Fintype V] (tail head : E → V) (X : Finset V) : Prop :=
  X.Nonempty ∧ X ≠ Finset.univ ∧ ∀ e : E, ¬ (tail e ∉ X ∧ head e ∈ X)

/-- The dicut induced by `X`: edges leaving `X`. -/
def dicut {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e => tail e ∈ X ∧ head e ∉ X

lemma mem_dicut {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) {X : Finset V} {e : E} :
    e ∈ dicut tail head X ↔ tail e ∈ X ∧ head e ∉ X := by
  simp [dicut]

/-- In a weakly connected digraph, every proper nonempty source set has a nonempty dicut. -/
lemma dicut_nonempty_of_connected {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hconn : (underlying tail head).Connected)
    {X : Finset V} (hX : IsSourceSet tail head X) :
    (dicut tail head X).Nonempty := by
  obtain ⟨⟨u, hu⟩, hne, hnoin⟩ := hX
  have hcompl : ∃ v : V, v ∉ X := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨v, hv⟩ := hcompl
  obtain ⟨w⟩ := hconn.preconnected u v
  have hstep : ∀ {a b : V} (p : (underlying tail head).Walk a b),
      a ∈ X → b ∉ X → ∃ x y, x ∈ X ∧ y ∉ X ∧ (underlying tail head).Adj x y := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y z hxy rest ih =>
      intro hx hz
      by_cases hy : y ∈ X
      · exact ih hy hz
      · exact ⟨x, y, hx, hy, hxy⟩
  obtain ⟨x, y, hx, hy, hadj⟩ := hstep w hu hv
  simp only [underlying, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨e, (mem_dicut tail head).mpr ⟨hx, hy⟩⟩
  · exact (hnoin e ⟨hy, hx⟩).elim

/-- The finite type of valid source sets. -/
abbrev SourceSet {V E : Type} [Fintype V] (tail head : E → V) :=
  {X : Finset V // IsSourceSet tail head X}

instance {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V) :
    DecidablePred (IsSourceSet tail head) := by
  intro X
  unfold IsSourceSet
  infer_instance

/-- Every nonempty dicut of the digraph is `dicut X` for some `X : SourceSet`. -/
lemma exists_sourceSet_of_isDicut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {B : Set E} (hB : IsDicut tail head B) (hne : B.Nonempty) :
    ∃ X : SourceSet tail head, (dicut tail head X.1 : Set E) = B := by
  classical
  obtain ⟨S, rfl, hnoin⟩ := hB
  let X : Finset V := Finset.univ.filter fun v => v ∈ S
  have hmemX : ∀ v, v ∈ X ↔ v ∈ S := by intro v; simp [X]
  obtain ⟨e0, he0⟩ := hne
  have hXne : X.Nonempty := ⟨tail e0, (hmemX _).mpr he0.1⟩
  have hXnu : X ≠ Finset.univ := by
    intro h
    have : head e0 ∈ X := by rw [h]; exact Finset.mem_univ _
    exact he0.2 ((hmemX _).mp this)
  have hXnoin : ∀ e : E, ¬ (tail e ∉ X ∧ head e ∈ X) := by
    intro e ⟨ht, hh⟩
    exact hnoin e ⟨fun h => ht ((hmemX _).mpr h), (hmemX _).mp hh⟩
  refine ⟨⟨X, hXne, hXnu, hXnoin⟩, ?_⟩
  ext e
  simp [dicut, hmemX]

/-- Every `X : SourceSet` gives a dicut. -/
lemma isDicut_of_sourceSet {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : SourceSet tail head) :
    IsDicut tail head (dicut tail head X.1 : Set E) := by
  refine ⟨(X.1 : Set V), ?_, ?_⟩
  · ext e; simp [dicut]
  · intro e h; exact X.2.2.2 e h

end CoreDefs

section LPDuality

variable {E 𝒟 : Type} [Fintype E] [Fintype 𝒟]

/-- Primal feasibility: fractional dijoin. -/
def PrimalFeas (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)] (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ X : 𝒟, 1 ≤ ∑ e : E, if inc X e then x e else 0

/-- Dual feasibility: fractional `c`-packing. -/
def DualFeas (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (c : E → ℕ) (y : 𝒟 → ℝ) : Prop :=
  (∀ X, 0 ≤ y X) ∧ ∀ e : E, (∑ X : 𝒟, if inc X e then y X else 0) ≤ (c e : ℝ)

def primalObj (c : E → ℕ) (x : E → ℝ) : ℝ :=
  ∑ e : E, (c e : ℝ) * x e

def dualObj (y : 𝒟 → ℝ) : ℝ :=
  ∑ X : 𝒟, y X

/-- Weak LP duality: every dual packing value is at most every primal dijoin cost. -/
lemma weak_duality (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (c : E → ℕ) {x : E → ℝ} {y : 𝒟 → ℝ}
    (hx : PrimalFeas inc x) (hy : DualFeas inc c y) :
    dualObj y ≤ primalObj c x := by
  calc
    dualObj y = ∑ X : 𝒟, y X * 1 := by simp [dualObj]
    _ ≤ ∑ X : 𝒟, y X * (∑ e : E, if inc X e then x e else 0) := by
      refine Finset.sum_le_sum fun X _ => ?_
      exact mul_le_mul_of_nonneg_left (hx.2 X) (hy.1 X)
    _ = ∑ X : 𝒟, ∑ e : E, (if inc X e then y X * x e else 0) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    _ = ∑ e : E, ∑ X : 𝒟, (if inc X e then y X * x e else 0) := Finset.sum_comm
    _ = ∑ e : E, (∑ X : 𝒟, if inc X e then y X else 0) * x e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> ring
    _ ≤ ∑ e : E, (c e : ℝ) * x e := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact mul_le_mul_of_nonneg_right (hy.2 e) (hx.1 e)

omit [Fintype 𝒟] in
/-- Clamping a primal feasible vector to `[0, 1]^E` preserves primal feasibility and does not increase cost. -/
lemma clamp_primalFeas (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (c : E → ℕ) {x : E → ℝ} (hx : PrimalFeas inc x) :
    PrimalFeas inc (fun e => min (x e) 1) ∧
      (∀ e, min (x e) 1 ≤ 1) ∧
      primalObj c (fun e => min (x e) 1) ≤ primalObj c x := by
  refine ⟨⟨fun e => le_min (hx.1 e) zero_le_one, fun X => ?_⟩, fun e => min_le_right _ _, ?_⟩
  · by_cases hbig : ∃ e : E, inc X e ∧ 1 ≤ x e
    · obtain ⟨e0, he0, hx0⟩ := hbig
      calc
        (1 : ℝ) = if inc X e0 then min (x e0) 1 else 0 := by
          rw [if_pos he0, min_eq_right hx0]
        _ ≤ ∑ e : E, if inc X e then min (x e) 1 else 0 := by
          refine Finset.single_le_sum (f := fun e : E => if inc X e then min (x e) 1 else 0)
            (fun e _ => ?_) (Finset.mem_univ e0)
          split_ifs
          · exact le_min (hx.1 e) zero_le_one
          · exact le_rfl
    · push Not at hbig
      calc
        (1 : ℝ) ≤ ∑ e : E, if inc X e then x e else 0 := hx.2 X
        _ = ∑ e : E, if inc X e then min (x e) 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with h
          · exact (min_eq_left (le_of_lt (hbig e h))).symm
          · rfl
  · refine Finset.sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

omit [Fintype 𝒟] in
/-- Existence of an optimal primal solution in `[0, 1]^E`. -/
lemma exists_optimal_primal (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (hne : ∀ X : 𝒟, ∃ e : E, inc X e) (c : E → ℕ) :
    ∃ x : E → ℝ, PrimalFeas inc x ∧ (∀ e, x e ≤ 1) ∧
      ∀ x' : E → ℝ, PrimalFeas inc x' → primalObj c x ≤ primalObj c x' := by
  let S : Set (E → ℝ) := {x | PrimalFeas inc x ∧ ∀ e, x e ≤ 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have h2 : IsClosed {x : E → ℝ | ∀ X : 𝒟, 1 ≤ ∑ e : E, if inc X e then x e else 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun X => isClosed_le continuous_const ?_
      refine continuous_finsetSum _ fun e _ => ?_
      split_ifs
      · exact continuous_apply e
      · exact continuous_const
    have h3 : IsClosed {x : E → ℝ | ∀ e, x e ≤ 1} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le (continuous_apply e) continuous_const
    exact (h1.inter h2).inter h3
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx e _
    exact ⟨hx.1.1 e, hx.2 e⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun X => ?_⟩, fun _ => le_rfl⟩
    obtain ⟨e0, he0⟩ := hne X
    calc
      (1 : ℝ) = if inc X e0 then (1 : ℝ) else 0 := by rw [if_pos he0]
      _ ≤ ∑ e : E, if inc X e then (1 : ℝ) else 0 := by
        refine Finset.single_le_sum (f := fun e : E => if inc X e then (1 : ℝ) else 0)
          (fun e _ => ?_) (Finset.mem_univ e0)
        split_ifs <;> norm_num
  have hcont : Continuous (primalObj c) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  obtain ⟨x, hxS, hxmin⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  refine ⟨x, hxS.1, hxS.2, fun x' hx' => ?_⟩
  obtain ⟨hcf, hcle, hcobj⟩ := clamp_primalFeas inc c hx'
  exact le_trans (hxmin ⟨hcf, hcle⟩) hcobj

/-- The set of dual feasible packings is compact. -/
lemma isCompact_dualFeas (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (hne : ∀ X : 𝒟, ∃ e : E, inc X e) (c : E → ℕ) :
    IsCompact {y : 𝒟 → ℝ | DualFeas inc c y} := by
  let M : ℝ := ∑ e : E, (c e : ℝ)
  have hS_closed : IsClosed {y : 𝒟 → ℝ | DualFeas inc c y} := by
    have h1 : IsClosed {y : 𝒟 → ℝ | ∀ X, 0 ≤ y X} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun X => isClosed_le continuous_const (continuous_apply X)
    have h2 : IsClosed {y : 𝒟 → ℝ | ∀ e : E, (∑ X : 𝒟, if inc X e then y X else 0) ≤ (c e : ℝ)} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
      refine continuous_finsetSum _ fun X _ => ?_
      split_ifs
      · exact continuous_apply X
      · exact continuous_const
    exact h1.inter h2
  have hS_sub : {y : 𝒟 → ℝ | DualFeas inc c y} ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) M) := by
    intro y hy X _
    refine ⟨hy.1 X, ?_⟩
    obtain ⟨e0, he0⟩ := hne X
    calc
      y X = if inc X e0 then y X else 0 := by rw [if_pos he0]
      _ ≤ ∑ X' : 𝒟, if inc X' e0 then y X' else 0 := by
        refine Finset.single_le_sum (f := fun X' : 𝒟 => if inc X' e0 then y X' else 0)
          (fun X' _ => ?_) (Finset.mem_univ X)
        split_ifs
        · exact hy.1 X'
        · exact le_rfl
      _ ≤ (c e0 : ℝ) := hy.2 e0
      _ ≤ M := Finset.single_le_sum (f := fun e : E => (c e : ℝ))
          (fun e _ => Nat.cast_nonneg (c e)) (Finset.mem_univ e0)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub

/-- Existence of an optimal dual packing. -/
lemma exists_optimal_dual (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (hne : ∀ X : 𝒟, ∃ e : E, inc X e) (c : E → ℕ) :
    ∃ y : 𝒟 → ℝ, DualFeas inc c y ∧
      ∀ y' : 𝒟 → ℝ, DualFeas inc c y' → dualObj y' ≤ dualObj y := by
  have hS_compact := isCompact_dualFeas inc hne c
  have hS_nonempty : ({y : 𝒟 → ℝ | DualFeas inc c y}).Nonempty := by
    refine ⟨fun _ => 0, fun _ => le_rfl, fun e => ?_⟩
    simp
  have hcont : Continuous (dualObj (𝒟 := 𝒟)) :=
    continuous_finsetSum _ fun X _ => continuous_apply X
  obtain ⟨y, hyS, hymax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  exact ⟨y, hyS, fun y' hy' => hymax hy'⟩

/-- The finitely generated convex cone for strong LP duality. -/
private def dualCone (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)] : Set ((E → ℝ) × ℝ) :=
  {p | ∃ (y : 𝒟 → ℝ) (s : E → ℝ) (u : ℝ),
    (∀ X, 0 ≤ y X) ∧ (∀ e, 0 ≤ s e) ∧ 0 ≤ u ∧
    (∀ e, p.1 e = (∑ X : 𝒟, if inc X e then y X else 0) + s e) ∧
    p.2 = (∑ X : 𝒟, y X) - u}

omit [Fintype E] in
private lemma dualCone_convex (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)] :
    Convex ℝ (dualCone (E := E) (𝒟 := 𝒟) inc) := by
  intro p1 hp1 p2 hp2 a b ha hb _
  rcases hp1 with ⟨y1, s1, u1, hy1, hs1, hu1, h11, h12⟩
  rcases hp2 with ⟨y2, s2, u2, hy2, hs2, hu2, h21, h22⟩
  refine ⟨fun X => a * y1 X + b * y2 X, fun e => a * s1 e + b * s2 e, a * u1 + b * u2,
    fun X => add_nonneg (mul_nonneg ha (hy1 X)) (mul_nonneg hb (hy2 X)),
    fun e => add_nonneg (mul_nonneg ha (hs1 e)) (mul_nonneg hb (hs2 e)),
    add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hu2), ?_, ?_⟩
  · intro e
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h11 e, h21 e]
    have hsum : (∑ X : 𝒟, if inc X e then a * y1 X + b * y2 X else 0) =
        a * (∑ X : 𝒟, if inc X e then y1 X else 0) +
        b * (∑ X : 𝒟, if inc X e then y2 X else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> ring
    rw [hsum]; ring
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rw [h12, h22, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

private lemma dualCone_closed (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (hne : ∀ X : 𝒟, ∃ e : E, inc X e) :
    IsClosed (dualCone (E := E) (𝒟 := 𝒟) inc) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hmem htend
  choose y s u hy hs hu h1 h2 using hmem
  have h1_tend : ∀ e : E, Filter.Tendsto (fun n => (seq n).1 e) Filter.atTop (nhds (p.1 e)) :=
    fun e => ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp htend
  have h2_tend : Filter.Tendsto (fun n => (seq n).2) Filter.atTop (nhds p.2) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hbdd_e : ∀ e : E, ∃ B : ℝ, ∀ n, (seq n).1 e ≤ B := by
    intro e
    obtain ⟨B, hB⟩ := (h1_tend e).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N, hN⟩ := hB
    let B' := max B ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n => (seq n).1 e)
    refine ⟨B', fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_max_left _ _)
    · have hlt : n < N + 1 := by omega
      exact le_trans (Finset.le_sup' (fun k => (seq k).1 e) (Finset.mem_range.mpr hlt))
        (le_max_right _ _)
  choose Be hBe using hbdd_e
  let B : ℝ := max 0 (∑ e : E, max 0 (Be e))
  have hBe_le_B : ∀ e n, (seq n).1 e ≤ B := fun e n => by
    calc
      (seq n).1 e ≤ Be e := hBe e n
      _ ≤ max 0 (Be e) := le_max_right _ _
      _ ≤ ∑ e' : E, max 0 (Be e') :=
        Finset.single_le_sum (f := fun e' : E => max 0 (Be e'))
          (fun e' _ => le_max_left 0 (Be e')) (Finset.mem_univ e)
      _ ≤ B := le_max_right _ _
  have hbdd_r : ∃ R : ℝ, ∀ n, -(seq n).2 ≤ R := by
    obtain ⟨R, hR⟩ := (h2_tend.neg).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hR
    obtain ⟨N, hN⟩ := hR
    let R' := max R ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n => -(seq n).2)
    refine ⟨R', fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (hN n hn) (le_max_left _ _)
    · have hlt : n < N + 1 := by omega
      exact le_trans (Finset.le_sup' (fun k => -(seq k).2) (Finset.mem_range.mpr hlt))
        (le_max_right _ _)
  obtain ⟨R, hR⟩ := hbdd_r
  let U : ℝ := (Fintype.card 𝒟 : ℝ) * B + max 0 R
  let box : Set ((𝒟 → ℝ) × (E → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc 0 B) ×ˢ
    ((Set.pi Set.univ fun _ => Set.Icc 0 B) ×ˢ Set.Icc 0 U)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
  have hseq_in : ∀ n, (y n, s n, u n) ∈ box := by
    intro n
    have hy_le : ∀ X : 𝒟, y n X ≤ B := by
      intro X
      obtain ⟨e0, he0⟩ := hne X
      calc
        y n X = if inc X e0 then y n X else 0 := by rw [if_pos he0]
        _ ≤ ∑ X' : 𝒟, if inc X' e0 then y n X' else 0 := by
          refine Finset.single_le_sum (f := fun X' : 𝒟 => if inc X' e0 then y n X' else 0)
            (fun X' _ => ?_) (Finset.mem_univ X)
          split_ifs
          · exact hy n X'
          · exact le_rfl
        _ ≤ (∑ X' : 𝒟, if inc X' e0 then y n X' else 0) + s n e0 :=
          le_add_of_nonneg_right (hs n e0)
        _ = (seq n).1 e0 := (h1 n e0).symm
        _ ≤ B := hBe_le_B e0 n
    have hs_le : ∀ e : E, s n e ≤ B := by
      intro e
      have hsum_nn : 0 ≤ ∑ X' : 𝒟, if inc X' e then y n X' else 0 :=
        Finset.sum_nonneg fun X' _ => by split_ifs; exact hy n X'; exact le_rfl
      calc
        s n e ≤ (∑ X' : 𝒟, if inc X' e then y n X' else 0) + s n e :=
          le_add_of_nonneg_left hsum_nn
        _ = (seq n).1 e := (h1 n e).symm
        _ ≤ B := hBe_le_B e n
    have hu_le : u n ≤ U := by
      have hsum_y : ∑ X : 𝒟, y n X ≤ (Fintype.card 𝒟 : ℝ) * B := by
        calc
          ∑ X : 𝒟, y n X ≤ ∑ _X : 𝒟, B := Finset.sum_le_sum fun X _ => hy_le X
          _ = (Fintype.card 𝒟 : ℝ) * B := by simp
      have hu_eq : u n = (∑ X : 𝒟, y n X) + (-(seq n).2) := by linarith [h2 n]
      rw [hu_eq]
      exact add_le_add hsum_y (le_trans (hR n) (le_max_right 0 R))
    exact ⟨fun X _ => ⟨hy n X, hy_le X⟩, fun e _ => ⟨hs n e, hs_le e⟩, ⟨hu n, hu_le⟩⟩
  obtain ⟨⟨y0, s0, u0⟩, hmem0, φ, hφ, htend0⟩ := hbox_compact.tendsto_subseq hseq_in
  have hy_tend : ∀ X, Filter.Tendsto (fun k => y (φ k) X) Filter.atTop (nhds (y0 X)) :=
    fun X => ((continuous_apply X).comp continuous_fst).continuousAt.tendsto.comp htend0
  have hs_tend : ∀ e, Filter.Tendsto (fun k => s (φ k) e) Filter.atTop (nhds (s0 e)) :=
    fun e => ((continuous_apply e).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp htend0
  have hu_tend : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds u0) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend0
  refine ⟨y0, s0, u0, fun X => (hmem0.1 X trivial).1, fun e => (hmem0.2.1 e trivial).1,
    hmem0.2.2.1, ?_, ?_⟩
  · intro e
    have hL : Filter.Tendsto (fun k => (seq (φ k)).1 e) Filter.atTop (nhds (p.1 e)) :=
      (h1_tend e).comp hφ.tendsto_atTop
    have hR' : Filter.Tendsto
        (fun k => (∑ X : 𝒟, if inc X e then y (φ k) X else 0) + s (φ k) e)
        Filter.atTop (nhds ((∑ X : 𝒟, if inc X e then y0 X else 0) + s0 e)) := by
      refine Filter.Tendsto.add ?_ (hs_tend e)
      refine tendsto_finsetSum _ fun X _ => ?_
      split_ifs
      · exact hy_tend X
      · exact tendsto_const_nhds
    have heq : (fun k => (seq (φ k)).1 e) =
        (fun k => (∑ X : 𝒟, if inc X e then y (φ k) X else 0) + s (φ k) e) :=
      funext fun k => h1 (φ k) e
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR'
  · have hL : Filter.Tendsto (fun k => (seq (φ k)).2) Filter.atTop (nhds p.2) :=
      h2_tend.comp hφ.tendsto_atTop
    have hR' : Filter.Tendsto (fun k => (∑ X : 𝒟, y (φ k) X) - u (φ k))
        Filter.atTop (nhds ((∑ X : 𝒟, y0 X) - u0)) :=
      (tendsto_finsetSum _ fun X _ => hy_tend X).sub hu_tend
    have heq : (fun k => (seq (φ k)).2) = (fun k => (∑ X : 𝒟, y (φ k) X) - u (φ k)) :=
      funext fun k => h2 (φ k)
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR'

/-- Strong LP duality: minimum fractional dijoin cost equals maximum fractional packing value. -/
lemma strong_duality [DecidableEq E] [DecidableEq 𝒟]
    (inc : 𝒟 → E → Prop) [∀ X e, Decidable (inc X e)]
    (hne : ∀ X : 𝒟, ∃ e : E, inc X e) (c : E → ℕ)
    {x : E → ℝ} {y : 𝒟 → ℝ}
    (hx : PrimalFeas inc x) (hxmin : ∀ x', PrimalFeas inc x' → primalObj c x ≤ primalObj c x')
    (hy : DualFeas inc c y) (hymax : ∀ y', DualFeas inc c y' → dualObj y' ≤ dualObj y) :
    primalObj c x = dualObj y := by
  apply le_antisymm _ (weak_duality inc c hx hy)
  set d := dualObj y
  have hd_nn : 0 ≤ d := Finset.sum_nonneg fun X _ => hy.1 X
  suffices h : ∀ ε > 0, primalObj c x ≤ d + ε by
    by_contra hlt
    push Not at hlt
    have := h ((primalObj c x - d) / 2) (by linarith)
    linarith
  intro ε hε
  let p : (E → ℝ) × ℝ := (fun e => (c e : ℝ), d + ε)
  have hp_not : p ∉ dualCone (E := E) (𝒟 := 𝒟) inc := by
    rintro ⟨y', s', u', hy', hs', hu', h1, h2⟩
    have hy'feas : DualFeas inc c y' := by
      refine ⟨hy', fun e => ?_⟩
      have := h1 e
      dsimp [p] at this
      linarith [hs' e]
    have hle : dualObj y' ≤ d := hymax y' hy'feas
    dsimp [p] at h2
    dsimp [dualObj] at hle
    linarith
  obtain ⟨f, α, hfp, hfk⟩ :=
    geometric_hahn_banach_point_closed (dualCone_convex inc) (dualCone_closed inc hne) hp_not
  have hzero_mem : (0 : (E → ℝ) × ℝ) ∈ dualCone (E := E) (𝒟 := 𝒟) inc :=
    ⟨0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, le_rfl, fun _ => by simp, by simp⟩
  have hα_neg : α < 0 := by
    have := hfk _ hzero_mem
    rwa [map_zero] at this
  have hcone_nonneg : ∀ z ∈ dualCone (E := E) (𝒟 := 𝒟) inc, 0 ≤ f z := by
    intro z hz
    by_contra hneg
    push Not at hneg
    let t : ℝ := (-α + 1) / (-f z)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have htz : t • z ∈ dualCone (E := E) (𝒟 := 𝒟) inc := by
      rcases hz with ⟨y', s', u', hy', hs', hu', h1, h2⟩
      refine ⟨fun X => t * y' X, fun e => t * s' e, t * u',
        fun X => mul_nonneg (le_of_lt ht_pos) (hy' X),
        fun e => mul_nonneg (le_of_lt ht_pos) (hs' e),
        mul_nonneg (le_of_lt ht_pos) hu', ?_, ?_⟩
      · intro e
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, h1 e]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs <;> ring
      · simp only [Prod.smul_snd, smul_eq_mul, h2]
        rw [mul_sub, Finset.mul_sum]
    have h1 := hfk _ htz
    rw [map_smul, smul_eq_mul] at h1
    have h2 : t * f z = α - 1 := by
      dsimp [t]
      field_simp [ne_of_lt hneg]
      ring
    linarith
  have hfp_neg : f p < 0 := lt_trans hfp hα_neg
  let w : E → ℝ := fun e => f (Pi.single e (1 : ℝ), 0)
  let μ : ℝ := -f (0, (1 : ℝ))
  have hf_eval : ∀ (b : E → ℝ) (r : ℝ), f (b, r) = (∑ e : E, b e * w e) - μ * r := by
    intro b r
    have hdecomp : (b, r) =
        (∑ e : E, b e • (Pi.single e (1 : ℝ), (0 : ℝ))) + r • ((0 : E → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · funext e
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, mul_zero, add_zero, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne'; simp [hne'.symm]
        · intro h; exact (h (Finset.mem_univ e)).elim
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, w, μ]
    ring
  have hw_nn : ∀ e : E, 0 ≤ w e := by
    intro e
    apply hcone_nonneg
    refine ⟨0, Pi.single e 1, 0, fun _ => le_rfl, fun e' => ?_, le_rfl, ?_, by simp⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · intro e'; simp
  have hμ_nn : 0 ≤ μ := by
    have hmem : ((0 : E → ℝ), (-1 : ℝ)) ∈ dualCone (E := E) (𝒟 := 𝒟) inc :=
      ⟨0, 0, 1, fun _ => le_rfl, fun _ => le_rfl, zero_le_one, fun _ => by simp, by simp⟩
    have := hcone_nonneg _ hmem
    rw [hf_eval] at this
    simp at this
    exact this
  have hfp_eq : f p = (∑ e : E, (c e : ℝ) * w e) - μ * (d + ε) := hf_eval _ _
  have hsum_cw_nn : 0 ≤ ∑ e : E, (c e : ℝ) * w e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hw_nn e)
  have hμ_pos : 0 < μ := by
    by_contra hle
    have hμ0 : μ = 0 := le_antisymm (not_lt.mp hle) hμ_nn
    rw [hμ0] at hfp_eq
    linarith
  let x' : E → ℝ := fun e => w e / μ
  have hx'_feas : PrimalFeas inc x' := by
    refine ⟨fun e => div_nonneg (hw_nn e) (le_of_lt hμ_pos), fun X => ?_⟩
    have hmem : (fun e => if inc X e then (1 : ℝ) else 0, (1 : ℝ)) ∈
        dualCone (E := E) (𝒟 := 𝒟) inc := by
      refine ⟨Pi.single X 1, 0, 0, fun X' => ?_, fun _ => le_rfl, le_rfl, ?_, ?_⟩
      · simp only [Pi.single_apply]; split_ifs <;> norm_num
      · intro e
        simp only [Pi.zero_apply, add_zero]
        rw [Finset.sum_eq_single X]
        · simp [Pi.single_eq_same]
        · intro X' _ hne'; simp [Pi.single_eq_of_ne hne']
        · intro h; exact (h (Finset.mem_univ X)).elim
      · simp
    have hfx := hcone_nonneg _ hmem
    rw [hf_eval] at hfx
    have hsum_eq : (∑ e : E, (if inc X e then (1 : ℝ) else 0) * w e) =
        ∑ e : E, if inc X e then w e else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hsum_eq, mul_one] at hfx
    have hdiv : 1 ≤ (∑ e : E, if inc X e then w e else 0) / μ := by
      rw [le_div_iff₀ hμ_pos]
      linarith
    calc
      (1 : ℝ) ≤ (∑ e : E, if inc X e then w e else 0) / μ := hdiv
      _ = ∑ e : E, if inc X e then x' e else 0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · rfl
        · simp
  have hobj_lt : primalObj c x' < d + ε := by
    have h1 : (∑ e : E, (c e : ℝ) * w e) < μ * (d + ε) := by linarith
    have h2 : primalObj c x' = (∑ e : E, (c e : ℝ) * w e) / μ := by
      simp only [primalObj, x', Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [h2, div_lt_iff₀ hμ_pos]
    linarith
  exact le_trans (hxmin x' hx'_feas) (le_of_lt hobj_lt)

end LPDuality

section Uncrossing

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

/-- A family of source sets is cross-free if no two members cross. -/
def CrossFree (L : Finset (SourceSet tail head)) : Prop :=
  ∀ U ∈ L, ∀ W ∈ L, U.1 ⊆ W.1 ∨ W.1 ⊆ U.1 ∨ Disjoint U.1 W.1 ∨ U.1 ∪ W.1 = Finset.univ

/-- Exact modular indicator identity for two source sets. -/
lemma dicut_modular_indicator (U W : SourceSet tail head) (e : E) :
    (if e ∈ dicut tail head (U.1 ∩ W.1) then (1 : ℝ) else 0) +
    (if e ∈ dicut tail head (U.1 ∪ W.1) then (1 : ℝ) else 0) =
    (if e ∈ dicut tail head U.1 then (1 : ℝ) else 0) +
    (if e ∈ dicut tail head W.1 then (1 : ℝ) else 0) := by
  simp only [mem_dicut, Finset.mem_inter, Finset.mem_union]
  by_cases htu : tail e ∈ U.1 <;> by_cases htw : tail e ∈ W.1 <;>
    by_cases hhu : head e ∈ U.1 <;> by_cases hhw : head e ∈ W.1
  all_goals
    first
    | exact (U.2.2.2 e ⟨htu, hhu⟩).elim
    | exact (W.2.2.2 e ⟨htw, hhw⟩).elim
    | simp [htu, htw, hhu, hhw]

/-- Every optimal dual packing problem admits an optimal dual packing with cross-free support. -/
lemma exists_crossFree_optimal_dual (hconn : (underlying tail head).Connected) (c : E → ℕ) :
    ∃ y : SourceSet tail head → ℝ,
      DualFeas (fun X e => e ∈ dicut tail head X.1) c y ∧
      (∀ y' : SourceSet tail head → ℝ,
        DualFeas (fun X e => e ∈ dicut tail head X.1) c y' → dualObj y' ≤ dualObj y) ∧
      CrossFree tail head (Finset.univ.filter fun X => 0 < y X) := by
  let inc : SourceSet tail head → E → Prop := fun X e => e ∈ dicut tail head X.1
  have hne : ∀ X : SourceSet tail head, ∃ e : E, inc X e :=
    fun X => dicut_nonempty_of_connected tail head hconn X.2
  obtain ⟨y0, hy0, hy0max⟩ := exists_optimal_dual inc hne c
  let opt : ℝ := dualObj y0
  let OptSet : Set (SourceSet tail head → ℝ) := {y | DualFeas inc c y ∧ dualObj y = opt}
  have hOpt_compact : IsCompact OptSet := by
    have hclosed : IsClosed {y : SourceSet tail head → ℝ | dualObj y = opt} :=
      isClosed_eq (continuous_finsetSum _ fun X _ => continuous_apply X) continuous_const
    exact (isCompact_dualFeas inc hne c).inter_right hclosed
  have hOpt_nonempty : OptSet.Nonempty := ⟨y0, hy0, rfl⟩
  let Φ : (SourceSet tail head → ℝ) → ℝ :=
    fun y => ∑ X : SourceSet tail head, y X * ((X.1.card : ℝ) ^ 2)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun X _ => (continuous_apply X).mul continuous_const
  obtain ⟨y, hyOpt, hyΦmax⟩ := hOpt_compact.exists_isMaxOn hOpt_nonempty hΦ_cont.continuousOn
  refine ⟨y, hyOpt.1, fun y' hy' => by rw [hyOpt.2]; exact hy0max y' hy', ?_⟩
  intro U hU W hW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU hW
  by_contra hcross
  push Not at hcross
  rcases hcross with ⟨hUnotW, hWnotU, hnotDisj, hUnu⟩
  have hInter_ne : (U.1 ∩ W.1).Nonempty := by
    rw [Finset.not_disjoint_iff] at hnotDisj
    obtain ⟨v, hvU, hvW⟩ := hnotDisj
    exact ⟨v, Finset.mem_inter.mpr ⟨hvU, hvW⟩⟩
  have hInter_nu : U.1 ∩ W.1 ≠ Finset.univ := by
    intro h
    apply U.2.2.1
    exact Finset.eq_univ_iff_forall.mpr fun v => (Finset.mem_inter.mp (h ▸ Finset.mem_univ v)).1
  have hInter_noin : ∀ e : E, ¬ (tail e ∉ U.1 ∩ W.1 ∧ head e ∈ U.1 ∩ W.1) := by
    intro e ⟨ht, hh⟩
    rw [Finset.mem_inter] at ht hh
    push Not at ht
    by_cases htu : tail e ∈ U.1
    · exact W.2.2.2 e ⟨ht htu, hh.2⟩
    · exact U.2.2.2 e ⟨htu, hh.1⟩
  have hUnion_ne : (U.1 ∪ W.1).Nonempty := by
    obtain ⟨v, hv⟩ := U.2.1
    exact ⟨v, Finset.mem_union_left _ hv⟩
  have hUnion_noin : ∀ e : E, ¬ (tail e ∉ U.1 ∪ W.1 ∧ head e ∈ U.1 ∪ W.1) := by
    intro e ⟨ht, hh⟩
    rw [Finset.mem_union] at ht hh
    push Not at ht
    rcases hh with hhu | hhw
    · exact U.2.2.2 e ⟨ht.1, hhu⟩
    · exact W.2.2.2 e ⟨ht.2, hhw⟩
  let Ui : SourceSet tail head := ⟨U.1 ∩ W.1, hInter_ne, hInter_nu, hInter_noin⟩
  let Uu : SourceSet tail head := ⟨U.1 ∪ W.1, hUnion_ne, hUnu, hUnion_noin⟩
  have hUW_ne : U ≠ W := fun h => hUnotW (h ▸ Finset.Subset.rfl)
  let ε : ℝ := min (y U) (y W)
  have hε_pos : 0 < ε := lt_min hU hW
  let y' : SourceSet tail head → ℝ := fun X =>
    y X + (if X = Ui then ε else 0) + (if X = Uu then ε else 0)
        - (if X = U then ε else 0) - (if X = W then ε else 0)
  have hy'_nn : ∀ X, 0 ≤ y' X := by
    intro X
    dsimp [y']
    have h1 : 0 ≤ if X = Ui then ε else 0 := by split_ifs; exact le_of_lt hε_pos; exact le_rfl
    have h2 : 0 ≤ if X = Uu then ε else 0 := by split_ifs; exact le_of_lt hε_pos; exact le_rfl
    by_cases hXU : X = U
    · subst hXU
      rw [if_pos rfl, if_neg hUW_ne]
      have : ε ≤ y X := min_le_left _ _
      linarith
    · by_cases hXW : X = W
      · subst hXW
        rw [if_neg hXU, if_pos rfl]
        have : ε ≤ y X := min_le_right _ _
        linarith
      · rw [if_neg hXU, if_neg hXW]
        linarith [hyOpt.1.1 X]
  have hy'_cap : ∀ e : E, (∑ X : SourceSet tail head, if inc X e then y' X else 0) =
      ∑ X : SourceSet tail head, if inc X e then y X else 0 := by
    intro e
    have hsplit : ∀ (A : SourceSet tail head),
        (∑ X : SourceSet tail head, if inc X e then (if X = A then ε else 0) else 0) =
        ε * (if inc A e then (1 : ℝ) else 0) := by
      intro A
      rw [Finset.sum_eq_single A]
      · by_cases h : inc A e <;> simp [h]
      · intro X _ hne'; simp [hne']
      · intro h; exact (h (Finset.mem_univ A)).elim
    have hexpand : (∑ X : SourceSet tail head, if inc X e then y' X else 0) =
        (∑ X : SourceSet tail head, if inc X e then y X else 0) +
        (∑ X : SourceSet tail head, if inc X e then (if X = Ui then ε else 0) else 0) +
        (∑ X : SourceSet tail head, if inc X e then (if X = Uu then ε else 0) else 0) -
        (∑ X : SourceSet tail head, if inc X e then (if X = U then ε else 0) else 0) -
        (∑ X : SourceSet tail head, if inc X e then (if X = W then ε else 0) else 0) := by
      simp only [y', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> ring
    rw [hexpand, hsplit Ui, hsplit Uu, hsplit U, hsplit W]
    have hmod := dicut_modular_indicator tail head U W e
    dsimp [inc, Ui, Uu] at hmod ⊢
    nlinarith
  have hy'_feas : DualFeas inc c y' :=
    ⟨hy'_nn, fun e => by rw [hy'_cap e]; exact hyOpt.1.2 e⟩
  have hy'_obj : dualObj y' = opt := by
    have hsum_single : ∀ (A : SourceSet tail head),
        (∑ X : SourceSet tail head, if X = A then ε else 0) = ε := by
      intro A; simp
    have : dualObj y' = dualObj y + ε + ε - ε - ε := by
      simp only [dualObj, y', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_single]
    linarith [hyOpt.2]
  have hΦ_gt : Φ y < Φ y' := by
    have hsum_sq : ∀ (A : SourceSet tail head),
        (∑ X : SourceSet tail head, (if X = A then ε else 0) * ((X.1.card : ℝ) ^ 2)) =
        ε * ((A.1.card : ℝ) ^ 2) := by
      intro A
      rw [Finset.sum_eq_single A]
      · simp
      · intro X _ hne'; simp [hne']
      · intro h; exact (h (Finset.mem_univ A)).elim
    have hΦ_eq : Φ y' = Φ y + ε * ((Ui.1.card : ℝ) ^ 2) + ε * ((Uu.1.card : ℝ) ^ 2)
        - ε * ((U.1.card : ℝ) ^ 2) - ε * ((W.1.card : ℝ) ^ 2) := by
      have hexp : ∀ X : SourceSet tail head,
          y' X * ((X.1.card : ℝ) ^ 2) =
          y X * ((X.1.card : ℝ) ^ 2) +
          (if X = Ui then ε else 0) * ((X.1.card : ℝ) ^ 2) +
          (if X = Uu then ε else 0) * ((X.1.card : ℝ) ^ 2) -
          (if X = U then ε else 0) * ((X.1.card : ℝ) ^ 2) -
          (if X = W then ε else 0) * ((X.1.card : ℝ) ^ 2) := fun X => by dsimp [y']; ring
      simp only [Φ, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_sq]
    have ha_pos : 1 ≤ (U.1 \ W.1).card := by
      rw [Finset.one_le_card, Finset.sdiff_nonempty]
      exact hUnotW
    have hb_pos : 1 ≤ (W.1 \ U.1).card := by
      rw [Finset.one_le_card, Finset.sdiff_nonempty]
      exact hWnotU
    have hcU : U.1.card = (U.1 ∩ W.1).card + (U.1 \ W.1).card := by
      have := Finset.card_sdiff_add_card_inter U.1 W.1
      omega
    have hcW : W.1.card = (U.1 ∩ W.1).card + (W.1 \ U.1).card := by
      have := Finset.card_sdiff_add_card_inter W.1 U.1
      rw [Finset.inter_comm] at this
      omega
    have hcUu : (U.1 ∪ W.1).card + (U.1 ∩ W.1).card = U.1.card + W.1.card :=
      Finset.card_union_add_card_inter U.1 W.1
    have hsq_pos : ((U.1.card : ℝ) ^ 2) + ((W.1.card : ℝ) ^ 2) <
        ((Ui.1.card : ℝ) ^ 2) + ((Uu.1.card : ℝ) ^ 2) := by
      have ha : (1 : ℝ) ≤ ((U.1 \ W.1).card : ℝ) := by exact_mod_cast ha_pos
      have hb : (1 : ℝ) ≤ ((W.1 \ U.1).card : ℝ) := by exact_mod_cast hb_pos
      have h1 : (U.1.card : ℝ) = ((U.1 ∩ W.1).card : ℝ) + ((U.1 \ W.1).card : ℝ) := by
        exact_mod_cast hcU
      have h2 : (W.1.card : ℝ) = ((U.1 ∩ W.1).card : ℝ) + ((W.1 \ U.1).card : ℝ) := by
        exact_mod_cast hcW
      have h3 : ((U.1 ∪ W.1).card : ℝ) + ((U.1 ∩ W.1).card : ℝ) =
          (U.1.card : ℝ) + (W.1.card : ℝ) := by exact_mod_cast hcUu
      dsimp [Ui, Uu]
      nlinarith
    nlinarith
  have hle : Φ y' ≤ Φ y := hyΦmax ⟨hy'_feas, hy'_obj⟩
  linarith

end Uncrossing

section BreakpointAveraging

/-- Weighted sum of a function on consecutive intervals of a list of points. -/
def segSum : List ℝ → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, f => (b - a) * f a + segSum (b :: rest) f

lemma segSum_add (l : List ℝ) (f g : ℝ → ℝ) :
    segSum l (fun t => f t + g t) = segSum l f + segSum l g := by
  match l with
  | [] => simp [segSum]
  | [_] => simp [segSum]
  | a :: b :: rest =>
    simp only [segSum]
    rw [segSum_add (b :: rest) f g]
    ring

lemma segSum_const_mul (l : List ℝ) (c : ℝ) (f : ℝ → ℝ) :
    segSum l (fun t => c * f t) = c * segSum l f := by
  match l with
  | [] => simp [segSum]
  | [_] => simp [segSum]
  | a :: b :: rest =>
    simp only [segSum]
    rw [segSum_const_mul (b :: rest) c f]
    ring

lemma segSum_zero (l : List ℝ) : segSum l (fun _ => (0 : ℝ)) = 0 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp [segSum, segSum_zero (b :: rest)]

lemma segSum_sum {ι : Type*} (s : Finset ι) (l : List ℝ) (f : ι → ℝ → ℝ) :
    segSum l (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, segSum l (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [segSum_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [segSum_add, ih]

lemma segSum_const (a : ℝ) (rest : List ℝ) (c : ℝ) :
    segSum (a :: rest) (fun _ => c) = ((a :: rest).getLast (List.cons_ne_nil _ _) - a) * c := by
  induction rest generalizing a with
  | nil => simp [segSum]
  | cons b rest ih =>
    simp only [segSum, List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih b]
    ring

lemma floor_add_eq_of_lt_one_sub_fract (α t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 - Int.fract α) :
    ⌊α + t⌋ = ⌊α⌋ := by
  rw [Int.floor_eq_iff]
  have hfract : Int.fract α = α - ⌊α⌋ := rfl
  have hfn : 0 ≤ Int.fract α := Int.fract_nonneg α
  constructor <;> linarith

lemma floor_add_eq_of_ge_one_sub_fract (α t : ℝ) (ht1 : t < 1) (ht : 1 - Int.fract α ≤ t) :
    ⌊α + t⌋ = ⌊α⌋ + 1 := by
  rw [Int.floor_eq_iff]
  have hfract : Int.fract α = α - ⌊α⌋ := rfl
  have hfl : Int.fract α < 1 := Int.fract_lt_one α
  push_cast
  constructor <;> linarith

lemma segSum_floor_of_ge (α : ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· ≤ ·) →
      1 - Int.fract α ≤ a →
      (a :: rest).getLast (List.cons_ne_nil _ _) ≤ 1 →
      segSum (a :: rest) (fun t => (⌊α + t⌋ : ℝ)) =
        ((a :: rest).getLast (List.cons_ne_nil _ _) - a) * ((⌊α⌋ : ℝ) + 1) := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro _ _ _
    simp [segSum]
  | cons b rest ih =>
    intro hpair ha hlast
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hpair' : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast' : (b :: rest).getLast (List.cons_ne_nil _ _) ≤ 1 := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlast
    have hble : b ≤ (b :: rest).getLast (List.cons_ne_nil _ _) := by
      rcases rest with _ | ⟨c, rest'⟩
      · simp
      · exact (List.pairwise_cons.mp hpair').1 _ (List.getLast_mem _)
    simp only [segSum, List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih b hpair' (le_trans ha hab) hlast']
    by_cases heq : a = b
    · subst heq; ring
    · have ha_lt_1 : a < 1 := lt_of_lt_of_le (lt_of_le_of_ne hab heq) (le_trans hble hlast')
      have hfl := floor_add_eq_of_ge_one_sub_fract α a ha_lt_1 ha
      rw [hfl]
      push_cast
      ring

lemma segSum_floor_of_mem (α : ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· ≤ ·) →
      0 ≤ a →
      (a :: rest).getLast (List.cons_ne_nil _ _) ≤ 1 →
      (1 - Int.fract α) ∈ a :: rest →
      segSum (a :: rest) (fun t => (⌊α + t⌋ : ℝ)) =
        ((1 - Int.fract α) - a) * (⌊α⌋ : ℝ) +
        ((a :: rest).getLast (List.cons_ne_nil _ _) - (1 - Int.fract α)) * ((⌊α⌋ : ℝ) + 1) := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro _ _ _ hmem
    simp only [List.mem_singleton] at hmem
    simp [segSum, hmem]
  | cons b rest ih =>
    intro hpair ha0 hlast hmem
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hpair' : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast' : (b :: rest).getLast (List.cons_ne_nil _ _) ≤ 1 := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlast
    by_cases hge : 1 - Int.fract α ≤ a
    · have ha_le : a ≤ 1 - Int.fract α := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpair).1 _ hmem'
      have heq : 1 - Int.fract α = a := le_antisymm hge ha_le
      rw [segSum_floor_of_ge α a (b :: rest) hpair hge hlast, heq]
      ring
    · push Not at hge
      have hmem' : 1 - Int.fract α ∈ b :: rest := by
        rcases List.mem_cons.mp hmem with heq | hmem'
        · linarith
        · exact hmem'
      simp only [segSum, List.getLast_cons (List.cons_ne_nil b rest)]
      rw [floor_add_eq_of_lt_one_sub_fract α a ha0 hge]
      rw [ih b hpair' (le_trans ha0 hab) hlast' hmem']
      ring

/-- If a piecewise weighted sum on a sorted list is at least `C * (last - head)`, some interval left endpoint achieves `≥ C`. -/
lemma exists_pt_of_segSum_ge (F : ℝ → ℝ) (C : ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· ≤ ·) →
      a < (a :: rest).getLast (List.cons_ne_nil _ _) →
      C * ((a :: rest).getLast (List.cons_ne_nil _ _) - a) ≤ segSum (a :: rest) F →
      ∃ t, a ≤ t ∧ t < (a :: rest).getLast (List.cons_ne_nil _ _) ∧ C ≤ F t := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro _ hlt _
    simp at hlt
  | cons b rest ih =>
    intro hpair hlt hsum
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hpair' : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast_eq : (a :: b :: rest).getLast (List.cons_ne_nil _ _) =
        (b :: rest).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil b rest)
    rw [hlast_eq] at hlt hsum ⊢
    simp only [segSum] at hsum
    have hble : b ≤ (b :: rest).getLast (List.cons_ne_nil _ _) := by
      rcases rest with _ | ⟨c, rest'⟩
      · simp
      · exact (List.pairwise_cons.mp hpair').1 _ (List.getLast_mem _)
    by_cases hCF : C ≤ F a
    · by_cases hab_lt : a < b
      · exact ⟨a, le_rfl, lt_of_lt_of_le hab_lt hble, hCF⟩
      · have hab_eq : a = b := le_antisymm hab (not_lt.mp hab_lt)
        subst hab_eq
        have hsum' : C * ((a :: rest).getLast (List.cons_ne_nil _ _) - a) ≤ segSum (a :: rest) F := by
          linarith
        exact ih a hpair' hlt hsum'
    · push Not at hCF
      have hterm : (b - a) * F a ≤ C * (b - a) := by
        nlinarith
      have hsum' : C * ((b :: rest).getLast (List.cons_ne_nil _ _) - b) ≤ segSum (b :: rest) F := by
        linarith
      by_cases hblt : b < (b :: rest).getLast (List.cons_ne_nil _ _)
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih b hpair' hblt hsum'
        exact ⟨t, le_trans hab ht1, ht2, ht3⟩
      · have hbeq : b = (b :: rest).getLast (List.cons_ne_nil _ _) := le_antisymm hble (not_lt.mp hblt)
        have hab_lt : a < b := by linarith
        have hzero : segSum (b :: rest) F = 0 := by
          have hall : ∀ (x : ℝ) (r : List ℝ), (x :: r).Pairwise (· ≤ ·) →
              (x :: r).getLast (List.cons_ne_nil _ _) = x → segSum (x :: r) F = 0 := by
            intro x r
            induction r generalizing x with
            | nil => intro _ _; rfl
            | cons y r' ihr =>
              intro hp hl
              have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
              have hyx : y ≤ x := by
                have := (List.pairwise_cons.mp hp).2
                rw [List.getLast_cons (List.cons_ne_nil y r')] at hl
                rcases r' with _ | ⟨z, r''⟩
                · simp at hl; exact le_of_eq hl
                · rw [← hl]; exact (List.pairwise_cons.mp this).1 _ (List.getLast_mem _)
              have hyeq : y = x := le_antisymm hyx hxy
              subst hyeq
              simp only [segSum, sub_self, zero_mul, zero_add]
              rw [List.getLast_cons (List.cons_ne_nil y r')] at hl
              exact ihr y (List.pairwise_cons.mp hp).2 hl
          exact hall b rest hpair' hbeq.symm
        rw [← hbeq, hzero] at hsum
        nlinarith

/-- For any finite family of reals `p` and coefficients `coeff`, there exists `t ∈ [0, 1)`
such that the `t`-shifted floor combination is at least the unrounded combination. -/
lemma exists_shift_ge {N : Type*} [Fintype N] (p coeff : N → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      (∑ w : N, coeff w * p w) ≤ ∑ w : N, coeff w * (⌊p w + t⌋ : ℝ) := by
  classical
  let B : Finset ℝ :=
    insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image fun w : N => 1 - Int.fract (p w)))
  let ts : List ℝ := B.sort (· ≤ ·)
  have hpair : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort B (· ≤ ·)
  have hmem_iff : ∀ x : ℝ, x ∈ ts ↔ x ∈ B := fun x => Finset.mem_sort (· ≤ ·)
  have hB_bounds : ∀ x ∈ B, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨w, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have h1 := Int.fract_nonneg (p w)
      have h2 := Int.fract_lt_one (p w)
      constructor <;> linarith
  have h0_mem : (0 : ℝ) ∈ ts := (hmem_iff 0).mpr (by simp [B])
  have h1_mem : (1 : ℝ) ∈ ts := (hmem_iff 1).mpr (by simp [B])
  cases hts : ts with
  | nil =>
    rw [hts] at h0_mem
    simp at h0_mem
  | cons a rest =>
    rw [hts] at hpair hmem_iff h0_mem h1_mem
    have ha0 : a = 0 := by
      have ha_nn : 0 ≤ a := (hB_bounds a ((hmem_iff a).mp (List.mem_cons_self ..))).1
      have ha_le_0 : a ≤ 0 := by
        rcases List.mem_cons.mp h0_mem with h | h
        · exact le_of_eq h.symm
        · exact (List.pairwise_cons.mp hpair).1 0 h
      exact le_antisymm ha_le_0 ha_nn
    have hlast1 : (a :: rest).getLast (List.cons_ne_nil _ _) = 1 := by
      have hl_mem : (a :: rest).getLast (List.cons_ne_nil _ _) ∈ a :: rest := List.getLast_mem _
      have hl_le : (a :: rest).getLast (List.cons_ne_nil _ _) ≤ 1 :=
        (hB_bounds _ ((hmem_iff _).mp hl_mem)).2
      have h1_le : 1 ≤ (a :: rest).getLast (List.cons_ne_nil _ _) := by
        have hlast_max : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
            ∀ x ∈ l, x ≤ l.getLast hl := by
          intro l hl hp x hx
          induction l with
          | nil => exact (hl rfl).elim
          | cons u r ih =>
            rcases r with _ | ⟨v, r'⟩
            · simp only [List.mem_singleton] at hx
              simp [hx]
            · rw [List.getLast_cons (List.cons_ne_nil v r')]
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact (List.pairwise_cons.mp hp).1 _ (List.getLast_mem _)
              · exact ih (List.cons_ne_nil v r') (List.pairwise_cons.mp hp).2 hx'
        exact hlast_max (a :: rest) (List.cons_ne_nil _ _) hpair 1 h1_mem
      exact le_antisymm hl_le h1_le
    let F : ℝ → ℝ := fun t => ∑ w : N, coeff w * (⌊p w + t⌋ : ℝ)
    have hseg_eq : segSum (a :: rest) F = ∑ w : N, coeff w * p w := by
      dsimp [F]
      rw [segSum_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [segSum_const_mul]
      have hbw_mem : 1 - Int.fract (p w) ∈ a :: rest :=
        (hmem_iff _).mpr (by simp [B])
      rw [segSum_floor_of_mem (p w) a rest hpair (by linarith) (by linarith) hbw_mem, hlast1, ha0]
      have hfract : Int.fract (p w) = p w - ⌊p w⌋ := rfl
      rw [hfract]
      ring
    have hge : (∑ w : N, coeff w * p w) * ((a :: rest).getLast (List.cons_ne_nil _ _) - a) ≤
        segSum (a :: rest) F := by
      rw [hseg_eq, hlast1, ha0]
      linarith
    obtain ⟨t, ht0, ht1, htF⟩ :=
      exists_pt_of_segSum_ge F (∑ w : N, coeff w * p w) a rest hpair (by linarith) hge
    rw [ha0] at ht0
    rw [hlast1] at ht1
    exact ⟨t, ht0, ht1, htF⟩

end BreakpointAveraging

section PotentialRounding

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

/-- Canonical root-avoiding representative of a source set. -/
def canonS (r0 : V) (X : SourceSet tail head) : Finset V :=
  if r0 ∈ X.1 then X.1ᶜ else X.1

/-- Sign of a source set relative to root `r0`: `+1` if `r0 ∉ X`, `-1` if `r0 ∈ X`. -/
def signS (r0 : V) (X : SourceSet tail head) : ℤ :=
  if r0 ∈ X.1 then -1 else 1

omit [Fintype E] [DecidableEq E] in
lemma r0_not_mem_canonS (r0 : V) (X : SourceSet tail head) :
    r0 ∉ canonS tail head r0 X := by
  unfold canonS
  split_ifs with h
  · simp [h]
  · exact h

omit [DecidableEq E] in
lemma canonS_inj (hconn : (underlying tail head).Connected) (r0 : V)
    (U W : SourceSet tail head) (h : canonS tail head r0 U = canonS tail head r0 W) :
    U = W := by
  unfold canonS at h
  split_ifs at h with hU hW
  · exact Subtype.ext (compl_injective h)
  · exfalso
    obtain ⟨e, he⟩ := dicut_nonempty_of_connected tail head hconn W.2
    rw [mem_dicut] at he
    have htU : tail e ∉ U.1 := Finset.mem_compl.mp (h.symm ▸ he.1)
    have hhU : head e ∈ U.1 := by
      by_contra hh
      have : head e ∈ U.1ᶜ := Finset.mem_compl.mpr hh
      exact he.2 (h ▸ this)
    exact U.2.2.2 e ⟨htU, hhU⟩
  · exfalso
    obtain ⟨e, he⟩ := dicut_nonempty_of_connected tail head hconn U.2
    rw [mem_dicut] at he
    have htW : tail e ∉ W.1 := Finset.mem_compl.mp (h ▸ he.1)
    have hhW : head e ∈ W.1 := by
      by_contra hh
      have : head e ∈ W.1ᶜ := Finset.mem_compl.mpr hh
      exact he.2 (h.symm ▸ this)
    exact W.2.2.2 e ⟨htW, hhW⟩
  · exact Subtype.ext h

omit [Fintype E] [DecidableEq E] in
lemma canonS_laminar (r0 : V) {L : Finset (SourceSet tail head)}
    (hcf : CrossFree tail head L) {U W : SourceSet tail head} (hU : U ∈ L) (hW : W ∈ L) :
    canonS tail head r0 U ⊆ canonS tail head r0 W ∨
    canonS tail head r0 W ⊆ canonS tail head r0 U ∨
    Disjoint (canonS tail head r0 U) (canonS tail head r0 W) := by
  have hrel := hcf U hU W hW
  by_cases hUr : r0 ∈ U.1 <;> by_cases hWr : r0 ∈ W.1 <;> simp only [canonS, hUr, hWr, ↓reduceIte]
  · rcases hrel with h | h | h | h
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr h))
    · exact Or.inl (Finset.compl_subset_compl.mpr h)
    · exact (Finset.disjoint_left.mp h hUr hWr).elim
    · refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_left]
      intro v hvU hvW
      have hv : v ∈ U.1 ∪ W.1 := h.symm ▸ Finset.mem_univ v
      rw [Finset.mem_union] at hv
      exact hv.elim (Finset.mem_compl.mp hvU) (Finset.mem_compl.mp hvW)
  · rcases hrel with h | h | h | h
    · exact (hWr (h hUr)).elim
    · refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_right]
      intro v hvW hvU
      exact (Finset.mem_compl.mp hvU) (h hvW)
    · refine Or.inr (Or.inl ?_)
      intro v hvW
      exact Finset.mem_compl.mpr fun hvU => Finset.disjoint_right.mp h hvW hvU
    · refine Or.inl ?_
      intro v hvU
      have hv : v ∈ U.1 ∪ W.1 := h.symm ▸ Finset.mem_univ v
      rw [Finset.mem_union] at hv
      exact hv.resolve_left (Finset.mem_compl.mp hvU)
  · rcases hrel with h | h | h | h
    · refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_left]
      intro v hvU hvW
      exact (Finset.mem_compl.mp hvW) (h hvU)
    · exact (hUr (h hWr)).elim
    · refine Or.inl ?_
      intro v hvU
      exact Finset.mem_compl.mpr fun hvW => Finset.disjoint_left.mp h hvU hvW
    · refine Or.inr (Or.inl ?_)
      intro v hvW
      have hv : v ∈ U.1 ∪ W.1 := h.symm ▸ Finset.mem_univ v
      rw [Finset.mem_union] at hv
      exact hv.resolve_right (Finset.mem_compl.mp hvW)
  · rcases hrel with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      have : r0 ∈ U.1 ∪ W.1 := h.symm ▸ Finset.mem_univ r0
      rw [Finset.mem_union] at this
      exact this.elim hUr hWr

/-- Ancestor set of a tree node `w : Option (SourceSet)` inside `L`. -/
def anc (L : Finset (SourceSet tail head)) (r0 : V) :
    Option (SourceSet tail head) → Finset (SourceSet tail head)
  | none => ∅
  | some X => L.filter fun Y => canonS tail head r0 X ⊆ canonS tail head r0 Y

/-- Parent of a source set `X` in the laminar tree of `L`. -/
noncomputable def parent (L : Finset (SourceSet tail head)) (r0 : V)
    (X : SourceSet tail head) : Option (SourceSet tail head) :=
  let sup := L.filter fun Y => canonS tail head r0 X ⊂ canonS tail head r0 Y
  if h : sup.Nonempty then
    some (Classical.choose (sup.exists_min_image (fun Y => (canonS tail head r0 Y).card) h))
  else
    none

/-- Deepest laminar node containing vertex `v`. -/
noncomputable def node (L : Finset (SourceSet tail head)) (r0 : V)
    (v : V) : Option (SourceSet tail head) :=
  let incV := L.filter fun Y => v ∈ canonS tail head r0 Y
  if h : incV.Nonempty then
    some (Classical.choose (incV.exists_min_image (fun Y => (canonS tail head r0 Y).card) h))
  else
    none

omit [Fintype E] [DecidableEq E] in
lemma parent_mem_L {L : Finset (SourceSet tail head)} {r0 : V} {X P : SourceSet tail head}
    (hp : parent tail head L r0 X = some P) : P ∈ L := by
  unfold parent at hp
  dsimp only at hp
  split_ifs at hp with h
  injection hp with hP
  subst hP
  exact (Finset.mem_filter.mp (Classical.choose_spec
    (Finset.exists_min_image _ (fun Y => (canonS tail head r0 Y).card) h)).1).1

omit [Fintype E] [DecidableEq E] in
lemma node_mem_L {L : Finset (SourceSet tail head)} {r0 : V} {v : V} {Z : SourceSet tail head}
    (hn : node tail head L r0 v = some Z) : Z ∈ L := by
  unfold node at hn
  dsimp only at hn
  split_ifs at hn with h
  injection hn with hZ
  subst hZ
  exact (Finset.mem_filter.mp (Classical.choose_spec
    (Finset.exists_min_image _ (fun Y => (canonS tail head r0 Y).card) h)).1).1

omit [DecidableEq E] in
lemma anc_some_eq_insert_parent (hconn : (underlying tail head).Connected) (r0 : V)
    {L : Finset (SourceSet tail head)} (hcf : CrossFree tail head L)
    {X : SourceSet tail head} (hX : X ∈ L) :
    anc tail head L r0 (some X) = insert X (anc tail head L r0 (parent tail head L r0 X)) ∧
    X ∉ anc tail head L r0 (parent tail head L r0 X) := by
  let sup := L.filter fun Y => canonS tail head r0 X ⊂ canonS tail head r0 Y
  have hspec : ∀ Y ∈ L, canonS tail head r0 X ⊂ canonS tail head r0 Y ↔
      Y ∈ anc tail head L r0 (parent tail head L r0 X) := by
    intro Y hYL
    unfold parent
    dsimp only
    split_ifs with h
    · set P := Classical.choose (sup.exists_min_image (fun Z => (canonS tail head r0 Z).card) h)
      have hPspec := Classical.choose_spec
        (sup.exists_min_image (fun Z => (canonS tail head r0 Z).card) h)
      have hPL : P ∈ L := (Finset.mem_filter.mp hPspec.1).1
      have hXP : canonS tail head r0 X ⊂ canonS tail head r0 P := (Finset.mem_filter.mp hPspec.1).2
      simp only [anc, Finset.mem_filter, hYL, true_and]
      constructor
      · intro hXY
        have hlam := canonS_laminar tail head r0 hcf hPL hYL
        rcases hlam with hPY | hYP | hdisj
        · exact hPY
        · have hcard : (canonS tail head r0 P).card ≤ (canonS tail head r0 Y).card :=
            hPspec.2 Y (Finset.mem_filter.mpr ⟨hYL, hXY⟩)
          exact (Finset.eq_of_subset_of_card_le hYP hcard).symm.subset
        · exfalso
          have hXne : (canonS tail head r0 X).Nonempty := by
            unfold canonS
            split_ifs
            · by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
              exact X.2.2.1 hemp
            · exact X.2.1
          obtain ⟨v, hv⟩ := hXne
          exact Finset.disjoint_left.mp hdisj (hXP.1 hv) (hXY.1 hv)
      · intro hPY
        exact lt_of_lt_of_le hXP hPY
    · simp only [anc, Finset.notMem_empty, iff_false]
      intro hXY
      exact h ⟨Y, Finset.mem_filter.mpr ⟨hYL, hXY⟩⟩
  constructor
  · ext Y
    simp only [anc, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hYL, hXY⟩
      by_cases heq : canonS tail head r0 X = canonS tail head r0 Y
      · exact Or.inl (canonS_inj tail head hconn r0 X Y heq).symm
      · exact Or.inr ((hspec Y hYL).mp (lt_of_le_of_ne hXY heq))
    · rintro (rfl | hYanc)
      · exact ⟨hX, Finset.Subset.rfl⟩
      · have hYL : Y ∈ L := by
          cases hp : parent tail head L r0 X with
          | none => rw [hp] at hYanc; simp at hYanc
          | some P => rw [hp] at hYanc; exact (Finset.mem_filter.mp hYanc).1
        exact ⟨hYL, ((hspec Y hYL).mpr hYanc).1⟩
  · intro hXin
    have := (hspec X hX).mpr hXin
    exact (lt_irrefl _ this)

omit [Fintype E] [DecidableEq E] in
lemma anc_node_eq_filter (r0 : V) {L : Finset (SourceSet tail head)}
    (hcf : CrossFree tail head L) (v : V) :
    anc tail head L r0 (node tail head L r0 v) =
      L.filter fun Y => v ∈ canonS tail head r0 Y := by
  let incV := L.filter fun Y => v ∈ canonS tail head r0 Y
  unfold node
  dsimp only
  split_ifs with h
  · set Z := Classical.choose (incV.exists_min_image (fun Y => (canonS tail head r0 Y).card) h)
    have hZspec := Classical.choose_spec
      (incV.exists_min_image (fun Y => (canonS tail head r0 Y).card) h)
    have hZL : Z ∈ L := (Finset.mem_filter.mp hZspec.1).1
    have hvZ : v ∈ canonS tail head r0 Z := (Finset.mem_filter.mp hZspec.1).2
    ext Y
    simp only [anc, Finset.mem_filter]
    constructor
    · rintro ⟨hYL, hZY⟩
      exact ⟨hYL, hZY hvZ⟩
    · rintro ⟨hYL, hvY⟩
      refine ⟨hYL, ?_⟩
      rcases canonS_laminar tail head r0 hcf hZL hYL with hZY | hYZ | hdisj
      · exact hZY
      · have hcard : (canonS tail head r0 Z).card ≤ (canonS tail head r0 Y).card :=
          hZspec.2 Y (Finset.mem_filter.mpr ⟨hYL, hvY⟩)
        exact (Finset.eq_of_subset_of_card_le hYZ hcard).symm.subset
      · exact (Finset.disjoint_left.mp hdisj hvZ hvY).elim
  · ext Y
    simp only [anc, Finset.notMem_empty, Finset.mem_filter, false_iff]
    intro hY
    exact h ⟨Y, Finset.mem_filter.mpr hY⟩

omit [DecidableEq E] in
/-- Telescoping sum of differences along ancestors of any tree node `w`. -/
lemma sum_anc_sub {G : Type*} [AddCommGroup G]
    (hconn : (underlying tail head).Connected) (r0 : V)
    {L : Finset (SourceSet tail head)} (hcf : CrossFree tail head L)
    (π : Option (SourceSet tail head) → G) :
    ∀ (w : Option (SourceSet tail head)), (∀ X, w = some X → X ∈ L) →
      (∑ Y ∈ anc tail head L r0 w, (π (some Y) - π (parent tail head L r0 Y))) = π w - π none := by
  intro w
  induction hn : (anc tail head L r0 w).card using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    intro hw
    cases w with
    | none => simp [anc]
    | some X =>
      have hX : X ∈ L := hw X rfl
      obtain ⟨hins, hnot⟩ := anc_some_eq_insert_parent tail head hconn r0 hcf hX
      have hcard_lt : (anc tail head L r0 (parent tail head L r0 X)).card < k := by
        rw [← hn, hins, Finset.card_insert_of_notMem hnot]
        omega
      have hpar_mem : ∀ P, parent tail head L r0 X = some P → P ∈ L :=
        fun P hp => parent_mem_L tail head hp
      rw [hins, Finset.sum_insert hnot, ih _ hcard_lt (parent tail head L r0 X) rfl hpar_mem]
      abel

omit [DecidableEq E] in
/-- Edge-incidence characterization in terms of `canonS` and `signS`. -/
lemma dicut_iff_canonS (r0 : V) (Y : SourceSet tail head) (e : E) :
    (e ∈ dicut tail head Y.1 ↔
      (tail e ∈ canonS tail head r0 Y ∧ head e ∉ canonS tail head r0 Y) ∨
      (tail e ∉ canonS tail head r0 Y ∧ head e ∈ canonS tail head r0 Y)) ∧
    (tail e ∈ canonS tail head r0 Y ∧ head e ∉ canonS tail head r0 Y → signS tail head r0 Y = 1) ∧
    (tail e ∉ canonS tail head r0 Y ∧ head e ∈ canonS tail head r0 Y → signS tail head r0 Y = -1) := by
  unfold canonS signS
  simp only [mem_dicut]
  split_ifs with hr
  · simp only [Finset.mem_compl, not_not]
    refine ⟨⟨fun h => Or.inr ⟨h.1, h.2⟩,
      fun h => h.elim (fun h' => (Y.2.2.2 e h').elim) (fun h' => ⟨h'.1, h'.2⟩)⟩,
      fun h' => (Y.2.2.2 e h').elim, fun _ => trivial⟩
  · refine ⟨⟨fun h => Or.inl h, fun h => h.elim id fun h' => (Y.2.2.2 e h').elim⟩,
      fun _ => rfl, fun h' => (Y.2.2.2 e h').elim⟩

/-- Signed telescoping sum along the tree path of any digraph edge `e`. -/
lemma edge_sum_eq_sub {G : Type*} [AddCommGroup G]
    (hconn : (underlying tail head).Connected) (r0 : V)
    {L : Finset (SourceSet tail head)} (hcf : CrossFree tail head L)
    (π : Option (SourceSet tail head) → G) (e : E) :
    (∑ Y ∈ L, if e ∈ dicut tail head Y.1 then
        signS tail head r0 Y • (π (some Y) - π (parent tail head L r0 Y)) else 0) =
      π (node tail head L r0 (tail e)) - π (node tail head L r0 (head e)) := by
  let d : SourceSet tail head → G := fun Y => π (some Y) - π (parent tail head L r0 Y)
  have h1 : (∑ Y ∈ anc tail head L r0 (node tail head L r0 (tail e)), d Y) =
      π (node tail head L r0 (tail e)) - π none :=
    sum_anc_sub tail head hconn r0 hcf π _ (fun Z hz => node_mem_L tail head hz)
  have h2 : (∑ Y ∈ anc tail head L r0 (node tail head L r0 (head e)), d Y) =
      π (node tail head L r0 (head e)) - π none :=
    sum_anc_sub tail head hconn r0 hcf π _ (fun Z hz => node_mem_L tail head hz)
  have hdiff : π (node tail head L r0 (tail e)) - π (node tail head L r0 (head e)) =
      (∑ Y ∈ L, if tail e ∈ canonS tail head r0 Y then d Y else 0) -
      (∑ Y ∈ L, if head e ∈ canonS tail head r0 Y then d Y else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      ← anc_node_eq_filter tail head r0 hcf (tail e),
      ← anc_node_eq_filter tail head r0 hcf (head e), h1, h2]
    abel
  rw [hdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  obtain ⟨hiff, hpos, hneg⟩ := dicut_iff_canonS tail head r0 Y e
  by_cases ht : tail e ∈ canonS tail head r0 Y <;> by_cases hh : head e ∈ canonS tail head r0 Y
  · have hno : e ∉ dicut tail head Y.1 := by rw [hiff]; simp [ht, hh]
    simp [hno, ht, hh]
  · have hyes : e ∈ dicut tail head Y.1 := hiff.mpr (Or.inl ⟨ht, hh⟩)
    have hs : signS tail head r0 Y = 1 := hpos ⟨ht, hh⟩
    simp [hyes, hs, ht, hh, d]
  · have hyes : e ∈ dicut tail head Y.1 := hiff.mpr (Or.inr ⟨ht, hh⟩)
    have hs : signS tail head r0 Y = -1 := hneg ⟨ht, hh⟩
    simp [hyes, hs, ht, hh, d]
  · have hno : e ∉ dicut tail head Y.1 := by rw [hiff]; simp [ht, hh]
    simp [hno, ht, hh]

/-- Every cross-free fractional `c`-packing rounds to an integral `c`-packing of at least the same value. -/
lemma exists_int_packing_of_crossFree (hconn : (underlying tail head).Connected) (r0 : V)
    (c : E → ℕ) {y : SourceSet tail head → ℝ}
    (hy : DualFeas (fun X e => e ∈ dicut tail head X.1) c y)
    (hcf : CrossFree tail head (Finset.univ.filter fun X => 0 < y X)) :
    ∃ yInt : SourceSet tail head → ℕ,
      (∀ e : E, (∑ X : SourceSet tail head, if e ∈ dicut tail head X.1 then yInt X else 0) ≤ c e) ∧
      dualObj y ≤ (∑ X : SourceSet tail head, (yInt X : ℝ)) := by
  let L : Finset (SourceSet tail head) := Finset.univ.filter fun X => 0 < y X
  let pot : Option (SourceSet tail head) → ℝ :=
    fun w => ∑ Y ∈ anc tail head L r0 w, (signS tail head r0 Y : ℝ) * y Y
  have hpot_diff : ∀ X ∈ L,
      pot (some X) - pot (parent tail head L r0 X) = (signS tail head r0 X : ℝ) * y X := by
    intro X hX
    obtain ⟨hins, hnot⟩ := anc_some_eq_insert_parent tail head hconn r0 hcf hX
    dsimp [pot]
    rw [hins, Finset.sum_insert hnot]
    ring
  have hpot_edge : ∀ e : E,
      pot (node tail head L r0 (tail e)) - pot (node tail head L r0 (head e)) ≤ (c e : ℝ) := by
    intro e
    have htel := edge_sum_eq_sub tail head hconn r0 hcf pot e
    rw [← htel]
    calc
      (∑ Y ∈ L, if e ∈ dicut tail head Y.1 then
          signS tail head r0 Y • (pot (some Y) - pot (parent tail head L r0 Y)) else 0)
        = ∑ Y ∈ L, if e ∈ dicut tail head Y.1 then y Y else 0 := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          split_ifs
          · rw [hpot_diff Y hY, zsmul_eq_mul]
            unfold signS
            split_ifs <;> ring
          · rfl
      _ ≤ ∑ Y : SourceSet tail head, if e ∈ dicut tail head Y.1 then y Y else 0 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun Y => ?_
          split_ifs
          · exact hy.1 Y
          · exact le_rfl
      _ ≤ (c e : ℝ) := hy.2 e
  let coeff : Option (SourceSet tail head) → ℝ := fun w =>
    (∑ X ∈ L, if some X = w then (signS tail head r0 X : ℝ) else 0) -
    (∑ X ∈ L, if parent tail head L r0 X = w then (signS tail head r0 X : ℝ) else 0)
  have hlin : ∀ (f : Option (SourceSet tail head) → ℝ),
      (∑ w : Option (SourceSet tail head), coeff w * f w) =
      ∑ X ∈ L, (signS tail head r0 X : ℝ) * (f (some X) - f (parent tail head L r0 X)) := by
    intro f
    have hA : (∑ w : Option (SourceSet tail head),
        (∑ X ∈ L, if some X = w then (signS tail head r0 X : ℝ) else 0) * f w) =
        ∑ X ∈ L, (signS tail head r0 X : ℝ) * f (some X) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_eq_single (some X)]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hB : (∑ w : Option (SourceSet tail head),
        (∑ X ∈ L, if parent tail head L r0 X = w then (signS tail head r0 X : ℝ) else 0) * f w) =
        ∑ X ∈ L, (signS tail head r0 X : ℝ) * f (parent tail head L r0 X) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_eq_single (parent tail head L r0 X)]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc
      (∑ w : Option (SourceSet tail head), coeff w * f w)
        = (∑ w : Option (SourceSet tail head),
            (∑ X ∈ L, if some X = w then (signS tail head r0 X : ℝ) else 0) * f w) -
          (∑ w : Option (SourceSet tail head),
            (∑ X ∈ L, if parent tail head L r0 X = w then (signS tail head r0 X : ℝ) else 0) * f w) := by
          simp only [coeff, sub_mul, Finset.sum_sub_distrib]
      _ = (∑ X ∈ L, (signS tail head r0 X : ℝ) * f (some X)) -
          (∑ X ∈ L, (signS tail head r0 X : ℝ) * f (parent tail head L r0 X)) := by rw [hA, hB]
      _ = ∑ X ∈ L, (signS tail head r0 X : ℝ) * (f (some X) - f (parent tail head L r0 X)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun X _ => by ring
  obtain ⟨t, _, _, htge⟩ := exists_shift_ge pot coeff
  let πt : Option (SourceSet tail head) → ℤ := fun w => ⌊pot w + t⌋
  let yIntZ : SourceSet tail head → ℤ := fun X =>
    if X ∈ L then signS tail head r0 X * (πt (some X) - πt (parent tail head L r0 X)) else 0
  have hyIntZ_nn : ∀ X, 0 ≤ yIntZ X := by
    intro X
    dsimp [yIntZ]
    split_ifs with hX
    · have hypos : 0 ≤ y X := hy.1 X
      have hpd := hpot_diff X hX
      unfold signS at hpd ⊢
      split_ifs at hpd ⊢
      · push_cast at hpd
        have hle : pot (some X) + t ≤ pot (parent tail head L r0 X) + t := by linarith
        have hfl : πt (some X) ≤ πt (parent tail head L r0 X) := Int.floor_mono hle
        omega
      · push_cast at hpd
        have hle : pot (parent tail head L r0 X) + t ≤ pot (some X) + t := by linarith
        have hfl : πt (parent tail head L r0 X) ≤ πt (some X) := Int.floor_mono hle
        omega
    · exact le_rfl
  let yInt : SourceSet tail head → ℕ := fun X => (yIntZ X).toNat
  have hyInt_cast : ∀ X, (yInt X : ℤ) = yIntZ X :=
    fun X => Int.toNat_of_nonneg (hyIntZ_nn X)
  refine ⟨yInt, ?_, ?_⟩
  · intro e
    suffices hZ : (∑ X : SourceSet tail head, if e ∈ dicut tail head X.1 then (yInt X : ℤ) else 0) ≤
        (c e : ℤ) by
      exact_mod_cast hZ
    have hsum_L : (∑ X : SourceSet tail head, if e ∈ dicut tail head X.1 then (yInt X : ℤ) else 0) =
        ∑ X ∈ L, if e ∈ dicut tail head X.1 then
          signS tail head r0 X • (πt (some X) - πt (parent tail head L r0 X)) else 0 := by
      calc
        (∑ X : SourceSet tail head, if e ∈ dicut tail head X.1 then (yInt X : ℤ) else 0)
          = ∑ X ∈ L, if e ∈ dicut tail head X.1 then (yInt X : ℤ) else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ L) fun X _ hXn => ?_
            rw [hyInt_cast X]
            simp [yIntZ, hXn]
        _ = ∑ X ∈ L, if e ∈ dicut tail head X.1 then
              signS tail head r0 X • (πt (some X) - πt (parent tail head L r0 X)) else 0 := by
            refine Finset.sum_congr rfl fun X hX => ?_
            rw [hyInt_cast X]
            dsimp [yIntZ]
            rw [if_pos hX]
    rw [hsum_L, edge_sum_eq_sub tail head hconn r0 hcf πt e]
    have hleR : pot (node tail head L r0 (tail e)) + t ≤
        (pot (node tail head L r0 (head e)) + t) + ((c e : ℤ) : ℝ) := by
      have := hpot_edge e
      push_cast
      linarith
    have hfl : ⌊pot (node tail head L r0 (tail e)) + t⌋ ≤
        ⌊pot (node tail head L r0 (head e)) + t⌋ + (c e : ℤ) := by
      calc
        ⌊pot (node tail head L r0 (tail e)) + t⌋
          ≤ ⌊(pot (node tail head L r0 (head e)) + t) + ((c e : ℤ) : ℝ)⌋ := Int.floor_mono hleR
        _ = ⌊pot (node tail head L r0 (head e)) + t⌋ + (c e : ℤ) := Int.floor_add_intCast _ _
    dsimp [πt]
    change ⌊pot (node tail head L r0 (tail e)) + t⌋ - ⌊pot (node tail head L r0 (head e)) + t⌋ ≤ (c e : ℤ)
    omega
  · have hLHS : (∑ w : Option (SourceSet tail head), coeff w * pot w) = dualObj y := by
      rw [hlin pot]
      have h1 : (∑ X ∈ L, (signS tail head r0 X : ℝ) *
          (pot (some X) - pot (parent tail head L r0 X))) = ∑ X ∈ L, y X := by
        refine Finset.sum_congr rfl fun X hX => ?_
        rw [hpot_diff X hX]
        unfold signS
        split_ifs <;> ring
      rw [h1]
      dsimp [dualObj]
      refine Finset.sum_subset (Finset.subset_univ L) fun X _ hXn => ?_
      have hle : y X ≤ 0 := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hXn
        exact hXn
      exact le_antisymm hle (hy.1 X)
    have hRHS : (∑ w : Option (SourceSet tail head), coeff w * (⌊pot w + t⌋ : ℝ)) =
        ∑ X : SourceSet tail head, (yInt X : ℝ) := by
      rw [hlin (fun w => (⌊pot w + t⌋ : ℝ))]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ L)]
      · refine Finset.sum_congr rfl fun X hX => ?_
        have hcast : (yInt X : ℝ) = (yIntZ X : ℝ) := by exact_mod_cast hyInt_cast X
        rw [hcast]
        dsimp [yIntZ, πt]
        rw [if_pos hX]
        push_cast
        rfl
      · intro X _ hXn
        have hcast : (yInt X : ℝ) = (yIntZ X : ℝ) := by exact_mod_cast hyInt_cast X
        rw [hcast]
        dsimp [yIntZ]
        rw [if_neg hXn]
        simp
    linarith

/-- For every capacity function `c : E → ℕ`, the LP optimum is a natural number
achieved by an integral `c`-packing of dicuts. -/
lemma exists_int_optimal_packing (hconn : (underlying tail head).Connected) (r0 : V) (c : E → ℕ) :
    ∃ (yInt : SourceSet tail head → ℕ) (x : E → ℝ),
      PrimalFeas (fun (X : SourceSet tail head) e => e ∈ dicut tail head X.1) x ∧
      (∀ e, x e ≤ 1) ∧
      (∀ x', PrimalFeas (fun (X : SourceSet tail head) e => e ∈ dicut tail head X.1) x' →
        primalObj c x ≤ primalObj c x') ∧
      (∀ e : E, (∑ X : SourceSet tail head, if e ∈ dicut tail head X.1 then yInt X else 0) ≤ c e) ∧
      primalObj c x = (∑ X : SourceSet tail head, (yInt X : ℝ)) := by
  let inc : SourceSet tail head → E → Prop := fun X e => e ∈ dicut tail head X.1
  have hne : ∀ X : SourceSet tail head, ∃ e : E, inc X e :=
    fun X => dicut_nonempty_of_connected tail head hconn X.2
  obtain ⟨x, hx, hx1, hxmin⟩ := exists_optimal_primal inc hne c
  obtain ⟨y, hy, hymax, hcf⟩ := exists_crossFree_optimal_dual tail head hconn c
  have hstrong : primalObj c x = dualObj y := strong_duality inc hne c hx hxmin hy hymax
  obtain ⟨yInt, hyIntCap, hyIntGe⟩ := exists_int_packing_of_crossFree tail head hconn r0 c hy hcf
  have hyIntFeas : DualFeas inc c (fun X => (yInt X : ℝ)) := by
    refine ⟨fun X => Nat.cast_nonneg _, fun e => ?_⟩
    have hcast : (∑ X : SourceSet tail head, if inc X e then (yInt X : ℝ) else 0) =
        ((∑ X : SourceSet tail head, if inc X e then yInt X else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs <;> simp
    rw [hcast]
    exact_mod_cast hyIntCap e
  have hweak := weak_duality inc c hx hyIntFeas
  dsimp [dualObj] at hweak
  refine ⟨yInt, x, hx, hx1, hxmin, hyIntCap, ?_⟩
  linarith

end PotentialRounding

section IntegralDijoinAndAssembly

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

/-- Integer LP optimum for capacity vector `c`. -/
noncomputable def optNat (hconn : (underlying tail head).Connected) (r0 : V) (c : E → ℕ) : ℕ :=
  ∑ X : SourceSet tail head,
    (Classical.choose (exists_int_optimal_packing tail head hconn r0 c)) X

lemma optNat_spec (hconn : (underlying tail head).Connected) (r0 : V) (c : E → ℕ) :
    ∃ x : E → ℝ,
      PrimalFeas (fun (X : SourceSet tail head) e => e ∈ dicut tail head X.1) x ∧
      (∀ e, x e ≤ 1) ∧
      (∀ x', PrimalFeas (fun (X : SourceSet tail head) e => e ∈ dicut tail head X.1) x' →
        (optNat tail head hconn r0 c : ℝ) ≤ primalObj c x') ∧
      primalObj c x = (optNat tail head hconn r0 c : ℝ) := by
  have hspec := Classical.choose_spec (exists_int_optimal_packing tail head hconn r0 c)
  obtain ⟨x, hx, hx1, hxmin, _, hobj⟩ := hspec
  have hcast : (optNat tail head hconn r0 c : ℝ) =
      ∑ X : SourceSet tail head,
        ((Classical.choose (exists_int_optimal_packing tail head hconn r0 c)) X : ℝ) := by
    unfold optNat
    push_cast
    rfl
  refine ⟨x, hx, hx1, fun x' hx' => ?_, ?_⟩
  · rw [hcast, ← hobj]; exact hxmin x' hx'
  · rw [hcast]; exact hobj

lemma optNat_mono (hconn : (underlying tail head).Connected) (r0 : V)
    {c1 c2 : E → ℕ} (hle : ∀ e, c1 e ≤ c2 e) :
    optNat tail head hconn r0 c1 ≤ optNat tail head hconn r0 c2 := by
  obtain ⟨x2, hx2, _, _, hx2obj⟩ := optNat_spec tail head hconn r0 c2
  obtain ⟨_, _, _, hc1min, _⟩ := optNat_spec tail head hconn r0 c1
  have hleR : (optNat tail head hconn r0 c1 : ℝ) ≤ (optNat tail head hconn r0 c2 : ℝ) := by
    calc
      (optNat tail head hconn r0 c1 : ℝ) ≤ primalObj c1 x2 := hc1min x2 hx2
      _ ≤ primalObj c2 x2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle e)) (hx2.1 e)
      _ = (optNat tail head hconn r0 c2 : ℝ) := hx2obj
  exact_mod_cast hleR

/-- Zero-one dichotomy: there exists an integral dijoin `F` of size `optNat (fun _ => 1)`. -/
lemma exists_integral_dijoin (hconn : (underlying tail head).Connected) (r0 : V) :
    ∃ F : Finset E,
      (∀ X : SourceSet tail head, (F ∩ dicut tail head X.1).Nonempty) ∧
      F.card = optNat tail head hconn r0 (fun _ => 1) := by
  let c0 : E → ℕ := fun _ => 1
  let K : ℕ := optNat tail head hconn r0 c0
  have hstep : ∀ (S : Finset E),
      ∃ c : E → ℕ,
        (∀ e, c0 e ≤ c e) ∧
        optNat tail head hconn r0 c = K ∧
        ∀ e ∈ S, c0 e + 1 ≤ c e ∨
          ∃ c' : E → ℕ, (∀ e', c' e' ≤ c e') ∧
            K + 1 ≤ optNat tail head hconn r0 (Function.update c' e (c' e + 1)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨c0, fun _ => le_rfl, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc0, hcK, hS⟩ := ih
      let ca : E → ℕ := Function.update c a (c a + 1)
      have hcle : ∀ e, c e ≤ ca e := by
        intro e
        dsimp [ca]
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      by_cases heq : optNat tail head hconn r0 ca = K
      · refine ⟨ca, fun e => le_trans (hc0 e) (hcle e), heq, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | heS
        · left
          dsimp [ca]
          simp only [Function.update_self]
          have := hc0 e
          omega
        · rcases hS e heS with hinc | ⟨c', hc'le, hc'gt⟩
          · exact Or.inl (le_trans hinc (hcle e))
          · exact Or.inr ⟨c', fun e' => le_trans (hc'le e') (hcle e'), hc'gt⟩
      · have hgt : K + 1 ≤ optNat tail head hconn r0 ca := by
          have hge : K ≤ optNat tail head hconn r0 ca := by
            rw [← hcK]
            exact optNat_mono tail head hconn r0 hcle
          omega
        refine ⟨c, hc0, hcK, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | heS
        · exact Or.inr ⟨c, fun _ => le_rfl, hgt⟩
        · exact hS e heS
  obtain ⟨c, hc0, hcK, hall⟩ := hstep Finset.univ
  obtain ⟨x, hx, hx1, _, hxobj⟩ := optNat_spec tail head hconn r0 c
  obtain ⟨_, _, _, hc0min, _⟩ := optNat_spec tail head hconn r0 c0
  have hx01 : ∀ e : E, x e = 0 ∨ x e = 1 := by
    intro e
    rcases hall e (Finset.mem_univ e) with hinc | ⟨c', hc'le, hc'gt⟩
    · left
      have h1 : (K : ℝ) ≤ primalObj c0 x := hc0min x hx
      have h2 : primalObj c0 x + x e ≤ primalObj c x := by
        have hsub : primalObj c x - primalObj c0 x = ∑ e' : E, ((c e' : ℝ) - (c0 e' : ℝ)) * x e' := by
          simp only [primalObj, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e' _ => by ring
        have hterm : x e ≤ ((c e : ℝ) - (c0 e : ℝ)) * x e := by
          have hdiff : (1 : ℝ) ≤ (c e : ℝ) - (c0 e : ℝ) := by
            have : c0 e + 1 ≤ c e := hinc
            have hcast : (c0 e : ℝ) + 1 ≤ (c e : ℝ) := by exact_mod_cast this
            linarith
          nlinarith [hx.1 e]
        have hle_sum : ((c e : ℝ) - (c0 e : ℝ)) * x e ≤
            ∑ e' : E, ((c e' : ℝ) - (c0 e' : ℝ)) * x e' := by
          refine Finset.single_le_sum (f := fun e' : E => ((c e' : ℝ) - (c0 e' : ℝ)) * x e')
            (fun e' _ => ?_) (Finset.mem_univ e)
          have hnn : (0 : ℝ) ≤ (c e' : ℝ) - (c0 e' : ℝ) := by
            have : (c0 e' : ℝ) ≤ (c e' : ℝ) := by exact_mod_cast hc0 e'
            linarith
          exact mul_nonneg hnn (hx.1 e')
        linarith
      rw [hcK] at hxobj
      linarith [hx.1 e]
    · right
      let c'e : E → ℕ := Function.update c' e (c' e + 1)
      obtain ⟨_, _, _, hc'emin, _⟩ := optNat_spec tail head hconn r0 c'e
      have h1 : (K : ℝ) + 1 ≤ primalObj c'e x := by
        have hcast : (K : ℝ) + 1 ≤ (optNat tail head hconn r0 c'e : ℝ) := by exact_mod_cast hc'gt
        exact le_trans hcast (hc'emin x hx)
      have h2 : primalObj c'e x = primalObj c' x + x e := by
        simp only [primalObj, c'e]
        have hdiff : (∑ e' : E, (Function.update c' e (c' e + 1) e' : ℝ) * x e') -
            (∑ e' : E, (c' e' : ℝ) * x e') = x e := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
          · simp; ring
          · intro e' _ hne'; simp [hne']
          · intro h; exact (h (Finset.mem_univ e)).elim
        linarith
      have h3 : primalObj c' x ≤ primalObj c x := by
        refine Finset.sum_le_sum fun e' _ => ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc'le e')) (hx.1 e')
      rw [hcK] at hxobj
      linarith [hx1 e]
  let F : Finset E := Finset.univ.filter fun e => x e = 1
  have hF_hit : ∀ X : SourceSet tail head, (F ∩ dicut tail head X.1).Nonempty := by
    intro X
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum0 : (∑ e : E, if e ∈ dicut tail head X.1 then x e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rcases hx01 e with h0 | h1
        · exact h0
        · exfalso
          have hmem : e ∈ F ∩ dicut tail head X.1 :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩, he⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
      · rfl
    have hge1 := hx.2 X
    linarith
  have hF_card : F.card = K := by
    have hobj_eq : primalObj c0 x = (F.card : ℝ) := by
      simp only [primalObj, c0, Nat.cast_one, one_mul, F]
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases hx01 e with h0 | h1
      · simp [h0]
      · simp [h1]
    have h1 : (K : ℝ) ≤ (F.card : ℝ) := by rw [← hobj_eq]; exact hc0min x hx
    have h2 : (F.card : ℝ) ≤ (K : ℝ) := by
      rw [← hobj_eq, ← hcK, ← hxobj]
      refine Finset.sum_le_sum fun e _ => ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc0 e)) (hx.1 e)
    have hEq : (F.card : ℝ) = (K : ℝ) := le_antisymm h2 h1
    exact_mod_cast hEq
  exact ⟨F, hF_hit, hF_card⟩

/-- Finite Lucchesi-Younger theorem: every weakly connected finite digraph has an optimal pair. -/
theorem finite_lucchesi_younger (hconn : (underlying tail head).Connected) (r0 : V) :
    ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑 := by
  let c0 : E → ℕ := fun _ => 1
  obtain ⟨Ffin, hFhit, hFcard⟩ := exists_integral_dijoin tail head hconn r0
  let yInt := Classical.choose (exists_int_optimal_packing tail head hconn r0 c0)
  have hySpec := Classical.choose_spec (exists_int_optimal_packing tail head hconn r0 c0)
  obtain ⟨_, _, _, _, hyCap, _⟩ := hySpec
  have hySum : (∑ X : SourceSet tail head, yInt X) = Ffin.card := hFcard.symm
  have hy01 : ∀ X : SourceSet tail head, yInt X ≤ 1 := by
    intro X
    obtain ⟨e0, he0⟩ := dicut_nonempty_of_connected tail head hconn X.2
    calc
      yInt X = if e0 ∈ dicut tail head X.1 then yInt X else 0 := by rw [if_pos he0]
      _ ≤ ∑ X' : SourceSet tail head, if e0 ∈ dicut tail head X'.1 then yInt X' else 0 :=
        Finset.single_le_sum (f := fun X' : SourceSet tail head =>
          if e0 ∈ dicut tail head X'.1 then yInt X' else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
      _ ≤ 1 := hyCap e0
  let L : Finset (SourceSet tail head) := Finset.univ.filter fun X => yInt X = 1
  have hL_card : L.card = Ffin.card := by
    rw [← hySum, Finset.card_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    have := hy01 X
    split_ifs <;> omega
  have hL_disj : ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → Disjoint (dicut tail head X.1) (dicut tail head Y.1) := by
    intro X hX Y hY hne
    rw [Finset.disjoint_left]
    intro e heX heY
    have hX1 : yInt X = 1 := (Finset.mem_filter.mp hX).2
    have hY1 : yInt Y = 1 := (Finset.mem_filter.mp hY).2
    have hpair : ({X, Y} : Finset (SourceSet tail head)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 : 2 ≤ ∑ Z : SourceSet tail head, if e ∈ dicut tail head Z.1 then yInt Z else 0 := by
      calc
        2 = (if e ∈ dicut tail head X.1 then yInt X else 0) +
            (if e ∈ dicut tail head Y.1 then yInt Y else 0) := by
          simp [heX, heY, hX1, hY1]
        _ = ∑ Z ∈ ({X, Y} : Finset (SourceSet tail head)),
              if e ∈ dicut tail head Z.1 then yInt Z else 0 := by
          rw [Finset.sum_pair hne]
        _ ≤ ∑ Z : SourceSet tail head, if e ∈ dicut tail head Z.1 then yInt Z else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
    have hcap := hyCap e
    dsimp [c0, yInt] at hcap hsum2
    omega
  have hL_inj : ∀ X ∈ L, ∀ Y ∈ L, dicut tail head X.1 = dicut tail head Y.1 → X = Y := by
    intro X hX Y hY heq
    by_contra hne
    obtain ⟨e, he⟩ := dicut_nonempty_of_connected tail head hconn X.2
    exact Finset.disjoint_left.mp (hL_disj X hX Y hY hne) he (heq ▸ he)
  have hsum_inter : (∑ X ∈ L, (Ffin ∩ dicut tail head X.1).card) =
      (Ffin ∩ L.biUnion (fun X => dicut tail head X.1)).card := by
    rw [Finset.inter_biUnion]
    symm
    refine Finset.card_biUnion fun X hX Y hY hne => ?_
    exact (hL_disj X hX Y hY hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard_ge1 : ∀ X ∈ L, 1 ≤ (Ffin ∩ dicut tail head X.1).card :=
    fun X _ => Finset.one_le_card.mpr (hFhit X)
  have hsum_ge : L.card ≤ ∑ X ∈ L, (Ffin ∩ dicut tail head X.1).card := by
    calc
      L.card = ∑ _X ∈ L, 1 := by simp
      _ ≤ ∑ X ∈ L, (Ffin ∩ dicut tail head X.1).card := Finset.sum_le_sum hcard_ge1
  have hsum_le : (∑ X ∈ L, (Ffin ∩ dicut tail head X.1).card) ≤ Ffin.card := by
    rw [hsum_inter]
    exact Finset.card_le_card Finset.inter_subset_left
  have hsum_eq : (∑ X ∈ L, (Ffin ∩ dicut tail head X.1).card) = L.card := by omega
  have hcard_eq1 : ∀ X ∈ L, (Ffin ∩ dicut tail head X.1).card = 1 := by
    intro X hX
    by_contra hne1
    have hge2 : 2 ≤ (Ffin ∩ dicut tail head X.1).card := by
      have := hcard_ge1 X hX
      omega
    have hgt : L.card < ∑ Y ∈ L, (Ffin ∩ dicut tail head Y.1).card := by
      calc
        L.card = ∑ _Y ∈ L, 1 := by simp
        _ < ∑ Y ∈ L, (Ffin ∩ dicut tail head Y.1).card :=
          Finset.sum_lt_sum hcard_ge1 ⟨X, hX, by omega⟩
    omega
  have hF_sub : Ffin ⊆ L.biUnion (fun X => dicut tail head X.1) := by
    have hEq : (Ffin ∩ L.biUnion (fun X => dicut tail head X.1)).card = Ffin.card := by
      rw [← hsum_inter, hsum_eq, hL_card]
    have hInterEq : Ffin ∩ L.biUnion (fun X => dicut tail head X.1) = Ffin :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact Finset.inter_eq_left.mp hInterEq
  let 𝓑 : Set (Set E) := {B | ∃ X ∈ L, (dicut tail head X.1 : Set E) = B}
  refine ⟨(Ffin : Set E), 𝓑, ?_, ?_, ?_, ?_, ?_⟩
  · rintro B ⟨X, _, rfl⟩
    exact ⟨isDicut_of_sourceSet tail head X, Set.toFinite _⟩
  · rintro B1 ⟨X1, hX1, rfl⟩ B2 ⟨X2, hX2, rfl⟩ hne
    have hXne : X1 ≠ X2 := fun h => hne (by rw [h])
    exact Finset.disjoint_coe.mpr (hL_disj X1 hX1 X2 hX2 hXne)
  · intro B hB _ hBne
    obtain ⟨X, hXeq⟩ := exists_sourceSet_of_isDicut tail head hB hBne
    rw [← hXeq]
    obtain ⟨e, he⟩ := hFhit X
    rw [Finset.mem_inter] at he
    exact ⟨e, he.1, he.2⟩
  · intro e he
    have he' := hF_sub he
    rw [Finset.mem_biUnion] at he'
    obtain ⟨X, hX, heX⟩ := he'
    exact Set.mem_sUnion.mpr ⟨(dicut tail head X.1 : Set E), ⟨X, hX, rfl⟩, heX⟩
  · rintro B ⟨X, hX, rfl⟩
    have hcast : ((Ffin : Set E) ∩ (dicut tail head X.1 : Set E)) =
        ((Ffin ∩ dicut tail head X.1 : Finset E) : Set E) := by
      simp
    rw [hcast, Set.ncard_coe_finset]
    exact hcard_eq1 X hX

end IntegralDijoinAndAssembly

end LucchesiYounger

private theorem finitePair : OMA.R_arxiv_1909_08373_R1.H1 := by
  intro V E hfinE tail head _ hconn
  by_cases hE : Nonempty E
  · have : Finite E := hfinE
    have : Finite V := LucchesiYounger.finite_vertices_of_connected tail head hconn
    let : Fintype V := Fintype.ofFinite V
    let : Fintype E := Fintype.ofFinite E
    classical
    obtain ⟨e0⟩ := hE
    exact LucchesiYounger.finite_lucchesi_younger tail head hconn (tail e0)
  · rw [not_nonempty_iff] at hE
    refine ⟨∅, ∅, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; exact (Set.notMem_empty B hB).elim
    · exact Set.pairwiseDisjoint_empty
    · intro B _ _ ⟨e, _⟩
      exact (hE.false e).elim
    · simp
    · intro B hB; exact (Set.notMem_empty B hB).elim

namespace FiniteDicutTests

variable {V E U : Type} {a b : E → V}

/-- Contract edges whose endpoints have the same label. -/
lemma connected (hc : (underlying a b).Connected) (q : V → U)
    (sur : Function.Surjective q) :
    (underlying (fun e : {e // q (a e) ≠ q (b e)} => q (a e.val))
      (fun e => q (b e.val))).Connected := by
  let T := {e // q (a e) ≠ q (b e)}
  let G := underlying (fun e : T => q (a e.val)) (fun e => q (b e.val))
  have edge (e : E) : G.Reachable (q (a e)) (q (b e)) := by
    by_cases h : q (a e) = q (b e)
    · rw [h]
    · exact G.adj_le_reachable _ _ ⟨h, Or.inl ⟨⟨e, h⟩, rfl, rfl⟩⟩
  have walk {x y : V} (p : (underlying a b).Walk x y) : G.Reachable (q x) (q y) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact edge e
      · exact (edge e).symm
  letI : Nonempty U := hc.nonempty.map q
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := sur x
  obtain ⟨v, rfl⟩ := sur y
  obtain ⟨p⟩ := hc.preconnected u v
  exact walk p

/-- A dicut of the contraction pulls back to the same edge set. -/
lemma lift_cut (q : V → U) (B : Set {e // q (a e) ≠ q (b e)})
    (h : IsDicut (fun e => q (a e.val)) (fun e => q (b e.val)) B) :
    IsDicut a b (Subtype.val '' B) := by
  obtain ⟨X, rfl, hx⟩ := h
  refine ⟨q ⁻¹' X, ?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · rintro ⟨ha, hb⟩
      change q (a e) ∈ X at ha
      change q (b e) ∉ X at hb
      exact ⟨⟨e, fun he => hb (he ▸ ha)⟩, ⟨ha, hb⟩, rfl⟩
  · rintro e ⟨ha, hb⟩
    change q (a e) ∉ X at ha
    change q (b e) ∈ X at hb
    exact hx ⟨e, fun he => ha (he.symm ▸ hb)⟩ ⟨ha, hb⟩

end FiniteDicutTests

namespace FiniteDicutTests

/-- Only finitely many prescribed cuts have to survive at once. -/
lemma marks (fin : OMA.R_arxiv_1909_08373_R1.H1) :
    OMA.R_arxiv_1909_08373_R1_H2_R1.H1 := by
  classical
  intro V E _ a b _ hc _ s
  choose X HX noIn using fun C : s => C.val.property.1
  let label : V → (↥s → Prop) := fun v C => v ∈ X C
  let U := Set.range label
  let q : V → ↥U := Set.rangeFactorization label
  let K := {e : E | q (a e) ≠ q (b e)}
  have cross (C : s) (e : E) (he : e ∈ C.val.val) : e ∈ K := by
    rw [HX C] at he
    intro h
    have eq : label (a e) = label (b e) := congrArg Subtype.val h
    exact he.2 (show label (b e) C from eq ▸ (show label (a e) C from he.1))
  have kfin : K.Finite := by
    refine (Set.finite_iUnion (fun C : s => C.val.property.2.1)).subset ?_
    intro e he
    by_contra contra
    apply he
    apply Subtype.ext
    funext C
    apply propext
    change a e ∈ X C ↔ b e ∈ X C
    constructor
    · intro ha
      by_contra hb
      exact contra (Set.mem_iUnion.mpr ⟨C, by rw [HX C]; exact ⟨ha, hb⟩⟩)
    · intro hb
      by_contra ha
      exact noIn C e ⟨ha, hb⟩
  let A := fun e : ↥K => q (a e.val)
  let D := fun e : ↥K => q (b e.val)
  have sur : Function.Surjective q := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  obtain ⟨F, L, cuts, sep, hit, cover, unique⟩ :=
    fin ↥U ↥K kfin.to_subtype A D (fun e => e.property) (connected hc q sur)
  have findMark (C : s) : ∃ e : ↥K, ∃ B ∈ L, e ∈ F ∩ B ∧ e.val ∈ C.val.val := by
    let Y : Set ↥K := Subtype.val ⁻¹' C.val.val
    have yd : IsDicut A D Y := by
      refine ⟨{u | u.val C}, ?_, ?_⟩
      · ext e
        change e.val ∈ C.val.val ↔ a e.val ∈ X C ∧ b e.val ∉ X C
        rw [HX C]
        rfl
      · exact fun e => noIn C e.val
    obtain ⟨e, he⟩ := C.val.property.2.2
    obtain ⟨x, xf, xy⟩ := hit Y yd (C.val.property.2.1.preimage Subtype.val_injective.injOn)
      ⟨⟨e, cross C e he⟩, he⟩
    obtain ⟨B, hB, xb⟩ := Set.mem_sUnion.mp (cover xf)
    exact ⟨x, B, hB, ⟨xf, xb⟩, xy⟩
  choose e B hB he hC using findMark
  have cert (C : s) : (IsDicut a b (Subtype.val '' B C) ∧
      (Subtype.val '' B C).Finite ∧ (Subtype.val '' B C).Nonempty) ∧
      (e C).val ∈ Subtype.val '' B C := by
    have hh := cuts (B C) (hB C)
    have mem := Set.mem_image_of_mem Subtype.val (he C).2
    exact ⟨⟨lift_cut q (B C) hh.1, hh.2.image _, ⟨_, mem⟩⟩, mem⟩
  refine ⟨fun C => ⟨((e C).val, Subtype.val '' B C), hC C, cert C⟩, ?_⟩
  intro C J
  by_cases eq : B C = B J
  · left
    have hm := he C
    rw [eq] at hm
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (unique _ (hB J))
    have hj := he J
    rw [hw, Set.mem_singleton_iff] at hm hj
    change ((e C).val, Subtype.val '' B C) = ((e J).val, Subtype.val '' B J)
    rw [hm.trans hj.symm, eq]
  · right
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
    have ji : j = i := Subtype.ext heq
    subst j
    exact Set.disjoint_left.mp (sep (hB C) (hB J) eq) hi hj

end FiniteDicutTests

theorem OMA.solution : OMA.R_arxiv_1909_08373_R1_H2_R1.H1 :=
  FiniteDicutTests.marks finitePair
