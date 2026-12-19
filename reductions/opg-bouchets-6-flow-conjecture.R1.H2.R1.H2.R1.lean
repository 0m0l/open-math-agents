import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1_H2_R1

namespace OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_bouchets_6_flow_conjecture
open OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1

/-- Balanced-loop-free bidirected multigraphs on `4 ≤ |V|` containing at least one unbalanced
loop (`src e = tgt e ∧ inSrc e = inTgt e`) and a twin-free edge. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    4 ≤ Fintype.card V →
    (∀ e : E, src e = tgt e → inSrc e = inTgt e) →
    (∃ e : E, src e = tgt e ∧ inSrc e = inTgt e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

/-- Strictly loopless non-orientable bidirected multigraphs on `4 ≤ |V|` (`∀ e, src e ≠ tgt e`)
with a twin-free edge. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    4 ≤ Fintype.card V →
    (∀ e : E, src e ≠ tgt e) →
    (∃ e : E, inSrc e = inTgt e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

section

/-- A balanced loop (`src e = tgt e ∧ inSrc e ≠ inTgt e`) contributes zero net flow at every vertex. -/
private lemma balanced_loop_contrib_zero {V : Type} [DecidableEq V]
    {s t : V} {a b : Bool} (hst : s = t) (hab : a ≠ b) (v : V) :
    (if s = v then sgn a else 0) + (if t = v then sgn b else 0) = 0 := by
  subst hst
  by_cases hv : s = v
  · rw [if_pos hv, if_pos hv]
    cases a <;> cases b <;> simp_all [sgn]
  · rw [if_neg hv, if_neg hv]
    norm_num

/-- Restricting a nowhere-zero `k`-flow by deleting all balanced loops yields a nowhere-zero
`k`-flow on the remaining edges. -/
private lemma restrict_flow_remove_balanced_loops {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (inSrc inTgt : E → Bool) {k : ℕ} {φ : E → ℤ}
    (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    let E' := {e : E // ¬ (src e = tgt e ∧ inSrc e ≠ inTgt e)}
    IsNowhereZeroFlow (fun e : E' => src e.1) (fun e : E' => tgt e.1)
      (fun e : E' => inSrc e.1) (fun e : E' => inTgt e.1) k (fun e : E' => φ e.1) := by
  classical
  intro E'
  refine ⟨fun e => hflow.1 e.1, fun v => ?_⟩
  rw [conservation_eq]
  have hfull := hflow.2 v
  rw [conservation_eq] at hfull
  let P : E → Prop := fun e => ¬ (src e = tgt e ∧ inSrc e ≠ inTgt e)
  have hsplit : (∑ e : E, ((if src e = v then sgn (inSrc e) else 0) +
      (if tgt e = v then sgn (inTgt e) else 0)) * φ e) =
    (∑ e ∈ Finset.univ.filter P, ((if src e = v then sgn (inSrc e) else 0) +
      (if tgt e = v then sgn (inTgt e) else 0)) * φ e) +
    (∑ e ∈ Finset.univ.filter (fun e => ¬ P e), ((if src e = v then sgn (inSrc e) else 0) +
      (if tgt e = v then sgn (inTgt e) else 0)) * φ e) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
  have hbal_zero : (∑ e ∈ Finset.univ.filter (fun e => ¬ P e),
      ((if src e = v then sgn (inSrc e) else 0) +
        (if tgt e = v then sgn (inTgt e) else 0)) * φ e) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hnotP : ¬ P e := (Finset.mem_filter.mp he).2
    have hbal : src e = tgt e ∧ inSrc e ≠ inTgt e := by
      dsimp only [P] at hnotP
      push Not at hnotP
      exact hnotP
    rw [balanced_loop_contrib_zero hbal.1 hbal.2 v, zero_mul]
  have hsub_eq : (∑ e : E', ((if src e.1 = v then sgn (inSrc e.1) else 0) +
      (if tgt e.1 = v then sgn (inTgt e.1) else 0)) * φ e.1) =
    ∑ e ∈ Finset.univ.filter P, ((if src e = v then sgn (inSrc e) else 0) +
      (if tgt e = v then sgn (inTgt e) else 0)) * φ e := by
    refine Finset.sum_bij (fun (e : E') _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
    · intro e _; rfl
  rw [hsub_eq]
  linarith

/-- Extending a nowhere-zero `6`-flow on the balanced-loop-free edge subtype back to all edges
by assigning flow value `1` on every balanced loop yields a nowhere-zero `6`-flow on `E`. -/
private lemma extend_flow_add_balanced_loops {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (inSrc inTgt : E → Bool)
    {ψ : {e : E // ¬ (src e = tgt e ∧ inSrc e ≠ inTgt e)} → ℤ}
    (hψ : IsNowhereZeroFlow (fun e => src e.1) (fun e => tgt e.1)
      (fun e => inSrc e.1) (fun e => inTgt e.1) 6 ψ) :
    ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ := by
  classical
  let P : E → Prop := fun e => ¬ (src e = tgt e ∧ inSrc e ≠ inTgt e)
  let φ : E → ℤ := fun e => if h : P e then ψ ⟨e, h⟩ else 1
  refine ⟨φ, ?_, fun v => ?_⟩
  · intro e
    by_cases h : P e
    · simpa [φ, h] using hψ.1 ⟨e, h⟩
    · simp only [φ, dif_neg h]
      norm_num
  · rw [conservation_eq]
    have hsplit : (∑ e : E, ((if src e = v then sgn (inSrc e) else 0) +
        (if tgt e = v then sgn (inTgt e) else 0)) * φ e) =
      (∑ e ∈ Finset.univ.filter P, ((if src e = v then sgn (inSrc e) else 0) +
        (if tgt e = v then sgn (inTgt e) else 0)) * φ e) +
      (∑ e ∈ Finset.univ.filter (fun e => ¬ P e), ((if src e = v then sgn (inSrc e) else 0) +
        (if tgt e = v then sgn (inTgt e) else 0)) * φ e) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
    have hbal_zero : (∑ e ∈ Finset.univ.filter (fun e => ¬ P e),
        ((if src e = v then sgn (inSrc e) else 0) +
          (if tgt e = v then sgn (inTgt e) else 0)) * φ e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnotP : ¬ P e := (Finset.mem_filter.mp he).2
      have hbal : src e = tgt e ∧ inSrc e ≠ inTgt e := by
        dsimp only [P] at hnotP
        push Not at hnotP
        exact hnotP
      rw [balanced_loop_contrib_zero hbal.1 hbal.2 v, zero_mul]
    have hsub_eq : (∑ e ∈ Finset.univ.filter P, ((if src e = v then sgn (inSrc e) else 0) +
        (if tgt e = v then sgn (inTgt e) else 0)) * φ e) =
      ∑ e : {e : E // P e}, ((if src e.1 = v then sgn (inSrc e.1) else 0) +
        (if tgt e.1 = v then sgn (inTgt e.1) else 0)) * ψ e := by
      symm
      refine Finset.sum_bij (fun (e : {e : E // P e}) _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
      · intro e _
        simp only [φ, dif_pos e.2]
        rfl
    have hψv := hψ.2 v
    rw [conservation_eq] at hψv
    rw [hsplit, hbal_zero, add_zero, hsub_eq]
    exact hψv

end

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V E _ _ _ src tgt inSrc inTgt hV4 hnonorient _htwin hex
  let E' := {e : E // ¬ (src e = tgt e ∧ inSrc e ≠ inTgt e)}
  let src' : E' → V := fun e => src e.1
  let tgt' : E' → V := fun e => tgt e.1
  let inSrc' : E' → Bool := fun e => inSrc e.1
  let inTgt' : E' → Bool := fun e => inTgt e.1
  have hno_bal : ∀ e : E', src' e = tgt' e → inSrc' e = inTgt' e := by
    intro e hst
    by_contra hne
    exact e.2 ⟨hst, hne⟩
  have hnonorient' : ∃ e : E', inSrc' e = inTgt' e := by
    rcases hnonorient with ⟨e, he⟩
    exact ⟨⟨e, fun h => h.2 he⟩, he⟩
  have hex' : ∃ (k : ℕ) (φ : E' → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src' tgt' inSrc' inTgt' k φ := by
    rcases hex with ⟨k, φ, hk7, hflow⟩
    exact ⟨k, fun e => φ e.1, hk7, restrict_flow_remove_balanced_loops src tgt inSrc inTgt hflow⟩
  suffices h6' : ∃ ψ : E' → ℤ, IsNowhereZeroFlow src' tgt' inSrc' inTgt' 6 ψ by
    rcases h6' with ⟨ψ, hψ⟩
    exact extend_flow_add_balanced_loops src tgt inSrc inTgt hψ
  by_cases htwin' : ∃ e : E', ∀ e' : E', e' ≠ e →
      ¬ (src' e' = src' e ∧ tgt' e' = tgt' e ∧ inSrc' e' = inSrc' e ∧ inTgt' e' = inTgt' e)
  · by_cases hloop : ∃ e : E', src' e = tgt' e
    · rcases hloop with ⟨e, he⟩
      have hunbal : ∃ e : E', src' e = tgt' e ∧ inSrc' e = inTgt' e :=
        ⟨e, he, hno_bal e he⟩
      exact h1 V E' src' tgt' inSrc' inTgt' hV4 hno_bal hunbal htwin' hex'
    · push Not at hloop
      exact h2 V E' src' tgt' inSrc' inTgt' hV4 hloop hnonorient' htwin' hex'
  · exact twin_bundle_six_flow V E' src' tgt' inSrc' inTgt' htwin'

end OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1_H2_R1
