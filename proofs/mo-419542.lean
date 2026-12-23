import OMAStatements.S_mo_419542
import Mathlib.Tactic.Linarith

open CategoryTheory TopologicalSpace
open OMA.S_mo_419542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419542.main) := by
  rintro ⟨C, cat, ⟨e⟩⟩
  let : Category.{0} C := cat
  obtain ⟨c⟩ : Nonempty C := by
    by_contra h
    have hle : e (⊤ : Opens ℝ) ≤ e (⊥ : Opens ℝ) := by
      intro x _
      exact (h ⟨x⟩).elim
    have hab := e.le_iff_le.mp hle
    exact (hab (Set.mem_univ (0 : ℝ)) : (0 : ℝ) ∈ (∅ : Set ℝ))
  let P : PresheafSubterminal C :=
    ⟨{x | Nonempty (x ⟶ c)}, fun f ⟨g⟩ => ⟨f ≫ g⟩⟩
  let U := e.symm P
  have heU : e U = P := e.apply_symm_apply P
  have hc : c ∈ P.carrier := ⟨𝟙 c⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∈ U := by
    let E : PresheafSubterminal C := ⟨∅, fun _ h => h.elim⟩
    by_contra! h
    have hle : U ≤ e.symm E := fun x hx => (h x hx).elim
    have hPE := e.monotone hle
    rw [heU, e.apply_symm_apply] at hPE
    exact hPE hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen a ha
  let b := a + ε / 2
  have hb : b ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [b]
    constructor <;> linarith
  have hab : a ≠ b := by
    dsimp [b]
    intro h
    linarith
  let V (t : ℝ) : Opens ℝ := ⟨(U : Set ℝ) ∩ {x | x ≠ t}, U.isOpen.inter isOpen_ne⟩
  let T : PresheafSubterminal C :=
    ⟨(e (V a)).carrier ∪ (e (V b)).carrier,
      fun f h => h.elim (fun h => Or.inl ((e (V a)).downward_closed f h))
        (fun h => Or.inr ((e (V b)).downward_closed f h))⟩
  have hVa : V a ≤ e.symm T := e.le_iff_le.mp (by
    rw [e.apply_symm_apply]
    exact fun _ h => Or.inl h)
  have hVb : V b ≤ e.symm T := e.le_iff_le.mp (by
    rw [e.apply_symm_apply]
    exact fun _ h => Or.inr h)
  have hUT : U ≤ e.symm T := by
    intro x hx
    by_cases h : x = a
    · exact hVb ⟨hx, h.trans_ne hab⟩
    · exact hVa ⟨hx, h⟩
  have hPT := e.monotone hUT
  rw [heU, e.apply_symm_apply] at hPT
  have hexclude (t : ℝ) (ht : t ∈ U) (hct : c ∈ (e (V t)).carrier) : False := by
    have hPV : P ≤ e (V t) := fun _ ⟨f⟩ => (e (V t)).downward_closed f hct
    have hUV : U ≤ V t := e.le_iff_le.mp (by simpa only [heU] using hPV)
    exact (hUV ht).2 rfl
  exact (hPT hc).elim (hexclude a ha) (hexclude b hb)
