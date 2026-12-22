import OMAStatements.S_mo_450746

open FirstOrder OMA.S_mo_450746

namespace OMA.P_mo_450746

universe u

theorem realize_graph {ι : ℕ → Type} (ops : Operations.{u} ι)
    (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal.{u}) (y : Ordinal.{u}) :
    letI := graphStructure ops
    (graphFormula n r).Realize xs (fun _ => y) ↔ ops n r xs = some y := by
  letI := graphStructure ops
  let terms : Fin (n + 2) → (graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1) :=
    Fin.lastCases (.var (.inr 0)) (fun i => .var (.inl i))
  let v : Fin (n + 2) → Ordinal.{u} :=
    fun i => (terms i).realize (Sum.elim xs (fun _ => y))
  change ops n r (Fin.init v) = some (v (Fin.last (n + 1))) ↔ _
  have hv : v = Fin.snoc xs y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [v, terms]
    · simp [v, terms]
  rw [hv, Fin.init_snoc, Fin.snoc_last]

end OMA.P_mo_450746

theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  letI := graphStructure ops
  let f := fun n r xs => (ops n r xs).getD (xs 0)
  have hGraph := OMA.P_mo_450746.realize_graph ops
  have hClosed (S : Set _) : OpClosed ops S ↔
      ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S := by
    constructor
    · intro hS n r xs hxs
      cases h : ops n r xs with
      | none => simpa [f, h] using hxs 0
      | some y => simpa [f, h] using hS n r xs y hxs h
    · intro hS n r xs y hxs hy
      simpa [f, hy] using hS n r xs hxs
  refine ⟨f, hGraph, ?_, hClosed, ?_⟩
  · intro n r xs h
    obtain ⟨y, hy⟩ := Language.BoundedFormula.realize_ex.mp h
    have hval : Fin.snoc (Fin.elim0 : Fin 0 → _) y = fun _ => y := by
      funext i
      exact Fin.lastCases (Fin.snoc_last _ _) (fun j => Fin.elim0 j) i
    rw [hval] at hy
    have hOp := (hGraph n r xs y).mp hy
    exact (hGraph n r xs _).mpr (by simp [f, hOp])
  · intro A
    have hSets : {S | A ⊆ S ∧ OpClosed ops S} =
        {S | A ⊆ S ∧ ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S} := by
      ext S
      exact and_congr_right fun _ => hClosed S
    exact congrArg Set.sInter hSets
