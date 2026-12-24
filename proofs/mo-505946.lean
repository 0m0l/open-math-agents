import OMAStatements.S_mo_505946

/-!
For the antecedent of combining quantification and propositional logic
with a single operation see R. B. Brandom, A Binary Sheffer Operator
Which Does the Work of Quantifiers and Sentential Connectives, Notre Dame
Journal of Formal Logic 20 (1979). Our gate binds the last variable
explicitly. The negative result uses diagonal negation, not an assumption
that the chosen coding itself is definable.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_505946.Program

open FirstOrder FirstOrder.Language

variable {L : Language.{0,0}} {α M : Type} [Nonempty M] [L.Structure M]
  {n : ℕ} (v : α → M) (xs : Fin n → M)

private theorem evalNand (p q : Program L α n) :
    (nand p q).expand.Realize v xs ↔ ¬(p.expand.Realize v xs ∧ q.expand.Realize v xs) := by
  simp [nand, expand, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_inf, Fin.snoc_comp_castSucc]

private theorem evalNeg (p : Program L α n) :
    p.neg.expand.Realize v xs ↔ ¬p.expand.Realize v xs := by
  rw [neg, evalNand]
  simp

private theorem correct (φ : L.BoundedFormula α n) :
    (compile φ).expand.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum =>
    simp [compile, contradiction, expand, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.Realize]
  | equal => rfl
  | rel => rfl
  | imp p q ihp ihq =>
    rw [compile, evalNand, evalNeg, ihp, ihq, BoundedFormula.realize_imp]
    exact ⟨fun h hp => Classical.byContradiction fun hn => h ⟨hp, hn⟩,
      fun h e => e.2 (h e.1)⟩
  | all p ih =>
    rw [compile, expand, BoundedFormula.realize_all, BoundedFormula.realize_all]
    apply forall_congr'
    intro a
    rw [BoundedFormula.realize_not, BoundedFormula.realize_inf, evalNeg, ih]
    simp

private def singletonModel (L : Language.{0,0}) : L.Structure Unit where
  funMap _ _ := ()
  RelMap _ _ := True

private theorem atomTrue (p : Program L α n) (h : p.gateFree) :
    letI := singletonModel L
    p.expand.Realize (fun _ => ()) (fun _ => ()) := by
  letI := singletonModel L
  induction p with
  | eqn => exact Subsingleton.elim _ _
  | atom => exact True.intro
  | weaken p ih =>
    rw [expand, BoundedFormula.realize_liftAt_one_self]
    exact ih h
  | gate => exact False.elim h

end OMA.S_mo_505946.Program

open FirstOrder FirstOrder.Language OMA.S_mo_505946

theorem OMA.solution : type_of% @OMA.S_mo_505946.main := by
  intro L
  refine ⟨?_, ?_, ?_⟩
  · intro α n φ M _ _ v xs
    exact Program.correct v xs φ
  · intro α n p h
    exact ⟨Unit, inferInstance, Program.singletonModel L, fun _ => (), fun _ => (),
      Program.atomTrue p h⟩
  · rintro M _ code ⟨U, h⟩
    let δ : L.Formula Unit := (U.relabel (fun _ => ())).not
    let a := code δ
    have eq₁ : U.Realize (fun _ => a) ↔ δ.Realize (fun _ => a) := by
      have e : (fun b : Bool => if b then code δ else a) = fun _ => a := by
        funext b
        cases b <;> rfl
      exact e ▸ h δ a
    have eq₂ : δ.Realize (fun _ => a) ↔ ¬U.Realize (fun _ => a) := by
      unfold δ
      rw [Formula.realize_not, Formula.realize_relabel]
      rfl
    have bad := eq₁.trans eq₂
    exact (fun hno => hno (bad.mpr hno)) (fun hy => bad.mp hy hy)
