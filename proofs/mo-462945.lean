import OMAStatements.S_mo_462945

namespace OMA.S_mo_462945.Aux
open OMA.S_mo_462945

universe u v

def homComp {S : Type v} {arity : S → ℕ} {n : ℕ} {X Y Z : Model.{u, v} arity n}
    (ψ : Hom Y Z) (φ : Hom X Y) : Hom X Z where
  map := fun x => ψ.map (φ.map x)
  op := by intro s x; rw [φ.op, ψ.op]
  input := by intro i x; rw [φ.input, ψ.input]

def homId {S : Type v} {arity : S → ℕ} {n : ℕ} (X : Model.{u, v} arity n) : Hom X X where
  map := fun x => x
  op := by intro s x; rfl
  input := by intro i x; rfl

theorem eval_natural {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) (X Y : Model arity n) (hX : valid X) (hY : valid Y)
    (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F t X hX x) = eval F t Y hY (φ.map x) := by
  unfold eval
  have := F.lift_unique Y hY (fun _ => φ.map x) (homComp φ (F.lift X hX (fun _ => x)))
    (by intro j; show φ.map _ = _; rw [F.lift_gen])
  rw [← this]
  rfl

theorem eval_gen {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) :
    eval F t F.model F.isValid (F.gen 0) = t := by
  unfold eval
  have := F.lift_unique F.model F.isValid (fun _ => F.gen 0) (homId _)
    (by intro j; show F.gen j = F.gen 0; congr 1; exact Subsingleton.elim _ _)
  rw [← this]
  rfl

theorem op_eq_eval {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (η : Operation valid) (X : Model arity n) (h : valid X) (x : X.carrier) :
    η.apply X h x = eval F (η.apply F.model F.isValid (F.gen 0)) X h x := by
  unfold eval
  rw [η.natural F.model X F.isValid h, F.lift_gen]

end OMA.S_mo_462945.Aux

open OMA.S_mo_462945 OMA.S_mo_462945.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro H
    let η : Operation valid :=
      { apply := fun X h x => eval (F 1) t X h x
        preserves := by
          intro X h s x
          let A := F (arity s)
          let ψ := A.lift X h x
          have e1 : X.op s x = ψ.map (A.model.op s A.gen) := by
            rw [ψ.op]; congr 1; funext j; exact (A.lift_gen X h x j).symm
          show eval (F 1) t X h (X.op s x) = X.op s (fun j => eval (F 1) t X h (x j))
          rw [e1, ← eval_natural (F 1) t _ _ A.isValid h ψ, H s, ψ.op]
          congr 1; funext j
          rw [eval_natural (F 1) t _ _ A.isValid h ψ]
          show eval (F 1) t X h ((A.lift X h x).map (A.gen j)) = _
          rw [A.lift_gen]
        natural := by
          intro X Y hX hY φ x
          exact eval_natural (F 1) t X Y hX hY φ x }
    refine ⟨η, eval_gen (F 1) t, ?_⟩
    intro η' hη'
    obtain ⟨a, p, q⟩ := η'
    have : a = fun X h x => eval (F 1) t X h x := by
      funext X h x
      have := op_eq_eval (F 1) ⟨a, p, q⟩ X h x
      simp only at hη' this
      rw [this, hη']
    subst this
    rfl
  · rintro ⟨η, hη, -⟩ s
    intro A
    have key : ∀ X h x, eval (F 1) t X h x = η.apply X h x := by
      intro X h x; rw [op_eq_eval (F 1) η X h x, hη]
    simp only [key]
    exact η.preserves _ _ _ _
