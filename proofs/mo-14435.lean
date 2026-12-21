import OMAStatements.S_mo_14435
import Mathlib

open OMA.S_mo_14435

namespace OMA.P_mo_14435

theorem env_zero {A : Type} {n : Nat} (a : A) (v : Fin n → A) :
    snocEnv a v 0 = a := rfl

theorem env_succ {A : Type} {n : Nat} (a : A) (v : Fin n → A) (i : Fin n) :
    snocEnv a v i.succ = v i := by
  cases i
  rfl

theorem env_map {A B : Type} {n : Nat} (f : A → B) (a : A) (v : Fin n → A) :
    (fun i => f (snocEnv a v i)) = snocEnv (f a) (fun i => f (v i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [env_zero, env_zero]
  · rw [env_succ, env_succ]

theorem elem_strong {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom)
    (h : IsElemEmb M N f) : Function.Injective f ∧ IsStrongHom M N f := by
  constructor
  · intro a b hab
    have t := h (Formula.eq (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2)))
      (snocEnv a (fun _ : Fin 1 => b))
    change a = b ↔ f a = f b at t
    exact t.mpr hab
  · constructor
    · intro n g v
      have t := h (Formula.eq (Term.var (0 : Fin (n+1)))
        (Term.app g (fun i => Term.var i.succ))) (snocEnv (M.func g v) v)
      simp only [Eval, evalTerm, env_zero, env_succ] at t
      exact t.mp True.intro
    · intro n r v
      simpa only [Eval, evalTerm] using h (Formula.rel r (fun i => Term.var i)) v

theorem strong_hom {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom)
    (h : IsStrongHom M N f) : IsHom M N f :=
  ⟨h.1, fun r v => (h.2 r v).mp⟩

theorem term_pres {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom)
    (h : IsHom M N f) {k : Nat} (t : Term L k) (v : Fin k → M.Dom) :
    f (evalTerm M v t) = evalTerm N (fun i => f (v i)) t := by
  induction t with
  | var i => rfl
  | app g ts ih =>
    simp only [evalTerm, h.1, ih]

theorem iso_elem {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom)
    (h : IsModIso M N f) : IsElemEmb M N f := by
  obtain ⟨hf, g, hg, hl, hr⟩ := h
  have hi : Function.Injective f := by
    intro a b hab
    simpa only [hl] using congrArg g hab
  have hs : IsStrongHom M N f := ⟨hf.1, fun r v => ⟨hf.2 r v, fun h => by
    simpa only [hl] using hg.2 r (fun i => f (v i)) h⟩⟩
  intro k p
  induction p with
  | eq t u =>
    intro v
    simp only [Eval, ← term_pres M N f hf]
    exact ⟨congrArg f, fun hab => hi hab⟩
  | rel r ts =>
    intro v
    simp only [Eval, ← term_pres M N f hf]
    exact hs.2 r _
  | falsum => intro v; rfl
  | imp p q hp hq =>
    intro v
    simp only [Eval, hp v, hq v]
  | all p hp =>
    intro v
    simp only [Eval]
    constructor
    · intro h b
      have t := (hp (snocEnv (g b) v)).mp (h (g b))
      rw [env_map, hr] at t
      exact t
    · intro h a
      apply (hp (snocEnv a v)).mpr
      rw [env_map]
      exact h (f a)

theorem mor_strong {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom) :
    IsElemEmb M N f ↔ IsStrongHom (morleyize M) (morleyize N) f := by
  constructor
  · intro h
    exact ⟨(elem_strong M N f h).2.1, fun p v => h p v⟩
  · intro h k p v
    exact h.2 p v

theorem mor_hom {L : FOSig} (M N : Struct L) (f : M.Dom → N.Dom)
    (hd : ∀ {k : Nat} (p : Formula L k) (v : Fin k → M.Dom), Eval M p v ∨ ¬ Eval M p v) :
    IsElemEmb M N f ↔ IsHom (morleyize M) (morleyize N) f := by
  constructor
  · intro h
    exact strong_hom (morleyize M) (morleyize N) f ((mor_strong M N f).mp h)
  · intro h k p v
    refine ⟨h.2 p v, fun hn => ?_⟩
    rcases hd p v with hm | hm
    · exact hm
    · have t := h.2 (Formula.imp p Formula.falsum) v hm
      exact False.elim (t hn)

theorem sep1 : IsHom structBoolTrue structBoolAll id ∧
    Function.Bijective (id : Bool → Bool) ∧ ¬ IsStrongHom structBoolTrue structBoolAll id := by
  refine ⟨⟨?_, ?_⟩, Function.bijective_id, ?_⟩
  · intro n f; exact Empty.elim f
  · intro n r v h
    rcases n with _ | _ | n
    · exact Empty.elim r
    · cases r; trivial
    · exact Empty.elim r
  · intro h
    have t := (h.2 (n := 1) () (fun _ => false)).mpr True.intro
    change false = true at t
    contradiction

theorem sep2 : IsStrongHom structBoolAll structUnitAll (fun _ => ()) ∧
    ¬ Function.Injective (fun _ : Bool => ()) ∧ ¬ IsElemEmb structBoolAll structUnitAll (fun _ => ()) := by
  have hn : ¬ Function.Injective (fun _ : Bool => ()) := by
    intro h
    have t := h (a₁ := false) (a₂ := true) rfl
    contradiction
  refine ⟨⟨?_, ?_⟩, hn, fun h => hn (elem_strong structBoolAll structUnitAll (fun _ => ()) h).1⟩
  · intro n f; exact Empty.elim f
  · intro n r v
    rcases n with _ | _ | n
    · exact Empty.elim r
    · cases r; rfl
    · exact Empty.elim r

theorem sep3 : IsStrongHom structUnitNone structBoolTrue (fun _ => false) ∧
    Function.Injective (fun _ : Unit => false) ∧ ¬ IsElemEmb structUnitNone structBoolTrue (fun _ => false) := by
  refine ⟨⟨?_, ?_⟩, (by intro a b h; exact Subsingleton.elim a b), ?_⟩
  · intro n f; exact Empty.elim f
  · intro n r v
    rcases n with _ | _ | n
    · exact Empty.elim r
    · cases r; change False ↔ false = true; simp
    · exact Empty.elim r
  · intro h
    let p : Formula unarySig 1 := Formula.rel (n := 1) () (fun i => Term.var i)
    have t := (h (Formula.all (Formula.imp p Formula.falsum)) (fun _ => ())).mp (by
      intro a ha
      exact ha)
    exact t true rfl

end OMA.P_mo_14435

open OMA.P_mo_14435

theorem OMA.solution : type_of% @OMA.S_mo_14435.main := by
  exact ⟨⟨elem_strong, strong_hom, iso_elem⟩, ⟨mor_strong, mor_hom⟩, sep1, sep2, sep3⟩
