import OMAStatements.S_mo_14435
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_14435

theorem p14435_term {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom)
    (hf : ∀ {n : Nat} (f : L.Func n) (v : Fin n → M.Dom),
      φ (M.func f v) = N.func f (fun i => φ (v i)))
    {k : Nat} (ρ : Fin k → M.Dom) (t : Term L k) :
    evalTerm N (fun i => φ (ρ i)) t = φ (evalTerm M ρ t) := by
  induction t with
  | var i => rfl
  | app f args ih =>
    simp only [evalTerm]
    rw [hf]
    congr 1
    funext j
    exact ih j

theorem p14435_elem_inj {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom)
    (h : IsElemEmb M N φ) : Function.Injective φ := by
  intro x y hxy
  have := (h (Formula.eq (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))) ![x, y]).mpr
  exact this hxy

theorem p14435_elem_strong {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom)
    (h : IsElemEmb M N φ) : IsStrongHom M N φ := by
  refine ⟨?_, ?_⟩
  · intro n f v
    have := (h (Formula.eq (Term.app f (fun i : Fin n => Term.var i.castSucc))
      (Term.var (Fin.last n))) (Fin.snoc v (M.func f v))).mp
    simp only [Eval, evalTerm, Fin.snoc_castSucc, Fin.snoc_last] at this
    exact (this trivial).symm
  · intro n r v
    exact h (Formula.rel r (fun i : Fin n => Term.var i)) v

theorem p14435_iso_elem {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom)
    (h : IsModIso M N φ) : IsElemEmb M N φ := by
  obtain ⟨⟨hf, hr⟩, ψ, ⟨_, hr'⟩, h1, h2⟩ := h
  intro k ψf
  induction ψf with
  | eq t₁ t₂ =>
    intro ρ
    simp only [Eval]
    rw [p14435_term M N φ hf, p14435_term M N φ hf]
    constructor
    · intro e; rw [e]
    · intro e
      have := congrArg ψ e
      rwa [h1, h1] at this
  | rel r args =>
    intro ρ
    simp only [Eval]
    have : (fun j => evalTerm N (fun i => φ (ρ i)) (args j)) =
        fun j => φ (evalTerm M ρ (args j)) := by
      funext j; exact p14435_term M N φ hf ρ (args j)
    rw [this]
    constructor
    · exact hr r _
    · intro hn
      have := hr' r _ hn
      simpa only [h1] using this
  | falsum => intro ρ; exact Iff.rfl
  | imp a b iha ihb =>
    intro ρ
    simp only [Eval]
    rw [iha ρ, ihb ρ]
  | all a ih =>
    intro ρ
    simp only [Eval]
    have hs : ∀ (x : M.Dom), (snocEnv (φ x) fun i => φ (ρ i)) = fun i => φ (snocEnv x ρ i) := by
      intro x; funext i
      rcases i with ⟨_ | j, hj⟩ <;> rfl
    constructor
    · intro H b
      have := (ih (snocEnv (ψ b) ρ)).mp (H (ψ b))
      rw [← hs, h2] at this
      exact this
    · intro H a'
      rw [ih, ← hs]
      exact H _

theorem p14435_elem_morley {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom) :
    IsElemEmb M N φ ↔ IsStrongHom (morleyize M) (morleyize N) φ := by
  constructor
  · intro h
    exact ⟨(p14435_elem_strong M N φ h).1, fun r v => h r v⟩
  · intro h k ψ ρ
    exact h.2 ψ ρ

theorem p14435_elem_morley_hom {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom)
    (hd : ∀ {k : Nat} (ψ : Formula L k) (ρ : Fin k → M.Dom), Eval M ψ ρ ∨ ¬ Eval M ψ ρ) :
    IsElemEmb M N φ ↔ IsHom (morleyize M) (morleyize N) φ := by
  constructor
  · intro h
    have := (p14435_elem_morley M N φ).mp h
    exact ⟨this.1, fun r v hv => (this.2 r v).mp hv⟩
  · intro h k ψ ρ
    constructor
    · exact h.2 ψ ρ
    · intro hn
      rcases hd ψ ρ with hm | hm
      · exact hm
      · have := h.2 (Formula.imp ψ Formula.falsum) ρ hm
        exact (this hn).elim

theorem p14435_sol : type_of% @OMA.S_mo_14435.main := by
  refine ⟨⟨fun M N φ h => ⟨p14435_elem_inj M N φ h, p14435_elem_strong M N φ h⟩,
    fun M N φ h => ⟨h.1, fun r v hv => (h.2 r v).mp hv⟩,
    fun M N φ h => p14435_iso_elem M N φ h⟩,
    ⟨fun M N φ => p14435_elem_morley M N φ,
     fun M N φ hd => p14435_elem_morley_hom M N φ hd⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, Function.bijective_id, ?_⟩
    · intro n f; exact Empty.elim f
    · intro n r v _
      rcases n with _ | _ | n
      · exact Empty.elim r
      · exact trivial
      · exact Empty.elim r
    · intro h
      have := (h.2 (n := 1) () (fun _ => false)).mpr trivial
      exact Bool.false_ne_true this
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro n f; exact Empty.elim f
    · intro n r v
      rcases n with _ | _ | n
      · exact Empty.elim r
      · exact Iff.rfl
      · exact Empty.elim r
    · intro h
      exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)
    · intro h
      have := (h (Formula.all (Formula.all
        (Formula.eq (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))))) Fin.elim0).mpr
        (fun _ _ => rfl)
      exact Bool.false_ne_true (this true false)
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro n f; exact Empty.elim f
    · intro n r v
      rcases n with _ | _ | n
      · exact Empty.elim r
      · exact ⟨fun h => h.elim, fun h => Bool.false_ne_true h⟩
      · exact Empty.elim r
    · intro a b _; rfl
    · intro h
      have := (h (Formula.imp (Formula.all (Formula.imp
        (Formula.rel (show unarySig.Rel 1 from ()) (fun _ => Term.var (0 : Fin 1)))
          Formula.falsum)) Formula.falsum) Fin.elim0).mpr
        (fun H => H true rfl)
      exact this (fun _ h => h)

end OMA.S_mo_14435

theorem OMA.solution : type_of% @OMA.S_mo_14435.main := OMA.S_mo_14435.p14435_sol
