import OMAStatements.S_mo_435707

open OMA.S_mo_435707

namespace OMA.P_mo_435707

open Quiver

theorem fd_iff_finite (X : Type*) : FiniteDimensional ℂ (X →₀ ℂ) ↔ Finite X := by
  constructor
  · intro h
    exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := X))
  · intro h
    infer_instance

def pw {V : Type*} [Quiver V] {a : V} (p : Path a a) : ℕ → Path a a
  | 0 => Path.nil
  | n + 1 => (pw p n).comp p

theorem pw_length {V : Type*} [Quiver V] {a : V} (p : Path a a) (n : ℕ) :
    (pw p n).length = n * p.length := by
  induction n with
  | zero => simp [pw]
  | succ n ih => simp [pw, Path.length_comp, ih, Nat.succ_mul]

def R (V : Type*) [Quiver V] (c b : V) : Prop := ∃ p : Path c b, 0 < p.length

theorem part1 (V : Type*) [Finite V] [Quiver V] [∀ a b : V, Subsingleton (a ⟶ b)] :
    FiniteDimensional ℂ (PathSpace V) ↔ ∀ (a : V) (p : Path a a), p.length = 0 := by
  refine (fd_iff_finite _).trans ?_
  constructor
  · intro hfin a p
    by_contra hp
    have hinj : Function.Injective (fun n : ℕ => (⟨a, a, pw p n⟩ : Σ a b : V, Path a b)) := by
      intro n m h
      have h2 := congrArg (fun x : (Σ a b : V, Path a b) => x.2.2.length) h
      simp only [pw_length] at h2
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) h2
    have := Finite.of_injective _ hinj
    exact not_finite ℕ
  · intro hcyc
    have : IsTrans V (R V) := ⟨by
      intro a b c h1 h2
      obtain ⟨p, hp⟩ := h1
      obtain ⟨q, hq⟩ := h2
      exact ⟨p.comp q, by rw [Path.length_comp]; omega⟩⟩
    have : Std.Irrefl (R V) := ⟨by
      intro a h
      obtain ⟨p, hp⟩ := h
      have := hcyc a p
      omega⟩
    have wf : WellFounded (R V) := Finite.wellFounded_of_trans_of_irrefl (R V)
    have key : ∀ b : V, Finite (Σ a : V, Path a b) := by
      intro b
      refine wf.induction (C := fun b => Finite (Σ a : V, Path a b)) b ?_
      intro b ih
      have : ∀ c : {c : V // Nonempty (c ⟶ b)}, Finite (Σ a : V, Path a c.1) := fun c =>
        ih c.1 (c.2.elim fun e => ⟨Path.nil.cons e, Nat.succ_pos _⟩)
      let g : Option (Σ c : {c : V // Nonempty (c ⟶ b)}, (Σ a : V, Path a c.1) × (c.1 ⟶ b)) →
          Σ a : V, Path a b :=
        fun o => match o with
          | none => ⟨b, Path.nil⟩
          | some ⟨c, x, e⟩ => ⟨x.1, x.2.cons e⟩
      apply Finite.of_surjective g
      rintro ⟨a, p⟩
      cases p with
      | nil => exact ⟨none, rfl⟩
      | cons p e => exact ⟨some ⟨⟨_, ⟨e⟩⟩, ⟨a, p⟩, e⟩, rfl⟩
    have := key
    exact Finite.of_surjective
      (fun x : (Σ b a : V, Path a b) => (⟨x.2.1, x.1, x.2.2⟩ : Σ a b : V, Path a b))
      (fun ⟨a, b, p⟩ => ⟨⟨b, a, p⟩, rfl⟩)

theorem ss (p : Prop) : Subsingleton (PLift p) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

theorem np {p : Prop} : Nonempty (PLift p) ↔ p := ⟨fun ⟨⟨h⟩⟩ => h, fun h => ⟨⟨h⟩⟩⟩

theorem ordered_lt {a b : Fin 4} (p : @Path _ orderedSquare a b) :
    a ≤ b ∧ (0 < @Path.length _ orderedSquare a b p → a < b) := by
  induction p with
  | nil => exact ⟨le_rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | @cons b c p e ih =>
    have he : b < c := (PLift.down e).1
    exact ⟨(lt_of_le_of_lt ih.1 he).le, fun _ => lt_of_le_of_lt ih.1 he⟩

end OMA.P_mo_435707

theorem OMA.solution : type_of% @OMA.S_mo_435707.main := by
  refine ⟨fun V _ _ _ => OMA.P_mo_435707.part1 V, ?_, ?_, ?_⟩
  · intro x y
    show (Nonempty (PLift (x + 1 = y)) ∨ Nonempty (PLift (y + 1 = x))) ↔
      (Nonempty (PLift (x < y ∧ (x + 1 = y ∨ y + 1 = x))) ∨
        Nonempty (PLift (y < x ∧ (y + 1 = x ∨ x + 1 = y))))
    simp only [OMA.P_mo_435707.np]
    revert x y
    decide
  · intro h
    have h1 := (@OMA.P_mo_435707.part1 (Fin 4) _ cyclicSquare
      (fun a b => OMA.P_mo_435707.ss _)).1 h
    have h2 := h1 0 (@Quiver.Path.cons _ cyclicSquare 0 3 0
      (@Quiver.Path.cons _ cyclicSquare 0 2 3
        (@Quiver.Path.cons _ cyclicSquare 0 1 2
          (@Quiver.Path.cons _ cyclicSquare 0 0 1 (@Quiver.Path.nil _ cyclicSquare 0)
            (PLift.up (by decide))) (PLift.up (by decide))) (PLift.up (by decide)))
      (PLift.up (by decide)))
    exact Nat.succ_ne_zero _ h2
  · refine (@OMA.P_mo_435707.part1 (Fin 4) _ orderedSquare
      (fun a b => OMA.P_mo_435707.ss _)).2 ?_
    intro a p
    by_contra hp
    exact lt_irrefl a ((OMA.P_mo_435707.ordered_lt p).2 (Nat.pos_of_ne_zero hp))
