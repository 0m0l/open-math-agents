import OMAStatements.S_mo_511095

namespace OMA.D511095

open FirstOrder FirstOrder.Language

/-- One binary relation symbol. -/
inductive Rel : ℕ → Type
  | e : Rel 2

/-- The language: no function symbols, one binary relation. -/
abbrev Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- Interpretation on `Bool`: `E(a, b)` iff `a ≠ b`. -/
def relB : ∀ {n : ℕ}, Rel n → (Fin n → Bool) → Prop
  | _, .e, xs => xs 0 ≠ xs 1

instance strB : Lang.Structure Bool where
  funMap f _ := Empty.elim f
  RelMap r xs := relB r xs

/-- Finitely supported sequences together with the constant `true` sequence. -/
def Yset : Set (ℕ → Bool) := {y | {i | y i = true}.Finite ∨ y = fun _ => true}

def Ysub : Lang.Substructure (ℕ → Bool) where
  carrier := Yset
  fun_mem f := Empty.elim f

theorem dense : ∀ (F : Finset ℕ) (g : ℕ → Bool), ∃ y ∈ Ysub, ∀ i ∈ F, y i = g i := by
  intro F g
  refine ⟨fun i => decide (i ∈ F) && g i, ?_, ?_⟩
  · left
    refine (F.finite_toSet).subset ?_
    intro i hi
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1
  · intro i hi
    simp [hi]

/-- `φ(x) := ∃ z, E(x, z)`. -/
def φ : Lang.Formula Unit :=
  BoundedFormula.ex (Relations.boundedFormula₂ (Rel.e : Lang.Relations 2)
    (Term.var (Sum.inl ())) (Term.var (Sum.inr 0)))

theorem realize_φ (y : Ysub) :
    φ.Realize (fun _ => y) ↔ ∃ a : Ysub, ∀ k, (y : ℕ → Bool) k ≠ (a : ℕ → Bool) k := by
  unfold φ
  rw [Formula.Realize, BoundedFormula.realize_ex]
  apply exists_congr
  intro a
  rw [BoundedFormula.realize_rel₂]
  exact Iff.rfl

def y0 : Ysub := ⟨fun _ => false, Or.inl (by simp)⟩

def y1 : Ysub := ⟨fun i => decide (i = 0), Or.inl (by
  refine (Set.finite_singleton 0).subset ?_
  intro i hi
  simpa using hi)⟩

theorem φ_y0 : φ.Realize (fun _ => y0) := by
  rw [realize_φ]
  exact ⟨⟨fun _ => true, Or.inr rfl⟩, fun _ => Bool.false_ne_true⟩

theorem not_φ_y1 : ¬ φ.Realize (fun _ => y1) := by
  rw [realize_φ]
  rintro ⟨⟨a, ha⟩, hk⟩
  have hpos : ∀ k, k ≠ 0 → a k = true := by
    intro k hk0
    have := hk k
    simp only [y1, hk0, decide_false] at this
    simpa using this.symm
  rcases ha with ha | ha
  · obtain ⟨M, hM⟩ := ha.bddAbove
    have : M + 1 ∈ {i | a i = true} := hpos (M + 1) (Nat.succ_ne_zero M)
    have := hM this
    omega
  · have := hk 0
    simp [y1, ha] at this

theorem xor_ne_iff : ∀ a b c : Bool, (xor a c ≠ xor b c) ↔ a ≠ b := by decide

theorem xor_xor_self : ∀ a c : Bool, xor (xor a c) c = a := by decide

/-- Translation by `w` is an automorphism of `Fin n → Bool`. -/
def xorEquiv (n : ℕ) (w : Fin n → Bool) : (Fin n → Bool) ≃[Lang] (Fin n → Bool) where
  toFun u := fun j => xor (u j) (w j)
  invFun u := fun j => xor (u j) (w j)
  left_inv u := funext fun j => xor_xor_self (u j) (w j)
  right_inv u := funext fun j => xor_xor_self (u j) (w j)
  map_fun' f _ := Empty.elim f
  map_rel' r x := by
    cases r
    exact forall_congr' fun k => xor_ne_iff (x 0 k) (x 1 k) (w k)

theorem xorEquiv_apply (n : ℕ) (w u : Fin n → Bool) :
    xorEquiv n w u = fun j => xor (u j) (w j) := rfl

theorem key (n : ℕ) (u : Fin n → Bool) (ψ : Lang.Formula Unit)
    (hψ : ψ.Realize (M := Fin n → Bool) (fun _ => fun _ => false)) :
    ψ.Realize (M := Fin n → Bool) (fun _ => u) := by
  have hcomp : (fun _ : Unit => u) = (xorEquiv n u) ∘ (fun _ : Unit => fun _ : Fin n => false) := by
    funext _ j
    simp [xorEquiv_apply]
  rw [hcomp]
  exact (StrongHomClass.realize_formula (xorEquiv n u) ψ).2 hψ

end OMA.D511095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro h
  obtain ⟨φ', n, hφ'⟩ :=
    h OMA.D511095.Lang Bool ℕ OMA.D511095.Ysub OMA.D511095.dense OMA.D511095.φ
  obtain ⟨i0, h0⟩ := hφ' OMA.D511095.y0
  obtain ⟨i1, h1⟩ := hφ' OMA.D511095.y1
  have A := h0.1 OMA.D511095.φ_y0
  have B := mt h1.2 OMA.D511095.not_φ_y1
  exact B (OMA.D511095.key n _ φ' A)
