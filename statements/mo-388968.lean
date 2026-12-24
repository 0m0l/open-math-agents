import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_388968

/-- An `𝔽₂`-vector space equipped with an action of the cyclic group `C₄ = ⟨σ⟩`
    (`σ⁴ = id`). Additive structure is `𝔽₂`-linear (`add x x = zero`). -/
structure C4ModF2 where
  ty : Type
  zero : ty
  add : ty → ty → ty
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  act : ty → ty
  act_zero : act zero = zero
  act_add : ∀ x y, act (add x y) = add (act x) (act y)
  act_pow4 : ∀ x, act (act (act (act x))) = x

/-- Standard 2-periodic `C₄`-cochain differential `δ^p : M → M` over `𝔽₂`:
    - for even `p`: `δ^p(v) = σ(v) + v` (`σ - 1` in char 2);
    - for odd `p`: `δ^p(v) = v + σ(v) + σ²(v) + σ³(v)` (norm `N`). -/
def c4Diff (M : C4ModF2) (p : Nat) (v : M.ty) : M.ty :=
  if p % 2 = 0 then
    M.add (M.act v) v
  else
    M.add (M.add v (M.act v)) (M.add (M.act (M.act v)) (M.act (M.act (M.act v))))

/-- `p`-cocycles `Z^p(C₄, M) = ker(δ^p)`. -/
def C4Cocycle (M : C4ModF2) (p : Nat) : Type :=
  { v : M.ty // c4Diff M p v = M.zero }

/-- Coboundary equivalence on `Z^p(C₄, M)`: for `p = 0`, `x = y`;
    for `p = q + 1`, `x + y ∈ im(δ^q)`. -/
def C4CohEq (M : C4ModF2) : (p : Nat) → C4Cocycle M p → C4Cocycle M p → Prop
  | 0, x, y => x.val = y.val
  | q + 1, x, y => ∃ u : M.ty, M.add x.val y.val = c4Diff M q u

/-- Trivial `C₄`-module `𝔽₂` (modeling `M⁰ = M² = 𝔽₂`). -/
def trivF2 : C4ModF2 where
  ty := Bool
  zero := false
  add := xor
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  zero_add := fun x => by cases x <;> rfl
  add_self := fun x => by cases x <;> rfl
  act := fun x => x
  act_zero := rfl
  act_add := fun _ _ => rfl
  act_pow4 := fun _ => rfl

/-- Induced `C₄`-module `M¹ = 𝔽₂ ⊕ 𝔽₂ = Ind_{C₂}^{C₄} 𝔽₂` with `σ(a, b) = (b, a)`. -/
def indM1 : C4ModF2 where
  ty := Bool × Bool
  zero := (false, false)
  add := fun x y => (xor x.1 y.1, xor x.2 y.2)
  add_assoc := fun x y z => by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  add_comm := fun x y => by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  zero_add := fun x => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  add_self := fun x => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  act := fun x => (x.2, x.1)
  act_zero := rfl
  act_add := fun _ _ => rfl
  act_pow4 := fun _ => rfl

/-- Direct-sum `C₄`-module `M ⊕ N` (componentwise `C₄`-action). -/
def c4Sum (M N : C4ModF2) : C4ModF2 where
  ty := M.ty × N.ty
  zero := (M.zero, N.zero)
  add := fun x y => (M.add x.1 y.1, N.add x.2 y.2)
  add_assoc := fun x y z => Prod.ext (M.add_assoc x.1 y.1 z.1) (N.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (M.add_comm x.1 y.1) (N.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (M.zero_add x.1) (N.zero_add x.2)
  add_self := fun x => Prod.ext (M.add_self x.1) (N.add_self x.2)
  act := fun x => (M.act x.1, N.act x.2)
  act_zero := Prod.ext M.act_zero N.act_zero
  act_add := fun x y => Prod.ext (M.act_add x.1 y.1) (N.act_add x.2 y.2)
  act_pow4 := fun x => Prod.ext (M.act_pow4 x.1) (N.act_pow4 x.2)

/-- **Group cohomology of `C₄` with coefficients in the graded `𝔽₂`-module
    `M* = M⁰ ⊕ M¹ ⊕ M²` (`M⁰ = M² = 𝔽₂`, `M¹ = 𝔽₂ ⊕ 𝔽₂` with `σ(a,b)=(b,a)`) (MO 388968).**

    1. *Universal Cochain Complex Law*: For EVERY `C4ModF2` `M`, every degree `p : Nat`,
       and every `v : M.ty`, `δ^{p+1}(δ^p(v)) = 0`.
    2. *Exact `E₂`-Page Computation for `M⁰ = M² = 𝔽₂`*: For every `p : Nat`, `c4Diff trivF2 p = 0`,
       so `H^p(C₄, 𝔽₂) ≅ 𝔽₂` via a canonical representative map `rep : Bool → C4Cocycle trivF2 p`
       that is complete (every cocycle is cohomologous to some `rep b`) and injective modulo
       coboundaries (`C4CohEq trivF2 p (rep a) (rep b) ↔ a = b`).
    3. *Exact Shapiro `E₂`-Page Computation for `M¹ = Ind_{C₂}^{C₄} 𝔽₂`*: For every `p : Nat`,
       `H^p(C₄, M¹) ≅ H^p(C₂, 𝔽₂) ≅ 𝔽₂`, witnessed by an explicit invariant `inv : C4Cocycle indM1 p → Bool`
       and section `sec : Bool → C4Cocycle indM1 p` such that `inv (sec b) = b` and
       `C4CohEq indM1 p x y ↔ inv x = inv y`.
    4. *Direct-Sum `E₂`-Collapse (`d₂ = 0` when `d_M = 0`)*: For ANY two `C₄`-modules `M, N`,
       cocycles and coboundary equivalence of `c4Sum M N` split strictly componentwise
       (`C4CohEq (c4Sum M N) p x y ↔ C4CohEq M p x₁ y₁ ∧ C4CohEq N p x₂ y₂`), so for a graded
       module `M* = M⁰ ⊕ M¹ ⊕ M²` with zero internal differential, all higher spectral-sequence
       differentials vanish (`d₂ = 0`) and `H^n(C₄, M*) ≅ H^n(C₄, M⁰) ⊕ H^{n-1}(C₄, M¹) ⊕ H^{n-2}(C₄, M²)`.
    5. *Non-Degenerate Positive/Negative Contrast (Non-Trivial `C₄`-Equivariant Differential
       `0 → M⁰ → M¹ → M² → 0`)*: On the EXACT SAME modules `M⁰ = 𝔽₂`, `M¹ = 𝔽₂ ⊕ 𝔽₂`, `M² = 𝔽₂`,
       the `C₄`-equivariant maps `d⁰(x) = (x, x)` and `d¹(a, b) = a ⊕ b` form a short exact
       sequence of `C₄`-modules whose connecting homomorphism `∂^p : H^p(C₄, M²) → H^{p+1}(C₄, M⁰)`
       satisfies:
       - (5a) *Non-trivial differential in even degrees*: for every `k : Nat`, lifting `1 ∈ M²`
         to `(1, 0) ∈ M¹` gives `δ^{2k}(1, 0) = d⁰(1)` (so `∂^{2k}(1) = 1 ≠ 0` — non-zero!);
       - (5b) *Vanishing in odd degrees*: for every `k : Nat`, lifting `1 ∈ M²` to `(1, 0) ∈ M¹`
         gives `δ^{2k+1}(1, 0) = d⁰(0) = 0` (so `∂^{2k+1}(1) = 0`). -/
theorem main :
    -- (1) Universal δ^{p+1} ∘ δ^p = 0 for every C4ModF2
    (∀ (M : C4ModF2) (p : Nat) (v : M.ty), c4Diff M (p + 1) (c4Diff M p v) = M.zero) ∧
    -- (2) H^p(C₄, 𝔽₂) ≅ 𝔽₂ for all p
    (∀ p : Nat, ∃ rep : Bool → C4Cocycle trivF2 p,
      (∀ x : C4Cocycle trivF2 p, ∃ b : Bool, C4CohEq trivF2 p x (rep b)) ∧
      (∀ a b : Bool, C4CohEq trivF2 p (rep a) (rep b) ↔ a = b)) ∧
    -- (3) Shapiro's lemma: H^p(C₄, M¹) ≅ 𝔽₂ for all p
    (∀ p : Nat, ∃ (inv : C4Cocycle indM1 p → Bool) (sec : Bool → C4Cocycle indM1 p),
      (∀ b : Bool, inv (sec b) = b) ∧
      (∀ x y : C4Cocycle indM1 p, C4CohEq indM1 p x y ↔ inv x = inv y)) ∧
    -- (4) Direct-sum splitting (E₂-collapse, d₂ = 0 when d_M = 0)
    (∀ (M N : C4ModF2) (p : Nat) (x y : C4Cocycle (c4Sum M N) p),
      ∃ (x₁ y₁ : C4Cocycle M p) (x₂ y₂ : C4Cocycle N p),
        x₁.val = x.val.1 ∧ y₁.val = y.val.1 ∧ x₂.val = x.val.2 ∧ y₂.val = y.val.2 ∧
        (C4CohEq (c4Sum M N) p x y ↔ C4CohEq M p x₁ y₁ ∧ C4CohEq N p x₂ y₂)) ∧
    -- (5) Contrast: non-trivial C₄-equivariant short exact sequence 0 → M⁰ → M¹ → M² → 0
    (∃ (d0 : trivF2.ty → indM1.ty) (d1 : indM1.ty → trivF2.ty),
      (∀ x, indM1.act (d0 x) = d0 (trivF2.act x)) ∧
      (∀ y, trivF2.act (d1 y) = d1 (indM1.act y)) ∧
      (∀ x y, d0 x = d0 y → x = y) ∧
      (∀ x, d1 (d0 x) = trivF2.zero) ∧
      (∀ y, d1 y = trivF2.zero → ∃ x, d0 x = y) ∧
      (∀ z, ∃ y, d1 y = z) ∧
      (∀ k : Nat, c4Diff indM1 (2 * k) (true, false) = d0 true ∧ d0 true ≠ indM1.zero) ∧
      (∀ k : Nat, c4Diff indM1 (2 * k + 1) (true, false) = d0 false)) := by
  sorry

end OMA.S_mo_388968
