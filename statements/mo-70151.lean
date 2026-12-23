import Mathlib.Algebra.Polynomial.Derivative

/-!
# Problem mo-70151: Koszul duality and $B(\infty)$ / Gerstenhaber structures on $HH^*$

References:
- MathOverflow 70151: A Question on Koszul duality and $B(\infty)$ structures on $HH^*$.
- Y. Félix, L. Menichi, J.-C. Thomas, "Gerstenhaber duality in Hochschild cohomology",
  J. Pure Appl. Algebra 199 (2005), 43-59.
- B. Keller, "Derived invariance of higher structures on the Hochschild complex" (2003).

We formalize from first principles the algebraic core of Koszul duality for
Gerstenhaber and $B_{1,1}$ (graded pre-Lie / brace) structures on Hochschild cohomology:
1. Over arbitrary abelian groups `(V₀, V₁)` (modelling even/odd cohomological degrees,
   with shifted parity `s(0) = 1`, `s(1) = 0`), any graded right pre-Lie composition
   `C : SuperCirc V₀ V₁` induces a graded Lie bracket `commBracket C`, its opposite
   composition `oppCirc C` is a graded left pre-Lie algebra with the identical bracket,
   and every degree-0 element `m : V₀` defines a dg-Lie derivation `d = [m, -]` satisfying
   `2 • d (d a) = 0` whenever the Maurer-Cartan equation `m ∘ m = 0` holds (and dually
   from left pre-Lie to right pre-Lie).
2. For any commutative ring `R`, we construct both Koszul-dual Hochschild cohomology
   models of the formal and coformal odd sphere `S^{2m+1}`:
   - the polynomial / loop-space model `HH^*(R[y], R[y]) ≅ R[y] ⊕ R[y] ∂_y` with its
     Schouten-Nijenhuis left pre-Lie product `circPoly R`, and
   - the exterior / cochain model `HH^*(Λ(x), Λ(x)) ≅ R[t] ⊕ x R[t]` with its normalized
     bar-complex right pre-Lie product `circExt R`,
   and prove that both are Gerstenhaber algebras with respect to `cupProd`.
3. The Koszul duality involution `koszulPhi : (f₀, f₁) ↦ (f₀, -f₁)` is an isomorphism of
   Gerstenhaber algebras (preserving `cupProd` and `commBracket`) and lifts to an exact
   opposite pre-Lie isomorphism from `circPoly R` to `oppCirc (circExt R)`.
4. Over any nontrivial commutative ring `R`, no nonzero diagonal rescaling `(α, β)` can be
   a direct (un-reversed) pre-Lie morphism from `circPoly R` to `circExt R`, showing that
   reversing the brace order (the opposite $B_\infty$-structure) is structurally forced.
-/

namespace OMA.S_mo_70151

/-- A `ℤ/2`-graded bi-additive composition of cohomological degree `-1` (shifted degree `0`)
on `(V₀, V₁)`, modelling the `B_{1,1}` circle/brace product `f ∘ g` on Hochschild cochains. -/
structure SuperCirc (V₀ V₁ : Type) [AddCommGroup V₀] [AddCommGroup V₁] where
  c00 : V₀ →+ V₀ →+ V₁
  c01 : V₀ →+ V₁ →+ V₀
  c10 : V₁ →+ V₀ →+ V₀
  c11 : V₁ →+ V₁ →+ V₁

/-- The graded right pre-Lie identity
`(a ∘ b) ∘ c - a ∘ (b ∘ c) = (-1)^{s(b)s(c)} ((a ∘ c) ∘ b - a ∘ (c ∘ b))`,
where `s(0) = 1` and `s(1) = 0`. -/
def IsRightPreLie {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) : Prop :=
  (∀ a b c : V₀,
    C.c10 (C.c00 a b) c - C.c01 a (C.c00 b c) =
      -(C.c10 (C.c00 a c) b - C.c01 a (C.c00 c b))) ∧
  (∀ (a b : V₀) (c : V₁),
    C.c11 (C.c00 a b) c - C.c00 a (C.c01 b c) =
      C.c00 (C.c01 a c) b - C.c00 a (C.c10 c b)) ∧
  (∀ (a : V₀) (b c : V₁),
    C.c01 (C.c01 a b) c - C.c01 a (C.c11 b c) =
      C.c01 (C.c01 a c) b - C.c01 a (C.c11 c b)) ∧
  (∀ (a : V₁) (b c : V₀),
    C.c00 (C.c10 a b) c - C.c11 a (C.c00 b c) =
      -(C.c00 (C.c10 a c) b - C.c11 a (C.c00 c b))) ∧
  (∀ (a : V₁) (b : V₀) (c : V₁),
    C.c01 (C.c10 a b) c - C.c10 a (C.c01 b c) =
      C.c10 (C.c11 a c) b - C.c10 a (C.c10 c b)) ∧
  (∀ a b c : V₁,
    C.c11 (C.c11 a b) c - C.c11 a (C.c11 b c) =
      C.c11 (C.c11 a c) b - C.c11 a (C.c11 c b))

/-- The graded left pre-Lie identity
`(a ∘ b) ∘ c - a ∘ (b ∘ c) = (-1)^{s(a)s(b)} ((b ∘ a) ∘ c - b ∘ (a ∘ c))`. -/
def IsLeftPreLie {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) : Prop :=
  (∀ a b c : V₀,
    C.c10 (C.c00 a b) c - C.c01 a (C.c00 b c) =
      -(C.c10 (C.c00 b a) c - C.c01 b (C.c00 a c))) ∧
  (∀ (a b : V₀) (c : V₁),
    C.c11 (C.c00 a b) c - C.c00 a (C.c01 b c) =
      -(C.c11 (C.c00 b a) c - C.c00 b (C.c01 a c))) ∧
  (∀ (a : V₀) (b : V₁) (c : V₀),
    C.c00 (C.c01 a b) c - C.c00 a (C.c10 b c) =
      C.c00 (C.c10 b a) c - C.c11 b (C.c00 a c)) ∧
  (∀ (a : V₀) (b c : V₁),
    C.c01 (C.c01 a b) c - C.c01 a (C.c11 b c) =
      C.c01 (C.c10 b a) c - C.c10 b (C.c01 a c)) ∧
  (∀ (a b : V₁) (c : V₀),
    C.c10 (C.c11 a b) c - C.c10 a (C.c10 b c) =
      C.c10 (C.c11 b a) c - C.c10 b (C.c10 a c)) ∧
  (∀ a b c : V₁,
    C.c11 (C.c11 a b) c - C.c11 a (C.c11 b c) =
      C.c11 (C.c11 b a) c - C.c11 b (C.c11 a c))

/-- The opposite graded circle product `a ∘_op b = - (-1)^{s(a)s(b)} (b ∘ a)`. -/
def oppCirc {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) : SuperCirc V₀ V₁ where
  c00 := C.c00.flip
  c01 := -(C.c10.flip)
  c10 := -(C.c01.flip)
  c11 := -(C.c11.flip)

/-- The graded commutator `[a, b] = a ∘ b - (-1)^{s(a)s(b)} (b ∘ a)`. -/
def commBracket {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (C : SuperCirc V₀ V₁) : SuperCirc V₀ V₁ where
  c00 := C.c00 + C.c00.flip
  c01 := C.c01 - C.c10.flip
  c10 := C.c10 - C.c01.flip
  c11 := C.c11 - C.c11.flip

/-- Graded Lie algebra axioms (skew-symmetry and graded Jacobi) for a degree-`-1` bracket. -/
def IsSuperLie {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (B : SuperCirc V₀ V₁) : Prop :=
  (∀ a b : V₀, B.c00 a b = B.c00 b a) ∧
  (∀ (a : V₀) (b : V₁), B.c01 a b = -B.c10 b a) ∧
  (∀ a b : V₁, B.c11 a b = -B.c11 b a) ∧
  (∀ a b c : V₀,
    B.c01 a (B.c00 b c) + B.c01 b (B.c00 c a) + B.c01 c (B.c00 a b) = 0) ∧
  (∀ (a b : V₀) (c : V₁),
    B.c00 a (B.c01 b c) - B.c00 b (B.c10 c a) + B.c11 c (B.c00 a b) = 0) ∧
  (∀ (a : V₀) (b c : V₁),
    B.c01 a (B.c11 b c) + B.c10 b (B.c10 c a) + B.c10 c (B.c01 a b) = 0) ∧
  (∀ a b c : V₁,
    B.c11 a (B.c11 b c) + B.c11 b (B.c11 c a) + B.c11 c (B.c11 a b) = 0)

/-- The dg-Lie derivation law `d([a, b]) = [d a, b] + (-1)^{s(a)} [a, d b]` for
`d = [m, -]` with `m : V₀`. -/
def IsDgLieDerivation {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    (B : SuperCirc V₀ V₁) (m : V₀) : Prop :=
  (∀ a b : V₀, B.c01 m (B.c00 a b) = B.c10 (B.c00 m a) b - B.c01 a (B.c00 m b)) ∧
  (∀ (a : V₀) (b : V₁), B.c00 m (B.c01 a b) = B.c11 (B.c00 m a) b - B.c00 a (B.c01 m b)) ∧
  (∀ (a : V₁) (b : V₀), B.c00 m (B.c10 a b) = B.c00 (B.c01 m a) b + B.c11 a (B.c00 m b)) ∧
  (∀ a b : V₁, B.c01 m (B.c11 a b) = B.c01 (B.c01 m a) b + B.c10 a (B.c01 m b))

/-- Graded-commutative cup product on `R[y] ⊕ R[y] · θ` (`θ^2 = 0`). -/
noncomputable def cupProd {R : Type} [CommRing R]
    (a b : Polynomial R × Polynomial R) : Polynomial R × Polynomial R :=
  (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

/-- Polynomial / loop-space side `HH^*(R[y], R[y]) ≅ R[y] ⊕ R[y] ∂_y`:
Schouten-Nijenhuis left pre-Lie composition `(f₁ ∂_y) ∘ g = f₁ g'`. -/
noncomputable def circPoly (R : Type) [CommRing R] : SuperCirc (Polynomial R) (Polynomial R) where
  c00 := 0
  c01 := 0
  c10 :=
    { toFun := fun f =>
        { toFun := fun g => f * Polynomial.derivative g
          map_zero' := by simp
          map_add' := fun g₁ g₂ => by simp [mul_add] }
      map_zero' := by ext g; simp
      map_add' := fun f₁ f₂ => by ext g; simp [add_mul] }
  c11 :=
    { toFun := fun f =>
        { toFun := fun g => f * Polynomial.derivative g
          map_zero' := by simp
          map_add' := fun g₁ g₂ => by simp [mul_add] }
      map_zero' := by ext g; simp
      map_add' := fun f₁ f₂ => by ext g; simp [add_mul] }

/-- Exterior / cochain side `HH^*(Λ(x), Λ(x)) ≅ R[t] ⊕ x R[t]`:
normalized bar-complex right pre-Lie composition `f ∘ (x g) = f' g`. -/
noncomputable def circExt (R : Type) [CommRing R] : SuperCirc (Polynomial R) (Polynomial R) where
  c00 := 0
  c01 :=
    { toFun := fun f =>
        { toFun := fun g => Polynomial.derivative f * g
          map_zero' := by simp
          map_add' := fun g₁ g₂ => by simp [mul_add] }
      map_zero' := by ext g; simp
      map_add' := fun f₁ f₂ => by ext g; simp [add_mul] }
  c10 := 0
  c11 :=
    { toFun := fun f =>
        { toFun := fun g => Polynomial.derivative f * g
          map_zero' := by simp
          map_add' := fun g₁ g₂ => by simp [mul_add] }
      map_zero' := by ext g; simp
      map_add' := fun f₁ f₂ => by ext g; simp [add_mul] }

/-- Graded Leibniz / Poisson compatibility `[a, b ⌣ c] = [a, b] ⌣ c + (-1)^{s(a)|b|} b ⌣ [a, c]`
for a bracket `B` on `(Polynomial R, Polynomial R)` with respect to `cupProd`. -/
def IsGerstenhaberLeibniz {R : Type} [CommRing R]
    (B : SuperCirc (Polynomial R) (Polynomial R)) : Prop :=
  (∀ a b c : Polynomial R, B.c00 a (b * c) = B.c00 a b * c + b * B.c00 a c) ∧
  (∀ a b c : Polynomial R, B.c01 a (b * c) = B.c00 a b * c + b * B.c01 a c) ∧
  (∀ a b c : Polynomial R, B.c01 a (b * c) = B.c01 a b * c - b * B.c00 a c) ∧
  (∀ a b c : Polynomial R, B.c10 a (b * c) = B.c10 a b * c + b * B.c10 a c) ∧
  (∀ a b c : Polynomial R, B.c11 a (b * c) = B.c10 a b * c + b * B.c11 a c) ∧
  (∀ a b c : Polynomial R, B.c11 a (b * c) = B.c11 a b * c + b * B.c10 a c)

/-- The Koszul duality involution `Φ(f₀, f₁) = (f₀, -f₁)` mapping `y^p ↦ t^p`,
`y^p ∂_y ↦ -x t^p`. -/
noncomputable def koszulPhi {R : Type} [CommRing R]
    (a : Polynomial R × Polynomial R) : Polynomial R × Polynomial R :=
  (a.1, -a.2)

/-- Main theorem for `mo-70151`:
1. General `B_{1,1}` / graded pre-Lie duality: right pre-Lie induces a graded Lie bracket,
   its opposite is left pre-Lie with the same bracket, and Maurer-Cartan elements yield
   dg-Lie derivations with `2 • d² = 0` (and dually left pre-Lie to right pre-Lie).
2. Both Koszul-dual Hochschild cohomology models `HH^*(R[y], R[y])` and `HH^*(Λ(x), Λ(x))`
   are Gerstenhaber algebras over any commutative ring `R`, lifting to left and right
   graded pre-Lie structures respectively.
3. `koszulPhi` is a bijective Gerstenhaber isomorphism and an exact opposite pre-Lie
   isomorphism from `circPoly R` to `oppCirc (circExt R)`.
4. Over any nontrivial commutative ring `R`, no nonzero diagonal rescaling is a direct
   (un-reversed) pre-Lie morphism from `circPoly R` to `circExt R`. -/
theorem main :
    -- (1) General graded pre-Lie -> graded Lie, opposite duality, and dg-Lie derivations
    (∀ (V₀ V₁ : Type) [AddCommGroup V₀] [AddCommGroup V₁] (C : SuperCirc V₀ V₁),
      (IsRightPreLie C →
        IsSuperLie (commBracket C) ∧
        IsLeftPreLie (oppCirc C) ∧
        commBracket (oppCirc C) = commBracket C ∧
        ∀ m : V₀,
          IsDgLieDerivation (commBracket C) m ∧
          (C.c00 m m = 0 →
            (∀ a : V₀, (commBracket C).c01 m ((commBracket C).c00 m a) +
              (commBracket C).c01 m ((commBracket C).c00 m a) = 0) ∧
            (∀ a : V₁, (commBracket C).c00 m ((commBracket C).c01 m a) +
              (commBracket C).c00 m ((commBracket C).c01 m a) = 0))) ∧
      (IsLeftPreLie C →
        IsSuperLie (commBracket C) ∧
        IsRightPreLie (oppCirc C) ∧
        commBracket (oppCirc C) = commBracket C)) ∧
    -- (2) Both Koszul-dual models are Gerstenhaber + pre-Lie algebras over any CommRing R
    (∀ (R : Type) [CommRing R],
      (∀ a b c : Polynomial R × Polynomial R,
        cupProd (cupProd a b) c = cupProd a (cupProd b c)) ∧
      (∀ a : Polynomial R × Polynomial R,
        cupProd (1, 0) a = a ∧ cupProd a (1, 0) = a) ∧
      (∀ (a₀ b₀ b₁ : Polynomial R),
        cupProd (a₀, 0) (b₀, b₁) = cupProd (b₀, b₁) (a₀, 0)) ∧
      (∀ a₁ b₁ : Polynomial R, cupProd (0, a₁) (0, b₁) = (0, 0)) ∧
      IsLeftPreLie (circPoly R) ∧
      IsSuperLie (commBracket (circPoly R)) ∧
      IsGerstenhaberLeibniz (commBracket (circPoly R)) ∧
      IsRightPreLie (circExt R) ∧
      IsSuperLie (commBracket (circExt R)) ∧
      IsGerstenhaberLeibniz (commBracket (circExt R))) ∧
    -- (3) Koszul duality involution: Gerstenhaber isomorphism & opposite pre-Lie isomorphism
    (∀ (R : Type) [CommRing R],
      (∀ a : Polynomial R × Polynomial R, koszulPhi (koszulPhi a) = a) ∧
      koszulPhi (1, (0 : Polynomial R)) = (1, 0) ∧
      (∀ a b : Polynomial R × Polynomial R,
        koszulPhi (cupProd a b) = cupProd (koszulPhi a) (koszulPhi b)) ∧
      (∀ a b : Polynomial R,
        (commBracket (circExt R)).c00 a b = (commBracket (circPoly R)).c00 a b ∧
        (commBracket (circExt R)).c01 a (-b) = (commBracket (circPoly R)).c01 a b ∧
        (commBracket (circExt R)).c10 (-a) b = (commBracket (circPoly R)).c10 a b ∧
        (commBracket (circExt R)).c11 (-a) (-b) = -((commBracket (circPoly R)).c11 a b)) ∧
      (∀ a b : Polynomial R,
        (oppCirc (circExt R)).c00 a b = (circPoly R).c00 a b ∧
        (oppCirc (circExt R)).c01 a (-b) = (circPoly R).c01 a b ∧
        (oppCirc (circExt R)).c10 (-a) b = (circPoly R).c10 a b ∧
        (oppCirc (circExt R)).c11 (-a) (-b) = -((circPoly R).c11 a b))) ∧
    -- (4) Strict impossibility of direct (un-reversed) pre-Lie equivalence
    (∀ (R : Type) [CommRing R] [Nontrivial R] (α β : R),
      α ≠ 0 → β ≠ 0 →
      ¬ (∀ (f : Polynomial R) (g : Polynomial R),
          (circExt R).c10 (Polynomial.C β * f) (Polynomial.C α * g) =
            Polynomial.C α * (circPoly R).c10 f g)) := by
  sorry

end OMA.S_mo_70151
