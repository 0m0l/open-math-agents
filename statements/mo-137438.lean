import Mathlib.Init

namespace OMA.S_mo_137438

/-!
# Coarse Moduli Spaces of Quotient Stacks (mo-137438)

We formalize four core structural theorems governing coarse moduli spaces of separated
Deligne-Mumford quotient stacks `[V/G]` and their quasiprojectivity via GIT linearizations:

1. **Universal Coarse Moduli Space (Keel-Mori Categorical Quotient) & Inertia Stabilizers**:
   For any group action `A : GroupAction G V`, the orbit relation `orbitRel A` is an
   equivalence relation, stabilizers `stab A x` form subgroups that are conjugate along
   `G`-orbits, and `CoarseModuli A := Quotient (orbitSetoid A)` satisfies the universal
   property of a categorical quotient (bijection on `G`-orbits, unique factorization of
   every `G`-invariant morphism, and uniqueness up to unique bijection).
2. **`G`-Linearizations, 1-Cocycles, and Character Obstructions**:
   Over an abelian unit group `U` (modeling `𝒪*(V)` or `k*`), a `G`-linearization is a
   1-cocycle `λ : G → V → U`. Twisting by a character `χ : G → U` preserves linearizations;
   the ratio of two linearizations is a 1-cocycle, and is a character of `G` whenever it is
   constant on `V` (`H⁰(V, 𝒪*_V) = k*`); and a section `s : V → U` is `λ`-invariant iff
   `λ` is the coboundary of `s`.
3. **GIT Invariant Separation Criterion for Moduli Embeddings**:
   A family `F : I → V → Z` of `G`-invariant morphisms factors through `CoarseModuli A`
   and separates `G`-orbits if and only if the induced moduli morphism
   `CoarseModuli A → (I → Z)` is injective.
4. **Explicit Separated Deligne-Mumford Stack `[𝔸¹ / μ₂]` and Coarse Moduli `x ↦ x²`**:
   For the `μ₂ = Bool` sign-flip action `signAction` on `ℤ`, the origin `0` has full
   stabilizer `μ₂` while every `x ≠ 0` has trivial stabilizer, and the invariant polynomial
   `x ↦ x * x` separates `μ₂`-orbits, inducing an injective morphism on `CoarseModuli signAction`.
-/

/-- A group `G` acting on a space `V`. -/
structure GroupAction (G V : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  act : G → V → V
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  one_mul : ∀ g, mul one g = g
  mul_left_inv : ∀ g, mul (inv g) g = one
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)

/-- An abelian multiplicative group `U` (modeling global units `𝒪*(V)` or `k*`). -/
structure AbelianUnitGroup (U : Type) where
  one : U
  mul : U → U → U
  inv : U → U
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Orbit equivalence relation `x ~ y` iff `∃ g, g · x = y`. -/
def orbitRel {G V : Type} (A : GroupAction G V) (x y : V) : Prop :=
  ∃ g : G, A.act g x = y

/-- Stabilizer predicate `g ∈ Stab_G(x)`. -/
def stab {G V : Type} (A : GroupAction G V) (x : V) (g : G) : Prop :=
  A.act g x = x

/-- Setoid of `G`-orbits on `V` (used to form the coarse moduli space). -/
def orbitSetoid {G V : Type} (A : GroupAction G V) : Setoid V where
  r := orbitRel A
  iseqv :=
    { refl := fun x => ⟨A.one, A.act_one x⟩
      symm := fun ⟨g, hg⟩ => ⟨A.inv g, by rw [← hg, ← A.act_mul, A.mul_left_inv, A.act_one]⟩
      trans := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨A.mul h g, by rw [A.act_mul, hg, hh]⟩ }

/-- Coarse moduli space `V / G` of the quotient stack `[V / G]`. -/
def CoarseModuli {G V : Type} (A : GroupAction G V) : Type :=
  Quotient (orbitSetoid A)

/-- Canonical projection `V → V / G`. -/
def coarseProj {G V : Type} (A : GroupAction G V) (x : V) : CoarseModuli A :=
  Quotient.mk (orbitSetoid A) x

/-- A morphism `f : V → Z` is `G`-invariant. -/
def isGInvariant {G V Z : Type} (A : GroupAction G V) (f : V → Z) : Prop :=
  ∀ g x, f (A.act g x) = f x

/-- Universal categorical quotient property for a map `π : V → M`. -/
def isCategoricalQuotient {G V M : Type} (A : GroupAction G V) (π : V → M) : Prop :=
  isGInvariant A π ∧
  ∀ (Z : Type) (f : V → Z), isGInvariant A f →
    ∃ fbar : M → Z, (∀ x, fbar (π x) = f x) ∧ ∀ g : M → Z, (∀ x, g (π x) = f x) → g = fbar

/-- A `G`-linearization (1-cocycle) `λ : G → V → U` on the trivialized bundle `V × U`. -/
def isLinearization {G V U : Type} (A : GroupAction G V) (UG : AbelianUnitGroup U)
    (lam : G → V → U) : Prop :=
  (∀ x, lam A.one x = UG.one) ∧
  (∀ g h x, lam (A.mul g h) x = UG.mul (lam g (A.act h x)) (lam h x))

/-- A group character `χ : G → U`. -/
def isCharacter {G V U : Type} (A : GroupAction G V) (UG : AbelianUnitGroup U)
    (chi : G → U) : Prop :=
  chi A.one = UG.one ∧ ∀ g h, chi (A.mul g h) = UG.mul (chi g) (chi h)

/-- Twist a `G`-linearization `λ` by a character `χ`. -/
def twistLin {G V U : Type} (UG : AbelianUnitGroup U)
    (lam : G → V → U) (chi : G → U) (g : G) (x : V) : U :=
  UG.mul (chi g) (lam g x)

/-- Ratio of two `G`-linearizations `λ₁ · λ₂⁻¹`. -/
def ratioLin {G V U : Type} (UG : AbelianUnitGroup U)
    (lam1 lam2 : G → V → U) (g : G) (x : V) : U :=
  UG.mul (lam1 g x) (UG.inv (lam2 g x))

/-- Coboundary 1-cocycle associated to a unit section `s : V → U`. -/
def coboundaryLin {G V U : Type} (A : GroupAction G V) (UG : AbelianUnitGroup U)
    (s : V → U) (g : G) (x : V) : U :=
  UG.mul (s (A.act g x)) (UG.inv (s x))

/-- A family of `G`-invariant functions separates `G`-orbits. -/
def separatesOrbits {G V I Z : Type} (A : GroupAction G V) (F : I → V → Z) : Prop :=
  ∀ x y, (∀ i, F i x = F i y) → orbitRel A x y

/-- Induced map `CoarseModuli A → (I → Z)` from a `G`-invariant family `F`. -/
def inducedModuliMap {G V I Z : Type} (A : GroupAction G V) (F : I → V → Z)
    (hF : ∀ i, isGInvariant A (F i)) (m : CoarseModuli A) (i : I) : Z :=
  Quotient.liftOn m (F i) (fun _ _ ⟨g, hg⟩ => by rw [← hg, hF i g _])

/-- Sign-flip action of `μ₂ = Bool` on `ℤ` modeling `[𝔸¹ / μ₂]`. -/
def signAction : GroupAction Bool Int where
  one := false
  mul := xor
  inv := fun b => b
  act := fun b x => if b then -x else x
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  act_one := fun _ => rfl
  act_mul := fun a b x => by cases a <;> cases b <;> first | rfl | exact (Int.neg_neg x).symm

/--
Main theorem for `mo-137438`: universal coarse moduli space & stabilizer conjugation,
`G`-linearization cocycles and character obstructions, GIT orbit-separation injectivity
criterion, and the explicit separated Deligne-Mumford quotient `[𝔸¹ / μ₂] → 𝔸¹`.
-/
theorem main :
    (∀ (G V : Type) (A : GroupAction G V),
      (∀ x, stab A x A.one) ∧
      (∀ x g h, stab A x g → stab A x h → stab A x (A.mul g h)) ∧
      (∀ x g, stab A x g → stab A x (A.inv g)) ∧
      (∀ x y h g, A.act h x = y →
        (stab A y g ↔ stab A x (A.mul (A.inv h) (A.mul g h)))) ∧
      (∀ x y, coarseProj A x = coarseProj A y ↔ orbitRel A x y) ∧
      isCategoricalQuotient A (coarseProj A) ∧
      (∀ (M : Type) (π : V → M), isCategoricalQuotient A π →
        ∃ φ : CoarseModuli A → M,
          ((∀ x, φ (coarseProj A x) = π x) ∧
           (∀ m1 m2, φ m1 = φ m2 → m1 = m2) ∧
           (∀ y, ∃ m, φ m = y)) ∧
          ∀ φ' : CoarseModuli A → M, (∀ x, φ' (coarseProj A x) = π x) → φ' = φ)) ∧
    (∀ (G V U : Type) (A : GroupAction G V) (UG : AbelianUnitGroup U),
      (∀ lam chi, isLinearization A UG lam → isCharacter A UG chi →
        isLinearization A UG (twistLin UG lam chi)) ∧
      (∀ lam1 lam2, isLinearization A UG lam1 → isLinearization A UG lam2 →
        isLinearization A UG (ratioLin UG lam1 lam2)) ∧
      (∀ lam1 lam2 (x0 : V), isLinearization A UG lam1 → isLinearization A UG lam2 →
        (∀ g x y, ratioLin UG lam1 lam2 g x = ratioLin UG lam1 lam2 g y) →
        isCharacter A UG (fun g => ratioLin UG lam1 lam2 g x0)) ∧
      (∀ s, isLinearization A UG (coboundaryLin A UG s)) ∧
      (∀ (lam : G → V → U) (s : V → U), (∀ g x, UG.mul (lam g x) (s x) = s (A.act g x)) ↔
        ∀ g x, lam g x = coboundaryLin A UG s g x)) ∧
    (∀ (G V I Z : Type) (A : GroupAction G V) (F : I → V → Z)
        (hF : ∀ i, isGInvariant A (F i)),
      separatesOrbits A F ↔
        ∀ m1 m2 : CoarseModuli A,
          inducedModuliMap A F hF m1 = inducedModuliMap A F hF m2 → m1 = m2) ∧
    ((stab signAction 0 false ∧ stab signAction 0 true) ∧
      (∀ x : Int, x ≠ 0 → ∀ g : Bool, stab signAction x g ↔ g = false) ∧
      isGInvariant signAction (fun x => x * x) ∧
      separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) ∧
      (∀ (hF : ∀ _ : Unit, isGInvariant signAction (fun x => x * x))
          (m1 m2 : CoarseModuli signAction),
        inducedModuliMap signAction (fun _ x => x * x) hF m1 =
          inducedModuliMap signAction (fun _ x => x * x) hF m2 → m1 = m2)) := by
  sorry

end OMA.S_mo_137438
