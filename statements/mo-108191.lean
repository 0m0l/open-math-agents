import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_108191

/-!
# Derived duality for representations of a finite poset (mo-108191)

For a finite poset $(K, \le)$, linear duality gives $D(K^{\mathrm{op}}) \simeq D(K)^{\mathrm{op}}$,
and the question asks when $D(K) \simeq D(K^{\mathrm{op}})$ via a Verdier-like equivalence
interchanging the standard injectives $J_x$ with shifted skyscrapers $\delta_x$.

As explained in the MathOverflow answer:
1. The standard injectives $J_x(w) = \mathbb{Z}$ (if $w \le x$) and $0$ (otherwise) form an
   exceptional collection with $\mathrm{Hom}(J_x, J_y) \simeq \mathbb{Z}$ if $y \le x$ and $0$
   otherwise; and the skyscraper $\delta_x$ satisfies $\mathrm{Hom}(\delta_x, J_y) \simeq \mathbb{Z}$
   if $x = y$ and $0$ otherwise.
2. Computing $\mathrm{Ext}^\bullet(\delta_x, \delta_y)$ via the standard injective resolution of
   $\delta_y$ produces the interval strict-chain cochain complex $C^\bullet(x, y)$ whose
   $p$-cochains are functions on strict chains $y = y_0 > y_1 > \cdots > y_p = x$ with
   interior-deletion coboundary $d^p$ ($d^{p+1} \circ d^p = 0$), computing the relative
   cohomology $H^*(N[x, y], \partial N[x, y])$.
3. **Positive witness (Verdier-like / Gorenstein* diamond poset $K_{\diamond} = \mathcal{P}(\{0, 1\})$)**:
   For every $x \le y$ in $K_{\diamond}$, $H^p(C^\bullet(x, y))$ is isomorphic to $\mathbb{Z}$
   in the single degree $p = \mathrm{rank}(y) - \mathrm{rank}(x)$ and vanishes in all other degrees
   (in particular, the open interval $(\bot, \top) \cong S^0$ is a homology $0$-sphere with
   $H^2(C^\bullet(\bot, \top)) \simeq \mathbb{Z}$).
4. **Negative witness (the 3-element chain $K_3 = (0 < 1 < 2)$ from the answer)**:
   $K_3 \cong K_3^{\mathrm{op}}$ as posets (so $D(K_3) \simeq D(K_3^{\mathrm{op}})$ globally),
   yet for $0 \le 2$ we have $\mathrm{Hom}_{K_3^{\mathrm{op}}}(J_0^{\mathrm{op}}, J_2^{\mathrm{op}}) \simeq \mathbb{Z}$
   while the interval cochain complex $C^\bullet(0, 2)$ is **acyclic** ($H^p(C^\bullet(0, 2)) = 0$
   for all $p \in \mathbb{N}$), obstructing any Verdier-like duality sending $J_x^{\mathrm{op}}$
   to a shift of $\delta_x$.
-/

/-- A partially ordered set with decidable order and equality. -/
structure DecPoset where
  carrier : Type
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  decLe : DecidableRel le
  decEq : DecidableEq carrier

/-- Strict order on a `DecPoset`. -/
def DecPoset.lt (P : DecPoset) (x y : P.carrier) : Prop :=
  P.le x y ∧ x ≠ y

/-- Opposite poset `P^op`. -/
def DecPoset.op (P : DecPoset) : DecPoset where
  carrier := P.carrier
  le := fun x y => P.le y x
  le_refl := P.le_refl
  le_trans := fun h1 h2 => P.le_trans h2 h1
  le_antisymm := fun h1 h2 => P.le_antisymm h2 h1
  decLe := fun x y => P.decLe y x
  decEq := P.decEq

/-- Order-preserving isomorphism between two `DecPoset`s. -/
structure PosetIso (P Q : DecPoset) where
  toEquiv : P.carrier ≃ Q.carrier
  map_le_iff : ∀ x y, Q.le (toEquiv x) (toEquiv y) ↔ P.le x y

/-- A minimal abelian group (ℤ-module) for poset representations. -/
structure ZModObj where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- An additive (ℤ-linear) homomorphism between `ZModObj`s. -/
structure ZModHom (A B : ZModObj) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- The trivial `ZModObj` (`0`). -/
def zeroZMod : ZModObj where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl

/-- The rank-1 free `ZModObj` (`ℤ`). -/
def intZMod : ZModObj where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

/-- A representation of a poset `P` in `ZModObj` (a functor `P → Mod_ℤ`). -/
structure PosetRep (P : DecPoset) where
  obj : P.carrier → ZModObj
  map : ∀ {x y : P.carrier}, P.le x y → ZModHom (obj x) (obj y)
  map_id : ∀ (x : P.carrier) (a : (obj x).carrier), (map (P.le_refl x)).toFun a = a
  map_comp : ∀ {x y z : P.carrier} (hxy : P.le x y) (hyz : P.le y z) (a : (obj x).carrier),
    (map (P.le_trans hxy hyz)).toFun a = (map hyz).toFun ((map hxy).toFun a)

/-- A morphism (natural transformation) of poset representations. -/
structure RepHom {P : DecPoset} (F G : PosetRep P) where
  app : ∀ x : P.carrier, ZModHom (F.obj x) (G.obj x)
  naturality : ∀ {x y : P.carrier} (h : P.le x y) (a : (F.obj x).carrier),
    (app y).toFun ((F.map h).toFun a) = (G.map h).toFun ((app x).toFun a)

/-- Convert a `Decidable` instance to `Bool`. -/
def decToBool {p : Prop} : Decidable p → Bool
  | isTrue _ => true
  | isFalse _ => false

/-- `ℤ` if `b = true`, `0` if `b = false`. -/
def boolZMod : Bool → ZModObj
  | true => intZMod
  | false => zeroZMod

/-- Canonical map between `boolZMod b₁` and `boolZMod b₂` (identity on `true → true`, zero otherwise). -/
def boolZModHom : (b₁ b₂ : Bool) → ZModHom (boolZMod b₁) (boolZMod b₂)
  | true, true =>
    { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  | false, true =>
    { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  | true, false =>
    { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  | false, false =>
    { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }

/-- Standard indecomposable injective representation `J_x` on `P`:
`J_x(w) = ℤ` if `w ≤ x`, and `0` otherwise. -/
def stdInjective (P : DecPoset) (x : P.carrier) : PosetRep P where
  obj := fun w => boolZMod (decToBool (P.decLe w x))
  map := fun {w₁ w₂} _ => boolZModHom (decToBool (P.decLe w₁ x)) (decToBool (P.decLe w₂ x))
  map_id := fun w => by
    cases decToBool (P.decLe w x) with
    | true => intro _; rfl
    | false => intro a; cases a; rfl
  map_comp := fun {w₁ w₂ w₃} h12 h23 => by
    cases P.decLe w₁ x with
    | isTrue _ =>
      cases P.decLe w₂ x with
      | isTrue _ =>
        cases P.decLe w₃ x <;> intro _ <;> rfl
      | isFalse hw2 =>
        cases P.decLe w₃ x with
        | isTrue hw3 => exact False.elim (hw2 (P.le_trans h23 hw3))
        | isFalse _ => intro _; rfl
    | isFalse hw1 =>
      cases P.decLe w₂ x with
      | isTrue hw2 => exact False.elim (hw1 (P.le_trans h12 hw2))
      | isFalse hw2 =>
        cases P.decLe w₃ x with
        | isTrue hw3 => exact False.elim (hw2 (P.le_trans h23 hw3))
        | isFalse _ => intro _; rfl

/-- Simple skyscraper representation `δ_x` on `P`:
`δ_x(w) = ℤ` if `w = x`, and `0` otherwise. -/
def skyscraper (P : DecPoset) (x : P.carrier) : PosetRep P where
  obj := fun w => boolZMod (decToBool (P.decEq w x))
  map := fun {w₁ w₂} _ => boolZModHom (decToBool (P.decEq w₁ x)) (decToBool (P.decEq w₂ x))
  map_id := fun w => by
    cases decToBool (P.decEq w x) with
    | true => intro _; rfl
    | false => intro a; cases a; rfl
  map_comp := fun {w₁ w₂ w₃} h12 h23 => by
    cases P.decEq w₁ x with
    | isTrue hw1 =>
      cases P.decEq w₂ x with
      | isTrue _ =>
        cases P.decEq w₃ x <;> intro _ <;> rfl
      | isFalse hw2 =>
        cases P.decEq w₃ x with
        | isTrue hw3 =>
          exact False.elim (hw2 (P.le_antisymm (hw3 ▸ h23) (hw1 ▸ h12)))
        | isFalse _ => intro _; rfl
    | isFalse _ =>
      cases P.decEq w₂ x with
      | isTrue _ =>
        cases P.decEq w₃ x <;> intro _ <;> rfl
      | isFalse _ =>
        cases P.decEq w₃ x <;> intro _ <;> rfl

/-- A strict descending chain `y = c_0 > c_1 > ⋯ > c_p = x` of length `p` in `P`. -/
structure StrictChain (P : DecPoset) (x y : P.carrier) (p : Nat) where
  vert : Fin (p + 1) → P.carrier
  start_eq : vert ⟨0, Nat.zero_lt_succ p⟩ = y
  end_eq : vert ⟨p, Nat.lt_succ_self p⟩ = x
  strict_desc : ∀ i : Fin p,
    P.lt (vert ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (vert ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Delete the `(i + 1)`-th (interior) vertex of a length-`(p + 1)` strict chain,
preserving both endpoints `y` and `x`. -/
def dropInterior {P : DecPoset} {x y : P.carrier} {p : Nat}
    (c : StrictChain P x y (p + 1)) (i : Fin p) : StrictChain P x y p where
  vert := fun j =>
    if j.val ≤ i.val then
      c.vert ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    else
      c.vert ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  start_eq := by
    simp only [Nat.zero_le, ↓reduceIte]
    exact c.start_eq
  end_eq := by
    have hnot : ¬ (p ≤ i.val) := Nat.not_le_of_gt i.isLt
    simp only [hnot, ↓reduceIte]
    exact c.end_eq
  strict_desc := fun j => by
    cases Nat.decLe (j.val + 1) i.val with
    | isTrue h1 =>
      have h0 : j.val ≤ i.val := Nat.le_trans (Nat.le_succ _) h1
      simp only [h1, h0, ↓reduceIte]
      exact c.strict_desc ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    | isFalse h1 =>
      cases Nat.decLe j.val i.val with
      | isTrue h0 =>
        simp only [h1, h0, ↓reduceIte]
        have hstep1 := c.strict_desc ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        have hstep0 := c.strict_desc ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        refine ⟨P.le_trans hstep1.1 hstep0.1, ?_⟩
        intro heq
        have hanti : c.vert ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩ =
            c.vert ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ :=
          P.le_antisymm hstep0.1 (heq ▸ hstep1.1)
        exact hstep0.2 hanti
      | isFalse h0 =>
        simp only [h1, h0, ↓reduceIte]
        exact c.strict_desc ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Alternating sign `(-1)^k` in `ℤ`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Degree-`p` cochains of the interval cochain complex `C^p(x, y)`. -/
def IntervalCochain (P : DecPoset) (x y : P.carrier) (p : Nat) : Type :=
  StrictChain P x y p → Int

/-- Coboundary `d^p : C^p(x, y) → C^{p+1}(x, y)` given by alternating interior deletions. -/
def intervalDiff {P : DecPoset} {x y : P.carrier} (p : Nat)
    (f : IntervalCochain P x y p) : IntervalCochain P x y (p + 1) :=
  fun c => sumFin p (fun i => altSign i.val * f (dropInterior c i))

/-- Degree-`p` cocycles of `C^\bullet(x, y)`. -/
def IntervalCocycle (P : DecPoset) (x y : P.carrier) (p : Nat) : Type :=
  { f : IntervalCochain P x y p // ∀ c, intervalDiff p f c = 0 }

/-- Degree-`p` coboundary predicate on `C^p(x, y)`. -/
def IsIntervalCoboundary (P : DecPoset) (x y : P.carrier) :
    (p : Nat) → IntervalCochain P x y p → Prop
  | 0, f => ∀ c, f c = 0
  | p + 1, f => ∃ g : IntervalCochain P x y p, ∀ c, intervalDiff p g c = f c

/-- Cohomology relation on `IntervalCocycle P x y p`. -/
def IntervalCohomologous (P : DecPoset) (x y : P.carrier) (p : Nat)
    (f₁ f₂ : IntervalCocycle P x y p) : Prop :=
  IsIntervalCoboundary P x y p (fun c => f₁.val c - f₂.val c)

/-- Interval cohomology `H^p(C^\bullet(x, y)) = Z^p(x, y) / B^p(x, y)`. -/
def IntervalCohomology (P : DecPoset) (x y : P.carrier) (p : Nat) : Type :=
  Quot (IntervalCohomologous P x y p)

/-- The 4-element diamond / Boolean poset `K_diamond = P({0, 1})` (a Gorenstein* / regular-cell poset). -/
inductive DiamondElem where
  | bot | left | right | top
  deriving DecidableEq

/-- Order on `DiamondElem`. -/
def diamondLe : DiamondElem → DiamondElem → Prop
  | .bot, _ => True
  | .left, .left => True
  | .left, .top => True
  | .right, .right => True
  | .right, .top => True
  | .top, .top => True
  | _, _ => False

/-- Decidable poset structure on `DiamondElem`. -/
def diamondPoset : DecPoset where
  carrier := DiamondElem
  le := diamondLe
  le_refl := fun x => by cases x <;> trivial
  le_trans := fun {x y z} h1 h2 => by cases x <;> cases y <;> cases z <;> simp_all [diamondLe]
  le_antisymm := fun {x y} h1 h2 => by cases x <;> cases y <;> simp_all [diamondLe]
  decLe := fun x y => by cases x <;> cases y <;> first | exact isTrue trivial | exact isFalse id
  decEq := inferInstance

/-- Rank function `d` on `diamondPoset`: `bot ↦ 0`, `left, right ↦ 1`, `top ↦ 2`. -/
def diamondRank : DiamondElem → Nat
  | .bot => 0
  | .left => 1
  | .right => 1
  | .top => 2

/-- The 3-element chain `K_3 = (0 < 1 < 2)` from the MathOverflow answer. -/
def chain3Poset : DecPoset where
  carrier := Fin 3
  le := fun a b => a.val ≤ b.val
  le_refl := fun a => Nat.le_refl a.val
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  decLe := fun a b => inferInstanceAs (Decidable (a.val ≤ b.val))
  decEq := inferInstance

/-- Main theorem for mo-108191:
1. Hom pattern of standard injectives `J_x`: `Hom(J_x, J_y) ≃ ℤ` when `y ≤ x`, and every
   `η : Hom(J_x, J_y)` vanishes when `¬ (y ≤ x)`.
2. Injective hull Hom pattern: `Hom(δ_x, J_x) ≃ ℤ`, and every `η : Hom(δ_x, J_y)` vanishes
   when `x ≠ y`.
3. Interval cochain complex law: `d^{p+1} (d^p f) = 0` for every poset `P`, endpoints `x, y`,
   degree `p`, and cochain `f`.
4. Positive witness (`diamondPoset`): for every `x ≤ y`, `H^{rank(y) - rank(x)}(C^\bullet(x, y)) ≃ ℤ`,
   and for every `p ≠ rank(y) - rank(x)`, every `p`-cocycle in `C^p(x, y)` is a coboundary.
5. Negative witness (`chain3Poset`, `0 < 1 < 2`):
   - `K_3 ≃ K_3^op` as posets (`Nonempty (PosetIso chain3Poset chain3Poset.op)`),
   - `Hom_{K_3^op}(J_0^op, J_2^op) ≃ ℤ` is nontrivial (since `0 ≤ 2` in `K_3`),
   - yet for EVERY degree `p : Nat`, EVERY `p`-cocycle in `C^p(0, 2)` is a coboundary
     (acyclic interval complex, obstructing Verdier-like duality sending `J_x^op` to a shift of `δ_x`). -/
theorem main :
    (∀ (P : DecPoset) (x y : P.carrier),
        (P.le y x → Nonempty (RepHom (stdInjective P x) (stdInjective P y) ≃ Int)) ∧
        (¬ P.le y x → ∀ (η : RepHom (stdInjective P x) (stdInjective P y)) (w : P.carrier) (a),
          (η.app w).toFun a = ((stdInjective P y).obj w).zero)) ∧
    (∀ (P : DecPoset) (x y : P.carrier),
        (x = y → Nonempty (RepHom (skyscraper P x) (stdInjective P y) ≃ Int)) ∧
        (x ≠ y → ∀ (η : RepHom (skyscraper P x) (stdInjective P y)) (w : P.carrier) (a),
          (η.app w).toFun a = ((stdInjective P y).obj w).zero)) ∧
    (∀ (P : DecPoset) (x y : P.carrier) (p : Nat) (f : IntervalCochain P x y p)
        (c : StrictChain P x y (p + 2)),
        intervalDiff (p + 1) (intervalDiff p f) c = 0) ∧
    (∀ (x y : DiamondElem), diamondPoset.le x y →
        Nonempty (IntervalCohomology diamondPoset x y (diamondRank y - diamondRank x) ≃ Int) ∧
        ∀ (p : Nat), p ≠ diamondRank y - diamondRank x →
          ∀ (f : IntervalCocycle diamondPoset x y p),
            IsIntervalCoboundary diamondPoset x y p f.val) ∧
    (Nonempty (PosetIso chain3Poset chain3Poset.op) ∧
      Nonempty (RepHom (stdInjective chain3Poset.op ⟨0, by decide⟩)
        (stdInjective chain3Poset.op ⟨2, by decide⟩) ≃ Int) ∧
      ∀ (p : Nat) (f : IntervalCocycle chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p),
        IsIntervalCoboundary chain3Poset ⟨0, by decide⟩ ⟨2, by decide⟩ p f.val) := by
  sorry

end OMA.S_mo_108191
