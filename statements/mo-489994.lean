import Mathlib.Data.Int.Basic

/-
Problem: mo-489994 — From twisted cohomology H^n_ρ(X, A) to twisted homotopy class [X, K(A, n)]_ρ?

We formalize from first principles:
1. Twisted cohomology H^n_ρ(C_*, A) of a G-equivariant chain complex C_* with
   coefficients in a G-module A, and independently the set [C_*, K(A, n)]_ρ of
   G-equivariant chain homotopy classes of chain maps into the Eilenberg-MacLane
   G-chain complex K(A, n) (the algebraic Dold-Kan model of [X~, K(A, n)]_{π_1(X)}).
   Theorem: H^n_ρ(C_*, A) is in canonical bijection with [C_*, K(A, n)]_ρ for every n.
2. In degree n = 1, the twisted group cohomology H^1_ρ(G, A) (crossed homomorphisms
   modulo principal crossed homomorphisms) is in canonical bijection with A-conjugacy
   classes of group-homomorphism sections s : G → A ⋊_ρ G of the projection
   A ⋊_ρ G → G (the classifying-space lift model [BG, K(A, 1) // G]_{/BG}).
3. For any short exact sequence 0 → A → E → B → 0 of G-modules and any G-chain
   complex C_* admitting equivariant lifts along E → B, if H^n_ρ(C_*, E) and
   H^{n+1}_ρ(C_*, E) are trivial (modeling the exponential sequence 0 → ℤ → ℝ → U(1) → 0
   with acyclic ℝ), then the twisted Bockstein connecting map is a bijection
   H^n_ρ(C_*, B) ≃ H^{n+1}_ρ(C_*, A) ≃ [C_*, K(A, n+1)]_ρ.
4. Concrete separation witness: on the 2-periodic free ℤ[ℤ/2ℤ]-resolution of ℤ,
   the sign-flip twist ρ yields |H^1_ρ| = 2 and |H^2_ρ| = 1, whereas the trivial
   action yields |H^1_triv| = 1 and |H^2_triv| = 2.
-/

namespace OMA.S_mo_489994

/-- A group structure on a type `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- An abelian group structure on a type `A`. -/
structure AbGroup (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A left `G`-module structure (action `ρ : G → Aut(A)`) on an abelian group `A`. -/
structure GMod {G : Type} (gG : GroupData G) {A : Type} (aA : AbGroup A) where
  act : G → A → A
  act_one : ∀ a, act gG.one a = a
  act_mul : ∀ g h a, act (gG.mul g h) a = act g (act h a)
  act_add : ∀ g a b, act g (aA.add a b) = aA.add (act g a) (act g b)

/-- A `G`-equivariant homomorphism between two `G`-modules. -/
structure GHom {G : Type} {gG : GroupData G}
    {A : Type} {aA : AbGroup A} {B : Type} {aB : AbGroup B}
    (mA : GMod gG aA) (mB : GMod gG aB) where
  toFun : A → B
  map_add : ∀ x y, toFun (aA.add x y) = aB.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (mA.act g x) = mB.act g (toFun x)

/-- A non-negatively graded chain complex of `G`-modules. -/
structure GChainComplex {G : Type} (gG : GroupData G) where
  obj : Nat → Type
  ab : ∀ n, AbGroup (obj n)
  mod : ∀ n, GMod gG (ab n)
  d : ∀ n, GHom (mod (n + 1)) (mod n)
  d_comp_d : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (ab n).zero

/-- A `G`-equivariant `n`-cochain `f : C_n → A` is a twisted `n`-cocycle if `f ∘ d_n = 0`. -/
def isCocycle {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat) (f : GHom (C.mod n) mA) : Prop :=
  ∀ x, f.toFun ((C.d n).toFun x) = aA.zero

/-- Cohomologous relation on twisted `n`-cocycles: `f₁ - f₂` is a coboundary. -/
def cohomRel {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat)
    (f₁ f₂ : {f : GHom (C.mod n) mA // isCocycle C mA n f}) : Prop :=
  match n with
  | 0 => ∀ x, f₁.1.toFun x = f₂.1.toFun x
  | k + 1 =>
      ∃ g : GHom (C.mod k) mA,
        ∀ x, aA.add (f₁.1.toFun x) (aA.neg (f₂.1.toFun x)) = g.toFun ((C.d k).toFun x)

/-- The `n`-th twisted cohomology `H^n_ρ(C_*, A)` as cocycles modulo coboundaries. -/
def TwistedCohom {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat) : Type _ :=
  Quot (cohomRel C mA n)

/-- A `G`-equivariant chain map between two `G`-chain complexes. -/
structure GChainMap {G : Type} {gG : GroupData G}
    (C D : GChainComplex gG) where
  f : ∀ k, GHom (C.mod k) (D.mod k)
  comm : ∀ k x, (D.d k).toFun ((f (k + 1)).toFun x) = (f k).toFun ((C.d k).toFun x)

/-- Standard `G`-equivariant chain homotopy relation between two chain maps `C → D`. -/
def GChainHomotopic {G : Type} {gG : GroupData G}
    {C D : GChainComplex gG} (φ ψ : GChainMap C D) : Prop :=
  ∃ h : ∀ k, GHom (C.mod k) (D.mod (k + 1)),
    (∀ x, (D.ab 0).add ((φ.f 0).toFun x) ((D.ab 0).neg ((ψ.f 0).toFun x)) =
      (D.d 0).toFun ((h 0).toFun x)) ∧
    (∀ k x,
      (D.ab (k + 1)).add ((φ.f (k + 1)).toFun x) ((D.ab (k + 1)).neg ((ψ.f (k + 1)).toFun x)) =
      (D.ab (k + 1)).add ((D.d (k + 1)).toFun ((h (k + 1)).toFun x))
        ((h k).toFun ((C.d k).toFun x)))

/-- The Eilenberg-MacLane `G`-chain complex `K(A, n)` concentrated in degree `n`
    with `G`-module `A` and zero differentials. -/
def emComplex {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (n : Nat) : GChainComplex gG where
  obj k := (k = n) → A
  ab k :=
    { zero := fun _ => aA.zero
      add := fun u v h => aA.add (u h) (v h)
      neg := fun u h => aA.neg (u h)
      add_assoc := fun u v w => funext fun h => aA.add_assoc (u h) (v h) (w h)
      zero_add := fun u => funext fun h => aA.zero_add (u h)
      add_zero := fun u => funext fun h => aA.add_zero (u h)
      neg_add_cancel := fun u => funext fun h => aA.neg_add_cancel (u h)
      add_comm := fun u v => funext fun h => aA.add_comm (u h) (v h) }
  mod k :=
    { act := fun g u h => mA.act g (u h)
      act_one := fun u => funext fun h => mA.act_one (u h)
      act_mul := fun g₁ g₂ u => funext fun h => mA.act_mul g₁ g₂ (u h)
      act_add := fun g u v => funext fun h => mA.act_add g (u h) (v h) }
  d k :=
    { toFun := fun _ _ => aA.zero
      map_add := fun _ _ => funext fun _ => (aA.zero_add aA.zero).symm
      map_act := fun g _ => funext fun _ => by
        have h0 : aA.add (mA.act g aA.zero) (mA.act g aA.zero) = mA.act g aA.zero := by
          rw [← mA.act_add, aA.zero_add]
        have h1 := congrArg (aA.add (aA.neg (mA.act g aA.zero))) h0
        rw [← aA.add_assoc, aA.neg_add_cancel, aA.zero_add] at h1
        exact h1.symm }
  d_comp_d _ _ := rfl

/-- The twisted homotopy classes `[C_*, K(A, n)]_ρ` as `G`-equivariant chain maps
    into `K(A, n)` modulo `G`-equivariant chain homotopy. -/
def TwistedHomotopy {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat) : Type _ :=
  Quot (GChainHomotopic (C := C) (D := emComplex mA n))

/-- A crossed homomorphism (twisted 1-cocycle) `c : G → A`. -/
def isCrossedHom {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (c : G → A) : Prop :=
  ∀ g₁ g₂, c (gG.mul g₁ g₂) = aA.add (c g₁) (mA.act g₁ (c g₂))

/-- Cohomologous relation on crossed homomorphisms (difference is a 1-coboundary). -/
def cohom1Rel {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (c₁ c₂ : {c : G → A // isCrossedHom mA c}) : Prop :=
  ∃ a : A, ∀ g, aA.add (c₁.1 g) (aA.neg (c₂.1 g)) = aA.add (mA.act g a) (aA.neg a)

/-- First twisted group cohomology `H^1_ρ(G, A)`. -/
def GroupH1 {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) : Type _ :=
  Quot (cohom1Rel mA)

/-- Multiplication in the semidirect product `A ⋊_ρ G`. -/
def semidirectMul {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (p q : A × G) : A × G :=
  (aA.add p.1 (mA.act p.2 q.1), gG.mul p.2 q.2)

/-- Inversion in the semidirect product `A ⋊_ρ G`. -/
def semidirectInv {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (p : A × G) : A × G :=
  (mA.act (gG.inv p.2) (aA.neg p.1), gG.inv p.2)

/-- A group-homomorphism section of the projection `A ⋊_ρ G → G`. -/
structure SemidirectSection {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) where
  toFun : G → A × G
  is_section : ∀ g, (toFun g).2 = g
  map_mul : ∀ g₁ g₂, toFun (gG.mul g₁ g₂) = semidirectMul mA (toFun g₁) (toFun g₂)

/-- Conjugacy of sections of `A ⋊_ρ G → G` by elements `(a, 1) ∈ A ⋊_ρ G`. -/
def sectionConjRel {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) (s₁ s₂ : SemidirectSection mA) : Prop :=
  ∃ a : A, ∀ g,
    s₂.toFun g =
      semidirectMul mA (semidirectMul mA (a, gG.one) (s₁.toFun g))
        (semidirectInv mA (a, gG.one))

/-- `A`-conjugacy classes of group-homomorphism sections of `A ⋊_ρ G → G`. -/
def SemidirectSectionClasses {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
    (mA : GMod gG aA) : Type _ :=
  Quot (sectionConjRel mA)

/-- A short exact sequence `0 → A → E → B → 0` of `G`-modules. -/
structure ShortExactGMod {G : Type} {gG : GroupData G}
    {A : Type} {aA : AbGroup A} {E : Type} {aE : AbGroup E} {B : Type} {aB : AbGroup B}
    (mA : GMod gG aA) (mE : GMod gG aE) (mB : GMod gG aB) where
  ι : GHom mA mE
  q : GHom mE mB
  ι_inj : ∀ x y, ι.toFun x = ι.toFun y → x = y
  q_surj : ∀ b, ∃ e, q.toFun e = b
  exact : ∀ e, q.toFun e = aB.zero ↔ ∃ a, ι.toFun a = e

/-- A bijection between two types. -/
def IsBijection {α : Type} {β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- The cyclic group `ℤ/2ℤ` on `Bool` with `false` as identity and `xor` as multiplication. -/
def z2Group : GroupData Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

/-- Standard additive abelian group structure on `Int`. -/
def intAb : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  neg_add_cancel := Int.add_left_neg
  add_comm := Int.add_comm

/-- The trivial `ℤ/2ℤ`-module structure on `ℤ`. -/
def z2TrivMod : GMod z2Group intAb where
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

/-- The sign-flip `ℤ/2ℤ`-module structure on `ℤ` (`g · x = -x`). -/
def z2SignMod : GMod z2Group intAb where
  act b x := if b then -x else x
  act_one _ := rfl
  act_mul g h x := by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (Int.neg_neg x).symm
  act_add g x y := by
    cases g
    · rfl
    · exact Int.neg_add

/-- The standard 2-periodic free `ℤ[ℤ/2ℤ]`-resolution of `ℤ`, with `C_n = ℤ × ℤ`,
    `d_{2k} = 1 - g`, and `d_{2k+1} = 1 + g`. -/
def z2FreeRes : GChainComplex z2Group where
  obj _ := Int × Int
  ab _ :=
    { zero := (0, 0)
      add := fun p q => (p.1 + q.1, p.2 + q.2)
      neg := fun p => (-p.1, -p.2)
      add_assoc := fun p q r => by
        exact Prod.ext (Int.add_assoc p.1 q.1 r.1) (Int.add_assoc p.2 q.2 r.2)
      zero_add := fun p => Prod.ext (Int.zero_add p.1) (Int.zero_add p.2)
      add_zero := fun p => Prod.ext (Int.add_zero p.1) (Int.add_zero p.2)
      neg_add_cancel := fun p => Prod.ext (Int.add_left_neg p.1) (Int.add_left_neg p.2)
      add_comm := fun p q => Prod.ext (Int.add_comm p.1 q.1) (Int.add_comm p.2 q.2) }
  mod _ :=
    { act := fun b p => if b then (p.2, p.1) else p
      act_one := fun _ => rfl
      act_mul := fun g h p => by cases g <;> cases h <;> rfl
      act_add := fun g p q => by cases g <;> rfl }
  d n :=
    if n % 2 = 0 then
      { toFun := fun p => (p.1 - p.2, p.2 - p.1)
        map_add := fun p q => Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        map_act := fun g p => by cases g <;> rfl }
    else
      { toFun := fun p => (p.1 + p.2, p.1 + p.2)
        map_add := fun p q => Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        map_act := fun g p => by
          cases g
          · rfl
          · exact Prod.ext (Int.add_comm p.2 p.1) (Int.add_comm p.2 p.1) }
  d_comp_d n p := by
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceIte]
      exact Prod.ext (by omega) (by omega)
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte]
      exact Prod.ext (by omega) (by omega)

/-- Main theorem for `mo-489994`:
1. Twisted Eilenberg-MacLane representability: for every group `G`, `G`-module `A`,
   `G`-chain complex `C_*`, and degree `n`, there is a canonical bijection
   `H^n_ρ(C_*, A) ≃ [C_*, K(A, n)]_ρ` sending each cocycle `[f]` to the chain map
   concentrated in degree `n`.
2. Degree-1 classifying-space section model: `H^1_ρ(G, A)` is in canonical bijection
   with `A`-conjugacy classes of group-homomorphism sections `G → A ⋊_ρ G`.
3. Twisted Bockstein shift for continuous/divisible coefficient sequences: for any
   short exact sequence `0 → A → E → B → 0` of `G`-modules and any `G`-chain complex
   `C_*` admitting equivariant lifts along `E → B`, if `H^n_ρ(C_*, E)` and
   `H^{n+1}_ρ(C_*, E)` are trivial, then the twisted Bockstein connecting map is a
   bijection `H^n_ρ(C_*, B) ≃ H^{n+1}_ρ(C_*, A)` (and hence `≃ [C_*, K(A, n+1)]_ρ`).
4. Concrete separation witness on `ℤ/2ℤ`: sign-flip twisting vs trivial action on
   `z2FreeRes` yields `|H^1_ρ| = 2, |H^2_ρ| = 1` vs `|H^1_triv| = 1, |H^2_triv| = 2`. -/
theorem main :
    (∀ {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A}
        (C : GChainComplex gG) (mA : GMod gG aA) (n : Nat),
      ∃ Φ : TwistedCohom C mA n → TwistedHomotopy C mA n,
        IsBijection Φ ∧
        ∀ (f : {f : GHom (C.mod n) mA // isCocycle C mA n f}),
          ∃ φ : GChainMap C (emComplex mA n),
            Φ (Quot.mk _ f) = Quot.mk _ φ ∧
            ∀ x, (φ.f n).toFun x rfl = f.1.toFun x) ∧
    (∀ {G : Type} {gG : GroupData G} {A : Type} {aA : AbGroup A} (mA : GMod gG aA),
      ∃ Ψ : GroupH1 mA → SemidirectSectionClasses mA,
        IsBijection Ψ ∧
        ∀ (c : {c : G → A // isCrossedHom mA c}),
          ∃ s : SemidirectSection mA,
            Ψ (Quot.mk _ c) = Quot.mk _ s ∧
            ∀ g, s.toFun g = (c.1 g, g)) ∧
    (∀ {G : Type} {gG : GroupData G}
        {A E B : Type} {aA : AbGroup A} {aE : AbGroup E} {aB : AbGroup B}
        {mA : GMod gG aA} {mE : GMod gG aE} {mB : GMod gG aB}
        (ses : ShortExactGMod mA mE mB)
        (C : GChainComplex gG) (n : Nat),
      (∀ k (f : GHom (C.mod k) mB),
        ∃ g : GHom (C.mod k) mE, ∀ x, ses.q.toFun (g.toFun x) = f.toFun x) →
      (∀ x y : TwistedCohom C mE n, x = y) →
      (∀ x y : TwistedCohom C mE (n + 1), x = y) →
      ∃ β : TwistedCohom C mB n → TwistedCohom C mA (n + 1),
        IsBijection β ∧
        ∀ (b : {f : GHom (C.mod n) mB // isCocycle C mB n f}),
          ∃ (a : {f : GHom (C.mod (n + 1)) mA // isCocycle C mA (n + 1) f})
            (e : GHom (C.mod n) mE),
            β (Quot.mk _ b) = Quot.mk _ a ∧
            (∀ x, ses.q.toFun (e.toFun x) = b.1.toFun x) ∧
            (∀ y, ses.ι.toFun (a.1.toFun y) = e.toFun ((C.d n).toFun y))) ∧
    ((∃ x y : TwistedCohom z2FreeRes z2SignMod 1, x ≠ y ∧ ∀ z, z = x ∨ z = y) ∧
     (∀ x y : TwistedCohom z2FreeRes z2TrivMod 1, x = y) ∧
     (∀ x y : TwistedCohom z2FreeRes z2SignMod 2, x = y) ∧
     (∃ x y : TwistedCohom z2FreeRes z2TrivMod 2, x ≠ y ∧ ∀ z, z = x ∨ z = y)) := by
  sorry

end OMA.S_mo_489994
