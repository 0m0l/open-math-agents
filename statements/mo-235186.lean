import Mathlib.Init

/-!
# Dieudonné Module as a Cohomology Group (`mo-235186`)

MathOverflow 235186 asks whether the contravariant Dieudonné module `M(G)` of a `p`-divisible
group `G` over a perfect field of characteristic `p` can be rigorously interpreted as an actual
cohomology group (equipped with its `F`-crystal structure `F V = V F = p`).

By Berthelot–Breen–Messing's crystalline Dieudonné theory, the Dieudonné module of a
`p`-divisible group `G` is canonically realized as the inverse limit of first Ext / symmetric
2-cocycle cohomology groups with coefficients in the `p^n`-torsion crystalline structure rings:
`D(G) = lim_n Ext^1_Ab(G, Z/p^n Z) = lim_n H^2_sym(G, Z/p^n Z)`,
while `Hom_Ab(G, Z/p^n Z) = 0`.

This file formalizes from first principles:
1. Abelian groups (`AbGrp`), homomorphisms (`AbHom`), short exact sequences (`IsShortExact`),
   and `p`-divisible groups equipped with Frobenius and Verschiebung (`PDivisibleGroup`).
2. Symmetric normalized 2-cocycles (`SymCocycle2`), 2-coboundaries (`IsCoboundary2`), and the
   abelian cohomology group `CohomExt1 G M = Z^2_sym(G, M) / B^2_sym(G, M)`, together with
   contravariant pullback `cohomExt1Pullback` and covariant pushforward `cohomExt1Pushforward`.
3. The finite cyclic rings `Z/mZ` (`zmodAbGrp`), the `p`-adic integers `Z_p = lim_n Z/p^n Z`
   (`PadicInt`), and the cohomological Dieudonné module
   `DieudonneMod p G = lim_n CohomExt1 G (Z/p^n Z)` with Frobenius `dieudonneFrob` and
   Verschiebung `dieudonneVersch`.
4. The concrete étale `p`-divisible group `Q_p / Z_p` (`qpModZpPDiv`) and its multiplicative
   dual `μ_{p^∞}` (`muPInftyPDiv`).
-/

namespace OMA.S_mo_235186

/-- First-principles abelian group. -/
structure AbGrp : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) : Type where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Natural-number scalar multiplication `n • x` in an abelian group. -/
def AbGrp.nsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add x (A.nsmul n x)

/-- Short exact sequence `0 → A --f--> B --g--> C → 0` of abelian groups. -/
def IsShortExact {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ c : C.Carrier, ∃ b : B.Carrier, g.toFun b = c) ∧
  (∀ b : B.Carrier, g.toFun b = C.zero ↔ ∃ a : A.Carrier, f.toFun a = b)

/-- A `p`-divisible group `G` equipped with Frobenius and Verschiebung endomorphisms
satisfying `F ∘ V = p` and `V ∘ F = p`. -/
structure PDivisibleGroup (p : Nat) : Type 1 where
  G : AbGrp
  p_pos : 0 < p
  divisible : ∀ x : G.Carrier, ∃ y : G.Carrier, G.nsmul p y = x
  torsion : ∀ x : G.Carrier, ∃ n : Nat, G.nsmul (p ^ n) x = G.zero
  Frob : AbHom G G
  Versch : AbHom G G
  frob_versch : ∀ x : G.Carrier, Frob.toFun (Versch.toFun x) = G.nsmul p x
  versch_frob : ∀ x : G.Carrier, Versch.toFun (Frob.toFun x) = G.nsmul p x

/-- Symmetric normalized 2-cocycle `c : G × G → M` classifying an abelian extension
`0 → M → E → G → 0`. -/
structure SymCocycle2 (G M : AbGrp) : Type where
  f : G.Carrier → G.Carrier → M.Carrier
  sym : ∀ x y : G.Carrier, f x y = f y x
  norm_zero : ∀ x : G.Carrier, f G.zero x = M.zero
  cocycle : ∀ x y z : G.Carrier,
    M.add (f y z) (f x (G.add y z)) = M.add (f (G.add x y) z) (f x y)

/-- Zero symmetric 2-cocycle. -/
def symCocycle2Zero (G M : AbGrp) : SymCocycle2 G M where
  f _ _ := M.zero
  sym _ _ := rfl
  norm_zero _ := rfl
  cocycle _ _ _ := rfl

/-- Pointwise sum of symmetric 2-cocycles. -/
def symCocycle2Add (G M : AbGrp) (c1 c2 : SymCocycle2 G M) : SymCocycle2 G M where
  f x y := M.add (c1.f x y) (c2.f x y)
  sym x y := by rw [c1.sym, c2.sym]
  norm_zero x := by rw [c1.norm_zero, c2.norm_zero, M.zero_add]
  cocycle x y z := by
    have h4 : ∀ a b c d : M.Carrier,
        M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := fun a b c d => by
      rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
    rw [h4, c1.cocycle, c2.cocycle, ← h4]

/-- Pointwise negation of a symmetric 2-cocycle. -/
def symCocycle2Neg (G M : AbGrp) (c : SymCocycle2 G M) : SymCocycle2 G M where
  f x y := M.neg (c.f x y)
  sym x y := by rw [c.sym]
  norm_zero x := by
    rw [c.norm_zero]
    have h := M.add_left_neg M.zero
    rw [M.add_comm, M.zero_add] at h
    exact h
  cocycle x y z := by
    have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
      have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
            M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
      have h2 := congrArg (fun t => M.add t (M.neg (M.add a b))) h1
      rw [M.zero_add, M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
          M.add_comm _ M.zero, M.zero_add] at h2
      exact h2.symm
    rw [← hneg_add, ← hneg_add, c.cocycle]

/-- Predicate that a symmetric 2-cocycle is a 2-coboundary `δh(x, y) = h(x) + h(y) - h(x + y)`. -/
def IsCoboundary2 (G M : AbGrp) (c : SymCocycle2 G M) : Prop :=
  ∃ h : G.Carrier → M.Carrier,
    h G.zero = M.zero ∧
    ∀ x y : G.Carrier, c.f x y = M.add (M.add (h x) (h y)) (M.neg (h (G.add x y)))

/-- Cohomologous relation on symmetric 2-cocycles (`c1 - c2 ∈ B^2_sym(G, M)`). -/
def CohomExt1Rel (G M : AbGrp) (c1 c2 : SymCocycle2 G M) : Prop :=
  IsCoboundary2 G M (symCocycle2Add G M c1 (symCocycle2Neg G M c2))

/-- First abelian Ext / symmetric 2-cocycle cohomology group
`H^2_sym(G, M) = Ext^1_Ab(G, M) = Z^2_sym(G, M) / B^2_sym(G, M)`. -/
def CohomExt1 (G M : AbGrp) : Type :=
  Quot (CohomExt1Rel G M)

/-- Canonical cohomology class `[c] ∈ CohomExt1 G M`. -/
def cohomExt1Mk {G M : AbGrp} (c : SymCocycle2 G M) : CohomExt1 G M :=
  Quot.mk (CohomExt1Rel G M) c

/-- Zero class in `CohomExt1 G M`. -/
def cohomExt1Zero (G M : AbGrp) : CohomExt1 G M :=
  cohomExt1Mk (symCocycle2Zero G M)

/-- Addition on `CohomExt1 G M` (Baer sum of extensions). -/
def cohomExt1Add (G M : AbGrp) : CohomExt1 G M → CohomExt1 G M → CohomExt1 G M :=
  Quot.lift
    (fun c1 => Quot.lift
      (fun c2 => cohomExt1Mk (symCocycle2Add G M c1 c2))
      (fun c2 c2' ⟨h, h0, hh⟩ => Quot.sound ⟨h, h0, fun x y => by
        have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
          have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
            rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
                M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
          have h2 := congrArg (fun t => M.add t (M.neg (M.add a b))) h1
          rw [M.zero_add, M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
              M.add_comm _ M.zero, M.zero_add] at h2
          exact h2.symm
        have h4 : ∀ a b c d : M.Carrier,
            M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := fun a b c d => by
          rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
        show M.add (M.add (c1.f x y) (c2.f x y)) (M.neg (M.add (c1.f x y) (c2'.f x y))) = _
        rw [hneg_add, h4, M.add_comm (c1.f x y) (M.neg (c1.f x y)), M.add_left_neg, M.zero_add]
        exact hh x y⟩))
    (fun c1 c1' ⟨h, h0, hh⟩ => funext fun q2 => Quot.inductionOn q2 fun c2 =>
      Quot.sound ⟨h, h0, fun x y => by
        have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
          have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
            rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
                M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
          have h2 := congrArg (fun t => M.add t (M.neg (M.add a b))) h1
          rw [M.zero_add, M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
              M.add_comm _ M.zero, M.zero_add] at h2
          exact h2.symm
        have h4 : ∀ a b c d : M.Carrier,
            M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := fun a b c d => by
          rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
        show M.add (M.add (c1.f x y) (c2.f x y)) (M.neg (M.add (c1'.f x y) (c2.f x y))) = _
        rw [hneg_add, h4, M.add_comm (c2.f x y) (M.neg (c2.f x y)), M.add_left_neg,
            M.add_comm _ M.zero, M.zero_add]
        exact hh x y⟩)

/-- Negation on `CohomExt1 G M`. -/
def cohomExt1Neg (G M : AbGrp) : CohomExt1 G M → CohomExt1 G M :=
  Quot.lift
    (fun c => cohomExt1Mk (symCocycle2Neg G M c))
    (fun c1 c2 ⟨h, h0, hh⟩ => Quot.sound ⟨fun x => M.neg (h x), by
      dsimp only; rw [h0]
      have h1 := M.add_left_neg M.zero
      rw [M.add_comm, M.zero_add] at h1
      exact h1, fun x y => by
      have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
        have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
              M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
        have h2 := congrArg (fun t => M.add t (M.neg (M.add a b))) h1
        rw [M.zero_add, M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
            M.add_comm _ M.zero, M.zero_add] at h2
        exact h2.symm
      show M.add (M.neg (c1.f x y)) (M.neg (M.neg (c2.f x y))) = _
      have h1 := congrArg M.neg (hh x y)
      dsimp only [symCocycle2Add, symCocycle2Neg] at h1
      rw [hneg_add, hneg_add, hneg_add] at h1
      exact h1⟩)

/-- Abelian group structure on `CohomExt1 G M`. -/
def cohomExt1AbGrp (G M : AbGrp) : AbGrp where
  Carrier := CohomExt1 G M
  zero := cohomExt1Zero G M
  add := cohomExt1Add G M
  neg := cohomExt1Neg G M
  add_assoc := fun a b c =>
    Quot.inductionOn a fun c1 => Quot.inductionOn b fun c2 => Quot.inductionOn c fun c3 =>
      congrArg cohomExt1Mk (by
        show symCocycle2Add G M (symCocycle2Add G M c1 c2) c3 =
             symCocycle2Add G M c1 (symCocycle2Add G M c2 c3)
        cases c1; cases c2; cases c3
        simp only [symCocycle2Add, SymCocycle2.mk.injEq]
        funext x; funext y; exact M.add_assoc _ _ _)
  zero_add := fun a =>
    Quot.inductionOn a fun c => congrArg cohomExt1Mk (by
      cases c
      simp only [symCocycle2Add, symCocycle2Zero, SymCocycle2.mk.injEq]
      funext x; funext y; exact M.zero_add _)
  add_comm := fun a b =>
    Quot.inductionOn a fun c1 => Quot.inductionOn b fun c2 => congrArg cohomExt1Mk (by
      cases c1; cases c2
      simp only [symCocycle2Add, SymCocycle2.mk.injEq]
      funext x; funext y; exact M.add_comm _ _)
  add_left_neg := fun a =>
    Quot.inductionOn a fun c => Quot.sound ⟨fun _ => M.zero, rfl, fun x y => by
      have hneg0 : M.neg M.zero = M.zero := by
        have h := M.add_left_neg M.zero
        rw [M.add_comm, M.zero_add] at h
        exact h
      show M.add (M.add (M.neg (c.f x y)) (c.f x y)) (M.neg M.zero) =
           M.add (M.add M.zero M.zero) (M.neg M.zero)
      rw [M.add_left_neg, hneg0, M.zero_add, M.zero_add]⟩

/-- Contravariant pullback of cohomology classes along `φ : G1 → G2`. -/
def cohomExt1Pullback {G1 G2 : AbGrp} (φ : AbHom G1 G2) (M : AbGrp) :
    AbHom (cohomExt1AbGrp G2 M) (cohomExt1AbGrp G1 M) where
  toFun := Quot.lift
    (fun c => cohomExt1Mk
      { f := fun x y => c.f (φ.toFun x) (φ.toFun y)
        sym := fun x y => c.sym (φ.toFun x) (φ.toFun y)
        norm_zero := fun x => by
          have h0 : φ.toFun G1.zero = G2.zero := by
            have h1 : G2.add (φ.toFun G1.zero) (φ.toFun G1.zero) = φ.toFun G1.zero := by
              rw [← φ.map_add, G1.zero_add]
            have h2 := congrArg (G2.add (G2.neg (φ.toFun G1.zero))) h1
            rw [← G2.add_assoc, G2.add_left_neg, G2.zero_add] at h2
            exact h2
          rw [h0, c.norm_zero]
        cocycle := fun x y z => by
          rw [φ.map_add, φ.map_add, c.cocycle] })
    (fun c1 c2 ⟨h, h0, hh⟩ => Quot.sound ⟨fun x => h (φ.toFun x), by
      have hφ0 : φ.toFun G1.zero = G2.zero := by
        have h1 : G2.add (φ.toFun G1.zero) (φ.toFun G1.zero) = φ.toFun G1.zero := by
          rw [← φ.map_add, G1.zero_add]
        have h2 := congrArg (G2.add (G2.neg (φ.toFun G1.zero))) h1
        rw [← G2.add_assoc, G2.add_left_neg, G2.zero_add] at h2
        exact h2
      dsimp only; rw [hφ0, h0], fun x y => by dsimp only [symCocycle2Add, symCocycle2Neg]; rw [φ.map_add]; exact hh (φ.toFun x) (φ.toFun y)⟩)
  map_add := fun a b =>
    Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl

/-- Covariant pushforward of cohomology classes along a coefficient homomorphism `ψ : M1 → M2`. -/
def cohomExt1Pushforward (G : AbGrp) {M1 M2 : AbGrp} (ψ : AbHom M1 M2) :
    AbHom (cohomExt1AbGrp G M1) (cohomExt1AbGrp G M2) where
  toFun := Quot.lift
    (fun c => cohomExt1Mk
      { f := fun x y => ψ.toFun (c.f x y)
        sym := fun x y => congrArg ψ.toFun (c.sym x y)
        norm_zero := fun x => by
          have h0 : ψ.toFun M1.zero = M2.zero := by
            have h1 : M2.add (ψ.toFun M1.zero) (ψ.toFun M1.zero) = ψ.toFun M1.zero := by
              rw [← ψ.map_add, M1.zero_add]
            have h2 := congrArg (M2.add (M2.neg (ψ.toFun M1.zero))) h1
            rw [← M2.add_assoc, M2.add_left_neg, M2.zero_add] at h2
            exact h2
          rw [c.norm_zero, h0]
        cocycle := fun x y z => by
          rw [← ψ.map_add, ← ψ.map_add, c.cocycle] })
    (fun c1 c2 ⟨h, h0, hh⟩ => Quot.sound ⟨fun x => ψ.toFun (h x), by
      have hψ0 : ψ.toFun M1.zero = M2.zero := by
        have h1 : M2.add (ψ.toFun M1.zero) (ψ.toFun M1.zero) = ψ.toFun M1.zero := by
          rw [← ψ.map_add, M1.zero_add]
        have h2 := congrArg (M2.add (M2.neg (ψ.toFun M1.zero))) h1
        rw [← M2.add_assoc, M2.add_left_neg, M2.zero_add] at h2
        exact h2
      dsimp only; rw [h0, hψ0], fun x y => by
      have hψneg : ∀ u : M1.Carrier, ψ.toFun (M1.neg u) = M2.neg (ψ.toFun u) := fun u => by
        have hψ0 : ψ.toFun M1.zero = M2.zero := by
          have h1 : M2.add (ψ.toFun M1.zero) (ψ.toFun M1.zero) = ψ.toFun M1.zero := by
            rw [← ψ.map_add, M1.zero_add]
          have h2 := congrArg (M2.add (M2.neg (ψ.toFun M1.zero))) h1
          rw [← M2.add_assoc, M2.add_left_neg, M2.zero_add] at h2
          exact h2
        have h1 : M2.add (ψ.toFun (M1.neg u)) (ψ.toFun u) = M2.zero := by
          rw [← ψ.map_add, M1.add_left_neg, hψ0]
        have h2 := congrArg (fun t => M2.add t (M2.neg (ψ.toFun u))) h1
        rw [M2.zero_add, M2.add_assoc, M2.add_comm (ψ.toFun u), M2.add_left_neg,
            M2.add_comm _ M2.zero, M2.zero_add] at h2
        exact h2
      show M2.add (ψ.toFun (c1.f x y)) (M2.neg (ψ.toFun (c2.f x y))) = _
      have h1 := congrArg ψ.toFun (hh x y)
      dsimp only [symCocycle2Add, symCocycle2Neg] at h1
      rw [ψ.map_add, hψneg, ψ.map_add, ψ.map_add, hψneg] at h1
      exact h1⟩)
  map_add := fun a b =>
    Quot.inductionOn a fun c1 => Quot.inductionOn b fun c2 => congrArg cohomExt1Mk (by
      simp only [symCocycle2Add, SymCocycle2.mk.injEq]
      funext x; funext y; exact ψ.map_add _ _)

/-- Finite cyclic group `Z / mZ` for `m > 0`. -/
def zmodAbGrp (m : Nat) (hm : 0 < m) : AbGrp where
  Carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_comm a b := Fin.ext (by dsimp only; rw [Nat.add_comm])
  add_left_neg a := Fin.ext (by
    dsimp only
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_add_mod]
    have hlt : a.val < m := a.isLt
    have heq : m - a.val + a.val = m := by omega
    rw [heq, Nat.mod_self])

/-- Canonical reduction homomorphism `Z / p^{n+1} Z → Z / p^n Z`. -/
def zmodStepProj (p : Nat) (hp : 0 < p) (n : Nat) :
    AbHom (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) where
  toFun a := ⟨a.val % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩
  map_add a b := Fin.ext (by
    dsimp only [zmodAbGrp]
    have hdvd : p ^ n ∣ p ^ (n + 1) := ⟨p, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod])

/-- The `p`-adic integers `Z_p = lim_n Z / p^n Z` as an inverse limit. -/
structure PadicInt (p : Nat) (hp : 0 < p) : Type where
  seq : (n : Nat) → (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).Carrier
  compat : ∀ n : Nat, (zmodStepProj p hp n).toFun (seq (n + 1)) = seq n

/-- Abelian group structure on `Z_p`. -/
def padicIntAbGrp (p : Nat) (hp : 0 < p) : AbGrp where
  Carrier := PadicInt p hp
  zero := ⟨fun n => (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).zero, fun n => Fin.ext (by
    dsimp only [zmodStepProj, zmodAbGrp]; exact Nat.zero_mod _)⟩
  add x y :=
    ⟨fun n => (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add (x.seq n) (y.seq n),
     fun n => by
       rw [(zmodStepProj p hp n).map_add, x.compat n, y.compat n]⟩
  neg x :=
    ⟨fun n => (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).neg (x.seq n),
     fun n => by
       have hneg : ∀ (A B : AbGrp) (f : AbHom A B) (u : A.Carrier),
           f.toFun (A.neg u) = B.neg (f.toFun u) := fun A B f u => by
         have hf0 : f.toFun A.zero = B.zero := by
           have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
             rw [← f.map_add, A.zero_add]
           have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
           rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
           exact h2
         have h1 : B.add (f.toFun (A.neg u)) (f.toFun u) = B.zero := by
           rw [← f.map_add, A.add_left_neg, hf0]
         have h2 := congrArg (fun t => B.add t (B.neg (f.toFun u))) h1
         rw [B.zero_add, B.add_assoc, B.add_comm (f.toFun u), B.add_left_neg,
             B.add_comm _ B.zero, B.zero_add] at h2
         exact h2
       rw [hneg _ _ (zmodStepProj p hp n), x.compat n]⟩
  add_assoc x y z := by
    have hext : ∀ {u v : PadicInt p hp}, u.seq = v.seq → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add_assoc _ _ _
  zero_add x := by
    have hext : ∀ {u v : PadicInt p hp}, u.seq = v.seq → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).zero_add _
  add_comm x y := by
    have hext : ∀ {u v : PadicInt p hp}, u.seq = v.seq → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add_comm _ _
  add_left_neg x := by
    have hext : ∀ {u v : PadicInt p hp}, u.seq = v.seq → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add_left_neg _

/-- Cohomological Dieudonné module `D(G) = lim_n H^2_sym(G, Z / p^n Z)` of a `p`-divisible group. -/
structure DieudonneMod (p : Nat) (G : PDivisibleGroup p) : Type where
  level : (n : Nat) → CohomExt1 G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))
  compat : ∀ n : Nat,
    (cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun (level (n + 1)) = level n

/-- Abelian group structure on `DieudonneMod p G`. -/
def dieudonneAbGrp (p : Nat) (G : PDivisibleGroup p) : AbGrp where
  Carrier := DieudonneMod p G
  zero := ⟨fun n => cohomExt1Zero G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos)), fun n =>
    congrArg cohomExt1Mk (by
      simp only [symCocycle2Zero, SymCocycle2.mk.injEq]
      funext _; funext _
      exact Fin.ext (Nat.zero_mod _))⟩
  add x y :=
    ⟨fun n => (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).add (x.level n) (y.level n),
     fun n => by
       have h1 := (cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).map_add (x.level (n + 1)) (y.level (n + 1))
       rw [x.compat n, y.compat n] at h1
       exact h1⟩
  neg x :=
    ⟨fun n => (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).neg (x.level n),
     fun n => by
       have hneg : ∀ (A B : AbGrp) (f : AbHom A B) (u : A.Carrier),
           f.toFun (A.neg u) = B.neg (f.toFun u) := fun A B f u => by
         have hf0 : f.toFun A.zero = B.zero := by
           have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
             rw [← f.map_add, A.zero_add]
           have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
           rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
           exact h2
         have h1 : B.add (f.toFun (A.neg u)) (f.toFun u) = B.zero := by
           rw [← f.map_add, A.add_left_neg, hf0]
         have h2 := congrArg (fun t => B.add t (B.neg (f.toFun u))) h1
         rw [B.zero_add, B.add_assoc, B.add_comm (f.toFun u), B.add_left_neg,
             B.add_comm _ B.zero, B.zero_add] at h2
         exact h2
       have h1 := hneg _ _ (cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)) (x.level (n + 1))
       rw [x.compat n] at h1
       exact h1⟩
  add_assoc x y z := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (cohomExt1AbGrp G.G _).add_assoc _ _ _
  zero_add x := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (cohomExt1AbGrp G.G _).zero_add _
  add_comm x y := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (cohomExt1AbGrp G.G _).add_comm _ _
  add_left_neg x := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n; exact (cohomExt1AbGrp G.G _).add_left_neg _

/-- Frobenius endomorphism `F_D` on `DieudonneMod p G` induced by pullback along `G.Frob`. -/
def dieudonneFrob (p : Nat) (G : PDivisibleGroup p) :
    AbHom (dieudonneAbGrp p G) (dieudonneAbGrp p G) where
  toFun ξ :=
    ⟨fun n => (cohomExt1Pullback G.Frob (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).toFun (ξ.level n),
     fun n => by
       have hcomm : ∀ q : CohomExt1 G.G (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos G.p_pos)),
           (cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun
             ((cohomExt1Pullback G.Frob _).toFun q) =
           (cohomExt1Pullback G.Frob _).toFun
             ((cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun q) := fun q =>
         Quot.inductionOn q fun _ => rfl
       rw [hcomm, ξ.compat n]⟩
  map_add x y := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n
    exact (cohomExt1Pullback G.Frob _).map_add (x.level n) (y.level n)

/-- Verschiebung endomorphism `V_D` on `DieudonneMod p G` induced by pullback along `G.Versch`. -/
def dieudonneVersch (p : Nat) (G : PDivisibleGroup p) :
    AbHom (dieudonneAbGrp p G) (dieudonneAbGrp p G) where
  toFun ξ :=
    ⟨fun n => (cohomExt1Pullback G.Versch (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).toFun (ξ.level n),
     fun n => by
       have hcomm : ∀ q : CohomExt1 G.G (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos G.p_pos)),
           (cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun
             ((cohomExt1Pullback G.Versch _).toFun q) =
           (cohomExt1Pullback G.Versch _).toFun
             ((cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun q) := fun q =>
         Quot.inductionOn q fun _ => rfl
       rw [hcomm, ξ.compat n]⟩
  map_add x y := by
    have hext : ∀ {u v : DieudonneMod p G}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n
    exact (cohomExt1Pullback G.Versch _).map_add (x.level n) (y.level n)

/-- Equivalence relation defining `Q_p / Z_p` as fractions `a / p^k mod 1`. -/
def qpRel (p : Nat) (x y : Nat × Nat) : Prop :=
  (x.1 * p ^ y.2) % (p ^ (x.2 + y.2)) = (y.1 * p ^ x.2) % (p ^ (x.2 + y.2))

/-- Carrier of `Q_p / Z_p`. -/
def QpModZp (p : Nat) : Type :=
  Quot (qpRel p)

/-- Abelian group structure on `Q_p / Z_p` for `p > 0`. -/
def qpModZpAbGrp (p : Nat) (hp : 0 < p) : AbGrp where
  Carrier := QpModZp p
  zero := Quot.mk (qpRel p) (0, 0)
  add :=
    Quot.lift
      (fun x => Quot.lift
        (fun y => Quot.mk (qpRel p) (x.1 * p ^ y.2 + y.1 * p ^ x.2, x.2 + y.2))
        (fun y1 y2 hy => Quot.sound (by
          show ((x.1 * p ^ y1.2 + y1.1 * p ^ x.2) * p ^ (x.2 + y2.2)) %
                p ^ (x.2 + y1.2 + (x.2 + y2.2)) =
               ((x.1 * p ^ y2.2 + y2.1 * p ^ x.2) * p ^ (x.2 + y1.2)) %
                p ^ (x.2 + y1.2 + (x.2 + y2.2))
          have hy' : (y1.1 * p ^ y2.2) % p ^ (y1.2 + y2.2) =
                     (y2.1 * p ^ y1.2) % p ^ (y1.2 + y2.2) := hy
          have hmul : ∀ (u v m k : Nat), u % m = v % m → (u * k) % (m * k) = (v * k) % (m * k) := by
            intro u v m k h
            rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]
          have hscale := hmul _ _ _ (p ^ (x.2 + x.2)) hy'
          have hexp : p ^ (y1.2 + y2.2) * p ^ (x.2 + x.2) = p ^ (x.2 + y1.2 + (x.2 + y2.2)) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hexp] at hscale
          have hl : (x.1 * p ^ y1.2 + y1.1 * p ^ x.2) * p ^ (x.2 + y2.2) =
                    x.1 * p ^ (x.2 + y1.2 + y2.2) + y1.1 * p ^ y2.2 * p ^ (x.2 + x.2) := by
            rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
                Nat.mul_assoc, ← Nat.pow_add]
            congr 1
            · congr 1; congr 1; omega
            · congr 1; congr 1; omega
          have hr : (x.1 * p ^ y2.2 + y2.1 * p ^ x.2) * p ^ (x.2 + y1.2) =
                    x.1 * p ^ (x.2 + y1.2 + y2.2) + y2.1 * p ^ y1.2 * p ^ (x.2 + x.2) := by
            rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
                Nat.mul_assoc, ← Nat.pow_add]
            congr 1
            · congr 1; congr 1; omega
            · congr 1; congr 1; omega
          rw [hl, hr, Nat.add_mod, hscale, ← Nat.add_mod])))
      (fun x1 x2 hx => funext fun qy => Quot.inductionOn qy fun y => Quot.sound (by
        show ((x1.1 * p ^ y.2 + y.1 * p ^ x1.2) * p ^ (x2.2 + y.2)) %
              p ^ (x1.2 + y.2 + (x2.2 + y.2)) =
             ((x2.1 * p ^ y.2 + y.1 * p ^ x2.2) * p ^ (x1.2 + y.2)) %
              p ^ (x1.2 + y.2 + (x2.2 + y.2))
        have hx' : (x1.1 * p ^ x2.2) % p ^ (x1.2 + x2.2) =
                   (x2.1 * p ^ x1.2) % p ^ (x1.2 + x2.2) := hx
        have hmul : ∀ (u v m k : Nat), u % m = v % m → (u * k) % (m * k) = (v * k) % (m * k) := by
          intro u v m k h
          rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]
        have hscale := hmul _ _ _ (p ^ (y.2 + y.2)) hx'
        have hexp : p ^ (x1.2 + x2.2) * p ^ (y.2 + y.2) = p ^ (x1.2 + y.2 + (x2.2 + y.2)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hexp] at hscale
        have hl : (x1.1 * p ^ y.2 + y.1 * p ^ x1.2) * p ^ (x2.2 + y.2) =
                  x1.1 * p ^ x2.2 * p ^ (y.2 + y.2) + y.1 * p ^ (x1.2 + x2.2 + y.2) := by
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
              Nat.mul_assoc, ← Nat.pow_add]
          congr 1
          · congr 1; congr 1; omega
          · congr 1; congr 1; omega
        have hr : (x2.1 * p ^ y.2 + y.1 * p ^ x2.2) * p ^ (x1.2 + y.2) =
                  x2.1 * p ^ x1.2 * p ^ (y.2 + y.2) + y.1 * p ^ (x1.2 + x2.2 + y.2) := by
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
              Nat.mul_assoc, ← Nat.pow_add]
          congr 1
          · congr 1; congr 1; omega
          · congr 1; congr 1; omega
        rw [hl, hr, Nat.add_mod, hscale, ← Nat.add_mod]))
  neg :=
    Quot.lift
      (fun x => Quot.mk (qpRel p) (p ^ x.2 - x.1 % p ^ x.2, x.2))
      (fun x1 x2 hx => Quot.sound (by
        show ((p ^ x1.2 - x1.1 % p ^ x1.2) * p ^ x2.2) % p ^ (x1.2 + x2.2) =
             ((p ^ x2.2 - x2.1 % p ^ x2.2) * p ^ x1.2) % p ^ (x1.2 + x2.2)
        have hx' : (x1.1 * p ^ x2.2) % p ^ (x1.2 + x2.2) =
                   (x2.1 * p ^ x1.2) % p ^ (x1.2 + x2.2) := hx
        have hlt1 : x1.1 % p ^ x1.2 < p ^ x1.2 := Nat.mod_lt _ (Nat.pow_pos hp)
        have hlt2 : x2.1 % p ^ x2.2 < p ^ x2.2 := Nat.mod_lt _ (Nat.pow_pos hp)
        have hm1 : (x1.1 % p ^ x1.2) * p ^ x2.2 = (x1.1 * p ^ x2.2) % p ^ (x1.2 + x2.2) := by
          rw [Nat.pow_add, Nat.mul_mod_mul_right]
        have hm2 : (x2.1 % p ^ x2.2) * p ^ x1.2 = (x2.1 * p ^ x1.2) % p ^ (x1.2 + x2.2) := by
          rw [Nat.add_comm x1.2 x2.2, Nat.pow_add, Nat.mul_mod_mul_right]
        rw [Nat.sub_mul, Nat.sub_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm x2.2 x1.2,
            hm1, hm2, hx']))
  add_assoc := fun a b c =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
      Quot.sound (by
        show (((x.1 * p ^ y.2 + y.1 * p ^ x.2) * p ^ z.2 + z.1 * p ^ (x.2 + y.2)) * p ^ (x.2 + (y.2 + z.2))) %
              p ^ (x.2 + y.2 + z.2 + (x.2 + (y.2 + z.2))) =
             ((x.1 * p ^ (y.2 + z.2) + (y.1 * p ^ z.2 + z.1 * p ^ y.2) * p ^ x.2) * p ^ (x.2 + y.2 + z.2)) %
              p ^ (x.2 + y.2 + z.2 + (x.2 + (y.2 + z.2)))
        have hsum : (x.1 * p ^ y.2 + y.1 * p ^ x.2) * p ^ z.2 + z.1 * p ^ (x.2 + y.2) =
                    x.1 * p ^ (y.2 + z.2) + (y.1 * p ^ z.2 + z.1 * p ^ y.2) * p ^ x.2 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
              Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
          congr 1; congr 1
          · congr 1; congr 1; omega
          · congr 1; congr 1; omega
        have heq : x.2 + (y.2 + z.2) = x.2 + y.2 + z.2 := by omega
        rw [hsum, heq])
  zero_add := fun a =>
    Quot.inductionOn a fun x => Quot.sound (by
      show ((0 * p ^ x.2 + x.1 * p ^ 0) * p ^ x.2) % p ^ (0 + x.2 + x.2) =
           (x.1 * p ^ (0 + x.2)) % p ^ (0 + x.2 + x.2)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one])
  add_comm := fun a b =>
    Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.sound (by
      show ((x.1 * p ^ y.2 + y.1 * p ^ x.2) * p ^ (y.2 + x.2)) % p ^ (x.2 + y.2 + (y.2 + x.2)) =
           ((y.1 * p ^ x.2 + x.1 * p ^ y.2) * p ^ (x.2 + y.2)) % p ^ (x.2 + y.2 + (y.2 + x.2))
      rw [Nat.add_comm (x.1 * p ^ y.2), Nat.add_comm y.2 x.2])
  add_left_neg := fun a =>
    Quot.inductionOn a fun x => Quot.sound (by
      show (((p ^ x.2 - x.1 % p ^ x.2) * p ^ x.2 + x.1 * p ^ x.2) * p ^ 0) % p ^ (x.2 + x.2 + 0) =
           (0 * p ^ (x.2 + x.2)) % p ^ (x.2 + x.2 + 0)
      simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
      have hdiv : p ^ (x.2 + x.2) ∣ (p ^ x.2 - x.1 % p ^ x.2) * p ^ x.2 + x.1 * p ^ x.2 := by
        have hlt : x.1 % p ^ x.2 ≤ p ^ x.2 := Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos hp))
        have h1 : (p ^ x.2 - x.1 % p ^ x.2) + x.1 = p ^ x.2 * (x.1 / p ^ x.2 + 1) := by
          have hdm := Nat.div_add_mod x.1 (p ^ x.2)
          rw [Nat.mul_add, Nat.mul_one]; omega
        refine ⟨x.1 / p ^ x.2 + 1, ?_⟩
        rw [← Nat.add_mul, h1, Nat.pow_add, Nat.mul_right_comm]
      rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_mod])

/-- Identity endomorphism of an abelian group. -/
def abHomId (A : AbGrp) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Scalar multiplication endomorphism `x ↦ n • x` of an abelian group. -/
def abHomNsmul (A : AbGrp) (n : Nat) : AbHom A A where
  toFun x := A.nsmul n x
  map_add x y := by
    induction n with
    | zero => exact (A.zero_add A.zero).symm
    | succ k ih =>
      simp only [AbGrp.nsmul]
      rw [ih]
      have h4 : ∀ a b c d : A.Carrier,
          A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := fun a b c d => by
        rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
      exact h4 x y (A.nsmul k x) (A.nsmul k y)

/-- The constant étale `p`-divisible group `Q_p / Z_p` (slope 0: `F = id`, `V = p`). -/
def qpModZpPDiv (p : Nat) (hp : 0 < p) : PDivisibleGroup p where
  G := qpModZpAbGrp p hp
  p_pos := hp
  divisible := fun q => Quot.inductionOn q fun x => ⟨Quot.mk (qpRel p) (x.1, x.2 + 1), by
    have hnsmul : ∀ (m : Nat) (u : Nat × Nat),
        (qpModZpAbGrp p hp).nsmul m (Quot.mk (qpRel p) u) = Quot.mk (qpRel p) (m * u.1, u.2) := by
      intro m u
      induction m with
      | zero =>
        exact Quot.sound (by
          show (0 * p ^ u.2) % p ^ (0 + u.2) = (0 * u.1 * p ^ 0) % p ^ (0 + u.2)
          simp only [Nat.zero_mul])
      | succ k ih =>
        simp only [AbGrp.nsmul]
        rw [ih]
        exact Quot.sound (by
          show ((u.1 * p ^ u.2 + k * u.1 * p ^ u.2) * p ^ u.2) % p ^ (u.2 + u.2 + u.2) =
               ((k + 1) * u.1 * p ^ (u.2 + u.2)) % p ^ (u.2 + u.2 + u.2)
          rw [Nat.add_mul k 1 u.1, Nat.one_mul, Nat.add_comm (k * u.1) u.1,
              Nat.add_mul, Nat.add_mul,
              Nat.mul_assoc u.1 (p ^ u.2) (p ^ u.2), ← Nat.pow_add,
              Nat.mul_assoc (k * u.1) (p ^ u.2) (p ^ u.2), ← Nat.pow_add])
    rw [hnsmul]
    exact Quot.sound (by
      show (p * x.1 * p ^ x.2) % p ^ (x.2 + 1 + x.2) =
           (x.1 * p ^ (x.2 + 1)) % p ^ (x.2 + 1 + x.2)
      rw [Nat.pow_succ, Nat.mul_comm p x.1, Nat.mul_assoc, Nat.mul_comm p (p ^ x.2)])⟩
  torsion := fun q => Quot.inductionOn q fun x => ⟨x.2, by
    have hnsmul : ∀ (m : Nat) (u : Nat × Nat),
        (qpModZpAbGrp p hp).nsmul m (Quot.mk (qpRel p) u) = Quot.mk (qpRel p) (m * u.1, u.2) := by
      intro m u
      induction m with
      | zero =>
        exact Quot.sound (by
          show (0 * p ^ u.2) % p ^ (0 + u.2) = (0 * u.1 * p ^ 0) % p ^ (0 + u.2)
          simp only [Nat.zero_mul])
      | succ k ih =>
        simp only [AbGrp.nsmul]
        rw [ih]
        exact Quot.sound (by
          show ((u.1 * p ^ u.2 + k * u.1 * p ^ u.2) * p ^ u.2) % p ^ (u.2 + u.2 + u.2) =
               ((k + 1) * u.1 * p ^ (u.2 + u.2)) % p ^ (u.2 + u.2 + u.2)
          rw [Nat.add_mul k 1 u.1, Nat.one_mul, Nat.add_comm (k * u.1) u.1,
              Nat.add_mul, Nat.add_mul,
              Nat.mul_assoc u.1 (p ^ u.2) (p ^ u.2), ← Nat.pow_add,
              Nat.mul_assoc (k * u.1) (p ^ u.2) (p ^ u.2), ← Nat.pow_add])
    rw [hnsmul]
    exact Quot.sound (by
      show (p ^ x.2 * x.1 * p ^ 0) % p ^ (x.2 + 0) = (0 * p ^ x.2) % p ^ (x.2 + 0)
      simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mul_mod_right, Nat.zero_mod])⟩
  Frob := abHomId (qpModZpAbGrp p hp)
  Versch := abHomNsmul (qpModZpAbGrp p hp) p
  frob_versch _ := rfl
  versch_frob _ := rfl

/-- The multiplicative `p`-divisible group `μ_{p^∞}` (Cartier dual of `Q_p / Z_p`, slope 1: `F = p`, `V = id`). -/
def muPInftyPDiv (p : Nat) (hp : 0 < p) : PDivisibleGroup p where
  G := qpModZpAbGrp p hp
  p_pos := hp
  divisible := (qpModZpPDiv p hp).divisible
  torsion := (qpModZpPDiv p hp).torsion
  Frob := abHomNsmul (qpModZpAbGrp p hp) p
  Versch := abHomId (qpModZpAbGrp p hp)
  frob_versch _ := rfl
  versch_frob _ := rfl

/--
Main theorem for `mo-235186` (*Is the Dieudonné module actually a cohomology group?*):
1. **Vanishing of `H^0 = Hom`**: For every `p`-divisible group `G` and every `p^n`-torsion
   abelian group `M` (in particular every crystalline coefficient ring `Z/p^n Z`), every
   homomorphism `G → M` is identically zero.
2. **Cohomological `F`-crystal structure on `D(G) = lim_n H^2_sym(G, Z/p^n Z)`**: For every
   `p`-divisible group `G`, the Frobenius `F_D` and Verschiebung `V_D` induced on the inverse
   limit of cohomology groups `DieudonneMod p G` satisfy `F_D ∘ V_D = p` and `V_D ∘ F_D = p`.
3. **Exactness of the cohomological Dieudonné functor**: For every short exact sequence
   `0 → A --f--> B --g--> C → 0` of `p`-divisible groups admitting a set-theoretic section
   `s : C → B` (`g ∘ s = id`) and every `p^n`-torsion coefficient group `M`, the induced
   cohomology sequence `0 → CohomExt1 C M --g^*--> CohomExt1 B M --f^*--> CohomExt1 A M`
   is exact (injective at `CohomExt1 C M` and `im(g^*) = ker(f^*)` at `CohomExt1 B M`).
4. **Explicit non-trivial realization on `Q_p / Z_p` and `μ_{p^∞}`**: For every `p ≥ 2`:
   - At every level `n`, `CohomExt1 (Q_p / Z_p) (Z / p^n Z) ≃ Z / p^n Z` as abelian groups.
   - In the inverse limit, `DieudonneMod p (qpModZpPDiv p _) ≃ Z_p` with `F_D = id`, `V_D = p`
     (slope 0) and `DieudonneMod p (muPInftyPDiv p _) ≃ Z_p` with `F_D = p`, `V_D = id`
     (slope 1), and `Z_p` is non-trivial (`∃ z : PadicInt p _, z ≠ 0`).
-/
theorem main :
    (∀ (p : Nat) (G : PDivisibleGroup p) (M : AbGrp) (n : Nat),
      (∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) →
      ∀ (f : AbHom G.G M) (x : G.G.Carrier), f.toFun x = M.zero) ∧
    (∀ (p : Nat) (G : PDivisibleGroup p) (ξ : DieudonneMod p G),
      (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun ξ) =
        (dieudonneAbGrp p G).nsmul p ξ ∧
      (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun ξ) =
        (dieudonneAbGrp p G).nsmul p ξ) ∧
    (∀ (p : Nat) (A B C : PDivisibleGroup p)
      (f : AbHom A.G B.G) (g : AbHom B.G C.G),
      IsShortExact f g →
      (∃ s : C.G.Carrier → B.G.Carrier, ∀ c, g.toFun (s c) = c) →
      ∀ (M : AbGrp) (n : Nat),
      (∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) →
      (∀ x y : CohomExt1 C.G M,
        (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y → x = y) ∧
      (∀ y : CohomExt1 B.G M,
        (cohomExt1Pullback f M).toFun y = cohomExt1Zero A.G M ↔
        ∃ x : CohomExt1 C.G M, (cohomExt1Pullback g M).toFun x = y)) ∧
    (∀ (p : Nat) (hp : 2 ≤ p),
      let hp0 : 0 < p := by omega
      (∀ n : Nat,
        ∃ (φ : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
                     (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
          (ψ : AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp0))
                     (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))),
          (∀ x, ψ.toFun (φ.toFun x) = x) ∧ (∀ y, φ.toFun (ψ.toFun y) = y)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (qpModZpPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (qpModZpPDiv p hp0)).toFun x = x) ∧
        (∀ x, (dieudonneVersch p (qpModZpPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (qpModZpPDiv p hp0)).nsmul p x)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (muPInftyPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (muPInftyPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (muPInftyPDiv p hp0)).nsmul p x) ∧
        (∀ x, (dieudonneVersch p (muPInftyPDiv p hp0)).toFun x = x)) ∧
      (∃ z : PadicInt p hp0, z ≠ (padicIntAbGrp p hp0).zero)) := by
  sorry

end OMA.S_mo_235186
