import Mathlib.Algebra.Ring.Defs

/-!
# Geometric Interpretation of H^i(Aut(X_0), R) on a Universal Deformation Ring (MO 290977)

Let `G = Aut(X_0)` be a finite automorphism group acting by ring automorphisms on a
universal deformation ring `R`. Geometrically, the group cohomology `H^i(G, R)` is the
coherent sheaf cohomology `H^i([Spec(R) / G], O)` of the quotient stack `[Spec(R) / G]`.

We formalize this over an arbitrary associative ring `R` and finite group `G` on `Fin n`
using the homogeneous bar cochain complex `C^k(G, R) = Map_G(G^{k+1}, R)`:
1. Cochain complex law (`d^{k+1} ∘ d^k = 0`), preservation of `G`-equivariance,
   identification of `H^0(G, R)` with the coarse moduli invariant ring `R^G`, and
   properties of the Reynolds projection `ρ(r) = |G|^{-1} ∑_{g ∈ G} g • r` when `|G| ∈ R×`.
2. Tame automorphism vanishing: when `|G|` is invertible in `R` (the quotient stack map
   `[Spec(R) / G] -> Spec(R^G)` is cohomologically acyclic), every higher group cohomology
   group `H^{k+1}(G, R)` vanishes (`k ≥ 0`) via an explicit `G`-equivariant contracting homotopy.
3. Deformation-theoretic obstruction interpretation of `H^1(G, I)`: for any `G`-invariant
   ideal/subgroup `I ⊆ R` and any element `r ∈ R` whose residue class in `R/I` is `G`-invariant,
   `r mod I` lifts to a `G`-invariant element of `R` if and only if its connecting 1-cocycle
   `δ(r)(g_0, g_1) = g_1 • r - g_0 • r` vanishes in `H^1(G, I)`.
4. Wild characteristic non-vanishing: for every `p ≥ 2` and every non-zero ring `R` with
   `(p : R) = 0`, the cyclic group `C_p` acting trivially on `R` has a non-coboundary
   1-cocycle (`H^1(C_p, R) ≠ 0`), contrasting sharply with the tame vanishing theorem.
-/

namespace OMA.S_mo_290977

/-- Finite sum over `Fin m` in an associative ring `R`. -/
def finSum {R : Type*} [Ring R] : {m : Nat} → (Fin m → R) → R
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Alternating finite sum `∑_{j : Fin m} (-1)^j f(j)`. -/
def altFinSum {R : Type*} [Ring R] {m : Nat} (f : Fin m → R) : R :=
  finSum (fun j : Fin m => if j.val % 2 = 0 then f j else -(f j))

/-- A finite group structure on `Fin n`. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- An action of a finite group `G` by ring automorphisms on `R`. -/
structure GAction {n : Nat} (G : FinGroup n) (R : Type*) [Ring R] where
  smul : Fin n → R → R
  smul_one : ∀ r, smul G.one r = r
  smul_mul : ∀ g h r, smul (G.mul g h) r = smul g (smul h r)
  smul_add : ∀ g r s, smul g (r + s) = smul g r + smul g s
  smul_zero : ∀ g, smul g 0 = 0
  smul_neg : ∀ g r, smul g (-r) = -(smul g r)
  smul_ring_mul : ∀ g r s, smul g (r * s) = smul g r * smul g s

/-- Homogeneous `k`-cochains `G^{k+1} → R`. -/
abbrev HomogCochain (n k : Nat) (R : Type*) := (Fin (k + 1) → Fin n) → R

/-- `G`-equivariance of a homogeneous `k`-cochain. -/
def IsEquiv {n k : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (f : HomogCochain n k R) : Prop :=
  ∀ (g : Fin n) (x : Fin (k + 1) → Fin n),
    f (fun i => G.mul g (x i)) = act.smul g (f x)

/-- Face map omitting coordinate `j`. -/
def face {n k : Nat} (j : Fin (k + 2)) (x : Fin (k + 2) → Fin n) : Fin (k + 1) → Fin n :=
  fun i => x (if i.val < j.val then i.castSucc else i.succ)

/-- Homogeneous coboundary differential `d^k : C^k(G, R) → C^{k+1}(G, R)`. -/
def diff {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) : HomogCochain n (k + 1) R :=
  fun x => altFinSum (fun j : Fin (k + 2) => f (face j x))

/-- Reynolds averaging operator `ρ(r) = invN * ∑_{g ∈ G} g • r`. -/
def reynolds {n : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (invN : R) (r : R) : R :=
  invN * finSum (fun g : Fin n => act.smul g r)

/-- Connecting 1-cocycle `δ(r)(g_0, g_1) = g_1 • r - g_0 • r` attached to `r ∈ R`. -/
def connectingCocycle {n : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (r : R) : HomogCochain n 1 R :=
  fun x => act.smul (x ⟨1, by omega⟩) r - act.smul (x ⟨0, by omega⟩) r

/-- The cyclic group `C_p = Z / pZ` on `Fin p` (for `p ≥ 2`). -/
def cyclicGroup (p : Nat) (hp : 2 ≤ p) : FinGroup p where
  mul a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  one := ⟨0, by omega⟩
  inv a := ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩
  mul_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_left_inv a := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- The trivial `G`-action on any ring `R`. -/
def trivialAction {n : Nat} (G : FinGroup n) (R : Type*) [Ring R] : GAction G R where
  smul _ r := r
  smul_one _ := rfl
  smul_mul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl
  smul_neg _ _ := rfl
  smul_ring_mul _ _ _ := rfl

theorem main :
    (∀ {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R),
      (∀ (k : Nat) (f : HomogCochain n k R),
        (IsEquiv act f → IsEquiv act (diff f)) ∧
        diff (diff f) = fun _ => 0) ∧
      (∀ f : HomogCochain n 0 R,
        (IsEquiv act f ∧ diff f = fun _ => 0) ↔
          ∃ r : R, (∀ g, act.smul g r = r) ∧ f = fun _ => r) ∧
      (∀ invN : R, invN * (n : R) = 1 → (∀ g, act.smul g invN = invN) →
        ∀ r : R,
          (∀ g, act.smul g (reynolds act invN r) = reynolds act invN r) ∧
          ((∀ g, act.smul g r = r) → reynolds act invN r = r))) ∧
    (∀ {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
      (invN : R), invN * (n : R) = 1 → (∀ g, act.smul g invN = invN) →
      ∀ (k : Nat) (f : HomogCochain n (k + 1) R),
        IsEquiv act f → diff f = (fun _ => 0) →
        ∃ h : HomogCochain n k R, IsEquiv act h ∧ diff h = f) ∧
    (∀ {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
      (I : R → Prop),
      I 0 → (∀ a b, I a → I b → I (a + b)) → (∀ a, I a → I (-a)) →
      (∀ g a, I a → I (act.smul g a)) →
      ∀ r : R, (∀ g, I (act.smul g r - r)) →
        IsEquiv act (connectingCocycle act r) ∧
        diff (connectingCocycle act r) = (fun _ => 0) ∧
        (∀ x, I (connectingCocycle act r x)) ∧
        ((∃ r' : R, I (r' - r) ∧ ∀ g, act.smul g r' = r') ↔
          ∃ b : HomogCochain n 0 R,
            IsEquiv act b ∧ (∀ x, I (b x)) ∧ diff b = connectingCocycle act r)) ∧
    (∀ (p : Nat) (hp : 2 ≤ p) {R : Type*} [Ring R],
      (p : R) = 0 → (1 : R) ≠ 0 →
      let G := cyclicGroup p hp
      let act := trivialAction G R
      ∃ c : HomogCochain p 1 R,
        IsEquiv act c ∧ diff c = (fun _ => 0) ∧
        ∀ b : HomogCochain p 0 R, IsEquiv act b → diff b ≠ c) := by
  sorry

end OMA.S_mo_290977
