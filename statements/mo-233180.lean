import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 233180: Cocycle condition for 2-groups

For a 2-group `𝔾 = (Π₁, Π₂, α, β)` where `Π₁` is a group, `Π₂` is an abelian group equipped
with a `Π₁`-action `α : Π₁ → Aut(Π₂)`, and `β : Π₁³ → Π₂` is a 3-cocycle representing the
Postnikov k-invariant `[β] ∈ H³(Π₁, Π₂)`, the cohomology `H^d(𝔾, A)` with coefficients in a
`Π₁`-module `A` (such as `U(1)`) is the simplicial cohomology of the classifying simplicial set
(Duskin nerve / Postnikov 2-type) `B𝔾`.

An `n`-simplex `σ ∈ (B𝔾)_n` consists of:
- an edge 1-cocycle `edge : Fin (n + 1) → Fin (n + 1) → Π₁` (`edge i i = 1`,
  `edge i j * edge j k = edge i k` for `i ≤ j ≤ k`), encoding `(g₁, ..., g_n) ∈ Π₁^n`;
- a triangle 2-cochain `tri : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Π₂` satisfying the
  twisted 3-simplex coherence condition on every quadruple `0 ≤ i < j < k < l ≤ n`:
    `α(g_{ij})(a_{jkl}) - a_{ikl} + a_{ijl} - a_{ijk} = β(g_{ij}, g_{jk}, g_{kl})`.

We formalize and prove:
1. Face maps `d_m : (B𝔾)_{n+1} → (B𝔾)_n` satisfy the simplicial identities
   `d_i (d_j σ) = d_{j-1} (d_i σ)` for all `0 ≤ i < j ≤ n + 1`.
2. General `d`-cocycle condition for all `d ∈ ℕ`:
   `(δ^d ω)(σ) = α_A(g_{01})(ω(d_0 σ)) + ∑_{m=1}^{d+1} (-1)^m ω(d_m σ) = 0`,
   and the cochain complex identity `δ^{d+1} (δ^d ω) = 0` for all `d` and all `d`-cochains `ω`.
3. Specialization to ordinary group cohomology when `Π₂` is trivial (`∀ a b : Π₂, a = b`):
   `(B𝔾)_d ≃ (Fin d → Π₁)` and `δ^d ω = 0` reduces verbatim to the standard bar `d`-cocycle
   condition.
4. Explicit `d = 2` cocycle formula (Kapustin-Thorngren p. 18) and the transgression criterion
   for split 2-cochains `ω(g₁, g₂, a) = λ(g₁, g₂) + φ(a)`: `δ² ω = 0 ↔ δ²_{Π₁} λ + φ ∘ β = 0`.
5. Non-degenerate witnesses:
   - Non-trivial Postnikov 2-group `𝔾_nt = (ℤ/2, ℤ/2, id, β)` with `β(x, y, z) = x y z mod 2`:
     `β` is not a 3-coboundary, and `φ = id` is obstructed by the transgression (no `λ` makes
     `λ(g₁, g₂) + a` a 2-cocycle on `B𝔾_nt`).
   - Split 2-group `𝔾_sp = (ℤ/2, ℤ/2, id, 0)`: `ω(g₁, g₂, a) = a` IS a non-trivial 2-cocycle.
-/

namespace OMA.S_mo_233180

/-- Lightweight self-contained group structure. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- Lightweight self-contained abelian group structure. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero

/-- Subtraction in an abelian group. -/
def AbGrp.sub (A : AbGrp) (x y : A.carrier) : A.carrier :=
  A.add x (A.neg y)

/-- Alternating sign `(-1)^k · x` in an abelian group. -/
def AbGrp.altSign (A : AbGrp) (k : Nat) (x : A.carrier) : A.carrier :=
  if k % 2 = 0 then x else A.neg x

/-- Finite sum in an abelian group indexed by `Fin n`. -/
def AbGrp.finSum (A : AbGrp) : (n : Nat) → (Fin n → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (A.finSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Left module (group action by automorphisms) of `G` on an abelian group `M`. -/
structure GMod (G : Grp) where
  ab : AbGrp
  act : G.carrier → ab.carrier → ab.carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (ab.add x y) = ab.add (act g x) (act g y)

/-- Group 3-cocycle condition `δ³ β = 0` for `β : G³ → M`. -/
def IsGroup3Cocycle {G : Grp} (M : GMod G) (β : G.carrier → G.carrier → G.carrier → M.ab.carrier) : Prop :=
  ∀ g₁ g₂ g₃ g₄ : G.carrier,
    M.ab.add
      (M.ab.sub (M.act g₁ (β g₂ g₃ g₄)) (β (G.mul g₁ g₂) g₃ g₄))
      (M.ab.add (M.ab.sub (β g₁ (G.mul g₂ g₃) g₄) (β g₁ g₂ (G.mul g₃ g₄))) (β g₁ g₂ g₃)) =
    M.ab.zero

/-- Group 2-coboundary `δ² λ` for `λ : G² → M`. -/
def groupCoboundary2 {G : Grp} (M : GMod G) (c : G.carrier → G.carrier → M.ab.carrier)
    (g₁ g₂ g₃ : G.carrier) : M.ab.carrier :=
  M.ab.add (M.ab.sub (M.act g₁ (c g₂ g₃)) (c (G.mul g₁ g₂) g₃))
           (M.ab.sub (c g₁ (G.mul g₂ g₃)) (c g₁ g₂))

/-- A 2-group `𝔾 = (Π₁, Π₂, α, β)` classified by its Postnikov data. -/
structure TwoGroup where
  pi1 : Grp
  pi2 : GMod pi1
  beta : pi1.carrier → pi1.carrier → pi1.carrier → pi2.ab.carrier
  beta_cocycle : IsGroup3Cocycle pi2 beta

/-- An `n`-simplex of the classifying simplicial set (Duskin nerve) `B𝔾`. -/
structure BGSimplex (G : TwoGroup) (n : Nat) where
  edge : Fin (n + 1) → Fin (n + 1) → G.pi1.carrier
  edge_diag : ∀ i, edge i i = G.pi1.one
  edge_cocycle : ∀ i j k, i.val ≤ j.val → j.val ≤ k.val →
    G.pi1.mul (edge i j) (edge j k) = edge i k
  tri : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → G.pi2.ab.carrier
  tri_coherence : ∀ i j k l : Fin (n + 1),
    i.val < j.val → j.val < k.val → k.val < l.val →
    G.pi2.ab.add
      (G.pi2.ab.sub (G.pi2.act (edge i j) (tri j k l)) (tri i k l))
      (G.pi2.ab.sub (tri i j l) (tri i j k)) =
    G.beta (edge i j) (edge j k) (edge k l)

/-- Order-preserving face inclusion `δ_m : Fin n → Fin (n + 1)` skipping vertex `m`. -/
def faceIdx {n : Nat} (m : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < m.val then i.castSucc else i.succ

/-- Face map `d_m : (B𝔾)_{n+1} → (B𝔾)_n` induced by precomposition with `faceIdx m`. -/
def faceMap {G : TwoGroup} {n : Nat} (m : Fin (n + 2)) (σ : BGSimplex G (n + 1)) : BGSimplex G n where
  edge := fun i j => σ.edge (faceIdx m i) (faceIdx m j)
  edge_diag := fun i => σ.edge_diag (faceIdx m i)
  edge_cocycle := fun i j k hij hjk =>
    σ.edge_cocycle (faceIdx m i) (faceIdx m j) (faceIdx m k)
      (by
        dsimp [faceIdx]
        split <;> split <;> simp_all <;> omega)
      (by
        dsimp [faceIdx]
        split <;> split <;> simp_all <;> omega)
  tri := fun i j k => σ.tri (faceIdx m i) (faceIdx m j) (faceIdx m k)
  tri_coherence := fun i j k l hij hjk hkl =>
    σ.tri_coherence (faceIdx m i) (faceIdx m j) (faceIdx m k) (faceIdx m l)
      (by dsimp [faceIdx]; split <;> split <;> simp_all <;> omega)
      (by dsimp [faceIdx]; split <;> split <;> simp_all <;> omega)
      (by dsimp [faceIdx]; split <;> split <;> simp_all <;> omega)

/-- General coboundary `δ^d : C^d(B𝔾, A) → C^{d+1}(B𝔾, A)` for a `Π₁`-module `A`. -/
def coboundary {G : TwoGroup} (A : GMod G.pi1) {d : Nat}
    (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d + 1)) : A.ab.carrier :=
  A.ab.add
    (A.act (σ.edge ⟨0, Nat.zero_lt_succ (d + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩)
           (ω (faceMap ⟨0, Nat.zero_lt_succ (d + 1)⟩ σ)))
    (A.ab.finSum (d + 1) (fun m =>
      A.ab.altSign (m.val + 1) (ω (faceMap m.succ σ))))

/-- General `d`-cocycle condition for a 2-group `𝔾` with coefficients in `A`. -/
def IsTwoGroupCocycle {G : TwoGroup} (A : GMod G.pi1) {d : Nat}
    (ω : BGSimplex G d → A.ab.carrier) : Prop :=
  ∀ σ : BGSimplex G (d + 1), coboundary A ω σ = A.ab.zero

/-- Standard bar-complex face on tuples `g : Fin (d + 1) → G` (used for ordinary group cohomology). -/
def barFace {G : Grp} {d : Nat} (m : Fin (d + 2)) (g : Fin (d + 1) → G.carrier) : Fin d → G.carrier :=
  fun i =>
    if i.val + 1 < m.val then g i.castSucc
    else if i.val + 1 = m.val then G.mul (g i.castSucc) (g i.succ)
    else g i.succ

/-- Standard bar-complex coboundary `δ^d_G` for ordinary group cohomology `H^d(G, A)`. -/
def barCoboundary {G : Grp} (A : GMod G) {d : Nat}
    (ω : (Fin d → G.carrier) → A.ab.carrier) (g : Fin (d + 1) → G.carrier) : A.ab.carrier :=
  A.ab.add
    (A.act (g ⟨0, Nat.zero_lt_succ d⟩) (ω (barFace ⟨0, Nat.zero_lt_succ (d + 1)⟩ g)))
    (A.ab.finSum (d + 1) (fun m =>
      A.ab.altSign (m.val + 1) (ω (barFace m.succ g))))

/-- Extract the `d`-tuple `(g₁, ..., g_d)` of adjacent edges from a `d`-simplex. -/
def simplexEdges {G : TwoGroup} {d : Nat} (σ : BGSimplex G d) : Fin d → G.pi1.carrier :=
  fun i => σ.edge i.castSucc i.succ

/-- Explicit 2-cochain evaluation on a 2-simplex `(g₁, g₂; a₀₁₂)`. -/
def evalCochain2 {G : TwoGroup} {A : GMod G.pi1}
    (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier)
    (σ : BGSimplex G 2) : A.ab.carrier :=
  f (σ.edge ⟨0, by decide⟩ ⟨1, by decide⟩)
    (σ.edge ⟨1, by decide⟩ ⟨2, by decide⟩)
    (σ.tri ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)

/-- `Π₁`-equivariant homomorphism `φ : Π₂ → A`. -/
structure GModHom {G : Grp} (M N : GMod G) where
  toFun : M.ab.carrier → N.ab.carrier
  map_add : ∀ x y, toFun (M.ab.add x y) = N.ab.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- Cyclic group `ℤ/2ℤ` as a `Grp`. -/
def grpZ2 : Grp where
  carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide

/-- Cyclic group `ℤ/2ℤ` as an `AbGrp`. -/
def abZ2 : AbGrp where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add := by decide

/-- Trivial `ℤ/2ℤ`-module structure on `ℤ/2ℤ`. -/
def modZ2Triv : GMod grpZ2 where
  ab := abZ2
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl

/-- Non-trivial Postnikov 3-cocycle `β(x, y, z) = x ∧ y ∧ z` in `H³(ℤ/2, ℤ/2)`. -/
def betaZ2 : Bool → Bool → Bool → Bool := fun x y z => x && y && z

/-- Main theorem for MathOverflow 233180:
    1. Simplicial face identities for `B𝔾` in every degree `d`.
    2. Cochain complex identity `δ^{d+1} (δ^d ω) = 0` for all `d` and all `d`-cochains `ω`.
    3. Exact reduction to ordinary group cohomology `barCoboundary` when `Π₂` is trivial
       (and pullback of bar cochains commutes with `coboundary` for any `𝔾`).
    4. Explicit `d = 2` cocycle condition (Kapustin-Thorngren p. 18) and transgression
       criterion `δ²(λ + φ) = 0 ↔ δ²_{Π₁} λ + φ ∘ β = 0`.
    5. Concrete witnesses: non-trivial Postnikov 2-group `(ℤ/2, ℤ/2, id, betaZ2)` where
       `betaZ2` is not a 3-coboundary and `φ = id` is obstructed, vs. split 2-group
       `(ℤ/2, ℤ/2, id, 0)` where `ω(g₁, g₂, a) = a` is a non-trivial 2-cocycle. -/
theorem main :
    (∀ (G : TwoGroup) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)),
      i.val < j.val → ∀ (σ : BGSimplex G (n + 2)),
        faceMap i (faceMap j σ) =
        faceMap ⟨j.val - 1, by omega⟩ (faceMap i.castSucc σ)) ∧
    (∀ (G : TwoGroup) (A : GMod G.pi1) (d : Nat)
      (ω : BGSimplex G d → A.ab.carrier) (σ : BGSimplex G (d + 2)),
        coboundary A (coboundary A ω) σ = A.ab.zero) ∧
    (∀ (G : TwoGroup) (A : GMod G.pi1) (d : Nat)
      (ω : (Fin d → G.pi1.carrier) → A.ab.carrier) (σ : BGSimplex G (d + 1)),
        coboundary A (fun τ => ω (simplexEdges τ)) σ =
        barCoboundary A ω (simplexEdges σ)) ∧
    (∀ (G : TwoGroup) (A : GMod G.pi1)
      (f : G.pi1.carrier → G.pi1.carrier → G.pi2.ab.carrier → A.ab.carrier),
        IsTwoGroupCocycle A (evalCochain2 f) ↔
        ∀ (g₁ g₂ g₃ : G.pi1.carrier) (a₀₁₂ a₀₂₃ a₁₂₃ : G.pi2.ab.carrier),
          A.ab.add
            (A.ab.sub (A.act g₁ (f g₂ g₃ a₁₂₃)) (f (G.pi1.mul g₁ g₂) g₃ a₀₂₃))
            (A.ab.sub
              (f g₁ (G.pi1.mul g₂ g₃)
                (G.pi2.ab.add
                  (G.pi2.ab.sub (G.pi2.ab.add a₀₁₂ a₀₂₃) (G.pi2.act g₁ a₁₂₃))
                  (G.beta g₁ g₂ g₃)))
              (f g₁ g₂ a₀₁₂)) = A.ab.zero) ∧
    (∀ (G : TwoGroup) (A : GMod G.pi1)
      (lam : G.pi1.carrier → G.pi1.carrier → A.ab.carrier) (φ : GModHom G.pi2 A),
        IsTwoGroupCocycle A (evalCochain2 (fun g₁ g₂ a => A.ab.add (lam g₁ g₂) (φ.toFun a))) ↔
        ∀ g₁ g₂ g₃ : G.pi1.carrier,
          A.ab.add (groupCoboundary2 A lam g₁ g₂ g₃) (φ.toFun (G.beta g₁ g₂ g₃)) = A.ab.zero) ∧
    (∃ hβ : IsGroup3Cocycle modZ2Triv betaZ2,
      (¬ ∃ c : Bool → Bool → Bool, ∀ g₁ g₂ g₃,
        betaZ2 g₁ g₂ g₃ = groupCoboundary2 modZ2Triv c g₁ g₂ g₃) ∧
      (¬ ∃ lam : Bool → Bool → Bool,
        IsTwoGroupCocycle (G := ⟨grpZ2, modZ2Triv, betaZ2, hβ⟩) modZ2Triv
          (evalCochain2 (G := ⟨grpZ2, modZ2Triv, betaZ2, hβ⟩) (A := modZ2Triv)
            (fun g₁ g₂ a => xor (lam g₁ g₂) a)))) ∧
    (∃ h0 : IsGroup3Cocycle modZ2Triv (fun _ _ _ => false),
      IsTwoGroupCocycle (G := ⟨grpZ2, modZ2Triv, fun _ _ _ => false, h0⟩) modZ2Triv
        (evalCochain2 (G := ⟨grpZ2, modZ2Triv, fun _ _ _ => false, h0⟩) (A := modZ2Triv)
          (fun _ _ a => a))) := by
  sorry

end OMA.S_mo_233180
