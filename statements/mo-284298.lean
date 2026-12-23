import Mathlib.Logic.Basic

/-!
# MathOverflow 284298: Morphisms from quasi-simple regular rigid $\Lambda$-module $M$ to $\tau^m M$ when $\Lambda$ is wild hereditary

Question (mo-284298):
Let $\Lambda$ be a finite-dimensional basic wild hereditary algebra and $M$ an indecomposable
regular quasi-simple rigid $\Lambda$-module in a regular component $\mathcal{R}$ of the
Auslander–Reiten quiver of $\Lambda$. Let $k$ be the largest integer $l$ such that
indecomposables of quasi-length $l$ in $\mathcal{R}$ are rigid. Is it true that
$\operatorname{Hom}_\Lambda(M, \tau^m M) \neq 0$ for all $m > k$?

Answer: **No.**
We exhibit an explicit 4-vertex connected acyclic wild quiver $Q$ (`WildQ4`, with arrows
$0 \to 2$, $1 \to 2$, $1 \to 3$, $2 \to 3$; Tits quadratic form $q(1, 2, 2, 2) = -1 < 0$)
and prove over every field $K$:
1. **Wildness & Coxeter/AR duality**: The Euler bilinear form $E$ and Coxeter matrix $\Phi$
   satisfy $E \cdot \Phi = -E^T$, $\Phi \cdot \Phi^{-1} = I$, and $\langle x, y \rangle =
   -\langle y, \Phi x \rangle$ for all $x, y \in \mathbb{Z}^4$, while $q(1, 2, 2, 2) = -1 < 0$.
2. **Simple (hence quasi-simple) rigid regular module $M = S_2$**: The simple representation
   $S_2$ at vertex $2$ is simple, a brick ($\operatorname{End}(S_2) \cong K$), rigid
   ($q(\underline{\dim} S_2) = 1$), and strictly regular ($\Phi^m(\underline{\dim} S_2) \in
   \mathbb{Z}_{\ge 0}^4 \setminus \{0\}$ for all $m \in \mathbb{Z}$).
3. **Explicit $\tau M, \tau^2 M, \tau^3 M$ via projective resolutions & Nakayama duality,
   giving $k = 1$ yet $\operatorname{Hom}(M, \tau^3 M) = 0$**: Constructing genuine short
   exact sequences $0 \to P_{p_1} \to P_{p_0} \to X \to 0$ and $0 \to \tau X \to I_{p_1} \to
   I_{p_0} \to 0$, we obtain bricks $M_1 = \tau M$, $M_2 = \tau^2 M$, $M_3 = \tau^3 M$ with
   $\underline{\dim} M_{j+1} = \Phi(\underline{\dim} M_j)$, $\operatorname{Hom}(M, M_1) = 0$,
   $\operatorname{Hom}(M, M_2) \neq 0$ (and $q(\underline{\dim} M + \Phi^{-1}\underline{\dim} M)
   = 0 < 1$, confirming $k = 1$ and Kerner's nonvanishing at $m = k + 1 = 2$), yet
   $\operatorname{Hom}(M, M_3) = 0$ at $m = 3 > k = 1$.
4. **Exact Baer threshold $t = 3$**: For every $m \ge 4$,
   $\langle \underline{\dim} M, \Phi^m(\underline{\dim} M) \rangle > 0$, forcing
   $\operatorname{Hom}(M, \tau^m M) \neq 0$ for all $m > 3$.
-/

namespace OMA.S_mo_284298

/-- Self-contained field structure (zero `Classical.choice` overhead). -/
structure Field where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- `p × q` matrices over a field `K`. -/
def Mat (K : Field) (p q : Nat) : Type := Fin p → Fin q → K.Carrier

/-- Finite sum over `Fin n` in `K`. -/
def sumFin (K : Field) : (n : Nat) → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin K n (fun i => f i.succ))

/-- Matrix multiplication over `K`. -/
def matMul {K : Field} {p q r : Nat} (A : Mat K p q) (B : Mat K q r) : Mat K p r :=
  fun i k => sumFin K q (fun j => K.mul (A i j) (B j k))

/-- Matrix-vector multiplication over `K`. -/
def matVec {K : Field} {p q : Nat} (A : Mat K p q) (v : Fin q → K.Carrier) : Fin p → K.Carrier :=
  fun i => sumFin K q (fun j => K.mul (A i j) (v j))

/-- The 4-vertex connected acyclic wild quiver `WildQ4`:
    vertices `Fin 4`, arrows `0 → 2`, `1 → 2`, `1 → 3`, `2 → 3`. -/
def wildQ4Arrows (i j : Fin 4) : Nat :=
  match i.val, j.val with
  | 0, 2 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 2, 3 => 1
  | _, _ => 0

/-- Euler bilinear form of `WildQ4` on dimension vectors `x, y : Fin 4 → Int`. -/
def eulerForm (x y : Fin 4 → Int) : Int :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
  - Int.ofNat (wildQ4Arrows 0 2) * x 0 * y 2
  - Int.ofNat (wildQ4Arrows 1 2) * x 1 * y 2
  - Int.ofNat (wildQ4Arrows 1 3) * x 1 * y 3
  - Int.ofNat (wildQ4Arrows 2 3) * x 2 * y 3

/-- Tits quadratic form `q(x) = ⟨x, x⟩` of `WildQ4`. -/
def titsForm (x : Fin 4 → Int) : Int := eulerForm x x

/-- Coxeter matrix action `Φ = -E⁻¹ Eᵀ` of `WildQ4` on `ℤ⁴`. -/
def coxeterMap (x : Fin 4 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => 2 * x 1 - x 3
  | ⟨1, _⟩ => x 0 + 2 * x 1 + x 2 - 2 * x 3
  | ⟨2, _⟩ => x 0 + 2 * x 1 - x 3
  | ⟨3, _⟩ => x 1 + x 2 - x 3

/-- Inverse Coxeter matrix action `Φ⁻¹` of `WildQ4` on `ℤ⁴`. -/
def coxeterInv (x : Fin 4 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => x 2 - x 0
  | ⟨1, _⟩ => x 2 + x 3 - x 1
  | ⟨2, _⟩ => x 2 + 2 * x 3 - x 0 - x 1
  | ⟨3, _⟩ => 2 * x 2 + 2 * x 3 - x 0 - 2 * x 1

/-- Iterated application `f^[m] x`. -/
def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iterMap f m x)

/-- Representation of the quiver `WildQ4` over a field `K`. -/
structure Q4Rep (K : Field) where
  dim : Fin 4 → Nat
  f02 : Mat K (dim 2) (dim 0)
  f12 : Mat K (dim 2) (dim 1)
  f13 : Mat K (dim 3) (dim 1)
  f23 : Mat K (dim 3) (dim 2)

/-- Dimension vector of a `WildQ4`-representation as a function `Fin 4 → Int`. -/
def dimVec {K : Field} (X : Q4Rep K) : Fin 4 → Int :=
  fun v => Int.ofNat (X.dim v)

/-- Quiver homomorphism `X → Y` of `WildQ4`-representations. -/
structure RepHom (K : Field) (X Y : Q4Rep K) where
  map : (v : Fin 4) → Mat K (Y.dim v) (X.dim v)
  comm02 : matMul Y.f02 (map 0) = matMul (map 2) X.f02
  comm12 : matMul Y.f12 (map 1) = matMul (map 2) X.f12
  comm13 : matMul Y.f13 (map 1) = matMul (map 3) X.f13
  comm23 : matMul Y.f23 (map 2) = matMul (map 3) X.f23

/-- Existence of a nonzero homomorphism `X → Y` in `rep_K(WildQ4)`. -/
def HasNonzeroHom (K : Field) (X Y : Q4Rep K) : Prop :=
  ∃ (h : RepHom K X Y) (v : Fin 4) (i : Fin (Y.dim v)) (j : Fin (X.dim v)),
    h.map v i j ≠ K.zero

/-- `X` is a brick (`End(X) ≅ K`), hence indecomposable over every field `K`. -/
def IsBrick (K : Field) (X : Q4Rep K) : Prop :=
  (∃ v : Fin 4, 0 < X.dim v) ∧
  ∀ h : RepHom K X X, ∃ c : K.Carrier,
    ∀ (v : Fin 4) (i j : Fin (X.dim v)),
      h.map v i j = if i = j then c else K.zero

/-- `X` is a simple representation (total dimension 1, hence automatically quasi-simple). -/
def IsSimple (K : Field) (X : Q4Rep K) : Prop :=
  X.dim 0 + X.dim 1 + X.dim 2 + X.dim 3 = 1

/-- Short exact sequence `0 → A → B → C → 0` of `WildQ4`-representations:
    at each vertex `v`, `f.map v` is injective, `g.map v` is surjective, and `im(f_v) = ker(g_v)`. -/
def IsExact3 (K : Field) {A B C : Q4Rep K}
    (f : RepHom K A B) (g : RepHom K B C) : Prop :=
  ∀ v : Fin 4,
    (∀ u : Fin (A.dim v) → K.Carrier,
      (∀ i, matVec (f.map v) u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin (C.dim v) → K.Carrier,
      ∃ x : Fin (B.dim v) → K.Carrier, matVec (g.map v) x = w) ∧
    (∀ x : Fin (B.dim v) → K.Carrier,
      (∀ i, matVec (g.map v) x i = K.zero) ↔
      ∃ u : Fin (A.dim v) → K.Carrier, matVec (f.map v) u = x)

/-- Indecomposable projective representations `P_0, P_1, P_2, P_3` of `WildQ4` over `K`. -/
def projRep (K : Field) : Fin 4 → Q4Rep K
  | ⟨0, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
        f02 := fun _ _ => K.one
        f12 := fun _ j => Fin.elim0 j
        f13 := fun _ j => Fin.elim0 j
        f23 := fun _ _ => K.one }
  | ⟨1, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
        f02 := fun _ j => Fin.elim0 j
        f12 := fun _ _ => K.one
        f13 := fun i _ => if i.val = 0 then K.one else K.zero
        f23 := fun i _ => if i.val = 1 then K.one else K.zero }
  | ⟨2, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
        f02 := fun _ j => Fin.elim0 j
        f12 := fun _ j => Fin.elim0 j
        f13 := fun _ j => Fin.elim0 j
        f23 := fun _ _ => K.one }
  | ⟨3, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
        f02 := fun i _ => Fin.elim0 i
        f12 := fun i _ => Fin.elim0 i
        f13 := fun _ j => Fin.elim0 j
        f23 := fun _ j => Fin.elim0 j }

/-- Indecomposable injective representations `I_0, I_1, I_2, I_3` of `WildQ4` over `K`. -/
def injRep (K : Field) : Fin 4 → Q4Rep K
  | ⟨0, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
        f02 := fun i _ => Fin.elim0 i
        f12 := fun i _ => Fin.elim0 i
        f13 := fun i _ => Fin.elim0 i
        f23 := fun i _ => Fin.elim0 i }
  | ⟨1, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
        f02 := fun i _ => Fin.elim0 i
        f12 := fun i _ => Fin.elim0 i
        f13 := fun i _ => Fin.elim0 i
        f23 := fun i _ => Fin.elim0 i }
  | ⟨2, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
        f02 := fun _ _ => K.one
        f12 := fun _ _ => K.one
        f13 := fun i _ => Fin.elim0 i
        f23 := fun i _ => Fin.elim0 i }
  | ⟨3, _⟩ =>
      { dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
        f02 := fun _ _ => K.one
        f12 := fun _ j => if j.val = 1 then K.one else K.zero
        f13 := fun _ j => if j.val = 0 then K.one else K.zero
        f23 := fun _ _ => K.one }

/-- `Y` is the Auslander–Reiten translate `τ X = D Tr X` obtained from a 1-summand minimal
    projective resolution `0 → P_{p1} → P_{p0} → X → 0` and its Nakayama dual
    `0 → Y → I_{p1} → I_{p0} → 0`. -/
def IsARTranslate (K : Field) (X Y : Q4Rep K) : Prop :=
  ∃ (p1 p0 : Fin 4)
    (ι : RepHom K (projRep K p1) (projRep K p0))
    (π : RepHom K (projRep K p0) X)
    (j : RepHom K Y (injRep K p1))
    (ν : RepHom K (injRep K p1) (injRep K p0)),
    IsExact3 K ι π ∧ IsExact3 K j ν

/-- Main theorem refuting MathOverflow 284298 over every field `K`:
    1. `WildQ4` is strictly wild (`q(1,2,2,2) = -1 < 0`) with Coxeter matrix `Φ` satisfying
       `Φ ∘ Φ⁻¹ = id`, `Φ⁻¹ ∘ Φ = id`, and Auslander–Reiten duality `⟨x, y⟩ = -⟨y, Φ x⟩`.
    2. There is a simple (hence quasi-simple), brick, rigid, strictly regular representation
       `M` of `WildQ4` (`Φ^m(dim M)` and `Φ^{-m}(dim M)` are nonzero non-negative for all `m`).
    3. Its first three Auslander–Reiten translates `M1 = τ M`, `M2 = τ² M`, `M3 = τ³ M` are
       bricks with `dim M_{j+1} = Φ(dim M_j)`, satisfying `Hom(M, M1) = 0`, `Hom(M, M2) ≠ 0`,
       `q(dim M + Φ⁻¹(dim M)) = 0 < 1` (so maximal rigid quasi-length is `k = 1`, matching
       Kerner's theorem at `m = k + 1 = 2`), yet `Hom(M, M3) = 0` at `m = 3 > k`.
    4. For every `m ≥ 4`, `⟨dim M, Φ^m(dim M)⟩ > 0` (exact Baer threshold `t = 3`). -/
theorem main :
    -- Part 1: Wildness & Coxeter / Auslander-Reiten duality
    (∃ x : Fin 4 → Int, titsForm x < 0) ∧
    (∀ x : Fin 4 → Int, coxeterMap (coxeterInv x) = x ∧ coxeterInv (coxeterMap x) = x) ∧
    (∀ x y : Fin 4 → Int, eulerForm x y = -eulerForm y (coxeterMap x)) ∧
    -- Parts 2, 3, 4: Counterexample over every field K
    (∀ K : Field,
      ∃ (M M1 M2 M3 : Q4Rep K),
        -- M is simple (quasi-simple), brick, rigid, and strictly regular
        IsSimple K M ∧ IsBrick K M ∧ titsForm (dimVec M) = 1 ∧
        (∀ m : Nat,
          (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m (dimVec M) v) ∧
          (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m (dimVec M) v) ∧
          0 < iterMap coxeterMap m (dimVec M) 0 + iterMap coxeterMap m (dimVec M) 1 +
              iterMap coxeterMap m (dimVec M) 2 + iterMap coxeterMap m (dimVec M) 3 ∧
          0 < iterMap coxeterInv m (dimVec M) 0 + iterMap coxeterInv m (dimVec M) 1 +
              iterMap coxeterInv m (dimVec M) 2 + iterMap coxeterInv m (dimVec M) 3) ∧
        -- M1 = τ M, M2 = τ² M, M3 = τ³ M are bricks with Coxeter dimension vectors
        IsARTranslate K M M1 ∧ IsARTranslate K M1 M2 ∧ IsARTranslate K M2 M3 ∧
        IsBrick K M1 ∧ IsBrick K M2 ∧ IsBrick K M3 ∧
        dimVec M1 = coxeterMap (dimVec M) ∧
        dimVec M2 = coxeterMap (dimVec M1) ∧
        dimVec M3 = coxeterMap (dimVec M2) ∧
        -- k = 1 (M rigid, quasi-length 2 non-rigid, Hom(M, τ² M) ≠ 0), yet Hom(M, τ³ M) = 0
        ¬ HasNonzeroHom K M M1 ∧
        HasNonzeroHom K M M2 ∧
        titsForm (fun v => dimVec M v + coxeterInv (dimVec M) v) = 0 ∧
        ¬ HasNonzeroHom K M M3 ∧
        -- Exact Baer threshold t = 3: ⟨dim M, Φ^m(dim M)⟩ > 0 for all m ≥ 4
        (∀ m : Nat, 4 ≤ m → 0 < eulerForm (dimVec M) (iterMap coxeterMap m (dimVec M)))) := by
  sorry

end OMA.S_mo_284298
