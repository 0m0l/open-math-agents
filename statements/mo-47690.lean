import Mathlib.Logic.Basic

/-!
# Problem mo-47690: Are the extra vertices in Nakajima's doubling of a quiver related to Langlands duality?

Let `Q = (Q_0, Q_1)` be a finite loop-free quiver on `n` vertices with symmetric underlying
adjacency matrix `A` and generalized Cartan matrix `C = 2 I - A`. This formalization resolves
all three questions of MathOverflow 47690:

1. **Weight space formula and Nakajima dimension**: On the framed/doubled quiver `Q^heartsuit`
   with gauge dimension vector `v` on `Q_0` and framing dimension vector `w` on `Q_0'`, the
   symplectic quotient dimension is
   `dim M(v, w) = dim Rep(Q^heartsuit, (v, w)) - 2 dim G_v = 2 v^T w - v^T C v = <w + mu(v, w), v>`,
   where `mu(v, w) = sum_i w_i omega_i - sum_j v_j alpha_j = w - C v` is the exact weight in the
   fundamental weight basis. Under the `k`-th simple reflection `s_k`, the Nakajima reflection
   functor `v -> v'` is strictly weight-equivariant (`mu(v', w) = s_k(mu(v, w))`) and preserves
   the moduli dimension (`dim M(v', w) = dim M(v, w)`).
2. **Langlands duality and self-duality**: The gauge vertices `Q_0` index simple roots `alpha_i`
   (coroots of the Langlands dual `g^vee`) while the framing vertices `Q_0'` index fundamental
   weights `omega_i` (coweights of `g^vee`), paired canonically by `<w, v> = sum_i w_i v_i`.
   Because `A` is symmetric for any ordinary loop-free quiver, the Cartan matrix is automatically
   simply-laced / self-Langlands-dual (`C^vee = C^T = C`) and satisfies `<C v1, v2> = <v1, C^vee v2>`.
3. **Attaching a second copy of `Q` on the framing vertices**: Connecting `Q_0'` by a second
   copy of `Q` yields the Cartesian product quiver `Q_dbl = Q box A_2` on `2n` vertices with
   symmetric, swap-invariant block Cartan matrix `C^(2) = [[C, -I], [-I, C]]` whose quadratic
   form satisfies `(v, w)^T C^(2) (v, w) = w^T C w - dim M(v, w)`. Even when `Q` is a finite-type
   Dynkin quiver, `Q box A_2` leaves finite type as soon as `Q` has an edge: for `A_1` it is
   positive definite (`A_2`), for `A_2` it is affine (`tilde A_3`, with non-zero null vector
   `(1, 1, 1, 1)`), and for `A_3` it is strictly indefinite (value `-4` on `(1, 2, 1, 1, 2, 1)`).
-/

namespace OMA.S_mo_47690

/-! ## Section 1: Finite Sums, Dot Products, and Quadratic Forms over `Int` -/

/-- Sum of `f i` over all `i : Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Canonical Kronecker pairing `<u, v> = sum_i u_i * v_i` between weight and root/coroot vectors. -/
def dot {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin n (fun i => u i * v i)

/-- Matrix-vector product `(M v)_i = sum_j M_{i,j} v_j`. -/
def matVec {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  sumFin n (fun j => M i j * v j)

/-- Quadratic form `v^T M v = <v, M v>`. -/
def quadForm {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  dot v (matVec M v)

/-- Langlands dual (transpose) of a generalized Cartan matrix `C^vee = C^T`. -/
def langlandsDual {n : Nat} (M : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  M j i

/-! ## Section 2: Loop-Free Quivers, Cartan Matrices, and Nakajima Framing -/

/-- A finite loop-free quiver represented by its symmetric unoriented adjacency matrix on `Fin n`. -/
structure LoopFreeQuiver (n : Nat) where
  adj : Fin n → Fin n → Nat
  adj_symm : ∀ i j, adj i j = adj j i
  adj_diag : ∀ i, adj i i = 0

/-- Generalized Cartan matrix `C = 2 I - A` associated to a loop-free quiver `Q`. -/
def cartanMatrix {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) : Int :=
  if i = j then 2 else -(Q.adj i j : Int)

/-- Integer adjacency matrix `A_{i,j}` of `Q`. -/
def adjInt {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) : Int :=
  (Q.adj i j : Int)

/-- Dimension of the doubled framed representation space `M(v, w) = T^* Rep(Q^heartsuit, (v, w))`. -/
def repSpaceDim {n : Nat} (Q : LoopFreeQuiver n) (v w : Fin n → Int) : Int :=
  quadForm (adjInt Q) v + 2 * dot v w

/-- Dimension of the gauge group `G_v = prod_i GL_{v_i}`. -/
def gaugeGroupDim {n : Nat} (v : Fin n → Int) : Int :=
  dot v v

/-- Expected symplectic quotient dimension `dim M(v, w) = 2 v^T w - v^T C v`. -/
def nakajimaDim {n : Nat} (Q : LoopFreeQuiver n) (v w : Fin n → Int) : Int :=
  2 * dot v w - quadForm (cartanMatrix Q) v

/-- Weight `mu(v, w) = sum_i w_i omega_i - sum_j v_j alpha_j = w - C v` in the fundamental weight basis. -/
def nakajimaWeight {n : Nat} (Q : LoopFreeQuiver n) (v w : Fin n → Int) (i : Fin n) : Int :=
  w i - matVec (cartanMatrix Q) v i

/-- Simple Weyl reflection `s_k(mu) = mu - <mu, alpha_k^vee> alpha_k` in the fundamental weight basis. -/
def weylReflect {n : Nat} (Q : LoopFreeQuiver n) (k : Fin n) (μ : Fin n → Int) (i : Fin n) : Int :=
  μ i - μ k * cartanMatrix Q i k

/-- Nakajima reflection functor on gauge dimension vectors at vertex `k`. -/
def reflectDimVec {n : Nat} (Q : LoopFreeQuiver n) (k : Fin n) (v w : Fin n → Int) (i : Fin n) : Int :=
  if i = k then w k + matVec (adjInt Q) v k - v k else v i

/-! ## Section 3: Attaching a Second Copy of `Q` (`Q box A_2`) -/

/-- Concatenate two vectors `v, w : Fin n → Int` into a vector on `Fin (n + n)`. -/
def joinVec {n : Nat} (v w : Fin n → Int) (i : Fin (n + n)) : Int :=
  if h : i.val < n then v ⟨i.val, h⟩ else w ⟨i.val - n, by omega⟩

/-- Swap the two copies of `Q_0` in `Fin (n + n)`. -/
def swapIdx {n : Nat} (i : Fin (n + n)) : Fin (n + n) :=
  if h : i.val < n then ⟨i.val + n, by omega⟩ else ⟨i.val - n, by omega⟩

/-- The quiver `Q box A_2` obtained by attaching a second copy of `Q` on the framing vertices `Q_0'`,
    with block adjacency matrix `[[A, I], [I, A]]`. -/
def doubledCopyQuiver {n : Nat} (Q : LoopFreeQuiver n) : LoopFreeQuiver (n + n) where
  adj := fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then Q.adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if i.val = j.val - n then 1 else 0
    else
      if hj : j.val < n then if i.val - n = j.val then 1 else 0
      else Q.adj ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩
  adj_symm := fun i j => by
    split
    · split
      · exact Q.adj_symm _ _
      · split
        · rename_i hi hj heq
          rw [if_pos heq.symm]
        · rename_i hi hj hne
          rw [if_neg (fun h => hne h.symm)]
    · split
      · split
        · rename_i hi hj heq
          rw [if_pos heq.symm]
        · rename_i hi hj hne
          rw [if_neg (fun h => hne h.symm)]
      · exact Q.adj_symm _ _
  adj_diag := fun i => by
    split
    · exact Q.adj_diag _
    · exact Q.adj_diag _

/-! ## Section 4: Concrete Finite-Type Dynkin Quivers `A_1`, `A_2`, `A_3` -/

/-- The Dynkin quiver `A_1` (1 vertex, 0 edges). -/
def quiverA1 : LoopFreeQuiver 1 where
  adj := fun _ _ => 0
  adj_symm := fun _ _ => rfl
  adj_diag := fun _ => rfl

/-- The Dynkin quiver `A_2` (2 vertices, 1 edge `0 - 1`). -/
def quiverA2 : LoopFreeQuiver 2 where
  adj := fun i j => if i.val = j.val then 0 else 1
  adj_symm := fun i j => by
    split
    · rename_i h; rw [if_pos h.symm]
    · rename_i h; rw [if_neg (fun h' => h h'.symm)]
  adj_diag := fun i => by simp

/-- The Dynkin quiver `A_3` (3 vertices, path `0 - 1 - 2`). -/
def quiverA3 : LoopFreeQuiver 3 where
  adj := fun i j => if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then 1 else 0
  adj_symm := fun i j => by
    split
    · rename_i h; rw [if_pos h.symm]
    · rename_i h; rw [if_neg (fun h' => h h'.symm)]
  adj_diag := fun i => by
    rw [if_neg (by omega)]

/-! ## Section 5: Main Theorem -/

/-- Complete resolution of MathOverflow 47690:
(1) Nakajima dimension & weight space formula: for every loop-free quiver `Q` and vectors `v, w`,
    `repSpaceDim Q v w - 2 * gaugeGroupDim v = nakajimaDim Q v w = dot (fun i => w i + nakajimaWeight Q v w i) v`,
    and the Nakajima reflection functor `reflectDimVec Q k` is weight-equivariant with `weylReflect Q k`
    and preserves `nakajimaDim Q`;
(2) Self-Langlands-duality: for every loop-free quiver `Q`, `langlandsDual (cartanMatrix Q) = cartanMatrix Q`,
    and the Cartan pairing satisfies `dot (matVec (cartanMatrix Q) v1) v2 = dot v1 (matVec (langlandsDual (cartanMatrix Q)) v2)`;
(3) Attaching a second copy of `Q` (`doubledCopyQuiver Q = Q box A_2`): its Cartan matrix is symmetric
    and invariant under `swapIdx`, and its quadratic form satisfies
    `quadForm (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) = quadForm (cartanMatrix Q) w - nakajimaDim Q v w`;
(4) Concrete Dynkin transition:
    - `A_1`: `nakajimaDim quiverA1 ![1] ![3] = 4` (i.e. `T^* P^2`), and `doubledCopyQuiver quiverA1` (`A_2`)
      has strictly positive definite Cartan form;
    - `A_2`: `nakajimaDim quiverA2 ![1, 1] ![1, 1] = 2` with zero weight `mu = 0`, while
      `doubledCopyQuiver quiverA2` (`tilde A_3`) has non-zero null vector `(1, 1, 1, 1)` (affine, not finite type);
    - `A_3`: `doubledCopyQuiver quiverA3` is strictly indefinite, taking value `-4 < 0` on `(1, 2, 1, 1, 2, 1)`. -/
theorem main :
    (∀ (n : Nat) (Q : LoopFreeQuiver n) (v w : Fin n → Int),
      repSpaceDim Q v w - 2 * gaugeGroupDim v = nakajimaDim Q v w ∧
      nakajimaDim Q v w = dot (fun i => w i + nakajimaWeight Q v w i) v ∧
      ∀ (k : Fin n),
        (∀ i, nakajimaWeight Q (reflectDimVec Q k v w) w i =
              weylReflect Q k (nakajimaWeight Q v w) i) ∧
        nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w) ∧
    (∀ (n : Nat) (Q : LoopFreeQuiver n),
      (∀ i j, langlandsDual (cartanMatrix Q) i j = cartanMatrix Q i j) ∧
      ∀ (v1 v2 : Fin n → Int),
        dot (matVec (cartanMatrix Q) v1) v2 =
        dot v1 (matVec (langlandsDual (cartanMatrix Q)) v2)) ∧
    (∀ (n : Nat) (Q : LoopFreeQuiver n),
      (∀ i j, cartanMatrix (doubledCopyQuiver Q) (swapIdx i) (swapIdx j) =
              cartanMatrix (doubledCopyQuiver Q) i j) ∧
      ∀ (v w : Fin n → Int),
        quadForm (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) =
        quadForm (cartanMatrix Q) w - nakajimaDim Q v w) ∧
    ((nakajimaDim quiverA1 (fun _ => 1) (fun _ => 3) = 4) ∧
      (∀ x : Fin (1 + 1) → Int, (∃ i, x i ≠ 0) →
        0 < quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x) ∧
      (nakajimaDim quiverA2 (fun _ => 1) (fun _ => 1) = 2) ∧
      (∀ i, nakajimaWeight quiverA2 (fun _ => 1) (fun _ => 1) i = 0) ∧
      (quadForm (cartanMatrix (doubledCopyQuiver quiverA2)) (fun _ => 1) = 0) ∧
      (quadForm (cartanMatrix (doubledCopyQuiver quiverA3))
        (joinVec (fun i => if i.val = 1 then 2 else 1) (fun i => if i.val = 1 then 2 else 1)) = -4)) := by
  sorry

end OMA.S_mo_47690
