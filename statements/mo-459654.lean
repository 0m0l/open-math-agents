import Mathlib.Data.ZMod.Basic

/-!
# Equivariant Homotopy Theory of Surfaces under Finite Subgroups of the Mapping Class Group

By Nielsen realization, every finite subgroup $G$ of the mapping class group $\mathrm{Mod}(\Sigma_g)$
of a closed orientable surface $\Sigma_g$ of genus $g \ge 2$ is realized by an effective
orientation-preserving action of $G$ on $\Sigma_g$ with quotient orbifold of genus $h$ and finite
branch isotropy orders $m_1, \dots, m_r \ge 2$ satisfying the Riemann--Hurwitz equation.

This file formalizes:
1. **Hurwitz's $84(g-1)$ bound and exact $(2,3,7)$ characterization**: any finite group action on
   $\Sigma_g$ ($g \ge 2$) satisfies $|G| \le 84(g-1)$, with equality if and only if $h = 0$ and the
   branch orders are a permutation of $(2, 3, 7)$.
2. **Wiman's $4g+2$ cyclic bound and sharpness**: any cyclic subgroup $C_N$ acting on $\Sigma_g$
   satisfies $N \le 4g + 2$, and this bound is achieved for every $g \ge 2$ by the $(4g+2, 2g+1, 2)$
   branching action with $h = 0$.
3. **Exact Mayer--Vietoris computation of equivariant $K$-theory $K_G^*(\Sigma_g)$** (Langer--Lück /
   Adem--Ruan): for $r \ge 1$ branch orbits of cyclic isotropy orders $m_i \ge 2$, the even
   Mayer--Vietoris restriction map is surjective with kernel isomorphic to
   $\mathbb{Z} \times \prod_i \mathbb{Z}^{m_i - 1}$, the odd restriction map has kernel isomorphic to
   $\mathbb{Z}^{2h}$ (computing $K_G^1(\Sigma_g)$) and cokernel $\mathbb{Z}$ via the coordinate sum
   (yielding $K_G^0(\Sigma_g) \cong \mathbb{Z}^{2 + \sum_i (m_i - 1)}$).
4. **Equivariant Euler characteristic excess over constant-coefficient Bredon cohomology**:
   $\mathrm{rank}\,K_G^0(\Sigma_g) - \mathrm{rank}\,K_G^1(\Sigma_g) = \chi(\Sigma_g/G) + \sum_i (m_i - 1)$,
   specializing on Hurwitz $(2,3,7)$ surfaces to $\mathrm{rank}\,K_G^0 = 11$, $K_G^1 = 0$, and
   isotropy excess $9$.
-/

namespace OMA.S_mo_459654

/-- Product of branch orders, serving as the common denominator in the Riemann--Hurwitz formula. -/
def muDen : List Nat → Nat
  | [] => 1
  | x :: xs => x * muDen xs

/-- Numerator of the branch contribution $\sum_i (1 - 1/m_i)$ over the common denominator `muDen`. -/
def branchNum : List Nat → Nat
  | [] => 0
  | x :: xs => (x - 1) * muDen xs + x * branchNum xs

/-- Numerator of the negative orbifold Euler characteristic $2h - 2 + \sum_i (1 - 1/m_i)$
over `muDen`. -/
def muNum (h : Nat) (m : List Nat) : Int :=
  (2 * (h : Int) - 2) * (muDen m : Int) + (branchNum m : Int)

/-- Combinatorial orbifold data of an effective orientation-preserving action of a finite group
realizing a finite subgroup of $\mathrm{Mod}(\Sigma_g)$ ($g \ge 2$) on $\Sigma_g$. -/
structure SurfaceGroupActionData where
  genus : Nat
  genus_ge_two : 2 ≤ genus
  groupOrder : Nat
  groupOrder_pos : 0 < groupOrder
  quotientGenus : Nat
  branchOrders : List Nat
  branch_ge_two : ∀ x ∈ branchOrders, 2 ≤ x
  riemannHurwitz :
    (2 * (genus : Int) - 2) * (muDen branchOrders : Int) =
      (groupOrder : Int) * muNum quotientGenus branchOrders

/-- Predicate asserting that the branch orders are a permutation of the Hurwitz triple `(2, 3, 7)`. -/
def isHurwitzTriple (m : List Nat) : Prop :=
  m = [2, 3, 7] ∨ m = [2, 7, 3] ∨ m = [3, 2, 7] ∨
    m = [3, 7, 2] ∨ m = [7, 2, 3] ∨ m = [7, 3, 2]

/-- Least common multiple of a list of natural numbers. -/
def listLcm : List Nat → Nat :=
  List.foldr Nat.lcm 1

/-- Removes the element at index `n` from a list. -/
def eraseAt : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: eraseAt xs n

/-- Harvey's divisibility and lcm condition for a cyclic group $C_N$ acting on $\Sigma_g$:
every branch order divides $N$, and when the quotient genus is $0$, the lcm of all branch orders
omitting any single entry still equals $N$. -/
def isCyclicSurfaceAction (d : SurfaceGroupActionData) : Prop :=
  (∀ x ∈ d.branchOrders, x ∣ d.groupOrder) ∧
    (d.quotientGenus = 0 →
      ∀ i : Fin d.branchOrders.length, listLcm (eraseAt d.branchOrders i.val) = d.groupOrder)

/-- Sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)

/-- Coordinate-sum homomorphism $\mathbb{Z}^r \to \mathbb{Z}$. -/
def coordSum (r : Nat) : (Fin r → Int) →+ Int where
  toFun := finSum
  map_zero' := by
    induction r with
    | zero => rfl
    | succ k ih => exact congrArg (0 + ·) ih
  map_add' f g := by
    induction r with
    | zero => rfl
    | succ k ih =>
      have h := ih (fun i => f i.succ) (fun i => g i.succ)
      change f ⟨0, Nat.zero_lt_succ k⟩ + g ⟨0, Nat.zero_lt_succ k⟩ +
          finSum ((fun i => f i.succ) + (fun i => g i.succ)) =
        (f ⟨0, Nat.zero_lt_succ k⟩ + finSum (fun i => f i.succ)) +
          (g ⟨0, Nat.zero_lt_succ k⟩ + finSum (fun i => g i.succ))
      rw [h]
      omega

/-- Even-degree Mayer--Vietoris restriction homomorphism
$K_G^0(W) \times \prod_i R(C_{m_i}) \to \prod_i K^0(S^1)$ sending $(c, v)$ to
$(c - \sum_j v_i(j))_{i}$. -/
def mvEvenMap (r : Nat) (m : Fin r → Nat) :
    (Int × ((i : Fin r) → Fin (m i) → Int)) →+ (Fin r → Int) where
  toFun x i := x.1 - finSum (x.2 i)
  map_zero' := by
    funext i
    show (0 : Int) - coordSum (m i) 0 = 0
    rw [map_zero]
    rfl
  map_add' x y := by
    funext i
    show (x.1 + y.1) - coordSum (m i) (x.2 i + y.2 i) =
      (x.1 - coordSum (m i) (x.2 i)) + (y.1 - coordSum (m i) (y.2 i))
    rw [map_add]
    omega

/-- Odd-degree Mayer--Vietoris restriction homomorphism
$K^1(\Sigma_{h,r}) \cong \mathbb{Z}^{2h} \times \mathbb{Z}^{r-1} \to \prod_i K^1(S^1)$
sending handle loops to $0$ and boundary generators $(u_0, \dots, u_{r-2})$ to
$(u_0, \dots, u_{r-2}, -\sum_j u_j)$. -/
def mvOddMap (h r : Nat) :
    ((Fin (2 * h) → Int) × (Fin (r - 1) → Int)) →+ (Fin r → Int) where
  toFun x i :=
    if hi : i.val < r - 1 then x.2 ⟨i.val, hi⟩
    else -finSum x.2
  map_zero' := by
    funext i
    by_cases hi : i.val < r - 1
    · simp [hi]
    · simp only [hi, dite_false]
      show -coordSum (r - 1) 0 = 0
      rw [map_zero]
      rfl
  map_add' x y := by
    funext i
    change (if hi : i.val < r - 1 then (x.2 + y.2) ⟨i.val, hi⟩ else -coordSum (r - 1) (x.2 + y.2)) =
      (if hi : i.val < r - 1 then x.2 ⟨i.val, hi⟩ else -coordSum (r - 1) x.2) +
      (if hi : i.val < r - 1 then y.2 ⟨i.val, hi⟩ else -coordSum (r - 1) y.2)
    by_cases hi : i.val < r - 1
    · simp [hi]
    · simp only [hi, dite_false]
      rw [map_add]
      omega

/-- Isotropy rank excess $\sum_i (m_i - 1)$ contributed by the singular orbits to $K_G^0(\Sigma_g)$. -/
def isotropyExcess (m : List Nat) : Nat :=
  m.foldr (fun x acc => (x - 1) + acc) 0

/-- Rank of $K_G^0(\Sigma_g)$ given by $2 + \sum_i (m_i - 1)$. -/
def rankKG0 (m : List Nat) : Nat :=
  2 + isotropyExcess m

/-- Rank of $K_G^1(\Sigma_g)$ given by $2h$. -/
def rankKG1 (h : Nat) : Nat :=
  2 * h

/-- Euler characteristic of constant-coefficient Bredon cohomology
$H_G^*(\Sigma_g; \underline{\mathbb{Z}}) \cong H^*(\Sigma_g/G; \mathbb{Z})$. -/
def bredonEulerChar (h : Nat) : Int :=
  2 - 2 * (h : Int)

theorem main :
    (∀ d : SurfaceGroupActionData,
      d.groupOrder ≤ 84 * (d.genus - 1) ∧
        (d.groupOrder = 84 * (d.genus - 1) ↔
          d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders)) ∧
    ((∀ d : SurfaceGroupActionData,
        isCyclicSurfaceAction d → d.groupOrder ≤ 4 * d.genus + 2) ∧
      (∀ g : Nat, 2 ≤ g →
        ∃ d : SurfaceGroupActionData,
          d.genus = g ∧
          d.groupOrder = 4 * g + 2 ∧
          isCyclicSurfaceAction d ∧
          rankKG0 d.branchOrders = 6 * g + 4 ∧
          rankKG1 d.quotientGenus = 0)) ∧
    (∀ (h r : Nat), 1 ≤ r → ∀ (m : Fin r → Nat),
      (∀ i : Fin r, 2 ≤ m i) →
      Function.Surjective (mvEvenMap r m) ∧
      Nonempty ((mvEvenMap r m).ker ≃+ (Int × ((i : Fin r) → Fin (m i - 1) → Int))) ∧
      Nonempty ((mvOddMap h r).ker ≃+ (Fin (2 * h) → Int)) ∧
      Function.Surjective (coordSum r) ∧
      (∀ y : Fin r → Int, coordSum r y = 0 ↔ ∃ x, mvOddMap h r x = y)) ∧
    ((∀ h : Nat, ∀ m : List Nat,
        (rankKG0 m : Int) - (rankKG1 h : Int) = bredonEulerChar h + (isotropyExcess m : Int)) ∧
      (∀ m : List Nat, isHurwitzTriple m →
        rankKG0 m = 11 ∧ rankKG1 0 = 0 ∧ isotropyExcess m = 9)) := by
  sorry

end OMA.S_mo_459654
