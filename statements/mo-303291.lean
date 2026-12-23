import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_303291

/-!
# MathOverflow #303291
Expression for the lattice operations on subspaces in Plücker embedding.

Given a finite-dimensional `ℚ`-vector space `V = ℚⁿ` and decomposable blades `α ∈ Λᵏ(V)`,
`β ∈ Λ^{k'}(V)` representing subspaces `S, S' ⊆ V` via the Plücker embedding, we give explicit
exterior-algebra formulas for BOTH lattice operations `S + S'` (join) and `S ∩ S'` (meet):
- Let `ι_I : Λ(V) → Λ(V)` denote left interior contraction by the basis blade `e_I` (`I ⊆ {0,…,n-1}`).
- The intersection dimension `r = dim(S ∩ S')` is the smallest integer `m` for which there exists
  a subset `I` of size `m` with `α ∧ ι_I(β) ≠ 0`.
- For every `I` of size `r`, `α ∧ ι_I(β)` is either `0` or a nonzero blade representing `S + S'`,
  and at least one such `I` gives a nonzero blade; hence `pluckerJoin α β` represents `S + S'`
  (and equals `α ∧ β` whenever `S ∩ S' = {0}`).
- By Hodge star duality `★`, `pluckerMeet α β := ★(pluckerJoin (★α) (★β))` represents `S ∩ S'`.
-/

/-- Finite sum of rational numbers over `Fin m`. -/
def finSum : ∀ {m : Nat}, (Fin m → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Vectors in `ℚⁿ`. -/
abbrev Vec (n : Nat) := Fin n → Rat

/-- Zero vector in `ℚⁿ`. -/
def vzero {n : Nat} : Vec n := fun _ => 0

/-- Vector addition in `ℚⁿ`. -/
def vadd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i

/-- Scalar multiplication in `ℚⁿ`. -/
def vsmul {n : Nat} (c : Rat) (u : Vec n) : Vec n := fun i => c * u i

/-- Linear combination `∑_j coeffs j • vs j` in `ℚⁿ`. -/
def linComb {n m : Nat} (coeffs : Fin m → Rat) (vs : Fin m → Vec n) : Vec n :=
  fun i => finSum (fun j => coeffs j * vs j i)

/-- A linear subspace of `ℚⁿ`. -/
structure Subspace (n : Nat) where
  mem : Vec n → Prop
  zero_mem : mem vzero
  add_mem : ∀ u v, mem u → mem v → mem (vadd u v)
  smul_mem : ∀ c u, mem u → mem (vsmul c u)

/-- Sum (join) of two subspaces `S + S'`. -/
def subspaceAdd {n : Nat} (S S' : Subspace n) : Subspace n where
  mem v := ∃ u w, S.mem u ∧ S'.mem w ∧ v = vadd u w
  zero_mem := ⟨vzero, vzero, S.zero_mem, S'.zero_mem, by
    funext i; simp [vzero, vadd, Rat.add_zero]⟩
  add_mem := by
    rintro _ _ ⟨u1, w1, hu1, hw1, rfl⟩ ⟨u2, w2, hu2, hw2, rfl⟩
    refine ⟨vadd u1 u2, vadd w1 w2, S.add_mem _ _ hu1 hu2, S'.add_mem _ _ hw1 hw2, ?_⟩
    funext i; simp only [vadd]
    rw [Rat.add_assoc, ← Rat.add_assoc (w1 i), Rat.add_comm (w1 i) (u2 i), Rat.add_assoc,
        ← Rat.add_assoc]
  smul_mem := by
    rintro c _ ⟨u, w, hu, hw, rfl⟩
    refine ⟨vsmul c u, vsmul c w, S.smul_mem c _ hu, S'.smul_mem c _ hw, ?_⟩
    funext i; simp only [vsmul, vadd, Rat.mul_add]

/-- Intersection (meet) of two subspaces `S ∩ S'`. -/
def subspaceInter {n : Nat} (S S' : Subspace n) : Subspace n where
  mem v := S.mem v ∧ S'.mem v
  zero_mem := ⟨S.zero_mem, S'.zero_mem⟩
  add_mem _ _ h1 h2 := ⟨S.add_mem _ _ h1.1 h2.1, S'.add_mem _ _ h1.2 h2.2⟩
  smul_mem c _ h := ⟨S.smul_mem c _ h.1, S'.smul_mem c _ h.2⟩

/-- Linear independence of `m` vectors in `ℚⁿ`. -/
def LinIndep {n m : Nat} (vs : Fin m → Vec n) : Prop :=
  ∀ c : Fin m → Rat, linComb c vs = vzero → ∀ j, c j = 0

/-- `vs` is a basis of subspace `S` of dimension `k`. -/
def IsBasis {n k : Nat} (S : Subspace n) (vs : Fin k → Vec n) : Prop :=
  (∀ j, S.mem (vs j)) ∧ LinIndep vs ∧ (∀ v, S.mem v → ∃ c : Fin k → Rat, linComb c vs = v)

/-! ### Bitmask encoding of the exterior algebra `Λ(ℚⁿ)` -/

/-- Test whether bit `i` is set in natural number `mask`. -/
def hasBit (mask i : Nat) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Number of bits `< m` set in `mask`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, mask => popcount m mask + if hasBit mask m then 1 else 0

/-- Whether bitmasks `a` and `b` have no common bit among `{0, …, m - 1}`. -/
def disjointMask : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | m + 1, a, b => !(hasBit a m && hasBit b m) && disjointMask m a b

/-- Number of bits `< j` set in `b`. -/
def countBelow : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, b => countBelow j b + if hasBit b j then 1 else 0

/-- Number of inversions `{(i, j) | j < i < m, i ∈ a, j ∈ b}` between masks `a` and `b`. -/
def invCount : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, a, b => invCount m a b + if hasBit a m then countBelow m b else 0

/-- Sign `(-1)^{invCount n a b}` of shuffling basis blade `e_a` past `e_b`. -/
def wedgeSign (n a b : Nat) : Rat :=
  if invCount n a b % 2 == 0 then 1 else -1

/-- Elements of the exterior algebra `Λ(ℚⁿ)`, indexed by basis bitmasks `Fin (2 ^ n)`. -/
abbrev Ext (n : Nat) := Fin (2 ^ n) → Rat

/-- Zero element of `Λ(ℚⁿ)`. -/
def extZero {n : Nat} : Ext n := fun _ => 0

/-- Multiplicative unit `1 ∈ Λ⁰(ℚⁿ)`. -/
def extOne {n : Nat} : Ext n := fun m => if m.val == 0 then 1 else 0

/-- Scalar multiplication on `Λ(ℚⁿ)`. -/
def extSmul {n : Nat} (c : Rat) (α : Ext n) : Ext n := fun m => c * α m

/-- Embed a vector `v ∈ ℚⁿ` into `Λ¹(ℚⁿ)`. -/
def extOfVec {n : Nat} (v : Vec n) : Ext n :=
  fun m => finSum (fun i : Fin n => if m.val == 2 ^ i.val then v i else 0)

/-- Exterior (wedge) product on `Λ(ℚⁿ)`. -/
def wedge {n : Nat} (α β : Ext n) : Ext n :=
  fun k =>
    finSum (fun a : Fin (2 ^ n) =>
      finSum (fun b : Fin (2 ^ n) =>
        if disjointMask n a.val b.val && (a.val + b.val == k.val) then
          wedgeSign n a.val b.val * α a * β b
        else 0))

/-- Wedge product `v_0 ∧ v_1 ∧ … ∧ v_{k-1}` of a tuple of vectors in `ℚⁿ`. -/
def wedgeFin {n : Nat} : ∀ {k : Nat}, (Fin k → Vec n) → Ext n
  | 0, _ => extOne
  | _ + 1, vs => wedge (wedgeFin (fun j => vs j.castSucc)) (extOfVec (vs (Fin.last _)))

/-- Plücker representation: `α` lies on the nonzero line `ℚˣ · (s_1 ∧ … ∧ s_k)` for a basis
    `{s_1, …, s_k}` of `S`. -/
def Represents {n k : Nat} (α : Ext n) (S : Subspace n) : Prop :=
  ∃ (vs : Fin k → Vec n) (c : Rat), c ≠ 0 ∧ IsBasis S vs ∧ α = extSmul c (wedgeFin vs)

/-- Left interior contraction `ι_{e_I}(β)` by basis blade `e_I`. -/
def contractMask {n : Nat} (I : Fin (2 ^ n)) (β : Ext n) : Ext n :=
  fun J =>
    if h : disjointMask n I.val J.val && decide (I.val + J.val < 2 ^ n) then
      wedgeSign n I.val J.val * β ⟨I.val + J.val, by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2⟩
    else 0

/-- Hodge star operator `★ : Λ(ℚⁿ) → Λ(ℚⁿ)` with respect to the standard basis. -/
def hodgeStar {n : Nat} (α : Ext n) : Ext n :=
  fun J =>
    let comp := 2 ^ n - 1 - J.val
    have hcomp : comp < 2 ^ n := by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    wedgeSign n comp J.val * α ⟨comp, hcomp⟩

/-- Decidable check whether all coordinates of `α ∈ Λ(ℚⁿ)` are zero. -/
def extIsZeroAux {n : Nat} (α : Ext n) : Nat → Bool
  | 0 => true
  | m + 1 =>
      (if h : m < 2 ^ n then α ⟨m, h⟩ == 0 else true) && extIsZeroAux α m

/-- Decidable zero test on `Λ(ℚⁿ)`. -/
def extIsZero {n : Nat} (α : Ext n) : Bool :=
  extIsZeroAux α (2 ^ n)

/-- Search over masks `I` of popcount `r` for a nonzero contraction product `α ∧ ι_I(β)`. -/
def findJoinAt {n : Nat} (α β : Ext n) (r : Nat) : Nat → Option (Ext n)
  | 0 => none
  | m + 1 =>
      match findJoinAt α β r m with
      | some γ => some γ
      | none =>
          if h : m < 2 ^ n then
            if popcount n m == r then
              let γ := wedge α (contractMask ⟨m, h⟩ β)
              if extIsZero γ then none else some γ
            else none
          else none

/-- Scan contraction degrees `r = 0, 1, …, n` to find the first nonzero `α ∧ ι_I(β)`. -/
def pluckerJoinFrom {n : Nat} (α β : Ext n) : Nat → Nat → Ext n
  | _, 0 => extZero
  | r, fuel + 1 =>
      match findJoinAt α β r (2 ^ n) with
      | some γ => γ
      | none => pluckerJoinFrom α β (r + 1) fuel

/-- Explicit Plücker expression for the subspace sum (join) `S + S'`. -/
def pluckerJoin {n : Nat} (α β : Ext n) : Ext n :=
  pluckerJoinFrom α β 0 (n + 1)

/-- Explicit Plücker expression for the subspace intersection (meet) `S ∩ S'` via Hodge duality. -/
def pluckerMeet {n : Nat} (α β : Ext n) : Ext n :=
  hodgeStar (pluckerJoin (hodgeStar α) (hodgeStar β))

/-- Main theorem answering MathOverflow #303291:
    For any subspaces `S, S' ⊆ ℚⁿ` represented in the Plücker embedding by `α ∈ Λᵏ(ℚⁿ)` and
    `β ∈ Λ^{k'}(ℚⁿ)`, there is an exact intersection dimension `r` such that:
    1. All contractions `α ∧ ι_I(β)` with `|I| < r` vanish identically;
    2. Every contraction `α ∧ ι_I(β)` with `|I| = r` is either `0` or represents `S + S'`;
    3. `pluckerJoin α β` is a nonzero blade in `Λ^{k + k' - r}(ℚⁿ)` representing `S + S'`;
    4. `pluckerMeet α β` is a nonzero blade in `Λʳ(ℚⁿ)` representing `S ∩ S'`;
    5. When `S ∩ S' = {0}` (`r = 0`), `pluckerJoin α β = α ∧ β`. -/
theorem main :
    ∀ (n k k' : Nat) (S S' : Subspace n) (α β : Ext n),
      Represents (k := k) α S →
      Represents (k := k') β S' →
      ∃ r : Nat,
        (∀ m < r, ∀ I : Fin (2 ^ n), popcount n I.val = m →
          wedge α (contractMask I β) = extZero) ∧
        (∀ I : Fin (2 ^ n), popcount n I.val = r →
          wedge α (contractMask I β) = extZero ∨
          Represents (k := k + k' - r) (wedge α (contractMask I β)) (subspaceAdd S S')) ∧
        Represents (k := k + k' - r) (pluckerJoin α β) (subspaceAdd S S') ∧
        Represents (k := r) (pluckerMeet α β) (subspaceInter S S') ∧
        (r = 0 → pluckerJoin α β = wedge α β) := by
  sorry

end OMA.S_mo_303291
