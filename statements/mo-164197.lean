import Mathlib.Init

/-!
# Hochschild Homology and Cohomology of Constructible Sheaves (`mo-164197`)

Formalization of the Hochschild homology and cohomology of categories of constructible
sheaves on stratified spaces (`Sh_P(X; Z) ~= Mod_{I(P, Z)}`, via the incidence algebra
`I(P, Z)` of a finite exit-path / face poset `P`), together with the contrast against
local systems (`Loc(BG) ~= Mod_{Z[G]}`):

1. **Pillar 1 (`HH_0` of constructible sheaves = constructible functions on strata)**:
   For every finite poset `P`, the incidence algebra `I(P, Z)` is associative and unital,
   every commutator has zero diagonal, and an element of `I(P, Z)` lies in the commutator
   subgroup `[I(P, Z), I(P, Z)]` if and only if its diagonal vanishes; thus
   `HH_0(I(P, Z)) = I(P, Z) / [I(P, Z), I(P, Z)] ~= Z^{|P|}`.
2. **Pillar 2 (Vanishing of higher relative Hochschild homology `HH_n^S(I(P, Z)) = 0` for `n >= 1`)**:
   On the relative Hochschild chain complex `C_*^S(I(P, Z))` over the separable diagonal
   subalgebra `S = prod_{x in P} Z e_x`, the Hochschild boundary satisfies `b_n o b_{n+1} = 0`,
   `b_0 = 0` (so `HH_0^S(I(P, Z)) ~= Z^{|P|}`), and every `n`-cycle (`n >= 1`) is a boundary.
3. **Pillar 3 (Gerstenhaber-Schack Theorem: `HH^*(I(P, Z)) ~= H^*(N(P); Z)` and `S^1` example)**:
   For every finite poset `P`, the relative Hochschild cochain complex `C^*_S(I(P, Z), I(P, Z))`
   with coboundary defined via `incMul` is canonically isomorphic as a cochain complex to the
   simplicial cochain complex `C^*(N(P); Z)` of the order complex (nerve) `N(P)`. For the
   4-stratum CW-poset `circlePoset` of `S^1`, we obtain `HH^0 ~= Z` and `HH^1 ~= Z`.
4. **Pillar 4 (Local systems / free loop space contrast)**:
   For every finite group `G`, an element of `Z[G]` lies in the commutator subgroup
   `[Z[G], Z[G]]` if and only if its sum over every conjugacy class vanishes
   (`HH_0(Z[G]) ~= Z[Conj(G)] = H_0(L BG; Z)`). Moreover, on the absolute Hochschild
   complex of `Z[Z/2Z]`, `b_0 o b_1 = 0` and there exists an explicit 1-cycle not in `im(b_1)`,
   showing `HH_1(Z[Z/2Z]) != 0` (higher free-loop homology does not vanish for local systems).
-/

namespace OMA.S_mo_164197

/-! ## Common Arithmetic Helpers -/

/-- Finite sum of an integer-valued function on `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Alternating sign `(-1)^k : Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-! ## Pillar 1: Finite Posets and Incidence Algebras -/

/-- Finite poset on `Fin card` modeling the exit-path / face poset of a stratification. -/
structure FinPoset where
  card : Nat
  le : Fin card → Fin card → Bool
  le_refl : ∀ x, le x x = true
  le_antisymm : ∀ x y, le x y = true → le y x = true → x = y
  le_trans : ∀ x y z, le x y = true → le y z = true → le x z = true

/-- Matrix representation of an element of the incidence algebra `I(P, Z)`. -/
abbrev IncAlg (P : FinPoset) : Type := Fin P.card → Fin P.card → Int

/-- Membership predicate for the incidence algebra `I(P, Z)`: supported on `x <= y`. -/
def IsIncElem (P : FinPoset) (f : IncAlg P) : Prop :=
  ∀ x y : Fin P.card, P.le x y = false → f x y = 0

/-- Multiplication in the incidence algebra `I(P, Z)`. -/
def incMul (P : FinPoset) (f g : IncAlg P) : IncAlg P :=
  fun x z => finSumInt (fun y : Fin P.card =>
    if P.le x y && P.le y z then f x y * g y z else 0)

/-- Multiplicative identity `1 in I(P, Z)`. -/
def incOne (P : FinPoset) : IncAlg P :=
  fun x y => if x = y then 1 else 0

/-- Pointwise addition in `I(P, Z)`. -/
def incAdd (P : FinPoset) (f g : IncAlg P) : IncAlg P :=
  fun x y => f x y + g x y

/-- Zero element of `I(P, Z)`. -/
def incZero (P : FinPoset) : IncAlg P :=
  fun _ _ => 0

/-- Algebra commutator `[f, g] = f * g - g * f` in `I(P, Z)`. -/
def incComm (P : FinPoset) (f g : IncAlg P) : IncAlg P :=
  fun x y => incMul P f g x y - incMul P g f x y

/-- Diagonal trace (constructible function on strata) `I(P, Z) -> Z^{|P|}`. -/
def incDiag (P : FinPoset) (f : IncAlg P) : Fin P.card → Int :=
  fun x => f x x

/-- Sum of a finite list of elements of `I(P, Z)`. -/
def incListSum (P : FinPoset) : List (IncAlg P) → IncAlg P
  | [] => incZero P
  | a :: as => incAdd P a (incListSum P as)

/-- Membership in the commutator subgroup `[I(P, Z), I(P, Z)]`. -/
def InIncCommSubgrp (P : FinPoset) (h : IncAlg P) : Prop :=
  ∃ pairs : List (IncAlg P × IncAlg P),
    (∀ p, p ∈ pairs → IsIncElem P p.1 ∧ IsIncElem P p.2) ∧
    h = incListSum P (pairs.map fun p => incComm P p.1 p.2)

/-! ## Pillar 2: Relative Hochschild Chain Complex `C_*^S(I(P, Z))` -/

/-- A cyclic `(n + 1)`-chain `c 0 <= c 1 <= ... <= c n <= c 0` in `P`. -/
structure CyclicChain (P : FinPoset) (n : Nat) where
  verts : Fin (n + 1) → Fin P.card
  step_le : ∀ i : Fin n,
    P.le (verts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (verts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true
  wrap_le : P.le (verts ⟨n, Nat.lt_succ_self n⟩) (verts ⟨0, Nat.zero_lt_succ n⟩) = true

/-- Insert vertex `y` into a cyclic chain `c` at position `i` (between `prev` and `next`),
    producing a cyclic chain of length `n + 2` whenever `prev <= y <= next`. -/
def cyclicInsert (P : FinPoset) (n : Nat) (c : CyclicChain P n) (i : Fin (n + 2))
    (y : Fin P.card)
    (hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by
      split <;> omega⟩) y = true)
    (hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by
      split <;> omega⟩) = true) :
    CyclicChain P (n + 1) where
  verts := fun j =>
    if hlt : j.val < i.val then
      c.verts ⟨j.val, by omega⟩
    else if heq : j.val = i.val then
      y
    else
      c.verts ⟨j.val - 1, by omega⟩
  step_le := fun j => by
    dsimp only
    by_cases h1 : j.val < i.val
    · by_cases h2 : j.val + 1 < i.val
      · rw [dif_pos h1, dif_pos h2]
        exact c.step_le ⟨j.val, by omega⟩
      · have heq : j.val + 1 = i.val := by omega
        rw [dif_pos h1, dif_neg h2, dif_pos heq]
        have hi0 : ¬ (i.val = 0) := by omega
        have hprev' := hprev
        simp only [hi0, ↓reduceIte] at hprev'
        have hidx : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (show j.val = i.val - 1 by omega)
        rw [hidx]
        exact hprev'
    · by_cases h2 : j.val = i.val
      · have hnot1 : ¬ (j.val + 1 < i.val) := by omega
        have hnot2 : ¬ (j.val + 1 = i.val) := by omega
        rw [dif_neg h1, dif_pos h2, dif_neg hnot1, dif_neg hnot2]
        have hin : ¬ (i.val = n + 1) := by omega
        have hnext' := hnext
        simp only [hin, ↓reduceIte] at hnext'
        have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨i.val, by omega⟩ :=
          Fin.ext (show j.val + 1 - 1 = i.val by omega)
        rw [hidx]
        exact hnext'
      · have hnot1 : ¬ (j.val + 1 < i.val) := by omega
        have hnot2 : ¬ (j.val + 1 = i.val) := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg hnot1, dif_neg hnot2]
        have hidx2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) =
            ⟨(j.val - 1) + 1, by omega⟩ :=
          Fin.ext (show j.val + 1 - 1 = (j.val - 1) + 1 by omega)
        rw [hidx2]
        exact c.step_le ⟨j.val - 1, by omega⟩
  wrap_le := by
    dsimp only
    by_cases hi0 : i.val = 0
    · have hnotL : ¬ (n + 1 < i.val) := by omega
      have hnotE : ¬ (n + 1 = i.val) := by omega
      have hnot0 : ¬ (0 < i.val) := by omega
      rw [dif_neg hnotL, dif_neg hnotE, dif_neg hnot0, dif_pos hi0.symm]
      have hprev' := hprev
      simp only [hi0, ↓reduceIte] at hprev'
      have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (show n + 1 - 1 = n by omega)
      rw [hidx]
      exact hprev'
    · by_cases hin : i.val = n + 1
      · have hnotL : ¬ (n + 1 < i.val) := by omega
        have h0lt : 0 < i.val := by omega
        rw [dif_neg hnotL, dif_pos hin.symm, dif_pos h0lt]
        have hnext' := hnext
        simp only [hin, ↓reduceIte] at hnext'
        exact hnext'
      · have hnotL : ¬ (n + 1 < i.val) := by omega
        have hnotE : ¬ (n + 1 = i.val) := by omega
        have h0lt : 0 < i.val := by omega
        rw [dif_neg hnotL, dif_neg hnotE, dif_pos h0lt]
        have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (show n + 1 - 1 = n by omega)
        rw [hidx]
        exact c.wrap_le

/-- Relative Hochschild `n`-chains `C_n^S(I(P, Z))`. -/
abbrev RelHHChain (P : FinPoset) (n : Nat) : Type := CyclicChain P n → Int

/-- Hochschild boundary `b_n : C_{n+1}^S(I(P, Z)) -> C_n^S(I(P, Z))` defined as the
    alternating sum of cyclic face pushforwards over all admissible insertions `y in P`. -/
def relHHBdry (P : FinPoset) (n : Nat) (α : RelHHChain P (n + 1)) : RelHHChain P n :=
  fun c => finSumInt (fun i : Fin (n + 2) =>
    altSign i.val * finSumInt (fun y : Fin P.card =>
      if hprev : P.le (c.verts ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩) y = true then
        if hnext : P.le y (c.verts ⟨if i.val = n + 1 then 0 else i.val, by split <;> omega⟩) = true then
          α (cyclicInsert P n c i y hprev hnext)
        else 0
      else 0))

/-! ## Pillar 3: Order Complex, Gerstenhaber-Schack Isomorphism, and `S^1` -/

/-- An `n`-simplex `sigma 0 <= sigma 1 <= ... <= sigma n` in the order complex (nerve) `N(P)`. -/
structure NerveSimplex (P : FinPoset) (n : Nat) where
  verts : Fin (n + 1) → Fin P.card
  step_le : ∀ i : Fin n,
    P.le (verts ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (verts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true

/-- Delete vertex `i` from an `(n + 1)`-simplex of `N(P)`. -/
def nerveFace (P : FinPoset) (n : Nat) (i : Fin (n + 2)) (σ : NerveSimplex P (n + 1)) :
    NerveSimplex P n where
  verts := fun j =>
    if j.val < i.val then
      σ.verts ⟨j.val, by omega⟩
    else
      σ.verts ⟨j.val + 1, by omega⟩
  step_le := fun j => by
    by_cases h1 : j.val < i.val
    · by_cases h2 : j.val + 1 < i.val
      · simp only [h1, h2, ↓reduceIte]
        exact σ.step_le ⟨j.val, by omega⟩
      · have heq : j.val + 1 = i.val := by omega
        simp only [h1, h2, ↓reduceIte]
        have s1 := σ.step_le ⟨j.val, by omega⟩
        have s2 := σ.step_le ⟨j.val + 1, by omega⟩
        exact P.le_trans _ _ _ s1 s2
    · have h2 : ¬ (j.val + 1 < i.val) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact σ.step_le ⟨j.val + 1, by omega⟩

/-- Simplicial `n`-cochains `C^n(N(P); Z)`. -/
abbrev SimpCochain (P : FinPoset) (n : Nat) : Type := NerveSimplex P n → Int

/-- Simplicial coboundary `delta_simp : C^n(N(P); Z) -> C^{n+1}(N(P); Z)`. -/
def simpCobdry (P : FinPoset) (n : Nat) (f : SimpCochain P n) : SimpCochain P (n + 1) :=
  fun σ => finSumInt (fun i : Fin (n + 2) => altSign i.val * f (nerveFace P n i σ))

/-- Elementary basis matrix `e_{a, b}` in `I(P, Z)` (equal to `1` at `(a, b)` if `a <= b`, else `0`). -/
def incBasis (P : FinPoset) (a b : Fin P.card) : IncAlg P :=
  fun u v => if u = a ∧ v = b ∧ P.le a b = true then 1 else 0

/-- Relative Hochschild `n`-cochain `phi in C^n_S(I(P, Z), I(P, Z))`, assigning to each
    composable `n`-chain `sigma` an element of `e_{sigma 0} I(P, Z) e_{sigma n}`. -/
structure RelHHCochain (P : FinPoset) (n : Nat) where
  eval : NerveSimplex P n → IncAlg P
  bimod : ∀ (σ : NerveSimplex P n) (u v : Fin P.card),
    (u ≠ σ.verts ⟨0, Nat.zero_lt_succ n⟩ ∨ v ≠ σ.verts ⟨n, Nat.lt_succ_self n⟩) →
    eval σ u v = 0

/-- Hochschild coboundary `delta_HH : C^n_S(I(P, Z), I(P, Z)) -> C^{n+1}_S(I(P, Z), I(P, Z))`
    defined directly via `incMul` (left action on `d_0`, interior faces `d_1..d_n`,
    right action on `d_{n+1}`). -/
def hhCobdryEval (P : FinPoset) (n : Nat) (φ : RelHHCochain P n)
    (σ : NerveSimplex P (n + 1)) : IncAlg P :=
  fun u v =>
    incMul P (incBasis P (σ.verts ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (σ.verts ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩))
      (φ.eval (nerveFace P n ⟨0, Nat.zero_lt_succ (n + 1)⟩ σ)) u v
    + finSumInt (fun k : Fin n =>
        altSign (k.val + 1) *
          φ.eval (nerveFace P n ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.isLt)⟩ σ) u v)
    + altSign (n + 1) *
        incMul P (φ.eval (nerveFace P n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ σ))
          (incBasis P (σ.verts ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
            (σ.verts ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) u v

/-- The 4-stratum face poset `P_{S^1}` of the circle `S^1`:
    vertices `0, 1` (`0`-cells) and edges `2, 3` (`1`-cells) with `0, 1 <= 2, 3`. -/
def circlePoset : FinPoset where
  card := 4
  le := fun x y => decide (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val))
  le_refl := fun x => by simp
  le_antisymm := fun x y hxy hyx => by
    simp only [decide_eq_true_eq] at hxy hyx
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · rcases hyx with rfl | ⟨hy2, _⟩
      · rfl
      · omega
  le_trans := fun x y z hxy hyz => by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy2, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · omega

/-! ## Pillar 4: Local Systems on `BG` (Group Algebras and Free Loop Space) -/

/-- Finite group on `Fin card`. -/
structure FinGrp where
  card : Nat
  card_pos : 0 < card
  one : Fin card
  mul : Fin card → Fin card → Fin card
  inv : Fin card → Fin card
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Integral group algebra `Z[G]`. -/
abbrev GrpAlg (G : FinGrp) : Type := Fin G.card → Int

/-- Convolution product in `Z[G]`. -/
def grpMul (G : FinGrp) (a b : GrpAlg G) : GrpAlg G :=
  fun x => finSumInt (fun g : Fin G.card => a g * b (G.mul (G.inv g) x))

/-- Pointwise addition in `Z[G]`. -/
def grpAdd (G : FinGrp) (a b : GrpAlg G) : GrpAlg G :=
  fun x => a x + b x

/-- Zero element of `Z[G]`. -/
def grpZero (G : FinGrp) : GrpAlg G :=
  fun _ => 0

/-- Commutator `[a, b] = a * b - b * a` in `Z[G]`. -/
def grpComm (G : FinGrp) (a b : GrpAlg G) : GrpAlg G :=
  fun x => grpMul G a b x - grpMul G b a x

/-- Sum of a finite list of elements of `Z[G]`. -/
def grpListSum (G : FinGrp) : List (GrpAlg G) → GrpAlg G
  | [] => grpZero G
  | a :: as => grpAdd G a (grpListSum G as)

/-- Membership in the commutator subgroup `[Z[G], Z[G]]`. -/
def InGrpCommSubgrp (G : FinGrp) (a : GrpAlg G) : Prop :=
  ∃ pairs : List (GrpAlg G × GrpAlg G),
    a = grpListSum G (pairs.map fun p => grpComm G p.1 p.2)

/-- Conjugacy relation on `G` (connected components of the free loop space `L BG`). -/
def IsConj (G : FinGrp) (g h : Fin G.card) : Prop :=
  ∃ k : Fin G.card, G.mul (G.mul k g) (G.inv k) = h

/-- Sum of `a in Z[G]` over the conjugacy class of `g` (class trace). -/
def conjClassSum (G : FinGrp) (a : GrpAlg G) (g : Fin G.card) : Int :=
  finSumInt (fun x : Fin G.card =>
    if (List.finRange G.card).any (fun k => decide (G.mul (G.mul k g) (G.inv k) = x)) then
      a x
    else 0)

/-- The cyclic group `Z / 2Z` on `Fin 2`. -/
def z2Grp : FinGrp where
  card := 2
  card_pos := by decide
  one := ⟨0, by decide⟩
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  mul_assoc := fun a b c => Fin.ext (by dsimp; omega)
  one_mul := fun a => Fin.ext (by dsimp; have := a.isLt; omega)
  mul_one := fun a => Fin.ext (by dsimp; have := a.isLt; omega)
  inv_mul := fun a => Fin.ext (by dsimp; have := a.isLt; omega)
  mul_inv := fun a => Fin.ext (by dsimp; have := a.isLt; omega)

/-- Absolute Hochschild boundary `b_0 : C_1(Z[G]) -> C_0(Z[G])`. -/
def grpHHBdry0 (G : FinGrp) (α : Fin G.card → Fin G.card → Int) : Fin G.card → Int :=
  fun x => finSumInt (fun g : Fin G.card =>
    α g (G.mul (G.inv g) x) - α (G.mul (G.inv g) x) g)

/-- Absolute Hochschild boundary `b_1 : C_2(Z[G]) -> C_1(Z[G])`. -/
def grpHHBdry1 (G : FinGrp) (β : Fin G.card → Fin G.card → Fin G.card → Int) :
    Fin G.card → Fin G.card → Int :=
  fun x y =>
    finSumInt (fun g : Fin G.card => β g (G.mul (G.inv g) x) y)
    - finSumInt (fun g : Fin G.card => β x g (G.mul (G.inv g) y))
    + finSumInt (fun g : Fin G.card => β (G.mul (G.inv g) x) y g)

/-! ## Main Theorem -/

/--
**Hochschild Homology and Cohomology of Constructible Sheaves (`mo-164197`)**:
1. **Pillar 1 (`HH_0(I(P, Z)) ~= Z^{|P|}`)**: For every finite poset `P`, `I(P, Z)` is an
   associative unital algebra, `[I(P, Z), I(P, Z)]` equals the exact kernel of the stratum
   diagonal trace `incDiag P`, and `incDiag P` surjects onto `Z^{|P|}`.
2. **Pillar 2 (`HH_n^S(I(P, Z)) = 0` for `n >= 1`)**: For every finite poset `P`, the
   relative Hochschild chain complex satisfies `b_n o b_{n+1} = 0`, `b_0 = 0`, and every
   `n`-cycle (`n >= 1`) is a boundary.
3. **Pillar 3 (Gerstenhaber-Schack `HH^*(I(P, Z)) ~= H^*(N(P); Z)` & `S^1` computation)**:
   For every finite poset `P`, `hhCobdryEval` preserves `RelHHCochain`, satisfies `delta^2 = 0`,
   and admits an explicit cochain isomorphism `RelHHCochain P n <-> SimpCochain P n` intertwining
   `hhCobdryEval` with `simpCobdry`. On `circlePoset`, `H^0(N(P_{S^1}); Z) ~= Z` and
   `H^1(N(P_{S^1}); Z) ~= Z`.
4. **Pillar 4 (Local systems / free loop space contrast)**:
   For every finite group `G`, `[Z[G], Z[G]]` equals the exact kernel of `conjClassSum G`
   (`HH_0(Z[G]) ~= Z[Conj(G)] = H_0(L BG; Z)`), with `conjClassSum G` invariant on `IsConj G`.
   On `Z[Z/2Z]`, `b_0 o b_1 = 0` and there exists a 1-cycle not in `im(b_1)` (`HH_1 != 0`).
-/
theorem main :
    -- Pillar 1: `HH_0(I(P, Z)) ~= Z^{|P|}`
    (∀ P : FinPoset,
      IsIncElem P (incOne P) ∧
      (∀ f g, IsIncElem P f → IsIncElem P g → IsIncElem P (incMul P f g)) ∧
      (∀ f, IsIncElem P f → incMul P (incOne P) f = f ∧ incMul P f (incOne P) = f) ∧
      (∀ f g h, IsIncElem P f → IsIncElem P g → IsIncElem P h →
        incMul P (incMul P f g) h = incMul P f (incMul P g h)) ∧
      (∀ h, IsIncElem P h → (InIncCommSubgrp P h ↔ incDiag P h = fun _ => 0)) ∧
      (∀ d : Fin P.card → Int, ∃ f : IncAlg P, IsIncElem P f ∧ incDiag P f = d)) ∧
    -- Pillar 2: Relative Hochschild homology `HH_n^S(I(P, Z)) = 0` for `n >= 1`
    (∀ P : FinPoset,
      (∀ n (α : RelHHChain P (n + 2)), relHHBdry P n (relHHBdry P (n + 1) α) = fun _ => 0) ∧
      (∀ α : RelHHChain P 1, relHHBdry P 0 α = fun _ => 0) ∧
      (∀ n (α : RelHHChain P (n + 1)),
        relHHBdry P n α = (fun _ => 0) →
        ∃ β : RelHHChain P (n + 2), relHHBdry P (n + 1) β = α)) ∧
    -- Pillar 3: Gerstenhaber-Schack cochain isomorphism & `S^1` cohomology computation
    (∀ P : FinPoset,
      ∃ (gs : ∀ n, RelHHCochain P n → SimpCochain P n)
        (gsInv : ∀ n, SimpCochain P n → RelHHCochain P n)
        (hhCobdry : ∀ n, RelHHCochain P n → RelHHCochain P (n + 1)),
        (∀ n φ σ, (hhCobdry n φ).eval σ = hhCobdryEval P n φ σ) ∧
        (∀ n φ, gsInv n (gs n φ) = φ) ∧
        (∀ n f, gs n (gsInv n f) = f) ∧
        (∀ n φ, gs (n + 1) (hhCobdry n φ) = simpCobdry P n (gs n φ)) ∧
        (∀ n f, simpCobdry P (n + 1) (simpCobdry P n f) = fun _ => 0) ∧
        (∀ n φ, (hhCobdry (n + 1) (hhCobdry n φ)).eval = fun _ => incZero P)) ∧
    ((∀ f : SimpCochain circlePoset 0,
        simpCobdry circlePoset 0 f = (fun _ => 0) ↔
        ∃ c : Int, ∀ σ : NerveSimplex circlePoset 0, f σ = c) ∧
     (∃ wind : SimpCochain circlePoset 1 → Int,
        (∀ f g, wind (fun σ => f σ + g σ) = wind f + wind g) ∧
        (∀ f : SimpCochain circlePoset 0, wind (simpCobdry circlePoset 0 f) = 0) ∧
        (∀ k : Int, ∃ ω : SimpCochain circlePoset 1,
          simpCobdry circlePoset 1 ω = (fun _ => 0) ∧ wind ω = k) ∧
        (∀ ω : SimpCochain circlePoset 1,
          simpCobdry circlePoset 1 ω = (fun _ => 0) →
          (wind ω = 0 ↔ ∃ f : SimpCochain circlePoset 0, simpCobdry circlePoset 0 f = ω)))) ∧
    -- Pillar 4: Local systems `Z[G]` (`HH_0 ~= Z[Conj(G)]`) and `HH_1(Z[Z/2Z]) != 0`
    ((∀ G : FinGrp,
        (∀ a g h, IsConj G g h → conjClassSum G a g = conjClassSum G a h) ∧
        (∀ a : GrpAlg G, InGrpCommSubgrp G a ↔ ∀ g : Fin G.card, conjClassSum G a g = 0)) ∧
     (∀ β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int,
        grpHHBdry0 z2Grp (grpHHBdry1 z2Grp β) = fun _ => 0) ∧
     (∃ z : Fin z2Grp.card → Fin z2Grp.card → Int,
        grpHHBdry0 z2Grp z = (fun _ => 0) ∧
        ∀ β : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → Int,
          grpHHBdry1 z2Grp β ≠ z)) := by
  sorry

end OMA.S_mo_164197
