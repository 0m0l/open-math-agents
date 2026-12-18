import Mathlib.Logic.Basic

/-!
# Minimal Models for the Cohomology of Semisimple Lie Algebras (`mo-460812`)

First-principles formalization of the Chevalley–Eilenberg differential graded algebra
`(Λ• g*, ∧, d_CE)` of a finite-dimensional rational Lie algebra `g`, Cartan's homotopy
calculus, the Casimir strong deformation retract onto the invariant sub-DGA
`((Λ• g*)^g, ∧, 0)` (a minimal chain-homotopy deformation retract and Sullivan minimal model
in characteristic `0`), an explicit 2-dimensional minimal model for the semisimple Lie algebra
`sl_2(ℚ)` (inside the 8-dimensional `CE(sl_2)`), and the nilpotent contrast of the
3-dimensional Heisenberg Lie algebra `h_3(ℚ)` (whose Chevalley–Eilenberg DGA already has
decomposable differential and admits no invariant deformation retract).
-/

namespace OMA.S_mo_460812

/-! ### Section 1: Constructive Rationals `ℚ` and Finite Sums -/

/-- Exact rational numbers represented as fractions `num / den` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Equality of rational numbers `a/b = c/d ↔ a·d = c·b`. -/
abbrev qEq (x y : Q) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- Embed an integer `k` as `k/1 ∈ ℚ`. -/
def qInt (k : Int) : Q := ⟨k, 1, Nat.zero_lt_one⟩

/-- Zero `0 ∈ ℚ`. -/
def qZero : Q := qInt 0

/-- One `1 ∈ ℚ`. -/
def qOne : Q := qInt 1

/-- One half `1/2 ∈ ℚ`. -/
def qHalf : Q := ⟨1, 2, by decide⟩

/-- Addition on `ℚ`. -/
def qAdd (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Negation on `ℚ`. -/
def qNeg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩

/-- Subtraction on `ℚ`. -/
def qSub (x y : Q) : Q := qAdd x (qNeg y)

/-- Multiplication on `ℚ`. -/
def qMul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Sign `(-1)^k ∈ ℚ`. -/
def signQ (k : Nat) : Q :=
  if k % 2 == 0 then qOne else qInt (-1)

/-- Finite sum of a `ℚ`-valued function over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => qZero
  | _ + 1, f => qAdd (f 0) (finSum (fun i => f i.succ))

/-! ### Section 2: Exterior Basis Masks and Exterior Algebra `Λ• g*` -/

/-- Exterior algebra basis masks of degree `≤ n`, represented as Boolean subsets of `Fin n`. -/
abbrev Mask (n : Nat) := Fin n → Bool

/-- Enumeration of all `2^n` masks on `Fin n`. -/
def allMasks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allMasks n).map (fun I i => Fin.cases false I i) ++
    (allMasks n).map (fun I i => Fin.cases true I i)

/-- Sum of a `ℚ`-valued function over all `2^n` exterior basis masks. -/
def maskSum {n : Nat} (f : Mask n → Q) : Q :=
  (allMasks n).foldr (fun I acc => qAdd (f I) acc) qZero

/-- Empty mask (degree `0`, representing `1 ∈ Λ^0 g*`). -/
def maskEmpty {n : Nat} : Mask n := fun _ => false

/-- Full mask (degree `n`, representing the top volume form in `Λ^n g*`). -/
def maskFull {n : Nat} : Mask n := fun _ => true

/-- Singleton mask `{i}` (degree `1`, representing `e^i ∈ Λ^1 g*`). -/
def maskSingle {n : Nat} (i : Fin n) : Mask n := fun j => decide (j = i)

/-- Insert `i` into mask `I`. -/
def maskSet {n : Nat} (I : Mask n) (i : Fin n) : Mask n :=
  fun j => if j = i then true else I j

/-- Remove `i` from mask `I`. -/
def maskClear {n : Nat} (I : Mask n) (i : Fin n) : Mask n :=
  fun j => if j = i then false else I j

/-- Finite Boolean universal quantifier over `Fin n`. -/
def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => f 0 && finAll (fun i => f i.succ)

/-- Finite count of `true` values of a Boolean predicate on `Fin n`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + finCount (fun i => f i.succ)

/-- Finite natural-number sum over `Fin n`. -/
def finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finNatSum (fun i => f i.succ)

/-- Boolean equality of masks. -/
def maskEq {n : Nat} (I J : Mask n) : Bool :=
  finAll (fun i => I i == J i)

/-- Disjointness of two masks. -/
def maskDisjoint {n : Nat} (I J : Mask n) : Bool :=
  finAll (fun i => !(I i && J i))

/-- Union of two masks. -/
def maskUnion {n : Nat} (I J : Mask n) : Mask n :=
  fun i => I i || J i

/-- Exterior degree `|I|` of a mask `I`. -/
def maskDeg {n : Nat} (I : Mask n) : Nat :=
  finCount I

/-- Number of indices `j < i` present in `I`. -/
def maskCountBelow {n : Nat} (I : Mask n) (i : Fin n) : Nat :=
  finCount (fun j => decide (j.val < i.val) && I j)

/-- Number of inversions `|{(i, j) | i ∈ I, j ∈ J, i > j}|` for the wedge product `e^I ∧ e^J`. -/
def maskInvCount {n : Nat} (I J : Mask n) : Nat :=
  finNatSum (fun j => if J j then finCount (fun i => decide (j.val < i.val) && I i) else 0)

/-- An element of the exterior algebra `Λ• (ℚ^n)*` in the canonical basis `{e^I}`. -/
abbrev Form (n : Nat) := Mask n → Q

/-- Coordinatewise rational equality of exterior forms. -/
def formEq {n : Nat} (α β : Form n) : Prop :=
  ∀ I : Mask n, qEq (α I) (β I)

/-- Zero form. -/
def formZero {n : Nat} : Form n := fun _ => qZero

/-- Addition of exterior forms. -/
def formAdd {n : Nat} (α β : Form n) : Form n := fun I => qAdd (α I) (β I)

/-- Subtraction of exterior forms. -/
def formSub {n : Nat} (α β : Form n) : Form n := fun I => qSub (α I) (β I)

/-- Negation of an exterior form. -/
def formNeg {n : Nat} (α : Form n) : Form n := fun I => qNeg (α I)

/-- Scalar multiplication of an exterior form. -/
def formScale {n : Nat} (c : Q) (α : Form n) : Form n := fun I => qMul c (α I)

/-- Basis exterior monomial `e^I`. -/
def formBasis {n : Nat} (I : Mask n) : Form n :=
  fun J => if maskEq I J then qOne else qZero

/-- Multiplicative unit `1 = e^∅ ∈ Λ^0`. -/
def formOne {n : Nat} : Form n := formBasis maskEmpty

/-- Basis 1-form `e^i ∈ Λ^1`. -/
def formGen {n : Nat} (i : Fin n) : Form n := formBasis (maskSingle i)

/-- A form is homogeneous of degree `p` if it vanishes on all masks of degree `≠ p`. -/
def formHomog {n : Nat} (p : Nat) (α : Form n) : Prop :=
  ∀ I : Mask n, maskDeg I ≠ p → qEq (α I) qZero

/-- Exterior (wedge) product `α ∧ β` on `Λ• (ℚ^n)*`. -/
def wedge {n : Nat} (α β : Form n) : Form n := fun K =>
  maskSum (fun I => maskSum (fun J =>
    if maskDisjoint I J && maskEq (maskUnion I J) K then
      qMul (signQ (maskInvCount I J)) (qMul (α I) (β J))
    else qZero))

/-- Left exterior multiplication by the basis 1-form `e^a`. -/
def wedgeGen {n : Nat} (a : Fin n) (α : Form n) : Form n := fun K =>
  if K a then qMul (signQ (maskCountBelow K a)) (α (maskClear K a)) else qZero

/-- Interior product (contraction) `ι_{e_a} : Λ^p → Λ^{p-1}`. -/
def iota {n : Nat} (a : Fin n) (α : Form n) : Form n := fun K =>
  if K a then qZero else qMul (signQ (maskCountBelow K a)) (α (maskSet K a))

/-! ### Section 3: Finite-Dimensional Lie Algebras & Chevalley–Eilenberg DGA -/

/-- A finite-dimensional Lie algebra of dimension `n` over `ℚ`, specified by its
structure constants `c a b k` where `[e_a, e_b] = ∑_k c a b k · e_k`. -/
structure FinDimLieAlg (n : Nat) where
  c : Fin n → Fin n → Fin n → Q
  anti_self : ∀ a k, qEq (c a a k) qZero
  anti_symm : ∀ a b k, qEq (c a b k) (qNeg (c b a k))
  jacobi : ∀ a b d l,
    qEq (finSum (fun m =>
      qAdd (qAdd (qMul (c a b m) (c m d l)) (qMul (c b d m) (c m a l)))
           (qMul (c d a m) (c m b l)))) qZero

/-- Coadjoint Lie derivative `L_{e_a} : Λ^p g* → Λ^p g*`, acting on 1-forms by
`(L_{e_a} e^m)(e_j) = -e^m([e_a, e_j]) = -c_{a,j}^m` and extended as a degree-0 derivation. -/
def lieDeriv {n : Nat} (L : FinDimLieAlg n) (a : Fin n) (α : Form n) : Form n := fun K =>
  finSum (fun j => finSum (fun m => qMul (qNeg (L.c a j m)) (wedgeGen j (iota m α) K)))

/-- Chevalley–Eilenberg differential `d_CE : Λ^p g* → Λ^{p+1} g*`, given by
`d_CE ω = (1/2) ∑_k e^k ∧ L_{e_k} ω`. -/
def dCE {n : Nat} (L : FinDimLieAlg n) (α : Form n) : Form n := fun K =>
  qMul qHalf (finSum (fun k => wedgeGen k (lieDeriv L k α) K))

/-- `g`-invariance of an exterior form: `L_{e_a} α = 0` for every basis element `e_a`. -/
def IsInvariant {n : Nat} (L : FinDimLieAlg n) (α : Form n) : Prop :=
  ∀ a : Fin n, formEq (lieDeriv L a α) formZero

/-- Casimir operator `C = ∑_{a,b} g^{ab} L_{e_a} L_{e_b}` associated to a tensor `gInv`. -/
def casimirOp {n : Nat} (L : FinDimLieAlg n) (gInv : Fin n → Fin n → Q)
    (α : Form n) : Form n := fun K =>
  finSum (fun a => finSum (fun b => qMul (gInv a b) (lieDeriv L a (lieDeriv L b α) K)))

/-- Casimir homotopy operator `h = ∑_{a,b} g^{ab} ι_{e_a} L_{e_b}` satisfying `d h + h d = C`. -/
def casimirHomotopy {n : Nat} (L : FinDimLieAlg n) (gInv : Fin n → Fin n → Q)
    (α : Form n) : Form n := fun K =>
  finSum (fun a => finSum (fun b => qMul (gInv a b) (iota a (lieDeriv L b α) K)))

/-- A minimal chain-homotopy strong deformation retract (SDR) of the Chevalley–Eilenberg DGA
`CE(g)` onto the zero-differential invariant sub-DGA `((Λ• g*)^g, 0)`. -/
structure IsInvariantSDR {n : Nat} (L : FinDimLieAlg n)
    (P : Form n → Form n) (H : Form n → Form n) : Prop where
  proj_inv : ∀ α, IsInvariant L (P α)
  proj_id_on_inv : ∀ α, IsInvariant L α → formEq (P α) α
  proj_chain : ∀ α, formEq (P (dCE L α)) formZero
  homotopy_eq : ∀ α, formEq (formAdd (dCE L (H α)) (H (dCE L α))) (formSub α (P α))
  side_PH : ∀ α, formEq (P (H α)) formZero
  side_Hi : ∀ α, IsInvariant L α → formEq (H α) formZero

/-- Casimir splitting data `(P, G)` on `Λ• g*`: a projection `P` onto invariants and a
`d_CE`-commuting Green operator `G` inverting the Casimir operator on `ker P`. -/
structure HasCasimirSplitting {n : Nat} (L : FinDimLieAlg n)
    (gInv : Fin n → Fin n → Q) (P G : Form n → Form n) : Prop where
  proj_inv : ∀ α, IsInvariant L (P α)
  proj_id_on_inv : ∀ α, IsInvariant L α → formEq (P α) α
  G_congr : ∀ α β, formEq α β → formEq (G α) (G β)
  G_linear_add : ∀ α β, formEq (G (formAdd α β)) (formAdd (G α) (G β))
  G_comm_dCE : ∀ α, formEq (dCE L (G α)) (G (dCE L α))
  G_casimir : ∀ α, formEq (G (casimirOp L gInv α)) (formSub α (P α))
  PG_zero : ∀ α, formEq (P (G α)) formZero

/-! ### Section 4: Concrete Witnesses (`sl_2(ℚ)` and Heisenberg `h_3(ℚ)`) -/

/-- Structure constants of `sl_2(ℚ)` in the Chevalley basis `(e_0, e_1, e_2) = (H, E, F)`:
`[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
def sl2C (a b k : Fin 3) : Q :=
  match a.val, b.val, k.val with
  | 0, 1, 1 => qInt 2
  | 1, 0, 1 => qInt (-2)
  | 0, 2, 2 => qInt (-2)
  | 2, 0, 2 => qInt 2
  | 1, 2, 0 => qInt 1
  | 2, 1, 0 => qInt (-1)
  | _, _, _ => qZero

/-- The 3-dimensional simple Lie algebra `sl_2(ℚ)`. -/
def sl2LieAlg : FinDimLieAlg 3 where
  c := sl2C
  anti_self := by decide
  anti_symm := by decide
  jacobi := by decide

/-- Structure constants of the 3-dimensional nilpotent Heisenberg Lie algebra `h_3(ℚ)`
in basis `(e_0, e_1, e_2) = (X, Y, Z)`: `[X, Y] = Z`. -/
def heisC (a b k : Fin 3) : Q :=
  match a.val, b.val, k.val with
  | 0, 1, 2 => qInt 1
  | 1, 0, 2 => qInt (-1)
  | _, _, _ => qZero

/-- The 3-dimensional nilpotent Heisenberg Lie algebra `h_3(ℚ)`. -/
def heisLieAlg : FinDimLieAlg 3 where
  c := heisC
  anti_self := by decide
  anti_symm := by decide
  jacobi := by decide

/-! ### Section 5: Main Theorem -/

/-- Main theorem for `mo-460812`:
1. **Chevalley–Eilenberg DGA & Cartan Calculus**: For every finite-dimensional rational Lie
   algebra `L`, `d_CE² = 0`, Cartan's magic formula `d_CE ∘ ι_a + ι_a ∘ d_CE = L_a` holds,
   `d_CE` is a graded derivation of `∧`, and the `g`-invariant forms `(Λ• g*)^g` form a
   sub-DGA with identically vanishing differential `d_CE = 0`.
2. **Casimir Minimal Model / Strong Deformation Retract Theorem**: For any tensor `gInv`,
   `d_CE ∘ h + h ∘ d_CE = C`; whenever `(P, G)` is a Casimir splitting, `(P, G ∘ h)` is a
   minimal chain-homotopy strong deformation retract of `CE(g)` onto `((Λ• g*)^g, 0)`, so every
   cocycle is cohomologous to a unique invariant form and no nonzero invariant form is exact.
3. **Semisimple Witness (`sl_2(ℚ)`)**: `sl_2(ℚ)` admits a full strong deformation retract
   `(P, H)` with `H² = 0` onto `(Λ• sl_2*)^sl_2`, which is 2-dimensional (spanned by `1 ∈ Λ^0`
   and the Cartan 3-form `ω_3 ∈ Λ^3`, strictly smaller than `dim Λ• sl_2* = 8`) and has
   `d_CE = 0`, forming a Sullivan minimal model `Λ(ω_3)` of `H•(sl_2)`.
4. **Nilpotent Contrast (`h_3(ℚ)`)**: For the 3-dimensional Heisenberg Lie algebra, `d_CE` is
   already decomposable (`d_CE e^0 = 0`, `d_CE e^1 = 0`, `d_CE e^2 = -e^0 ∧ e^1`), while the
   cocycle `e^0 ∧ e^2` is not cohomologous to any invariant form, so `CE(h_3)` admits no
   invariant strong deformation retract. -/
theorem main :
    (∀ (n : Nat) (L : FinDimLieAlg n),
      (∀ α, formEq (dCE L (dCE L α)) formZero) ∧
      (∀ a α, formEq (formAdd (dCE L (iota a α)) (iota a (dCE L α))) (lieDeriv L a α)) ∧
      (∀ p α β, formHomog p α →
        formEq (dCE L (wedge α β))
          (formAdd (wedge (dCE L α) β) (formScale (signQ p) (wedge α (dCE L β))))) ∧
      (∀ α, IsInvariant L α → formEq (dCE L α) formZero) ∧
      IsInvariant L formOne ∧
      (∀ α β, IsInvariant L α → IsInvariant L β → IsInvariant L (wedge α β))) ∧
    (∀ (n : Nat) (L : FinDimLieAlg n) (gInv : Fin n → Fin n → Q)
       (P G : Form n → Form n),
      (∀ α, formEq (formAdd (dCE L (casimirHomotopy L gInv α)) (casimirHomotopy L gInv (dCE L α)))
        (casimirOp L gInv α)) ∧
      (HasCasimirSplitting L gInv P G →
        IsInvariantSDR L P (fun α => G (casimirHomotopy L gInv α)) ∧
        (∀ α, formEq (dCE L α) formZero → ∃ β, formEq (formSub α (P α)) (dCE L β)) ∧
        (∀ α, IsInvariant L α → (∃ β, formEq α (dCE L β)) → formEq α formZero))) ∧
    ((∃ P H, IsInvariantSDR sl2LieAlg P H ∧ (∀ α, formEq (H (H α)) formZero)) ∧
      (∀ α, IsInvariant sl2LieAlg α ↔
        ∀ I : Mask 3, I ≠ maskEmpty → I ≠ maskFull → qEq (α I) qZero)) ∧
    ((formEq (dCE heisLieAlg (formGen 0)) formZero ∧
      formEq (dCE heisLieAlg (formGen 1)) formZero ∧
      formEq (dCE heisLieAlg (formGen 2)) (formNeg (wedge (formGen 0) (formGen 1)))) ∧
      formEq (dCE heisLieAlg (wedge (formGen 0) (formGen 2))) formZero ∧
      (∀ β, ¬ formEq (dCE heisLieAlg β) (wedge (formGen 0) (formGen 2))) ∧
      (∀ α, IsInvariant heisLieAlg α →
        ∀ β, ¬ formEq (formSub (wedge (formGen 0) (formGen 2)) α) (dCE heisLieAlg β)) ∧
      ¬ ∃ P H, IsInvariantSDR heisLieAlg P H) := by
  sorry

end OMA.S_mo_460812
