import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 304437: Uniqueness of Chern classes for torsion-free and coherent sheaves on P^n

On projective space P^n, the Chow ring is A*(P^n) = Z[h]/(h^{n+1}). Every total Chern class
lies in the multiplicative abelian group 1 + h A*(P^n) of truncated polynomials with constant
term 1, where every element has a unique multiplicative inverse.

For any coherent (in particular, torsion-free) sheaf F admitting a finite locally free
resolution 0 → E_m → ... → E_1 → E_0 → F → 0 (guaranteed on P^n by Hilbert's syzygy theorem),
Whitney's sum formula on short exact sequences uniquely forces the alternating product
  c(F) = ∏_{j=0}^m c(E_j)^{(-1)^j}  in  A*(P^n).
Hence any two assignments of total Chern classes satisfying Whitney's formula and agreeing
on locally free sheaves (or on line bundles O_{P^n}(d) via splitting into line-bundle sums)
must coincide on every coherent and torsion-free sheaf. As a concrete non-locally-free
torsion-free example, the Koszul resolution of the ideal sheaf I_L of a codimension-2 linear
subspace L ⊂ P^n uniquely determines c_0(I_L) = 1, c_1(I_L) = 0, and c_k(I_L) = 2^{k-2}
for all 2 ≤ k ≤ n.
-/

namespace OMA.S_mo_304437

/-- Elements of the Chow ring A*(P^n) = Z[h]/(h^{n+1}) as coefficient tuples. -/
abbrev ChowPn (n : Nat) := Fin (n + 1) → Int

/-- Safe coefficient extraction, returning 0 in degrees strictly above n. -/
def coeffOrZero {n : Nat} (f : ChowPn n) (i : Nat) : Int :=
  if h : i ≤ n then f ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- Finite sum ∑_{i=0}^{m-1} g(i). -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, g => sumRange m g + g m

/-- Bounded-index finite sum ∑_{j=0}^{m-1} g(j) with proof j < m for well-founded recursion. -/
def sumBelow : (m : Nat) → ((j : Nat) → j < m → Int) → Int
  | 0, _ => 0
  | m + 1, g => sumBelow m (fun j hj => g j (Nat.lt_succ_of_lt hj)) + g m (Nat.lt_succ_self m)

/-- Multiplicative identity 1 ∈ A*(P^n). -/
def chowOne (n : Nat) : ChowPn n :=
  fun k => if k.val = 0 then 1 else 0

/-- Truncated Cauchy multiplication in A*(P^n) = Z[h]/(h^{n+1}). -/
def chowMul {n : Nat} (f g : ChowPn n) : ChowPn n :=
  fun k => sumRange (k.val + 1) (fun i => coeffOrZero f i * coeffOrZero g (k.val - i))

/-- Total Chern class c(O_{P^n}(d)) = 1 + d h ∈ A*(P^n) of a line bundle. -/
def chowLine (n : Nat) (d : Int) : ChowPn n :=
  fun k => if k.val = 0 then 1 else if k.val = 1 then d else 0

/-- Predicate for total Chern classes (constant term 1, i.e. elements of 1 + h A*(P^n)). -/
def IsUnitChern {n : Nat} (c : ChowPn n) : Prop :=
  c ⟨0, Nat.zero_lt_succ n⟩ = 1

/-- Recursive coefficient formula for the multiplicative inverse of a unit total Chern class. -/
def chowInvCoeff (n : Nat) (c : ChowPn n) : Nat → Int
  | 0 => 1
  | k + 1 => -(sumBelow (k + 1) (fun j _ => coeffOrZero c (k + 1 - j) * chowInvCoeff n c j))
termination_by k => k

/-- Multiplicative inverse in 1 + h A*(P^n) ⊂ A*(P^n). -/
def chowInv (n : Nat) (c : ChowPn n) : ChowPn n :=
  fun k => chowInvCoeff n c k.val

/-- Finite locally free resolution 0 → E_m → ... → E_0 → F → 0 encoded inductively via
short exact sequences 0 → K → E → F → 0. -/
inductive HasRes {Shv : Type*} (Exact : Shv → Shv → Shv → Prop) (LocFree : Shv → Prop) :
    Shv → List Shv → Prop
  | single {E : Shv} (hE : LocFree E) : HasRes Exact LocFree E [E]
  | step {F K E : Shv} {rest : List Shv} (hE : LocFree E) (hex : Exact K E F)
      (hrest : HasRes Exact LocFree K rest) : HasRes Exact LocFree F (E :: rest)

/-- Alternating product ∏_{j=0}^m c(E_j)^{(-1)^j} in A*(P^n) along a resolution list. -/
def altChern {Shv : Type*} {n : Nat} (c : Shv → ChowPn n) : List Shv → ChowPn n
  | [] => chowOne n
  | E :: rest => chowMul (c E) (chowInv n (altChern c rest))

/-- Finite direct sum of line bundles O(d_1) ⊕ ... ⊕ O(d_r) built via short exact sequences. -/
inductive IsLineSum {Shv : Type*} (Exact : Shv → Shv → Shv → Prop) (line : Int → Shv) :
    Shv → List Int → Prop
  | single (d : Int) : IsLineSum Exact line (line d) [d]
  | cons {A B : Shv} {d : Int} {ds : List Int} (hex : Exact (line d) B A)
      (hA : IsLineSum Exact line A ds) : IsLineSum Exact line B (d :: ds)

/-- Total Chern class of a direct sum of line bundles ∏_i (1 + d_i h) in A*(P^n). -/
def prodLine (n : Nat) : List Int → ChowPn n
  | [] => chowOne n
  | d :: ds => chowMul (chowLine n d) (prodLine n ds)

/-- Main theorem for MO 304437:
1. Ring and unit-group structure of A*(P^n) = Z[h]/(h^{n+1}): chowMul is commutative,
   associative, with identity chowOne, preserves IsUnitChern, and every unit total Chern
   class c has a unique inverse chowInv n c in A*(P^n).
2. Uniqueness and resolution independence of Chern classes for coherent/torsion-free sheaves:
   any Whitney-additive assignment c on exact sequences is uniquely forced to equal
   altChern c res on any finite locally free resolution res; hence any two such assignments
   agreeing on locally free sheaves coincide on all sheaves with finite locally free
   resolutions, and altChern c res is independent of the chosen resolution.
3. Splitting-sum uniqueness on P^n: Whitney's formula together with line-bundle normalization
   c(O(d)) = 1 + d h uniquely determines c on finite direct sums of line bundles (as prodLine)
   and hence on every sheaf resolved by direct sums of line bundles.
4. Explicit torsion-free non-locally-free sheaf: the Koszul resolution
   0 → O(-2) → O(-1)^2 → I_L → 0 of the ideal sheaf of a codimension-2 linear subspace
   uniquely yields c_0(I_L) = 1, c_1(I_L) = 0, and c_k(I_L) = 2^{k-2} for all 2 ≤ k ≤ n. -/
theorem main :
    (∀ n : Nat,
        (∀ f g : ChowPn n, chowMul f g = chowMul g f) ∧
        (∀ f g h : ChowPn n, chowMul (chowMul f g) h = chowMul f (chowMul g h)) ∧
        (∀ f : ChowPn n, chowMul f (chowOne n) = f) ∧
        (∀ f g : ChowPn n, IsUnitChern f → IsUnitChern g → IsUnitChern (chowMul f g)) ∧
        (∀ c : ChowPn n, IsUnitChern c →
          IsUnitChern (chowInv n c) ∧
          chowMul c (chowInv n c) = chowOne n ∧
          (∀ d : ChowPn n, chowMul c d = chowOne n → d = chowInv n c))) ∧
    (∀ (n : Nat) (Shv : Type) (Exact : Shv → Shv → Shv → Prop) (LocFree : Shv → Prop),
        (∀ (c : Shv → ChowPn n),
          (∀ F, IsUnitChern (c F)) →
          (∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) →
          ∀ F res, HasRes Exact LocFree F res → c F = altChern c res) ∧
        (∀ (c1 c2 : Shv → ChowPn n),
          (∀ F, IsUnitChern (c1 F)) →
          (∀ F, IsUnitChern (c2 F)) →
          (∀ A B C, Exact A B C → c1 B = chowMul (c1 A) (c1 C)) →
          (∀ A B C, Exact A B C → c2 B = chowMul (c2 A) (c2 C)) →
          (∀ E, LocFree E → c1 E = c2 E) →
          ∀ F res, HasRes Exact LocFree F res → c1 F = c2 F) ∧
        (∀ (c : Shv → ChowPn n),
          (∀ F, IsUnitChern (c F)) →
          (∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) →
          ∀ F res1 res2, HasRes Exact LocFree F res1 → HasRes Exact LocFree F res2 →
            altChern c res1 = altChern c res2)) ∧
    (∀ (n : Nat) (Shv : Type) (Exact : Shv → Shv → Shv → Prop) (line : Int → Shv)
        (c : Shv → ChowPn n),
        (∀ F, IsUnitChern (c F)) →
        (∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) →
        (∀ d : Int, c (line d) = chowLine n d) →
        (∀ E ds, IsLineSum Exact line E ds → c E = prodLine n ds) ∧
        (∀ (c' : Shv → ChowPn n),
          (∀ F, IsUnitChern (c' F)) →
          (∀ A B C, Exact A B C → c' B = chowMul (c' A) (c' C)) →
          (∀ d : Int, c' (line d) = chowLine n d) →
          ∀ F res, HasRes Exact (fun E => ∃ ds, IsLineSum Exact line E ds) F res →
            c F = c' F)) ∧
    (∀ n : Nat,
        let cIL := chowMul (chowMul (chowLine n (-1)) (chowLine n (-1)))
          (chowInv n (chowLine n (-2)))
        ∀ k : Fin (n + 1),
          (k.val = 0 → cIL k = 1) ∧
          (k.val = 1 → cIL k = 0) ∧
          (2 ≤ k.val → cIL k = ((2 ^ (k.val - 2) : Nat) : Int))) := by
  sorry

end OMA.S_mo_304437
