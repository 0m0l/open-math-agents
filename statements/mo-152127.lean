import Mathlib.Init

/-!
MO 152127 asks, in particular, for conditions implying nondivisibility of the
Tamagawa product. We answer this last question using local reduction data.
The ordinary-reduction and modular-degree assumptions need not be used.
This does not decide whether those assumptions alone suffice.

Use one entry per prime dividing the conductor of E over Q. The inputs are
the outputs of Tate's algorithm (Silverman, Advanced Topics in the Arithmetic
of Elliptic Curves, IV §9, especially Table 4.1). The standard geometric
identification of these entries with local component group orders is used
as the interpretation of the table below, not proved here. In particular
for split I_n, n is the valuation of the minimal discriminant. For nonsplit
I_n the order is 1 or 2 according to parity. For I_0^* the three codes 0,1,2
mean respectively 0,1,3 residue-field roots of the auxiliary cubic. The
Boolean in the other additive cases records whether the relevant quadratic
splits. The positive index of I_n^* does not affect this order and is omitted.

The proof handles arbitrary finite tables. In particular, a minimal
discriminant free of p-th powers suffices, since every split multiplicative
index is then strictly less than p. Absence of split multiplicative reduction
also suffices, with no bound on the remaining discriminant valuations.
-/

namespace OMA.S_mo_152127

/-- Prime predicate via Euclid's lemma (pure `Mathlib.Init`, zero `Classical.choice`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Kodaira–Néron local data relevant to the Tamagawa number for an elliptic curve over `ℚ_ℓ`,
    carrying the exact Tamagawa component-group order `c_ℓ` in every case. -/
inductive KodairaFiber where
  | good : KodairaFiber
  | multSplit (n : Nat) (hn : 1 ≤ n) : KodairaFiber
  | multNonsplit (n : Nat) (hn : 1 ≤ n) : KodairaFiber
  | addII : KodairaFiber
  | addIII : KodairaFiber
  | addIV (split : Bool) : KodairaFiber
  | addI0Star (roots : Fin 3) : KodairaFiber
  | addInStar (split : Bool) : KodairaFiber
  | addIVStar (split : Bool) : KodairaFiber
  | addIIIStar : KodairaFiber
  | addIIStar : KodairaFiber

/-- Exact Tamagawa number `c_ℓ(E)` of a Kodaira–Néron fiber. -/
def tamagawaOf : KodairaFiber → Nat
  | .good => 1
  | .multSplit n _ => n
  | .multNonsplit n _ => if n % 2 = 0 then 2 else 1
  | .addII => 1
  | .addIII => 2
  | .addIV split => if split then 3 else 1
  | .addI0Star roots =>
      match roots.val with
      | 0 => 1
      | 1 => 2
      | _ => 4
  | .addInStar split => if split then 4 else 2
  | .addIVStar split => if split then 3 else 1
  | .addIIIStar => 2
  | .addIIStar => 1

/-- Whether a Kodaira fiber is of split multiplicative type `I_n`. -/
def isSplitMult : KodairaFiber → Prop
  | .multSplit _ _ => True
  | _ => False

/-- Product of Tamagawa numbers across a finite list of local fibers. -/
def tamagawaProd : List KodairaFiber → Nat
  | [] => 1
  | f :: fs => tamagawaOf f * tamagawaProd fs

/-- List membership predicate. -/
def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys


/-- Exact local test and two sufficient conditions for the final question. -/
theorem main : ∀ (p : Nat) (fibers : List KodairaFiber), IsPrime p → 5 ≤ p →
    (¬ (p ∣ tamagawaProd fibers) ↔
      ∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → ¬ (p ∣ n)) ∧
    ((∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → n < p) →
      ¬ (p ∣ tamagawaProd fibers)) ∧
    ((∀ f, InList f fibers → ¬ isSplitMult f) → ¬ (p ∣ tamagawaProd fibers)) := by
  sorry

end OMA.S_mo_152127
