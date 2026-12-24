import Mathlib.Init

/-!
# Formalization of MathOverflow 257829: Did Kleene constructively prove Brouwer's axioms?

This file formalizes the metamathematical content of Kleene's function realizability
(`K_2`, Kleene–Vesley 1965 / Kleene 1969) for intuitionistic analysis (`FIM = M + BI_D + AC_11`)
and its exact relationship to Brouwer's Continuous Choice (`AC_11`), Weak Continuity (`WC-N`),
Decidable Bar Induction (`BI_D`), the Decidable Fan Theorem (`FT_D`), and the Limited Principle
of Omniscience (`LPO`).

All definitions are purely constructive (zero `Classical.choice`). The main theorem `main`
establishes five results that together resolve the question:
1. Kleene's second algebra `K_2` on Baire space is deterministic and closed under identity,
   constants, pairing, projections, and continuous composition.
2. In `K_2` realizability, Brouwer's Continuous Choice (`AC_11`) has a single uniform Kleene
   realizer, every realized `∀ α ∃ n R(α, n)` satisfies Weak Continuity (`WC-N`), and `⊥`
   has no realizer.
3. Constructively, Weak Continuity (`WC-N`) and Continuous Choice (`AC_11`) both refute `LPO`,
   so Brouwer's continuity axioms cannot be proved in any constructive system compatible with
   classical logic; Kleene's realizability establishes relative consistency rather than a
   constructive proof in `M` or `BISH`.
4. Decidable Bar Induction (`BI_D`) implies the Decidable Fan Theorem (`FT_D`), holds
   unconditionally for bounded bars, and transfers metatheoretically to Kleene-realized bars.
5. No Kleene realizer in `K_2` can realize `LPO`, giving a clean semantic separation between
   Kleene's realizability model (where `AC_11` and `WC-N` hold and `LPO` fails) and classical
   models (where `LPO` holds and `WC-N` fails).
-/

namespace OMA.S_mo_257829

/-- Baire space `ℕ → ℕ`. -/
abbrev Baire := Nat → Nat

/-- Triangular numbers `tri n = n (n + 1) / 2`. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- Cantor pairing function `ℕ × ℕ → ℕ`. -/
def pair (a b : Nat) : Nat :=
  tri (a + b) + b

/-- Bounded search step for the inverse of Cantor pairing. -/
def unpairStep (z : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | s + 1 =>
    if tri s ≤ z ∧ z < tri (s + 1) then
      (s - (z - tri s), z - tri s)
    else
      unpairStep z s

/-- Constructive inverse of `pair`. -/
def unpair (z : Nat) : Nat × Nat :=
  unpairStep z (z + 1)

/-- Injective Gödel coding of finite sequences of natural numbers. -/
def codeSeq : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (codeSeq xs) + 1

/-- Fuel-bounded decoder for `codeSeq`. -/
def decodeSeqAux : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 =>
    let p := unpair n
    p.1 :: decodeSeqAux fuel p.2

/-- Constructive inverse of `codeSeq`. -/
def decodeSeq (n : Nat) : List Nat :=
  decodeSeqAux n n

/-- Finite prefix `[α 0, α 1, ..., α (n - 1)]` of a Baire-space sequence `α`. -/
def prefixList (α : Baire) : Nat → List Nat
  | 0 => []
  | n + 1 => prefixList α n ++ [α n]

/-- Two Baire-space sequences agree on all indices `< m`. -/
def EqOnPrefix (α β : Baire) (m : Nat) : Prop :=
  ∀ i, i < m → α i = β i

/-- Interleaving pairing of two Baire-space sequences. -/
def pairBaire (α β : Baire) : Baire :=
  fun n => if n % 2 = 0 then α (n / 2) else β (n / 2)

/-- First projection from `pairBaire`. -/
def fstBaire (γ : Baire) : Baire :=
  fun n => γ (2 * n)

/-- Second projection from `pairBaire`. -/
def sndBaire (γ : Baire) : Baire :=
  fun n => γ (2 * n + 1)

/-- Kleene's continuous functional application producing a single natural number `y`. -/
def KleeneVal (e α : Baire) (y : Nat) : Prop :=
  ∃ k, e (codeSeq (prefixList α k)) = y + 1 ∧
       ∀ j, j < k → e (codeSeq (prefixList α j)) = 0

/-- Kleene's second algebra `K_2`: continuous partial application `e | α = β`. -/
def KleeneApplies (e α β : Baire) : Prop :=
  ∀ n, ∃ k, e (codeSeq (n :: prefixList α k)) = β n + 1 ∧
            ∀ j, j < k → e (codeSeq (n :: prefixList α j)) = 0

/-- Weak Continuity for Numbers (`WC-N`). -/
def WC_N : Prop :=
  ∀ R : Baire → Nat → Prop,
    (∀ α, ∃ n, R α n) →
    ∀ α, ∃ n m, ∀ β, EqOnPrefix α β m → R β n

/-- Brouwer's Continuous Choice for Numbers (`AC_10` with continuous modulus). -/
def AC_10_cont : Prop :=
  ∀ R : Baire → Nat → Prop,
    (∀ α, ∃ n, R α n) →
    ∃ e : Baire, ∀ α, ∃ n, KleeneVal e α n ∧ R α n

/-- Brouwer's Continuous Choice for Functions (`AC_11` in `FIM`). -/
def AC_11_cont : Prop :=
  ∀ R : Baire → Baire → Prop,
    (∀ α, ∃ β, R α β) →
    ∃ e : Baire, ∀ α, ∃ β, KleeneApplies e α β ∧ R α β

/-- Limited Principle of Omniscience (`LPO`, the `Σ⁰₁` instance of Excluded Middle). -/
def LPO : Prop :=
  ∀ α : Baire, (∃ n, α n ≠ 0) ∨ (∀ n, α n = 0)

/-- Kleene realizability of `∀ α ∃ β R(α, β)` where `R s α β` means `s ⊩ Φ(α, β)`. -/
def RealizesForallExistsBaire (R : Baire → Baire → Baire → Prop) (e : Baire) : Prop :=
  ∀ α, ∃ β s, KleeneApplies e α (pairBaire β s) ∧ R s α β

/-- Kleene realizability of the conclusion `∃ f ∀ α R(α, f | α)` of `AC_11`. -/
def RealizesAC11Concl (R : Baire → Baire → Baire → Prop) (out : Baire) : Prop :=
  ∃ f r, out = pairBaire f r ∧
    ∀ α, ∃ β s, KleeneApplies f α β ∧ KleeneApplies r α s ∧ R s α β

/-- Kleene realizability of `∀ α ∃ n R(α, n)` where `R s α n` means `s ⊩ Φ(α, n)`. -/
def RealizesForallExistsNat (R : Baire → Baire → Nat → Prop) (e : Baire) : Prop :=
  ∀ α, ∃ n s, KleeneApplies e α (pairBaire (fun _ => n) s) ∧ R s α n

/-- Kleene realizability of `LPO`: `e` continuously decides `∃ n, α n ≠ 0` vs `∀ n, α n = 0`. -/
def RealizesLPO (e : Baire) : Prop :=
  ∀ α, ∃ b s, KleeneApplies e α (pairBaire (fun _ => b) s) ∧
    ((b = 0 ∧ ∃ n, α n ≠ 0) ∨ (b ≠ 0 ∧ ∀ n, α n = 0))

/-- Kleene realizability of falsum `⊥` (always empty). -/
def RealizesBot (_e : Baire) : Prop :=
  False

/-- A decidable bar on Baire space. -/
def IsDecBar (P : List Nat → Bool) : Prop :=
  ∀ α : Baire, ∃ n, P (prefixList α n) = true

/-- A Kleene-realized decidable bar on Baire space. -/
def IsRealizedDecBar (P : List Nat → Bool) (e : Baire) : Prop :=
  ∀ α : Baire, ∃ n, KleeneVal e α n ∧ P (prefixList α n) = true

/-- A uniformly bounded decidable bar on Baire space. -/
def IsBoundedDecBar (P : List Nat → Bool) : Prop :=
  ∃ N, ∀ α : Baire, ∃ k, k ≤ N ∧ P (prefixList α k) = true

/-- Inductive / hereditary condition on finite sequences for Bar Induction. -/
def IsHereditary (Q : List Nat → Prop) : Prop :=
  ∀ u, (∀ x, Q (u ++ [x])) → Q u

/-- Brouwer's Decidable Bar Induction (`BI_D`). -/
def BI_D : Prop :=
  ∀ (P : List Nat → Bool) (Q : List Nat → Prop),
    IsDecBar P →
    (∀ u, P u = true → Q u) →
    IsHereditary Q →
    Q []

/-- Predicate for binary sequences in Cantor space `2^ℕ ⊆ ℕ^ℕ`. -/
def IsBinSeq (α : Baire) : Prop :=
  ∀ n, α n = 0 ∨ α n = 1

/-- A decidable bar on Cantor space `2^ℕ`. -/
def IsBinBar (P : List Nat → Bool) : Prop :=
  ∀ α : Baire, IsBinSeq α → ∃ n, P (prefixList α n) = true

/-- Brouwer's Decidable Fan Theorem (`FT_D`). -/
def FT_D : Prop :=
  ∀ P : List Nat → Bool,
    IsBinBar P →
    ∃ N, ∀ α : Baire, IsBinSeq α → ∃ k, k ≤ N ∧ P (prefixList α k) = true

/--
Main theorem resolving MathOverflow 257829 (*Did Kleene constructively prove Brouwer's axioms?*):

1. (`K_2` combinatory structure): `KleeneVal` and `KleeneApplies` are deterministic, `decodeSeq`
   inverts `codeSeq`, `fstBaire`/`sndBaire` invert `pairBaire`, and `K_2` has identity, constant,
   projection, pairing, and continuous composition combinators.
2. (Kleene realizability of `AC_11`, `WC-N`, and consistency): There exists a single uniform
   Kleene realizer `e_AC11` validating `AC_11` for every realized relation `R`; every realized
   `∀ α ∃ n R(α, n)` satisfies Weak Continuity (`WC-N`); and `⊥` has no realizer.
3. (Why Kleene realizability is not a constructive proof of Brouwer's axioms in `M`/`BISH`):
   `AC_11_cont → AC_10_cont → WC_N → ¬ LPO`, so Brouwer's continuity axioms refute `LPO` and are
   incompatible with classical logic.
4. (Bar Induction `BI_D`, Fan Theorem `FT_D`, and metatheoretic transfer): `BI_D → FT_D`; every
   bounded decidable bar satisfies Bar Induction unconditionally; and assuming `BI_D` in the
   metatheory, every Kleene-realized decidable bar transfers realizers from base and hereditary
   clauses to the root `[]`.
5. (Semantic separation): No Kleene realizer `e : Baire` can realize `LPO`.
-/
theorem main :
    -- Part 1: Coding inversion, determinism, and K_2 combinators
    ((∀ u, decodeSeq (codeSeq u) = u) ∧
     (∀ α β, fstBaire (pairBaire α β) = α ∧ sndBaire (pairBaire α β) = β) ∧
     (∀ e α y₁ y₂, KleeneVal e α y₁ → KleeneVal e α y₂ → y₁ = y₂) ∧
     (∀ e α β₁ β₂, KleeneApplies e α β₁ → KleeneApplies e α β₂ → β₁ = β₂) ∧
     (∃ e_id : Baire, ∀ α, KleeneApplies e_id α α) ∧
     (∀ β₀ : Baire, ∃ e_c : Baire, ∀ α, KleeneApplies e_c α β₀) ∧
     (∃ e_fst e_snd : Baire,
       (∀ α β, KleeneApplies e_fst (pairBaire α β) α) ∧
       (∀ α β, KleeneApplies e_snd (pairBaire α β) β)) ∧
     (∀ e₁ e₂ : Baire, ∃ e_p : Baire,
       ∀ α β₁ β₂, KleeneApplies e₁ α β₁ → KleeneApplies e₂ α β₂ →
         KleeneApplies e_p α (pairBaire β₁ β₂)) ∧
     (∀ e₁ e₂ : Baire, ∃ e_comp : Baire,
       ∀ α β γ, KleeneApplies e₂ α β → KleeneApplies e₁ β γ →
         KleeneApplies e_comp α γ)) ∧
    -- Part 2: Uniform Kleene realizability of AC_11, WC-N, and non-realizability of ⊥
    ((∃ e_AC11 : Baire,
       ∀ (R : Baire → Baire → Baire → Prop) (e : Baire),
         RealizesForallExistsBaire R e →
         ∃ out, KleeneApplies e_AC11 e out ∧ RealizesAC11Concl R out) ∧
     (∀ (R : Baire → Baire → Nat → Prop) (e : Baire),
       RealizesForallExistsNat R e →
       ∀ α, ∃ n m, ∀ β, EqOnPrefix α β m →
         ∃ s, KleeneApplies e β (pairBaire (fun _ => n) s) ∧ R s β n) ∧
     (∀ e : Baire, ¬ RealizesBot e)) ∧
    -- Part 3: Continuous Choice and Weak Continuity refute LPO
    ((AC_11_cont → AC_10_cont) ∧
     (AC_10_cont → WC_N) ∧
     (WC_N → ¬ LPO) ∧
     (AC_11_cont → ¬ LPO)) ∧
    -- Part 4: BI_D implies FT_D, bounded bars satisfy BI unconditionally, and metatheoretic transfer
    ((BI_D → FT_D) ∧
     (∀ (P : List Nat → Bool) (Q : List Nat → Prop),
       IsBoundedDecBar P →
       (∀ u, P u = true → Q u) →
       IsHereditary Q →
       Q []) ∧
     (BI_D →
       ∀ (P : List Nat → Bool) (e_bar : Baire) (Q : Baire → List Nat → Prop),
         IsRealizedDecBar P e_bar →
         (∀ u, P u = true → ∃ r, Q r u) →
         (∀ u, (∀ x, ∃ r, Q r (u ++ [x])) → ∃ r, Q r u) →
         ∃ r, Q r [])) ∧
    -- Part 5: No Kleene realizer can realize LPO
    (∀ e : Baire, ¬ RealizesLPO e) := by
  sorry

end OMA.S_mo_257829
