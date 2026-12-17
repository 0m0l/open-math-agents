import Mathlib.Data.Int.Basic

/-!
# Regular Homotopy Classification of Immersions of Punctured Surfaces into `ℝ³`

Formalization of `mo-260008` (*Regular homotopy of punctured surfaces*):
By the Smale–Hirsch immersion theorem, the set of regular homotopy classes of immersions
of a connected surface `M` (orientable of genus `g` with `n = 2g`, or non-orientable of
demigenus `c` with `n = c`, with `k` punctures removed) into `ℝ³` is classified by
`π₀(Map(M, SO(3))) ≅ H¹(M; 𝔽₂)` (since `π₁(SO(3)) ≅ ℤ/2ℤ` and `π₂(SO(3)) = 0`).

We model the cellular `𝔽₂`-cochain complex of the `k`-punctured surface `S_{n, k}`
(1 vertex, `n + k` edges, 1 face with mod-2 boundary equal to the sum of the `k` puncture
loops and Euler characteristic `χ(S_{n, k}) = 2 - n - k`) and establish:
1. Closed case (`k = 0`, James–Thomas): `H²(S_{n, 0}; 𝔽₂) ≠ 0` and
   `|H¹(S_{n, 0}; 𝔽₂)| = 2^(2 - χ(S_{n, 0}))`.
2. Punctured case (`k ≥ 1`, extension to punctured surfaces): `H²(S_{n, k}; 𝔽₂) = 0`,
   `|H¹(S_{n, k}; 𝔽₂)| = 2^(1 - χ(S_{n, k}))` (half of the naive closed formula
   `2^(2 - χ)`), restriction from the closed surface is injective, becomes a bijection
   for `k = 1` (once-punctured surface), and each additional puncture doubles the count.
-/

namespace OMA.S_mo_260008

/-- Euler characteristic `χ(S_{n, k}) = 2 - n - k` of a connected surface with `n` closed
surface 1-cell generators (`n = 2g` orientable, `n = c` non-orientable) and `k` punctures. -/
def eulerChar (n k : Nat) : Int :=
  2 - (n : Int) - (k : Int)

/-- Mod-2 sum `⊕_{j = 0}^{k - 1} f j` in `𝔽₂` (`Bool` under `xor`). -/
def xorList : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xor (xorList k f) (f k)

/-- Cellular `𝔽₂`-coboundary `δ¹ : C¹(S_{n, k}; 𝔽₂) → C²(S_{n, k}; 𝔽₂)` on the unique
2-cell: each closed generator appears twice (cancelling mod 2) and each of the `k`
puncture boundary loops appears once. -/
def coboundary1 (n k : Nat) (α : Nat → Bool) : Bool :=
  xorList k (fun j => α (n + j))

/-- Canonical representatives of `H¹(S_{n, k}; 𝔽₂) = ker(δ¹)` (supported on `0 .. n + k - 1`),
classifying regular homotopy classes of immersions `S_{n, k} ↬ ℝ³` via Smale–Hirsch. -/
def IsH1Class (n k : Nat) (α : Nat → Bool) : Prop :=
  (∀ i : Nat, n + k ≤ i → α i = false) ∧ coboundary1 n k α = false

/-- Vanishing of `H²(S_{n, k}; 𝔽₂) = coker(δ¹)`, i.e. surjectivity of `δ¹`. -/
def IsB2Zero (n k : Nat) : Prop :=
  ∃ α : Nat → Bool, (∀ i : Nat, n + k ≤ i → α i = false) ∧ coboundary1 n k α = true

/-- Natural restriction map `r* : H¹(S_{n, 0}; 𝔽₂) → H¹(S_{n, k}; 𝔽₂)` induced by
the inclusion `S_{n, k} ↪ S_{n, 0}` (trivial framing twist on all puncture loops). -/
def restrictClass (n : Nat) (α : Nat → Bool) : Nat → Bool :=
  fun i => if i < n then α i else false

/-- Constructive cardinality witness: a bijection between `{α | P α}` and `{0, ..., N - 1}`. -/
def HasCard (P : (Nat → Bool) → Prop) (N : Nat) : Prop :=
  ∃ (enc : (Nat → Bool) → Nat) (dec : Nat → (Nat → Bool)),
    (∀ α, P α → enc α < N ∧ dec (enc α) = α) ∧
    (∀ m, m < N → P (dec m) ∧ enc (dec m) = m)

/-- Complete James–Thomas classification and punctured-surface extension for regular
homotopy classes of immersions into `ℝ³`. -/
theorem main :
    ∀ n : Nat,
      (¬ IsB2Zero n 0 ∧
       HasCard (IsH1Class n 0) (2 ^ (2 - eulerChar n 0).toNat)) ∧
      (∀ k : Nat, 1 ≤ k →
        IsB2Zero n k ∧
        HasCard (IsH1Class n k) (2 ^ (1 - eulerChar n k).toNat) ∧
        2 * 2 ^ (1 - eulerChar n k).toNat = 2 ^ (2 - eulerChar n k).toNat ∧
        2 ^ (1 - eulerChar n k).toNat ≠ 2 ^ (2 - eulerChar n k).toNat ∧
        (∀ α, IsH1Class n 0 α → IsH1Class n k (restrictClass n α)) ∧
        (∀ α β, IsH1Class n 0 α → IsH1Class n 0 β →
          restrictClass n α = restrictClass n β → α = β) ∧
        2 ^ (1 - eulerChar n (k + 1)).toNat = 2 * 2 ^ (1 - eulerChar n k).toNat) ∧
      ((∀ β, IsH1Class n 1 β → ∃ α, IsH1Class n 0 α ∧ restrictClass n α = β) ∧
       2 ^ (1 - eulerChar n 1).toNat = 2 ^ (2 - eulerChar n 0).toNat) := by
  sorry

end OMA.S_mo_260008
