import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi

/-!
# Problem arxiv-2403.03443: Hook restriction coefficients

References:
- Sridhar P. Narayanan, "Hook restriction coefficients", arXiv:2403.03443 (2024).

We formalize from first principles the combinatorial theory of hook restriction
coefficients `r_{μ,(k|ℓ)}` for the restriction of irreducible polynomial representations
`W_{(k|ℓ)}(ℂ^n)` of `GL_n(ℂ)` to the symmetric group `S_n`:
1. The bi-colored alphabet `A = {blue 0 < red 0 < blue 1 < red 1 < ...}`, encoded as `ℕ`
   where `2 * r` represents `blue r` and `2 * r + 1` represents `red r`, together with
   standard tableaux `ST(α, r, w)` of composition shape `α`, red count `r`, and weight `w`,
   and supertableaux `SpT(μ, r, w)` of partition shape `μ`.
2. The inner sign-reversing involution on `⋃_{σ ∈ S_d} ST(σμ, r, w)` (Theorem 5.2),
   collapsing the signed sum `∑_{σ ∈ S_d} sgn(σ) |ST(σμ, r, w)|` to `|SpT(μ, r, w)|`.
3. The outer sign-reversing involution on `⋃_{j=0}^ℓ SpT(μ, ℓ - j, k + 1 + j)` (Theorem 5.3)
   and the exact combinatorial interpretation of `r_{μ,(k|ℓ)}` (Theorem 5.4, refined to
   include trailing repeated blue maxima preceded by `red (r - 1)`):
   `r_{μ,(k|ℓ)} = |{T ∈ SpT(μ, ℓ, k + 1) | IsOuterFixed T}| = |{T ∈ SpT(μ, ℓ + 1, k) | IsRedWitness T}|`.
-/

namespace OMA.S_arxiv_2403_03443

/-- A partition with `d` parts is a weakly decreasing function `μ : Fin d → ℕ`. -/
def IsPartition {d : ℕ} (μ : Fin d → ℕ) : Prop :=
  ∀ i j : Fin d, i ≤ j → μ j ≤ μ i

/-- A positive partition with `d` parts has every part at least `1`. -/
def IsPosPartition {d : ℕ} (μ : Fin d → ℕ) : Prop :=
  IsPartition μ ∧ ∀ i : Fin d, 1 ≤ μ i

/-- The `i`-th part of the shifted composition `σμ`, namely `μ_{σ⁻¹(i)} - σ⁻¹(i) + i`. -/
def shiftedPart {d : ℕ} (μ : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) : ℤ :=
  (μ (σ⁻¹ i) : ℤ) - ((σ⁻¹ i).val : ℤ) + (i.val : ℤ)

/-- `σμ` is a valid (non-negative) composition. -/
def IsValidShifted {d : ℕ} (μ : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i : Fin d, 0 ≤ shiftedPart μ σ i

instance instDecidableIsValidShifted {d : ℕ} (μ : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    Decidable (IsValidShifted μ σ) := by
  unfold IsValidShifted
  infer_instance

/-- Natural-number parts of `σμ` (used when `IsValidShifted μ σ` holds). -/
def shiftedNat {d : ℕ} (μ : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) : ℕ :=
  (shiftedPart μ σ i).toNat

/-- In the bi-colored alphabet `A = {blue 0 < red 0 < blue 1 < red 1 < ...}` encoded as `ℕ`,
odd numbers are red and even numbers are blue. -/
def isRed (e : ℕ) : Bool :=
  e % 2 == 1

/-- Magnitude (value ignoring color) of an entry in `A`. -/
def entryVal (e : ℕ) : ℕ :=
  e / 2

/-- Sum of magnitudes of entries in a row. -/
def rowWeight (row : List ℕ) : ℕ :=
  (row.map entryVal).sum

/-- Number of red entries in a row. -/
def rowRedCount (row : List ℕ) : ℕ :=
  row.countP isRed

/-- Total weight of a tableau `T : Fin d → List ℕ`. -/
def tabWeight {d : ℕ} (T : Fin d → List ℕ) : ℕ :=
  ∑ i : Fin d, rowWeight (T i)

/-- Total number of red entries in a tableau `T : Fin d → List ℕ`. -/
def tabRedCount {d : ℕ} (T : Fin d → List ℕ) : ℕ :=
  ∑ i : Fin d, rowRedCount (T i)

/-- Boolean check that prepending `e` to `rest` preserves row validity
(weakly increasing, with red entries strictly increasing). -/
def canPrepend (e : ℕ) : List ℕ → Bool
  | [] => true
  | b :: _ => decide (e + e % 2 ≤ b)

/-- Finite set of all valid rows (weakly increasing, red entries strictly increasing)
of length `len` with all entries at most `maxE`. -/
def validRows : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | len + 1, maxE =>
      (Finset.range (maxE + 1)).biUnion fun e =>
        ((validRows len maxE).filter fun rest => canPrepend e rest = true).image
          (fun rest => e :: rest)

/-- The finite set `ST(α, r, w)` of standard bi-colored tableaux of composition shape `α`,
with `r` red entries and weight `w`. -/
def stFinset {d : ℕ} (α : Fin d → ℕ) (r w : ℕ) : Finset (Fin d → List ℕ) :=
  (Fintype.piFinset fun i : Fin d => validRows (α i) (2 * w + 1)).filter fun T =>
    tabRedCount T = r ∧ tabWeight T = w

/-- Column condition between adjacent rows `rPrev` (above) and `rCurr` (below) of a supertableau:
every column of `rCurr` exists in `rPrev`, red entries increase weakly down columns,
and blue entries increase strictly down columns. -/
def IsColValid (rPrev rCurr : List ℕ) : Prop :=
  rCurr.length ≤ rPrev.length ∧
  ∀ c : Fin rCurr.length, rPrev.getD c.val 0 < rCurr[c.val] + rCurr[c.val] % 2

instance instDecidableIsColValid (rPrev rCurr : List ℕ) : Decidable (IsColValid rPrev rCurr) := by
  unfold IsColValid
  infer_instance

/-- A tableau `T` is a supertableau if every adjacent pair of rows satisfies `IsColValid`. -/
def IsSupertableau {d : ℕ} (T : Fin d → List ℕ) : Prop :=
  ∀ i : Fin d, (hi : 1 ≤ i.val) → IsColValid (T ⟨i.val - 1, by omega⟩) (T i)

instance instDecidableIsSupertableau {d : ℕ} (T : Fin d → List ℕ) :
    Decidable (IsSupertableau T) := by
  unfold IsSupertableau
  infer_instance

/-- The finite set `SpT(μ, r, w)` of supertableaux of shape `μ`, red count `r`, and weight `w`. -/
def sptFinset {d : ℕ} (μ : Fin d → ℕ) (r w : ℕ) : Finset (Fin d → List ℕ) :=
  (stFinset μ r w).filter IsSupertableau

/-- The signed sum over `S_d` for fixed red count `r` and weight `w`:
`∑_{σ ∈ S_d, σμ ≥ 0} sgn(σ) · |ST(σμ, r, w)|`. -/
def innerAltSum {d : ℕ} (μ : Fin d → ℕ) (r w : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin d),
    if IsValidShifted μ σ then
      (Equiv.Perm.sign σ : ℤ) * ((stFinset (shiftedNat μ σ) r w).card : ℤ)
    else 0

/-- The hook restriction coefficient `r_{μ,(k|ℓ)}` given by the alternating sum
`∑_{j=0}^ℓ (-1)^j ∑_{σ ∈ S_d} sgn(σ) |ST(σμ, ℓ - j, k + 1 + j)|`. -/
def hookRestrictionCoeff {d : ℕ} (μ : Fin d → ℕ) (k ℓ : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (ℓ + 1), (-1 : ℤ) ^ j * innerAltSum μ (ℓ - j) (k + 1 + j)

/-- Fixed-point condition for the outer involution in `SpT(μ, ℓ, k + 1)`:
the bottom row is nonempty, its last entry `e` is blue (`e = 2r`, `r ≥ 1`), and `red (r - 1)`
(`e - 1`) does not appear in the bottom row. -/
def IsOuterFixed {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ) : Prop :=
  let row := T ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  row ≠ [] ∧ row.getLastD 0 % 2 = 0 ∧ 2 ≤ row.getLastD 0 ∧ (row.getLastD 0 - 1) ∉ row

instance instDecidableIsOuterFixed {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ) :
    Decidable (IsOuterFixed hd T) := by
  unfold IsOuterFixed
  infer_instance

/-- Bijective witness condition in `SpT(μ, ℓ + 1, k)`:
the bottom row is nonempty and either ends in a red entry `e` (`e % 2 = 1`),
or ends in a blue entry `e = 2r` (`r ≥ 1`) with `red (r - 1)` (`e - 1`) appearing in the bottom row. -/
def IsRedWitness {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ) : Prop :=
  let row := T ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  row ≠ [] ∧
    (row.getLastD 0 % 2 = 1 ∨
      (row.getLastD 0 % 2 = 0 ∧ 2 ≤ row.getLastD 0 ∧ (row.getLastD 0 - 1) ∈ row))

instance instDecidableIsRedWitness {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ) :
    Decidable (IsRedWitness hd T) := by
  unfold IsRedWitness
  infer_instance

/-- Main theorem for `arxiv-2403.03443`:
1. Inner involution collapse: for any partition `μ` with `d` parts and any `r, w`,
   `∑_{σ ∈ S_d, σμ ≥ 0} sgn(σ) |ST(σμ, r, w)| = |SpT(μ, r, w)|`.
2. Outer involution collapse and combinatorial interpretation of hook restriction coefficients:
   for any positive partition `μ` with `d > 0` parts and any `k, ℓ`,
   `r_{μ,(k|ℓ)} = |{T ∈ SpT(μ, ℓ, k + 1) | IsOuterFixed T}| = |{T ∈ SpT(μ, ℓ + 1, k) | IsRedWitness T}|`. -/
theorem main :
    (∀ (d : ℕ) (μ : Fin d → ℕ), IsPartition μ → ∀ (r w : ℕ),
      innerAltSum μ r w = ((sptFinset μ r w).card : ℤ)) ∧
    (∀ (d : ℕ) (hd : 0 < d) (μ : Fin d → ℕ), IsPosPartition μ → ∀ (k ℓ : ℕ),
      hookRestrictionCoeff μ k ℓ =
        (((sptFinset μ ℓ (k + 1)).filter (IsOuterFixed hd)).card : ℤ) ∧
      hookRestrictionCoeff μ k ℓ =
        (((sptFinset μ (ℓ + 1) k).filter (IsRedWitness hd)).card : ℤ)) := by
  sorry

end OMA.S_arxiv_2403_03443
