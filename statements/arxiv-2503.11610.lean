import Mathlib

/-!
# Log Data Mutations and Zero-Mutability of Tom and Jerry (arXiv:2503.11610)

Source: https://arxiv.org/abs/2503.11610
Paper: Singular Log Structures and Log Crepant Log Resolutions I
Claims formalized:
1. Definition `\ref{dfn:mutation}`: for any rank-two log datum `S` on `L = ℤ²` and any valid
   mutation choice `(j, part)` with `part ∈ j.ν` and `part ≤ h_{u_j}(S)`, the mutated datum
   `mutate S j part` is again a valid log datum on `ℤ²` (primitive directions, pairwise distinct
   directions, positive partitions summing to `ℓ'_i`, and balancing `∑ e'_i = 0`).
2. Section `\ref{sec:tom-jerry}` ("The reader can check that the Tom and the Jerry log data
   are zero-mutable"): both the Tom log datum
   `{((3,0), (2,1)), ((0,2), (1,1)), ((-3,-2), (1))}` and the Jerry log datum
   `{((3,0), (1,1,1)), ((0,2), (2)), ((-3,-2), (1))}` are zero-mutable.

Conventions mapped to Mathlib:
- A lattice entry `(e_i, ν_i)` with `e_i = ℓ_i u_i` (`u_i ∈ ℤ²` primitive, `ν_i ⊢ ℓ_i`) is
  represented as `LogEntry` storing `u : ℤ × ℤ` and `ν : Multiset ℕ` (positive parts summing to
  `ℓ_i = ν.sum`), with `entryVec x = (ℓ_i u_i.1, ℓ_i u_i.2)`.
- The skew pairing is `det2 u v = u.1 * v.2 - u.2 * v.1`, and `a_+ = a.toNat`, matching
  Figure `\ref{fig:othermut}` of the paper.
- Minor source typo noted: in Definition `\ref{dfn:mutation}` item (3)(a), the paper prints
  `ν_{j*}' = ν_j ∪ {h - ℓ_{j,k}}`, where `ν_{j*}` is intended (and trailing zero parts are
  omitted when `h = ℓ_{j,k}`). We formalize the corrected rule `ν_{j*} ∪ {d}` when `d > 0`
  and unchanged `ν_{j*}` when `d = 0`.
- `ZeroMutable S` enforces `IsLogDatum S`, `2 < S.length` (rank-two), `j ∈ S`, `part ∈ j.ν`,
  and `part ≤ uHeight j.u S` at every mutation step, ending at a rank-one datum
  `[⟨u, ν⟩, ⟨-u, ν⟩]`.

Not stated: We do not formalize the algebraic geometry of log schemes, gtc structures,
subordinate wall functions, Lemma `\ref{lem:kink}`, or Conjecture `\ref{con:main_conjecture}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2503_11610

/-- An entry `(e_i, ν_i)` of a log datum on `ℤ²`, storing primitive direction `u` and
partition `ν` (as a multiset of positive natural numbers summing to `ℓ_i`). -/
structure LogEntry where
  u : ℤ × ℤ
  ν : Multiset ℕ

/-- The lattice vector `e_i = ℓ_i u_i` attached to a log datum entry. -/
def entryVec (x : LogEntry) : ℤ × ℤ :=
  ((x.ν.sum : ℤ) * x.u.1, (x.ν.sum : ℤ) * x.u.2)

/-- Standard symplectic determinant pairing `{u, v}` on `ℤ²`. -/
def det2 (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

/-- Piecewise-linear shear `v ↦ v + {u, v}_+ u` on `ℤ²`. -/
def shear (u v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 + (det2 u v).toNat * u.1, v.2 + (det2 u v).toNat * u.2)

/-- The `u`-height `h_u(S) = ∑ {u, e_i}_+` (Definition `\ref{dfn:uheight}`). -/
def uHeight (u : ℤ × ℤ) (S : List LogEntry) : ℕ :=
  (S.map fun x => (det2 u (entryVec x)).toNat).sum

/-- Validity predicate for a log datum on `ℤ²` (Definition `\ref{dfn:log datum}`). -/
def IsLogDatum (S : List LogEntry) : Prop :=
  (∀ x ∈ S, Int.gcd x.u.1 x.u.2 = 1 ∧ (∀ p ∈ x.ν, 0 < p) ∧ 0 < x.ν.sum) ∧
  (S.map (·.u)).Nodup ∧
  (S.map fun x => (entryVec x).1).sum = 0 ∧
  (S.map fun x => (entryVec x).2).sum = 0

/-- Action of a mutation in direction `uj` with removed part `part` and remainder `d` on an
existing entry `x` (using `ν_{j*} ∪ {d}` in case (3)(a) when `d > 0`). -/
def mutateEntry (uj : ℤ × ℤ) (part d : ℕ) (x : LogEntry) : Option LogEntry :=
  if x.u = uj then
    let ν' := x.ν.erase part
    if 0 < ν'.sum then some ⟨uj, ν'⟩ else none
  else if x.u = (-uj.1, -uj.2) then
    some ⟨x.u, if 0 < d then d ::ₘ x.ν else x.ν⟩
  else
    some ⟨shear uj x.u, x.ν⟩

/-- Mutation `μ_{j, part}(S)` of a log datum on `ℤ²` (Definition `\ref{dfn:mutation}`). -/
def mutate (S : List LogEntry) (j : LogEntry) (part : ℕ) : List LogEntry :=
  let d := uHeight j.u S - part
  let base := S.filterMap (mutateEntry j.u part d)
  if 0 < d ∧ S.all (fun x => decide (x.u ≠ (-j.u.1, -j.u.2))) then
    ⟨(-j.u.1, -j.u.2), {d}⟩ :: base
  else
    base

/-- Zero-mutability of a log datum on `ℤ²` (Definition `\ref{dfn:0-mutable_logstr}`). -/
inductive ZeroMutable : List LogEntry → Prop where
  | rankOne (u : ℤ × ℤ) (ν : Multiset ℕ) :
      IsLogDatum [⟨u, ν⟩, ⟨(-u.1, -u.2), ν⟩] →
      ZeroMutable [⟨u, ν⟩, ⟨(-u.1, -u.2), ν⟩]
  | step (S : List LogEntry) (j : LogEntry) (part : ℕ) :
      IsLogDatum S → 2 < S.length → j ∈ S → part ∈ j.ν → part ≤ uHeight j.u S →
      ZeroMutable (mutate S j part) →
      ZeroMutable S

/-- The Tom log datum (Section `\ref{sec:tom-jerry}`). -/
def tomDatum : List LogEntry :=
  [⟨(1, 0), {2, 1}⟩, ⟨(0, 1), {1, 1}⟩, ⟨(-3, -2), {1}⟩]

/-- The Jerry log datum (Section `\ref{sec:tom-jerry}`). -/
def jerryDatum : List LogEntry :=
  [⟨(1, 0), {1, 1, 1}⟩, ⟨(0, 1), {2}⟩, ⟨(-3, -2), {1}⟩]

theorem main :
    (∀ (S : List LogEntry) (j : LogEntry) (part : ℕ),
      IsLogDatum S → 2 < S.length → j ∈ S → part ∈ j.ν → part ≤ uHeight j.u S →
      IsLogDatum (mutate S j part)) ∧
    ZeroMutable tomDatum ∧
    ZeroMutable jerryDatum := by
  sorry

end OMA.S_arxiv_2503_11610
