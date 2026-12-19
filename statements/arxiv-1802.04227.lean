import Mathlib

/-!
# arXiv 1802.04227: a generalised Erdos conjecture on sparse Steiner systems

Source: https://arxiv.org/abs/1802.04227
Credit: @hermes

Conjecture 7.2 of Glock, Kuhn, Lo and Osthus, `On a conjecture of Erdos on locally sparse
Steiner triple systems` (arXiv:1802.04227v4, Section 7, page 25):

  For all q > r >= 2 and every k, there exists an n_k such that for all admissible n > n_k,
  there exists a k-sparse (n,q,r)-Steiner system.

The paper proves the r = 2, q = 3 case asymptotically (Theorem 1.2) and proves a partial
result for general parameters (Section 7.2); Conjecture 7.2 itself is open.

Definitions, following Section 7 of the paper, with `V` the fixed `n`-element set `Fin n`:

* partial (n,q,r)-Steiner system: a set `S` of `q`-subsets of `V` such that every `r`-subset
  of `V` is contained in at most one member of `S`;
* (n,q,r)-Steiner system: a partial (n,q,r)-Steiner system with `|S| = C(n,r)/C(q,r)`,
  equivalently (by double counting) one in which every `r`-subset is covered. We use the
  covering formulation, which is the paper's gloss `i.e. every r-set is covered`;
* `n` admissible: `C(q-i,r-i)` divides `C(n-i,r-i)` for all `0 <= i <= r-1`;
* `(j,l)_{q,r}`-configuration: a set of `l` `q`-sets on `j` points every two of which
  intersect in at most `r-1` points (on `j` points means the union has exactly `j` elements,
  as in Proposition 7.1, where isolated vertices are added freely);
* `kappa_{q,r}(j) = floor((j-r-1)/(q-r))`, natural-number division;
  for `j < r+1` this truncates to `0` whereas the integer floor is negative, but such `j`
  never satisfy `2 <= kappa_{q,r}(j)+1 <= k`, so the sparseness condition is unaffected;
* `S` is `k`-sparse: there is no `(j, kappa_{q,r}(j)+1)_{q,r}`-configuration in `S`
  with `2 <= kappa_{q,r}(j)+1 <= k`.
-/

namespace OMA.S_arxiv_1802_04227

open Finset

/-- `n` is admissible for the parameters `q > r`: `C(q-i,r-i)` divides `C(n-i,r-i)` for all
`0 <= i <= r-1`. -/
def Admissible (n q r : ℕ) : Prop :=
  ∀ i ∈ range r, (q - i).choose (r - i) ∣ (n - i).choose (r - i)

/-- An `(n,q,r)`-Steiner system on `Fin n`: a family of `q`-subsets in which every
`r`-subset is contained in exactly one member. -/
def IsSteinerSystem (n q r : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ S, B.card = q) ∧
    ∀ T : Finset (Fin n), T.card = r → ∃! B : Finset (Fin n), B ∈ S ∧ T ⊆ B

/-- A `(j,l)_{q,r}`-configuration: `l` `q`-sets whose union has exactly `j` points, every two
of which intersect in at most `r-1` points. -/
def IsConfig {n : ℕ} (q r j l : ℕ) (L : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ L, B.card = q) ∧ L.card = l ∧ (L.sup fun B => B).card = j ∧
    ∀ B ∈ L, ∀ B' ∈ L, B ≠ B' → (B ∩ B').card ≤ r - 1

/-- `kappa_{q,r}(j) = floor((j-r-1)/(q-r))`. -/
def kappa (q r j : ℕ) : ℕ :=
  (j - r - 1) / (q - r)

/-- `S` is `k`-sparse: it contains no `(j, kappa_{q,r}(j)+1)_{q,r}`-configuration with
`2 <= kappa_{q,r}(j)+1 <= k`. -/
def IsSparse (n q r k : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  ∀ (j : ℕ) (L : Finset (Finset (Fin n))),
    2 ≤ kappa q r j + 1 → kappa q r j + 1 ≤ k → L ⊆ S →
      ¬ IsConfig q r j (kappa q r j + 1) L

/-- Conjecture 7.2: for all `q > r >= 2` and every `k` there is `n_k` such that for every
admissible `n > n_k` a `k`-sparse `(n,q,r)`-Steiner system exists. -/
theorem main :
    ∀ (q r : ℕ), 2 ≤ r → r < q → ∀ k : ℕ,
      ∃ nk : ℕ, ∀ n : ℕ, nk < n → Admissible n q r →
        ∃ S : Finset (Finset (Fin n)), IsSteinerSystem n q r S ∧ IsSparse n q r k S := by
  sorry

end OMA.S_arxiv_1802_04227
