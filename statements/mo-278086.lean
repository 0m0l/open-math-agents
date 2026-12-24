import Mathlib.Data.ZMod.Basic

/-!
# Problem mo-278086: Questions on syzygies and Gorenstein algebras

References:
- MathOverflow 278086: Questions on syzygies and Gorenstein algebras.
- A. Beligiannis, "The homological theory of contravariantly finite subcategories:
  Auslander-Buchweitz contexts, Gorenstein categories and (co-)stabilization",
  Comm. Algebra 28 (2000), 4547-4596.
- M. Auslander and I. Reiten, "k-Gorenstein algebras and syzygy modules",
  J. Pure Appl. Algebra 92 (1994), 1-27.

We formalize from first principles the homological theory of Nakayama algebras via
their Kupisch series `c : ZMod n → ℕ` (where indecomposable modules are uniserial
modules `M(i, l)` of top `i : ZMod n` and length `1 ≤ l ≤ c i`):
1. General Nakayama Syzygy & Cosyzygy Theory:
   - The Kupisch axiom `1 ≤ c i ∧ c i ≤ c (i + 1) + 1` ensures closure of indecomposables
     under the syzygy operator `Ω¹(i, l) = (i + l, c i - l)` (for `l < c i`).
   - Monotonicity `Ω^{k+1}(mod-A) ⊆ Ω^k(mod-A)`, stabilization (`Ω^k = Ω^{k+1} → ∀ j, Ω^{k+j} = Ω^k`),
     and periodic syzygies lying in `Ω^∞` with infinite projective dimension.
   - Uniqueness of injective hulls and determinism of cosyzygies `Ω⁻¹`.
2. Refutation of Question 1 (Beligiannis Cor. 6.21(2)) via Kupisch series `[3, 4]`:
   - `A` has finitistic dimension `1` (every indecomposable of finite projective dimension
     has `pdim ≤ 1`, and `S_1 = M(1, 1)` has `pdim = 1`),
   - yet `S_0 = M(0, 1) ∈ Ω¹(mod-A)` while `S_0 ∉ Ω²(mod-A)` (so `Ω¹ ≠ Ω²`, stabilizing
     only at `Ω² = Ω³ = ... = {M(1, 2)}`).
3. Refutation of Question 2 / Edit 2 via Kupisch series `[2, 3, 3, 2, 1]`:
   - `A` has global dimension `3` and is Gorenstein (`idim(P_i) ≤ 3` and `pdim(I_s) ≤ 3`
     for all projectives and injectives),
   - `A` is `1`-Gorenstein, yet NOT `2`-Gorenstein, witnessed by `E¹(P_3) = I_2 = M(1, 2)`
     having `pdim = 2 > 1`.
-/

namespace OMA.S_mo_278086

/-- A Kupisch series `c : ZMod n → ℕ` of a connected Nakayama algebra satisfies
`1 ≤ c i` and `c i ≤ c (i + 1) + 1` for every vertex `i`. -/
def IsKupischSeries {n : ℕ} [NeZero n] (c : ZMod n → ℕ) : Prop :=
  ∀ i : ZMod n, 1 ≤ c i ∧ c i ≤ c (i + 1) + 1

/-- An indecomposable (uniserial) module `M(i, l)` of top `i` and length `l` satisfies
`1 ≤ l ≤ c i`. -/
def IsIndec {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m : ZMod n × ℕ) : Prop :=
  1 ≤ m.2 ∧ m.2 ≤ c m.1

/-- The socle vertex of `M(i, l)` is `i + (l - 1)` in `ZMod n`. -/
def socle {n : ℕ} [NeZero n] (m : ZMod n × ℕ) : ZMod n :=
  m.1 + ((m.2 - 1 : ℕ) : ZMod n)

/-- First syzygy operator `Ω¹` on indecomposable modules (`none` represents `0`):
for a projective `l = c i`, `Ω¹(P_i) = 0`; for `l < c i`, `Ω¹(M(i, l)) = M(i + l, c i - l)`. -/
def syzygyStep {n : ℕ} [NeZero n] (c : ZMod n → ℕ) :
    Option (ZMod n × ℕ) → Option (ZMod n × ℕ)
  | none => none
  | some (i, l) => if l < c i then some (i + (l : ZMod n), c i - l) else none

/-- Membership of an indecomposable `m` in `Ω^k(mod-A)`. -/
def InOmegaK {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ) (m : ZMod n × ℕ) : Prop :=
  ∃ m₀ : ZMod n × ℕ, IsIndec c m₀ ∧ (syzygyStep c)^[k] (some m₀) = some m

/-- An indecomposable `m` has projective dimension at most `d` iff `Ω^{d+1}(m) = 0`. -/
def HasPdimAtMost {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (d : ℕ) (m : ZMod n × ℕ) : Prop :=
  (syzygyStep c)^[d + 1] (some m) = none

/-- An indecomposable `m` has infinite projective dimension iff `Ω^k(m) ≠ 0` for all `k`. -/
def HasInfinitePdim {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m : ZMod n × ℕ) : Prop :=
  ∀ k : ℕ, (syzygyStep c)^[k] (some m) ≠ none

/-- An indecomposable `e` is injective iff it has maximal length among all indecomposables
with the same socle. -/
def IsInjective {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (e : ZMod n × ℕ) : Prop :=
  IsIndec c e ∧ ∀ m : ZMod n × ℕ, IsIndec c m → socle m = socle e → m.2 ≤ e.2

/-- `e` is the injective hull of `m`. -/
def IsInjHull {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m e : ZMod n × ℕ) : Prop :=
  IsInjective c e ∧ socle e = socle m

/-- `m'` is the non-zero cosyzygy `Ω⁻¹(m) = E(m) / m`. -/
def IsCosyzygy {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m m' : ZMod n × ℕ) : Prop :=
  ∃ e : ZMod n × ℕ, IsInjHull c m e ∧ m.2 < e.2 ∧ m' = (e.1, e.2 - m.2)

/-- `m'` is the non-zero `j`-th cosyzygy `Ω⁻ʲ(m)`. -/
def IsCosyzygyPow {n : ℕ} [NeZero n] (c : ZMod n → ℕ) :
    ℕ → ZMod n × ℕ → ZMod n × ℕ → Prop
  | 0, m, m' => m' = m
  | j + 1, m, m' => ∃ mid : ZMod n × ℕ, IsCosyzygyPow c j m mid ∧ IsCosyzygy c mid m'

/-- `m` has injective dimension at most `d` iff `Ω^{-(d+1)}(m) = 0`. -/
def HasIdimAtMost {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (d : ℕ) (m : ZMod n × ℕ) : Prop :=
  ¬ ∃ m' : ZMod n × ℕ, IsCosyzygyPow c (d + 1) m m'

/-- Auslander–Reiten `k`-Gorenstein condition: for every indecomposable projective `P_i`
and every `j < k`, the `j`-th term `E^j(P_i)` of its minimal injective resolution
satisfies `pdim(E^j(P_i)) ≤ j`. -/
def IsKGorenstein {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ) : Prop :=
  ∀ (i : ZMod n) (j : ℕ), j < k →
    ∀ m e : ZMod n × ℕ,
      IsCosyzygyPow c j (i, c i) m → IsInjHull c m e → HasPdimAtMost c j e

/-- Kupisch series `[3, 4]` (cyclic Nakayama algebra with `2` simples). -/
def kupisch34 (i : ZMod 2) : ℕ :=
  if i = 0 then 3 else 4

/-- Kupisch series `[2, 3, 3, 2, 1]` (linear Nakayama algebra with `5` simples). -/
def kupisch23321 (i : ZMod 5) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | _ => 1

/-- Main theorem for `mo-278086`:
1. General Nakayama syzygy & cosyzygy theory (closure under `Ω¹`, descending chain
   `Ω^{k+1} ⊆ Ω^k`, stabilization, periodic syzygies in `Ω^∞` with infinite `pdim`,
   uniqueness of injective hulls, and determinism of cosyzygies).
2. Question 1 counterexample (`[3, 4]`): finitistic dimension is `1`, yet
   `S_0 = M(0, 1) ∈ Ω¹(mod-A)` while `S_0 ∉ Ω²(mod-A)`, with exact stabilization
   `Ω^k(mod-A) = {M(1, 2)}` for all `k ≥ 2`.
3. Question 2 / Edit 2 counterexample (`[2, 3, 3, 2, 1]`): global dimension `3` and
   Gorenstein (`idim(P_i) ≤ 3`, `pdim(I_s) ≤ 3`), `1`-Gorenstein, yet NOT `2`-Gorenstein. -/
theorem main :
    -- (1) General Nakayama syzygy & cosyzygy theory
    ((∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ), IsKupischSeries c →
        ∀ m m' : ZMod n × ℕ, IsIndec c m → syzygyStep c (some m) = some m' → IsIndec c m') ∧
     (∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ), IsKupischSeries c →
        ∀ (k : ℕ) (m : ZMod n × ℕ), InOmegaK c (k + 1) m → InOmegaK c k m) ∧
     (∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (k : ℕ),
        (∀ m : ZMod n × ℕ, InOmegaK c (k + 1) m ↔ InOmegaK c k m) →
        ∀ (j : ℕ) (m : ZMod n × ℕ), InOmegaK c (k + j) m ↔ InOmegaK c k m) ∧
     (∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (m : ZMod n × ℕ) (p : ℕ),
        IsKupischSeries c → IsIndec c m → 1 ≤ p → (syzygyStep c)^[p] (some m) = some m →
        (∀ k : ℕ, InOmegaK c k m) ∧ HasInfinitePdim c m) ∧
     (∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (m e₁ e₂ : ZMod n × ℕ),
        IsInjHull c m e₁ → IsInjHull c m e₂ → e₁ = e₂) ∧
     (∀ (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (m m₁ m₂ : ZMod n × ℕ),
        IsCosyzygy c m m₁ → IsCosyzygy c m m₂ → m₁ = m₂)) ∧
    -- (2) Question 1 counterexample: Kupisch series [3, 4]
    (IsKupischSeries kupisch34 ∧
     (∀ m : ZMod 2 × ℕ, IsIndec kupisch34 m →
        HasPdimAtMost kupisch34 1 m ∨ HasInfinitePdim kupisch34 m) ∧
     (¬ HasPdimAtMost kupisch34 0 (1, 1) ∧ HasPdimAtMost kupisch34 1 (1, 1)) ∧
     InOmegaK kupisch34 1 (0, 1) ∧
     ¬ InOmegaK kupisch34 2 (0, 1) ∧
     (∀ k : ℕ, 2 ≤ k → ∀ m : ZMod 2 × ℕ, InOmegaK kupisch34 k m ↔ m = (1, 2))) ∧
    -- (3) Question 2 / Edit 2 counterexample: Kupisch series [2, 3, 3, 2, 1]
    (IsKupischSeries kupisch23321 ∧
     (∀ m : ZMod 5 × ℕ, IsIndec kupisch23321 m → HasPdimAtMost kupisch23321 3 m) ∧
     (¬ HasPdimAtMost kupisch23321 2 (0, 1)) ∧
     (∀ i : ZMod 5, HasIdimAtMost kupisch23321 3 (i, kupisch23321 i)) ∧
     (∀ e : ZMod 5 × ℕ, IsInjective kupisch23321 e → HasPdimAtMost kupisch23321 3 e) ∧
     IsKGorenstein kupisch23321 1 ∧
     ¬ IsKGorenstein kupisch23321 2) := by
  sorry

end OMA.S_mo_278086
