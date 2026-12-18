import Mathlib.Order.Basic

/-!
# MathOverflow 434068 — Analog of a BGG Resolution in the Subregular Positive-Characteristic Case

This statement formalizes the modular representation-theoretic structure underlying
MathOverflow 434068: resolving simple modules `L_χ(λ)` for `sl_n` in positive characteristic
with a subregular nilpotent central character `χ` by exact sequences of direct sums of baby
Verma modules `Z_χ(λ)`.

We formalize four tightly coupled results from first principles:
1. **Explicit `sl₂(𝔽_p)` Baby Verma Modules `Z_0(λ)`**:
   For any `p ≥ 2` and weight `λ ∈ ℤ`, the `p`-dimensional baby Verma module `Fin p → ℤ`
   (modulo `p`) with explicit generators `hAct`, `fAct`, `eAct` satisfies the `sl₂` Lie
   bracket relations `[e, f] ≡ h`, `[h, e] ≡ 2e`, `[h, f] ≡ -2f (mod p)`.
2. **Explicit Infinite 2-Periodic Baby Verma Resolution of `L_0(λ)`**:
   For every `p ≥ 2` and regular weight `0 ≤ λ ≤ p - 2` (with `r = λ + 1` and dot-reflected
   weight `λ' = p - 2 - λ`), the explicit differentials `d1 : Z_0(λ') → Z_0(λ)`,
   `d2 : Z_0(λ) → Z_0(λ')`, and quotient `proj : Z_0(λ) → L_0(λ)` are `sl₂`-equivariant
   modulo `p`, and form an exact infinite 2-periodic resolution
   `⋯ → Z_0(λ) →[d2] Z_0(λ') →[d1] Z_0(λ) →[proj] L_0(λ) → 0`.
3. **Grothendieck-Group Parity Obstruction to Finite Baby Verma Resolutions**:
   Whenever every baby Verma module in a subregular block has even composition length
   (in particular, every length-2 subregular baby Verma class `[Z_i] = e_i + e_{σ(i)}`,
   including `[Z_0(λ)] = [L_0(λ)] + [L_0(λ')]` for `sl₂`), no finite alternating linear
   combination of baby Verma classes in `K₀` can equal any simple class `e_k` (which has
   odd length `1`), proving that a finite-length BGG resolution by baby Verma modules
   cannot exist.
4. **Contrast with the Open Type-`A_{n-1}` Chain (Finite BGG Formula)**:
   When the boundary Verma module is simple (`[Z_{n-1}] = e_{n-1}` and `[Z_i] = e_i + e_{i+1}`
   for `i < n - 1`), every simple class admits the exact finite alternating BGG formula
   `e_k = ∑_{j=k}^{n-1} (-1)^{j-k} [Z_j]`.
-/

namespace OMA.S_mo_434068

/-- Cartan generator `h` acting on `Z_0(λ)` (`Fin p → ℤ`) by `h · v_i = (λ - 2i) v_i`. -/
def hAct (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p) : Int :=
  (lam - 2 * (i.val : Int)) * v i

/-- Lowering generator `f` acting on `Z_0(λ)` by `f · v_{i-1} = v_i`, `f · v_{p-1} = 0`. -/
def fAct (p : Nat) (v : Fin p → Int) (i : Fin p) : Int :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

/-- Raising generator `e` acting on `Z_0(λ)` by `e · v_{i+1} = (i + 1)(λ - i) v_i`, `e · v_0 = 0`. -/
def eAct (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p) : Int :=
  if h : i.val + 1 < p then
    ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, h⟩
  else 0

/-- First differential `d1 : Z_0(p - 2 - λ) → Z_0(λ)` shifting by `r = λ + 1`. -/
def d1Map (p r : Nat) (w : Fin p → Int) (i : Fin p) : Int :=
  if h : r ≤ i.val then w ⟨i.val - r, by omega⟩ else 0

/-- Second differential `d2 : Z_0(λ) → Z_0(p - 2 - λ)` shifting by `p - r`. -/
def d2Map (p r : Nat) (v : Fin p → Int) (j : Fin p) : Int :=
  if h : p - r ≤ j.val then v ⟨j.val - (p - r), by omega⟩ else 0

/-- Quotient projection `Z_0(λ) → L_0(λ)` onto the top `r = λ + 1` weight spaces. -/
def projMap (p r : Nat) (hr : r ≤ p) (v : Fin p → Int) (i : Fin r) : Int :=
  v ⟨i.val, by omega⟩

/-- Recursive integer sum `∑_{i=0}^{n-1} g i`. -/
def intSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum g n + g n

/-- Alternating sign `(-1)^k`. -/
def altOne (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Basis vector `e_k` in `K₀ = Fin n → ℤ`. -/
def simpleClass (n : Nat) (k : Fin n) (j : Fin n) : Int :=
  if j = k then 1 else 0

/-- Open type-`A_{n-1}` chain Verma class: `[Z_i] = e_i + e_{i+1}` for `i + 1 < n`,
and `[Z_{n-1}] = e_{n-1}`. -/
def openChainVerma (n : Nat) (i j : Fin n) : Int :=
  (if j.val = i.val then 1 else 0) + (if j.val = i.val + 1 then 1 else 0)

/-- Main theorem for MathOverflow 434068:
`sl₂(𝔽_p)` baby Verma Lie-algebra structure, explicit `sl₂`-equivariant infinite 2-periodic
baby Verma resolution of `L_0(λ)`, Grothendieck-group parity obstruction to finite baby
Verma resolutions, and the contrasting finite open type-`A_{n-1}` BGG formula. -/
theorem main :
    -- Part 1: `sl₂` Lie bracket relations on `Z_0(λ)` modulo `p`
    (∀ (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p),
      ((eAct p lam (fAct p v) i - fAct p (eAct p lam v) i) - hAct p lam v i) % (p : Int) = 0 ∧
      ((hAct p lam (eAct p lam v) i - eAct p lam (hAct p lam v) i) - 2 * eAct p lam v i) % (p : Int) = 0 ∧
      ((hAct p lam (fAct p v) i - fAct p (hAct p lam v) i) + 2 * fAct p v i) % (p : Int) = 0) ∧
    -- Part 2: Explicit `sl₂`-equivariant infinite 2-periodic baby Verma resolution of `L_0(λ)`
    (∀ (p r : Nat) (hr1 : 1 ≤ r) (hr2 : r < p),
      let lam : Int := (r : Int) - 1
      let lam' : Int := (p : Int) - 1 - (r : Int)
      -- `d1 : Z_0(λ') → Z_0(λ)` is `sl₂`-equivariant mod `p`
      (∀ (w : Fin p → Int) (i : Fin p),
        (hAct p lam (d1Map p r w) i - d1Map p r (hAct p lam' w) i) % (p : Int) = 0 ∧
        fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
        (eAct p lam (d1Map p r w) i - d1Map p r (eAct p lam' w) i) % (p : Int) = 0) ∧
      -- `d2 : Z_0(λ) → Z_0(λ')` is `sl₂`-equivariant mod `p`
      (∀ (v : Fin p → Int) (j : Fin p),
        (hAct p lam' (d2Map p r v) j - d2Map p r (hAct p lam v) j) % (p : Int) = 0 ∧
        fAct p (d2Map p r v) j = d2Map p r (fAct p v) j ∧
        (eAct p lam' (d2Map p r v) j - d2Map p r (eAct p lam v) j) % (p : Int) = 0) ∧
      -- `proj : Z_0(λ) → L_0(λ)` is `sl₂`-equivariant and surjective
      (∀ (v : Fin p → Int) (i : Fin r),
        hAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (hAct p lam v) i ∧
        fAct r (projMap p r (by omega) v) i = projMap p r (by omega) (fAct p v) i ∧
        eAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (eAct p lam v) i) ∧
      (∀ u : Fin r → Int, ∃ v : Fin p → Int, projMap p r (by omega) v = u) ∧
      -- Exactness at every degree of the 2-periodic resolution
      (∀ v : Fin p → Int,
        (∀ i, projMap p r (by omega) v i = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) ∧
      (∀ w : Fin p → Int,
        (∀ i, d1Map p r w i = 0) ↔ ∃ v : Fin p → Int, d2Map p r v = w) ∧
      (∀ v : Fin p → Int,
        (∀ j, d2Map p r v j = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v)) ∧
    -- Part 3: Grothendieck-group parity obstruction to finite resolutions by even-length Verma modules
    (∀ (n m : Nat) (Z : Nat → Fin n → Int) (k : Fin n),
      (∀ idx, idx < m →
        intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n % 2 = 0) →
      ¬ ∃ c : Nat → Int,
        ∀ j : Fin n, intSum (fun idx => c idx * Z idx j) m = simpleClass n k j) ∧
    -- Part 4: Finite alternating BGG formula on the open type-`A_{n-1}` chain
    (∀ (n : Nat) (k j : Fin n),
      intSum (fun s =>
        if hs : k.val + s < n then
          altOne s * openChainVerma n ⟨k.val + s, hs⟩ j
        else 0) (n - k.val) = simpleClass n k j) := by
  sorry

end OMA.S_mo_434068
