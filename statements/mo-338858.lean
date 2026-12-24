import Mathlib.Logic.Basic

/-!
# Problem mo-338858: Doubt concerning certain Extension groups in parabolic Category `𝒪^𝔭`

In the setting of parabolic BGG Category `𝒪^𝔭` for a root system `Φ` with base `Δ`,
parabolic subset `I ⊆ Δ`, parabolic subgroup `W_I ≤ W` with longest element `w_I`,
and minimal-length coset representatives `W^I = {w ∈ W : w⁻¹ Φ_I⁺ ⊆ Φ⁺}`,
Proposition 14.4(b) asserts that for `y, w ∈ W^I` and all `j ∈ ℕ`:

  `Ext^j_{𝒪^𝔭}(M_I(w_I y · (-2ρ)), L(w_I w · (-2ρ))) = 0`
  unless `y ≤ w` (Bruhat order) and `j ≡ ℓ(y) - ℓ(w) (mod 2)`.

This problem asks whether Proposition 14.4(b) implies that `ℓ(y) < ℓ(w)` forces
`Ext^j_{𝒪^𝔭}(M_I(w_I y · (-2ρ)), L(w_I w · (-2ρ))) = 0` for all `j`, and whether
the Kazhdan-Lusztig polynomial argument (`P_{w_I e, w_I w}(0) = 1` for `e < w`)
refutes that claim.

We formalize the complete answer from first principles:
1. **General Bruhat-length logic**: From `y ≤ w → ℓ(y) ≤ ℓ(w)`, Proposition 14.4(b)
   implies vanishing in the **opposite** direction (`ℓ(y) > ℓ(w) → Ext^j = 0` for all `j`),
   and does **not** force vanishing when `ℓ(y) < ℓ(w)`.
2. **Concrete Hermitian symmetric pair `(A₂, I = {s₁})`** (`W = S₃`, `W_I = {e, s₁}`,
   `w_I = s₁`, `W^I = {e, s₂, s₂ s₁}`): explicit permutation action on `Fin 3`,
   Coxeter inversion length `ℓ`, Bruhat order, length additivity `ℓ(w_I y) = ℓ(w_I) + ℓ(y)`
   on `W^I`, and the dot action `w · (-2ρ) = w(-ρ) - ρ` on `ℤ³`.
3. **Kazhdan-Lusztig `R`- and `P`-polynomials & refutation**:
   We define the exact Hecke algebra `R`-polynomials `R_{u,v}(q)` on `S₃`, verify
   both simple-reflection recursions, prove universally that **every** family
   `P_{u,v}(q)` satisfying the Kazhdan-Lusztig duality equation and degree bound
   has constant term `P_{u,v}(0) = 1` for all `u ≤ v`, and show that the induced
   parabolic Ext dimensions `Ext^r_{𝒪^𝔭}(M_I(w_I y · (-2ρ)), L(w_I w · (-2ρ)))`
   satisfy Proposition 14.4(b) while being strictly nonzero (`= 1`) at `y = e < w`
   (`ℓ(y) < ℓ(w)`) for both `w = s₂` (`r = 1`) and `w = s₂ s₁` (`r = 2`).
-/

namespace OMA.S_mo_338858

/-- Elements of `S₃` indexed by `Fin 6`:
`0 = e`, `1 = s₁`, `2 = s₂`, `3 = s₁ s₂`, `4 = s₂ s₁`, `5 = w₀ = s₁ s₂ s₁`. -/
def s3Perm (w : Fin 6) (i : Fin 3) : Fin 3 :=
  match w.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

/-- Group multiplication on `S₃` corresponding to composition of permutations. -/
def s3Mul (u v : Fin 6) : Fin 6 :=
  match s3Perm u (s3Perm v 0), s3Perm u (s3Perm v 1) with
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 4
  | _, _ => 5

/-- Coxeter length `ℓ(w)` = number of inversions `{(i, j) : i < j ∧ w(i) > w(j)}`. -/
def s3Len (w : Fin 6) : Nat :=
  (if (s3Perm w 0).val > (s3Perm w 1).val then 1 else 0) +
  (if (s3Perm w 0).val > (s3Perm w 2).val then 1 else 0) +
  (if (s3Perm w 1).val > (s3Perm w 2).val then 1 else 0)

/-- One Bruhat covering step `u → t · u` by a reflection `t ∈ {s₁, s₂, w₀}` increasing length. -/
def s3BruhatStep (u v : Fin 6) : Bool :=
  (s3Len u < s3Len v) &&
    (v == s3Mul 1 u || v == s3Mul 2 u || v == s3Mul 5 u)

/-- Bruhat order `u ≤ v` on `S₃` as reflexive-transitive closure (up to 3 steps) of
length-increasing reflections. -/
def s3Bruhat (u v : Fin 6) : Bool :=
  u == v || s3BruhatStep u v ||
    (List.finRange 6).any (fun z => s3BruhatStep u z && s3BruhatStep z v) ||
    (List.finRange 6).any (fun z₁ =>
      (List.finRange 6).any (fun z₂ =>
        s3BruhatStep u z₁ && s3BruhatStep z₁ z₂ && s3BruhatStep z₂ v))

/-- Position of `a` in permutation `w` (i.e. `w⁻¹(a)`). -/
def s3InvAt (w : Fin 6) (a : Fin 3) : Fin 3 :=
  if s3Perm w 0 == a then 0
  else if s3Perm w 1 == a then 1
  else 2

/-- Minimal-length coset representatives `W^I = {w ∈ S₃ : w⁻¹(α₁) ∈ Φ⁺}` for `I = {s₁}`. -/
def inWI (w : Fin 6) : Bool :=
  (s3InvAt w 0).val < (s3InvAt w 1).val

/-- Permutation action of `S₃` on the weight lattice `ℤ³` by permuting coordinates. -/
def actWeight (w : Fin 6) (wt : Int × Int × Int) : Int × Int × Int :=
  let get (k : Fin 3) : Int :=
    match k.val with
    | 0 => wt.1
    | 1 => wt.2.1
    | _ => wt.2.2
  (get (s3InvAt w 0), get (s3InvAt w 1), get (s3InvAt w 2))

/-- Shifted dot action `w · wt = w(wt + ρ) - ρ` for `ρ = (1, 0, -1)` in type `A₂`. -/
def dotAction (w : Fin 6) (wt : Int × Int × Int) : Int × Int × Int :=
  let shifted := (wt.1 + 1, wt.2.1, wt.2.2 - 1)
  let p := actWeight w shifted
  (p.1 - 1, p.2.1, p.2.2 + 1)

/-- Polynomial multiplication `(f * g)(k) = ∑_{i=0}^k f(i) g(k - i)` for `Nat → Int`. -/
def polyMul (f g : Nat → Int) (k : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc i => acc + f i * g (k - i)) 0

/-- Exact Kazhdan-Lusztig `R`-polynomials `R_{u,v}(q)` for `W = S₃`
(as coefficient functions `k ↦ [q^k] R_{u,v}(q)`). -/
def klR (u v : Fin 6) (k : Nat) : Int :=
  if u == v then
    if k == 0 then 1 else 0
  else if s3Bruhat u v then
    match s3Len v - s3Len u with
    | 1 => if k == 0 then -1 else if k == 1 then 1 else 0
    | 2 => if k == 0 then 1 else if k == 1 then -2 else if k == 2 then 1 else 0
    | 3 => if k == 0 then -1 else if k == 1 then 2 else if k == 2 then -2 else if k == 3 then 1 else 0
    | _ => 0
  else 0

/-- Right-hand side `∑_{u < z ≤ v} R_{u,z}(q) P_{z,v}(q)` of the Kazhdan-Lusztig
duality equation, evaluated at degree `k`. -/
def klDualityRHS (u v : Fin 6) (P : Fin 6 → Fin 6 → Nat → Int) (k : Nat) : Int :=
  (List.finRange 6).foldl
    (fun acc z =>
      if s3Bruhat u z && u != z && s3Bruhat z v then
        acc + polyMul (klR u z) (P z v) k
      else acc)
    0

/-- Parabolic Ext dimension `dim Ext^j_{𝒪^𝔭}(M_I(w_I y · (-2ρ)), L(w_I w · (-2ρ)))`
determined by the parabolic Kazhdan-Lusztig polynomial `P^{I,-}_{y,w}(q) = P_{w_I y, w_I w}(q)`
for `I = {s₁}` (`w_I = 1`). -/
def parabolicExtDim (P : Fin 6 → Fin 6 → Nat → Int) (y w : Fin 6) (j : Nat) : Nat :=
  if s3Bruhat y w && decide (j ≤ s3Len w - s3Len y) &&
      decide ((s3Len w - s3Len y - j) % 2 = 0) then
    (P (s3Mul 1 y) (s3Mul 1 w) ((s3Len w - s3Len y - j) / 2)).toNat
  else 0

theorem main :
    -- (1) General Bruhat-length logic for Proposition 14.4(b):
    --     `ℓ(y) > ℓ(w)` implies `Ext^j = 0` for all `j` (the valid direction).
    (∀ {W : Type} (le : W → W → Prop) (len : W → Nat) (extDim : W → W → Nat → Nat),
      (∀ y w : W, le y w → len y ≤ len w) →
      (∀ y w : W, ∀ j : Nat, extDim y w j ≠ 0 → le y w ∧ (j + len y) % 2 = len w % 2) →
      ∀ y w : W, len w < len y → ∀ j : Nat, extDim y w j = 0) ∧
    -- (2) First-principles Coxeter/parabolic structure for `(A₂, I = {s₁})` (`W = S₃`, `w_I = s₁`):
    --     permutation composition, Bruhat length monotonicity, `W^I` membership &
    --     length additivity & Bruhat preservation, and antidominant dot-action weights `w_I y · (-2ρ)`.
    ((∀ u v : Fin 6, ∀ i : Fin 3, s3Perm (s3Mul u v) i = s3Perm u (s3Perm v i)) ∧
      (∀ u v : Fin 6, s3Bruhat u v = true → s3Len u ≤ s3Len v) ∧
      (inWI 0 = true ∧ inWI 2 = true ∧ inWI 4 = true ∧ s3Len 0 < s3Len 2 ∧ s3Len 0 < s3Len 4) ∧
      (∀ y : Fin 6, inWI y = true → s3Len (s3Mul 1 y) = s3Len 1 + s3Len y) ∧
      (∀ y w : Fin 6, inWI y = true → inWI w = true →
        s3Bruhat y w = true → s3Bruhat (s3Mul 1 y) (s3Mul 1 w) = true) ∧
      (dotAction (s3Mul 1 0) (-2, 0, 2) = (-1, -1, 2) ∧
        dotAction (s3Mul 1 2) (-2, 0, 2) = (0, -1, 1) ∧
        dotAction (s3Mul 1 4) (-2, 0, 2) = (0, 0, 0))) ∧
    -- (3) Exact Hecke algebra `R`-polynomial recursion, universal `P_{u,v}(0) = 1` from
    --     Kazhdan-Lusztig duality, and explicit refutation of the `ℓ(y) < ℓ(w)` vanishing claim:
    ((∀ u v s : Fin 6, ∀ k : Nat,
        (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
        klR u v k =
          if s3Len (s3Mul s u) < s3Len u then
            klR (s3Mul s u) (s3Mul s v) k
          else
            (if k = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k - 1)) +
              ((if k = 0 then 0 else klR u (s3Mul s v) (k - 1)) - klR u (s3Mul s v) k)) ∧
      (∀ P : Fin 6 → Fin 6 → Nat → Int,
        (∀ u, P u u 0 = 1) →
        (∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0) →
        (∀ u v k, s3Bruhat u v = true → u ≠ v →
          (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
            klDualityRHS u v P k) →
        ∀ u v, s3Bruhat u v = true → P u v 0 = 1) ∧
      (∃ P : Fin 6 → Fin 6 → Nat → Int,
        (∀ u k, P u u k = if k = 0 then 1 else 0) ∧
        (∀ u v k, s3Bruhat u v = false → P u v k = 0) ∧
        (∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0) ∧
        (∀ u v k, s3Bruhat u v = true → u ≠ v →
          (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
            klDualityRHS u v P k) ∧
        (∀ y w : Fin 6, ∀ j : Nat,
          parabolicExtDim P y w j ≠ 0 →
            s3Bruhat y w = true ∧ (j + s3Len y) % 2 = s3Len w % 2) ∧
        (∀ w : Fin 6, inWI w = true → s3Len 0 < s3Len w →
          P (s3Mul 1 0) (s3Mul 1 w) 0 = 1 ∧
          ∃ r : Nat, parabolicExtDim P 0 w r = 1))) := by
  sorry

end OMA.S_mo_338858
