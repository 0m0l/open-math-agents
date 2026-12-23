import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_381668

/-!
# Sheaf Cohomology of the Grassmannian G(2,4) with Values in Twisted Tautological Bundles

Over an arbitrary field `k`, the Grassmannian `G = G(2,4)` embeds in `ℙ⁵_k` via the
Plücker quadric `Q = p₀ p₅ - p₁ p₄ + p₂ p₃ = 0` with standard affine open cover
`U₀, ..., U₅` (`p_a ≠ 0`). We model:
- `𝒪_{ℙ⁵}(d)` on `U_s` via Laurent polynomials `Exp6 → k` of finite support, total
  degree `d`, and poles only at vertices of the simplex `s`;
- `𝒪_G(d) = 𝒪_{ℙ⁵}(d) / Q · 𝒪_{ℙ⁵}(d - 2)` via the equivalence relation `IsOGRel`;
- the rank-2 tautological subbundle `𝒮(d)` as `ker(M : 𝒪_G(d)⁴ → 𝒪_G(d + 1)⁴)`;
- the rank-2 universal quotient bundle `𝒬(d)` (`ℰ(d)`) as
  `ker(M̃ : 𝒪_G(d + 1)⁴ → 𝒪_G(d + 2)⁴)`, fitting into the tautological exact sequences
  `0 → 𝒮(d) → 𝒪_G(d)⁴ → 𝒬(d) → 0` and `0 → 𝒬(d - 1) → 𝒪_G(d)⁴ → 𝒮(d + 1) → 0`.

We state the exact dimensions of the Čech cohomology groups `H^i(G(2,4), 𝒪_G(d))`,
`H^i(G(2,4), 𝒮(d))`, and `H^i(G(2,4), 𝒬(d))` for all `i : Nat` and `d : Int`.
-/

/-- A `q`-simplex of the standard Plücker affine cover `{U₀, ..., U₅}` of `ℙ⁵_k`. -/
structure Simplex (q : Nat) where
  verts : Fin (q + 1) → Fin 6
  strictMono : ∀ a b : Fin (q + 1), a.val < b.val → (verts a).val < (verts b).val

/-- Whether vertex `a ∈ Fin 6` belongs to the simplex `s`. -/
def Simplex.hasVert {q : Nat} (s : Simplex q) (a : Fin 6) : Prop :=
  ∃ i : Fin (q + 1), s.verts i = a

/-- The `j`-th face of a `(q + 1)`-simplex, obtained by deleting vertex `j`. -/
def Simplex.face {q : Nat} (s : Simplex (q + 1)) (j : Fin (q + 2)) : Simplex q where
  verts := fun i =>
    s.verts (if i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
  strictMono := by
    intro a b hab
    apply s.strictMono
    by_cases ha : a.val < j.val <;> by_cases hb : b.val < j.val <;> simp only [ha, hb, ↓reduceIte] <;> omega

/-- Exponent vectors `α ∈ ℤ⁶` for Laurent monomials in the Plücker coordinates `p₀, ..., p₅`. -/
abbrev Exp6 := Fin 6 → Int

/-- Total homogeneous degree of an exponent vector `α ∈ ℤ⁶`. -/
def expDeg (α : Exp6) : Int :=
  α 0 + α 1 + α 2 + α 3 + α 4 + α 5

/-- Shift exponent `a` down by 1 (corresponding to multiplication by `p_a`). -/
def expShift1 (a : Fin 6) (α : Exp6) : Exp6 :=
  fun i => α i - if i = a then 1 else 0

/-- Shift exponents `a` and `b` down by 1 (corresponding to multiplication by `p_a p_b`). -/
def expShift (a b : Fin 6) (α : Exp6) : Exp6 :=
  fun i => α i - (if i = a then 1 else 0) - (if i = b then 1 else 0)

/-- Predicate that `f : Exp6 → k` is a regular section of `𝒪_{ℙ⁵}(d)` on `U_s`. -/
def IsOP5 (k : Type) [Field k] (d : Int) {q : Nat} (s : Simplex q) (f : Exp6 → k) : Prop :=
  (∃ L : List Exp6, ∀ α, f α ≠ 0 → α ∈ L) ∧
  (∀ α, f α ≠ 0 → expDeg α = d) ∧
  (∀ α, f α ≠ 0 → ∀ a : Fin 6, α a < 0 → s.hasVert a)

/-- Multiplication by the Plücker coordinate `p_a`. -/
def mulP {k : Type} (a : Fin 6) (f : Exp6 → k) (α : Exp6) : k :=
  f (expShift1 a α)

/-- Multiplication by the Plücker quadric `Q = p₀ p₅ - p₁ p₄ + p₂ p₃`. -/
def mulQ {k : Type} [Field k] (f : Exp6 → k) (α : Exp6) : k :=
  f (expShift 0 5 α) - f (expShift 1 4 α) + f (expShift 2 3 α)

/-- Congruence modulo `Q · 𝒪_{ℙ⁵}(d - 2)` on `U_s`, defining sections of `𝒪_G(d)`. -/
def IsOGRel (k : Type) [Field k] (d : Int) {q : Nat} (s : Simplex q) (f g : Exp6 → k) : Prop :=
  ∃ h : Exp6 → k, IsOP5 k (d - 2) s h ∧ ∀ α : Exp6, f α - g α = mulQ h α

/-- Skew-symmetric Plücker matrix `M : 𝒪(d)⁴ → 𝒪(d + 1)⁴` whose kernel is `𝒮(d)`. -/
def matM {k : Type} [Field k] (v : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k
  | ⟨0, _⟩ => fun α => mulP 0 (v 1) α + mulP 1 (v 2) α + mulP 2 (v 3) α
  | ⟨1, _⟩ => fun α => -(mulP 0 (v 0) α) + mulP 3 (v 2) α + mulP 4 (v 3) α
  | ⟨2, _⟩ => fun α => -(mulP 1 (v 0) α) - mulP 3 (v 1) α + mulP 5 (v 3) α
  | ⟨3, _⟩ => fun α => -(mulP 2 (v 0) α) - mulP 4 (v 1) α - mulP 5 (v 2) α

/-- Dual skew-symmetric Plücker matrix `M̃ : 𝒪(d + 1)⁴ → 𝒪(d + 2)⁴` whose kernel is `𝒬(d)`. -/
def matMtilde {k : Type} [Field k] (v : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k
  | ⟨0, _⟩ => fun α => mulP 5 (v 1) α - mulP 4 (v 2) α + mulP 3 (v 3) α
  | ⟨1, _⟩ => fun α => -(mulP 5 (v 0) α) + mulP 2 (v 2) α - mulP 1 (v 3) α
  | ⟨2, _⟩ => fun α => mulP 4 (v 0) α - mulP 2 (v 1) α + mulP 0 (v 3) α
  | ⟨3, _⟩ => fun α => -(mulP 3 (v 0) α) + mulP 1 (v 1) α - mulP 0 (v 2) α

/-- A section of the twisted tautological subbundle `𝒮(d)` on `U_s ∩ G(2,4)`. -/
def IsSubSec (k : Type) [Field k] (d : Int) {q : Nat} (s : Simplex q)
    (v : Fin 4 → Exp6 → k) : Prop :=
  (∀ r : Fin 4, IsOP5 k d s (v r)) ∧
  (∀ r : Fin 4, IsOGRel k (d + 1) s (matM v r) (fun _ => 0))

/-- A section of the twisted universal quotient bundle `𝒬(d)` on `U_s ∩ G(2,4)`. -/
def IsQuotSec (k : Type) [Field k] (d : Int) {q : Nat} (s : Simplex q)
    (v : Fin 4 → Exp6 → k) : Prop :=
  (∀ r : Fin 4, IsOP5 k (d + 1) s (v r)) ∧
  (∀ r : Fin 4, IsOGRel k (d + 2) s (matMtilde v r) (fun _ => 0))

/-- Alternating sum `∑_{j=0}^{m-1} (-1)^j f(j)` over `Fin m`. -/
def altSum {k : Type} [Field k] : ∀ {m : Nat}, (Fin m → k) → k
  | 0, _ => 0
  | _ + 1, f => f 0 - altSum (fun j => f j.succ)

/-- Finite sum `∑_{j=0}^{n-1} f(j)` over `Fin n`. -/
def finSum {k : Type} [Field k] : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun j => f j.succ)

/-- Čech differential on scalar cochains `C^q(𝒰, 𝒪(d)) → C^{q+1}(𝒰, 𝒪(d))`. -/
def cechDiff1 {k : Type} [Field k] {q : Nat} (c : Simplex q → Exp6 → k)
    (s : Simplex (q + 1)) (α : Exp6) : k :=
  altSum (fun j : Fin (q + 2) => c (s.face j) α)

/-- Čech differential on rank-4 vector cochains `C^q(𝒰, 𝒪(d)⁴) → C^{q+1}(𝒰, 𝒪(d)⁴)`. -/
def cechDiff4 {k : Type} [Field k] {q : Nat} (c : Simplex q → Fin 4 → Exp6 → k)
    (s : Simplex (q + 1)) (r : Fin 4) (α : Exp6) : k :=
  altSum (fun j : Fin (q + 2) => c (s.face j) r α)

/-- Čech `q`-cocycles for `𝒪_G(d)`. -/
def IsOGCocycle (k : Type) [Field k] (d : Int) (q : Nat)
    (c : Simplex q → Exp6 → k) : Prop :=
  (∀ s : Simplex q, IsOP5 k d s (c s)) ∧
  (∀ s : Simplex (q + 1), IsOGRel k d s (cechDiff1 c s) (fun _ => 0))

/-- Čech `q`-coboundaries (modulo `Q`) for `𝒪_G(d)`. -/
def IsOGCoboundary (k : Type) [Field k] (d : Int) :
    ∀ (q : Nat), (Simplex q → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, IsOGRel k d s (c s) (fun _ => 0)
  | q + 1, c =>
    ∃ b : Simplex q → Exp6 → k,
      (∀ s : Simplex q, IsOP5 k d s (b s)) ∧
      (∀ s : Simplex (q + 1), IsOGRel k d s (c s) (cechDiff1 b s))

/-- Čech `q`-cocycles for the twisted tautological subbundle `𝒮(d)`. -/
def IsSubCocycle (k : Type) [Field k] (d : Int) (q : Nat)
    (c : Simplex q → Fin 4 → Exp6 → k) : Prop :=
  (∀ s : Simplex q, IsSubSec k d s (c s)) ∧
  (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (cechDiff4 c s r) (fun _ => 0))

/-- Čech `q`-coboundaries (modulo `Q`) for `𝒮(d)`. -/
def IsSubCoboundary (k : Type) [Field k] (d : Int) :
    ∀ (q : Nat), (Simplex q → Fin 4 → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, ∀ r : Fin 4, IsOGRel k d s (c s r) (fun _ => 0)
  | q + 1, c =>
    ∃ b : Simplex q → Fin 4 → Exp6 → k,
      (∀ s : Simplex q, IsSubSec k d s (b s)) ∧
      (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (c s r) (cechDiff4 b s r))

/-- Čech `q`-cocycles for the twisted universal quotient bundle `𝒬(d)`. -/
def IsQuotCocycle (k : Type) [Field k] (d : Int) (q : Nat)
    (c : Simplex q → Fin 4 → Exp6 → k) : Prop :=
  (∀ s : Simplex q, IsQuotSec k d s (c s)) ∧
  (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k (d + 1) s (cechDiff4 c s r) (fun _ => 0))

/-- Čech `q`-coboundaries (modulo `Q`) for `𝒬(d)`. -/
def IsQuotCoboundary (k : Type) [Field k] (d : Int) :
    ∀ (q : Nat), (Simplex q → Fin 4 → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, ∀ r : Fin 4, IsOGRel k (d + 1) s (c s r) (fun _ => 0)
  | q + 1, c =>
    ∃ b : Simplex q → Fin 4 → Exp6 → k,
      (∀ s : Simplex q, IsQuotSec k d s (b s)) ∧
      (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k (d + 1) s (c s r) (cechDiff4 b s r))

/-- Quotient vector space `Z / B` of scalar cochains has `k`-dimension `n`. -/
def HasCohomDim1 (k : Type) [Field k] {q : Nat}
    (Z B : (Simplex q → Exp6 → k) → Prop) (n : Nat) : Prop :=
  ∃ e : Fin n → Simplex q → Exp6 → k,
    (∀ j : Fin n, Z (e j)) ∧
    (∀ a : Fin n → k, B (fun s α => finSum (fun j => a j * e j s α)) → ∀ j : Fin n, a j = 0) ∧
    (∀ z : Simplex q → Exp6 → k, Z z →
      ∃ a : Fin n → k, B (fun s α => z s α - finSum (fun j => a j * e j s α)))

/-- Quotient vector space `Z / B` of rank-4 cochains has `k`-dimension `n`. -/
def HasCohomDim4 (k : Type) [Field k] {q : Nat}
    (Z B : (Simplex q → Fin 4 → Exp6 → k) → Prop) (n : Nat) : Prop :=
  ∃ e : Fin n → Simplex q → Fin 4 → Exp6 → k,
    (∀ j : Fin n, Z (e j)) ∧
    (∀ a : Fin n → k, B (fun s r α => finSum (fun j => a j * e j s r α)) → ∀ j : Fin n, a j = 0) ∧
    (∀ z : Simplex q → Fin 4 → Exp6 → k, Z z →
      ∃ a : Fin n → k, B (fun s r α => z s r α - finSum (fun j => a j * e j s r α)))

/-- Standard binomial coefficient `C(n, m)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => binom n m + binom n (m + 1)

/-- Dimension of `H^i(G(2,4), 𝒪_G(d))`. -/
def dimO (i : Nat) (d : Int) : Nat :=
  if i = 0 ∧ 0 ≤ d then binom (d.toNat + 5) 5 - binom (d.toNat + 3) 5
  else if i = 4 ∧ d ≤ -4 then binom ((-d + 1).toNat) 5 - binom ((-d - 1).toNat) 5
  else 0

/-- Dimension of `H^i(G(2,4), 𝒮(d))`. -/
def dimS (i : Nat) (d : Int) : Nat :=
  if i = 0 ∧ 1 ≤ d then 4 * binom (d.toNat + 3) 4
  else if i = 4 ∧ d ≤ -4 then 4 * binom ((-d).toNat) 4
  else 0

/-- Dimension of `H^i(G(2,4), 𝒬(d))`. -/
def dimE (i : Nat) (d : Int) : Nat :=
  if i = 0 ∧ 0 ≤ d then 4 * binom (d.toNat + 4) 4
  else if i = 4 ∧ d ≤ -5 then 4 * binom ((-d - 1).toNat) 4
  else 0

/-- Over an arbitrary field `k`, the Čech cohomology groups of `G(2,4)` with values in
`𝒪_G(d)`, the twisted tautological subbundle `𝒮(d)`, and the twisted universal quotient
bundle `𝒬(d)` have exact dimensions `dimO i d`, `dimS i d`, and `dimE i d` for all
`i : Nat` and `d : Int`. -/
theorem main :
    ∀ (k : Type) [Field k] [DecidableEq k] (i : Nat) (d : Int),
      HasCohomDim1 k (IsOGCocycle k d i) (IsOGCoboundary k d i) (dimO i d) ∧
      HasCohomDim4 k (IsSubCocycle k d i) (IsSubCoboundary k d i) (dimS i d) ∧
      HasCohomDim4 k (IsQuotCocycle k d i) (IsQuotCoboundary k d i) (dimE i d) := by
  sorry

end OMA.S_mo_381668
