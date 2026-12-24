import Mathlib

/-!
# Riemannian Cones, Sasaki-Einstein Equivalence, and 3-Sasakian Quaternion Lifts

Source: https://mathoverflow.net/questions/425698
(question body: Riemannian cone `C(M) = M × ℝ_{>0}` with metric `t² g + dt ⊗ dt`, Sasakian
structure via homothety-invariant Kähler cone, Sasaki-Einstein iff Calabi-Yau / Ricci-flat cone,
and 3-Sasakian iff hyperkähler cone).

Conventions:
- Coordinates on `C(M) = ℝ^n × ℝ_{>0}` are pairs `(x, t) : (Fin n → ℝ) × ℝ` with `t > 0`;
  tangent indices live in `Fin n ⊕ Unit` (`Sum.inl i` for base coordinates `x_i`, `Sum.inr ()`
  for the radial coordinate `t`).
- `coneG n g i j (x, t)` is the block-diagonal metric `t² g_{ij}(x) ⊕ 1`, with inverse
  `coneInv n ginv i j (x, t) = t⁻² ginv_{ij}(x) ⊕ 1`.
- `chris`, `riem`, and `ric` are the standard Levi-Civita Christoffel symbols, Riemann tensor
  `R^d_{cab} = ∂_a Γ^d_{bc} - ∂_b Γ^d_{ac} + ∑_e (Γ^d_{ae} Γ^e_{bc} - Γ^d_{be} Γ^e_{ac})`,
  and Ricci tensor `Ric_{cb} = ∑_a R^a_{cab}` computed from coordinate partial derivatives.
- `coneEndo` lifts an almost-contact triple `(φ, ξ, η)` on a tangent space `V` to an
  endomorphism `J(v, s) = (φ v - (s / t) ξ, t · η v)` on `V × ℝ` (written in the normalized
  radial basis `e_r = t ∂_t` as `J(v, c) = (φ v - c ξ, η v)`).

Formalized results:
1. Exact cone metric inverse, determinant `det(g_C) = t^{2n} det(g)`, and homothety scaling
   `h_λ*(g_C) = λ² g_C` for `λ > 0`.
2. Exact Levi-Civita Christoffel symbols of `g_C` for any smooth symmetric nondegenerate base
   metric `g`: `Γ^t_{tt} = 0`, `Γ^t_{ti} = 0`, `Γ^k_{tt} = 0`, `Γ^t_{ij} = -t g_{ij}`,
   `Γ^k_{tj} = Γ^k_{jt} = t⁻¹ δ_{kj}`, and `Γ^k_{ij} = Γ^{(g), k}_{ij}`, together with
   homothety invariance of the Levi-Civita connection.
3. Exact Riemann curvature tensor of `g_C`: all radial components vanish
   (`R^t_{tab} = R^d_{tab} = R^t_{kab} = 0`) and the base components satisfy
   `R^{(C), l}_{kij} = R^{(g), l}_{kij} - (δ^l_i g_{jk} - δ^l_j g_{ik})`, implying flatness of
   `C(M)` iff `g` has constant sectional curvature `+1`.
4. Exact Ricci tensor of `g_C`: `Ric^{(C)}_{tt} = 0`, `Ric^{(C)}_{tj} = Ric^{(C)}_{jt} = 0`,
   and `Ric^{(C)}_{kj} = Ric^{(g)}_{kj} - (n - 1) g_{kj}`; hence `C(M)` is Ricci-flat iff `M`
   is Einstein with constant `n - 1`.
5. Homothety-invariant cone almost-complex structure `J`: for any almost-contact metric
   structure `(φ, ξ, η, g)` on `V`, `J² = -I`, `J` preserves `g_C`, `ω(u, v) = g_C(J u, v)` is
   skew-symmetric, and `J` commutes with the homothety differential `(v, s) ↦ (v, λ s)`.
6. 3-Sasakian quaternion algebra: three compatible almost-contact metric structures satisfying
   `φ_a φ_b - η_b ⊗ ξ_a = ε_{abc} φ_c - δ_{ab} I`, `φ_a ξ_b = ε_{abc} ξ_c`, `η_a ∘ φ_b = ε_{abc} η_c`,
   `η_a(ξ_b) = δ_{ab}` lift to three `g_C`-orthogonal endomorphisms `J₁, J₂, J₃` satisfying the
   quaternionic relations `J₁² = J₂² = J₃² = J₁ J₂ J₃ = -I` and `J₁ J₂ = J₃`, `J₂ J₃ = J₁`,
   `J₃ J₁ = J₂`.

What is NOT stated: the global orbifold/twistor theorem of LeBrun (1995) showing that a smooth
contact Fano Kähler-Einstein manifold yields a 3-Sasakian circle bundle (the open-ended converse
question asked about singular projective orbifolds), nor integrability of `J` from normality.

Credit: @yhay81
-/

namespace OMA.S_mo_425698

/-- Coordinate partial derivative on `ℝ^n × ℝ` along `Fin n ⊕ Unit`. -/
noncomputable def cDeriv {n : ℕ} (a : Fin n ⊕ Unit) (f : (Fin n → ℝ) × ℝ → ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  match a with
  | Sum.inl i => deriv (fun s : ℝ => f (Function.update p.1 i s, p.2)) (p.1 i)
  | Sum.inr () => deriv (fun s : ℝ => f (p.1, s)) p.2

/-- Coordinate partial derivative on `ℝ^n`. -/
noncomputable def bDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

/-- Cone metric `g_C = t² g + dt ⊗ dt` on `ℝ^n × ℝ`. -/
def coneG (n : ℕ) (g : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (a b : Fin n ⊕ Unit) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  match a, b with
  | Sum.inl i, Sum.inl j => p.2 ^ 2 * g i j p.1
  | Sum.inr (), Sum.inr () => 1
  | _, _ => 0

/-- Inverse cone metric `g_C⁻¹ = t⁻² g⁻¹ ⊕ 1` on `ℝ^n × ℝ`. -/
noncomputable def coneInv (n : ℕ) (ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (a b : Fin n ⊕ Unit) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  match a, b with
  | Sum.inl i, Sum.inl j => (p.2 ^ 2)⁻¹ * ginv i j p.1
  | Sum.inr (), Sum.inr () => 1
  | _, _ => 0

/-- Christoffel symbols `Γ^c_{ab}` on `ℝ^n`. -/
noncomputable def bChris (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (c a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin n, ginv c d x * (bDeriv a (g b d) x + bDeriv b (g a d) x - bDeriv d (g a b) x)

/-- Christoffel symbols `Γ^c_{ab}` on `ℝ^n × ℝ`. -/
noncomputable def cChris (n : ℕ) (G Ginv : Fin n ⊕ Unit → Fin n ⊕ Unit → (Fin n → ℝ) × ℝ → ℝ)
    (c a b : Fin n ⊕ Unit) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin n ⊕ Unit, Ginv c d p * (cDeriv a (G b d) p + cDeriv b (G a d) p - cDeriv d (G a b) p)

/-- Riemann tensor `R^d_{cab} = ∂_a Γ^d_{bc} - ∂_b Γ^d_{ac} + ∑_e (Γ^d_{ae} Γ^e_{bc} - Γ^d_{be} Γ^e_{ac})` on `ℝ^n`. -/
noncomputable def bRiem (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (d c a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  bDeriv a (bChris n g ginv d b c) x - bDeriv b (bChris n g ginv d a c) x +
    ∑ e : Fin n, (bChris n g ginv d a e x * bChris n g ginv e b c x -
                  bChris n g ginv d b e x * bChris n g ginv e a c x)

/-- Riemann tensor on `ℝ^n × ℝ`. -/
noncomputable def cRiem (n : ℕ) (G Ginv : Fin n ⊕ Unit → Fin n ⊕ Unit → (Fin n → ℝ) × ℝ → ℝ)
    (d c a b : Fin n ⊕ Unit) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  cDeriv a (cChris n G Ginv d b c) p - cDeriv b (cChris n G Ginv d a c) p +
    ∑ e : Fin n ⊕ Unit, (cChris n G Ginv d a e p * cChris n G Ginv e b c p -
                         cChris n G Ginv d b e p * cChris n G Ginv e a c p)

/-- Ricci tensor `Ric_{cb} = ∑_a R^a_{cab}` on `ℝ^n`. -/
noncomputable def bRic (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (c b : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, bRiem n g ginv a c a b x

/-- Ricci tensor `Ric_{cb} = ∑_a R^a_{cab}` on `ℝ^n × ℝ`. -/
noncomputable def cRic (n : ℕ) (G Ginv : Fin n ⊕ Unit → Fin n ⊕ Unit → (Fin n → ℝ) × ℝ → ℝ)
    (c b : Fin n ⊕ Unit) (p : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ a : Fin n ⊕ Unit, cRiem n G Ginv a c a b p

/-- Cone almost-complex structure lifted from an almost-contact triple `(φ, ξ, η)` at radius `t`. -/
noncomputable def coneJ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] V) (ξ : V) (η : V →ₗ[ℝ] ℝ) (t : ℝ) : V × ℝ →ₗ[ℝ] V × ℝ where
  toFun p := (φ p.1 - (p.2 / t) • ξ, t * η p.1)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_div, add_smul]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, map_smul,
        mul_div_assoc, mul_smul, smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, map_smul]; ring

/-- Predicate for an almost-contact metric structure `(φ, ξ, η, g)` on `V`. -/
def IsAlmostContactMetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] V) (ξ : V) (η : V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  η ξ = 1 ∧ φ ξ = 0 ∧ (∀ v, η (φ v) = 0) ∧
  (∀ v, φ (φ v) = -v + η v • ξ) ∧
  (∀ v w, g (φ v) (φ w) = g v w - η v * η w) ∧
  (∀ v, g ξ v = η v) ∧ (∀ v w, g v w = g w v)

theorem main : (∀ (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ), 0 < t → (∀ i j y, g i j y = g j i y) → (∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0) → (∀ a b : Fin n ⊕ Unit, (∑ c : Fin n ⊕ Unit, coneG n g a c (x, t) * coneInv n ginv c b (x, t)) = if a = b then 1 else 0) ∧ Matrix.det (Matrix.of fun a b => coneG n g a b (x, t)) = t ^ (2 * n) * Matrix.det (Matrix.of fun i j => g i j x) ∧ ∀ (lam : ℝ), 0 < lam → ∀ a b : Fin n ⊕ Unit, coneG n g a b (x, lam * t) * (match a with | Sum.inl _ => 1 | Sum.inr () => lam) * (match b with | Sum.inl _ => 1 | Sum.inr () => lam) = lam ^ 2 * coneG n g a b (x, t)) ∧ (∀ (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ), 0 < t → (∀ i j, ContDiff ℝ 2 (g i j)) → (∀ i j, ContDiff ℝ 1 (ginv i j)) → (∀ i j y, g i j y = g j i y) → (∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0) → (∀ i j k : Fin n, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (x, t) = 0 ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl i) (x, t) = 0 ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inr ()) (x, t) = 0 ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inl j) (x, t) = -t * g i j x ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = (if k = j then t⁻¹ else 0) ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr ()) (x, t) = (if k = j then t⁻¹ else 0) ∧ cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = bChris n g ginv k i j x) ∧ (∀ (lam : ℝ), 0 < lam → ∀ c a b : Fin n ⊕ Unit, cChris n (coneG n g) (coneInv n ginv) c a b (x, lam * t) * (match a with | Sum.inl _ => 1 | Sum.inr () => lam) * (match b with | Sum.inl _ => 1 | Sum.inr () => lam) = (match c with | Sum.inl _ => 1 | Sum.inr () => lam) * cChris n (coneG n g) (coneInv n ginv) c a b (x, t))) ∧ (∀ (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ), 0 < t → (∀ i j, ContDiff ℝ 2 (g i j)) → (∀ i j, ContDiff ℝ 1 (ginv i j)) → (∀ i j y, g i j y = g j i y) → (∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0) → (∀ (a b : Fin n ⊕ Unit) (d : Fin n ⊕ Unit), cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) a b (x, t) = 0 ∧ cRiem n (coneG n g) (coneInv n ginv) d (Sum.inr ()) a b (x, t) = 0) ∧ (∀ i j k : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = 0 ∧ cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = 0) ∧ (∀ i j k l : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = bRiem n g ginv l k i j x - ((if l = i then g j k x else 0) - (if l = j then g i k x else 0)))) ∧ (∀ (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ), 0 < t → (∀ i j, ContDiff ℝ 2 (g i j)) → (∀ i j, ContDiff ℝ 1 (ginv i j)) → (∀ i j y, g i j y = g j i y) → (∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0) → cRic n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (x, t) = 0 ∧ (∀ j : Fin n, cRic n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (x, t) = 0 ∧ cRic n (coneG n g) (coneInv n ginv) (Sum.inl j) (Sum.inr ()) (x, t) = 0) ∧ (∀ k j : Fin n, cRic n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (x, t) = bRic n g ginv k j x - ((n : ℝ) - 1) * g k j x) ∧ ((∀ a b, cRic n (coneG n g) (coneInv n ginv) a b (x, t) = 0) ↔ (∀ k j, bRic n g ginv k j x = ((n : ℝ) - 1) * g k j x))) ∧ (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (φ : V →ₗ[ℝ] V) (ξ : V) (η : V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t lam : ℝ), 0 < t → 0 < lam → IsAlmostContactMetric φ ξ η g → (∀ u : V × ℝ, coneJ φ ξ η t (coneJ φ ξ η t u) = -u) ∧ (∀ u v : V × ℝ, t ^ 2 * g (coneJ φ ξ η t u).1 (coneJ φ ξ η t v).1 + (coneJ φ ξ η t u).2 * (coneJ φ ξ η t v).2 = t ^ 2 * g u.1 v.1 + u.2 * v.2) ∧ (∀ u : V × ℝ, t ^ 2 * g (coneJ φ ξ η t u).1 u.1 + (coneJ φ ξ η t u).2 * u.2 = 0) ∧ (∀ u : V × ℝ, coneJ φ ξ η (lam * t) (u.1, lam * u.2) = ((coneJ φ ξ η t u).1, lam * (coneJ φ ξ η t u).2))) ∧ (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (φ : Fin 3 → V →ₗ[ℝ] V) (ξ : Fin 3 → V) (η : Fin 3 → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : ℝ), 0 < t → (∀ a : Fin 3, IsAlmostContactMetric (φ a) (ξ a) (η a) g) → η 0 (ξ 1) = 0 → η 1 (ξ 2) = 0 → η 2 (ξ 0) = 0 → η 1 (ξ 0) = 0 → η 2 (ξ 1) = 0 → η 0 (ξ 2) = 0 → φ 0 (ξ 1) = ξ 2 → φ 1 (ξ 2) = ξ 0 → φ 2 (ξ 0) = ξ 1 → (∀ v, φ 0 (φ 1 v) = φ 2 v + η 1 v • ξ 0) → (∀ v, φ 1 (φ 2 v) = φ 0 v + η 2 v • ξ 1) → (∀ v, φ 2 (φ 0 v) = φ 1 v + η 0 v • ξ 2) → (∀ v, η 0 (φ 1 v) = η 2 v) → (∀ v, η 1 (φ 2 v) = η 0 v) → (∀ v, η 2 (φ 0 v) = η 1 v) → (∀ u : V × ℝ, coneJ (φ 0) (ξ 0) (η 0) t (coneJ (φ 1) (ξ 1) (η 1) t u) = coneJ (φ 2) (ξ 2) (η 2) t u ∧ coneJ (φ 1) (ξ 1) (η 1) t (coneJ (φ 2) (ξ 2) (η 2) t u) = coneJ (φ 0) (ξ 0) (η 0) t u ∧ coneJ (φ 2) (ξ 2) (η 2) t (coneJ (φ 0) (ξ 0) (η 0) t u) = coneJ (φ 1) (ξ 1) (η 1) t u ∧ coneJ (φ 0) (ξ 0) (η 0) t (coneJ (φ 1) (ξ 1) (η 1) t (coneJ (φ 2) (ξ 2) (η 2) t u)) = -u)) := by sorry

end OMA.S_mo_425698
