import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Pullback of D-Modules and Koszul Resolution (MathOverflow 144020)

Given a regular embedding $i : Y \hookrightarrow X$ locally cut out by commuting equations
$x_1, \dots, x_c$ and a left $\mathcal{D}_X$-module $M$, the derived pullback
$i_* L i^* M \simeq i_* \mathcal{O}_Y \otimes^L_{\mathcal{O}_X} M$ is computed by the
$\mathcal{O}_X$-Koszul complex $K_\bullet(M; x_1, \dots, x_c)$. Although the
$\mathcal{O}_X$-Koszul resolution of $i_* \mathcal{O}_Y$ is not a resolution by
$i_* \mathcal{D}_Y$-modules, the $\mathcal{D}_Y$-module structure on $H^{-q}(L i^* M)
\cong H_q(K_\bullet(M; x_1, \dots, x_c))$ is computed explicitly as follows:

1. **Cartan / Lie-derivative lift on the Koszul complex (arbitrary codimension $c$):**
   For any operator $\theta \in D$ tangent to $Y$, i.e. satisfying
   $[\theta, x_j] = \sum_{k=1}^c x_k a_{jk}$ with $a_{jk}$ commuting with $x_1, \dots, x_c$,
   the naive componentwise action $\theta \cdot (m\,e_I) = (\theta m)\,e_I$ fails in general
   to commute with the Koszul differential $d_K$. Adding the exterior correction
   $\mathcal{L}_{\theta, A} = \theta + \sum_{j,k} a_{jk}\,\varepsilon_k \iota_j$ produces a
   degree-preserving chain map commuting with $d_K$, obeying the Leibniz rule and scaling,
   such that every $I_Y$-vanishing operator $\eta = \sum_k x_k \xi_k$ is explicitly
   null-homotopic via $h_\xi = \sum_k \varepsilon_k \circ \xi_k$, and every $x_j$ is
   null-homotopic via $\varepsilon_j$. Thus the induced action on $H_q(K_\bullet(M; \mathbf{x}))$
   depends only on the class of $\theta$ modulo $I_Y$ and yields the $\mathcal{D}_Y$-module
   structure.

2. **Bimodule Koszul resolution of the transfer bimodule $\mathcal{D}_{Y \to X}$:**
   Whenever a subring $D_Y \subseteq D_X$ commutes with $x_1, \dots, x_c$ (so $A = 0$ for
   $\theta \in D_Y$), $K_\bullet(D_X; \mathbf{x})$ is a complex of $(D_Y, D_X)$-bimodules
   whose Koszul differential is right $D_X$-linear and left $D_Y$-linear. Whenever left
   multiplication by $x_1, \dots, x_c$ admits a PBW-type normal form
   $M \simeq \bigoplus_{\alpha \in \mathbb{N}^c} x^\alpha B$ (as for the Weyl algebra
   $D_X = A_c(D_Y)$ with $B = D_Y[\partial_1, \dots, \partial_c]$), an explicit contracting
   homotopy shows $K_\bullet(M; \mathbf{x})$ is exact in every degree $q > 0$ and has
   $H_0 \cong B$ (giving the free right-$D_X$ resolution of $\mathcal{D}_{Y \to X}$).

3. **Concrete Weyl-algebra demonstration:**
   On $M = \mathbb{Z}[x]$ with $x_0 = x$ and the tangential Euler operator $\theta = x \partial_x$
   ($[\theta, x] = x$, $a_{00} = 1$), naive componentwise action fails to commute with $d_K$,
   whereas $\mathcal{L}_{\theta, 1}$ commutes with $d_K$ and is null-homotopic via
   $h_{\partial_x}$.
-/

namespace OMA.S_mo_144020

/-- Koszul sign $(-1)^{|\{j \in s : j < i\}|}$ for inserting/removing index `i` in `s`. -/
def koszulSign {c : ℕ} (i : Fin c) (s : Finset (Fin c)) : ℤ :=
  (-1 : ℤ) ^ (s.filter (· < i)).card

/-- A graded chain in the exterior Koszul complex $K_\bullet(M; x_1, \dots, x_c)$,
represented as a function on exterior basis subsets `s : Finset (Fin c)`. -/
abbrev KoszulChain (c : ℕ) (M : Type*) := Finset (Fin c) → M

/-- A Koszul chain is homogeneous of degree `q` if it vanishes outside subsets of size `q`. -/
def IsHomog {c : ℕ} {M : Type*} [Zero M] (q : ℕ) (ω : KoszulChain c M) : Prop :=
  ∀ s : Finset (Fin c), s.card ≠ q → ω s = 0

/-- Exterior multiplication $\varepsilon_i = e_i \wedge -$ on the Koszul complex. -/
def koszulWedge {c : ℕ} {M : Type*} [AddCommGroup M]
    (i : Fin c) (ω : KoszulChain c M) : KoszulChain c M :=
  fun s => if i ∈ s then koszulSign i s • ω (s.erase i) else 0

/-- Interior contraction $\iota_i$ on the Koszul complex. -/
def koszulContr {c : ℕ} {M : Type*} [AddCommGroup M]
    (i : Fin c) (ω : KoszulChain c M) : KoszulChain c M :=
  fun s => if i ∈ s then 0 else koszulSign i s • ω (insert i s)

/-- Componentwise application of a map `f : M → N` to a Koszul chain. -/
def koszulMap {c : ℕ} {M N : Type*} (f : M → N) (ω : KoszulChain c M) : KoszulChain c N :=
  fun s => f (ω s)

/-- The Koszul differential $d_K = \sum_{i=1}^c x_i \iota_i$ on $K_\bullet(M; x_1, \dots, x_c)$. -/
def koszulDiff {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (x : Fin c → D) (ω : KoszulChain c M) : KoszulChain c M :=
  fun s => ∑ i : Fin c, x i • koszulContr i ω s

/-- The Cartan / Lie-derivative lift $\mathcal{L}_{\theta, A} = \theta + \sum_{j,k} a_{jk} \varepsilon_k \iota_j$
of a tangential operator $\theta \in D$ with $[\theta, x_j] = \sum_k x_k a_{jk}$. -/
def koszulLieLift {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (θ : D) (A : Fin c → Fin c → D) (ω : KoszulChain c M) : KoszulChain c M :=
  fun s => θ • ω s + ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s

/-- The explicit contracting homotopy $h_\xi = \sum_{k=1}^c \varepsilon_k \circ \xi_k$
witnessing that $I_Y$-vanishing operators $\sum_k x_k \xi_k$ act trivially on Koszul homology. -/
def koszulNullHomotopy {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (ξ : Fin c → D) (ω : KoszulChain c M) : KoszulChain c M :=
  fun s => ∑ k : Fin c, koszulWedge k (koszulMap (fun m => ξ k • m) ω) s

/-- The explicit monomial contracting homotopy on a PBW-graded Koszul complex
$M \simeq ((\mathrm{Fin}\, c \to \mathbb{N}) \to B)$. -/
def pbwHomotopy {c : ℕ} {B : Type*} [Zero B]
    (ω : KoszulChain c ((Fin c → ℕ) → B)) : KoszulChain c ((Fin c → ℕ) → B) :=
  fun s β =>
    if hs : s.Nonempty then
      if ∀ i : Fin c, i < s.min' hs → β i = 0 then
        ω (s.erase (s.min' hs)) (Function.update β (s.min' hs) (β (s.min' hs) + 1))
      else 0
    else 0

/-- The monoid-ring shift action of $x_i$ on `(Fin c → ℕ) → B`. -/
def pbwShift {c : ℕ} {B : Type*} [Zero B] (i : Fin c)
    (f : (Fin c → ℕ) → B) : (Fin c → ℕ) → B :=
  fun β => if 0 < β i then f (Function.update β i (β i - 1)) else 0

/-- The Koszul differential on PBW normal forms `(Fin c → ℕ) → B`. -/
def pbwKoszulDiff {c : ℕ} {B : Type*} [AddCommGroup B]
    (ω : KoszulChain c ((Fin c → ℕ) → B)) : KoszulChain c ((Fin c → ℕ) → B) :=
  fun s β => ∑ i : Fin c, pbwShift i (koszulContr i ω s) β

/-- The concrete 1-variable Euler operator $\theta = x \partial_x$ on $\mathbb{Z}[x]$. -/
noncomputable def polyEuler (p : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.X * Polynomial.derivative p

/-- The concrete codimension-1 Koszul differential $d_K(\omega)(s) = x \cdot \iota_0(\omega)(s)$
on $K_\bullet(\mathbb{Z}[x]; x)$. -/
noncomputable def polyKoszulDiff (ω : KoszulChain 1 (Polynomial ℤ)) : KoszulChain 1 (Polynomial ℤ) :=
  fun s => Polynomial.X * koszulContr (0 : Fin 1) ω s

/-- The concrete Cartan-corrected lift $\mathcal{L}_{x\partial_x, 1}$ on $K_\bullet(\mathbb{Z}[x]; x)$. -/
noncomputable def polyEulerLift (ω : KoszulChain 1 (Polynomial ℤ)) : KoszulChain 1 (Polynomial ℤ) :=
  fun s => polyEuler (ω s) + koszulWedge (0 : Fin 1) (koszulContr (0 : Fin 1) ω) s

theorem main :
    -- Pillar 1: Coordinate-free Cartan / Lie-derivative action of tangential operators on K_•(M; x)
    (∀ (c : ℕ) (D M : Type) [Ring D] [AddCommGroup M] [Module D M]
        (x : Fin c → D),
        (∀ i j : Fin c, x i * x j = x j * x i) →
        -- 1a. d_K^2 = 0 and d_K lowers degree by 1
        (∀ ω : KoszulChain c M, koszulDiff x (koszulDiff x ω) = 0) ∧
        (∀ (q : ℕ) (ω : KoszulChain c M),
          IsHomog (q + 1) ω → IsHomog q (koszulDiff x ω)) ∧
        -- 1b. Every x_j is explicitly null-homotopic on K_•(M; x) via wedge_j
        (∀ (j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)),
          koszulDiff x (koszulWedge j ω) s + koszulWedge j (koszulDiff x ω) s = x j • ω s) ∧
        -- 1c. Cartan / Lie lift of any tangential operator θ with [θ, x_j] = ∑_k x_k A_{jk}
        --     preserves degree and commutes with d_K
        (∀ (θ : D) (A : Fin c → Fin c → D),
          (∀ j : Fin c, θ * x j - x j * θ = ∑ k : Fin c, x k * A j k) →
          (∀ i j k : Fin c, x i * A j k = A j k * x i) →
          (∀ (q : ℕ) (ω : KoszulChain c M),
            IsHomog q ω → IsHomog q (koszulLieLift θ A ω)) ∧
          (∀ ω : KoszulChain c M,
            koszulDiff x (koszulLieLift θ A ω) = koszulLieLift θ A (koszulDiff x ω)) ∧
          -- Leibniz rule for any f commuting with x_1, ..., x_c
          (∀ (f : D) (ω : KoszulChain c M) (s : Finset (Fin c)),
            (∀ j k : Fin c, A j k * f = f * A j k) →
            koszulLieLift θ A (koszulMap (fun m => f • m) ω) s =
              f • koszulLieLift θ A ω s + (θ * f - f * θ) • ω s) ∧
          -- O_X-scaling compatibility: L_{f θ, f A} = f L_{θ, A}
          (∀ (f : D) (ω : KoszulChain c M) (s : Finset (Fin c)),
            koszulLieLift (f * θ) (fun j k => f * A j k) ω s =
              f • koszulLieLift θ A ω s)) ∧
        -- 1d. Any I_Y-vanishing operator η = ∑_k x_k ξ_k is explicitly null-homotopic via h_ξ
        (∀ (ξ : Fin c → D) (B : Fin c → Fin c → D),
          (∀ j k : Fin c, ξ k * x j - x j * ξ k = B j k) →
          ∀ (ω : KoszulChain c M) (s : Finset (Fin c)),
            koszulDiff x (koszulNullHomotopy ξ ω) s +
              koszulNullHomotopy ξ (koszulDiff x ω) s =
            koszulLieLift (∑ k : Fin c, x k * ξ k) B ω s)) ∧
    -- Pillar 2: Exactness of the PBW / Weyl-algebra Koszul resolution of D_{Y → X}
    --           and bimodule compatibility with tangential subring D_Y
    (∀ (c : ℕ) (B : Type) [AddCommGroup B],
      -- 2a. Explicit contracting homotopy: (d_K H + H d_K)(ω)(s, β) = ω(s, β) unless s = ∅ and β = 0
      (∀ (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c →₀ ℕ),
        (s ≠ ∅ ∨ β ≠ 0) →
        pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β) ∧
      -- 2b. Exactness in every positive degree q + 1: every cycle is a boundary
      (∀ (q : ℕ) (ω : KoszulChain c ((Fin c → ℕ) → B)),
        IsHomog (q + 1) ω → pbwKoszulDiff ω = 0 →
        IsHomog (q + 2) (pbwHomotopy ω) ∧ pbwKoszulDiff (pbwHomotopy ω) = ω) ∧
      -- 2c. Exactness in degree 0: H_0 ≅ B (a 0-chain is a boundary iff its constant term vanishes)
      (∀ (ω : KoszulChain c ((Fin c → ℕ) → B)),
        IsHomog 0 ω →
        (ω ∅ 0 = 0 ↔ ∃ τ : KoszulChain c ((Fin c → ℕ) → B),
          IsHomog 1 τ ∧ pbwKoszulDiff τ = ω))) ∧
    -- Pillar 2d: When D_Y ⊆ D_X commutes with x_1, ..., x_c, K_•(D_X; x) is a complex of
    --            (D_Y, D_X)-bimodules and the canonical pairing with M is D_Y-linear & D_X-balanced
    (∀ (c : ℕ) (D_Y D_X M : Type) [Ring D_Y] [Ring D_X] [AddCommGroup M]
        [Module D_X M] (ι : D_Y →+* D_X) (x : Fin c → D_X),
        (∀ (q : D_Y) (j : Fin c), ι q * x j = x j * ι q) →
        -- Left D_Y-linearity and right D_X-linearity of d_K on K_•(D_X; x)
        (∀ (q : D_Y) (r : D_X) (ω : KoszulChain c D_X) (s : Finset (Fin c)),
          koszulDiff x (koszulMap (fun p => ι q * p * r) ω) s =
            ι q * koszulDiff x ω s * r) ∧
        -- The canonical pairing Φ(ω, m)(s) = ω(s) • m is D_X-balanced, D_Y-linear, and commutes with d_K
        (∀ (q : D_Y) (r : D_X) (ω : KoszulChain c D_X) (m : M) (s : Finset (Fin c)),
          koszulMap (fun p => p • m) (koszulMap (fun p => p * r) ω) s =
            koszulMap (fun p => p • (r • m)) ω s ∧
          koszulMap (fun p => p • m) (koszulMap (fun p => ι q * p) ω) s =
            ι q • koszulMap (fun p => p • m) ω s ∧
          koszulDiff x (koszulMap (fun p => p • m) ω) s =
            koszulMap (fun p => p • m) (koszulDiff x ω) s)) ∧
    -- Pillar 3: Concrete demonstration on M = ℤ[x] with tangential Euler operator θ = x ∂_x
    ((∃ ω : KoszulChain 1 (Polynomial ℤ),
        IsHomog 1 ω ∧
        polyKoszulDiff (koszulMap polyEuler ω) ≠ koszulMap polyEuler (polyKoszulDiff ω)) ∧
     (∀ ω : KoszulChain 1 (Polynomial ℤ),
        polyKoszulDiff (polyEulerLift ω) = polyEulerLift (polyKoszulDiff ω)) ∧
     (∀ (ω : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)),
        polyKoszulDiff (koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative ω)) s +
          koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative (polyKoszulDiff ω)) s =
        polyEulerLift ω s)) := by
  sorry

end OMA.S_mo_144020
