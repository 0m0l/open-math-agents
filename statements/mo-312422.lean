import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_312422

/-!
# Inflation of Stiefel–Whitney classes $w_j$ from $\mathrm{SO}(N)$ to $\mathrm{Spin}(N)$ (`mo-312422`)

For the central extension $1 \to \mathbb{Z}_2 \to \mathrm{Spin}(N) \xrightarrow{\pi} \mathrm{SO}(N) \to 1$
classified by $w_2 \in H^2(B\mathrm{SO}(N), \mathbb{Z}_2)$ (and analogously in group cohomology
$H^2(G, \mathbb{Z}_2)$ for any central extension $1 \to A \to E \xrightarrow{\pi} G \to 1$):

1. **Explicit coboundary trivialization of the classifying 2-cocycle under inflation**:
   Given any central extension $1 \to A \xrightarrow{\iota} E \xrightarrow{\pi} G \to 1$ and any
   set-theoretic section $s : G \to E$ ($\pi \circ s = \mathrm{id}_G$), the factor set
   $\omega : G \times G \to A$ defined by $s(g) s(h) = \iota(\omega(g, h)) s(gh)$ is a
   $2$-cocycle, and its inflation $\pi^* \omega(x, y) = \omega(\pi(x), \pi(y))$ becomes an
   explicit $2$-coboundary $\delta \beta$ on $E$, where $\beta : E \to A$ is defined by
   $x = \iota(\beta(x)) s(\pi(x))$.
2. **Concrete nontrivial 2-cocycle trivialized by inflation**:
   For $1 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \xrightarrow{\pi} \mathbb{Z}/2\mathbb{Z} \to 1$
   (the maximal-torus 2-torsion restriction of $\mathrm{Spin}(2) \to \mathrm{SO}(2)$), the
   classifying $2$-cocycle $\omega(x, y) = [x = 1 \wedge y = 1] \in Z^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$
   is not a coboundary on $\mathbb{Z}/2\mathbb{Z}$, yet $\pi^* \omega$ is an explicit coboundary on
   $\mathbb{Z}/4\mathbb{Z}$.
3. **Wu's formula and Quillen's ideal on $H^*(B\mathrm{SO}, \mathbb{Z}_2) = \mathbb{F}_2[w_2, w_3, \dots]$**:
   - Under Wu's formula $\mathrm{Sq}^i(w_j) = \sum_{t=0}^i \binom{j - i + t - 1}{t} w_{i-t} w_{j+t}$,
     we have $\mathrm{Sq}^1(w_2) = w_3$, $\mathrm{Sq}^2(w_3) = w_2 w_3 + w_5$, and
     $\mathrm{Sq}^4(w_5) = w_4 w_5 + w_3 w_6 + w_2 w_7 + w_9$.
   - Hence any ring homomorphism $\varphi : \mathbb{F}_2[w_2, w_3, \dots] \to S$ killing $w_2$ and
     compatible with the Steenrod squares kills $w_2, w_3, w_5, w_9$.
   - **Not all $w_j$ vanish on $\mathrm{Spin}(N)$**: In Quillen's kernel ideal
     $I_{\mathrm{Spin}} = (w_{2^m + 1})_{m \ge 0} = (w_2, w_3, w_5, w_9, \dots)$, every class
     $w_j$ with $j \ge 2$ and $j \ne 2^m + 1$ (in particular $w_4, w_6, w_7, w_8$) satisfies
     $w_j \notin I_{\mathrm{Spin}}$, so its image in $\mathbb{F}_2[w_2, w_3, \dots] / I_{\mathrm{Spin}}$
     is nonzero.
-/

/-- A multiplicative 2-cocycle `ω : G → G → A` with trivial `G`-action on an abelian group `A`. -/
def IsTwoCocycle {G A : Type*} [Group G] [CommGroup A] (ω : G → G → A) : Prop :=
  ∀ x y z : G, ω y z * ω x (y * z) = ω (x * y) z * ω x y

/-- The 2-coboundary `(δ β)(x, y) = β(x * y) * β(x)⁻¹ * β(y)⁻¹` of a 1-cochain `β : G → A`. -/
def twoCoboundary {G A : Type*} [Group G] [CommGroup A] (β : G → A) (x y : G) : A :=
  β (x * y) * (β x)⁻¹ * (β y)⁻¹

/-- The nontrivial classifying 2-cocycle of `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`. -/
def zmod2Cocycle (x y : ZMod 2) : ZMod 2 :=
  if x = 1 ∧ y = 1 then 1 else 0

/-- The Stiefel–Whitney generator `w_j` in `H*(BSO, ℤ₂) ≅ 𝔽₂[w₂, w₃, ...]`:
`w₀ = 1`, `w₁ = 0`, and `w_j = X j` for `j ≥ 2`. -/
noncomputable def swClass : ℕ → MvPolynomial ℕ (ZMod 2)
  | 0 => 1
  | 1 => 0
  | j + 2 => MvPolynomial.X (j + 2)

/-- Wu's formula for the Steenrod square `Sq^i(w_j)` in `H*(BSO, ℤ₂)`. -/
noncomputable def wuSq (i j : ℕ) : MvPolynomial ℕ (ZMod 2) :=
  ∑ t ∈ Finset.range (i + 1),
    ((Nat.choose (j - i + t - 1) t : ℕ) : ZMod 2) • (swClass (i - t) * swClass (j + t))

/-- Quillen's ideal `I_Spin = (w_{2^m + 1} | m ≥ 0) = (w₂, w₃, w₅, w₉, ...)` in `H*(BSO, ℤ₂)`. -/
noncomputable def quillenSpinIdeal : Ideal (MvPolynomial ℕ (ZMod 2)) :=
  Ideal.span {p : MvPolynomial ℕ (ZMod 2) | ∃ m : ℕ, p = swClass (2 ^ m + 1)}

/-- Main theorem for `mo-312422`:
1. For any central extension `1 → A → E → G → 1` with section `s : G → E`, the factor set `ω` is a
   2-cocycle and its inflation `fun x y => ω (π x) (π y)` is an explicit 2-coboundary `twoCoboundary β`
   on `E`.
2. For `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`, `zmod2Cocycle` is a 2-cocycle that is not a coboundary on
   `ℤ/2ℤ`, yet its inflation along `ZMod 4 → ZMod 2` is a coboundary on `ℤ/4ℤ`.
3. Wu's formula gives `Sq¹(w₂) = w₃`, `Sq²(w₃) = w₂ w₃ + w₅`, `Sq⁴(w₅) = w₄ w₅ + w₃ w₆ + w₂ w₇ + w₉`;
   any ring homomorphism killing `w₂` and compatible with `wuSq` kills `w₂, w₃, w₅, w₉`.
4. Every `w_j` with `j ≥ 2` and `∀ m, j ≠ 2^m + 1` (in particular `w₄, w₆, w₇, w₈`) does not lie
   in `quillenSpinIdeal`, hence remains nonzero in `MvPolynomial ℕ (ZMod 2) ⧸ quillenSpinIdeal`. -/
theorem main :
    (∀ {A E G : Type} [CommGroup A] [Group E] [Group G]
      (ι : A →* E) (π : E →* G) (s : G → E),
      Function.Injective ι →
      (∀ a : A, ∀ e : E, ι a * e = e * ι a) →
      (∀ e : E, π e = 1 ↔ ∃ a : A, ι a = e) →
      (∀ g : G, π (s g) = g) →
      ∃ (ω : G → G → A) (β : E → A),
        (∀ g h : G, s g * s h = ι (ω g h) * s (g * h)) ∧
        IsTwoCocycle ω ∧
        (∀ x : E, x = ι (β x) * s (π x)) ∧
        (∀ x y : E, ω (π x) (π y) = twoCoboundary β x y)) ∧
    ((∀ x y z : ZMod 2,
        zmod2Cocycle y z + zmod2Cocycle x (y + z) = zmod2Cocycle (x + y) z + zmod2Cocycle x y) ∧
      (¬ ∃ β : ZMod 2 → ZMod 2, ∀ x y : ZMod 2, zmod2Cocycle x y = β (x + y) - β x - β y) ∧
      (∃ β : ZMod 4 → ZMod 2,
        let π := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
        ∀ x y : ZMod 4, zmod2Cocycle (π x) (π y) = β (x + y) - β x - β y)) ∧
    ((wuSq 1 2 = swClass 3 ∧
      wuSq 2 3 = swClass 2 * swClass 3 + swClass 5 ∧
      wuSq 4 5 = swClass 4 * swClass 5 + swClass 3 * swClass 6 + swClass 2 * swClass 7 + swClass 9) ∧
      (∀ {S : Type} [CommRing S] (φ : MvPolynomial ℕ (ZMod 2) →+* S),
        φ (swClass 2) = 0 →
        (∀ i j : ℕ, φ (swClass j) = 0 → φ (wuSq i j) = 0) →
        φ (swClass 2) = 0 ∧ φ (swClass 3) = 0 ∧ φ (swClass 5) = 0 ∧ φ (swClass 9) = 0)) ∧
    ((∀ j : ℕ, 2 ≤ j → (∀ m : ℕ, j ≠ 2 ^ m + 1) →
        Ideal.Quotient.mk quillenSpinIdeal (swClass j) ≠ 0) ∧
      Ideal.Quotient.mk quillenSpinIdeal (swClass 4) ≠ 0 ∧
      Ideal.Quotient.mk quillenSpinIdeal (swClass 6) ≠ 0 ∧
      Ideal.Quotient.mk quillenSpinIdeal (swClass 7) ≠ 0 ∧
      Ideal.Quotient.mk quillenSpinIdeal (swClass 8) ≠ 0) := by
  sorry

end OMA.S_mo_312422
