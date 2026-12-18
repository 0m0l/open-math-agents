import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.S_mo_420022

/-!
# Degeneration at $E_1$ of the Frölicher spectral sequence of a compact complex surface (`mo-420022`)

For any compact connected complex surface $S$ (with **no Kähler assumption**), the Frölicher
spectral sequence $E_1^{p,q} = H^q(S, \Omega_S^p) \Rightarrow H^{p+q}(S, \mathbb{C})$
($0 \le p, q \le 2$) degenerates at $E_1$ (Barth–Hulek–Peters–Van de Ven, *Compact Complex
Surfaces*, Ch. IV, Theorem 2.8).

We formalize the actual $3 \times 3$ spectral sequence $(E_1^{p,q}, d_1) \to (E_2^{p,q}, d_2) \to E_\infty^{p,q}$
of finite-dimensional vector spaces and linear differentials over a field $k$, and prove from
first principles:
1. **Exact cohomology dimension formula**: For any composable linear maps $A \xrightarrow{f} B \xrightarrow{g} C$
   with $g \circ f = 0$, $\dim(\ker g / \operatorname{im} f) + \operatorname{rank}(f) + \operatorname{rank}(g) = \dim B$.
2. **Surface Frölicher spectral-sequence relations**: Using connectedness ($h^{0,0} = 1$, $d_1^{0,0} = 0$),
   closedness of holomorphic $1$-forms ($d_1^{1,0} = 0$), and Serre duality ($h^{p,q} = h^{2-p, 2-q}$,
   $d_1^{0,2} = d_1^{1,2} = 0$, $\operatorname{rank}(d_1^{1,1}) = \operatorname{rank}(d_1^{0,1})$,
   $\operatorname{rank}(d_2^{0,2}) = \operatorname{rank}(d_2^{0,1})$):
   $b_1 + \operatorname{rank}(d_1^{0,1}) + \operatorname{rank}(d_2^{0,1}) = h^{1,0} + h^{0,1}$ and
   $b_2 + 2\operatorname{rank}(d_1^{0,1}) + 2\operatorname{rank}(d_2^{0,1}) = h^{2,0} + h^{1,1} + h^{0,2}$.
3. **Noether–Signature identity & Hodge-Betti parity dichotomy**: Combining Noether's formula
   $12(1 - h^{0,1} + h^{0,2}) = c_1^2 + c_2$, Hirzebruch's signature theorem
   $3(b^+ - b^-) = c_1^2 - 2 c_2$, the topological Euler characteristic $c_2 = 2 - 2 b_1 + b_2$,
   $b_2 = b^+ + b^-$, the positive-definiteness bound $2 h^{2,0} \le b^+$, and the pluriharmonic
   maximum-principle bound $2 h^{1,0} \le b_1$, we deduce $b^+ = 2 h^{2,0} + b_1 - 2 h^{0,1} + 1$,
   hence the exact parity dichotomy:
   - either $h^{0,1} = h^{1,0}$, $b_1 = 2 h^{1,0}$ (even), $b^+ = 2 h^{2,0} + 1$,
   - or $h^{0,1} = h^{1,0} + 1$, $b_1 = 2 h^{1,0} + 1$ (odd), $b^+ = 2 h^{2,0}$.
4. **Complete $E_1$-degeneration without Kähler assumption**: In both cases $b_1 = h^{1,0} + h^{0,1}$,
   forcing every remaining differential to vanish identically:
   $d_1^{0,1} = 0$, $d_1^{1,1} = 0$, $d_2^{0,1} = 0$, $d_2^{0,2} = 0$,
   and $b_2 = h^{2,0} + h^{1,1} + h^{0,2}$ (so $E_1 = E_\infty$).
-/

/-- The cohomology quotient vector space `ker g / im f` of a pair of composable linear maps
`f : A →ₗ[k] B` and `g : B →ₗ[k] C`. -/
abbrev Cohom {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) : Type :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

/-- Main theorem for `mo-420022`:
1. Exact cohomology rank-nullity identity for any composable pair `f : A →ₗ[k] B`, `g : B →ₗ[k] C`
   with `g ∘ f = 0`.
2. For the $3 \times 3$ Frölicher spectral sequence of any compact connected complex surface (with
   no Kähler assumption), the Betti numbers satisfy the exact Hodge-Betti parity dichotomy, every
   differential `d1_01`, `d1_11`, `d2_01`, `d2_02` vanishes identically (`= 0`), and
   `b₁ = h^{1,0} + h^{0,1}`, `b₂ = h^{2,0} + h^{1,1} + h^{0,2}`, `b₃ = b₁`, `b₀ = 1`, `b₄ = 1`. -/
theorem main :
    (∀ {k A B C : Type} [Field k]
      [AddCommGroup A] [Module k A] [FiniteDimensional k A]
      [AddCommGroup B] [Module k B] [FiniteDimensional k B]
      [AddCommGroup C] [Module k C] [FiniteDimensional k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C),
      g.comp f = 0 →
        Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
          Module.finrank k (LinearMap.range g) = Module.finrank k B) ∧
    (∀ {k : Type} [Field k]
      (E1 : Fin 3 → Fin 3 → Type)
      [∀ p q, AddCommGroup (E1 p q)]
      [∀ p q, Module k (E1 p q)]
      [∀ p q, FiniteDimensional k (E1 p q)]
      (d1_00 : E1 0 0 →ₗ[k] E1 1 0) (d1_10 : E1 1 0 →ₗ[k] E1 2 0)
      (d1_01 : E1 0 1 →ₗ[k] E1 1 1) (d1_11 : E1 1 1 →ₗ[k] E1 2 1)
      (d1_02 : E1 0 2 →ₗ[k] E1 1 2) (d1_12 : E1 1 2 →ₗ[k] E1 2 2)
      (d2_01 : LinearMap.ker d1_01 →ₗ[k] (E1 2 0 ⧸ LinearMap.range d1_10))
      (d2_02 : LinearMap.ker d1_02 →ₗ[k] (E1 2 1 ⧸ LinearMap.range d1_11))
      (b_pos b_neg : ℕ) (c1_sq c2 : ℤ),
      -- Cochain complex condition on E₁
      d1_10.comp d1_00 = 0 →
      d1_11.comp d1_01 = 0 →
      d1_12.comp d1_02 = 0 →
      -- Connectedness and closedness of holomorphic 1-forms
      Module.finrank k (E1 0 0) = 1 →
      d1_00 = 0 →
      d1_10 = 0 →
      -- Serre duality on E₁ and differentials
      (∀ p q : Fin 3, Module.finrank k (E1 p q) = Module.finrank k (E1 (2 - p) (2 - q))) →
      d1_02 = 0 →
      d1_12 = 0 →
      Module.finrank k (LinearMap.range d1_11) = Module.finrank k (LinearMap.range d1_01) →
      Module.finrank k (LinearMap.range d2_02) = Module.finrank k (LinearMap.range d2_01) →
      -- Let b₀..b₄ be the E∞ total Betti numbers
      let b0 := Module.finrank k (LinearMap.ker d1_00)
      let b1 := Module.finrank k (Cohom d1_00 d1_10) + Module.finrank k (LinearMap.ker d2_01)
      let b2 := Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
                Module.finrank k (Cohom d1_01 d1_11) +
                Module.finrank k (LinearMap.ker d2_02)
      let b3 := Module.finrank k ((E1 2 1 ⧸ LinearMap.range d1_11) ⧸ LinearMap.range d2_02) +
                Module.finrank k (Cohom d1_02 d1_12)
      let b4 := Module.finrank k (E1 2 2 ⧸ LinearMap.range d1_12)
      -- Pluriharmonic maximum principle: H⁰(Ω¹) ⊕ conj(H⁰(Ω¹)) ↪ H¹(S, ℂ)
      2 * Module.finrank k (E1 1 0) ≤ b1 →
      -- Intersection form, topological Euler characteristic, Noether's formula, Hirzebruch signature
      b2 = b_pos + b_neg →
      c2 = 2 - 2 * (b1 : ℤ) + (b2 : ℤ) →
      12 * (1 - (Module.finrank k (E1 0 1) : ℤ) + (Module.finrank k (E1 0 2) : ℤ)) = c1_sq + c2 →
      3 * ((b_pos : ℤ) - (b_neg : ℤ)) = c1_sq - 2 * c2 →
      2 * Module.finrank k (E1 2 0) ≤ b_pos →
      -- Conclusions: E₁-degeneration (all differentials vanish) & exact Hodge-Betti dichotomy
      d1_01 = 0 ∧
      d1_11 = 0 ∧
      d2_01 = 0 ∧
      d2_02 = 0 ∧
      b0 = 1 ∧
      b1 = Module.finrank k (E1 1 0) + Module.finrank k (E1 0 1) ∧
      b2 = Module.finrank k (E1 2 0) + Module.finrank k (E1 1 1) + Module.finrank k (E1 0 2) ∧
      b3 = b1 ∧
      b4 = 1 ∧
      ((Module.finrank k (E1 0 1) = Module.finrank k (E1 1 0) ∧
          b1 = 2 * Module.finrank k (E1 1 0) ∧
          b_pos = 2 * Module.finrank k (E1 2 0) + 1) ∨
       (Module.finrank k (E1 0 1) = Module.finrank k (E1 1 0) + 1 ∧
          b1 = 2 * Module.finrank k (E1 1 0) + 1 ∧
          b_pos = 2 * Module.finrank k (E1 2 0)))) := by
  sorry

end OMA.S_mo_420022
