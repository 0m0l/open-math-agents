/-
Cycle maps as edge maps: the exponential exact sequence and Lefschetz (1,1) quotient

Source: https://mathoverflow.net/questions/294856
For a smooth projective complex variety X, the exponential exact sequence
  0 -> Z(1) -> O_X -> O_X^x -> 1
defines the first Chern class / cycle map c_1 : Pic(X) = H^1(X, O_X^x) -> H^2(X, Z(1))
as a connecting edge map in the long exact sequence in cohomology. The question
asks about defining higher cycle maps CH^n(X) -> H^{2n}(X, Z(n)) as edge maps.

We formalize the exact cohomological edge-map mechanism of the exponential
sequence (and any short exact sequence of abelian-group complexes):
1. Exponential sequence first-Chern-class structure:
   Given an exact sequence of abelian groups
     H1O ->[exp] Pic ->[c1] H2Z ->[iota] H2O
   (i.e. exp.range = c1.ker and c1.range = iota.ker):
   - Pic^0 := c1.ker = exp.range (connected component of identity);
   - NS := c1.range = iota.ker (Neron-Severi group = Hodge (1,1)-classes!);
   - First Isomorphism Theorem: (Pic / Pic^0) ≃+ NS (and Pic / exp.range ≃+ iota.ker!);
   - Vanishing criteria:
     * H1O = 0 (regular variety, e.g. P^n, Fano, CY3) => c1 is injective;
     * H2O = 0 (p_g = 0, e.g. curves, rational surfaces) => c1 is surjective;
     * H1O = 0 and H2O = 0 => c1 is an AddEquiv Pic ≃+ H2Z!
2. General connecting-homomorphism edge-map theorem:
   For ANY exact sequence A ->[f] B ->[delta] C ->[g] D of abelian groups:
   - delta induces an additive isomorphism (B / f.range) ≃+ g.ker;
   - the composition g.comp delta = 0 and delta.comp f = 0;
   - delta = 0 iff f is surjective iff g is injective!
3. Hodge-weight obstruction for higher cycle maps (comparing n = 1 vs n >= 2):
   In a pure Hodge structure of weight 2n, the Hodge decomposition splits as
   H^{2n} = bigoplus_{p+q=2n} H^{p,q}. For n = 1, the quotient H^2 / H^{1,1}
   equals H^{2,0} oplus H^{0,2}, and since H^{0,2} = H^2(O_X) determines
   H^{2,0} = conj(H^{0,2}) by complex conjugation, an integral class alpha in
   H^2(X, Z) lies in H^{1,1} IFF its single projection to H^{0,2} = H^2(O_X)
   vanishes! For n >= 2, H^{2n} / H^{n,n} contains additional components
   H^{n-2, n+2}, ..., H^{0, 2n} (for n = 2, h^{0,4} alone misses h^{1,3}!),
   so the single projection to H^{0, 2n} = H^{2n}(O_X) is strictly weaker than
   lying in H^{n,n} (witnessed explicitly by a nonzero class in H^{1,3}!).

Not formalized: Deligne-Beilinson cohomology and higher K-theory sheaf
exponential sequences for CH^n(X) (n >= 2).

Conventions: abelian groups live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_294856

theorem main : (∀ (H1O Pic H2Z H2O : Type) [AddCommGroup H1O] [AddCommGroup Pic] [AddCommGroup H2Z] [AddCommGroup H2O] (exp : H1O →+ Pic) (c1 : Pic →+ H2Z) (iota : H2Z →+ H2O), exp.range = c1.ker → c1.range = iota.ker → (∀ x : H1O, c1 (exp x) = 0) ∧ (∀ y : Pic, iota (c1 y) = 0) ∧ Nonempty ((Pic ⧸ c1.ker) ≃+ iota.ker) ∧ Nonempty ((Pic ⧸ exp.range) ≃+ c1.range) ∧ (Subsingleton H1O → Function.Injective c1) ∧ (Subsingleton H2O → Function.Surjective c1) ∧ (Subsingleton H1O → Subsingleton H2O → Nonempty (Pic ≃+ H2Z))) ∧ (∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (δ : B →+ C) (g : C →+ D), f.range = δ.ker → δ.range = g.ker → (δ = 0 ↔ Function.Surjective f) ∧ (δ = 0 ↔ Function.Injective g)) ∧ (∀ (b2 h20 h11 h02 : ℤ), h20 + h11 + h02 = b2 → h20 = h02 → (h20 = 0 ∧ h02 = 0 ↔ h02 = 0) ∧ (h02 = 0 → h11 = b2)) ∧ (∃ (h40 h31 h22 h13 h04 : ℤ), h04 = 0 ∧ h40 = h04 ∧ h31 = h13 ∧ h13 ≠ 0 ∧ ¬ (h40 = 0 ∧ h31 = 0 ∧ h13 = 0 ∧ h04 = 0)) ∧ (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p + q = 2 * n ∧ p ≠ n ∧ q ≠ n ∧ 0 < p ∧ 0 < q) := by sorry

end OMA.S_mo_294856
