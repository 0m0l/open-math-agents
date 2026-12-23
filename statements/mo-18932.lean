import Mathlib

/-!
# The absolute ideal norm is multiplicative

Source: https://mathoverflow.net/questions/18932
Credit: @vince-gonzalez

The post quotes Scholz on the mean values of the ideal densities of extensions classified by the
Galois group of their normal closure, values given as roots of products of zeta values, and asks
what is behind them.

Formalized here is the property of the ideal norm that those zeta values come from: in a Dedekind
domain finite and free over `ℤ`, the absolute norm of a product of ideals is the product of their
norms. Counting ideals by norm is what an ideal density is, and multiplicativity is what turns that
count into an Euler product and so into the zeta values Scholz lists.

NOT captured: Galois groups and normal closures, discriminants, the densities themselves, their
mean values, the specific zeta expressions for quadratic and cubic extensions, and where Scholz's
numbers come from.
-/

namespace OMA.S_mo_18932

theorem main : ∀ (S : Type) [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S]
    [Module.Finite ℤ S] (I J : Ideal S),
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J := by
  sorry

end OMA.S_mo_18932
