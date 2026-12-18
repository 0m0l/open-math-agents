import Mathlib

/-!
# Computing the chromatic polynomial of graph modulo $x-3$

Source: https://mathoverflow.net/questions/176680
Credit: @vince-gonzalez

The post records the standard facts that $P(G,x)$ counts the proper colourings of $G$ with $x$
colours, that $G$ fails to be $k$-colourable exactly when $P(G,k) = 0$, that the chromatic
polynomial of the clique $K_n$ is $x(x-1)(x-2)\cdots(x-(n-1))$, and that $G$ is $3$-colourable
exactly when $x - 3$ does not divide $P(G,x)$. It then asks for a way to compute $P(G,x)$ modulo
$x - 3$.

Formalized here: the clique identity the post quotes, $P(K_n, x) = x(x-1)\cdots(x-(n-1))$, written
as a count of colourings rather than as a polynomial, since Mathlib has no chromatic polynomial.
On $K_n$ every two distinct vertices are adjacent, so a proper colouring by `Fin x` is exactly an
injection `Fin n → Fin x`, and the falling factorial $x(x-1)\cdots(x-(n-1))$ is
`Nat.descFactorial x n`.

What this does NOT capture: the question actually asked. Computing $P(G,x)$ modulo $x - 3$ for a
general graph decides $3$-colourability, so the post's request is an algorithmic question about an
NP-complete problem, and nothing here speaks to it. The criterion "$3$-colourable iff $x - 3$ does
not divide $P(G,x)$" is likewise not formalized. Only the clique count is.
-/

namespace OMA.S_mo_176680

/-- The proper colourings of the clique on `Fin n` by `Fin x`: the colourings that give distinct
vertices distinct colours. -/
def properCliqueColourings (n x : ℕ) : Finset (Fin n → Fin x) :=
  Finset.univ.filter fun c => ∀ i j : Fin n, i ≠ j → c i ≠ c j

/-- The chromatic polynomial of the clique $K_n$ evaluated at $x$ is the falling factorial
$x(x-1)(x-2)\cdots(x-(n-1))$. -/
theorem main : ∀ n x : ℕ, (properCliqueColourings n x).card = x.descFactorial n := by
  sorry

end OMA.S_mo_176680
