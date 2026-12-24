import Mathlib.Data.Finsupp.SMul

/-!
# Formalization of `mo-490589`: Ringel--Hall Realization of the Quantum Function Algebra $\mathcal{O}_v^+(SL_2)$ and $\mathcal{O}_v(B^+)$

This file formalizes the mathematical answer to MathOverflow question `mo-490589`:
how Ringel's theorem for the Hall algebra $H_q(\mathrm{Vec})$ of $\mathbb{F}_q$-vector spaces
(Type $A_1$, realizing $U_v^+(\mathfrak{sl}_2)$ at $q = v^2$) extends to a direct
Hall-theoretic realization of the quantum Borel coordinate algebra $\mathcal{O}_v(B^+) = \mathcal{O}_v(SL_2)/(c)$
and its positive part $\mathcal{O}_v^+(SL_2)$ via Gaussian $q$-binomial comultiplication and
Green's nondegenerate Hopf pairing.

All objects are represented natively using Mathlib's `Finsupp` and `Field` with zero custom structures.
-/

namespace OMA.S_mo_490589

/-- The Gaussian $q$-integer $[n]_q = \sum_{i=0}^{n-1} q^i$. -/
def qInt {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range n, q ^ i

/-- The Gaussian $q$-factorial $[n]_q! = \prod_{i=1}^{n} [i]_q$. -/
def qFact {K : Type*} [Field K] (q : K) : ℕ → K
  | 0 => 1
  | n + 1 => qFact q n * qInt q (n + 1)

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$, defined by the Hall-number
Pascal recurrence counting $k$-dimensional subspaces of $\mathbb{F}_q^n$. -/
def qBinom {K : Type*} [Field K] (q : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- The Ringel--Hall multiplication on $H_q(\mathrm{Vec}) = \bigoplus_{n \ge 0} K \cdot u_n$,
with structure constants given by the Hall numbers $\binom{a+b}{a}_q$. -/
noncomputable def hallMul {K : Type*} [Field K] (q : K) (f g : ℕ →₀ K) : ℕ →₀ K :=
  f.sum fun a ca =>
    g.sum fun b cb =>
      Finsupp.single (a + b) (qBinom q (a + b) a * ca * cb)

/-- The multiplication on the extended Ringel--Hall / quantum Borel enveloping algebra
$U_v(\mathfrak{b}^+) = \bigoplus_{r \in \mathbb{Z},\, m \ge 0} K \cdot K^r E^m$,
determined by $K E = v^2 E K$. -/
noncomputable def ubMul {K : Type*} [Field K] (v : K) (x y : ℤ × ℕ →₀ K) : ℤ × ℕ →₀ K :=
  x.sum fun p₁ c₁ =>
    y.sum fun p₂ c₂ =>
      Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2)
        (v ^ (-(2 * p₂.1 * (p₁.2 : ℤ))) * c₁ * c₂)

/-- Green's Hall comultiplication on $U_v(\mathfrak{b}^+)$, determined on generators by
$\Delta(K) = K \otimes K$ and $\Delta(E) = K \otimes E + E \otimes 1$. -/
noncomputable def ubComul {K : Type*} [Field K] (v : K)
    (x : ℤ × ℕ →₀ K) : (ℤ × ℕ) × (ℤ × ℕ) →₀ K :=
  x.sum fun p c =>
    ∑ j ∈ Finset.range (p.2 + 1),
      Finsupp.single ((p.1 + (j : ℤ), p.2 - j), (p.1, j))
        (qBinom (v ^ 2) p.2 j * v ^ (-(2 * (j : ℤ) * ((p.2 - j : ℕ) : ℤ))) * c)

/-- The multiplication on the quantum Borel coordinate algebra
$\mathcal{O}_v(B^+) = \mathcal{O}_v(SL_2)/(c) = \bigoplus_{s \in \mathbb{Z},\, n \ge 0} K \cdot a^s b^n$,
determined by $a b = v b a$. -/
noncomputable def obMul {K : Type*} [Field K] (v : K) (f g : ℤ × ℕ →₀ K) : ℤ × ℕ →₀ K :=
  f.sum fun p₁ c₁ =>
    g.sum fun p₂ c₂ =>
      Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2)
        (v ^ (-((p₁.2 : ℤ) * p₂.1)) * c₁ * c₂)

/-- The tensor-square multiplication on $\mathcal{O}_v(B^+) \otimes_K \mathcal{O}_v(B^+)$. -/
noncomputable def obTensorMul {K : Type*} [Field K] (v : K)
    (F G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) : (ℤ × ℕ) × (ℤ × ℕ) →₀ K :=
  F.sum fun p c₁ =>
    G.sum fun q c₂ =>
      Finsupp.single ((p.1.1 + q.1.1, p.1.2 + q.1.2), (p.2.1 + q.2.1, p.2.2 + q.2.2))
        (v ^ (-((p.1.2 : ℤ) * q.1.1) - ((p.2.2 : ℤ) * q.2.1)) * c₁ * c₂)

/-- The quantum comultiplication on $\mathcal{O}_v(B^+)$, determined on generators by
$\Delta(a) = a \otimes a$ and $\Delta(b) = a \otimes b + b \otimes a^{-1}$, whose coefficients
on $b^n$ are directly the Hall numbers $\binom{n}{k}_{v^2}$. -/
noncomputable def obComul {K : Type*} [Field K] (v : K)
    (f : ℤ × ℕ →₀ K) : (ℤ × ℕ) × (ℤ × ℕ) →₀ K :=
  f.sum fun p c =>
    ∑ k ∈ Finset.range (p.2 + 1),
      Finsupp.single ((p.1 + (k : ℤ), p.2 - k), (p.1 - ((p.2 - k : ℕ) : ℤ), k))
        (qBinom (v ^ 2) p.2 k * v ^ (-((k : ℤ) * ((p.2 - k : ℕ) : ℤ))) * c)

/-- Green's Hopf pairing $\langle -, - \rangle : U_v(\mathfrak{b}^+) \times \mathcal{O}_v(B^+) \to K$,
determined on generators by $\langle K, a \rangle = v$, $\langle E, b \rangle = 1$,
and $\langle K, b \rangle = \langle E, a \rangle = 0$. -/
noncomputable def hopfPair {K : Type*} [Field K] (v : K)
    (x f : ℤ × ℕ →₀ K) : K :=
  x.sum fun p cx =>
    f.sum fun q cf =>
      if p.2 = q.2 then
        cx * cf *
          v ^ (p.1 * q.1 + p.1 * (q.2 : ℤ) + q.1 * (q.2 : ℤ) - ((q.2 * (q.2 - 1) / 2 : ℕ) : ℤ)) *
          qFact (v ^ 2) q.2
      else 0

/--
Main theorem for `mo-490589`: for any field $K$ and non-root-of-unity parameter $v \in K^\times$
(representing $v = \sqrt{q}$, so $q = v^2$):
1. **Ringel's Theorem for $H_{v^2}(\mathrm{Vec}) \cong U_v^+(\mathfrak{sl}_2)$**:
   the Gaussian $q$-binomial Hall identity holds, `hallMul (v ^ 2)` is an associative unital
   multiplication on `ℕ →₀ K`, and $x^n \mapsto [n]_{v^2}! \cdot u_n$ is a bijective $K$-algebra
   isomorphism from the polynomial algebra $K[X]$ onto $H_{v^2}(\mathrm{Vec})$.
2. **Direct Hall-Number Comultiplication on $\mathcal{O}_v(B^+)$ (explaining $v = \sqrt{q}$)**:
   both `ubMul v` and `obMul v` are associative and unital with quantum relations
   $K E = v^2 E K$ and $a b = v b a$, and `obComul v` is an algebra homomorphism into
   $\mathcal{O}_v(B^+) \otimes_K \mathcal{O}_v(B^+)$ whose coefficients on $b^n$ are directly
   the Hall numbers $\binom{n}{k}_{v^2}$.
3. **Exact Hopf Duality between $U_v(\mathfrak{b}^+)$ and $\mathcal{O}_v(B^+)$**:
   `hopfPair v` satisfies both bialgebra pairing axioms intertwining multiplication and
   comultiplication, and restricts on the positive part ($r = s = 0$) to the diagonal
   nonvanishing pairing $\langle E^m, b^n \rangle = \delta_{mn} v^{-\binom{n}{2}} [n]_{v^2}!$.
4. **Double Nondegeneracy**:
   `hopfPair v` is nondegenerate on both the left ($U_v(\mathfrak{b}^+)$) and the right
   ($\mathcal{O}_v(B^+)$).
-/
theorem main :
    ∀ {K : Type} [Field K] (v : K), v ≠ 0 → (∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) →
    ((∀ n k : ℕ, k ≤ n → qBinom (v ^ 2) n k * qFact (v ^ 2) k * qFact (v ^ 2) (n - k) = qFact (v ^ 2) n) ∧
     (∀ f g h : ℕ →₀ K, hallMul (v ^ 2) (hallMul (v ^ 2) f g) h = hallMul (v ^ 2) f (hallMul (v ^ 2) g h)) ∧
     (∀ f : ℕ →₀ K, hallMul (v ^ 2) (Finsupp.single 0 1) f = f ∧ hallMul (v ^ 2) f (Finsupp.single 0 1) = f) ∧
     (∃ Φ : (ℕ →₀ K) ≃ (ℕ →₀ K),
       (∀ n : ℕ, Φ (Finsupp.single n 1) = Finsupp.single n (qFact (v ^ 2) n)) ∧
       (∀ f g : ℕ →₀ K, Φ (f + g) = Φ f + Φ g) ∧
       (∀ (c : K) (f : ℕ →₀ K), Φ (c • f) = c • Φ f) ∧
       (∀ a b : ℕ, Φ (Finsupp.single (a + b) 1) =
         hallMul (v ^ 2) (Φ (Finsupp.single a 1)) (Φ (Finsupp.single b 1))))) ∧
    ((∀ x y z : ℤ × ℕ →₀ K, ubMul v (ubMul v x y) z = ubMul v x (ubMul v y z)) ∧
     (∀ x : ℤ × ℕ →₀ K, ubMul v (Finsupp.single (0, 0) 1) x = x ∧ ubMul v x (Finsupp.single (0, 0) 1) = x) ∧
     (ubMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
       (v ^ 2) • ubMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
     (∀ f g h : ℤ × ℕ →₀ K, obMul v (obMul v f g) h = obMul v f (obMul v g h)) ∧
     (∀ f : ℤ × ℕ →₀ K, obMul v (Finsupp.single (0, 0) 1) f = f ∧ obMul v f (Finsupp.single (0, 0) 1) = f) ∧
     (obMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
       v • obMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
     (∀ f g : ℤ × ℕ →₀ K, obComul v (obMul v f g) = obTensorMul v (obComul v f) (obComul v g))) ∧
    ((∀ x f g : ℤ × ℕ →₀ K,
       hopfPair v x (obMul v f g) =
         (ubComul v x).sum fun p c =>
           c * hopfPair v (Finsupp.single p.1 1) f * hopfPair v (Finsupp.single p.2 1) g) ∧
     (∀ x y f : ℤ × ℕ →₀ K,
       hopfPair v (ubMul v x y) f =
         (obComul v f).sum fun p c =>
           c * hopfPair v x (Finsupp.single p.1 1) * hopfPair v y (Finsupp.single p.2 1)) ∧
     (∀ m n : ℕ,
       hopfPair v (Finsupp.single (0, m) 1) (Finsupp.single (0, n) 1) =
         if m = n then v ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n else 0)) ∧
    ((∀ x : ℤ × ℕ →₀ K, (∀ f : ℤ × ℕ →₀ K, hopfPair v x f = 0) → x = 0) ∧
     (∀ f : ℤ × ℕ →₀ K, (∀ x : ℤ × ℕ →₀ K, hopfPair v x f = 0) → f = 0)) := by
  sorry

end OMA.S_mo_490589
