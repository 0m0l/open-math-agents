import Mathlib.Init

/-!
# Formalization of MathOverflow 481769
## Pohlig-Hellman and Cheon's Auxiliary-Input DLP in p-1 and p+1 Subgroups

Given a cyclic group $G = \langle g \rangle$ of order $N$ and a target $h = g^x$,
1. **Pohlig–Hellman CRT Reduction**: If $N = m_1 m_2$ with $\gcd(m_1, m_2) = 1$,
   then $x \bmod N$ is uniquely determined by $h^{m_2} = (g^{m_2})^{x \bmod m_1}$
   and $h^{m_1} = (g^{m_1})^{x \bmod m_2}$ via the Chinese Remainder Theorem.
2. **Cheon's Auxiliary-Input Projection ($p-1$ and $p+1$ variants)**:
   If $H = \langle \zeta \rangle$ is a cyclic group of order $N = d \cdot m$
   (e.g., $H = \mathbb{F}_p^\times$ of order $p - 1$, or the norm-$1$ torus
   $T_2(\mathbb{F}_p) \subset \mathbb{F}_{p^2}^\times$ of order $p + 1$) and
   $\alpha = \zeta^k \in H$, then a **single** auxiliary input $g^{\alpha^d}$
   projects $k$ to $k \bmod m$ via $(g^{\alpha^d}) = g^{(\zeta^d)^k}$ inside the
   order-$m$ subgroup $\langle \zeta^d \rangle$. Once $k \bmod m$ is recovered,
   only $d$ candidates $k_0 + m \cdot j$ ($0 \le j < d$) remain for $k \bmod N$,
   reducing the search from $N$ to $m + d$ (or $\sqrt{m} + \sqrt{d}$ with BSGS).
3. **Norm-1 Torus Projection for $p + 1$**:
   In a cyclic group $\mathbb{F}_{p^2}^\times$ of order $p^2 - 1 = (p - 1)(p + 1)$,
   the map $\alpha \mapsto u = \alpha^{p-1}$ lands in the order-$(p+1)$ subgroup,
   so $u^d = \alpha^{d(p-1)}$ has order dividing $(p+1)/d$ whenever $d \mid (p+1)$.
-/

namespace OMA.S_mo_481769

/-! ### Section 1: Group Structure & Exact Exponentiation -/

structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

def gpow (G : GroupData) (a : G.carrier) : Nat → G.carrier
  | 0 => G.one
  | n + 1 => G.mul (gpow G a n) a

def HasExactOrder (G : GroupData) (g : G.carrier) (N : Nat) : Prop :=
  N > 0 ∧
  gpow G g N = G.one ∧
  (∀ i j : Nat, i < N → j < N → gpow G g i = gpow G g j → i = j)

/-! ### Section 2: Chinese Remainder & Pohlig-Hellman Reduction -/

def Coprime (a b : Nat) : Prop :=
  ∃ u v : Int, (a : Int) * u + (b : Int) * v = 1

/-! ### Section 3: Main Theorem -/

/-- **Main Theorem (MathOverflow 481769 — Pohlig-Hellman & Cheon $p\pm 1$ Reduction)**:
1. **Chinese Remainder Uniqueness & Existence**: For coprime `m1, m2 > 0`,
   any residue pair `(r1, r2)` has a unique `x < m1 * m2` with
   `x % m1 = r1 % m1` and `x % m2 = r2 % m2`.
2. **Pohlig–Hellman Reduction**: If `g` has exact order `m1 * m2` with `m1, m2`
   coprime and `h = g^x` (`x < m1 * m2`), then `x` is uniquely determined by
   `gpow G h m2` and `gpow G h m1` via `x1 < m1`, `x2 < m2` satisfying
   `gpow G (gpow G g m2) x1 = gpow G h m2` and `gpow G (gpow G g m1) x2 = gpow G h m1`.
3. **Cheon Subgroup Projection**: If `ζ` in `H` has exact order `N = d * m`
   (`d > 0, m > 0`), then for any `k : Nat`, `(ζ^k)^d = (ζ^d)^k`, `((ζ^k)^d)^m = 1`,
   and `(ζ^d)^k1 = (ζ^d)^k2 → k1 % m = k2 % m`. Thus a single auxiliary input
   `gpow G g (k_pow_d)` determines `k % m`, leaving at most `d` candidates
   `k0 + j * m` (`j < d`) for `k % (d * m)`.
4. **Norm-1 Torus ($p+1$) Projection**: If `α` lies in a group of order
   `(p - 1) * (p + 1)` with `p + 1 = d * m`, then `u = α^(p - 1)` satisfies
   `u^(p + 1) = 1` and `(u^d)^m = 1`. -/
theorem main :
    (∀ (m1 m2 r1 r2 : Nat), m1 > 0 → m2 > 0 → Coprime m1 m2 →
      (∃ x : Nat, x < m1 * m2 ∧ x % m1 = r1 % m1 ∧ x % m2 = r2 % m2) ∧
      (∀ x y : Nat, x < m1 * m2 → y < m1 * m2 → x % m1 = y % m1 → x % m2 = y % m2 → x = y)) ∧
    (∀ (G : GroupData) (g h : G.carrier) (m1 m2 x0 : Nat),
      m1 > 0 → m2 > 0 → Coprime m1 m2 →
      HasExactOrder G g (m1 * m2) →
      x0 < m1 * m2 → h = gpow G g x0 →
      (gpow G (gpow G g m2) (x0 % m1) = gpow G h m2 ∧
       gpow G (gpow G g m1) (x0 % m2) = gpow G h m1) ∧
      (∀ y : Nat, y < m1 * m2 →
        gpow G (gpow G g m2) (y % m1) = gpow G h m2 →
        gpow G (gpow G g m1) (y % m2) = gpow G h m1 →
        y = x0)) ∧
    (∀ (H : GroupData) (ζ : H.carrier) (d m : Nat),
      d > 0 → m > 0 → HasExactOrder H ζ (d * m) →
      (∀ k : Nat,
        gpow H (gpow H ζ k) d = gpow H (gpow H ζ d) k ∧
        gpow H (gpow H (gpow H ζ k) d) m = H.one) ∧
      (∀ k1 k2 : Nat,
        gpow H (gpow H ζ d) k1 = gpow H (gpow H ζ d) k2 → k1 % m = k2 % m) ∧
      (∀ k : Nat, ∃ j : Nat, j < d ∧ k % (d * m) = k % m + j * m)) ∧
    (∀ (F : GroupData) (α : F.carrier) (p d m : Nat),
      p > 1 → p + 1 = d * m →
      gpow F α ((p - 1) * (p + 1)) = F.one →
      gpow F (gpow F α (p - 1)) (p + 1) = F.one ∧
      gpow F (gpow F (gpow F α (p - 1)) d) m = F.one) := by
  sorry

end OMA.S_mo_481769
