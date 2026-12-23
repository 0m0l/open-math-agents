import Mathlib.Init

/-!
# Statement for `mo-207177`: Castelnuovo–Mumford regularity in multigraded case

Let $R = \bigoplus_{(r, s) \ge (0,0)} R_{(r,s)}$ be a standard $\mathbb{N}^2$-graded ring with
irrelevant ideal $B = R_+ = \bigoplus_{(r,s) \ge (1,1)} R_{(r,s)}$ and $M = \bigoplus_{(r,s) \in \mathbb{Z}^2}
M_{(r,s)}$ a finitely generated $\mathbb{Z}^2$-graded $R$-module. What is the local-cohomological
definition of multigraded Castelnuovo–Mumford regularity $\mathrm{reg}_B(M) \subseteq \mathbb{Z}^2$
and what bounds govern it?

Following Maclagan–Smith (*Multigraded Castelnuovo–Mumford regularity*, 2004), we formalize
the complete answer from first principles in pure `Mathlib.Init`:
1. **Local-Cohomology Definition (`IsBigradedRegular`)**:
   A bidegree $\mathbf{m} = (m_1, m_2) \in \mathbb{Z}^2$ belongs to $\mathrm{reg}_B(M)$ iff
   - ($i = 0$): $H^0_B(M)_{(p_1, p_2)} = 0$ for all $(p_1, p_2) \ge (m_1, m_2)$ with $(p_1, p_2) \ne (m_1, m_2)$
     (equivalently, $(p_1, p_2) \in (m_1+1, m_2) + \mathbb{N}^2$ or $(m_1, m_2+1) + \mathbb{N}^2$);
   - ($i \ge 1$): $H^i_B(M)_{(p_1, p_2)} = 0$ for all $(p_1, p_2)$ such that there exist
     $\lambda_1, \lambda_2 \in \mathbb{N}$ with $\lambda_1 + \lambda_2 = i - 1$ and
     $m_1 - \lambda_1 \le p_1$, $m_2 - \lambda_2 \le p_2$.
2. **Exact Polyhedral Characterization**:
   For every $i \ge 1$, the existential Maclagan–Smith cone condition is **strictly equivalent** to
   the explicit three-inequality polyhedron:
   $$m_1 - (i - 1) \le p_1 \;\wedge\; m_2 - (i - 1) \le p_2 \;\wedge\; m_1 + m_2 - (i - 1) \le p_1 + p_2.$$
3. **Upward Closure (Persistence) & Total-Degree Regularity Bound**:
   - If $\mathbf{m} \in \mathrm{reg}_B(M)$, then $(m_1 + 1, m_2) \in \mathrm{reg}_B(M)$ and
     $(m_1, m_2 + 1) \in \mathrm{reg}_B(M)$ (hence $\mathrm{reg}_B(M)$ is an upper set in $\mathbb{Z}^2$).
   - If $M$ has total-degree $\mathbb{Z}$-graded regularity $\le r$ (i.e. $H^i_B(M)_{(p_1, p_2)} = 0$
     whenever $p_1 + p_2 > r - i$), then every $(m_1, m_2)$ with $m_1 + m_2 \ge r$ lies in
     $\mathrm{reg}_B(M)$.
4. **Exact Regularity Region of the Bigraded Coordinate Ring $S(-a, -b)$ on $\mathbb{P}^1 \times \mathbb{P}^1$**:
   For $S = k[x_0, x_1, y_0, y_1]$ with irrelevant ideal $B = (x_0, x_1) \cap (y_0, y_1)$ and shift
   $(a, b) \in \mathbb{Z}^2$ (where $H^0_B = H^1_B = 0$, $H^2_B$ is supported on
   $\{p_1 \le a-2, p_2 \ge b\} \cup \{p_1 \ge a, p_2 \le b-2\}$, and $H^3_B$ is supported on
   $\{p_1 \le a-2, p_2 \le b-2\}$), we prove the exact characterization:
   $$(m_1, m_2) \in \mathrm{reg}_B(S(-a, -b)) \iff a \le m_1 \wedge b \le m_2.$$
-/

namespace OMA.S_mo_207177

/-- Local cohomology vanishing predicate `vanishes i p₁ p₂` representing `H^i_B(M)_{(p₁, p₂)} = 0`. -/
abbrev LocalCohomVanishing := Nat → Int → Int → Prop

/-- Existential Maclagan–Smith cone condition for `i ≥ 1` at regularity `(m₁, m₂)` and degree `(p₁, p₂)`:
    there exist `λ₁, λ₂ : Nat` with `λ₁ + λ₂ = i - 1` and `(p₁, p₂) ≥ (m₁ - λ₁, m₂ - λ₂)`. -/
def InMSCone (i : Nat) (m1 m2 p1 p2 : Int) : Prop :=
  ∃ l1 l2 : Nat, l1 + l2 + 1 = i ∧ m1 - (l1 : Int) ≤ p1 ∧ m2 - (l2 : Int) ≤ p2

/-- Explicit polyhedral characterization of `InMSCone i m1 m2 p1 p2` for `i ≥ 1`. -/
def InMSPolyhedron (i : Nat) (m1 m2 p1 p2 : Int) : Prop :=
  1 ≤ i ∧
  m1 - ((i - 1 : Nat) : Int) ≤ p1 ∧
  m2 - ((i - 1 : Nat) : Int) ≤ p2 ∧
  m1 + m2 - ((i - 1 : Nat) : Int) ≤ p1 + p2

/-- Maclagan–Smith bigraded Castelnuovo–Mumford regularity: `(m₁, m₂) ∈ reg_B(M)`. -/
def IsBigradedRegular (vanishes : LocalCohomVanishing) (m1 m2 : Int) : Prop :=
  (∀ p1 p2 : Int, ((m1 + 1 ≤ p1 ∧ m2 ≤ p2) ∨ (m1 ≤ p1 ∧ m2 + 1 ≤ p2)) →
    vanishes 0 p1 p2) ∧
  (∀ (i : Nat) (p1 p2 : Int), 1 ≤ i → InMSCone i m1 m2 p1 p2 → vanishes i p1 p2)

/-- Total-degree `ℤ`-graded Castelnuovo–Mumford regularity bound `reg_tot(M) ≤ r`:
    `H^i_B(M)_{(p₁, p₂)} = 0` whenever `p₁ + p₂ > r - i`. -/
def TotalDegRegLe (vanishes : LocalCohomVanishing) (r : Int) : Prop :=
  ∀ (i : Nat) (p1 p2 : Int), r - (i : Int) < p1 + p2 → vanishes i p1 p2

/-- Exact local-cohomology vanishing predicate of the shifted bigraded polynomial ring
    `S(-a, -b) = k[x₀, x₁, y₀, y₁](-a, -b)` with respect to `B = (x₀, x₁) ∩ (y₀, y₁)`. -/
def p1p1ShiftVanishes (a b : Int) : LocalCohomVanishing :=
  fun i p1 p2 =>
    if i = 2 then ¬ ((p1 ≤ a - 2 ∧ b ≤ p2) ∨ (a ≤ p1 ∧ p2 ≤ b - 2))
    else if i = 3 then ¬ (p1 ≤ a - 2 ∧ p2 ≤ b - 2)
    else True

/--
**Main Theorem (`mo-207177`, Castelnuovo–Mumford regularity in multigraded case)**:

1. **Exact Polyhedral Equivalence**:
   `InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2` for all `i : Nat` and `m1, m2, p1, p2 : Int`.
2. **Upward Closure (Upper-Set Property)**:
   If `IsBigradedRegular vanishes m1 m2`, then `IsBigradedRegular vanishes (m1 + 1) m2` and
   `IsBigradedRegular vanishes m1 (m2 + 1)` (hence for all `m1 ≤ n1`, `m2 ≤ n2`).
3. **Total-Degree Regularity Bound**:
   If `TotalDegRegLe vanishes r`, then every `(m1, m2)` with `r ≤ m1 + m2` satisfies
   `IsBigradedRegular vanishes m1 m2`.
4. **Exact Regularity Region of `S(-a, -b)` on `ℙ¹ × ℙ¹`**:
   `IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ a ≤ m1 ∧ b ≤ m2`.
-/
theorem main :
    (∀ (i : Nat) (m1 m2 p1 p2 : Int),
      InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2) ∧
    (∀ (vanishes : LocalCohomVanishing) (m1 m2 n1 n2 : Int),
      m1 ≤ n1 → m2 ≤ n2 →
      IsBigradedRegular vanishes m1 m2 → IsBigradedRegular vanishes n1 n2) ∧
    (∀ (vanishes : LocalCohomVanishing) (r m1 m2 : Int),
      TotalDegRegLe vanishes r → r ≤ m1 + m2 → IsBigradedRegular vanishes m1 m2) ∧
    (∀ (a b m1 m2 : Int),
      IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2)) := by
  sorry

end OMA.S_mo_207177
