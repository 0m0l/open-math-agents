import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Splits the interior H2.R1.H2 regime (2 <= K <= a1 + a2 - 2 and exists y in c, 3 <= y)
-- into three disjoint structural sub-regimes matching the three proof engines:
-- - H1: K = 2 (two white vertices of degree >= 2; ThetaOpp(2) + ThetaSame(2) + Fig8(1,0)).
-- - H2: K >= 3 with c = {3, 2, ..., 2} (unique black cubic vertex, no black leaves).
-- - H3: K >= 3 general (at least one extra black excess or black leaf; ThetaOpp(K) + 2/3-bin packers).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Interior branch 4A: K = 2 white vertices of degree >= 2 with a black vertex of degree >= 3. -/
def H1 : Prop :=
  ∀ (d a1 a2 a3 : ℕ), 8 ≤ d → 2 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 + a2 + a3 = d →
  ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a = {a1, a2, a3} → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → 3 ≤ c.card → b.card + c.card = d - 1 →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    (b.filter (2 ≤ ·)).card = 2 →
    (∃ y ∈ c, 3 ≤ y) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Interior branch 4B: 3 <= K <= a1 + a2 - 2 with c = {3, 2, ..., 2} (no black leaves, unique degree-3 black vertex). -/
def H2 : Prop :=
  ∀ (d a1 a2 a3 : ℕ), 8 ≤ d → 2 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 + a2 + a3 = d →
  ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a = {a1, a2, a3} → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → 3 ≤ c.card → b.card + c.card = d - 1 →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    3 ≤ (b.filter (2 ≤ ·)).card →
    (b.filter (2 ≤ ·)).card ≤ a1 + a2 - 2 →
    c.count 1 = 0 → c.count 3 = 1 → (∀ y ∈ c, y ≤ 3) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Interior branch 4C: 3 <= K <= a1 + a2 - 2 with a black vertex of degree >= 3 and c != {3, 2, ..., 2}. -/
def H3 : Prop :=
  ∀ (d a1 a2 a3 : ℕ), 8 ≤ d → 2 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 + a2 + a3 = d →
  ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a = {a1, a2, a3} → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → 3 ≤ c.card → b.card + c.card = d - 1 →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    3 ≤ (b.filter (2 ≤ ·)).card →
    (b.filter (2 ≤ ·)).card ≤ a1 + a2 - 2 →
    (∃ y ∈ c, 3 ≤ y) →
    ¬ (c.count 1 = 0 ∧ c.count 3 = 1 ∧ ∀ y ∈ c, y ≤ 3) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b c ha hb hc ha_eq h1bc hb3 hc3 hsum hk hK2 hKle hC1
  by_cases hK_eq2 : (b.filter (2 ≤ ·)).card = 2
  · exact h1 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b c ha hb hc ha_eq h1bc hb3 hc3 hsum hk hK_eq2 hC1
  · have hK3 : 3 ≤ (b.filter (2 ≤ ·)).card := by omega
    by_cases h4b : c.count 1 = 0 ∧ c.count 3 = 1 ∧ ∀ y ∈ c, y ≤ 3
    · exact h2 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b c ha hb hc ha_eq h1bc hb3 hc3 hsum hk hK3 hKle
        h4b.1 h4b.2.1 h4b.2.2
    · exact h3 d a1 a2 a3 hd8 ha1 h12 h23 hasum a b c ha hb hc ha_eq h1bc hb3 hc3 hsum hk hK3 hKle
        hC1 h4b

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
