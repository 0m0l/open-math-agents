import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1
import Mathlib

/-!
# Zieve's Three-Branch-Point Conjecture: Riemann-Hurwitz Degree Bounds and Genus Dichotomy

Refines `aist-zieve-conjecture-three-branch-points.R1.H2` (`7 ≤ d`, `3 ≤ a.card ≤ b.card ≤ c.card`).
From `Branch d l` (`∀ n ∈ l, 0 < n`, `l.sum = d`, `∃ n ∈ l, 1 < n`) we unconditionally prove:
1. `l.card + 1 ≤ d` (strictly fewer than `d` cycles) and `2 ≤ l.lcm`.
2. The Riemann-Hurwitz defect identity simplifies to the exact relation
   `a.card + b.card + c.card + 2 * h = d + 2`, yielding the sharp degree lower bound
   `7 + 2 * h ≤ d` and the upper bound `c.card ≤ d - 4 - 2 * h`.
3. In particular, every positive-genus instance (`1 ≤ h`) automatically satisfies `9 ≤ d` and
   `a.card + b.card + c.card ≤ d`.

We split `R1.H2` along the genus dichotomy into `H1` (genus-0 spherical covers, `h = 0`) and
`H2` (higher-genus covers, `1 ≤ h`, with `9 ≤ d` and `7 + 2 * h ≤ d`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_card_le_sum (s : Multiset ℕ) :
    (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro h
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma branch_card_add_one_le {d : ℕ} {l : Multiset ℕ} (hl : Branch d l) :
    l.card + 1 ≤ d := by
  obtain ⟨hpos, hsum, ⟨m, hm_mem, hm_gt⟩, _⟩ := hl
  have hcons : l = m ::ₘ l.erase m := (Multiset.cons_erase hm_mem).symm
  have hsum_erase : (l.erase m).card ≤ (l.erase m).sum :=
    multiset_card_le_sum (l.erase m) fun x hx => hpos x (Multiset.mem_of_mem_erase hx)
  have hcard : l.card = (l.erase m).card + 1 := by
    conv_lhs => rw [hcons]
    simp
  have hsum' : d = m + (l.erase m).sum := by
    rw [← hsum]
    conv_lhs => rw [hcons]
    simp
  omega

private lemma branch_lcm_ge_two {d : ℕ} {l : Multiset ℕ} (hl : Branch d l) :
    2 ≤ l.lcm := by
  obtain ⟨hpos, _, ⟨m, hm_mem, hm_gt⟩, _⟩ := hl
  have hdvd : m ∣ l.lcm := Multiset.dvd_lcm hm_mem
  have hlcm_ne : l.lcm ≠ 0 := by
    intro h0
    have hzero_mem : (0 : ℕ) ∈ l := by
      rw [← Multiset.lcm_eq_zero_iff]
      exact h0
    exact (hpos 0 hzero_mem).ne' rfl
  have hlcm_pos : 0 < l.lcm := Nat.pos_of_ne_zero hlcm_ne
  have hm_le : m ≤ l.lcm := Nat.le_of_dvd hlcm_pos hdvd
  omega

private lemma riemann_hurwitz_simplified {d h : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha3 : 3 ≤ a.card) (hab : a.card ≤ b.card) (hbc : b.card ≤ c.card)
    (hrh : (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) :
    a.card + b.card + c.card + 2 * h = d + 2 ∧ 7 + 2 * h ≤ d ∧ c.card + 4 + 2 * h ≤ d := by
  have ha_le : a.card + 1 ≤ d := branch_card_add_one_le ha
  have hb_le : b.card + 1 ≤ d := branch_card_add_one_le hb
  have hc_le : c.card + 1 ≤ d := branch_card_add_one_le hc
  omega

/-- Genus-0 spherical covers (`h = 0`): `a.card + b.card + c.card = d + 2`, `7 ≤ d`,
`3 ≤ a.card ≤ b.card ≤ c.card`, and `c.card + 4 ≤ d`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Higher-genus branched covers (`1 ≤ h`): `9 ≤ d`, `7 + 2 * h ≤ d`,
`a.card + b.card + c.card + 2 * h = d + 2`, and `a.card + b.card + c.card ≤ d`. -/
def H2 : Prop :=
  ∀ (d h : ℕ), 1 ≤ h → 9 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    a.card + b.card + c.card ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1.H2 := by
  intro h1 h2 d hd7 a b c ha hb hc ha3 hab hbc hrh hlcm
  obtain ⟨h, hh⟩ := hrh
  obtain ⟨heq, hdeg, hc_ub⟩ := riemann_hurwitz_simplified ha hb hc ha3 hab hbc hh
  have hal := branch_lcm_ge_two ha
  have hbl := branch_lcm_ge_two hb
  have hcl := branch_lcm_ge_two hc
  rcases Nat.eq_zero_or_pos h with rfl | hhpos
  · exact h1 d hd7 a b c ha hb hc ha3 hab hbc (by omega) (by omega) hal hbl hcl hlcm
  · exact h2 d h hhpos (by omega) hdeg a b c ha hb hc ha3 hab hbc heq (by omega)
      hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1
