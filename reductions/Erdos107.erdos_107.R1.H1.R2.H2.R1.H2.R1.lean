-- Credit: @MBimrose
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2_H2_R1
import Mathlib

/-!
# Reduction of `Erdos107.erdos_107.R1.H1.R2.H2.R1.H2`

We split the target statement into:

* `H1`: the classical Szekeres--Peters (2006) theorem that every 17 points in
  general position with distinct first coordinates contain 6 points in convex
  position.  We state it using the equivalent 4-subset orientation condition
  `Local4`.
* `H2`: the target statement restricted to `n ≥ 7`.

The bridge `H1 → H2 → target` proves the `n = 6` case (`|Q| = 16`, no 5-cap)
outright.  If `Q` had no 6-point `MixedFree` subset, add one point `p` far to
the left and far below `Q`.  Applying `H1` to `Q ∪ {p}` gives six points in
convex position.  If `p` is among them, the other five form a 5-cap, which is
excluded; otherwise the six points lie in `Q` and are `MixedFree`.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1_H2_R1

open Finset
open scoped Classical

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def GP (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0

private lemma gp_mono {Q Q' : Finset (ℝ × ℝ)} (h : Q' ⊆ Q) (hgp : GP Q) : GP Q' :=
  fun a ha b hb c hc => hgp a (h ha) b (h hb) c (h hc)

private def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

private def MixedFree (Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ b ∈ Y,
    ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧ orient p b q < 0) ∧
       (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧ 0 < orient a b c))

/-- The orientation form of "in convex position": every four x-sorted points
have the convex-quadrilateral sign pattern. -/
private def Local4 (Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, ∀ d ∈ Y,
    a.1 < b.1 → b.1 < c.1 → c.1 < d.1 →
      ((0 < orient a b c ↔ 0 < orient a b d) ∧
       (0 < orient a c d ↔ 0 < orient b c d))

private lemma neg_iff_of_pos_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : 0 < x ↔ 0 < y) : x < 0 ↔ y < 0 := by
  constructor
  · intro hxneg
    have hnx : ¬ 0 < x := not_lt.mpr hxneg.le
    have hny : ¬ 0 < y := fun hypos => hnx (h.mpr hypos)
    exact lt_of_le_of_ne (not_lt.mp hny) hy
  · intro hyneg
    have hny : ¬ 0 < y := not_lt.mpr hyneg.le
    have hnx : ¬ 0 < x := fun hxpos => hny (h.mp hxpos)
    exact lt_of_le_of_ne (not_lt.mp hnx) hx

/-- Four-point orientation condition implies the middle-point sign condition. -/
private lemma local4_to_mixedFree {Y : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ))) (hgp : GP Y) (hloc : Local4 Y) :
    MixedFree Y := by
  intro b hb hbad
  rcases hbad with ⟨⟨p, hp, q, hq, hpb, hbq, hpq⟩, ⟨a, ha, c, hc, hab, hbc, hac⟩⟩
  have hsame : ∀ x1 ∈ Y, ∀ z1 ∈ Y, ∀ x2 ∈ Y, ∀ z2 ∈ Y,
      x1.1 < b.1 → b.1 < z1.1 → x2.1 < b.1 → b.1 < z2.1 →
      (0 < orient x1 b z1 ↔ 0 < orient x2 b z2) := by
    intro x1 hx1 z1 hz1 x2 hx2 z2 hz2 hx1b hbz1 hx2b hbz2
    have hright : 0 < orient x1 b z1 ↔ 0 < orient x1 b z2 := by
      rcases lt_trichotomy z1.1 z2.1 with hlt | heq | hgt
      · exact (hloc x1 hx1 b hb z1 hz1 z2 hz2 hx1b hbz1 hlt).1
      · have hz : z1 = z2 := hinj hz1 hz2 heq
        rw [hz]
      · exact ((hloc x1 hx1 b hb z2 hz2 z1 hz1 hx1b hbz2 hgt).1).symm
    have hleft : 0 < orient x1 b z2 ↔ 0 < orient x2 b z2 := by
      rcases lt_trichotomy x1.1 x2.1 with hlt | heq | hgt
      · exact (hloc x1 hx1 x2 hx2 b hb z2 hz2 hlt hx2b hbz2).2
      · have hx : x1 = x2 := hinj hx1 hx2 heq
        rw [hx]
      · exact ((hloc x2 hx2 x1 hx1 b hb z2 hz2 hgt hx1b hbz2).2).symm
    exact hright.trans hleft
  have hpos := hsame a ha c hc p hp q hq hab hbc hpb hbq
  have hne_ac : orient a b c ≠ 0 := hgp a ha b hb c hc hab hbc
  have hne_pq : orient p b q ≠ 0 := hgp p hp b hb q hq hpb hbq
  have hneg : orient a b c < 0 ↔ orient p b q < 0 :=
    neg_iff_of_pos_iff hne_ac hne_pq hpos
  exact (not_lt.mpr (hneg.mpr hpq).le) hac

/-- There is a point strictly left of and far below a finite nonempty set,
making every triple starting with it strictly clockwise. -/
private lemma exists_far_left_below (Q : Finset (ℝ × ℝ)) :
    ∃ p : ℝ × ℝ, p ∉ Q ∧ (∀ q ∈ Q, p.1 < q.1) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a.1 < b.1 → orient p a b < 0 := by
  classical
  let S : ℝ := ∑ q ∈ Q, |q.1|
  let x0 : ℝ := -S - 1
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b =>
    if a.1 < b.1 then
      ((|(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1)) / (b.1 - a.1)) + 1
    else 0
  let B : ℝ := ∑ a ∈ Q, ∑ b ∈ Q, F a b
  have hx0_lt : ∀ q ∈ Q, x0 < q.1 := by
    intro q hq
    have hS_nonneg : ∀ r ∈ Q, (0 : ℝ) ≤ |r.1| := fun r _ => abs_nonneg r.1
    have hq_le : |q.1| ≤ S := by
      simpa [S] using Finset.single_le_sum (s := Q) (f := fun r : ℝ × ℝ => |r.1|)
        hS_nonneg hq
    have hneg : -|q.1| ≤ q.1 := neg_abs_le q.1
    show -S - 1 < q.1
    linarith
  have hF_nonneg : ∀ a b : ℝ × ℝ, 0 ≤ F a b := by
    intro a b
    dsimp [F]
    split_ifs with h
    · have hg : 0 < b.1 - a.1 := sub_pos.mpr h
      have hnum : 0 ≤ |(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1) := by
        have h1 : 0 ≤ |(a.1 - x0) * (b.2 - a.2)| := abs_nonneg _
        have h2 : 0 ≤ |a.2| * (b.1 - a.1) := mul_nonneg (abs_nonneg _) hg.le
        linarith
      have hdiv :
          0 ≤ (|(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1)) / (b.1 - a.1) :=
        div_nonneg hnum hg.le
      linarith
    · simp
  refine ⟨(x0, -B), ?_, ?_, ?_⟩
  · intro hp
    exact lt_irrefl x0 (hx0_lt (x0, -B) hp)
  · intro q hq
    exact hx0_lt q hq
  · intro a ha b hb hab
    have hinner_nonneg : ∀ x : ℝ × ℝ, (0 : ℝ) ≤ ∑ y ∈ Q, F x y :=
      fun x => Finset.sum_nonneg fun y _ => hF_nonneg x y
    have houter : ∑ y ∈ Q, F a y ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (s := Q) (f := fun x : ℝ × ℝ => ∑ y ∈ Q, F x y)
        (fun x _ => hinner_nonneg x) ha
    have hinner : F a b ≤ ∑ y ∈ Q, F a y :=
      Finset.single_le_sum (s := Q) (f := F a) (fun y _ => hF_nonneg a y) hb
    have hB : F a b ≤ B := le_trans hinner houter
    have hF_ab : F a b =
        ((|(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1)) / (b.1 - a.1)) + 1 := by
      dsimp [F]
      rw [if_pos hab]
    have hg : 0 < b.1 - a.1 := sub_pos.mpr hab
    have hB_div :
        ((|(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1)) / (b.1 - a.1)) + 1 ≤ B := by
      rw [← hF_ab]
      exact hB
    have hB_mul :
        |(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1) + (b.1 - a.1)
          ≤ B * (b.1 - a.1) := by
      have hmul := mul_le_mul_of_nonneg_right hB_div hg.le
      have hcalc :
          (((|(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1)) /
              (b.1 - a.1)) + 1) * (b.1 - a.1)
            = |(a.1 - x0) * (b.2 - a.2)| + |a.2| * (b.1 - a.1) + (b.1 - a.1) := by
        field_simp [ne_of_gt hg]
      rwa [hcalc] at hmul
    have hterm_le : (a.1 - x0) * (b.2 - a.2) ≤ |(a.1 - x0) * (b.2 - a.2)| :=
      le_abs_self _
    have hneg_le : -a.2 * (b.1 - a.1) ≤ |a.2| * (b.1 - a.1) := by
      have : -a.2 ≤ |a.2| := neg_le_abs a.2
      exact mul_le_mul_of_nonneg_right this hg.le
    have horient : orient (x0, -B) a b =
        (a.1 - x0) * (b.2 - a.2) - (a.2 + B) * (b.1 - a.1) := by
      dsimp [orient]
      ring
    have hfinal : orient (x0, -B) a b ≤ -(b.1 - a.1) := by
      rw [horient]
      have hexp : (a.2 + B) * (b.1 - a.1) =
          a.2 * (b.1 - a.1) + B * (b.1 - a.1) := by ring
      rw [hexp]
      linarith
    linarith

/-- `H1`: Szekeres--Peters (2006) `f(6) = 17` in the orientation formulation. -/
def H1 : Prop :=
  ∀ Q : Finset (ℝ × ℝ), Q.card = 17 →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    ∃ Y ⊆ Q, Y.card = 6 ∧ Local4 Y

/-- `H2`: the target statement restricted to `n ≥ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ Q : Finset (ℝ × ℝ), Q.card = 2^(n-2) →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (¬ ∃ D ⊆ Q, D.card = n-1 ∧ IsCap D) →
    (∃ D ⊆ Q, D.card = 7*(n-2)/24+2 ∧ IsCap D) →
    ∃ Y ⊆ Q, Y.card = n ∧ MixedFree Y

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 n hn6 Q hcard hinj hgp hno hcap
  have n6_case : ∀ {Q : Finset (ℝ × ℝ)}, Q.card = 16 →
      Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
      (¬ ∃ D ⊆ Q, D.card = 5 ∧ IsCap D) →
      ∃ Y ⊆ Q, Y.card = 6 ∧ MixedFree Y := by
    intro Q hcard hinj hgp hno5
    obtain ⟨p, hpQ, hpleft, hpbelow⟩ := exists_far_left_below Q
    let R : Finset (ℝ × ℝ) := insert p Q
    have hRcard : R.card = 17 := by
      simp [R, Finset.card_insert_of_notMem hpQ, hcard]
    have hRinj : Set.InjOn Prod.fst (R : Set (ℝ × ℝ)) := by
      intro x hx y hy hxy
      have hxR : x ∈ R := by simpa using hx
      have hyR : y ∈ R := by simpa using hy
      rcases Finset.mem_insert.mp hxR with rfl | hxQ
      · rcases Finset.mem_insert.mp hyR with rfl | hyQ
        · rfl
        · exact absurd hxy (ne_of_lt (hpleft y hyQ))
      · rcases Finset.mem_insert.mp hyR with rfl | hyQ
        · exact absurd hxy.symm (ne_of_lt (hpleft x hxQ))
        · exact hinj (by simpa using hxQ) (by simpa using hyQ) hxy
    have hRgp : GP R := by
      intro a ha b hb c hc hab hbc
      rcases Finset.mem_insert.mp ha with rfl | haQ
      · have hbQ : b ∈ Q := by
          rcases Finset.mem_insert.mp hb with hbp | hbQ
          · subst hbp; exact absurd hab (lt_irrefl _)
          · exact hbQ
        have hcQ : c ∈ Q := by
          rcases Finset.mem_insert.mp hc with hcp | hcQ
          · subst hcp
            exact absurd hbc (not_lt.mpr (le_of_lt (hpleft b hbQ)))
          · exact hcQ
        exact ne_of_lt (hpbelow b hbQ c hcQ hbc)
      · have hbQ : b ∈ Q := by
          rcases Finset.mem_insert.mp hb with hbp | hbQ
          · subst hbp
            exact absurd hab (not_lt.mpr (le_of_lt (hpleft a haQ)))
          · exact hbQ
        have hcQ : c ∈ Q := by
          rcases Finset.mem_insert.mp hc with hcp | hcQ
          · subst hcp
            exact absurd hbc (not_lt.mpr (le_of_lt (hpleft b hbQ)))
          · exact hcQ
        exact hgp a haQ b hbQ c hcQ hab hbc
    obtain ⟨Y, hYR, hYcard, hloc⟩ := h1 R hRcard hRinj hRgp
    by_cases hpY : p ∈ Y
    · have hSsub : Y.erase p ⊆ Q := by
        intro x hx
        have hxY : x ∈ Y := Finset.mem_of_mem_erase hx
        have hxR : x ∈ R := hYR hxY
        rcases Finset.mem_insert.mp hxR with hxp | hxQ
        · exact False.elim ((Finset.mem_erase.mp hx).1 hxp)
        · exact hxQ
      have hScard : (Y.erase p).card = 5 := by
        rw [Finset.card_erase_of_mem hpY, hYcard]
      have hScap : IsCap (Y.erase p) := by
        intro a ha b hb c hc hab hbc
        have haY : a ∈ Y := Finset.mem_of_mem_erase ha
        have hbY : b ∈ Y := Finset.mem_of_mem_erase hb
        have hcY : c ∈ Y := Finset.mem_of_mem_erase hc
        have haQ : a ∈ Q := hSsub ha
        have hbQ : b ∈ Q := hSsub hb
        have hcQ : c ∈ Q := hSsub hc
        have hp_lt_a : p.1 < a.1 := hpleft a haQ
        have hp_lt_b : p.1 < b.1 := hpleft b hbQ
        have hp_lt_c : p.1 < c.1 := hpleft c hcQ
        have hpbclt : orient p b c < 0 := hpbelow b hbQ c hcQ hbc
        have hpbcnz : orient p b c ≠ 0 := hRgp p (Finset.mem_insert_self p Q) b (hYR hbY) c (hYR hcY) hp_lt_b hbc
        have habcnz : orient a b c ≠ 0 := hgp a haQ b hbQ c hcQ hab hbc
        have hloc2 : 0 < orient p b c ↔ 0 < orient a b c :=
          (hloc p hpY a haY b hbY c hcY hp_lt_a hab hbc).2
        exact (neg_iff_of_pos_iff hpbcnz habcnz hloc2).mp hpbclt
      exact False.elim (hno5 ⟨Y.erase p, hSsub, hScard, hScap⟩)
    · have hYQ : Y ⊆ Q := by
        intro x hx
        have hxR : x ∈ R := hYR hx
        rcases Finset.mem_insert.mp hxR with hxp | hxQ
        · subst hxp; exact absurd hx hpY
        · exact hxQ
      have hYinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) := by
        intro x hx y hy hxy
        exact hinj (by simpa using hYQ (by simpa using hx))
          (by simpa using hYQ (by simpa using hy)) hxy
      exact ⟨Y, hYQ, hYcard, local4_to_mixedFree hYinj (gp_mono hYQ hgp) hloc⟩

  by_cases hn : n = 6
  · subst n
    exact n6_case hcard hinj hgp hno
  · exact h2 n (by omega) Q hcard hinj hgp hno hcap

end OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1_H2_R1
