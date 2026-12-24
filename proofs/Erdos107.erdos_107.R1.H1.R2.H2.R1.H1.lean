import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2_H2_R1

/-!
# The 8-Point Pentagon Case for Erdős Problem 107

Proves `OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1`: any 8 points in `ℝ²` with distinct
x-coordinates, no three collinear, and no 4-cap contain a 5-point `MixedFree` subset.

## Proof Strategy

1. Sort `Q` by x-coordinate into `q : Fin 8 → ℝ × ℝ` and record triple orientations
   `P i j k : Prop := 0 < orient (q i) (q j) (q k)`.
2. Prove the 4-point orientation identities (extending `id_abd` and `id_acd` with the
   two complementary linear relations `id_abc` and `id_bcd`), which immediately imply
   that any 5-cup (`no_cup5`) and any 4-cup together with a point strictly above its
   closing chord (`no_cup4u`) yield a 5-point `MixedFree` subset.
3. Combine `no_cap4`, `no_cup5`, `no_cup4u`, and `q_pos_acd` in a 9-branch case split
   to reach a contradiction.
-/

-- Step Erdos107.erdos_107.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos107.erdos_107.R1.H1.R2.H2.R1
-- Credit: @ordinarybob

namespace OMA.E107Pentagon

open Finset
open scoped Classical

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private lemma id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d = (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d = (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient; ring

private lemma id_abc (a b c d : ℝ × ℝ) :
    (c.1 - a.1) * orient a b d - (b.1 - a.1) * orient a c d = (d.1 - a.1) * orient a b c := by
  unfold orient; ring

private lemma id_bcd (a b c d : ℝ × ℝ) :
    (d.1 - b.1) * orient a c d - (d.1 - c.1) * orient a b d = (d.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma pos_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a b d := by
  have hpos : 0 < (c.1 - b.1) * orient a b d := by
    rw [id_abd]; nlinarith
  exact pos_of_mul_pos_right hpos (by linarith)

private lemma pos_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a c d := by
  have hpos : 0 < (c.1 - b.1) * orient a c d := by
    rw [id_acd]; nlinarith
  exact pos_of_mul_pos_right hpos (by linarith)

private lemma neg_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a b d < 0 := by
  have hneg : (c.1 - b.1) * orient a b d < 0 := by
    rw [id_abd]; nlinarith
  exact neg_of_mul_neg_right hneg (by linarith)

private lemma neg_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a c d < 0 := by
  have hneg : (c.1 - b.1) * orient a c d < 0 := by
    rw [id_acd]; nlinarith
  exact neg_of_mul_neg_right hneg (by linarith)

/-- From `id_abc`: if `orient a b d < 0` and `0 < orient a c d`, then `orient a b c < 0`. -/
private lemma neg_abc_of_abd_acd {a b c d : ℝ × ℝ}
    (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habd : orient a b d < 0) (hacd : 0 < orient a c d) : orient a b c < 0 := by
  have hneg : (d.1 - a.1) * orient a b c < 0 := by
    rw [← id_abc]; nlinarith
  exact neg_of_mul_neg_right hneg (by linarith)

/-- From `id_bcd`: if `0 < orient a b d` and `orient a c d < 0`, then `orient b c d < 0`. -/
private lemma neg_bcd_of_abd_acd {a b c d : ℝ × ℝ}
    (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habd : 0 < orient a b d) (hacd : orient a c d < 0) : orient b c d < 0 := by
  have hneg : (d.1 - a.1) * orient b c d < 0 := by
    rw [← id_bcd]; nlinarith
  exact neg_of_mul_neg_right hneg (by linarith)

private lemma cap4_orient {q : Fin 8 → ℝ × ℝ} (hq_mono : ∀ {i j : Fin 8}, i < j → (q i).1 < (q j).1)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : orient (q a) (q b) (q c) < 0) (h2 : orient (q b) (q c) (q d) < 0)
    {i j k : Fin 8}
    (hi : i ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hj : j ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hk : k ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hij : i < j) (hjk : j < k) : orient (q i) (q j) (q k) < 0 := by
  have h13 : orient (q a) (q b) (q d) < 0 := neg_abd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  have h23 : orient (q a) (q c) (q d) < 0 := neg_acd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  have hkd : k ≤ d := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  rcases hi with rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl | rfl
    · omega
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact h1
      · exact h13
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact h23
    · omega
  · rcases hj with rfl | rfl | rfl | rfl
    · omega
    · omega
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact h2
    · omega
  · rcases hj with rfl | rfl | rfl | rfl <;> omega
  · omega

private lemma cup4_orient {q : Fin 8 → ℝ × ℝ} (hq_mono : ∀ {i j : Fin 8}, i < j → (q i).1 < (q j).1)
    {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : 0 < orient (q a) (q b) (q c)) (h2 : 0 < orient (q b) (q c) (q d))
    {i j k : Fin 8}
    (hi : i ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hj : j ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hk : k ∈ ({a, b, c, d} : Finset (Fin 8)))
    (hij : i < j) (hjk : j < k) : 0 < orient (q i) (q j) (q k) := by
  have h13 : 0 < orient (q a) (q b) (q d) := pos_abd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  have h23 : 0 < orient (q a) (q c) (q d) := pos_acd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  have hkd : k ≤ d := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  rcases hi with rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl | rfl
    · omega
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact h1
      · exact h13
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact h23
    · omega
  · rcases hj with rfl | rfl | rfl | rfl
    · omega
    · omega
    · rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact h2
    · omega
  · rcases hj with rfl | rfl | rfl | rfl <;> omega
  · omega

private lemma cup5_orient {q : Fin 8 → ℝ × ℝ} (hq_mono : ∀ {i j : Fin 8}, i < j → (q i).1 < (q j).1)
    {a b c d e : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : 0 < orient (q a) (q b) (q c))
    (h2 : 0 < orient (q b) (q c) (q d))
    (h3 : 0 < orient (q c) (q d) (q e))
    {i j k : Fin 8}
    (hi : i ∈ ({a, b, c, d, e} : Finset (Fin 8)))
    (hj : j ∈ ({a, b, c, d, e} : Finset (Fin 8)))
    (hk : k ∈ ({a, b, c, d, e} : Finset (Fin 8)))
    (hij : i < j) (hjk : j < k) : 0 < orient (q i) (q j) (q k) := by
  have habd : 0 < orient (q a) (q b) (q d) := pos_abd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  have hacd : 0 < orient (q a) (q c) (q d) := pos_acd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  have hbce : 0 < orient (q b) (q c) (q e) := pos_abd (hq_mono hbc) (hq_mono hcd) (hq_mono hde) h2 h3
  have hbde : 0 < orient (q b) (q d) (q e) := pos_acd (hq_mono hbc) (hq_mono hcd) (hq_mono hde) h2 h3
  have habe : 0 < orient (q a) (q b) (q e) := pos_abd (hq_mono hab) (hq_mono (hbc.trans hcd)) (hq_mono hde) habd hbde
  have hace : 0 < orient (q a) (q c) (q e) := pos_abd (hq_mono (hab.trans hbc)) (hq_mono hcd) (hq_mono hde) hacd h3
  have hade : 0 < orient (q a) (q d) (q e) := pos_acd (hq_mono (hab.trans hbc)) (hq_mono hcd) (hq_mono hde) hacd h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  have hke : k ≤ e := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · omega
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact h1
      · exact habd
      · exact habe
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact hacd
      · exact hace
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · exact hade
    · omega
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact h2
      · exact hbce
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · exact hbde
    · omega
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · rcases hk with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · exact h3
    · omega
  · rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  · omega

private lemma cup4u_mixed_free {q : Fin 8 → ℝ × ℝ}
    (hq_mono : ∀ {i j : Fin 8}, i < j → (q i).1 < (q j).1)
    (hgp_q : ∀ {i j k : Fin 8}, i < j → j < k → orient (q i) (q j) (q k) ≠ 0)
    {c0 c1 c2 c3 u : Fin 8}
    (h01 : c0 < c1) (h12 : c1 < c2) (h23 : c2 < c3)
    (h0u : c0 < u) (hu3 : u < c3) (hu1 : u ≠ c1) (hu2 : u ≠ c2)
    (hcup1 : 0 < orient (q c0) (q c1) (q c2))
    (hcup2 : 0 < orient (q c1) (q c2) (q c3))
    (hup_neg : orient (q c0) (q u) (q c3) < 0)
    {m : Fin 8} (hmS : m ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8))) :
    ¬ ((∃ ip ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)),
        ∃ ir ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)),
          ip < m ∧ m < ir ∧ orient (q ip) (q m) (q ir) < 0) ∧
       (∃ ia ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)),
        ∃ ic ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)),
          ia < m ∧ m < ic ∧ 0 < orient (q ia) (q m) (q ic))) := by
  have h013 : 0 < orient (q c0) (q c1) (q c3) :=
    pos_abd (hq_mono h01) (hq_mono h12) (hq_mono h23) hcup1 hcup2
  have h023 : 0 < orient (q c0) (q c2) (q c3) :=
    pos_acd (hq_mono h01) (hq_mono h12) (hq_mono h23) hcup1 hcup2
  have hu_cap : ∀ {x y : Fin 8},
      x ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) →
      y ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) →
      x < u → u < y → orient (q x) (q u) (q y) < 0 := by
    intro x y hx hy hxu huy
    have hxuc3 : orient (q x) (q u) (q c3) < 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hup_neg
      · exact neg_bcd_of_abd_acd (hq_mono h01) (hq_mono hxu) (hq_mono hu3) h013 hup_neg
      · exact neg_bcd_of_abd_acd (hq_mono (h01.trans h12)) (hq_mono hxu) (hq_mono hu3) h023 hup_neg
      · omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact neg_abc_of_abd_acd (hq_mono h0u) (hq_mono huy) (hq_mono (h12.trans h23)) hup_neg h013
      · omega
      · omega
      · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact neg_abc_of_abd_acd (hq_mono h0u) (hq_mono huy) (hq_mono h23) hup_neg h023
      · exact neg_abc_of_abd_acd (hq_mono hxu) (hq_mono huy) (hq_mono h23) hxuc3 hcup2
      · omega
      · omega
    · exact hxuc3
  have hm_cup : ∀ {x m y : Fin 8},
      m ∈ ({c1, c2} : Finset (Fin 8)) →
      x ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)) →
      y ∈ ({c0, c1, c2, c3, u} : Finset (Fin 8)) →
      x < m → m < y → 0 < orient (q x) (q m) (q y) := by
    intro x m y hm hx hy hxm hmy
    have h4cup : ∀ {a b c : Fin 8},
        a ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) →
        b ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) →
        c ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) →
        a < b → b < c → 0 < orient (q a) (q b) (q c) :=
      fun ha hb hc hab hbc => cup4_orient hq_mono h01 h12 h23 hcup1 hcup2 ha hb hc hab hbc
    have hm4 : m ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have h0m : c0 < m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    have hm3 : m < c3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    have hc1m : c1 ≤ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    have hmc2 : m ≤ c2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact h4cup (by simp) hm4 (by simp) hxm hmy
      · exact h4cup (by simp) hm4 (by simp) hxm hmy
      · exact h4cup (by simp) hm4 (by simp) hxm hmy
      · by_contra hle
        have hneg : orient (q x) (q m) (q y) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hgp_q hxm hmy)
        have hmuc3 := hu_cap hm4 (by simp) hmy hu3
        exact not_lt_of_gt (h4cup (by simp) hm4 (by simp) h0m hm3)
          (neg_abd (hq_mono hxm) (hq_mono hmy) (hq_mono hu3) hneg hmuc3)
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact h4cup (by simp) hm4 (by simp) hxm hmy
      · exact h4cup (by simp) hm4 (by simp) hxm hmy
      · by_contra hle
        have hneg : orient (q x) (q m) (q y) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hgp_q hxm hmy)
        have hmuc3 := hu_cap hm4 (by simp) hmy hu3
        exact not_lt_of_gt (h4cup (by simp) hm4 (by simp) hxm hm3)
          (neg_abd (hq_mono hxm) (hq_mono hmy) (hq_mono hu3) hneg hmuc3)
    · omega
    · omega
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · by_contra hle
        have hneg : orient (q x) (q m) (q y) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hgp_q hxm hmy)
        have hc0um := hu_cap (by simp) hm4 h0u hxm
        exact not_lt_of_gt (h4cup (by simp) hm4 (by simp) h0m hmy)
          (neg_acd (hq_mono h0u) (hq_mono hxm) (hq_mono hmy) hc0um hneg)
      · by_contra hle
        have hneg : orient (q x) (q m) (q y) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hgp_q hxm hmy)
        have hc0um := hu_cap (by simp) hm4 h0u hxm
        exact not_lt_of_gt (h4cup (by simp) hm4 (by simp) h0m hm3)
          (neg_acd (hq_mono h0u) (hq_mono hxm) (hq_mono hmy) hc0um hneg)
      · omega
  rintro ⟨⟨ip, hip, ir, hir, hipm, himr, hneg⟩, ⟨ia, hia, ic, hic, hiam, himc, hpos⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
  rcases hmS with rfl | rfl | rfl | rfl | rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hip
    rcases hip with rfl | rfl | rfl | rfl | rfl <;> omega
  · exact not_lt_of_gt (hm_cup (by simp) hip hir hipm himr) hneg
  · exact not_lt_of_gt (hm_cup (by simp) hip hir hipm himr) hneg
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hir
    rcases hir with rfl | rfl | rfl | rfl | rfl <;> omega
  · have hia4 : ia ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hia ⊢
      rcases hia with rfl | rfl | rfl | rfl | rfl <;> first | tauto | omega
    have hic4 : ic ∈ ({c0, c1, c2, c3} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hic ⊢
      rcases hic with rfl | rfl | rfl | rfl | rfl <;> first | tauto | omega
    exact not_lt_of_gt hpos (hu_cap hia4 hic4 hiam himc)

private lemma refutation_tree (P : Fin 8 → Fin 8 → Fin 8 → Prop)
    (q_pos_acd : ∀ {a b c d : Fin 8}, a < b → b < c → c < d → P a b c → P b c d → P a c d)
    (no_cap4 : ∀ {a b c d : Fin 8}, a < b → b < c → c < d → ¬ P a b c → ¬ P b c d → False)
    (no_cup5 : ∀ {a b c d e : Fin 8}, a < b → b < c → c < d → d < e →
      P a b c → P b c d → P c d e → False)
    (no_cup4u : ∀ {c0 c1 c2 c3 u : Fin 8},
      c0 < c1 → c1 < c2 → c2 < c3 → c0 < u → u < c3 → u ≠ c1 → u ≠ c2 →
      P c0 c1 c2 → P c1 c2 c3 → ¬ P c0 u c3 → False) : False := by
  by_cases h012 : P 0 1 2
  ·
    by_cases h124 : P 1 2 4
    ·
      have h245 : ¬ P 2 4 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 4) (e := 5) (by decide) (by decide) (by decide) (by decide) h012 h124 ht
      have h246 : ¬ P 2 4 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 4) (e := 6) (by decide) (by decide) (by decide) (by decide) h012 h124 ht
      have h247 : ¬ P 2 4 7 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 4) (e := 7) (by decide) (by decide) (by decide) (by decide) h012 h124 ht
      have h034 : P 0 3 4 := Classical.byContradiction fun ht => no_cup4u (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 4) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h012 h124 ht
      have h456 : P 4 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 4) (c := 5) (d := 6) (by decide) (by decide) (by decide) h245 ht
      have h345 : ¬ P 3 4 5 := fun ht => no_cup5 (a := 0) (b := 3) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h034 ht h456
      have h234 : P 2 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 3) (c := 4) (d := 5) (by decide) (by decide) (by decide) ht h345
      have h123 : ¬ P 1 2 3 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (by decide) (by decide) (by decide) (by decide) h012 ht h234
      have h235 : P 2 3 5 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 2) (c := 3) (d := 5) (by decide) (by decide) (by decide) h123 ht
      have h356 : ¬ P 3 5 6 := fun ht => no_cup4u (c0 := 2) (c1 := 3) (c2 := 5) (c3 := 6) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h235 ht h246
      have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h356 ht
      have h045 : ¬ P 0 4 5 := fun ht => no_cup5 (a := 0) (b := 4) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) ht h456 h567
      have h125 : ¬ P 1 2 5 := fun ht => no_cup4u (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 5) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h012 ht h045
      have h256 : ¬ P 2 5 6 := fun ht => no_cup4u (c0 := 2) (c1 := 5) (c2 := 6) (c3 := 7) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ht h567 h247
      exact no_cap4 (a := 1) (b := 2) (c := 5) (d := 6) (by decide) (by decide) (by decide) h125 h256
    ·
      have h245 : P 2 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 2) (c := 4) (d := 5) (by decide) (by decide) (by decide) h124 ht
      have h246 : P 2 4 6 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 2) (c := 4) (d := 6) (by decide) (by decide) (by decide) h124 ht
      by_cases h123 : P 1 2 3
      ·
        have h235 : ¬ P 2 3 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 3) (e := 5) (by decide) (by decide) (by decide) (by decide) h012 h123 ht
        have h236 : ¬ P 2 3 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 3) (e := 6) (by decide) (by decide) (by decide) (by decide) h012 h123 ht
        have h237 : ¬ P 2 3 7 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 3) (e := 7) (by decide) (by decide) (by decide) (by decide) h012 h123 ht
        have h456 : ¬ P 4 5 6 := fun ht => no_cup4u (c0 := 2) (c1 := 4) (c2 := 5) (c3 := 6) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h245 ht h236
        have h356 : P 3 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 3) (c := 5) (d := 6) (by decide) (by decide) (by decide) h235 ht
        have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 4) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h456 ht
        have h035 : ¬ P 0 3 5 := fun ht => no_cup5 (a := 0) (b := 3) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) ht h356 h567
        have h125 : ¬ P 1 2 5 := fun ht => no_cup4u (c0 := 0) (c1 := 1) (c2 := 2) (c3 := 5) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h012 ht h035
        have h256 : ¬ P 2 5 6 := fun ht => no_cup4u (c0 := 2) (c1 := 5) (c2 := 6) (c3 := 7) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ht h567 h237
        exact no_cap4 (a := 1) (b := 2) (c := 5) (d := 6) (by decide) (by decide) (by decide) h125 h256
      ·
        have h234 : P 2 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 2) (c := 3) (d := 4) (by decide) (by decide) (by decide) h123 ht
        have h235 : P 2 3 5 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 2) (c := 3) (d := 5) (by decide) (by decide) (by decide) h123 ht
        by_cases h467 : P 4 6 7
        ·
          have h267 : P 2 6 7 := Classical.byContradiction fun ht => ht (q_pos_acd (a := 2) (b := 4) (c := 6) (d := 7) (by decide) (by decide) (by decide) h246 h467)
          have h126 : ¬ P 1 2 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h012 ht h267
          have h024 : ¬ P 0 2 4 := fun ht => no_cup5 (a := 0) (b := 2) (c := 4) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) ht h246 h467
          have h346 : ¬ P 3 4 6 := fun ht => no_cup5 (a := 2) (b := 3) (c := 4) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h234 ht h467
          have h257 : P 2 5 7 := Classical.byContradiction fun ht => no_cup4u (c0 := 2) (c1 := 4) (c2 := 6) (c3 := 7) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h246 h467 ht
          have h134 : P 1 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 3) (c := 4) (d := 6) (by decide) (by decide) (by decide) ht h346
          have h125 : ¬ P 1 2 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 5) (e := 7) (by decide) (by decide) (by decide) (by decide) h012 ht h257
          have h013 : ¬ P 0 1 3 := fun ht => no_cup4u (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 4) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ht h134 h024
          have h345 : ¬ P 3 4 5 := fun ht => no_cup4u (c0 := 1) (c1 := 3) (c2 := 4) (c3 := 5) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h134 ht h125
          have h135 : P 1 3 5 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 3) (d := 5) (by decide) (by decide) (by decide) h013 ht
          have h456 : P 4 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 5) (d := 6) (by decide) (by decide) (by decide) h345 ht
          have h567 : ¬ P 5 6 7 := fun ht => no_cup5 (a := 2) (b := 4) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h245 h456 ht
          have h356 : ¬ P 3 5 6 := fun ht => no_cup4u (c0 := 1) (c1 := 3) (c2 := 5) (c3 := 6) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h135 ht h126
          exact no_cap4 (a := 3) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h356 h567
        ·
          have h346 : P 3 4 6 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 6) (d := 7) (by decide) (by decide) (by decide) ht h467
          have h256 : P 2 5 6 := Classical.byContradiction fun ht => no_cup4u (c0 := 2) (c1 := 3) (c2 := 4) (c3 := 6) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h234 h346 ht
          have h125 : ¬ P 1 2 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h012 ht h256
          by_cases h013 : P 0 1 3
          ·
            have h134 : ¬ P 1 3 4 := fun ht => no_cup5 (a := 0) (b := 1) (c := 3) (d := 4) (e := 6) (by decide) (by decide) (by decide) (by decide) h013 ht h346
            have h345 : P 3 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 1) (b := 3) (c := 4) (d := 5) (by decide) (by decide) (by decide) h134 ht
            have h456 : ¬ P 4 5 6 := fun ht => no_cup5 (a := 2) (b := 3) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h234 h345 ht
            have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 4) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h456 ht
            have h025 : ¬ P 0 2 5 := fun ht => no_cup5 (a := 0) (b := 2) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) ht h256 h567
            have h356 : ¬ P 3 5 6 := fun ht => no_cup5 (a := 2) (b := 3) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h235 ht h567
            have h135 : ¬ P 1 3 5 := fun ht => no_cup4u (c0 := 0) (c1 := 1) (c2 := 3) (c3 := 5) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h013 ht h025
            exact no_cap4 (a := 1) (b := 3) (c := 5) (d := 6) (by decide) (by decide) (by decide) h135 h356
          ·
            have h134 : P 1 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 3) (d := 4) (by decide) (by decide) (by decide) h013 ht
            have h345 : ¬ P 3 4 5 := fun ht => no_cup4u (c0 := 1) (c1 := 3) (c2 := 4) (c3 := 5) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h134 ht h125
            have h126 : P 1 2 6 := Classical.byContradiction fun ht => no_cup4u (c0 := 1) (c1 := 3) (c2 := 4) (c3 := 6) (u := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h134 h346 ht
            have h457 : P 4 5 7 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 5) (d := 7) (by decide) (by decide) (by decide) h345 ht
            have h267 : ¬ P 2 6 7 := fun ht => no_cup5 (a := 0) (b := 1) (c := 2) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h012 h126 ht
            exact no_cup4u (c0 := 2) (c1 := 4) (c2 := 5) (c3 := 7) (u := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h245 h457 h267
  ·
    have h123 : P 1 2 3 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by decide) h012 ht
    have h124 : P 1 2 4 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 2) (d := 4) (by decide) (by decide) (by decide) h012 ht
    have h125 : P 1 2 5 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 2) (d := 5) (by decide) (by decide) (by decide) h012 ht
    by_cases h023 : P 0 2 3
    ·
      by_cases h024 : P 0 2 4
      ·
        by_cases h456 : P 4 5 6
        ·
          have h245 : ¬ P 2 4 5 := fun ht => no_cup5 (a := 0) (b := 2) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h024 ht h456
          have h457 : P 4 5 7 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 4) (c := 5) (d := 7) (by decide) (by decide) (by decide) h245 ht
          by_cases h034 : P 0 3 4
          ·
            have h345 : ¬ P 3 4 5 := fun ht => no_cup5 (a := 0) (b := 3) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h034 ht h456
            have h234 : P 2 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 3) (c := 4) (d := 5) (by decide) (by decide) (by decide) ht h345
            have h346 : ¬ P 3 4 6 := fun ht => no_cup5 (a := 0) (b := 2) (c := 3) (d := 4) (e := 6) (by decide) (by decide) (by decide) (by decide) h023 h234 ht
            have h347 : ¬ P 3 4 7 := fun ht => no_cup5 (a := 0) (b := 2) (c := 3) (d := 4) (e := 7) (by decide) (by decide) (by decide) (by decide) h023 h234 ht
            have h014 : P 0 1 4 := Classical.byContradiction fun ht => no_cup4u (c0 := 0) (c1 := 2) (c2 := 3) (c3 := 4) (u := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h023 h234 ht
            have h467 : P 4 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 6) (d := 7) (by decide) (by decide) (by decide) h346 ht
            have h145 : ¬ P 1 4 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h014 ht h456
            have h146 : ¬ P 1 4 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 4) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h014 ht h467
            have h235 : ¬ P 2 3 5 := fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 3) (c3 := 5) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h123 ht h145
            have h256 : ¬ P 2 5 6 := fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 5) (c3 := 6) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h125 ht h146
            have h356 : P 3 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 3) (c := 5) (d := 6) (by decide) (by decide) (by decide) h235 ht
            have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h256 ht
            exact no_cup4u (c0 := 3) (c1 := 5) (c2 := 6) (c3 := 7) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h356 h567 h347
          ·
            have h345 : P 3 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 3) (c := 4) (d := 5) (by decide) (by decide) (by decide) h034 ht
            have h134 : ¬ P 1 3 4 := fun ht => no_cup5 (a := 1) (b := 3) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) ht h345 h456
            have h567 : ¬ P 5 6 7 := fun ht => no_cup5 (a := 3) (b := 4) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h345 h456 ht
            have h367 : P 3 6 7 := Classical.byContradiction fun ht => no_cup4u (c0 := 3) (c1 := 4) (c2 := 5) (c3 := 7) (u := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h345 h457 ht
            have h013 : P 0 1 3 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 3) (d := 4) (by decide) (by decide) (by decide) ht h134
            have h256 : P 2 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) ht h567
            have h136 : ¬ P 1 3 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 3) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h013 ht h367
            exact no_cup4u (c0 := 1) (c1 := 2) (c2 := 5) (c3 := 6) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h125 h256 h136
        ·
          have h245 : P 2 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 4) (c := 5) (d := 6) (by decide) (by decide) (by decide) ht h456
          have h345 : P 3 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 5) (d := 6) (by decide) (by decide) (by decide) ht h456
          have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 4) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h456 ht
          have h234 : ¬ P 2 3 4 := fun ht => no_cup5 (a := 0) (b := 2) (c := 3) (d := 4) (e := 5) (by decide) (by decide) (by decide) (by decide) h023 ht h345
          have h015 : P 0 1 5 := Classical.byContradiction fun ht => no_cup4u (c0 := 0) (c1 := 2) (c2 := 4) (c3 := 5) (u := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h024 h245 ht
          have h135 : P 1 3 5 := Classical.byContradiction fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 4) (c3 := 5) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h124 h245 ht
          have h346 : P 3 4 6 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 3) (c := 4) (d := 6) (by decide) (by decide) (by decide) h234 ht
          have h156 : ¬ P 1 5 6 := fun ht => no_cup5 (a := 0) (b := 1) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h015 ht h567
          have h246 : ¬ P 2 4 6 := fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 4) (c3 := 6) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h124 ht h156
          have h134 : ¬ P 1 3 4 := fun ht => no_cup4u (c0 := 1) (c1 := 3) (c2 := 4) (c3 := 6) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ht h346 h156
          have h013 : P 0 1 3 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 1) (c := 3) (d := 4) (by decide) (by decide) (by decide) ht h134
          have h467 : P 4 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 2) (b := 4) (c := 6) (d := 7) (by decide) (by decide) (by decide) h246 ht
          have h357 : ¬ P 3 5 7 := fun ht => no_cup5 (a := 0) (b := 1) (c := 3) (d := 5) (e := 7) (by decide) (by decide) (by decide) (by decide) h013 h135 ht
          exact no_cup4u (c0 := 3) (c1 := 4) (c2 := 6) (c3 := 7) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h346 h467 h357
      ·
        have h245 : P 2 4 5 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 2) (c := 4) (d := 5) (by decide) (by decide) (by decide) h024 ht
        have h246 : P 2 4 6 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 2) (c := 4) (d := 6) (by decide) (by decide) (by decide) h024 ht
        have h456 : ¬ P 4 5 6 := fun ht => no_cup5 (a := 1) (b := 2) (c := 4) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h124 h245 ht
        have h135 : P 1 3 5 := Classical.byContradiction fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 4) (c3 := 5) (u := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h124 h245 ht
        have h156 : P 1 5 6 := Classical.byContradiction fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 4) (c3 := 6) (u := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h124 h246 ht
        have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 4) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h456 ht
        have h015 : ¬ P 0 1 5 := fun ht => no_cup5 (a := 0) (b := 1) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) ht h156 h567
        have h356 : ¬ P 3 5 6 := fun ht => no_cup5 (a := 1) (b := 3) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h135 ht h567
        have h235 : ¬ P 2 3 5 := fun ht => no_cup4u (c0 := 0) (c1 := 2) (c2 := 3) (c3 := 5) (u := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h023 ht h015
        exact no_cap4 (a := 2) (b := 3) (c := 5) (d := 6) (by decide) (by decide) (by decide) h235 h356
    ·
      have h234 : P 2 3 4 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 2) (c := 3) (d := 4) (by decide) (by decide) (by decide) h023 ht
      have h235 : P 2 3 5 := Classical.byContradiction fun ht => no_cap4 (a := 0) (b := 2) (c := 3) (d := 5) (by decide) (by decide) (by decide) h023 ht
      have h345 : ¬ P 3 4 5 := fun ht => no_cup5 (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (by decide) (by decide) (by decide) (by decide) h123 h234 ht
      have h356 : ¬ P 3 5 6 := fun ht => no_cup5 (a := 1) (b := 2) (c := 3) (d := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) h123 h235 ht
      have h145 : P 1 4 5 := Classical.byContradiction fun ht => no_cup4u (c0 := 1) (c1 := 2) (c2 := 3) (c3 := 5) (u := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h123 h235 ht
      have h456 : P 4 5 6 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 4) (c := 5) (d := 6) (by decide) (by decide) (by decide) h345 ht
      have h567 : P 5 6 7 := Classical.byContradiction fun ht => no_cap4 (a := 3) (b := 5) (c := 6) (d := 7) (by decide) (by decide) (by decide) h356 ht
      exact no_cup5 (a := 1) (b := 4) (c := 5) (d := 6) (e := 7) (by decide) (by decide) (by decide) (by decide) h145 h456 h567

end OMA.E107Pentagon

open Finset OMA.E107Pentagon
open scoped Classical

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1 := by
  intro Q hcard hinj hgp hnocap
  by_contra hno
  let xs : Finset ℝ := Q.image Prod.fst
  have hxs_card : xs.card = 8 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin 8 ≃o xs := xs.orderIsoOfFin hxs_card
  have hmem_ex : ∀ i : Fin 8, ∃ p ∈ Q, p.1 = (e i).val := fun i =>
    Finset.mem_image.mp (e i).property
  let q : Fin 8 → ℝ × ℝ := fun i => Classical.choose (hmem_ex i)
  have hq_mem : ∀ i : Fin 8, q i ∈ Q := fun i => (Classical.choose_spec (hmem_ex i)).1
  have hq_fst : ∀ i : Fin 8, (q i).1 = (e i).val := fun i => (Classical.choose_spec (hmem_ex i)).2
  have hq_mono : ∀ {i j : Fin 8}, i < j → (q i).1 < (q j).1 := by
    intro i j hij
    rw [hq_fst i, hq_fst j]
    exact e.strictMono hij
  have hq_inj : Function.Injective q := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd (congrArg Prod.fst hij) (hq_mono hlt).ne
    · exact heq
    · exact absurd (congrArg Prod.fst hij) (hq_mono hgt).ne'
  have hq_lt_iff : ∀ {i j : Fin 8}, (q i).1 < (q j).1 ↔ i < j := by
    intro i j
    constructor
    · intro h
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt
      · exact absurd h (lt_irrefl _)
      · exact absurd h (not_lt_of_gt (hq_mono hgt))
    · exact hq_mono
  let P : Fin 8 → Fin 8 → Fin 8 → Prop := fun i j k => 0 < orient (q i) (q j) (q k)
  have hgp_q : ∀ {i j k : Fin 8}, i < j → j < k → orient (q i) (q j) (q k) ≠ 0 := fun hij hjk =>
    hgp (q _) (hq_mem _) (q _) (hq_mem _) (q _) (hq_mem _) (hq_mono hij) (hq_mono hjk)
  have neg_of_notP : ∀ {i j k : Fin 8}, i < j → j < k → ¬ P i j k → orient (q i) (q j) (q k) < 0 :=
    fun hij hjk hn => lt_of_le_of_ne (not_lt.mp hn) (hgp_q hij hjk)
  have q_pos_acd : ∀ {a b c d : Fin 8}, a < b → b < c → c < d → P a b c → P b c d → P a c d :=
    fun hab hbc hcd h1 h2 => pos_acd (hq_mono hab) (hq_mono hbc) (hq_mono hcd) h1 h2
  have no_cap4 : ∀ {a b c d : Fin 8}, a < b → b < c → c < d → ¬ P a b c → ¬ P b c d → False := by
    intro a b c d hab hbc hcd h1 h2
    apply hnocap
    let S : Finset (Fin 8) := {a, b, c, d}
    have hScard : S.card = 4 := by
      have ha : a ∉ ({b, c, d} : Finset (Fin 8)) := by
        simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
      have hb : b ∉ ({c, d} : Finset (Fin 8)) := by simp [hbc.ne, (hbc.trans hcd).ne]
      have hc : c ∉ ({d} : Finset (Fin 8)) := by simp [hcd.ne]
      simp [S, ha, hb, hc]
    refine ⟨S.image q, fun p hp => ?_, by rw [Finset.card_image_of_injective S hq_inj, hScard], ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hq_mem i
    · intro x hx y hy z hz hxy hyz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      exact cap4_orient hq_mono hab hbc hcd (neg_of_notP hab hbc h1) (neg_of_notP hbc hcd h2)
        hi hj hk (hq_lt_iff.mp hxy) (hq_lt_iff.mp hyz)
  have no_cup5 : ∀ {a b c d e : Fin 8}, a < b → b < c → c < d → d < e →
      P a b c → P b c d → P c d e → False := by
    intro a b c d e hab hbc hcd hde h1 h2 h3
    apply hno
    let S : Finset (Fin 8) := {a, b, c, d, e}
    have hScard : S.card = 5 := by
      have ha : a ∉ ({b, c, d, e} : Finset (Fin 8)) := by
        simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne,
          (hab.trans (hbc.trans (hcd.trans hde))).ne]
      have hb : b ∉ ({c, d, e} : Finset (Fin 8)) := by
        simp [hbc.ne, (hbc.trans hcd).ne, (hbc.trans (hcd.trans hde)).ne]
      have hc : c ∉ ({d, e} : Finset (Fin 8)) := by simp [hcd.ne, (hcd.trans hde).ne]
      have hd : d ∉ ({e} : Finset (Fin 8)) := by simp [hde.ne]
      simp [S, ha, hb, hc, hd]
    refine ⟨S.image q, fun p hp => ?_, by rw [Finset.card_image_of_injective S hq_inj, hScard], ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hq_mem i
    · intro x hx hmix
      obtain ⟨y, hy, z, hz, hyx, hxz, hor⟩ := hmix.1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      exact not_lt_of_gt
        (cup5_orient hq_mono hab hbc hcd hde h1 h2 h3 hi hj hk (hq_lt_iff.mp hyx) (hq_lt_iff.mp hxz))
        hor
  have no_cup4u : ∀ {c0 c1 c2 c3 u : Fin 8},
      c0 < c1 → c1 < c2 → c2 < c3 → c0 < u → u < c3 → u ≠ c1 → u ≠ c2 →
      P c0 c1 c2 → P c1 c2 c3 → ¬ P c0 u c3 → False := by
    intro c0 c1 c2 c3 u h01 h12 h23 h0u hu3 hu1 hu2 hcup1 hcup2 hup
    apply hno
    let S : Finset (Fin 8) := {c0, c1, c2, c3, u}
    have hScard : S.card = 5 := by
      have h0 : c0 ∉ ({c1, c2, c3, u} : Finset (Fin 8)) := by
        simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne, h0u.ne]
      have h1 : c1 ∉ ({c2, c3, u} : Finset (Fin 8)) := by
        simp [h12.ne, (h12.trans h23).ne, hu1.symm]
      have h2 : c2 ∉ ({c3, u} : Finset (Fin 8)) := by simp [h23.ne, hu2.symm]
      have h3 : c3 ∉ ({u} : Finset (Fin 8)) := by simp [hu3.ne']
      simp [S, h0, h1, h2, h3]
    refine ⟨S.image q, fun p hp => ?_, by rw [Finset.card_image_of_injective S hq_inj, hScard], ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hq_mem i
    · intro b hb hmix
      obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨⟨p, hp, r, hr, hpm, hmr, hneg⟩, ⟨a, ha, c, hc, ham, hmc, hpos⟩⟩ := hmix
      obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ir, hir, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
      exact cup4u_mixed_free hq_mono hgp_q h01 h12 h23 h0u hu3 hu1 hu2 hcup1 hcup2
        (neg_of_notP h0u hu3 hup) hmS
        ⟨⟨ip, hip, ir, hir, hq_lt_iff.mp hpm, hq_lt_iff.mp hmr, hneg⟩,
         ⟨ia, hia, ic, hic, hq_lt_iff.mp ham, hq_lt_iff.mp hmc, hpos⟩⟩
  exact refutation_tree P q_pos_acd no_cap4 no_cup5 no_cup4u
