import OMAStatements.S_oeis_a194091
import Mathlib

/-!
# Proof of OEIS A194091: Labeled biconnected squaregraphs with perimeter `2n`

Proves all three conjectures of Michael D. Weiner in `OMA.S_oeis_a194091.main`:
1. `a194091 n = connectedMatchingCount n` for all `n ≥ 1` (`biconnected_iff_connected`).
2. `PowerSeries.subst (PowerSeries.X * seriesT ^ 2) seriesA = seriesT - 1`, via:
   - the 2-row RSK bijection `Matching3NC n ≃ OctantWalk n`,
   - diagonal coordinates + 2-path reflection `Fintype.card (OctantWalk n) = a005700 n`,
   - connected-component / `2k`-gap decomposition of 3-noncrossing perfect matchings.
3. Exact values of `a194091 11 .. a194091 18` via the power-series recurrence.
-/

open OMA.S_oeis_a194091
open scoped BigOperators

namespace OMA.P_oeis_a194091

/-! ### Section 1: Biconnected squaregraphs ↔ connected 3-noncrossing matchings -/

private lemma pm_invol {n : ℕ} (m : PerfectMatching n) (i : Fin (2 * n)) : m.1 (m.1 i) = i :=
  m.2.1 i

private lemma pm_ne {n : ℕ} (m : PerfectMatching n) (i : Fin (2 * n)) : m.1 i ≠ i :=
  m.2.2 i

private lemma pm_injective {n : ℕ} (m : PerfectMatching n) : Function.Injective m.1 := by
  intro x y h
  have := congr_arg m.1 h
  simpa [pm_invol] using this

private lemma extRegion_eq_iff {n : ℕ} (m : PerfectMatching n) (k₁ k₂ : Fin (2 * n)) :
    extRegion m k₁ = extRegion m k₂ ↔
      ∀ u : LeftEndpoint m, (u.1 ≤ k₁ ∧ k₁ < m.1 u.1) ↔ (u.1 ≤ k₂ ∧ k₂ < m.1 u.1) := by
  constructor
  · intro h u
    have hi := congr_fun h u.1
    simp only [extRegion, decide_eq_decide] at hi
    constructor
    · intro h1; exact (hi.mp ⟨u.2, h1.1, h1.2⟩).2
    · intro h2; exact (hi.mpr ⟨u.2, h2.1, h2.2⟩).2
  · intro h
    funext i
    simp only [extRegion, decide_eq_decide]
    constructor
    · rintro ⟨hi, h1, h2⟩
      exact ⟨hi, (h ⟨i, hi⟩).mp ⟨h1, h2⟩⟩
    · rintro ⟨hi, h1, h2⟩
      exact ⟨hi, (h ⟨i, hi⟩).mpr ⟨h1, h2⟩⟩

private lemma biconnected_iff_connected {n : ℕ} (hn : 1 ≤ n) (m : Matching3NC n) :
    IsBiconnectedSquaregraph m ↔ IsConnectedMatching m.1 := by
  classical
  have h2n : 0 < 2 * n := by omega
  let z0 : Fin (2 * n) := ⟨0, h2n⟩
  have hz0_lt : z0 < m.1.1 z0 := by
    have hne : m.1.1 z0 ≠ z0 := pm_ne m.1 z0
    exact lt_of_le_of_ne (Nat.zero_le _) hne.symm
  let c0 : LeftEndpoint m.1 := ⟨z0, hz0_lt⟩
  constructor
  · -- Biconnected → Connected
    intro hbi
    by_contra hnc
    have hne : Nonempty (LeftEndpoint m.1) := ⟨c0⟩
    have hex : ∃ u : LeftEndpoint m.1, ¬ (crossingGraph m.1).Reachable c0 u := by
      by_contra hall
      push Not at hall
      apply hnc
      refine ⟨fun u v => (hall u).symm.trans (hall v)⟩
    rcases hex with ⟨u₀, hu₀⟩
    let D : Set (LeftEndpoint m.1) := {w | (crossingGraph m.1).Reachable u₀ w}
    have hu₀D : u₀ ∈ D := SimpleGraph.Reachable.refl u₀
    have hc0D : c0 ∉ D := fun h => hu₀ h.symm
    let VD : Finset (Fin (2 * n)) :=
      Finset.univ.filter fun x => ∃ w : LeftEndpoint m.1, w ∈ D ∧ (x = w.1 ∨ x = m.1.1 w.1)
    have hVD_ne : VD.Nonempty := ⟨u₀.1, by simp [VD]; exact ⟨u₀, hu₀D, Or.inl rfl⟩⟩
    let a : Fin (2 * n) := VD.min' hVD_ne
    let b : Fin (2 * n) := VD.max' hVD_ne
    have ha_mem : a ∈ VD := Finset.min'_mem VD hVD_ne
    have hb_mem : b ∈ VD := Finset.max'_mem VD hVD_ne
    have hz0_not_VD : z0 ∉ VD := by
      simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      rintro w ⟨hw, h1 | h2⟩
      · have : w = c0 := Subtype.ext h1.symm
        exact hc0D (this ▸ hw)
      · have hlt : w.1 < z0 := h2 ▸ w.2
        exact Nat.not_lt_zero w.1.1 hlt
    have ha_pos : 0 < a.1 := by
      by_contra h0
      have : a = z0 := Fin.ext (by dsimp only [z0]; omega)
      exact hz0_not_VD (this ▸ ha_mem)
    have ha_lt_b : a < b := by
      have ha_mem' := ha_mem
      simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem'
      rcases ha_mem' with ⟨wa, hwaD, ha | ha⟩
      · have hm_mem : m.1.1 wa.1 ∈ VD := by
          simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨wa, hwaD, Or.inr rfl⟩
        rw [ha]
        exact lt_of_lt_of_le wa.2 (Finset.le_max' VD _ hm_mem)
      · have hw_mem : wa.1 ∈ VD := by
          simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨wa, hwaD, Or.inl rfl⟩
        have hle : a ≤ wa.1 := Finset.min'_le VD _ hw_mem
        rw [ha] at hle
        exact absurd hle (not_le_of_gt wa.2)
    let a' : Fin (2 * n) := ⟨a.1 - 1, by omega⟩
    have ha'_ne_b : a' ≠ b := by
      intro h
      have hval := congr_arg Fin.val h
      have hab : a.1 < b.1 := ha_lt_b
      dsimp only [a'] at hval
      omega
    -- Show extRegion m.1 a' = extRegion m.1 b
    have heq : extRegion m.1 a' = extRegion m.1 b := by
      rw [extRegion_eq_iff]
      intro w
      by_cases hwD : w ∈ D
      · have hw1 : w.1 ∈ VD := by
          simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w, hwD, Or.inl rfl⟩
        have hw2 : m.1.1 w.1 ∈ VD := by
          simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w, hwD, Or.inr rfl⟩
        have hle1 : a ≤ w.1 := Finset.min'_le VD _ hw1
        have hle2 : m.1.1 w.1 ≤ b := Finset.le_max' VD _ hw2
        have h1 : ¬ (w.1 ≤ a' ∧ a' < m.1.1 w.1) := by
          intro h; have : w.1.1 ≤ a.1 - 1 := h.1; have : a.1 ≤ w.1.1 := hle1; omega
        have h2 : ¬ (w.1 ≤ b ∧ b < m.1.1 w.1) := by
          intro h; exact not_lt_of_ge hle2 h.2
        exact iff_of_false h1 h2
      · -- w ∉ D: no vertex in VD can equal w.1 or m.1.1 w.1
        have hnot_eq : ∀ x ∈ VD, x ≠ w.1 ∧ x ≠ m.1.1 w.1 := by
          intro x hx
          simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨u, huD, rfl | rfl⟩
          · constructor
            · intro h; exact hwD ((Subtype.ext h : u = w) ▸ huD)
            · intro h
              have : u.1 = m.1.1 w.1 := h
              have : m.1.1 u.1 = w.1 := by rw [this, pm_invol]
              have hlt1 : u.1 < m.1.1 u.1 := u.2
              have hlt2 : w.1 < m.1.1 w.1 := w.2
              omega
          · constructor
            · intro h
              have : u.1 = m.1.1 w.1 := by rw [← h, pm_invol]
              have hlt1 : u.1 < m.1.1 u.1 := u.2
              have hlt2 : w.1 < m.1.1 w.1 := w.2
              omega
            · intro h
              have h1 : u.1 = w.1 := pm_injective m.1 h
              exact hwD ((Subtype.ext h1 : u = w) ▸ huD)
        -- For every u ∈ D, u and w do not cross, so P u := (w.1 < u.1 ∧ u.1 < m.1.1 w.1)
        -- implies both endpoints of u lie in (w.1, m.1.1 w.1), and ¬P u implies neither does.
        let P : LeftEndpoint m.1 → Prop := fun u => w.1 < u.1 ∧ u.1 < m.1.1 w.1
        have hP_dich : ∀ u : LeftEndpoint m.1, u ∈ D →
            (P u → w.1 < u.1 ∧ u.1 < m.1.1 u.1 ∧ m.1.1 u.1 < m.1.1 w.1) ∧
            (¬ P u → (u.1 < w.1 ∨ m.1.1 w.1 < u.1) ∧ (m.1.1 u.1 < w.1 ∨ m.1.1 w.1 < m.1.1 u.1)) := by
          intro u huD
          have hu_ne : u.1 ≠ w.1 ∧ u.1 ≠ m.1.1 w.1 := hnot_eq u.1 (by
            simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, huD, Or.inl rfl⟩)
          have hmu_ne : m.1.1 u.1 ≠ w.1 ∧ m.1.1 u.1 ≠ m.1.1 w.1 := hnot_eq (m.1.1 u.1) (by
            simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, huD, Or.inr rfl⟩)
          have hnadj : ¬ (crossingGraph m.1).Adj u w := fun hadj =>
            hwD (huD.trans hadj.reachable)
          simp only [crossingGraph, not_or, not_and] at hnadj
          have hlt_u : u.1 < m.1.1 u.1 := u.2
          have hlt_w : w.1 < m.1.1 w.1 := w.2
          constructor
          · intro hP
            refine ⟨hP.1, hlt_u, ?_⟩
            by_contra hge
            have hgt : m.1.1 w.1 < m.1.1 u.1 :=
              lt_of_le_of_ne (le_of_not_gt hge) hmu_ne.2.symm
            exact hnadj.2 hP.1 hP.2 hgt
          · intro hnP
            have hu_out : u.1 < w.1 ∨ m.1.1 w.1 < u.1 := by
              by_contra h; push Not at h
              exact hnP ⟨lt_of_le_of_ne h.1 hu_ne.1.symm, lt_of_le_of_ne h.2 hu_ne.2⟩
            refine ⟨hu_out, ?_⟩
            rcases hu_out with h1 | h2
            · by_contra h; push Not at h
              exact hnadj.1 h1 (lt_of_le_of_ne h.1 hmu_ne.1.symm) (lt_of_le_of_ne h.2 hmu_ne.2)
            · exact Or.inr (lt_trans h2 hlt_u)
        have hP_adj : ∀ u v : LeftEndpoint m.1, u ∈ D → (crossingGraph m.1).Adj u v → (P u ↔ P v) := by
          intro u v huD hadj
          have hvD : v ∈ D := huD.trans hadj.reachable
          have hu := hP_dich u huD
          have hv := hP_dich v hvD
          constructor
          · intro hPu
            by_contra hPv
            rcases hu.1 hPu with ⟨h1, _, h3⟩
            rcases hv.2 hPv with ⟨hv1, hv2⟩
            rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hv1 with c1 | c1 <;> rcases hv2 with c2 | c2 <;>
              exact absurd (by omega : False) id
          · intro hPv
            by_contra hPu
            rcases hv.1 hPv with ⟨h1, _, h3⟩
            rcases hu.2 hPu with ⟨hu1, hu2⟩
            rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hu1 with c1 | c1 <;> rcases hu2 with c2 | c2 <;>
              exact absurd (by omega : False) id
        have hP_walk : ∀ {u v : LeftEndpoint m.1}, u ∈ D → (crossingGraph m.1).Walk u v → (P u ↔ P v) := by
          intro u v huD p
          induction p with
          | nil => rfl
          | cons hadj _ ih =>
            exact (hP_adj _ _ huD hadj).trans (ih (huD.trans hadj.reachable))
        have hP_const : ∀ u v : LeftEndpoint m.1, u ∈ D → v ∈ D → (P u ↔ P v) := by
          intro u v huD hvD
          have hreach : (crossingGraph m.1).Reachable u v := huD.symm.trans hvD
          exact hreach.elim fun p => hP_walk huD p
        -- Extract endpoints for a and b
        have ha_ex : ∃ ua ∈ D, a = ua.1 ∨ a = m.1.1 ua.1 := by
          have := ha_mem; simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
        have hb_ex : ∃ ub ∈ D, b = ub.1 ∨ b = m.1.1 ub.1 := by
          have := hb_mem; simp only [VD, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
        rcases ha_ex with ⟨ua, huaD, ha_eq⟩
        rcases hb_ex with ⟨ub, hubD, hb_eq⟩
        have hP_ab : P ua ↔ P ub := hP_const ua ub huaD hubD
        have ha_in_iff : (w.1 < a ∧ a < m.1.1 w.1) ↔ P ua := by
          have hd := hP_dich ua huaD
          constructor
          · intro h; by_contra hnP
            rcases hd.2 hnP with ⟨h1, h2⟩
            rcases ha_eq with ha | ha <;> rw [ha] at h <;> rcases h1 with c | c <;> rcases h2 with d | d <;> omega
          · intro hP
            rcases hd.1 hP with ⟨h1, h2, h3⟩
            rcases ha_eq with ha | ha <;> rw [ha] <;> exact ⟨by omega, by omega⟩
        have hb_in_iff : (w.1 < b ∧ b < m.1.1 w.1) ↔ P ub := by
          have hd := hP_dich ub hubD
          constructor
          · intro h; by_contra hnP
            rcases hd.2 hnP with ⟨h1, h2⟩
            rcases hb_eq with hb | hb <;> rw [hb] at h <;> rcases h1 with c | c <;> rcases h2 with d | d <;> omega
          · intro hP
            rcases hd.1 hP with ⟨h1, h2, h3⟩
            rcases hb_eq with hb | hb <;> rw [hb] <;> exact ⟨by omega, by omega⟩
        have hab_same : (w.1 < a ∧ a < m.1.1 w.1) ↔ (w.1 < b ∧ b < m.1.1 w.1) :=
          ha_in_iff.trans (hP_ab.trans hb_in_iff.symm)
        have ha_ne : a ≠ w.1 ∧ a ≠ m.1.1 w.1 := hnot_eq a ha_mem
        have hb_ne : b ≠ w.1 ∧ b ≠ m.1.1 w.1 := hnot_eq b hb_mem
        have hlt_w : w.1.1 < (m.1.1 w.1).1 := w.2
        have hlt_ab : a.1 < b.1 := ha_lt_b
        have ha1 : a.1 ≠ w.1.1 := fun h => ha_ne.1 (Fin.ext h)
        have ha2 : a.1 ≠ (m.1.1 w.1).1 := fun h => ha_ne.2 (Fin.ext h)
        have hb1 : b.1 ≠ w.1.1 := fun h => hb_ne.1 (Fin.ext h)
        have hb2 : b.1 ≠ (m.1.1 w.1).1 := fun h => hb_ne.2 (Fin.ext h)
        change (w.1.1 ≤ a.1 - 1 ∧ a.1 - 1 < (m.1.1 w.1).1) ↔ (w.1.1 ≤ b.1 ∧ b.1 < (m.1.1 w.1).1)
        have hs : (w.1.1 < a.1 ∧ a.1 < (m.1.1 w.1).1) ↔ (w.1.1 < b.1 ∧ b.1 < (m.1.1 w.1).1) := hab_same
        omega
    exact ha'_ne_b (hbi heq)
  · -- Connected → Biconnected
    intro hconn k₁ k₂ heq
    have hmain : ∀ j₁ j₂ : Fin (2 * n), j₁ < j₂ → extRegion m.1 j₁ = extRegion m.1 j₂ → False := by
      intro k₁ k₂ hlt heq
      have hiff := (extRegion_eq_iff m.1 k₁ k₂).mp heq
      -- Define P u := (k₁ < u.1 ∧ u.1 ≤ k₂)
      let P : LeftEndpoint m.1 → Prop := fun u => k₁ < u.1 ∧ u.1 ≤ k₂
      have hP_both : ∀ u : LeftEndpoint m.1,
          (P u → k₁ < u.1 ∧ u.1 < m.1.1 u.1 ∧ m.1.1 u.1 ≤ k₂) ∧
          (¬ P u → (u.1 ≤ k₁ ∨ k₂ < u.1) ∧ (m.1.1 u.1 ≤ k₁ ∨ k₂ < m.1.1 u.1)) := by
        intro u
        have hu := hiff u
        have hlt_u : u.1.1 < (m.1.1 u.1).1 := u.2
        have hlt_k : k₁.1 < k₂.1 := hlt
        constructor
        · intro hP
          have h1 : k₁.1 < u.1.1 := hP.1
          have h2 : u.1.1 ≤ k₂.1 := hP.2
          have hn1 : ¬ (u.1 ≤ k₁ ∧ k₁ < m.1.1 u.1) := by intro h; exact not_lt_of_ge h.1 hP.1
          have hn2 : ¬ (u.1 ≤ k₂ ∧ k₂ < m.1.1 u.1) := fun h => hn1 (hu.mpr h)
          have h3 : (m.1.1 u.1).1 ≤ k₂.1 := by
            by_contra hgt; exact hn2 ⟨hP.2, lt_of_not_ge hgt⟩
          exact ⟨hP.1, u.2, h3⟩
        · intro hnP
          have hu_out : u.1 ≤ k₁ ∨ k₂ < u.1 := by
            by_contra h; push Not at h; exact hnP ⟨h.1, h.2⟩
          refine ⟨hu_out, ?_⟩
          rcases hu_out with h1 | h2
          · by_contra h; push Not at h
            have hleft : u.1 ≤ k₁ ∧ k₁ < m.1.1 u.1 := ⟨h1, h.1⟩
            have hright := hu.mp hleft
            exact not_lt_of_ge h.2 hright.2
          · exact Or.inr (lt_trans h2 u.2)
      have hP_adj : ∀ u v : LeftEndpoint m.1, (crossingGraph m.1).Adj u v → (P u ↔ P v) := by
        intro u v hadj
        have hu := hP_both u
        have hv := hP_both v
        constructor
        · intro hPu; by_contra hPv
          rcases hu.1 hPu with ⟨h1, _, h3⟩
          rcases hv.2 hPv with ⟨hv1, hv2⟩
          rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hv1 with c1 | c1 <;> rcases hv2 with c2 | c2 <;>
            exact absurd (by omega : False) id
        · intro hPv; by_contra hPu
          rcases hv.1 hPv with ⟨h1, _, h3⟩
          rcases hu.2 hPu with ⟨hu1, hu2⟩
          rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hu1 with c1 | c1 <;> rcases hu2 with c2 | c2 <;>
            exact absurd (by omega : False) id
      have hP_walk : ∀ {u v : LeftEndpoint m.1}, (crossingGraph m.1).Walk u v → (P u ↔ P v) := by
        intro u v p
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hP_adj _ _ hadj).trans ih
      -- Find u_in with P u_in (the chord containing k₂) and u_out with ¬ P u_out (the chord containing k₁)
      have hex_in : ∃ u : LeftEndpoint m.1, P u := by
        by_cases h : k₂ < m.1.1 k₂
        · exact ⟨⟨k₂, h⟩, ⟨hlt, le_rfl⟩⟩
        · have hm_lt : m.1.1 k₂ < k₂ := lt_of_le_of_ne (le_of_not_gt h) (pm_ne m.1 k₂)
          have hm_left : m.1.1 k₂ < m.1.1 (m.1.1 k₂) := by rw [pm_invol]; exact hm_lt
          let u : LeftEndpoint m.1 := ⟨m.1.1 k₂, hm_left⟩
          by_contra hno
          have hnP : ¬ P u := fun hP => hno ⟨u, hP⟩
          rcases (hP_both u).2 hnP with ⟨_, hm_out⟩
          have hmu : m.1.1 u.1 = k₂ := pm_invol m.1 k₂
          rw [hmu] at hm_out
          rcases hm_out with h1 | h2
          · exact not_lt_of_ge h1 hlt
          · exact lt_irrefl _ h2
      have hex_out : ∃ v : LeftEndpoint m.1, ¬ P v := by
        by_cases h : k₁ < m.1.1 k₁
        · exact ⟨⟨k₁, h⟩, fun hP => lt_irrefl _ hP.1⟩
        · have hm_lt : m.1.1 k₁ < k₁ := lt_of_le_of_ne (le_of_not_gt h) (pm_ne m.1 k₁)
          have hm_left : m.1.1 k₁ < m.1.1 (m.1.1 k₁) := by rw [pm_invol]; exact hm_lt
          exact ⟨⟨m.1.1 k₁, hm_left⟩, fun hP => lt_irrefl _ (lt_trans hP.1 hm_lt)⟩
      rcases hex_in with ⟨u, hPu⟩
      rcases hex_out with ⟨v, hPv⟩
      exact hPv ((hconn.preconnected u v).elim hP_walk |>.mp hPu)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hmain k₁ k₂ hlt heq
    · exact hmain k₂ k₁ hlt heq.symm

private theorem clause1 : ∀ n : ℕ, 1 ≤ n → a194091 n = connectedMatchingCount n := by
  intro n hn
  have hne : n ≠ 0 := by omega
  simp only [a194091, if_neg hne, connectedMatchingCount]
  exact Nat.card_congr
    { toFun := fun ⟨m, hm⟩ => ⟨m, (biconnected_iff_connected hn m).mp hm⟩
      invFun := fun ⟨m, hm⟩ => ⟨m, (biconnected_iff_connected hn m).mpr hm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Section 2: 2-row RSK bijection `Matching3NC n ≃ OctantWalk n` -/

private inductive Step : Type
  | U1 | D1 | U2 | D2
  deriving DecidableEq

private instance : Fintype Step where
  elems := {.U1, .D1, .U2, .D2}
  complete s := by cases s <;> simp

private def stepDelta : Step → ℤ × ℤ
  | .U1 => (1, 0)
  | .D1 => (-1, 0)
  | .U2 => (0, 1)
  | .D2 => (0, -1)

private def walkPos {n : ℕ} (w : Fin (2 * n) → Step) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 =>
      if h : t < 2 * n then
        let p := walkPos w t
        let d := stepDelta (w ⟨t, h⟩)
        (p.1 + d.1, p.2 + d.2)
      else walkPos w t

private def IsOctantWalk {n : ℕ} (w : Fin (2 * n) → Step) : Prop :=
  (∀ t ≤ 2 * n, 0 ≤ (walkPos w t).2 ∧ (walkPos w t).2 ≤ (walkPos w t).1) ∧
  walkPos w (2 * n) = (0, 0)

private abbrev OctantWalk (n : ℕ) : Type :=
  {w : Fin (2 * n) → Step // IsOctantWalk w}

private lemma mem_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : a ∈ l := by
  rcases List.getLast?_eq_some_iff.mp h with ⟨xs, rfl⟩; simp

-- Strict row-1 insertion and reverse-bump on `List ℕ`
private def r1Insert (a : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([a], none)
  | x :: xs =>
      if a < x then (a :: xs, some x)
      else
        let p := r1Insert a xs
        (x :: p.1, p.2)

private def r1RevBump (b : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([], none)
  | x :: xs =>
      if x < b then
        match r1RevBump b xs with
        | (xs', some a) => (x :: xs', some a)
        | (_, none) => (b :: xs, some x)
      else (x :: xs, none)

private lemma r1Insert_none_iff (a : ℕ) (l : List ℕ) :
    (r1Insert a l).2 = none ↔ ∀ x ∈ l, x ≤ a := by
  induction l with
  | nil => simp [r1Insert]
  | cons x xs ih =>
    simp only [r1Insert]
    split_ifs with h
    · constructor
      · intro h0; cases h0
      · intro hall; exact absurd (hall x (by simp)) (not_le_of_gt h)
    · simp only [ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h2 => ⟨le_of_not_gt h, h2⟩, fun h2 => h2.2⟩

private lemma r1Insert_none_eq (a : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ a) :
    r1Insert a l = (l ++ [a], none) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ (a < x) := not_lt_of_ge (h x (by simp))
    simp only [r1Insert, if_neg hx]
    rw [ih (fun y hy => h y (by simp [hy]))]
    rfl

private lemma r1Insert_some_props (a : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (ha : a ∉ l)
    {l' : List ℕ} {b : ℕ} (heq : r1Insert a l = (l', some b)) :
    l'.Pairwise (· < ·) ∧ l'.length = l.length ∧ a < b ∧ b ∈ l ∧
    (∀ x, x ∈ l' ↔ x = a ∨ (x ∈ l ∧ x ≠ b)) ∧
    (∀ i (hi : i < l.length) (hi' : i < l'.length), l'[i]'hi' ≤ l[i]'hi) ∧
    (∃ k : ℕ, ∃ hk : k < l.length, ∃ hk' : k < l'.length,
      l[k]'hk = b ∧ l'[k]'hk' = a ∧
      (∀ i (hi : i < l.length) (hi' : i < l'.length), i ≠ k → l'[i]'hi' = l[i]'hi)) := by
  induction l generalizing l' with
  | nil => simp [r1Insert] at heq
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [r1Insert] at heq
    split_ifs at heq with hax
    · simp only [Prod.mk.injEq, Option.some.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨?_, rfl, hax, by simp, ?_, ?_, ⟨0, by simp, by simp, rfl, rfl, ?_⟩⟩
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => lt_trans hax (hl.1 y hy), hl.2⟩
      · intro y
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr hy, ne_of_gt (hl.1 y hy)⟩
        · rintro (rfl | ⟨rfl | hy, hne⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr hy
      · intro i hi hi'
        cases i with
        | zero => exact le_of_lt hax
        | succ j => exact le_rfl
      · intro i hi hi' hne
        cases i with
        | zero => exact absurd rfl hne
        | succ j => rfl
    · have hxa : x < a := lt_of_le_of_ne (le_of_not_gt hax) (fun h => ha (by simp [h]))
      cases hrec : r1Insert a xs with
      | mk xs' ob =>
        rw [hrec] at heq
        injection heq with hl' hob
        subst hl' hob
        have ha_xs : a ∉ xs := fun h => ha (by simp [h])
        rcases ih hl.2 ha_xs hrec with ⟨hpw, hlen, hab, hb_xs, hmem, hle, k, hk, hk', hkb, hka, hoth⟩
        refine ⟨?_, by simp [hlen], hab, by simp [hb_xs], ?_, ?_, ⟨k + 1, by simp [hk], by simp [hk'], hkb, hka, ?_⟩⟩
        · rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, hpw⟩
          rcases (hmem y).mp hy with rfl | ⟨hy_xs, _⟩
          · exact hxa
          · exact hl.1 y hy_xs
        · intro y
          simp only [List.mem_cons, hmem]
          constructor
          · rintro (rfl | rfl | ⟨hy, hne⟩)
            · exact Or.inr ⟨Or.inl rfl, ne_of_lt (lt_trans hxa hab)⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨Or.inr hy, hne⟩
          · rintro (rfl | ⟨rfl | hy, hne⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hy, hne⟩)
        · intro i hi hi'
          cases i with
          | zero => exact le_rfl
          | succ j => exact hle j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
        · intro i hi hi' hne
          cases i with
          | zero => rfl
          | succ j => exact hoth j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi') (fun h => hne (by omega))

private lemma r1RevBump_none_iff (b : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (r1RevBump b l).2 = none ↔ ∀ x ∈ l, b ≤ x := by
  induction l with
  | nil => simp [r1RevBump]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [r1RevBump]
    split_ifs with hxb
    · cases hrec : r1RevBump b xs with
      | mk xs' oa =>
        cases oa with
        | none =>
          constructor
          · intro h0; cases h0
          · intro hall; exact absurd (hall x (by simp)) (not_le_of_gt hxb)
        | some a =>
          constructor
          · intro h0; cases h0
          · intro hall; exact absurd (hall x (by simp)) (not_le_of_gt hxb)
    · have hbx : b ≤ x := le_of_not_gt hxb
      exact ⟨fun _ y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hbx
        · exact le_of_lt (lt_of_le_of_lt hbx (hl.1 y hy)), fun _ => rfl⟩

private lemma r1RevBump_some_props (b : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (hb : b ∉ l)
    {l' : List ℕ} {a : ℕ} (heq : r1RevBump b l = (l', some a)) :
    l'.Pairwise (· < ·) ∧ l'.length = l.length ∧ a < b ∧ a ∈ l ∧
    (∀ x, x ∈ l' ↔ x = b ∨ (x ∈ l ∧ x ≠ a)) ∧
    (∀ i (hi : i < l.length) (hi' : i < l'.length), l[i]'hi ≤ l'[i]'hi') ∧
    (∃ k : ℕ, ∃ hk : k < l.length, ∃ hk' : k < l'.length,
      l[k]'hk = a ∧ l'[k]'hk' = b ∧
      (∀ i (hi : i < l.length) (hi' : i < l'.length), i ≠ k → l'[i]'hi' = l[i]'hi) ∧
      (∀ i (hi : i < l.length), k < i → b < l[i]'hi)) := by
  induction l generalizing l' with
  | nil => simp [r1RevBump] at heq
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [r1RevBump] at heq
    split_ifs at heq with hxb
    · cases hrec : r1RevBump b xs with
      | mk xs' oa =>
        rw [hrec] at heq
        cases oa with
        | none =>
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hxs_ge : ∀ y ∈ xs, b ≤ y :=
            (r1RevBump_none_iff b xs hl.2).mp (by rw [hrec])
          have hxs_gt : ∀ y ∈ xs, b < y := fun y hy =>
            lt_of_le_of_ne (hxs_ge y hy) (fun h => hb (by simp [h, hy]))
          refine ⟨?_, rfl, hxb, by simp, ?_, ?_, ⟨0, by simp, by simp, rfl, rfl, ?_, ?_⟩⟩
          · rw [List.pairwise_cons]; exact ⟨hxs_gt, hl.2⟩
          · intro y
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | hy)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hy, ne_of_gt (hl.1 y hy)⟩
            · rintro (rfl | ⟨rfl | hy, hne⟩)
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr hy
          · intro i hi hi'
            cases i with
            | zero => exact le_of_lt hxb
            | succ j => exact le_rfl
          · intro i hi hi' hne
            cases i with
            | zero => exact absurd rfl hne
            | succ j => rfl
          · intro i hi hpos
            cases i with
            | zero => omega
            | succ j => exact hxs_gt _ (List.getElem_mem _)
        | some a' =>
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hb_xs : b ∉ xs := fun h => hb (by simp [h])
          rcases ih hl.2 hb_xs hrec with ⟨hpw, hlen, hab, ha_xs, hmem, hle, k, hk, hk', hka, hkb, hoth, hgt⟩
          refine ⟨?_, by simp [hlen], hab, by simp [ha_xs], ?_, ?_, ⟨k + 1, by simp [hk], by simp [hk'], hka, hkb, ?_, ?_⟩⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hpw⟩
            rcases (hmem y).mp hy with rfl | ⟨hy_xs, _⟩
            · exact hxb
            · exact hl.1 y hy_xs
          · intro y
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | rfl | ⟨hy, hne⟩)
              · exact Or.inr ⟨Or.inl rfl, ne_of_lt (hl.1 _ ha_xs)⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hy, hne⟩
            · rintro (rfl | ⟨rfl | hy, hne⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hy, hne⟩)
          · intro i hi hi'
            cases i with
            | zero => exact le_rfl
            | succ j => exact hle j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
          · intro i hi hi' hne
            cases i with
            | zero => rfl
            | succ j => exact hoth j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi') (fun h => hne (by omega))
          · intro i hi hpos
            cases i with
            | zero => omega
            | succ j => exact hgt j (Nat.lt_of_succ_lt_succ hi) (by omega)
    · simp at heq

private lemma r1RevBump_of_r1Insert (a : ℕ) (l l' : List ℕ) (b : ℕ)
    (hl : l.Pairwise (· < ·)) (heq : r1Insert a l = (l', some b)) :
    r1RevBump b l' = (l, some a) := by
  induction l generalizing l' with
  | nil => simp [r1Insert] at heq
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [r1Insert] at heq
    split_ifs at heq with hax
    · simp only [Prod.mk.injEq, Option.some.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hnone : (r1RevBump x xs).2 = none :=
        (r1RevBump_none_iff x xs hl.2).mpr (fun y hy => le_of_lt (hl.1 y hy))
      simp only [r1RevBump, if_pos hax]
      cases hrec : r1RevBump x xs with
      | mk xs' oa =>
        rw [hrec] at hnone
        cases oa with
        | none => rfl
        | some _ => cases hnone
    · cases hrec : r1Insert a xs with
      | mk xs' ob =>
        rw [hrec] at heq
        injection heq with hl' hob
        subst hl' hob
        have hb_mem : b ∈ xs := by
          have : ∃ y ∈ xs, y = b := by
            clear ih hl
            induction xs generalizing xs' with
            | nil => simp [r1Insert] at hrec
            | cons z zs ih2 =>
              simp only [r1Insert] at hrec
              split_ifs at hrec with haz
              · simp only [Prod.mk.injEq, Option.some.injEq] at hrec
                exact ⟨z, by simp, hrec.2⟩
              · cases hr2 : r1Insert a zs with
                | mk zs' ob2 =>
                  rw [hr2] at hrec; injection hrec with _ hob2; subst hob2
                  rcases ih2 zs' hr2 with ⟨y, hy, rfl⟩
                  exact ⟨y, by simp [hy], rfl⟩
          rcases this with ⟨y, hy, rfl⟩; exact hy
        have hxb : x < b := hl.1 b hb_mem
        simp only [r1RevBump, if_pos hxb, ih xs' hl.2 hrec]

private lemma r1Insert_of_r1RevBump (b : ℕ) (l l' : List ℕ) (a : ℕ)
    (hl : l.Pairwise (· < ·)) (heq : r1RevBump b l = (l', some a)) :
    r1Insert a l' = (l, some b) := by
  induction l generalizing l' with
  | nil => simp [r1RevBump] at heq
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    simp only [r1RevBump] at heq
    split_ifs at heq with hxb
    · cases hrec : r1RevBump b xs with
      | mk xs' oa =>
        rw [hrec] at heq
        cases oa with
        | none =>
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          simp only [r1Insert, if_pos hxb]
        | some a' =>
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have ha_mem : a' ∈ xs := by
            have hb_not_eq : ∀ y, r1RevBump b xs = (xs', some y) → y ∈ xs := by
              clear ih hl hrec
              induction xs generalizing xs' with
              | nil => intro _ h; simp [r1RevBump] at h
              | cons z zs ih2 =>
                intro y hy
                simp only [r1RevBump] at hy
                split_ifs at hy with hzb
                · cases hr2 : r1RevBump b zs with
                  | mk zs' oa2 =>
                    rw [hr2] at hy
                    cases oa2 with
                    | none =>
                      simp only [Prod.mk.injEq, Option.some.injEq] at hy
                      rcases hy with ⟨_, rfl⟩; simp
                    | some y2 =>
                      simp only [Prod.mk.injEq, Option.some.injEq] at hy
                      rcases hy with ⟨_, rfl⟩
                      exact List.mem_cons_of_mem _ (ih2 zs' y2 hr2)
                · simp at hy
            exact hb_not_eq a' hrec
          have hxa : ¬ (a' < x) := not_lt_of_gt (hl.1 a' ha_mem)
          simp only [r1Insert, if_neg hxa, ih xs' hl.2 hrec]
    · simp at heq

-- 2-row tableau state
private structure Tab where
  r1 : List ℕ
  r2 : List ℕ
  deriving DecidableEq

private def Tab.WF (T : Tab) : Prop :=
  T.r1.Pairwise (· < ·) ∧ T.r2.Pairwise (· < ·) ∧ T.r2.length ≤ T.r1.length ∧
    ∀ i (hi2 : i < T.r2.length) (hi1 : i < T.r1.length), T.r1[i]'hi1 < T.r2[i]'hi2

private lemma list_pairwise_lt_concat {l : List ℕ} {a : ℕ}
    (hl : l.Pairwise (· < ·)) (ha : ∀ x ∈ l, x < a) :
    (l ++ [a]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  exact ⟨hl, by simp, fun x hx y hy => by simp at hy; subst hy; exact ha x hx⟩

private lemma list_pairwise_lt_dropLast {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    l.dropLast.Pairwise (· < ·) :=
  hl.sublist (List.dropLast_sublist l)

-- Backward (left-to-right) step from an OctantWalk: v = 0, 1, ..., 2n - 1
private def bwdStep (T : Tab) (v : ℕ) (s : Step) : Tab × Option ℕ :=
  match s with
  | .U1 => (⟨T.r1 ++ [v], T.r2⟩, none)
  | .U2 => (⟨T.r1, T.r2 ++ [v]⟩, none)
  | .D1 => (⟨T.r1.dropLast, T.r2⟩, T.r1.getLast?)
  | .D2 =>
      match T.r2.getLast? with
      | none => (T, none)
      | some b =>
          let p := r1RevBump b T.r1
          (⟨p.1, T.r2.dropLast⟩, p.2)

-- Forward (right-to-left) step from a Matching: v = 2n - 1 down to 0
private def fwdStep {n : ℕ} (m : PerfectMatching n) (T : Tab) (v : Fin (2 * n)) : Tab × Step :=
  if m.1 v < v then
    let a := (m.1 v).1
    match r1Insert a T.r1 with
    | (r1', none) => (⟨r1', T.r2⟩, .D1)
    | (r1', some b) => (⟨r1', T.r2 ++ [b]⟩, .D2)
  else
    if T.r1.getLast? = some v.1 then
      (⟨T.r1.dropLast, T.r2⟩, .U1)
    else
      (⟨T.r1, T.r2.dropLast⟩, .U2)

-- Run backward from t = 0 to t = k ≤ 2n
private def bwdRun {n : ℕ} (w : Fin (2 * n) → Step) :
    (k : ℕ) → Tab × (ℕ → Option ℕ)
  | 0 => (⟨[], []⟩, fun _ => none)
  | k + 1 =>
      let prev := bwdRun w k
      if h : k < 2 * n then
        let res := bwdStep prev.1 k (w ⟨k, h⟩)
        let f' := match res.2 with
          | none => prev.2
          | some a => fun x => if x = k then some a else if x = a then some k else prev.2 x
        (res.1, f')
      else prev

-- Run forward from v = 2n - 1 down to v = k (processing all vertices j with k ≤ j < 2n)
private def fwdRun {n : ℕ} (m : PerfectMatching n) :
    (rem : ℕ) → Tab × (Fin (2 * n) → Step)
  | 0 => (⟨[], []⟩, fun _ => .U1)
  | rem + 1 =>
      let prev := fwdRun m rem
      let idx := 2 * n - 1 - rem
      if h : idx < 2 * n then
        let v : Fin (2 * n) := ⟨idx, h⟩
        let res := fwdStep m prev.1 v
        (res.1, fun i => if i = v then res.2 else prev.2 i)
      else prev

-- Key invariants for bwdRun on an OctantWalk
private lemma bwdRun_invariants {n : ℕ} (w : OctantWalk n) :
    ∀ k ≤ 2 * n,
      let st := bwdRun w.1 k
      let T := st.1
      let f := st.2
      T.WF ∧
      (T.r1.length : ℤ) = (walkPos w.1 k).1 ∧
      (T.r2.length : ℤ) = (walkPos w.1 k).2 ∧
      (∀ x ∈ T.r1, x < k) ∧ (∀ x ∈ T.r2, x < k) ∧
      (∀ x, ¬ (x ∈ T.r1 ∧ x ∈ T.r2)) ∧
      (∀ x < k, (x ∈ T.r1 ∨ x ∈ T.r2) ↔ f x = none) ∧
      (∀ x ≥ k, f x = none) ∧
      (∀ x y, f x = some y → x < k ∧ y < k ∧ x ≠ y ∧ f y = some x) := by
  intro k hk
  induction k with
  | zero =>
    simp [bwdRun, walkPos, Tab.WF]
  | succ k ih =>
    have hk_lt : k < 2 * n := by omega
    rcases ih (by omega) with ⟨hWF, hlen1, hlen2, hlt1, hlt2, hdisj, hunm, hge, hsym⟩
    rcases hWF with ⟨hpw1, hpw2, hle21, hcol⟩
    have hpos_next := w.2.1 (k + 1) hk
    have hpos_step : walkPos w.1 (k + 1) =
        let p := walkPos w.1 k
        let d := stepDelta (w.1 ⟨k, hk_lt⟩)
        (p.1 + d.1, p.2 + d.2) := by
      simp only [walkPos, dif_pos hk_lt]
    set T := (bwdRun w.1 k).1
    set f := (bwdRun w.1 k).2
    change let st := bwdRun w.1 (k + 1); _
    simp only [bwdRun, dif_pos hk_lt]
    cases hs : w.1 ⟨k, hk_lt⟩
    · -- U1: append k to r1
      simp only [bwdStep]
      rw [hpos_step, hs] at hpos_next ⊢
      simp only [stepDelta] at hpos_next ⊢
      refine ⟨⟨list_pairwise_lt_concat hpw1 hlt1, hpw2, by simp; omega, ?_⟩,
        by simp; omega, by simpa using hlen2, ?_, fun x hx => Nat.lt_succ_of_lt (hlt2 x hx), ?_, ?_, ?_, ?_⟩
      · intro i hi2 hi1'
        have hi1 : i < T.r1.length := Nat.lt_of_lt_of_le hi2 hle21
        rw [List.getElem_append_left hi1]
        exact hcol i hi2 hi1
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact Nat.lt_succ_of_lt (hlt1 x hx)
        · omega
      · intro x ⟨hx1, hx2⟩
        simp only [List.mem_append, List.mem_singleton] at hx1
        rcases hx1 with hx1 | hx1
        · exact hdisj x ⟨hx1, hx2⟩
        · rw [hx1] at hx2; exact lt_irrefl _ (hlt2 k hx2)
      · intro x hx
        simp only [List.mem_append, List.mem_singleton]
        by_cases hxk : x = k
        · rw [hxk]; simp only [or_true, true_or, true_iff]; exact hge k le_rfl
        · have hxlt : x < k := by omega
          have := hunm x hxlt
          tauto
      · intro x hx; exact hge x (by omega)
      · intro x y hxy
        rcases hsym x y hxy with ⟨h1, h2, h3, h4⟩
        exact ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · -- D1: pop last of r1 and pair with k
      simp only [bwdStep]
      rw [hpos_step, hs] at hpos_next ⊢
      simp only [stepDelta] at hpos_next ⊢
      have hr1_ne : T.r1 ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1; omega
      have hlen_gt : T.r2.length < T.r1.length := by omega
      have hlast : T.r1.getLast? = some (T.r1.getLast hr1_ne) := List.getLast?_eq_some_getLast hr1_ne
      set a := T.r1.getLast hr1_ne
      have ha_mem : a ∈ T.r1 := List.getLast_mem hr1_ne
      have ha_lt : a < k := hlt1 a ha_mem
      have hr1_eq : T.r1 = T.r1.dropLast ++ [a] := (List.dropLast_append_getLast hr1_ne).symm
      have ha_not_dl : a ∉ T.r1.dropLast := by
        intro hmem
        have hpw' := hpw1
        rw [hr1_eq, List.pairwise_append] at hpw'
        exact lt_irrefl a (hpw'.2.2 a hmem a (by simp))
      rw [hlast]
      refine ⟨⟨list_pairwise_lt_dropLast hpw1, hpw2, by simp; omega, ?_⟩,
        by simp; omega, by simpa using hlen2, ?_, fun x hx => Nat.lt_succ_of_lt (hlt2 x hx), ?_, ?_, ?_, ?_⟩
      · intro i hi2 hi1'
        dsimp only at hi2 hi1' ⊢
        rw [List.getElem_dropLast hi1']
        exact hcol i hi2 (Nat.lt_of_lt_of_le hi2 hle21)
      · intro x hx
        exact Nat.lt_succ_of_lt (hlt1 x (List.dropLast_subset _ hx))
      · intro x ⟨hx1, hx2⟩
        exact hdisj x ⟨List.dropLast_subset _ hx1, hx2⟩
      · intro x hx
        by_cases hxk : x = k
        · rw [hxk]; simp only [if_pos rfl]
          constructor
          · rintro (h1 | h2)
            · exact absurd (hlt1 k (List.dropLast_subset _ h1)) (lt_irrefl _)
            · exact absurd (hlt2 k h2) (lt_irrefl _)
          · intro h; cases h
        · by_cases hxa : x = a
          · rw [hxa]
            simp only [if_neg (ne_of_lt ha_lt), ↓reduceIte]
            constructor
            · rintro (h1 | h2)
              · exact absurd h1 ha_not_dl
              · exact absurd ⟨ha_mem, h2⟩ (hdisj a)
            · intro h; cases h
          · simp only [if_neg hxk, if_neg hxa]
            have hxlt : x < k := by omega
            have hmem1 : x ∈ T.r1.dropLast ↔ x ∈ T.r1 := by
              conv_rhs => rw [hr1_eq]
              simp [hxa]
            rw [hmem1]; exact hunm x hxlt
      · intro x hx
        have hxk : x ≠ k := by omega
        have hxa : x ≠ a := by omega
        simp only [if_neg hxk, if_neg hxa]
        exact hge x (by omega)
      · intro x y hxy
        by_cases hxk : x = k
        · rw [hxk] at hxy ⊢
          simp only [if_pos rfl] at hxy
          injection hxy with hya; rw [← hya]
          refine ⟨Nat.lt_succ_self k, Nat.lt_succ_of_lt ha_lt, ne_of_gt ha_lt, ?_⟩
          simp [ne_of_lt ha_lt]
        · by_cases hxa : x = a
          · rw [hxa] at hxy ⊢
            simp only [if_neg (ne_of_lt ha_lt), ↓reduceIte] at hxy
            injection hxy with hyk; rw [← hyk]
            refine ⟨Nat.lt_succ_of_lt ha_lt, Nat.lt_succ_self k, ne_of_lt ha_lt, ?_⟩
            simp
          · simp only [if_neg hxk, if_neg hxa] at hxy
            rcases hsym x y hxy with ⟨h1, h2, h3, h4⟩
            have hyk : y ≠ k := by omega
            have hya : y ≠ a := by
              intro h; rw [h] at h4
              have := (hunm a ha_lt).mp (Or.inl ha_mem)
              rw [h4] at this; cases this
            refine ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, h3, ?_⟩
            simp only [if_neg hyk, if_neg hya]; exact h4
    · -- U2: append k to r2
      simp only [bwdStep]
      rw [hpos_step, hs] at hpos_next ⊢
      simp only [stepDelta] at hpos_next ⊢
      have hlen_lt : T.r2.length < T.r1.length := by omega
      refine ⟨⟨hpw1, list_pairwise_lt_concat hpw2 hlt2, by simp; omega, ?_⟩,
        by simpa using hlen1, by simp; omega, fun x hx => Nat.lt_succ_of_lt (hlt1 x hx), ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi2 hi1
        dsimp only at hi2 hi1 ⊢
        simp only [List.length_append, List.length_singleton] at hi2
        by_cases hil : i < T.r2.length
        · rw [List.getElem_append_left hil]
          exact hcol i hil hi1
        · have hieq : i = T.r2.length := by omega
          subst hieq
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          exact hlt1 _ (List.getElem_mem _)
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact Nat.lt_succ_of_lt (hlt2 x hx)
        · omega
      · intro x ⟨hx1, hx2⟩
        simp only [List.mem_append, List.mem_singleton] at hx2
        rcases hx2 with hx2 | hx2
        · exact hdisj x ⟨hx1, hx2⟩
        · rw [hx2] at hx1; exact lt_irrefl _ (hlt1 k hx1)
      · intro x hx
        simp only [List.mem_append, List.mem_singleton]
        by_cases hxk : x = k
        · rw [hxk]; simp only [or_true, true_iff]; exact hge k le_rfl
        · have hxlt : x < k := by omega
          have := hunm x hxlt
          tauto
      · intro x hx; exact hge x (by omega)
      · intro x y hxy
        rcases hsym x y hxy with ⟨h1, h2, h3, h4⟩
        exact ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · -- D2: pop last b of r2, reverse-bump b into r1 -> a, pair a with k
      simp only [bwdStep]
      rw [hpos_step, hs] at hpos_next ⊢
      simp only [stepDelta] at hpos_next ⊢
      have hr2_ne : T.r2 ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2; omega
      have hlast : T.r2.getLast? = some (T.r2.getLast hr2_ne) := List.getLast?_eq_some_getLast hr2_ne
      set b := T.r2.getLast hr2_ne
      have hb_mem2 : b ∈ T.r2 := List.getLast_mem hr2_ne
      have hb_not1 : b ∉ T.r1 := fun h => hdisj b ⟨h, hb_mem2⟩
      have hr2_eq : T.r2 = T.r2.dropLast ++ [b] := (List.dropLast_append_getLast hr2_ne).symm
      have hb_not_dl : b ∉ T.r2.dropLast := by
        intro hmem
        have hpw' := hpw2
        rw [hr2_eq, List.pairwise_append] at hpw'
        exact lt_irrefl b (hpw'.2.2 b hmem b (by simp))
      have hidx_lt : T.r2.length - 1 < T.r2.length := Nat.sub_lt (List.length_pos_of_ne_nil hr2_ne) Nat.one_pos
      have hb_eq_get : T.r2[T.r2.length - 1]'hidx_lt = b := (List.getLast_eq_getElem hr2_ne).symm
      have hcol_last : T.r1[T.r2.length - 1]'(Nat.lt_of_lt_of_le hidx_lt hle21) < b := by
        rw [← hb_eq_get]; exact hcol _ hidx_lt _
      have hrb_ne_none : (r1RevBump b T.r1).2 ≠ none := by
        intro hnone
        have hall := (r1RevBump_none_iff b T.r1 hpw1).mp hnone
        exact not_le_of_gt hcol_last (hall _ (List.getElem_mem _))
      cases hrb : r1RevBump b T.r1 with
      | mk r1' oa =>
        rw [hrb] at hrb_ne_none
        cases oa with
        | none => exact absurd rfl hrb_ne_none
        | some a =>
          rw [hlast]
          dsimp only
          rw [hrb]
          rcases r1RevBump_some_props b T.r1 hpw1 hb_not1 hrb with
            ⟨hpw1', hlen1', hab, ha_mem1, hmem1', hle1', idx, hidx, hidx', hidx_a, hidx_b, hoth, hgt⟩
          have ha_lt : a < k := hlt1 a ha_mem1
          have hb_lt : b < k := hlt2 b hb_mem2
          have hidx_ge : T.r2.length - 1 ≤ idx := by
            by_contra hlt_i
            have := hgt (T.r2.length - 1) (Nat.lt_of_lt_of_le hidx_lt hle21) (by omega)
            exact lt_irrefl _ (lt_trans hcol_last this)
          refine ⟨⟨hpw1', list_pairwise_lt_dropLast hpw2, by simp [hlen1']; omega, ?_⟩,
            by simp [hlen1']; omega, by simp; omega, ?_,
            fun x hx => Nat.lt_succ_of_lt (hlt2 x (List.dropLast_subset _ hx)), ?_, ?_, ?_, ?_⟩
          · intro i hi2 hi1'
            dsimp only at hi2 hi1' ⊢
            have hi_lt : i < T.r2.length - 1 := by simp at hi2; exact hi2
            have hi_neq : i ≠ idx := by omega
            have h1 : r1'[i]'hi1' = T.r1[i]'(Nat.lt_of_lt_of_le (by omega) hle21) :=
              hoth i (Nat.lt_of_lt_of_le (by omega) hle21) hi1' hi_neq
            have h2 : T.r2.dropLast[i]'hi2 = T.r2[i]'(by omega) := List.getElem_dropLast hi2
            rw [h1, h2]; exact hcol i (by omega) (Nat.lt_of_lt_of_le (by omega) hle21)
          · intro x hx
            rcases (hmem1' x).mp hx with rfl | ⟨hx1, _⟩
            · exact Nat.lt_succ_of_lt hb_lt
            · exact Nat.lt_succ_of_lt (hlt1 x hx1)
          · intro x ⟨hx1, hx2⟩
            rcases (hmem1' x).mp hx1 with rfl | ⟨hx1', _⟩
            · exact hb_not_dl hx2
            · exact hdisj x ⟨hx1', List.dropLast_subset _ hx2⟩
          · intro x hx
            by_cases hxk : x = k
            · rw [hxk]; simp only [if_pos rfl]
              constructor
              · rintro (h1 | h2)
                · rcases (hmem1' k).mp h1 with hkb | ⟨hk1, _⟩
                  · omega
                  · exact absurd (hlt1 k hk1) (lt_irrefl _)
                · exact absurd (hlt2 k (List.dropLast_subset _ h2)) (lt_irrefl _)
              · intro h; cases h
            · by_cases hxa : x = a
              · rw [hxa]
                simp only [if_neg (ne_of_lt ha_lt), ↓reduceIte]
                constructor
                · rintro (h1 | h2)
                  · rcases (hmem1' a).mp h1 with hba | ⟨_, hne⟩
                    · exfalso; exact lt_irrefl a (hba ▸ hab)
                    · exact absurd rfl hne
                  · exact absurd ⟨ha_mem1, List.dropLast_subset _ h2⟩ (hdisj a)
                · intro h; cases h
              · simp only [if_neg hxk, if_neg hxa]
                have hxlt : x < k := by omega
                have hmem_union : (x ∈ r1' ∨ x ∈ T.r2.dropLast) ↔ (x ∈ T.r1 ∨ x ∈ T.r2) := by
                  rw [hmem1']
                  have hmem2 : x ∈ T.r2 ↔ x ∈ T.r2.dropLast ∨ x = b := by
                    conv_lhs => rw [hr2_eq]; simp
                  rw [hmem2]
                  tauto
                rw [hmem_union]; exact hunm x hxlt
          · intro x hx
            have hxk : x ≠ k := by omega
            have hxa : x ≠ a := by omega
            simp only [if_neg hxk, if_neg hxa]
            exact hge x (by omega)
          · intro x y hxy
            by_cases hxk : x = k
            · rw [hxk] at hxy ⊢
              simp only [if_pos rfl] at hxy
              injection hxy with hya; rw [← hya]
              refine ⟨Nat.lt_succ_self k, Nat.lt_succ_of_lt ha_lt, ne_of_gt ha_lt, ?_⟩
              simp [ne_of_lt ha_lt]
            · by_cases hxa : x = a
              · rw [hxa] at hxy ⊢
                simp only [if_neg (ne_of_lt ha_lt), ↓reduceIte] at hxy
                injection hxy with hyk; rw [← hyk]
                refine ⟨Nat.lt_succ_of_lt ha_lt, Nat.lt_succ_self k, ne_of_lt ha_lt, ?_⟩
                simp
              · simp only [if_neg hxk, if_neg hxa] at hxy
                rcases hsym x y hxy with ⟨h1, h2, h3, h4⟩
                have hyk : y ≠ k := by omega
                have hya : y ≠ a := by
                  intro h; rw [h] at h4
                  have := (hunm a ha_lt).mp (Or.inl ha_mem1)
                  rw [h4] at this; cases this
                refine ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, h3, ?_⟩
                simp only [if_neg hyk, if_neg hya]; exact h4

private lemma bwdRun_all_some {n : ℕ} (w : OctantWalk n) (i : Fin (2 * n)) :
    ∃ y < 2 * n, (bwdRun w.1 (2 * n)).2 i.1 = some y := by
  have inv := bwdRun_invariants w (2 * n) le_rfl
  have hT1 : (bwdRun w.1 (2 * n)).1.r1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    have := inv.2.1; rw [w.2.2] at this; omega
  have hT2 : (bwdRun w.1 (2 * n)).1.r2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    have := inv.2.2.1; rw [w.2.2] at this; omega
  cases hf : (bwdRun w.1 (2 * n)).2 i.1 with
  | none =>
    have := (inv.2.2.2.2.2.2.1 i.1 i.2).mpr hf
    rw [hT1, hT2] at this; simp at this
  | some y =>
    exact ⟨y, (inv.2.2.2.2.2.2.2.2 i.1 y hf).2.1, rfl⟩

-- Construct PerfectMatching from an OctantWalk via bwdRun
private noncomputable def walkToPM {n : ℕ} (w : OctantWalk n) : PerfectMatching n :=
  let inv := bwdRun_invariants w (2 * n) le_rfl
  let fn : Fin (2 * n) → Fin (2 * n) := fun i =>
    ⟨Classical.choose (bwdRun_all_some w i), (Classical.choose_spec (bwdRun_all_some w i)).1⟩
  ⟨fn, by
    constructor
    · intro i
      have h1 : (bwdRun w.1 (2 * n)).2 i.1 = some (fn i).1 := (Classical.choose_spec (bwdRun_all_some w i)).2
      have h2 := (inv.2.2.2.2.2.2.2.2 i.1 (fn i).1 h1).2.2.2
      have h3 : (bwdRun w.1 (2 * n)).2 (fn i).1 = some (fn (fn i)).1 :=
        (Classical.choose_spec (bwdRun_all_some w (fn i))).2
      rw [h2] at h3; injection h3 with h4; exact Fin.ext h4.symm
    · intro i h
      have h1 : (bwdRun w.1 (2 * n)).2 i.1 = some (fn i).1 := (Classical.choose_spec (bwdRun_all_some w i)).2
      have hne := (inv.2.2.2.2.2.2.2.2 i.1 (fn i).1 h1).2.2.1
      exact hne (congr_arg Fin.val h.symm)⟩

private lemma walkToPM_spec {n : ℕ} (w : OctantWalk n) (i : Fin (2 * n)) :
    (bwdRun w.1 (2 * n)).2 i.1 = some ((walkToPM w).1 i).1 :=
  (Classical.choose_spec (bwdRun_all_some w i)).2

-- Helper: once `f` assigns `some a` to `k` at step `k + 1`, `bwdRun` never changes `f k` afterwards
private lemma bwdRun_f_stable {n : ℕ} (w : OctantWalk n) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ 2 * n)
    {x y : ℕ} (h : (bwdRun w.1 k).2 x = some y) :
    (bwdRun w.1 m).2 x = some y := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact h
  | succ m ih =>
    by_cases hkm' : k = m + 1
    · subst hkm'; exact h
    · have hprev := ih (by omega) (by omega)
      have inv := bwdRun_invariants w m (by omega)
      have hx_lt : x < m := (inv.2.2.2.2.2.2.2.2 x y hprev).1
      have hmlt : m < 2 * n := by omega
      simp only [bwdRun, dif_pos hmlt]
      cases hres : (bwdStep (bwdRun w.1 m).1 m (w.1 ⟨m, hmlt⟩)).2 with
      | none => exact hprev
      | some a =>
        have hxm : x ≠ m := by omega
        have hxa : x ≠ a := by
          intro hEq; subst hEq
          -- `a` was in T.r1 at step m, so f x = none, contradicting hprev!
          have ha_in : x ∈ (bwdRun w.1 m).1.r1 := by
            cases hs : w.1 ⟨m, hmlt⟩ <;> simp [bwdStep, hs] at hres
            · rw [List.getLast?_eq_some_iff] at hres
              rcases hres with ⟨l, hl⟩; rw [hl]; simp
            · cases hgl : (bwdRun w.1 m).1.r2.getLast? with
              | none => rw [hgl] at hres; cases hres
              | some b =>
                rw [hgl] at hres
                dsimp only at hres
                have hb_not1 : b ∉ (bwdRun w.1 m).1.r1 := fun hm1 =>
                  inv.2.2.2.2.2.1 b ⟨hm1, mem_of_getLast?_eq_some hgl⟩
                cases hrb : r1RevBump b (bwdRun w.1 m).1.r1 with
                | mk r1' oa =>
                  rw [hrb] at hres; cases oa with
                  | none => cases hres
                  | some a' =>
                    injection hres with hxa'; subst hxa'
                    exact (r1RevBump_some_props b _ inv.1.1 hb_not1 hrb).2.2.2.1
          have hnone := (inv.2.2.2.2.2.2.1 x hx_lt).mp (Or.inl ha_in)
          rw [hprev] at hnone; cases hnone
        simp [hxm, hxa, hprev]

-- Forward step exact inverse of backward step
private lemma fwdStep_bwdStep {n : ℕ} (w : OctantWalk n) (k : ℕ) (hk : k < 2 * n) :
    fwdStep (walkToPM w) (bwdRun w.1 (k + 1)).1 ⟨k, hk⟩ =
      ((bwdRun w.1 k).1, w.1 ⟨k, hk⟩) := by
  have inv_k := bwdRun_invariants w k (by omega)
  have inv_k1 := bwdRun_invariants w (k + 1) (by omega)
  set T := (bwdRun w.1 k).1
  have hpos_k1 := w.2.1 (k + 1) (by omega)
  have hpos_step : walkPos w.1 (k + 1) =
      let p := walkPos w.1 k
      let d := stepDelta (w.1 ⟨k, hk⟩)
      (p.1 + d.1, p.2 + d.2) := by simp only [walkPos, dif_pos hk]
  have hf_k : (bwdRun w.1 k).2 k = none := inv_k.2.2.2.2.2.2.2.1 k le_rfl
  cases hs : w.1 ⟨k, hk⟩
  · -- U1: k was appended to T.r1, so k is unmatched at k+1 -> m k > k!
    have hT' : (bwdRun w.1 (k + 1)).1 = ⟨T.r1 ++ [k], T.r2⟩ := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, T]
    have hfk1 : (bwdRun w.1 (k + 1)).2 k = none := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, hf_k]
    have hmk_gt : ¬ ((walkToPM w).1 ⟨k, hk⟩ < ⟨k, hk⟩) := by
      intro hlt
      have hm_spec := walkToPM_spec w ⟨k, hk⟩
      -- If m k < k, then at step k+1, k was already paired, contradiction!
      -- Actually, if y = m k < k, then at step k+1, f y must be none or some z < k+1;
      -- since f (2n) y = some k, f (k+1) y cannot be some z ≠ k, and if f (k+1) k = none,
      --Wait: we proved f(k+1) k = none, whereas if m k < k, could k be paired at some step > k?
      -- At step m_step > k, any pairing created is between m_step and some a < m_step,
      -- NEVER between k and y < k!
      have hlt_val : ((walkToPM w).1 ⟨k, hk⟩).1 < k := hlt
      have hnever : ∀ t ≤ 2 * n, k + 1 ≤ t →
          ∀ y < k, (bwdRun w.1 t).2 k ≠ some y := by
        intro t ht hkt
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases htk : t + 1 = k + 1
          · rw [htk]; intro y _; rw [hfk1]; simp
          · intro y hy hEq
            have htlt : t < 2 * n := by omega
            simp only [bwdRun, dif_pos htlt] at hEq
            cases hres : (bwdStep (bwdRun w.1 t).1 t (w.1 ⟨t, htlt⟩)).2 with
            | none => rw [hres] at hEq; exact ih (by omega) (by omega) y hy hEq
            | some a =>
              rw [hres] at hEq; dsimp only at hEq
              have hkt' : k ≠ t := by omega
              simp only [if_neg hkt'] at hEq
              split_ifs at hEq with hka
              · injection hEq with hyt; omega
              · exact ih (by omega) (by omega) y hy hEq
      exact hnever (2 * n) le_rfl (by omega) _ hlt_val hm_spec
    simp [fwdStep, if_neg hmk_gt, hT']
  · -- D1: popped last a of T.r1, paired a with k -> m k = a < k!
    rw [hpos_step, hs] at hpos_k1
    simp only [stepDelta] at hpos_k1
    have hr1_ne : T.r1 ≠ [] := by intro h; have := inv_k.2.1; rw [h] at this; simp at this; omega
    have hlast : T.r1.getLast? = some (T.r1.getLast hr1_ne) := List.getLast?_eq_some_getLast hr1_ne
    set a := T.r1.getLast hr1_ne
    have ha_lt : a < k := inv_k.2.2.2.1 a (List.getLast_mem hr1_ne)
    have hT' : (bwdRun w.1 (k + 1)).1 = ⟨T.r1.dropLast, T.r2⟩ := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, hlast, T]
    have hfk1 : (bwdRun w.1 (k + 1)).2 k = some a := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, hlast, T, a]
    have hmk_eq : ((walkToPM w).1 ⟨k, hk⟩).1 = a := by
      have h1 := bwdRun_f_stable w (by omega) le_rfl hfk1
      have h2 := walkToPM_spec w ⟨k, hk⟩
      rw [h1] at h2; injection h2 with h3; exact h3.symm
    have hmk_lt : (walkToPM w).1 ⟨k, hk⟩ < ⟨k, hk⟩ := by
      show ((walkToPM w).1 ⟨k, hk⟩).1 < k; rw [hmk_eq]; exact ha_lt
    have hall_le : ∀ x ∈ T.r1.dropLast, x ≤ a := by
      intro x hx
      have hpw := inv_k.1.1
      rw [← List.dropLast_append_getLast hr1_ne, List.pairwise_append] at hpw
      exact le_of_lt (hpw.2.2 x hx a (by simp [a]))
    simp only [fwdStep, if_pos hmk_lt, hmk_eq, hT']
    rw [r1Insert_none_eq a T.r1.dropLast hall_le]
    simp [List.dropLast_append_getLast hr1_ne, a]
  · -- U2: appended k to T.r2 -> m k > k, and k ∉ T.r1 so getLast? T.r1 ≠ some k!
    have hT' : (bwdRun w.1 (k + 1)).1 = ⟨T.r1, T.r2 ++ [k]⟩ := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, T]
    have hfk1 : (bwdRun w.1 (k + 1)).2 k = none := by
      simp [bwdRun, dif_pos hk, bwdStep, hs, hf_k]
    have hmk_gt : ¬ ((walkToPM w).1 ⟨k, hk⟩ < ⟨k, hk⟩) := by
      intro hlt
      have hm_spec := walkToPM_spec w ⟨k, hk⟩
      have hlt_val : ((walkToPM w).1 ⟨k, hk⟩).1 < k := hlt
      have hnever : ∀ t ≤ 2 * n, k + 1 ≤ t →
          ∀ y < k, (bwdRun w.1 t).2 k ≠ some y := by
        intro t ht hkt
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases htk : t + 1 = k + 1
          · rw [htk]; intro y _; rw [hfk1]; simp
          · intro y hy hEq
            have htlt : t < 2 * n := by omega
            simp only [bwdRun, dif_pos htlt] at hEq
            cases hres : (bwdStep (bwdRun w.1 t).1 t (w.1 ⟨t, htlt⟩)).2 with
            | none => rw [hres] at hEq; exact ih (by omega) (by omega) y hy hEq
            | some a =>
              rw [hres] at hEq; dsimp only at hEq
              have hkt' : k ≠ t := by omega
              simp only [if_neg hkt'] at hEq
              split_ifs at hEq with hka
              · injection hEq with hyt; omega
              · exact ih (by omega) (by omega) y hy hEq
      exact hnever (2 * n) le_rfl (by omega) _ hlt_val hm_spec
    have hne_last : T.r1.getLast? ≠ some k := fun h =>
      lt_irrefl k (inv_k.2.2.2.1 k (mem_of_getLast?_eq_some h))
    simp only [fwdStep, if_neg hmk_gt, hT', if_neg hne_last, List.dropLast_concat]
  · -- D2: popped last b of T.r2, reverse-bumped into T.r1 -> a, paired a with k
    rw [hpos_step, hs] at hpos_k1
    simp only [stepDelta] at hpos_k1
    have hr2_ne : T.r2 ≠ [] := by intro h; have := inv_k.2.2.1; rw [h] at this; simp at this; omega
    have hlast : T.r2.getLast? = some (T.r2.getLast hr2_ne) := List.getLast?_eq_some_getLast hr2_ne
    set b := T.r2.getLast hr2_ne
    have hidx_lt : T.r2.length - 1 < T.r2.length := Nat.sub_lt (List.length_pos_of_ne_nil hr2_ne) Nat.one_pos
    have hb_eq_get : T.r2[T.r2.length - 1]'hidx_lt = b := (List.getLast_eq_getElem hr2_ne).symm
    have hcol_last : T.r1[T.r2.length - 1]'(Nat.lt_of_lt_of_le hidx_lt inv_k.1.2.2.1) < b := by
      rw [← hb_eq_get]; exact inv_k.1.2.2.2 _ hidx_lt _
    have hrb_ne_none : (r1RevBump b T.r1).2 ≠ none := by
      intro hnone
      have hall := (r1RevBump_none_iff b T.r1 inv_k.1.1).mp hnone
      exact not_le_of_gt hcol_last (hall _ (List.getElem_mem _))
    cases hrb : r1RevBump b T.r1 with
    | mk r1' oa =>
      rw [hrb] at hrb_ne_none
      cases oa with
      | none => exact absurd rfl hrb_ne_none
      | some a =>
        have hb_not1 : b ∉ T.r1 := fun h => inv_k.2.2.2.2.2.1 b ⟨h, List.getLast_mem hr2_ne⟩
        have ha_mem1 : a ∈ T.r1 := (r1RevBump_some_props b T.r1 inv_k.1.1 hb_not1 hrb).2.2.2.1
        have ha_lt : a < k := inv_k.2.2.2.1 a ha_mem1
        have hT' : (bwdRun w.1 (k + 1)).1 = ⟨r1', T.r2.dropLast⟩ := by
          simp [bwdRun, dif_pos hk, bwdStep, hs, hlast, hrb, T]
        have hfk1 : (bwdRun w.1 (k + 1)).2 k = some a := by
          simp [bwdRun, dif_pos hk, bwdStep, hs, hlast, hrb, T]
        have hmk_eq : ((walkToPM w).1 ⟨k, hk⟩).1 = a := by
          have h1 := bwdRun_f_stable w (by omega) le_rfl hfk1
          have h2 := walkToPM_spec w ⟨k, hk⟩
          rw [h1] at h2; injection h2 with h3; exact h3.symm
        have hmk_lt : (walkToPM w).1 ⟨k, hk⟩ < ⟨k, hk⟩ := by
          show ((walkToPM w).1 ⟨k, hk⟩).1 < k; rw [hmk_eq]; exact ha_lt
        have hins := r1Insert_of_r1RevBump b T.r1 r1' a inv_k.1.1 hrb
        simp only [fwdStep, if_pos hmk_lt, hmk_eq, hT', hins]
        simp [List.dropLast_append_getLast hr2_ne, b]

-- Hence fwdRun on (walkToPM w) recovers BOTH the exact tableaux and exact steps of w!
private lemma fwdRun_walkToPM {n : ℕ} (w : OctantWalk n) :
    ∀ rem ≤ 2 * n,
      (fwdRun (walkToPM w) rem).1 = (bwdRun w.1 (2 * n - rem)).1 ∧
      ∀ i : Fin (2 * n), 2 * n - rem ≤ i.1 → (fwdRun (walkToPM w) rem).2 i = w.1 i := by
  intro rem hrem
  induction rem with
  | zero =>
    have inv := bwdRun_invariants w (2 * n) le_rfl
    have h1 : (bwdRun w.1 (2 * n)).1.r1 = [] := by
      apply List.eq_nil_of_length_eq_zero; have := inv.2.1; rw [w.2.2] at this; omega
    have h2 : (bwdRun w.1 (2 * n)).1.r2 = [] := by
      apply List.eq_nil_of_length_eq_zero; have := inv.2.2.1; rw [w.2.2] at this; omega
    refine ⟨by cases hT : (bwdRun w.1 (2 * n)).1; simp only [hT] at h1 h2; simp [fwdRun, h1, h2],
      fun i hi => by omega⟩
  | succ rem ih =>
    rcases ih (by omega) with ⟨hTab, hStep⟩
    set idx := 2 * n - 1 - rem
    have hidx_lt : idx < 2 * n := by omega
    have hidx_lt' : 2 * n - 1 - rem < 2 * n := hidx_lt
    have hsub : 2 * n - rem = idx + 1 := by omega
    have hsub' : 2 * n - (rem + 1) = idx := by omega
    have hfs := fwdStep_bwdStep w idx hidx_lt
    simp only [fwdRun, dif_pos hidx_lt']
    rw [hTab, hsub]
    change ((fwdStep (walkToPM w) (bwdRun w.1 (idx + 1)).1 ⟨idx, hidx_lt⟩).1,
      fun i => if i = ⟨idx, hidx_lt⟩ then (fwdStep (walkToPM w) (bwdRun w.1 (idx + 1)).1 ⟨idx, hidx_lt⟩).2
        else (fwdRun (walkToPM w) rem).2 i).1 = (bwdRun w.1 (2 * n - (rem + 1))).1 ∧
      ∀ i : Fin (2 * n), 2 * n - (rem + 1) ≤ i.1 →
        (if i = ⟨idx, hidx_lt⟩ then (fwdStep (walkToPM w) (bwdRun w.1 (idx + 1)).1 ⟨idx, hidx_lt⟩).2
          else (fwdRun (walkToPM w) rem).2 i) = w.1 i
    rw [hfs]
    refine ⟨by rw [hsub'], fun i hi => ?_⟩
    by_cases heq : i = ⟨idx, hidx_lt⟩
    · subst heq; simp
    · simp only [if_neg heq]
      have hgt : 2 * n - rem ≤ i.1 := by
        have hne : i.1 ≠ idx := fun h => heq (Fin.ext h)
        omega
      exact hStep i hgt

-- Therefore walkToPM w is 3-noncrossing!
private lemma walkToPM_is3NC {n : ℕ} (w : OctantWalk n) :
    IsThreeNoncrossing (walkToPM w) := by
  rintro ⟨a, b, c, hab, hbc, hcm, hmab, hmbc⟩
  set m := walkToPM w
  -- Track elements in T_k := (bwdRun w.1 k).1 = (fwdRun m (2n - k)).1
  -- Since (fwdRun m rem).1 = (bwdRun w.1 (2n - rem)).1, we know T_k.WF holds for all k ≤ 2n,
  -- AND T_k = fwdStep m T_{k+1} ⟨k, hk⟩ for every k < 2n!
  have hT_wf : ∀ k ≤ 2 * n, (bwdRun w.1 k).1.WF := fun k hk => (bwdRun_invariants w k hk).1
  have hT_step : ∀ (k : ℕ) (hk : k < 2 * n),
      (bwdRun w.1 k).1 = (fwdStep m (bwdRun w.1 (k + 1)).1 ⟨k, hk⟩).1 := fun k hk =>
    congr_arg Prod.fst (fwdStep_bwdStep w k hk).symm
  -- Active set: x ∈ T_k.r1 ∨ x ∈ T_k.r2 ↔ x < k ∧ k ≤ (m.1 x).1 (for left endpoints x < m.1 x)
  have hmem_T : ∀ k ≤ 2 * n, ∀ x : Fin (2 * n), x < m.1 x →
      ((x.1 ∈ (bwdRun w.1 k).1.r1 ∨ x.1 ∈ (bwdRun w.1 k).1.r2) ↔ x.1 < k ∧ k ≤ (m.1 x).1) := by
    intro k hk x hx
    constructor
    · intro hmem
      have inv := bwdRun_invariants w k hk
      have hxlt : x.1 < k := hmem.elim (inv.2.2.2.1 _) (inv.2.2.2.2.1 _)
      refine ⟨hxlt, ?_⟩
      by_contra hlt
      have hle : (m.1 x).1 + 1 ≤ k := by omega
      -- At step (m.1 x).1 + 1, f (m.1 x) = some x and f x = some (m.1 x), so by stability f k x ≠ none!
      have hfs := fwdStep_bwdStep w (m.1 x).1 (m.1 x).2
      have hmx_gt : m.1 (m.1 x) < m.1 x := by rw [pm_invol]; exact hx
      -- Actually: from walkToPM_spec and bwdRun_invariants, if (m.1 x).1 < k, could f k x = none?
      have hf_none : (bwdRun w.1 k).2 x.1 = none := (inv.2.2.2.2.2.2.1 x.1 hxlt).mp hmem
      -- If f k x = none, then x can only be paired at some step t ≥ k, which pairs x with t ≥ k,
      -- contradicting (m.1 x).1 < k!
      have hpair_ge : ∀ t ≤ 2 * n, k ≤ t → ∀ y < k, (bwdRun w.1 t).2 x.1 ≠ some y := by
        intro t ht hkt
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases htk : t + 1 = k
          · rw [htk]; intro y _; rw [hf_none]; simp
          · intro y hy hEq
            have htlt : t < 2 * n := by omega
            simp only [bwdRun, dif_pos htlt] at hEq
            cases hres : (bwdStep (bwdRun w.1 t).1 t (w.1 ⟨t, htlt⟩)).2 with
            | none => rw [hres] at hEq; exact ih (by omega) (by omega) y hy hEq
            | some a' =>
              rw [hres] at hEq; dsimp only at hEq
              have hxt : x.1 ≠ t := by omega
              simp only [if_neg hxt] at hEq
              split_ifs at hEq with hxa
              · injection hEq with hyt; omega
              · exact ih (by omega) (by omega) y hy hEq
      exact hpair_ge (2 * n) le_rfl hk (m.1 x).1 (by omega) (walkToPM_spec w x)
    · rintro ⟨hxlt, hkle⟩
      have inv := bwdRun_invariants w k hk
      rw [inv.2.2.2.2.2.2.1 x.1 hxlt]
      cases hf : (bwdRun w.1 k).2 x.1 with
      | none => rfl
      | some y =>
        have hst := bwdRun_f_stable w hk le_rfl hf
        have hsp : (bwdRun w.1 (2 * n)).2 x.1 = some (m.1 x).1 := walkToPM_spec w x
        rw [hst] at hsp; injection hsp with hym
        have hylt : y < k := (inv.2.2.2.2.2.2.2.2 x.1 y hf).2.1
        omega
  -- Monotonicity of r2 under forward steps (k+1 -> k): if x ∈ T_{k+1}.r2 and x < k, then x ∈ T_k.r2!
  have hr2_stay : ∀ (k : ℕ) (hk : k < 2 * n) (x : ℕ), x < k →
      x ∈ (bwdRun w.1 (k + 1)).1.r2 → x ∈ (bwdRun w.1 k).1.r2 := by
    intro k hk x hxk hx2
    rw [hT_step k hk]
    simp only [fwdStep]
    split_ifs with hlt hlast
    · cases r1Insert (m.1 ⟨k, hk⟩).1 (bwdRun w.1 (k + 1)).1.r1 with
      | mk r1' ob => cases ob <;> simp [hx2]
    · exact hx2
    · have hne : x ≠ k := ne_of_lt hxk
      -- In U2, T_{k+1}.r2 = T_k.r2 ++ [k], so x ∈ T_{k+1}.r2 and x ≠ k → x ∈ T_k.r2!
      have hstep := fwdStep_bwdStep w k hk
      have hne_nil : (bwdRun w.1 (k + 1)).1.r2 ≠ [] := List.ne_nil_of_mem hx2
      have hgl : (bwdRun w.1 (k + 1)).1.r2.getLast hne_nil = k := by
        have hw : w.1 ⟨k, hk⟩ = .U2 := by
          have := congr_arg Prod.snd hstep
          change (fwdStep m (bwdRun w.1 (k + 1)).1 ⟨k, hk⟩).2 = w.1 ⟨k, hk⟩ at this
          simp only [fwdStep, if_neg hlt, if_neg hlast] at this
          exact this.symm
        have hT' : (bwdRun w.1 (k + 1)).1.r2 = (bwdRun w.1 k).1.r2 ++ [k] := by
          simp [bwdRun, dif_pos hk, bwdStep, hw]
        simp [hT']
      have heq := List.dropLast_append_getLast hne_nil
      rw [hgl] at heq
      rw [← heq, List.mem_append, List.mem_singleton] at hx2
      exact hx2.resolve_right hne
  -- Key consequence: when an element x ∈ T_{k+1}.r2 with x < k, any element bumped into r2 at step k is > x!
  have hno_bump_lt : ∀ (k : ℕ) (hk : k < 2 * n) (x y : ℕ),
      x ∈ (bwdRun w.1 (k + 1)).1.r2 →
      m.1 ⟨k, hk⟩ < ⟨k, hk⟩ →
      (r1Insert (m.1 ⟨k, hk⟩).1 (bwdRun w.1 (k + 1)).1.r1).2 = some y →
      x < y := by
    intro k hk x y hx2 hmk hbump
    have hpw2' := (hT_wf k (by omega)).2.1
    rw [hT_step k hk] at hpw2'
    simp only [fwdStep, if_pos hmk] at hpw2'
    cases hins : r1Insert (m.1 ⟨k, hk⟩).1 (bwdRun w.1 (k + 1)).1.r1 with
    | mk r1' ob =>
      rw [hins] at hbump hpw2'
      cases ob with
      | none => cases hbump
      | some y' =>
        injection hbump with hy
        dsimp only at hpw2'
        rw [List.pairwise_append] at hpw2'
        rw [← hy]
        exact hpw2'.2.2 x hx2 y' (by simp)
  -- Step 1: At step k = (m.1 b).1, there exists x ∈ T_{(m.1 b).1}.r2 with b.1 < x ∧ x ≤ c.1!
  have hc_lt_mc : c < m.1 c := lt_trans (lt_trans hcm hmab) hmbc
  have hb_lt_mb : b < m.1 b := lt_trans (lt_trans hbc hcm) hmab
  have ha_lt_ma : a < m.1 a := lt_trans (lt_trans hab hbc) hcm
  have hc_in_mb1 : c.1 ∈ (bwdRun w.1 ((m.1 b).1 + 1)).1.r1 ∨
      c.1 ∈ (bwdRun w.1 ((m.1 b).1 + 1)).1.r2 :=
    (hmem_T ((m.1 b).1 + 1) (by omega) c hc_lt_mc).mpr ⟨by omega, by omega⟩
  have hex_x : ∃ x : ℕ, x ∈ (bwdRun w.1 (m.1 b).1).1.r2 ∧ b.1 < x ∧ x ≤ c.1 := by
    rcases hc_in_mb1 with hc1 | hc2
    · -- c ∈ T_{mb+1}.r1, and at step mb we insert b < c into r1, so it bumps some x with b < x ≤ c into r2!
      have hmb_lt : m.1 (m.1 b) < m.1 b := by rw [pm_invol]; exact hb_lt_mb
      have hmb_val : (m.1 (m.1 b)).1 = b.1 := by rw [pm_invol]
      cases hins : r1Insert b.1 (bwdRun w.1 ((m.1 b).1 + 1)).1.r1 with
      | mk r1' ob =>
        cases ob with
        | none =>
          have hall := (r1Insert_none_iff b.1 _).mp (by rw [hins])
          exact absurd (hall c.1 hc1) (not_le_of_gt hbc)
        | some x =>
          have hb_not : b.1 ∉ (bwdRun w.1 ((m.1 b).1 + 1)).1.r1 := by
            intro hb1
            have := (hmem_T ((m.1 b).1 + 1) (by omega) b hb_lt_mb).mp (Or.inl hb1)
            omega
          rcases r1Insert_some_props b.1 _ (hT_wf _ (by omega)).1 hb_not hins with
            ⟨hpw1', hlen1', hbx, hx_mem, _, _, idx, hidx, hidx', hidx_x, hidx_b, hoth⟩
          have hxc : x ≤ c.1 := by
            -- x is the FIRST element > b.1 in r1, so since c.1 ∈ r1 and b.1 < c.1, x ≤ c.1!
            by_contra hcx
            have hpw1 := (hT_wf ((m.1 b).1 + 1) (by omega)).1
            rcases List.getElem_of_mem hc1 with ⟨jc, hjc, hjc_eq⟩
            have hjc_lt : jc < idx := by
              by_contra hge
              rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
              · omega
              · have := List.pairwise_iff_getElem.mp hpw1 idx jc hidx hjc hgt
                omega
            have hjc' : jc < r1'.length := by omega
            have h1 : r1'[jc]'hjc' = (bwdRun w.1 ((m.1 b).1 + 1)).1.r1[jc] := hoth jc hjc hjc' (ne_of_lt hjc_lt)
            have h2 := List.pairwise_iff_getElem.mp hpw1' jc idx hjc' hidx' hjc_lt
            rw [h1, hjc_eq, hidx_b] at h2
            omega
          refine ⟨x, ?_, hbx, hxc⟩
          rw [hT_step (m.1 b).1 (m.1 b).2]
          simp only [fwdStep, if_pos hmb_lt, hmb_val, hins]
          simp
    · exact ⟨c.1, hr2_stay (m.1 b).1 (m.1 b).2 c.1 (by omega) hc2, hbc, le_rfl⟩
  rcases hex_x with ⟨x, hx_mb, hbx, hxc⟩
  -- Step 2: x stays in T_k.r2 for ALL k with (m.1 a).1 + 1 ≤ k ≤ (m.1 b).1!
  have hx_stay : ∀ k, (m.1 a).1 + 1 ≤ k → k ≤ (m.1 b).1 → x ∈ (bwdRun w.1 k).1.r2 := by
    intro k hk1 hk2
    obtain ⟨d, hd⟩ : ∃ d, k + d = (m.1 b).1 := ⟨(m.1 b).1 - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hkeq : k = (m.1 b).1 := by omega
      subst hkeq; exact hx_mb
    | succ d ih =>
      have hk1_mem := ih (k + 1) (by omega) (by omega) (by omega)
      exact hr2_stay k (by omega) x (by omega) hk1_mem
  -- Step 3: b cannot be in T_k.r2 for any k with (m.1 a).1 + 1 ≤ k ≤ (m.1 b).1!
  have hb_in_r1_mb : b.1 ∈ (bwdRun w.1 (m.1 b).1).1.r1 := by
    have hmb_lt : m.1 (m.1 b) < m.1 b := by rw [pm_invol]; exact hb_lt_mb
    have hmb_val : (m.1 (m.1 b)).1 = b.1 := by rw [pm_invol]
    rw [hT_step (m.1 b).1 (m.1 b).2]
    simp only [fwdStep, if_pos hmb_lt, hmb_val]
    cases hins : r1Insert b.1 (bwdRun w.1 ((m.1 b).1 + 1)).1.r1 with
    | mk r1' ob =>
      cases ob with
      | none =>
        have hall := (r1Insert_none_iff b.1 _).mp (by rw [hins])
        have heq := r1Insert_none_eq b.1 _ hall
        rw [heq] at hins; injection hins with hr1'; subst hr1'; simp
      | some y =>
        have hb_not : b.1 ∉ (bwdRun w.1 ((m.1 b).1 + 1)).1.r1 := by
          intro hb1; have := (hmem_T ((m.1 b).1 + 1) (by omega) b hb_lt_mb).mp (Or.inl hb1); omega
        exact ((r1Insert_some_props b.1 _ (hT_wf _ (by omega)).1 hb_not hins).2.2.2.2.1 b.1).mpr (Or.inl rfl)
  have hb_stay_r1 : ∀ k, (m.1 a).1 + 1 ≤ k → k ≤ (m.1 b).1 → b.1 ∈ (bwdRun w.1 k).1.r1 := by
    intro k hk1 hk2
    obtain ⟨d, hd⟩ : ∃ d, k + d = (m.1 b).1 := ⟨(m.1 b).1 - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hkeq : k = (m.1 b).1 := by omega
      subst hkeq; exact hb_in_r1_mb
    | succ d ih =>
      have hb_prev := ih (k + 1) (by omega) (by omega) (by omega)
      have hx_prev := hx_stay (k + 1) (by omega) (by omega)
      have hb_act := (hmem_T k (by omega) b hb_lt_mb).mpr ⟨by omega, by omega⟩
      rcases hb_act with hb1 | hb2
      · exact hb1
      · exfalso
        rw [hT_step k (by omega)] at hb2
        simp only [fwdStep] at hb2
        split_ifs at hb2 with hmk hlast
        · cases hins : r1Insert (m.1 ⟨k, by omega⟩).1 (bwdRun w.1 (k + 1)).1.r1 with
          | mk r1' ob =>
            rw [hins] at hb2
            cases ob with
            | none =>
              exact (bwdRun_invariants w (k + 1) (by omega)).2.2.2.2.2.1 b.1 ⟨hb_prev, hb2⟩
            | some y =>
              dsimp only at hb2
              rw [List.mem_append, List.mem_singleton] at hb2
              rcases hb2 with hb2' | rfl
              · exact (bwdRun_invariants w (k + 1) (by omega)).2.2.2.2.2.1 b.1 ⟨hb_prev, hb2'⟩
              · have hxb' := hno_bump_lt k (by omega) x b.1 hx_prev hmk (by rw [hins])
                omega
        · exact (bwdRun_invariants w (k + 1) (by omega)).2.2.2.2.2.1 b.1 ⟨hb_prev, hb2⟩
        · exact (bwdRun_invariants w (k + 1) (by omega)).2.2.2.2.2.1 b.1 ⟨hb_prev, List.dropLast_subset _ hb2⟩
  -- Step 4: At step k = (m.1 a).1, b ∈ T_{ma+1}.r1 and x ∈ T_{ma+1}.r2, and we insert a < b < x!
  have hb_ma1 : b.1 ∈ (bwdRun w.1 ((m.1 a).1 + 1)).1.r1 := hb_stay_r1 ((m.1 a).1 + 1) le_rfl (by omega)
  have hx_ma1 : x ∈ (bwdRun w.1 ((m.1 a).1 + 1)).1.r2 := hx_stay ((m.1 a).1 + 1) le_rfl (by omega)
  have hma_lt : m.1 (m.1 a) < m.1 a := by rw [pm_invol]; exact ha_lt_ma
  have hma_val : (m.1 (m.1 a)).1 = a.1 := by rw [pm_invol]
  cases hins : r1Insert a.1 (bwdRun w.1 ((m.1 a).1 + 1)).1.r1 with
  | mk r1' ob =>
    cases ob with
    | none =>
      have hall := (r1Insert_none_iff a.1 _).mp (by rw [hins])
      exact absurd (hall b.1 hb_ma1) (not_le_of_gt hab)
    | some y =>
      have ha_not : a.1 ∉ (bwdRun w.1 ((m.1 a).1 + 1)).1.r1 := by
        intro ha1; have := (hmem_T ((m.1 a).1 + 1) (by omega) a ha_lt_ma).mp (Or.inl ha1); omega
      have hpw1 := (hT_wf ((m.1 a).1 + 1) (by omega)).1
      rcases r1Insert_some_props a.1 _ hpw1 ha_not hins with ⟨hpw1', hlen1', _, hy_mem, _, _, idx, hidx, hidx', hidx_y, hidx_a, hoth⟩
      have hyb : y ≤ b.1 := by
        by_contra hby
        rcases List.getElem_of_mem hb_ma1 with ⟨jb, hjb, hjb_eq⟩
        have hjb_lt : jb < idx := by
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
          · omega
          · have := List.pairwise_iff_getElem.mp hpw1 idx jb hidx hjb hgt; omega
        have h1 : r1'[jb]'(by omega) = b.1 := by rw [hoth jb hjb (by omega) (ne_of_lt hjb_lt), hjb_eq]
        have h2 := List.pairwise_iff_getElem.mp hpw1' jb idx (by omega) hidx' hjb_lt
        rw [h1, hidx_a] at h2; omega
      have hxy : x < y := hno_bump_lt (m.1 a).1 (m.1 a).2 x y hx_ma1 hma_lt (by rw [hma_val, hins])
      omega

-- Now prove the forward direction: for any m : Matching3NC n, fwdRun m (2*n) produces an OctantWalk n!
private lemma fwdRun_invariants {n : ℕ} (m : Matching3NC n) :
    ∀ rem ≤ 2 * n,
      let k := 2 * n - rem
      let st := fwdRun m.1 rem
      let T := st.1
      T.WF ∧
      (∀ x ∈ T.r1, x < k ∧ ∀ (hx : x < 2 * n), k ≤ (m.1.1 ⟨x, hx⟩).1) ∧
      (∀ x ∈ T.r2, x < k ∧ ∀ (hx : x < 2 * n), k ≤ (m.1.1 ⟨x, hx⟩).1) ∧
      (∀ x : Fin (2 * n), x.1 < k → k ≤ (m.1.1 x).1 → (x.1 ∈ T.r1 ∨ x.1 ∈ T.r2)) ∧
      (∀ x, ¬ (x ∈ T.r1 ∧ x ∈ T.r2)) ∧
      -- Crucial 3-noncrossing invariant on r2:
      (∀ c (hc : c < 2 * n), c ∈ T.r2 →
        ∃ u : Fin (2 * n), u.1 < c ∧ c < (m.1.1 u).1 ∧
          k ≤ (m.1.1 u).1 ∧ (m.1.1 u).1 < (m.1.1 ⟨c, hc⟩).1 ∧
          ∀ y (hy : y < 2 * n), y ∈ T.r1 → y < c →
            (m.1.1 ⟨y, hy⟩).1 < (m.1.1 ⟨c, hc⟩).1 ∨ y < u.1) := by
  intro rem hrem
  induction rem with
  | zero =>
    refine ⟨⟨by simp [fwdRun], by simp [fwdRun], by simp [fwdRun], fun _ hi _ => by simp [fwdRun] at hi⟩,
      fun _ h => by simp [fwdRun] at h, fun _ h => by simp [fwdRun] at h,
      fun x _ h2 => by omega, fun _ h => by simp [fwdRun] at h, fun _ _ h => by simp [fwdRun] at h⟩
  | succ rem ih =>
    rcases ih (by omega) with ⟨hWF, hr1_act, hr2_act, hact_mem, hdisj, hr2_inv⟩
    rcases hWF with ⟨hpw1, hpw2, hle21, hcol⟩
    set idx := 2 * n - 1 - rem
    have hidx_lt : idx < 2 * n := by omega
    have hidx_lt' : 2 * n - 1 - rem < 2 * n := hidx_lt
    have hsub1 : 2 * n - rem = idx + 1 := by omega
    have hsub2 : 2 * n - (rem + 1) = idx := by omega
    rw [hsub1] at hr1_act hr2_act hact_mem hr2_inv
    set T := (fwdRun m.1 rem).1
    let v : Fin (2 * n) := ⟨idx, hidx_lt⟩
    change let st := fwdRun m.1 (rem + 1); _
    rw [hsub2]
    have hstep_eq : (fwdRun m.1 (rem + 1)).1 = (fwdStep m.1 T v).1 := by
      simp only [fwdRun, dif_pos hidx_lt']; rfl
    dsimp only
    rw [hstep_eq]
    simp only [fwdStep]
    split_ifs with hmv hlast1
    · -- Right endpoint: m v < v, insert a = (m v).1 into T.r1
      set a := (m.1.1 v).1
      have ha_lt : a < idx := hmv
      have ha_not1 : a ∉ T.r1 := fun ha1 => by
        have h := (hr1_act a ha1).2 (m.1.1 v).2
        have hma : m.1.1 ⟨a, (m.1.1 v).2⟩ = v := pm_invol m.1 v
        rw [hma] at h; dsimp only [v] at h; omega
      have ha_not2 : a ∉ T.r2 := fun ha2 => by
        have h := (hr2_act a ha2).2 (m.1.1 v).2
        have hma : m.1.1 ⟨a, (m.1.1 v).2⟩ = v := pm_invol m.1 v
        rw [hma] at h; dsimp only [v] at h; omega
      cases hins : r1Insert a T.r1 with
      | mk r1' ob =>
        cases ob with
        | none =>
          have hall := (r1Insert_none_iff a T.r1).mp (by rw [hins])
          have hr1'_eq : r1' = T.r1 ++ [a] := by
            have := r1Insert_none_eq a T.r1 hall; rw [this] at hins; injection hins with h; exact h.symm
          subst hr1'_eq
          have hall_lt : ∀ x ∈ T.r1, x < a := fun x hx =>
            lt_of_le_of_ne (hall x hx) (fun h => ha_not1 (h ▸ hx))
          refine ⟨⟨list_pairwise_lt_concat hpw1 hall_lt, hpw2, by simp; omega, ?_⟩,
            ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi2 hi1'
            have hi1 : i < T.r1.length := Nat.lt_of_lt_of_le hi2 hle21
            rw [List.getElem_append_left hi1]
            exact hcol i hi2 hi1
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · rcases hr1_act x hx with ⟨h1, h2⟩
              have hne : x ≠ idx := fun h => by
                have h2' := h2 (by omega)
                have hv_eq : (⟨x, by omega⟩ : Fin (2 * n)) = v := Fin.ext h
                rw [hv_eq] at h2'; exact absurd h2' (by omega)
              exact ⟨by omega, fun hx2n => by have := h2 hx2n; omega⟩
            · subst hx
              have hma : m.1.1 ⟨a, (m.1.1 v).2⟩ = v := pm_invol m.1 v
              exact ⟨ha_lt, fun hx2n => by rw [hma]⟩
          · intro x hx
            rcases hr2_act x hx with ⟨h1, h2⟩
            have hne : x ≠ idx := fun h => by
              have h2' := h2 (by omega)
              have hv_eq : (⟨x, by omega⟩ : Fin (2 * n)) = v := Fin.ext h
              rw [hv_eq] at h2'; exact absurd h2' (by omega)
            exact ⟨by omega, fun hx2n => by have := h2 hx2n; omega⟩
          · intro x hx1 hx2
            by_cases hxm : (m.1.1 x).1 = idx
            · have : x = m.1.1 v := by rw [← pm_invol m.1 x]; exact congr_arg m.1.1 (Fin.ext hxm)
              left; simp [this, a]
            · rcases hact_mem x (by omega) (by omega) with h1 | h2
              · exact Or.inl (by simp [h1])
              · exact Or.inr h2
          · intro x ⟨hx1, hx2⟩
            rw [List.mem_append, List.mem_singleton] at hx1
            rcases hx1 with hx1 | hx1
            · exact hdisj x ⟨hx1, hx2⟩
            · rw [hx1] at hx2; exact ha_not2 hx2
          · intro c hc hc2
            rcases hr2_inv c hc hc2 with ⟨u, h1, h2, h3, h4, h5⟩
            refine ⟨u, h1, h2, by omega, h4, fun y hy hy1 hyc => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hy1
            rcases hy1 with hy1 | hy1
            · exact h5 y hy hy1 hyc
            · left
              have hma : m.1.1 ⟨y, hy⟩ = v := by
                have : (⟨y, hy⟩ : Fin (2 * n)) = m.1.1 v := Fin.ext hy1
                rw [this, pm_invol]
              rw [hma]
              have hc_act := (hr2_act c hc2).2 hc
              show idx < (m.1.1 ⟨c, hc⟩).1; omega
        | some b =>
          rcases r1Insert_some_props a T.r1 hpw1 ha_not1 hins with
            ⟨hpw1', hlen1', hab, hb_mem1, hmem1', hle1', k_idx, hk_idx, hk_idx', hk_b, hk_a, hoth⟩
          have hb_act := hr1_act b hb_mem1
          have hb_lt2n : b < 2 * n := by omega
          -- Crucial step: show every c ∈ T.r2 satisfies c < b (using m.2 : IsThreeNoncrossing)!
          have hr2_lt_b : ∀ c ∈ T.r2, c < b := by
            intro c hc2
            have hc_act := hr2_act c hc2
            have hc_lt2n : c < 2 * n := by omega
            have hcb_ne : c ≠ b := fun h => hdisj b ⟨hb_mem1, h ▸ hc2⟩
            by_contra hge
            have hbc : b < c := lt_of_le_of_ne (le_of_not_gt hge) hcb_ne.symm
            rcases hr2_inv c hc_lt2n hc2 with ⟨u, huc, hcmu, hmu_ge, hmu_mc, h5⟩
            have hcase := h5 b hb_lt2n hb_mem1 hbc
            rcases hcase with hmb_mc | hbu
            · -- Case A: a < b < c < m a = idx < m b < m c -> 3-crossing!
              apply m.2
              refine ⟨⟨a, by omega⟩, ⟨b, hb_lt2n⟩, ⟨c, hc_lt2n⟩, hab, hbc, ?_, ?_, hmb_mc⟩
              · have hma : m.1.1 ⟨a, by omega⟩ = v := pm_invol m.1 v
                rw [hma]
                have hc_ne : c ≠ idx := fun h => by
                  have h2' := hc_act.2 hc_lt2n
                  have hv_eq : (⟨c, hc_lt2n⟩ : Fin (2 * n)) = v := Fin.ext h
                  rw [hv_eq] at h2'; exact absurd h2' (by omega)
                show c < idx; omega
              · have hma : m.1.1 ⟨a, by omega⟩ = v := pm_invol m.1 v
                rw [hma]
                have hb2 := hb_act.2 hb_lt2n
                show idx < (m.1.1 ⟨b, hb_lt2n⟩).1; omega
            · -- Case B: a < u < c < m a = idx < m u < m c -> 3-crossing!
              apply m.2
              refine ⟨⟨a, by omega⟩, u, ⟨c, hc_lt2n⟩, show a < u.1 by exact lt_trans hab hbu, huc, ?_, ?_, hmu_mc⟩
              · have hma : m.1.1 ⟨a, by omega⟩ = v := pm_invol m.1 v
                rw [hma]
                have hc_ne : c ≠ idx := fun h => by
                  have h2' := hc_act.2 hc_lt2n
                  have hv_eq : (⟨c, hc_lt2n⟩ : Fin (2 * n)) = v := Fin.ext h
                  rw [hv_eq] at h2'; exact absurd h2' (by omega)
                show c < idx; omega
              · have hma : m.1.1 ⟨a, by omega⟩ = v := pm_invol m.1 v
                rw [hma]
                show idx < (m.1.1 u).1; omega
          -- Deduce T.r2.length ≤ k_idx (and hence T.r2.length < T.r1.length and r1'[T.r2.length] < b)!
          have hk_ge_r2 : T.r2.length ≤ k_idx := by
            by_contra hlt
            have hcol_k := hcol k_idx (by omega) hk_idx
            rw [hk_b] at hcol_k
            exact lt_irrefl b (lt_trans hcol_k (hr2_lt_b _ (List.getElem_mem _)))
          refine ⟨⟨hpw1', list_pairwise_lt_concat hpw2 hr2_lt_b, by simp [hlen1']; omega, ?_⟩,
            ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi2 hi1'
            dsimp only at hi2 hi1' ⊢
            simp only [List.length_append, List.length_singleton] at hi2
            by_cases hil : i < T.r2.length
            · rw [List.getElem_append_left hil]
              exact lt_of_le_of_lt (hle1' i (Nat.lt_of_lt_of_le hil hle21) hi1') (hcol i hil (Nat.lt_of_lt_of_le hil hle21))
            · have hieq : i = T.r2.length := by omega
              subst hieq
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              rcases eq_or_lt_of_le hk_ge_r2 with hEq | hLt
              · subst hEq; rw [hk_a]; exact hab
              · rw [hoth T.r2.length (by omega) hi1' (ne_of_lt hLt)]
                rw [← hk_b]
                exact List.pairwise_iff_getElem.mp hpw1 T.r2.length k_idx (by omega) hk_idx hLt
          · intro x hx
            rcases (hmem1' x).mp hx with hx | ⟨hx1, _⟩
            · subst hx
              have hma : m.1.1 ⟨a, (m.1.1 v).2⟩ = v := pm_invol m.1 v
              exact ⟨ha_lt, fun hx2n => by rw [hma]⟩
            · rcases hr1_act x hx1 with ⟨h1, h2⟩
              have hne : x ≠ idx := fun h => by
                have h2' := h2 (by omega)
                have hv_eq : (⟨x, by omega⟩ : Fin (2 * n)) = v := Fin.ext h
                rw [hv_eq] at h2'; exact absurd h2' (by omega)
              exact ⟨by omega, fun hx2n => by have := h2 hx2n; omega⟩
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · rcases hr2_act x hx with ⟨h1, h2⟩
              have hne : x ≠ idx := fun h => by
                have h2' := h2 (by omega)
                have hv_eq : (⟨x, by omega⟩ : Fin (2 * n)) = v := Fin.ext h
                rw [hv_eq] at h2'; exact absurd h2' (by omega)
              exact ⟨by omega, fun hx2n => by have := h2 hx2n; omega⟩
            · rw [hx]
              have hne : b ≠ idx := fun h => by
                have h2' := hb_act.2 hb_lt2n
                have hv_eq : (⟨b, hb_lt2n⟩ : Fin (2 * n)) = v := Fin.ext h
                rw [hv_eq] at h2'; exact absurd h2' (by omega)
              exact ⟨by omega, fun hx2n => by have := hb_act.2 hx2n; omega⟩
          · intro x hx1 hx2
            by_cases hxm : (m.1.1 x).1 = idx
            · have : x = m.1.1 v := by rw [← pm_invol m.1 x]; exact congr_arg m.1.1 (Fin.ext hxm)
              left; exact (hmem1' x.1).mpr (Or.inl (by simp [this, a]))
            · rcases hact_mem x (by omega) (by omega) with h1 | h2
              · by_cases hxb : x.1 = b
                · right; simp [hxb]
                · left; exact (hmem1' x.1).mpr (Or.inr ⟨h1, hxb⟩)
              · right; simp [h2]
          · intro x ⟨hx1, hx2⟩
            rw [List.mem_append, List.mem_singleton] at hx2
            rcases (hmem1' x).mp hx1 with hx1 | ⟨hx1', hxb⟩
            · rw [hx1] at hx2
              rcases hx2 with hx2 | hEq
              · exact ha_not2 hx2
              · exact lt_irrefl a (hEq ▸ hab)
            · rcases hx2 with hx2 | hx2
              · exact hdisj x ⟨hx1', hx2⟩
              · exact hxb hx2
          · intro c hc hc2
            rw [List.mem_append, List.mem_singleton] at hc2
            rcases hc2 with hc2 | hcb
            · rcases hr2_inv c hc hc2 with ⟨u, h1, h2, h3, h4, h5⟩
              refine ⟨u, h1, h2, by omega, h4, fun y hy hy1 hyc => ?_⟩
              rcases (hmem1' y).mp hy1 with hya | ⟨hy1', _⟩
              · left
                have hma : m.1.1 ⟨y, hy⟩ = v := by
                  have : (⟨y, hy⟩ : Fin (2 * n)) = m.1.1 v := Fin.ext hya
                  rw [this, pm_invol]
                rw [hma]
                have hc_act := (hr2_act c hc2).2 hc
                show idx < (m.1.1 ⟨c, hc⟩).1; omega
              · exact h5 y hy hy1' hyc
            · -- Newly bumped element c = b! Witness u = ⟨a, _⟩!
              subst c
              have hma : m.1.1 ⟨a, (m.1.1 v).2⟩ = v := pm_invol m.1 v
              have hb_ne_idx : b ≠ idx := fun h => by
                have h2' := hb_act.2 hb_lt2n
                have hv_eq : (⟨b, hb_lt2n⟩ : Fin (2 * n)) = v := Fin.ext h
                rw [hv_eq] at h2'; exact absurd h2' (by omega)
              have hb2 := hb_act.2 hb_lt2n
              refine ⟨⟨a, (m.1.1 v).2⟩, hab, ?_, by rw [hma], ?_, fun y hy hy1 hyb => ?_⟩
              · rw [hma]; show b < idx; omega
              · rw [hma]; show idx < (m.1.1 ⟨b, hb_lt2n⟩).1; omega
              · rcases (hmem1' y).mp hy1 with hya | ⟨hy1', _⟩
                · left
                  have hmy : m.1.1 ⟨y, hy⟩ = v := by
                    have : (⟨y, hy⟩ : Fin (2 * n)) = m.1.1 v := Fin.ext hya
                    rw [this, pm_invol]
                  rw [hmy]; show idx < (m.1.1 ⟨b, hb_lt2n⟩).1; omega
                · right
                  rcases List.getElem_of_mem hy1' with ⟨jy, hjy, hjy_eq⟩
                  have hjy_lt : jy < k_idx := by
                    by_contra hge
                    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
                    · omega
                    · have := List.pairwise_iff_getElem.mp hpw1 k_idx jy hk_idx hjy hgt; omega
                  have h1 : r1'[jy]'(by omega) = y := by rw [hoth jy hjy (by omega) (ne_of_lt hjy_lt), hjy_eq]
                  have h2 := List.pairwise_iff_getElem.mp hpw1' jy k_idx (by omega) hk_idx' hjy_lt
                  rw [h1, hk_a] at h2; exact h2
    · -- Left endpoint: v < m v and v = last of T.r1 -> pop T.r1!
      have hv_lt : v < m.1.1 v := lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 v).symm
      have hall_le1 : ∀ x ∈ T.r1, x ≤ idx := fun x hx => by have := (hr1_act x hx).1; omega
      have hall_le2 : ∀ x ∈ T.r2, x ≤ idx := fun x hx => by have := (hr2_act x hx).1; omega
      have hr1_ne : T.r1 ≠ [] := by intro h; rw [h] at hlast1; cases hlast1
      have hgl1 : T.r1.getLast hr1_ne = idx := by
        rw [List.getLast?_eq_some_getLast hr1_ne] at hlast1; injection hlast1
      have hr1_eq : T.r1 = T.r1.dropLast ++ [idx] := by
        rw [← hgl1]; exact (List.dropLast_append_getLast hr1_ne).symm
      have hv_not2 : idx ∉ T.r2 := fun h => hdisj idx ⟨mem_of_getLast?_eq_some hlast1, h⟩
      have hlen_lt : T.r2.length < T.r1.length := by
        rcases eq_or_lt_of_le hle21 with hEq | hLt
        · exfalso
          have hpos : 0 < T.r2.length := by
            have : 0 < T.r1.length := List.length_pos_of_ne_nil hr1_ne; omega
          have hcol_last := hcol (T.r2.length - 1) (by omega) (by omega)
          have h1 : T.r1[T.r2.length - 1]'(by omega) = idx := by
            have : T.r2.length - 1 = T.r1.length - 1 := by omega
            simp only [this, ← List.getLast_eq_getElem hr1_ne, hgl1]
          have h2 := hall_le2 _ (List.getElem_mem (n := T.r2.length - 1) (by omega))
          omega
        · exact hLt
      have hdl1_lt : ∀ x ∈ T.r1.dropLast, x < idx := fun x hx => by
        have hpw' := hpw1; rw [hr1_eq, List.pairwise_append] at hpw'
        exact hpw'.2.2 x hx idx (by simp)
      refine ⟨⟨list_pairwise_lt_dropLast hpw1, hpw2, by simp; omega, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi2 hi1'
        dsimp only at hi2 hi1' ⊢
        rw [List.getElem_dropLast hi1']; exact hcol i hi2 (Nat.lt_of_lt_of_le hi2 hle21)
      · intro x hx
        exact ⟨hdl1_lt x hx, fun hx2n => Nat.le_of_succ_le ((hr1_act x (List.dropLast_subset _ hx)).2 hx2n)⟩
      · intro x hx
        have hne : x ≠ idx := fun h => hv_not2 (h ▸ hx)
        exact ⟨lt_of_le_of_ne (hall_le2 x hx) hne, fun hx2n => Nat.le_of_succ_le ((hr2_act x hx).2 hx2n)⟩
      · intro x hx1 hx2
        have hxm : idx + 1 ≤ (m.1.1 x).1 := by
          have hne : (m.1.1 x).1 ≠ idx := fun h => by
            have hxmv : x = m.1.1 v := by rw [← pm_invol m.1 x]; exact congr_arg m.1.1 (Fin.ext h)
            have hvlt : idx < (m.1.1 v).1 := hv_lt
            rw [hxmv] at hx1; omega
          omega
        rcases hact_mem x (by omega) hxm with h1 | h2
        · left; rw [hr1_eq, List.mem_append, List.mem_singleton] at h1
          exact h1.resolve_right (ne_of_lt hx1)
        · right; exact h2
      · intro x ⟨hx1, hx2⟩; exact hdisj x ⟨List.dropLast_subset _ hx1, hx2⟩
      · intro c hc hc2
        rcases hr2_inv c hc hc2 with ⟨u, h1, h2, h3, h4, h5⟩
        exact ⟨u, h1, h2, by omega, h4, fun y hy hy1 hyc => h5 y hy (List.dropLast_subset _ hy1) hyc⟩
    · -- Left endpoint: v < m v and v ≠ last of T.r1, so v must be last of T.r2!
      have hv_lt : v < m.1.1 v := lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 v).symm
      have hv_in : idx ∈ T.r1 ∨ idx ∈ T.r2 :=
        hact_mem v (show v.1 < idx + 1 by dsimp only [v]; omega) (show idx + 1 ≤ (m.1.1 v).1 from hv_lt)
      have hall_le1 : ∀ x ∈ T.r1, x ≤ idx := fun x hx => by have := (hr1_act x hx).1; omega
      have hall_le2 : ∀ x ∈ T.r2, x ≤ idx := fun x hx => by have := (hr2_act x hx).1; omega
      have hv_not1 : idx ∉ T.r1 := by
        intro h1
        have hr1_ne : T.r1 ≠ [] := List.ne_nil_of_mem h1
        have hgl : T.r1.getLast hr1_ne = idx := by
          have hle := hall_le1 _ (List.getLast_mem hr1_ne)
          have hge : idx ≤ T.r1.getLast hr1_ne := by
            have h1' := h1
            rw [← List.dropLast_append_getLast hr1_ne, List.mem_append, List.mem_singleton] at h1'
            rcases h1' with hdl | hEq
            · have hpw' := hpw1; rw [← List.dropLast_append_getLast hr1_ne, List.pairwise_append] at hpw'
              exact le_of_lt (hpw'.2.2 idx hdl _ (by simp))
            · exact le_of_eq hEq
          omega
        exact hlast1 (by rw [List.getLast?_eq_some_getLast hr1_ne, hgl])
      have hv_in2 : idx ∈ T.r2 := hv_in.resolve_left hv_not1
      have hr2_ne : T.r2 ≠ [] := List.ne_nil_of_mem hv_in2
      have hgl2 : T.r2.getLast hr2_ne = idx := by
        have hle := hall_le2 _ (List.getLast_mem hr2_ne)
        have hge : idx ≤ T.r2.getLast hr2_ne := by
          have hv2' := hv_in2
          rw [← List.dropLast_append_getLast hr2_ne, List.mem_append, List.mem_singleton] at hv2'
          rcases hv2' with hdl | hEq
          · have hpw' := hpw2; rw [← List.dropLast_append_getLast hr2_ne, List.pairwise_append] at hpw'
            exact le_of_lt (hpw'.2.2 idx hdl _ (by simp))
          · exact le_of_eq hEq
        omega
      have hr2_eq : T.r2 = T.r2.dropLast ++ [idx] := by
        rw [← hgl2]; exact (List.dropLast_append_getLast hr2_ne).symm
      have hdl2_lt : ∀ x ∈ T.r2.dropLast, x < idx := fun x hx => by
        have hpw' := hpw2; rw [hr2_eq, List.pairwise_append] at hpw'
        exact hpw'.2.2 x hx idx (by simp)
      refine ⟨⟨hpw1, list_pairwise_lt_dropLast hpw2, by simp; omega, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi2 hi1
        dsimp only at hi2 hi1 ⊢
        rw [List.getElem_dropLast hi2]; exact hcol i (by simp at hi2; omega) hi1
      · intro x hx
        have hne : x ≠ idx := fun h => hv_not1 (h ▸ hx)
        exact ⟨lt_of_le_of_ne (hall_le1 x hx) hne, fun hx2n => Nat.le_of_succ_le ((hr1_act x hx).2 hx2n)⟩
      · intro x hx
        exact ⟨hdl2_lt x hx, fun hx2n => Nat.le_of_succ_le ((hr2_act x (List.dropLast_subset _ hx)).2 hx2n)⟩
      · intro x hx1 hx2
        have hxm : idx + 1 ≤ (m.1.1 x).1 := by
          have hne : (m.1.1 x).1 ≠ idx := fun h => by
            have hxmv : x = m.1.1 v := by rw [← pm_invol m.1 x]; exact congr_arg m.1.1 (Fin.ext h)
            have hvlt : idx < (m.1.1 v).1 := hv_lt
            rw [hxmv] at hx1; omega
          omega
        rcases hact_mem x (by omega) hxm with h1 | h2
        · left; exact h1
        · right; rw [hr2_eq, List.mem_append, List.mem_singleton] at h2
          exact h2.resolve_right (ne_of_lt hx1)
      · intro x ⟨hx1, hx2⟩; exact hdisj x ⟨hx1, List.dropLast_subset _ hx2⟩
      · intro c hc hc2
        rcases hr2_inv c hc (List.dropLast_subset _ hc2) with ⟨u, h1, h2, h3, h4, h5⟩
        exact ⟨u, h1, h2, by omega, h4, h5⟩

-- Extract the OctantWalk from fwdRun on m : Matching3NC n
private def pmToWalk {n : ℕ} (m : Matching3NC n) : OctantWalk n :=
  let w := (fwdRun m.1 (2 * n)).2
  -- Show walkPos w k = ((fwdRun m.1 (2n - k)).1.r1.length, (fwdRun m.1 (2n - k)).1.r2.length)!
  have hpos : ∀ k ≤ 2 * n,
      walkPos w k = (((fwdRun m.1 (2 * n - k)).1.r1.length : ℤ),
                     ((fwdRun m.1 (2 * n - k)).1.r2.length : ℤ)) := by
    intro k hk
    induction k with
    | zero =>
      have inv := fwdRun_invariants m (2 * n) le_rfl
      have hr1 : (fwdRun m.1 (2 * n)).1.r1 = [] := by
        cases h : (fwdRun m.1 (2 * n)).1.r1 with
        | nil => rfl
        | cons x _ => have := (inv.2.1 x (by simp [h])).1; omega
      have hr2 : (fwdRun m.1 (2 * n)).1.r2 = [] := by
        cases h : (fwdRun m.1 (2 * n)).1.r2 with
        | nil => rfl
        | cons x _ => have := (inv.2.2.1 x (by simp [h])).1; omega
      simp [walkPos, hr1, hr2]
    | succ k ih =>
      have hklt : k < 2 * n := by omega
      have hprev := ih (by omega)
      -- First: w ⟨k, hklt⟩ = (fwdRun m.1 (2n - k)).2 ⟨k, hklt⟩ = (fwdStep m.1 T_{k+1} ⟨k, hklt⟩).2
      have hw_eq : ∀ rem ≤ 2 * n, 2 * n - rem ≤ k →
          (fwdRun m.1 rem).2 ⟨k, hklt⟩ = (fwdStep m.1 (fwdRun m.1 (2 * n - (k + 1))).1 ⟨k, hklt⟩).2 := by
        intro rem hrem hkle
        induction rem with
        | zero => omega
        | succ rem ih2 =>
          set idx := 2 * n - 1 - rem
          have hidx_lt : idx < 2 * n := by omega
          have hidx_lt' : 2 * n - 1 - rem < 2 * n := hidx_lt
          simp only [fwdRun, dif_pos hidx_lt']
          by_cases hkeq : (⟨k, hklt⟩ : Fin (2 * n)) = ⟨2 * n - 1 - rem, hidx_lt'⟩
          · have hkeq' : k = idx := congr_arg Fin.val hkeq
            have hrem_eq : rem = 2 * n - (k + 1) := by omega
            rw [if_pos hkeq, ← hkeq, hrem_eq]
          · simp only [if_neg hkeq]
            have : k ≠ idx := fun h => hkeq (Fin.ext h)
            exact ih2 (by omega) (by omega)
      have hw_k := hw_eq (2 * n) le_rfl (by omega)
      have hstep_T : (fwdRun m.1 (2 * n - k)).1 =
          (fwdStep m.1 (fwdRun m.1 (2 * n - (k + 1))).1 ⟨k, hklt⟩).1 := by
        have hsub : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
        rw [hsub]
        have hidx_eq : 2 * n - 1 - (2 * n - (k + 1)) = k := by omega
        simp only [fwdRun, hidx_eq, dif_pos hklt]
      set T1 := (fwdRun m.1 (2 * n - (k + 1))).1
      have inv1 := fwdRun_invariants m (2 * n - (k + 1)) (by omega)
      have hsub_idx : 2 * n - (2 * n - (k + 1)) = k + 1 := by omega
      dsimp only at inv1
      rw [hsub_idx] at inv1
      have hw_k' : w ⟨k, hklt⟩ = (fwdStep m.1 T1 ⟨k, hklt⟩).2 := hw_k
      simp only [walkPos, dif_pos hklt, hprev, hw_k', hstep_T]
      simp only [fwdStep]
      split_ifs with hmv hlast1
      · cases hins : r1Insert (m.1.1 ⟨k, hklt⟩).1 T1.r1 with
        | mk r1' ob =>
          cases ob with
          | none =>
            have hall := (r1Insert_none_iff _ _).mp (by rw [hins])
            have heq := r1Insert_none_eq _ _ hall
            rw [heq] at hins; injection hins with hr1'; subst hr1'
            simp [stepDelta]
          | some b =>
            have ha_not1 : (m.1.1 ⟨k, hklt⟩).1 ∉ T1.r1 := fun h => by
              have h2 := (inv1.2.1 _ h).2 (m.1.1 ⟨k, hklt⟩).2
              have hma : m.1.1 ⟨(m.1.1 ⟨k, hklt⟩).1, (m.1.1 ⟨k, hklt⟩).2⟩ = ⟨k, hklt⟩ := pm_invol m.1 _
              rw [hma] at h2; dsimp only at h2; omega
            have hlen := (r1Insert_some_props _ _ inv1.1.1 ha_not1 hins).2.1
            simp [stepDelta, hlen]; rfl
      · have hr1_ne : T1.r1 ≠ [] := by intro h; rw [h] at hlast1; cases hlast1
        have hpos1 : 0 < T1.r1.length := List.length_pos_of_ne_nil hr1_ne
        simp [stepDelta]; omega
      · have hv_lt : ⟨k, hklt⟩ < m.1.1 ⟨k, hklt⟩ :=
          lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 ⟨k, hklt⟩).symm
        have hv_in : k ∈ T1.r1 ∨ k ∈ T1.r2 :=
          inv1.2.2.2.1 ⟨k, hklt⟩ (Nat.lt_succ_self k) (show k + 1 ≤ (m.1.1 ⟨k, hklt⟩).1 from hv_lt)
        have hv_not1 : k ∉ T1.r1 := by
          intro h1
          have hr1_ne : T1.r1 ≠ [] := List.ne_nil_of_mem h1
          have hall_le : ∀ x ∈ T1.r1, x ≤ k := fun x hx => by have := (inv1.2.1 x hx).1; omega
          have hgl : T1.r1.getLast hr1_ne = k := by
            have hle := hall_le _ (List.getLast_mem hr1_ne)
            have hge : k ≤ T1.r1.getLast hr1_ne := by
              have h1' := h1
              rw [← List.dropLast_append_getLast hr1_ne, List.mem_append, List.mem_singleton] at h1'
              rcases h1' with hdl | hEq
              · have hpw' := inv1.1.1; rw [← List.dropLast_append_getLast hr1_ne, List.pairwise_append] at hpw'
                exact le_of_lt (hpw'.2.2 k hdl _ (by simp))
              · exact le_of_eq hEq
            omega
          exact hlast1 (by rw [List.getLast?_eq_some_getLast hr1_ne, hgl])
        have hr2_ne : T1.r2 ≠ [] := List.ne_nil_of_mem (hv_in.resolve_left hv_not1)
        have hpos2 : 0 < T1.r2.length := List.length_pos_of_ne_nil hr2_ne
        simp [stepDelta]; omega
  ⟨w, ⟨fun t ht => by
    rw [hpos t ht]
    have hwf := (fwdRun_invariants m (2 * n - t) (by omega)).1
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hwf.2.2.1⟩,
   by rw [hpos (2 * n) le_rfl]; simp [fwdRun]⟩⟩

-- Backward step exact inverse of forward step on m : Matching3NC n
private lemma bwdStep_fwdStep {n : ℕ} (m : Matching3NC n) (k : ℕ) (hk : k < 2 * n) :
    let T1 := (fwdRun m.1 (2 * n - (k + 1))).1
    let res := fwdStep m.1 T1 ⟨k, hk⟩
    bwdStep res.1 k res.2 = (T1, if m.1.1 ⟨k, hk⟩ < ⟨k, hk⟩ then some (m.1.1 ⟨k, hk⟩).1 else none) := by
  intro T1 res
  have inv1 := fwdRun_invariants m (2 * n - (k + 1)) (by omega)
  have hsub : 2 * n - (2 * n - (k + 1)) = k + 1 := by omega
  dsimp only at inv1
  rw [hsub] at inv1
  dsimp only [res, fwdStep]
  split_ifs with hmv hlast1
  · cases hins : r1Insert (m.1.1 ⟨k, hk⟩).1 T1.r1 with
    | mk r1' ob =>
      cases ob with
      | none =>
        have hall := (r1Insert_none_iff _ _).mp (by rw [hins])
        have heq := r1Insert_none_eq _ _ hall
        rw [heq] at hins; injection hins with hr1'; subst hr1'
        simp [bwdStep]
      | some b =>
        have hrb := r1RevBump_of_r1Insert _ T1.r1 r1' b inv1.1.1 hins
        simp [bwdStep, hrb]
  · have hr1_ne : T1.r1 ≠ [] := by intro h; rw [h] at hlast1; cases hlast1
    have hgl : T1.r1.getLast hr1_ne = k := by
      rw [List.getLast?_eq_some_getLast hr1_ne] at hlast1; injection hlast1
    simp [bwdStep, ← hgl, List.dropLast_append_getLast hr1_ne]
  · have hv_lt : ⟨k, hk⟩ < m.1.1 ⟨k, hk⟩ :=
      lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 ⟨k, hk⟩).symm
    have hv_in : k ∈ T1.r1 ∨ k ∈ T1.r2 :=
      inv1.2.2.2.1 ⟨k, hk⟩ (Nat.lt_succ_self k) (show k + 1 ≤ (m.1.1 ⟨k, hk⟩).1 from hv_lt)
    have hv_not1 : k ∉ T1.r1 := by
      intro h1
      have hr1_ne : T1.r1 ≠ [] := List.ne_nil_of_mem h1
      have hall_le : ∀ x ∈ T1.r1, x ≤ k := fun x hx => by have := (inv1.2.1 x hx).1; omega
      have hgl : T1.r1.getLast hr1_ne = k := by
        have hle := hall_le _ (List.getLast_mem hr1_ne)
        have hge : k ≤ T1.r1.getLast hr1_ne := by
          have h1' := h1
          rw [← List.dropLast_append_getLast hr1_ne, List.mem_append, List.mem_singleton] at h1'
          rcases h1' with hdl | hEq
          · have hpw' := inv1.1.1; rw [← List.dropLast_append_getLast hr1_ne, List.pairwise_append] at hpw'
            exact le_of_lt (hpw'.2.2 k hdl _ (by simp))
          · exact le_of_eq hEq
        omega
      exact hlast1 (by rw [List.getLast?_eq_some_getLast hr1_ne, hgl])
    have hv_in2 : k ∈ T1.r2 := hv_in.resolve_left hv_not1
    have hr2_ne : T1.r2 ≠ [] := List.ne_nil_of_mem hv_in2
    have hall_le2 : ∀ x ∈ T1.r2, x ≤ k := fun x hx => by have := (inv1.2.2.1 x hx).1; omega
    have hgl2 : T1.r2.getLast hr2_ne = k := by
      have hle := hall_le2 _ (List.getLast_mem hr2_ne)
      have hge : k ≤ T1.r2.getLast hr2_ne := by
        have hv2' := hv_in2
        rw [← List.dropLast_append_getLast hr2_ne, List.mem_append, List.mem_singleton] at hv2'
        rcases hv2' with hdl | hEq
        · have hpw' := inv1.1.2.1; rw [← List.dropLast_append_getLast hr2_ne, List.pairwise_append] at hpw'
          exact le_of_lt (hpw'.2.2 k hdl _ (by simp))
        · exact le_of_eq hEq
      omega
    simp [bwdStep, ← hgl2, List.dropLast_append_getLast hr2_ne]

private lemma bwdRun_pmToWalk {n : ℕ} (m : Matching3NC n) :
    ∀ k ≤ 2 * n,
      (bwdRun (pmToWalk m).1 k).1 = (fwdRun m.1 (2 * n - k)).1 ∧
      ∀ i : Fin (2 * n), i.1 < k → (m.1.1 i).1 < k →
        (bwdRun (pmToWalk m).1 k).2 i.1 = some (m.1.1 i).1 := by
  intro k hk
  induction k with
  | zero =>
    have inv := fwdRun_invariants m (2 * n) le_rfl
    have hr1 : (fwdRun m.1 (2 * n)).1.r1 = [] := by
      cases h : (fwdRun m.1 (2 * n)).1.r1 with
      | nil => rfl
      | cons x _ => have := (inv.2.1 x (by simp [h])).1; omega
    have hr2 : (fwdRun m.1 (2 * n)).1.r2 = [] := by
      cases h : (fwdRun m.1 (2 * n)).1.r2 with
      | nil => rfl
      | cons x _ => have := (inv.2.2.1 x (by simp [h])).1; omega
    refine ⟨by cases hT : (fwdRun m.1 (2 * n)).1; simp only [hT] at hr1 hr2; simp [bwdRun, hr1, hr2],
      fun i hi => by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hTab, hMap⟩
    have hklt : k < 2 * n := by omega
    have hw_eq : (pmToWalk m).1 ⟨k, hklt⟩ =
        (fwdStep m.1 (fwdRun m.1 (2 * n - (k + 1))).1 ⟨k, hklt⟩).2 := by
      have hgen : ∀ rem ≤ 2 * n, 2 * n - rem ≤ k →
          (fwdRun m.1 rem).2 ⟨k, hklt⟩ = (fwdStep m.1 (fwdRun m.1 (2 * n - (k + 1))).1 ⟨k, hklt⟩).2 := by
        intro rem hrem hkle
        induction rem with
        | zero => omega
        | succ rem ih2 =>
          set idx := 2 * n - 1 - rem
          have hidx_lt : idx < 2 * n := by omega
          have hidx_lt' : 2 * n - 1 - rem < 2 * n := hidx_lt
          simp only [fwdRun, dif_pos hidx_lt']
          by_cases hkeq : (⟨k, hklt⟩ : Fin (2 * n)) = ⟨2 * n - 1 - rem, hidx_lt'⟩
          · have hkeq' : k = idx := congr_arg Fin.val hkeq
            have hrem_eq : rem = 2 * n - (k + 1) := by omega
            rw [if_pos hkeq, ← hkeq, hrem_eq]
          · simp only [if_neg hkeq]
            have : k ≠ idx := fun h => hkeq (Fin.ext h)
            exact ih2 (by omega) (by omega)
      exact hgen (2 * n) le_rfl (by omega)
    have hstep_T : (fwdRun m.1 (2 * n - k)).1 =
        (fwdStep m.1 (fwdRun m.1 (2 * n - (k + 1))).1 ⟨k, hklt⟩).1 := by
      have hsub : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
      rw [hsub]
      have hidx_eq : 2 * n - 1 - (2 * n - (k + 1)) = k := by omega
      simp only [fwdRun, hidx_eq, dif_pos hklt]
    have hbf := bwdStep_fwdStep m k hklt
    simp only [bwdRun, dif_pos hklt, hTab, hstep_T, hw_eq, hbf]
    split_ifs with hmv
    · refine ⟨trivial, fun i hi1 hi2 => ?_⟩
      by_cases hik : i.1 = k
      · simp only [if_pos hik]
        have : i = ⟨k, hklt⟩ := Fin.ext hik; subst this; rfl
      · by_cases hia : i.1 = (m.1.1 ⟨k, hklt⟩).1
        · simp only [if_neg hik, if_pos hia]
          have : i = m.1.1 ⟨k, hklt⟩ := Fin.ext hia
          rw [this, pm_invol]
        · simp only [if_neg hik, if_neg hia]
          have hmi_ne : (m.1.1 i).1 ≠ k := fun h => hia (by
            have : m.1.1 i = ⟨k, hklt⟩ := Fin.ext h
            rw [← this, pm_invol])
          exact hMap i (by omega) (by omega)
    · refine ⟨trivial, fun i hi1 hi2 => ?_⟩
      have hik : i.1 ≠ k := fun h => by
        have : i = ⟨k, hklt⟩ := Fin.ext h; subst this
        have hlt : ⟨k, hklt⟩ < m.1.1 ⟨k, hklt⟩ := lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 _).symm
        exact absurd hi2 (not_lt_of_ge (by omega))
      have hmi_ne : (m.1.1 i).1 ≠ k := fun h => by
        have : m.1.1 i = ⟨k, hklt⟩ := Fin.ext h
        have : i = m.1.1 ⟨k, hklt⟩ := by rw [← this, pm_invol]
        have hlt : ⟨k, hklt⟩ < m.1.1 ⟨k, hklt⟩ := lt_of_le_of_ne (le_of_not_gt hmv) (pm_ne m.1 _).symm
        rw [this] at hi1; exact absurd hi1 (not_lt_of_ge (by omega))
      exact hMap i (by omega) (by omega)

private noncomputable def matching3NC_equiv_octantWalk (n : ℕ) : Matching3NC n ≃ OctantWalk n where
  toFun := pmToWalk
  invFun w := ⟨walkToPM w, walkToPM_is3NC w⟩
  left_inv m := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have h1 := (bwdRun_pmToWalk m (2 * n) le_rfl).2 i i.2 (m.1.1 i).2
    have h2 := walkToPM_spec (pmToWalk m) i
    rw [h1] at h2; injection h2 with h3; exact Fin.ext h3.symm
  right_inv w := by
    apply Subtype.ext; funext i
    exact (fwdRun_walkToPM w (2 * n) le_rfl).2 i (by omega)

/-! ### Section 3: Diagonal bijection + 2-path reflection → `Nat.card (Matching3NC n) = a005700 n` -/

private def dyckH {n : ℕ} (p : Fin (2 * n) → Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 =>
      if h : t < 2 * n then
        dyckH p t + (if p ⟨t, h⟩ then 1 else -1)
      else dyckH p t

private def IsDyck {n : ℕ} (p : Fin (2 * n) → Bool) : Prop :=
  (∀ t ≤ 2 * n, 0 ≤ dyckH p t) ∧ dyckH p (2 * n) = 0

private abbrev Dyck (n : ℕ) : Type :=
  {p : Fin (2 * n) → Bool // IsDyck p}

private noncomputable instance (n : ℕ) : Fintype (Dyck n) := by
  classical exact Subtype.fintype _

private noncomputable instance (n : ℕ) : Fintype (OctantWalk n) := by
  classical exact Subtype.fintype _

private lemma dyckH_parity {n : ℕ} (p : Fin (2 * n) → Bool) (t : ℕ) (ht : t ≤ 2 * n) :
    (dyckH p t + (t : ℤ)) % 2 = 0 := by
  induction t with
  | zero => simp [dyckH]
  | succ t ih =>
    have htlt : t < 2 * n := by omega
    have hprev := ih (by omega)
    simp only [dyckH, dif_pos htlt]
    cases p ⟨t, htlt⟩ <;> simp <;> omega

private lemma dyckH_step {n : ℕ} (p : Fin (2 * n) → Bool) (t : ℕ) (ht : t < 2 * n) :
    dyckH p (t + 1) = dyckH p t + (if p ⟨t, ht⟩ then 1 else -1) := by
  simp [dyckH, dif_pos ht]

private lemma dyckH_congr {n₁ n₂ : ℕ} (p₁ : Fin (2 * n₁) → Bool) (p₂ : Fin (2 * n₂) → Bool)
    (k : ℕ) (hk1 : k ≤ 2 * n₁) (hk2 : k ≤ 2 * n₂)
    (h : ∀ j (hj : j < k), p₁ ⟨j, by omega⟩ = p₂ ⟨j, by omega⟩) :
    dyckH p₁ k = dyckH p₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dyckH_step p₁ k (by omega), dyckH_step p₂ k (by omega),
      ih (by omega) (by omega) (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private lemma dyckH_shift {n m : ℕ} (p : Fin (2 * n) → Bool) (q : Fin (2 * m) → Bool)
    (a b len : ℕ) (ha : a + len ≤ 2 * n) (hb : b + len ≤ 2 * m)
    (h : ∀ j (hj : j < len), p ⟨a + j, by omega⟩ = q ⟨b + j, by omega⟩) :
    dyckH p (a + len) - dyckH p a = dyckH q (b + len) - dyckH q b := by
  induction len with
  | zero => simp
  | succ len ih =>
    have h1 := dyckH_step p (a + len) (by omega)
    have h2 := dyckH_step q (b + len) (by omega)
    have hprev := ih (by omega) (by omega) (fun j hj => h j (by omega))
    have hstep := h len (Nat.lt_succ_self len)
    have ha' : a + (len + 1) = (a + len) + 1 := by omega
    have hb' : b + (len + 1) = (b + len) + 1 := by omega
    rw [ha', hb', h1, h2, hstep]
    omega

-- First-return decomposition: Dyck (n + 1) ≃ Σ k : Fin (n + 1), Dyck k × Dyck (n - k)
private def dyckConcat {k m : ℕ} (p : Dyck k) (q : Dyck m) : Dyck (k + m + 1) :=
  let fn : Fin (2 * (k + m + 1)) → Bool := fun i =>
    if h0 : i.1 = 0 then true
    else if h1 : i.1 ≤ 2 * k then p.1 ⟨i.1 - 1, by omega⟩
    else if h2 : i.1 = 2 * k + 1 then false
    else q.1 ⟨i.1 - (2 * k + 2), by omega⟩
  have h0 : dyckH fn 1 = 1 := by simp [dyckH, fn]
  have hpart1 : ∀ t ≤ 2 * k, dyckH fn (t + 1) = 1 + dyckH p.1 t := by
    intro t ht
    have hsh := dyckH_shift fn p.1 1 0 t (by omega) (by omega) (fun j hj => by
      simp only [fn, Nat.zero_add]
      have h1 : ¬ (1 + j = 0) := by omega
      have h2 : 1 + j ≤ 2 * k := by omega
      simp only [dif_neg h1, dif_pos h2]
      exact congr_arg p.1 (Fin.ext (by dsimp only; omega)))
    rw [h0] at hsh; simp only [dyckH, Nat.zero_add] at hsh
    have : 1 + t = t + 1 := by omega
    rw [← this]; omega
  have hret : dyckH fn (2 * k + 2) = 0 := by
    have h1 := hpart1 (2 * k) le_rfl
    rw [p.2.2, add_zero] at h1
    have hs := dyckH_step fn (2 * k + 1) (by omega)
    have hfn : fn ⟨2 * k + 1, by omega⟩ = false := by
      simp only [fn]; split_ifs <;> first | rfl | omega
    rw [hs, h1, hfn]; norm_num
  have hpart2 : ∀ t ≤ 2 * m, dyckH fn (2 * k + 2 + t) = dyckH q.1 t := by
    intro t ht
    have hsh := dyckH_shift fn q.1 (2 * k + 2) 0 t (by omega) (by omega) (fun j hj => by
      simp only [fn, Nat.zero_add]
      split_ifs <;> try omega
      exact congr_arg q.1 (Fin.ext (by dsimp only; omega)))
    rw [hret] at hsh; simp only [dyckH, Nat.zero_add] at hsh; omega
  ⟨fn, ⟨fun t ht => by
    by_cases ht0 : t = 0
    · subst ht0; simp [dyckH]
    · by_cases ht1 : t ≤ 2 * k + 1
      · have := hpart1 (t - 1) (by omega)
        have hteq : t - 1 + 1 = t := by omega
        rw [hteq] at this
        have hp := p.2.1 (t - 1) (by omega)
        omega
      · have := hpart2 (t - (2 * k + 2)) (by omega)
        have hteq : 2 * k + 2 + (t - (2 * k + 2)) = t := by omega
        rw [hteq] at this
        rw [this]; exact q.2.1 _ (by omega),
    by
      have := hpart2 (2 * m) le_rfl
      have htot : 2 * k + 2 + 2 * m = 2 * (k + m + 1) := by omega
      rw [htot] at this; rw [this, q.2.2]⟩⟩

private lemma dyckConcat_firstReturn {k m : ℕ} (p : Dyck k) (q : Dyck m) :
    dyckH (dyckConcat p q).1 (2 * k + 2) = 0 ∧
    ∀ t, 1 ≤ t → t < 2 * k + 2 → 0 < dyckH (dyckConcat p q).1 t := by
  have h0 : dyckH (dyckConcat p q).1 1 = 1 := by simp [dyckConcat, dyckH]
  have hpart1 : ∀ t ≤ 2 * k, dyckH (dyckConcat p q).1 (t + 1) = 1 + dyckH p.1 t := by
    intro t ht
    have hsh := dyckH_shift (dyckConcat p q).1 p.1 1 0 t (by omega) (by omega) (fun j hj => by
      simp only [dyckConcat, Nat.zero_add]
      split_ifs <;> try omega
      exact congr_arg p.1 (Fin.ext (by dsimp only; omega)))
    rw [h0] at hsh; simp only [dyckH, Nat.zero_add] at hsh
    have : 1 + t = t + 1 := by omega
    rw [← this]; omega
  constructor
  · have h1 := hpart1 (2 * k) le_rfl; rw [p.2.2, add_zero] at h1
    have hs := dyckH_step (dyckConcat p q).1 (2 * k + 1) (by omega)
    have hfn : (dyckConcat p q).1 ⟨2 * k + 1, by omega⟩ = false := by
      simp only [dyckConcat]; split_ifs <;> first | rfl | omega
    rw [hs, h1, hfn]; norm_num
  · intro t ht1 ht2
    have := hpart1 (t - 1) (by omega)
    have hteq : t - 1 + 1 = t := by omega
    rw [hteq] at this
    have hp := p.2.1 (t - 1) (by omega)
    omega

private lemma card_dyck_eq_catalan (n : ℕ) : Fintype.card (Dyck n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    rw [catalan_zero]
    have : Unique (Dyck 0) :=
      ⟨⟨⟨fun i => Fin.elim0 i, ⟨fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0; simp [dyckH], rfl⟩⟩⟩,
       fun x => by apply Subtype.ext; funext i; exact Fin.elim0 i⟩
    exact Fintype.card_unique
  | succ n =>
    rw [catalan_succ]
    -- First-return equivalence: Dyck (n + 1) ≃ Σ k : Fin (n + 1), Dyck k.1 × Dyck (n - k.1)
    have hfirst : ∀ r : Dyck (n + 1),
        ∃ k : Fin (n + 1), dyckH r.1 (2 * k.1 + 2) = 0 ∧
          ∀ t, 1 ≤ t → t < 2 * k.1 + 2 → 0 < dyckH r.1 t := by
      intro r
      have hex : ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 * (n + 1) ∧ dyckH r.1 s = 0 :=
        ⟨2 * (n + 1), by omega, le_rfl, r.2.2⟩
      let s := Nat.find hex
      have hs := Nat.find_spec hex
      have hpar := dyckH_parity r.1 s hs.2.1
      rw [hs.2.2, zero_add] at hpar
      have hs_even : s % 2 = 0 := by omega
      have hs_ge2 : 2 ≤ s := by omega
      have hs_eq : 2 * (s / 2 - 1) + 2 = s := by omega
      refine ⟨⟨s / 2 - 1, by omega⟩, by dsimp only; rw [hs_eq]; exact hs.2.2,
        fun t ht1 ht2 => ?_⟩
      dsimp only at ht2
      have hne : dyckH r.1 t ≠ 0 := fun h0 =>
        Nat.find_min hex (show t < s by omega) ⟨ht1, by omega, h0⟩
      have hge := r.2.1 t (by omega)
      omega
    -- Cast helper for Dyck (k + (n - k) + 1) ≃ Dyck (n + 1)
    let castDyck : ∀ {a b : ℕ}, a = b → Dyck a → Dyck b := fun h d => h ▸ d
    let fwd : (Σ k : Fin (n + 1), Dyck k.1 × Dyck (n - k.1)) → Dyck (n + 1) :=
      fun ⟨k, p, q⟩ => castDyck (show k.1 + (n - k.1) + 1 = n + 1 by omega) (dyckConcat p q)
    have hfwd_inj : Function.Injective fwd := by
      rintro ⟨k₁, p₁, q₁⟩ ⟨k₂, p₂, q₂⟩ heq
      have hfr1 := dyckConcat_firstReturn p₁ q₁
      have hfr2 := dyckConcat_firstReturn p₂ q₂
      have hdyck_eq : ∀ {a b : ℕ} (h : a = b) (d : Dyck a) (t : ℕ), dyckH (castDyck h d).1 t = dyckH d.1 t := by
        rintro a _ rfl d t; rfl
      have hk_eq : k₁ = k₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : dyckH (fwd ⟨k₁, p₁, q₁⟩).1 (2 * k₁.1 + 2) = 0 := by
            dsimp only [fwd]; rw [hdyck_eq]; exact hfr1.1
          have h2 : 0 < dyckH (fwd ⟨k₂, p₂, q₂⟩).1 (2 * k₁.1 + 2) := by
            dsimp only [fwd]; rw [hdyck_eq]; exact hfr2.2 _ (by omega) (by omega)
          rw [heq] at h1; omega
        · have h1 : dyckH (fwd ⟨k₂, p₂, q₂⟩).1 (2 * k₂.1 + 2) = 0 := by
            dsimp only [fwd]; rw [hdyck_eq]; exact hfr2.1
          have h2 : 0 < dyckH (fwd ⟨k₁, p₁, q₁⟩).1 (2 * k₂.1 + 2) := by
            dsimp only [fwd]; rw [hdyck_eq]; exact hfr1.2 _ (by omega) (by omega)
          rw [heq] at h2; omega
      subst hk_eq
      have hcat_eq : dyckConcat p₁ q₁ = dyckConcat p₂ q₂ := by
        have hcast_inj : ∀ {a b : ℕ} (h : a = b) (x y : Dyck a), castDyck h x = castDyck h y → x = y := by
          rintro a _ rfl x y h; exact h
        exact hcast_inj _ _ _ heq
      have hp_eq : p₁ = p₂ := by
        apply Subtype.ext; funext i
        have h := congr_fun (congr_arg Subtype.val hcat_eq) ⟨i.1 + 1, by omega⟩
        simp only [dyckConcat] at h
        have h0 : ¬ (i.1 + 1 = 0) := by omega
        have h1 : i.1 + 1 ≤ 2 * k₁.1 := by omega
        simp only [dif_neg h0, dif_pos h1] at h
        have hi_eq : (⟨i.1 + 1 - 1, by omega⟩ : Fin (2 * k₁.1)) = i := Fin.ext (by dsimp only; omega)
        rw [hi_eq] at h; exact h
      have hq_eq : q₁ = q₂ := by
        apply Subtype.ext; funext i
        have h := congr_fun (congr_arg Subtype.val hcat_eq) ⟨2 * k₁.1 + 2 + i.1, by omega⟩
        simp only [dyckConcat] at h
        split_ifs at h <;> try omega
        have hi_eq : (⟨2 * k₁.1 + 2 + i.1 - (2 * k₁.1 + 2), by omega⟩ : Fin (2 * (n - k₁.1))) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hi_eq] at h; exact h
      subst hp_eq hq_eq; rfl
    have hfwd_surj : Function.Surjective fwd := by
      intro r
      rcases hfirst r with ⟨k, hret, hpos⟩
      have hr0 : r.1 ⟨0, by omega⟩ = true := by
        have h1 : dyckH r.1 1 = dyckH r.1 0 + (if r.1 ⟨0, by omega⟩ then 1 else -1) :=
          dyckH_step r.1 0 (by omega)
        have hpos1 := hpos 1 le_rfl (by omega)
        have h00 : dyckH r.1 0 = 0 := rfl
        rw [h00, zero_add] at h1
        by_contra h
        have hf : r.1 ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr h
        rw [hf] at h1; simp at h1; omega
      have h1 : dyckH r.1 1 = 1 := by
        have hs := dyckH_step r.1 0 (by omega)
        rw [hr0] at hs; exact hs
      let pfn : Fin (2 * k.1) → Bool := fun i => r.1 ⟨i.1 + 1, by omega⟩
      have hp_sh : ∀ t ≤ 2 * k.1, dyckH pfn t = dyckH r.1 (t + 1) - 1 := by
        intro t ht
        have hsh := dyckH_shift r.1 pfn 1 0 t (by omega) (by omega) (fun j hj => by
          simp only [pfn, Nat.zero_add]; exact congr_arg r.1 (Fin.ext (by dsimp only; omega)))
        rw [h1] at hsh; simp only [dyckH, Nat.zero_add] at hsh
        have : 1 + t = t + 1 := by omega
        rw [← this]; omega
      have hr_ret_step : r.1 ⟨2 * k.1 + 1, by omega⟩ = false := by
        have hs := dyckH_step r.1 (2 * k.1 + 1) (by omega)
        have hpos' := hpos (2 * k.1 + 1) (by omega) (by omega)
        rw [hret] at hs
        by_contra h
        have ht' : r.1 ⟨2 * k.1 + 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false h
        rw [ht'] at hs; simp at hs; omega
      have hp_is : IsDyck pfn := by
        refine ⟨fun t ht => by rw [hp_sh t ht]; have := hpos (t + 1) (by omega) (by omega); omega, ?_⟩
        rw [hp_sh (2 * k.1) le_rfl]
        have hs := dyckH_step r.1 (2 * k.1 + 1) (by omega)
        rw [hret, hr_ret_step] at hs; simp at hs; omega
      let qfn : Fin (2 * (n - k.1)) → Bool := fun i => r.1 ⟨2 * k.1 + 2 + i.1, by omega⟩
      have hq_sh : ∀ t ≤ 2 * (n - k.1), dyckH qfn t = dyckH r.1 (2 * k.1 + 2 + t) := by
        intro t ht
        have hsh := dyckH_shift r.1 qfn (2 * k.1 + 2) 0 t (by omega) (by omega) (fun j hj => by
          simp only [qfn, Nat.zero_add])
        rw [hret] at hsh; simp only [dyckH, Nat.zero_add] at hsh; omega
      have hq_is : IsDyck qfn := by
        refine ⟨fun t ht => by rw [hq_sh t ht]; exact r.2.1 _ (by omega), ?_⟩
        rw [hq_sh (2 * (n - k.1)) le_rfl]
        have htot : 2 * k.1 + 2 + 2 * (n - k.1) = 2 * (n + 1) := by omega
        rw [htot]; exact r.2.2
      refine ⟨⟨k, ⟨pfn, hp_is⟩, ⟨qfn, hq_is⟩⟩, ?_⟩
      apply Subtype.ext; funext i
      have hval : ∀ {a b : ℕ} (h : a = b) (d : Dyck a) (j : Fin (2 * b)),
          (castDyck h d).1 j = d.1 ⟨j.1, by omega⟩ := by rintro a _ rfl d j; rfl
      dsimp only [fwd]
      rw [hval]
      simp only [dyckConcat]
      split_ifs with c0 c1 c2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext c0, hr0]
      · simp only [pfn]; exact congr_arg r.1 (Fin.ext (by dsimp only; omega))
      · rw [show i = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext c2, hr_ret_step]
      · simp only [qfn]; exact congr_arg r.1 (Fin.ext (by dsimp only; omega))
    have heqv := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
    rw [← Fintype.card_congr heqv, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.card_prod, ih k.1 (by omega), ih (n - k.1) (by omega)]

-- Diagonal bijection: OctantWalk n ≃ {ab : Dyck n × Dyck n // ∀ t ≤ 2 * n, dyckH ab.1.1 t ≤ dyckH ab.2.1 t}
private def stepToPair : Step → Bool × Bool
  | .U1 => (true, true)
  | .D1 => (false, false)
  | .U2 => (false, true)
  | .D2 => (true, false)

private def pairToStep : Bool × Bool → Step
  | (true, true) => .U1
  | (false, false) => .D1
  | (false, true) => .U2
  | (true, false) => .D2

private lemma octantWalk_equiv_dyckPairs (n : ℕ) :
    Nonempty (OctantWalk n ≃ {ab : Dyck n × Dyck n // ∀ t ≤ 2 * n, dyckH ab.1.1 t ≤ dyckH ab.2.1 t}) := by
  have hdiag : ∀ (w : Fin (2 * n) → Step) (t : ℕ), t ≤ 2 * n →
      dyckH (fun i => (stepToPair (w i)).1) t = (walkPos w t).1 - (walkPos w t).2 ∧
      dyckH (fun i => (stepToPair (w i)).2) t = (walkPos w t).1 + (walkPos w t).2 := by
    intro w t ht
    induction t with
    | zero => simp [dyckH, walkPos]
    | succ t ih =>
      have htlt : t < 2 * n := by omega
      rcases ih (by omega) with ⟨h1, h2⟩
      rw [dyckH_step _ t htlt, dyckH_step _ t htlt, h1, h2]
      simp only [walkPos, dif_pos htlt]
      cases w ⟨t, htlt⟩ <;> simp [stepToPair, stepDelta] <;> omega
  refine ⟨{
    toFun := fun w =>
      ⟨(⟨fun i => (stepToPair (w.1 i)).1,
         ⟨fun t ht => by have := (hdiag w.1 t ht).1; have hw := w.2.1 t ht; omega,
          by have := (hdiag w.1 (2 * n) le_rfl).1; rw [w.2.2] at this; exact this⟩⟩,
        ⟨fun i => (stepToPair (w.1 i)).2,
         ⟨fun t ht => by have := (hdiag w.1 t ht).2; have hw := w.2.1 t ht; omega,
          by have := (hdiag w.1 (2 * n) le_rfl).2; rw [w.2.2] at this; exact this⟩⟩),
       fun t ht => by
         dsimp only
         have h1 := (hdiag w.1 t ht).1; have h2 := (hdiag w.1 t ht).2
         have hw := w.2.1 t ht; omega⟩
    invFun := fun ⟨⟨a, b⟩, hab⟩ =>
      let w : Fin (2 * n) → Step := fun i => pairToStep (a.1 i, b.1 i)
      have hw1 : (fun i => (stepToPair (w i)).1) = a.1 := by
        funext i; dsimp only [w]; cases a.1 i <;> cases b.1 i <;> rfl
      have hw2 : (fun i => (stepToPair (w i)).2) = b.1 := by
        funext i; dsimp only [w]; cases a.1 i <;> cases b.1 i <;> rfl
      ⟨w, ⟨fun t ht => by
        have h1 := (hdiag w t ht).1; have h2 := (hdiag w t ht).2
        rw [hw1] at h1; rw [hw2] at h2
        have ha := a.2.1 t ht; have hle : dyckH a.1 t ≤ dyckH b.1 t := hab t ht; omega,
       by
        have h1 := (hdiag w (2 * n) le_rfl).1; have h2 := (hdiag w (2 * n) le_rfl).2
        rw [hw1, a.2.2] at h1; rw [hw2, b.2.2] at h2
        ext <;> omega⟩⟩
    left_inv := fun w => by
      apply Subtype.ext; funext i; dsimp only; cases w.1 i <;> rfl
    right_inv := fun ⟨⟨a, b⟩, _⟩ => by
      apply Subtype.ext; apply Prod.ext <;> (apply Subtype.ext; funext i; dsimp only; cases a.1 i <;> cases b.1 i <;> rfl)
  }⟩

-- 2-Path Reflection Principle:
-- {p : Dyck n × Dyck (n+2) // ¬ touches p} ≃ {ab : Dyck n × Dyck n // a ≤ b}
-- {p : Dyck n × Dyck (n+2) // touches p}   ≃ Dyck (n+1) × Dyck (n+1)
private def Touches {n : ℕ} (A : Dyck n) (B : Dyck (n + 2)) : Prop :=
  ∃ t ≤ 2 * n, dyckH A.1 t = dyckH B.1 (t + 2)

private lemma discrete_ivt_even (f : ℕ → ℤ) (N : ℕ)
    (hstep : ∀ t < N, f (t + 1) - f t = -2 ∨ f (t + 1) - f t = 0 ∨ f (t + 1) - f t = 2)
    (heven : ∀ t ≤ N, f t % 2 = 0)
    (h0 : 0 ≤ f 0) (hN : f N ≤ 0) :
    ∃ t ≤ N, f t = 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases hN0 : f N ≤ 0
    · rcases ih (fun t ht => hstep t (by omega)) (fun t ht => heven t (by omega)) hN0 with ⟨t, ht, h0'⟩
      exact ⟨t, by omega, h0'⟩
    · have hNpos : 0 < f N := by omega
      have hNeven := heven N (by omega)
      have hNge2 : 2 ≤ f N := by omega
      have hs := hstep N (Nat.lt_succ_self N)
      rcases hs with hs | hs | hs
      · exact ⟨N + 1, le_rfl, by omega⟩
      · omega
      · omega

private lemma non_touches_equiv (n : ℕ) :
    Nonempty ({p : Dyck n × Dyck (n + 2) // ¬ Touches p.1 p.2} ≃
      {ab : Dyck n × Dyck n // ∀ t ≤ 2 * n, dyckH ab.1.1 t ≤ dyckH ab.2.1 t}) := by
  have hge2 : ∀ (A : Dyck n) (B : Dyck (n + 2)), ¬ Touches A B →
      ∀ t ≤ 2 * n, dyckH A.1 t + 2 ≤ dyckH B.1 (t + 2) := by
    intro A B hnt t ht
    induction t with
    | zero =>
      have hA0 : dyckH A.1 0 = 0 := rfl
      have hB2_ge : 0 ≤ dyckH B.1 2 := B.2.1 2 (by omega)
      have hB2_ev : dyckH B.1 2 % 2 = 0 := by have := dyckH_parity B.1 2 (by omega); omega
      have hne : dyckH A.1 0 ≠ dyckH B.1 2 := fun h => hnt ⟨0, Nat.zero_le _, h⟩
      show dyckH A.1 0 + 2 ≤ dyckH B.1 2; omega
    | succ t ih =>
      have hprev := ih (by omega)
      have hA_s := dyckH_step A.1 t (by omega)
      have hB_s : dyckH B.1 (t + 3) = dyckH B.1 (t + 2) + (if B.1 ⟨t + 2, by omega⟩ then 1 else -1) :=
        dyckH_step B.1 (t + 2) (by omega)
      have hne : dyckH A.1 (t + 1) ≠ dyckH B.1 (t + 3) := fun h => hnt ⟨t + 1, ht, h⟩
      have hA_ev := dyckH_parity A.1 (t + 1) ht
      have hB_ev := dyckH_parity B.1 (t + 3) (by omega)
      show dyckH A.1 (t + 1) + 2 ≤ dyckH B.1 (t + 3)
      cases hA : A.1 ⟨t, by omega⟩ <;> cases hB : B.1 ⟨t + 2, by omega⟩ <;>
        rw [hA] at hA_s <;> rw [hB] at hB_s <;> simp at hA_s hB_s <;> omega
  -- Helper: B starts with U,U and ends with D,D whenever ¬ Touches A B
  have hB_ends : ∀ (A : Dyck n) (B : Dyck (n + 2)), ¬ Touches A B →
      B.1 ⟨0, by omega⟩ = true ∧ B.1 ⟨1, by omega⟩ = true ∧
      B.1 ⟨2 * n + 2, by omega⟩ = false ∧ B.1 ⟨2 * n + 3, by omega⟩ = false ∧
      dyckH B.1 2 = 2 := by
    intro A B hnt
    have h0 : dyckH A.1 0 + 2 ≤ dyckH B.1 2 := hge2 A B hnt 0 (Nat.zero_le _)
    have hlast : dyckH A.1 (2 * n) + 2 ≤ dyckH B.1 (2 * n + 2) := hge2 A B hnt (2 * n) le_rfl
    have hA0 : dyckH A.1 0 = 0 := rfl
    have hAlast : dyckH A.1 (2 * n) = 0 := A.2.2
    have hB1 : dyckH B.1 1 = dyckH B.1 0 + (if B.1 ⟨0, by omega⟩ then 1 else -1) :=
      dyckH_step B.1 0 (by omega)
    have hB2 : dyckH B.1 2 = dyckH B.1 1 + (if B.1 ⟨1, by omega⟩ then 1 else -1) :=
      dyckH_step B.1 1 (by omega)
    have hB_end1 : dyckH B.1 (2 * n + 3) = dyckH B.1 (2 * n + 2) + (if B.1 ⟨2 * n + 2, by omega⟩ then 1 else -1) :=
      dyckH_step B.1 (2 * n + 2) (by omega)
    have hB_end2 : dyckH B.1 (2 * n + 4) = dyckH B.1 (2 * n + 3) + (if B.1 ⟨2 * n + 3, by omega⟩ then 1 else -1) :=
      dyckH_step B.1 (2 * n + 3) (by omega)
    have hB0 : dyckH B.1 0 = 0 := rfl
    have hBend : dyckH B.1 (2 * n + 4) = 0 := B.2.2
    have hB0_t : B.1 ⟨0, by omega⟩ = true := by
      by_contra h
      have hf : B.1 ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr h
      rw [hf, hB0] at hB1; simp at hB1
      have := B.2.1 1 (by omega); omega
    have hB1_t : B.1 ⟨1, by omega⟩ = true := by
      rw [hB0_t, hB0] at hB1; simp at hB1
      by_contra h
      have hf : B.1 ⟨1, by omega⟩ = false := Bool.eq_false_iff.mpr h
      rw [hf, hB1] at hB2; simp at hB2; omega
    have hB2_eq : dyckH B.1 2 = 2 := by
      rw [hB0_t, hB0] at hB1; rw [hB1_t] at hB2; simp at hB1; simp [hB1] at hB2; exact hB2
    have hBend_f : B.1 ⟨2 * n + 2, by omega⟩ = false ∧ B.1 ⟨2 * n + 3, by omega⟩ = false := by
      cases c1 : B.1 ⟨2 * n + 2, by omega⟩ <;> cases c2 : B.1 ⟨2 * n + 3, by omega⟩ <;>
        rw [c1] at hB_end1 <;> rw [c2] at hB_end2 <;> simp at hB_end1 hB_end2 <;> first | exact ⟨rfl, rfl⟩ | omega
    exact ⟨hB0_t, hB1_t, hBend_f.1, hBend_f.2, hB2_eq⟩
  refine ⟨{
    toFun := fun ⟨⟨A, B⟩, hnt⟩ =>
      let bfn : Fin (2 * n) → Bool := fun i => B.1 ⟨i.1 + 2, by omega⟩
      have hB2 := (hB_ends A B hnt).2.2.2.2
      have hsh : ∀ t ≤ 2 * n, dyckH bfn t = dyckH B.1 (t + 2) - 2 := by
        intro t ht
        have hs := dyckH_shift B.1 bfn 2 0 t (by omega) (by omega) (fun j hj => by
          simp only [bfn, Nat.zero_add]; exact congr_arg B.1 (Fin.ext (by dsimp only; omega)))
        rw [hB2] at hs; simp only [dyckH, Nat.zero_add] at hs
        have hcomm : 2 + t = t + 2 := by omega
        rw [hcomm] at hs; omega
      have hb_dyck : IsDyck bfn := by
        refine ⟨fun t ht => by rw [hsh t ht]; have := hge2 A B hnt t ht; have := A.2.1 t ht; omega, ?_⟩
        rw [hsh (2 * n) le_rfl]
        have he := hB_ends A B hnt
        have h1 : dyckH B.1 (2 * n + 3) = dyckH B.1 (2 * n + 2) + (if B.1 ⟨2 * n + 2, by omega⟩ then 1 else -1) :=
          dyckH_step B.1 (2 * n + 2) (by omega)
        have h2 : dyckH B.1 (2 * n + 4) = dyckH B.1 (2 * n + 3) + (if B.1 ⟨2 * n + 3, by omega⟩ then 1 else -1) :=
          dyckH_step B.1 (2 * n + 3) (by omega)
        have hBtot : dyckH B.1 (2 * n + 4) = 0 := B.2.2
        rw [he.2.2.1] at h1; rw [he.2.2.2.1] at h2; simp at h1 h2; omega
      ⟨(A, ⟨bfn, hb_dyck⟩), fun t ht => by dsimp only; rw [hsh t ht]; have := hge2 A B hnt t ht; omega⟩
    invFun := fun ⟨⟨A, b⟩, hab⟩ =>
      let Bfn : Fin (2 * (n + 2)) → Bool := fun i =>
        if h0 : i.1 < 2 then true
        else if h1 : i.1 < 2 * n + 2 then b.1 ⟨i.1 - 2, by omega⟩
        else false
      have hB2 : dyckH Bfn 2 = 2 := by
        have h0 : dyckH Bfn 0 = 0 := rfl
        have h1 : dyckH Bfn 1 = dyckH Bfn 0 + (if Bfn ⟨0, by omega⟩ then 1 else -1) := dyckH_step Bfn 0 (by omega)
        have h2 : dyckH Bfn 2 = dyckH Bfn 1 + (if Bfn ⟨1, by omega⟩ then 1 else -1) := dyckH_step Bfn 1 (by omega)
        have hb0 : Bfn ⟨0, by omega⟩ = true := by dsimp only [Bfn]; rw [dif_pos (by omega)]
        have hb1 : Bfn ⟨1, by omega⟩ = true := by dsimp only [Bfn]; rw [dif_pos (by omega)]
        rw [hb0, h0] at h1; rw [hb1] at h2; simp at h1; simp [h1] at h2; exact h2
      have hsh : ∀ t ≤ 2 * n, dyckH Bfn (t + 2) = dyckH b.1 t + 2 := by
        intro t ht
        have hs := dyckH_shift Bfn b.1 2 0 t (by omega) (by omega) (fun j hj => by
          simp only [Bfn, Nat.zero_add]; split_ifs <;> try omega
          exact congr_arg b.1 (Fin.ext (by dsimp only; omega)))
        rw [hB2] at hs; simp only [dyckH, Nat.zero_add] at hs
        have hcomm : 2 + t = t + 2 := by omega
        rw [hcomm] at hs; omega
      have hB_dyck : IsDyck Bfn := by
        refine ⟨fun t ht => ?_, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; simp [dyckH]
          · by_cases ht1 : t = 1
            · subst ht1
              have h0 : dyckH Bfn 0 = 0 := rfl
              have h1 : dyckH Bfn 1 = dyckH Bfn 0 + (if Bfn ⟨0, by omega⟩ then 1 else -1) := dyckH_step Bfn 0 (by omega)
              have hb0 : Bfn ⟨0, by omega⟩ = true := by dsimp only [Bfn]; rw [dif_pos (by omega)]
              rw [hb0, h0] at h1; simp at h1; omega
            · by_cases ht2 : t ≤ 2 * n + 2
              · have hs := hsh (t - 2) (by omega)
                have hteq : t - 2 + 2 = t := by omega
                rw [hteq] at hs
                have hb := b.2.1 (t - 2) (by omega)
                omega
              · have htop := hsh (2 * n) le_rfl; rw [b.2.2] at htop
                have h1 : dyckH Bfn (2 * n + 3) = dyckH Bfn (2 * n + 2) + (if Bfn ⟨2 * n + 2, by omega⟩ then 1 else -1) :=
                  dyckH_step Bfn (2 * n + 2) (by omega)
                have h2 : dyckH Bfn (2 * n + 4) = dyckH Bfn (2 * n + 3) + (if Bfn ⟨2 * n + 3, by omega⟩ then 1 else -1) :=
                  dyckH_step Bfn (2 * n + 3) (by omega)
                have hf1 : Bfn ⟨2 * n + 2, by omega⟩ = false := by
                  dsimp only [Bfn]; rw [dif_neg (by omega), dif_neg (by omega)]
                have hf2 : Bfn ⟨2 * n + 3, by omega⟩ = false := by
                  dsimp only [Bfn]; rw [dif_neg (by omega), dif_neg (by omega)]
                rw [hf1] at h1; rw [hf2] at h2; simp at h1 h2
                have hcase : t = 2 * n + 3 ∨ t = 2 * n + 4 := by omega
                rcases hcase with rfl | rfl <;> omega
        · have htop := hsh (2 * n) le_rfl; rw [b.2.2] at htop
          have h1 : dyckH Bfn (2 * n + 3) = dyckH Bfn (2 * n + 2) + (if Bfn ⟨2 * n + 2, by omega⟩ then 1 else -1) :=
            dyckH_step Bfn (2 * n + 2) (by omega)
          have h2 : dyckH Bfn (2 * n + 4) = dyckH Bfn (2 * n + 3) + (if Bfn ⟨2 * n + 3, by omega⟩ then 1 else -1) :=
            dyckH_step Bfn (2 * n + 3) (by omega)
          have hf1 : Bfn ⟨2 * n + 2, by omega⟩ = false := by
            dsimp only [Bfn]; rw [dif_neg (by omega), dif_neg (by omega)]
          have hf2 : Bfn ⟨2 * n + 3, by omega⟩ = false := by
            dsimp only [Bfn]; rw [dif_neg (by omega), dif_neg (by omega)]
          rw [hf1] at h1; rw [hf2] at h2; simp at h1 h2
          show dyckH Bfn (2 * n + 4) = 0; omega
      ⟨(A, ⟨Bfn, hB_dyck⟩), fun ⟨t, ht, heq⟩ => by
        dsimp only at heq; have h1 := hsh t ht; have h2 : dyckH A.1 t ≤ dyckH b.1 t := hab t ht; omega⟩
    left_inv := fun ⟨⟨A, B⟩, hnt⟩ => by
      have he := hB_ends A B hnt
      apply Subtype.ext; apply Prod.ext; · rfl
      apply Subtype.ext; funext i
      dsimp only
      split_ifs with h0 h1
      · have hcase : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hcase with h | h
        · rw [show i = ⟨0, by omega⟩ from Fin.ext h, he.1]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext h, he.2.1]
      · exact congr_arg B.1 (Fin.ext (by dsimp only; omega))
      · have hcase : i.1 = 2 * n + 2 ∨ i.1 = 2 * n + 3 := by omega
        rcases hcase with h | h
        · rw [show i = ⟨2 * n + 2, by omega⟩ from Fin.ext h, he.2.2.1]
        · rw [show i = ⟨2 * n + 3, by omega⟩ from Fin.ext h, he.2.2.2.1]
    right_inv := fun ⟨⟨A, b⟩, _⟩ => by
      apply Subtype.ext; apply Prod.ext; · rfl
      apply Subtype.ext; funext i
      dsimp only; split_ifs <;> try omega
      exact congr_arg b.1 (Fin.ext (by dsimp only; omega))
  }⟩

private lemma touches_equiv (n : ℕ) :
    Nonempty ({p : Dyck n × Dyck (n + 2) // Touches p.1 p.2} ≃ Dyck (n + 1) × Dyck (n + 1)) := by
  classical
  -- Tail-swap at first t0 ≤ 2*n with dyckH A t0 = dyckH B (t0 + 2)
  let mkSwapA {a b : ℕ} (t0 : ℕ) (ht_a : t0 ≤ 2 * a) (ht_b : t0 + 2 ≤ 2 * b)
      (A : Dyck a) (B : Dyck b) (heq : dyckH A.1 t0 = dyckH B.1 (t0 + 2))
      (hsz : 2 * b - 2 = 2 * (b - 1)) : Dyck (b - 1) :=
    let fn : Fin (2 * (b - 1)) → Bool := fun i =>
      if h : i.1 < t0 then A.1 ⟨i.1, by omega⟩ else B.1 ⟨i.1 + 2, by omega⟩
    have hpre : ∀ t ≤ t0, dyckH fn t = dyckH A.1 t := fun t ht =>
      dyckH_congr fn A.1 t (by omega) (by omega) (fun j hj => by simp [fn, dif_pos (show j < t0 by omega)])
    have hpost : ∀ t, t0 ≤ t → t ≤ 2 * (b - 1) → dyckH fn t = dyckH B.1 (t + 2) := by
      intro t ht1 ht2
      have hsh := dyckH_shift fn B.1 t0 (t0 + 2) (t - t0) (by omega) (by omega) (fun j hj => by
        simp only [fn, dif_neg (show ¬ (t0 + j < t0) by omega)]; exact congr_arg B.1 (Fin.ext (by dsimp only; omega)))
      rw [hpre t0 le_rfl, heq] at hsh
      have h1 : t0 + (t - t0) = t := by omega
      have h2 : t0 + 2 + (t - t0) = t + 2 := by omega
      rw [h1, h2] at hsh; omega
    ⟨fn, ⟨fun t ht => by
      by_cases h : t ≤ t0
      · rw [hpre t h]; exact A.2.1 t (by omega)
      · rw [hpost t (by omega) ht]; exact B.2.1 (t + 2) (by omega),
      by rw [hpost (2 * (b - 1)) (by omega) le_rfl, show 2 * (b - 1) + 2 = 2 * b by omega]; exact B.2.2⟩⟩
  let mkSwapB {a b : ℕ} (t0 : ℕ) (ht_a : t0 ≤ 2 * a) (ht_b : t0 + 2 ≤ 2 * b)
      (A : Dyck a) (B : Dyck b) (heq : dyckH A.1 t0 = dyckH B.1 (t0 + 2)) : Dyck (a + 1) :=
    let fn : Fin (2 * (a + 1)) → Bool := fun i =>
      if h : i.1 < t0 + 2 then B.1 ⟨i.1, by omega⟩ else A.1 ⟨i.1 - 2, by omega⟩
    have hpre : ∀ t ≤ t0 + 2, dyckH fn t = dyckH B.1 t := fun t ht =>
      dyckH_congr fn B.1 t (by omega) (by omega) (fun j hj => by simp [fn, dif_pos (show j < t0 + 2 by omega)])
    have hpost : ∀ t, t0 + 2 ≤ t → t ≤ 2 * (a + 1) → dyckH fn t = dyckH A.1 (t - 2) := by
      intro t ht1 ht2
      have hsh := dyckH_shift fn A.1 (t0 + 2) t0 (t - (t0 + 2)) (by omega) (by omega) (fun j hj => by
        simp only [fn, dif_neg (show ¬ (t0 + 2 + j < t0 + 2) by omega)]; exact congr_arg A.1 (Fin.ext (by dsimp only; omega)))
      rw [hpre (t0 + 2) le_rfl, ← heq] at hsh
      have h1 : t0 + 2 + (t - (t0 + 2)) = t := by omega
      have h2 : t0 + (t - (t0 + 2)) = t - 2 := by omega
      rw [h1, h2] at hsh; omega
    ⟨fn, ⟨fun t ht => by
      by_cases h : t ≤ t0 + 2
      · rw [hpre t h]; exact B.2.1 t (by omega)
      · rw [hpost t (by omega) ht]; exact A.2.1 (t - 2) (by omega),
      by rw [hpost (2 * (a + 1)) (by omega) le_rfl, show 2 * (a + 1) - 2 = 2 * a by omega]; exact A.2.2⟩⟩
  -- Every pair in Dyck (n + 1) × Dyck (n + 1) has some t ≤ 2*n with dyckH A' t = dyckH B' (t + 2)
  have hex_touch : ∀ (A' B' : Dyck (n + 1)), ∃ t ≤ 2 * n, dyckH A'.1 t = dyckH B'.1 (t + 2) := by
    intro A' B'
    let f : ℕ → ℤ := fun t => dyckH B'.1 (t + 2) - dyckH A'.1 t
    have hstep : ∀ t < 2 * n, f (t + 1) - f t = -2 ∨ f (t + 1) - f t = 0 ∨ f (t + 1) - f t = 2 := by
      intro t ht
      have hA := dyckH_step A'.1 t (by omega)
      have hB : dyckH B'.1 (t + 1 + 2) = dyckH B'.1 (t + 2) + (if B'.1 ⟨t + 2, by omega⟩ then 1 else -1) :=
        dyckH_step B'.1 (t + 2) (by omega)
      dsimp only [f]
      cases hcA : A'.1 ⟨t, by omega⟩ <;> cases hcB : B'.1 ⟨t + 2, by omega⟩ <;>
        rw [hcA] at hA <;> rw [hcB] at hB <;> simp at hA hB <;> omega
    have heven : ∀ t ≤ 2 * n, f t % 2 = 0 := by
      intro t ht
      have h1 := dyckH_parity A'.1 t (by omega)
      have h2 := dyckH_parity B'.1 (t + 2) (by omega)
      dsimp only [f]; omega
    have h0 : 0 ≤ f 0 := by
      show 0 ≤ dyckH B'.1 2 - dyckH A'.1 0
      have hA0 : dyckH A'.1 0 = 0 := rfl; have hB2 := B'.2.1 2 (by omega); omega
    have hN : f (2 * n) ≤ 0 := by
      dsimp only [f]; have hB : dyckH B'.1 (2 * n + 2) = 0 := B'.2.2; have hA := A'.2.1 (2 * n) (by omega); omega
    rcases discrete_ivt_even f (2 * n) hstep heven h0 hN with ⟨t, ht, h0'⟩
    exact ⟨t, ht, by dsimp only [f] at h0'; omega⟩
  -- Forward map
  let toF : {p : Dyck n × Dyck (n + 2) // Touches p.1 p.2} → Dyck (n + 1) × Dyck (n + 1) :=
    fun ⟨⟨A, B⟩, ht⟩ =>
      let t0 := Nat.find ht
      have ht0 := Nat.find_spec ht
      (mkSwapA t0 ht0.1 (by omega) A B ht0.2 (by omega),
       mkSwapB t0 ht0.1 (by omega) A B ht0.2)
  -- Inverse map
  let invF : Dyck (n + 1) × Dyck (n + 1) → {p : Dyck n × Dyck (n + 2) // Touches p.1 p.2} :=
    fun ⟨A', B'⟩ =>
      let h := hex_touch A' B'
      let t0 := Nat.find h
      have ht0 := Nat.find_spec h
      ⟨(mkSwapA t0 (by omega) (by omega) A' B' ht0.2 (by omega),
        mkSwapB t0 (by omega) (by omega) A' B' ht0.2),
       ⟨t0, ht0.1, by
         have h1 : dyckH (mkSwapA t0 (by omega) (by omega) A' B' ht0.2 (by omega)).1 t0 = dyckH A'.1 t0 :=
           dyckH_congr _ A'.1 t0 (by omega) (by omega) (fun j hj => by simp [mkSwapA, dif_pos hj])
         have h2 : dyckH (mkSwapB t0 (by omega) (by omega) A' B' ht0.2).1 (t0 + 2) = dyckH B'.1 (t0 + 2) :=
           dyckH_congr _ B'.1 (t0 + 2) (by omega) (by omega) (fun j hj => by simp [mkSwapB, dif_pos hj])
         rw [h1, h2, ht0.2]⟩⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun ⟨⟨A, B⟩, ht⟩ => by
      set t0 := Nat.find ht
      have ht0 := Nat.find_spec ht
      set A' := mkSwapA t0 ht0.1 (by omega) A B ht0.2 (by omega)
      set B' := mkSwapB t0 ht0.1 (by omega) A B ht0.2
      have hA'_pre : ∀ t ≤ t0, dyckH A'.1 t = dyckH A.1 t := fun t h =>
        dyckH_congr A'.1 A.1 t (by omega) (by omega) (fun j hj => by simp [A', mkSwapA, dif_pos (show j < t0 by omega)])
      have hB'_pre : ∀ t ≤ t0 + 2, dyckH B'.1 t = dyckH B.1 t := fun t h =>
        dyckH_congr B'.1 B.1 t (by omega) (by omega) (fun j hj => by simp [B', mkSwapB, dif_pos (show j < t0 + 2 by omega)])
      have ht0_eq : Nat.find (hex_touch A' B') = t0 := by
        apply le_antisymm
        · exact Nat.find_min' _ ⟨ht0.1, by rw [hA'_pre t0 le_rfl, hB'_pre (t0 + 2) le_rfl, ht0.2]⟩
        · by_contra hlt
          have hs := Nat.find_spec (hex_touch A' B')
          set t1 := Nat.find (hex_touch A' B')
          have ht1_lt : t1 < t0 := by omega
          have hEq : dyckH A.1 t1 = dyckH B.1 (t1 + 2) := by
            rw [← hA'_pre t1 (by omega), ← hB'_pre (t1 + 2) (by omega), hs.2]
          exact Nat.find_min ht ht1_lt ⟨by omega, hEq⟩
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; funext i
        dsimp only [toF, invF, mkSwapA]
        change (if h : i.1 < Nat.find (hex_touch A' B') then A'.1 ⟨i.1, _⟩ else B'.1 ⟨i.1 + 2, _⟩) = A.1 i
        split_ifs with hi
        · have hi' : i.1 < t0 := ht0_eq ▸ hi
          simp [A', mkSwapA, dif_pos hi']
        · have hi' : ¬ (i.1 + 2 < t0 + 2) := by omega
          simp only [B', mkSwapB, dif_neg hi']
          exact congr_arg A.1 (Fin.ext (by dsimp only; omega))
      · apply Subtype.ext; funext i
        dsimp only [toF, invF, mkSwapB]
        change (if h : i.1 < Nat.find (hex_touch A' B') + 2 then B'.1 ⟨i.1, _⟩ else A'.1 ⟨i.1 - 2, _⟩) = B.1 i
        split_ifs with hi
        · have hi' : i.1 < t0 + 2 := by omega
          simp [B', mkSwapB, dif_pos hi']
        · have hi' : ¬ (i.1 - 2 < t0) := by omega
          simp only [A', mkSwapA, dif_neg hi']
          exact congr_arg B.1 (Fin.ext (by dsimp only; omega))
    right_inv := fun ⟨A', B'⟩ => by
      set t0 := Nat.find (hex_touch A' B')
      have ht0 := Nat.find_spec (hex_touch A' B')
      set A := mkSwapA t0 (by omega) (by omega) A' B' ht0.2 (by omega)
      set B := mkSwapB t0 (by omega) (by omega) A' B' ht0.2
      have hA_pre : ∀ t ≤ t0, dyckH A.1 t = dyckH A'.1 t := fun t h =>
        dyckH_congr A.1 A'.1 t (by omega) (by omega) (fun j hj => by simp [A, mkSwapA, dif_pos (show j < t0 by omega)])
      have hB_pre : ∀ t ≤ t0 + 2, dyckH B.1 t = dyckH B'.1 t := fun t h =>
        dyckH_congr B.1 B'.1 t (by omega) (by omega) (fun j hj => by simp [B, mkSwapB, dif_pos (show j < t0 + 2 by omega)])
      have htouch : Touches A B := ⟨t0, ht0.1, by rw [hA_pre t0 le_rfl, hB_pre (t0 + 2) le_rfl, ht0.2]⟩
      have ht0_eq : Nat.find htouch = t0 := by
        apply le_antisymm
        · exact Nat.find_min' _ ⟨ht0.1, by rw [hA_pre t0 le_rfl, hB_pre (t0 + 2) le_rfl, ht0.2]⟩
        · by_contra hlt
          have hs := Nat.find_spec htouch
          set t1 := Nat.find htouch
          have ht1_lt : t1 < t0 := by omega
          have hEq : dyckH A'.1 t1 = dyckH B'.1 (t1 + 2) := by
            rw [← hA_pre t1 (by omega), ← hB_pre (t1 + 2) (by omega), hs.2]
          exact Nat.find_min (hex_touch A' B') ht1_lt ⟨by omega, hEq⟩
      apply Prod.ext
      · apply Subtype.ext; funext i
        dsimp only [toF, invF, mkSwapA]
        change (if h : i.1 < Nat.find htouch then A.1 ⟨i.1, _⟩ else B.1 ⟨i.1 + 2, _⟩) = A'.1 i
        split_ifs with hi
        · have hi' : i.1 < t0 := ht0_eq ▸ hi
          simp [A, mkSwapA, dif_pos hi']
        · have hi' : ¬ (i.1 + 2 < t0 + 2) := by omega
          simp only [B, mkSwapB, dif_neg hi']
          exact congr_arg A'.1 (Fin.ext (by dsimp only; omega))
      · apply Subtype.ext; funext i
        dsimp only [toF, invF, mkSwapB]
        change (if h : i.1 < Nat.find htouch + 2 then B.1 ⟨i.1, _⟩ else A.1 ⟨i.1 - 2, _⟩) = B'.1 i
        split_ifs with hi
        · have hi' : i.1 < t0 + 2 := by omega
          simp [B, mkSwapB, dif_pos hi']
        · have hi' : ¬ (i.1 - 2 < t0) := by omega
          simp only [A, mkSwapA, dif_neg hi']
          exact congr_arg B'.1 (Fin.ext (by dsimp only; omega))
  }⟩

private theorem card_matching3NC_eq_a005700 (n : ℕ) :
    Nat.card (Matching3NC n) = a005700 n := by
  classical
  have h1 : Nat.card (Matching3NC n) = Fintype.card (OctantWalk n) := by
    rw [Nat.card_congr (matching3NC_equiv_octantWalk n), Nat.card_eq_fintype_card]
  rcases octantWalk_equiv_dyckPairs n with ⟨eDiag⟩
  rcases non_touches_equiv n with ⟨eNT⟩
  rcases touches_equiv n with ⟨eT⟩
  have h2 : Fintype.card (OctantWalk n) =
      Fintype.card {p : Dyck n × Dyck (n + 2) // ¬ Touches p.1 p.2} := by
    rw [Fintype.card_congr eDiag, Fintype.card_congr eNT.symm]
  have h3 : Fintype.card {p : Dyck n × Dyck (n + 2) // Touches p.1 p.2} =
      catalan (n + 1) ^ 2 := by
    rw [Fintype.card_congr eT, Fintype.card_prod, card_dyck_eq_catalan, sq]
  have hcomp := Fintype.card_subtype_compl (fun p : Dyck n × Dyck (n + 2) => Touches p.1 p.2)
  have hle := Fintype.card_subtype_le (fun p : Dyck n × Dyck (n + 2) => Touches p.1 p.2)
  have htot : Fintype.card (Dyck n × Dyck (n + 2)) = catalan n * catalan (n + 2) := by
    rw [Fintype.card_prod, card_dyck_eq_catalan, card_dyck_eq_catalan]
  rw [h1, h2, a005700]
  omega

/-! ### Section 4: Connected-component / `2k`-gap decomposition → `A(x * T(x)^2) = T(x) - 1` -/

private abbrev Comps (M m : ℕ) : Type :=
  {d : Fin M → ℕ // ∑ j : Fin M, d j = m}

private abbrev GapTuple (M m : ℕ) : Type :=
  Σ d : Comps M m, ∀ j : Fin M, Matching3NC (d.1 j)

private instance (n : ℕ) : Finite (PerfectMatching n) :=
  Subtype.finite

private instance (n : ℕ) : Finite (Matching3NC n) :=
  Subtype.finite

private instance (M m : ℕ) : Finite (Comps M m) := by
  refine Finite.of_injective
    (fun d : Comps M m => fun j : Fin M => (⟨d.1 j, by
      have hle : d.1 j ≤ ∑ i : Fin M, d.1 i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩ : Fin (m + 1))) ?_
  intro d₁ d₂ h
  apply Subtype.ext; funext j
  exact congr_arg Fin.val (congr_fun h j)

private instance (M m : ℕ) : Finite (GapTuple M m) :=
  inferInstance

private lemma card_gapTuple_eq_coeff_pow (M m : ℕ) :
    (Nat.card (GapTuple M m) : ℤ) = PowerSeries.coeff m (seriesT ^ M) := by
  induction M generalizing m with
  | zero =>
    rw [pow_zero]
    by_cases hm : m = 0
    · subst hm
      have : Unique (GapTuple 0 0) :=
        ⟨⟨⟨⟨Fin.elim0, by simp⟩, fun j => Fin.elim0 j⟩⟩,
         fun ⟨⟨d, hd⟩, g⟩ => by
           have hd0 : d = Fin.elim0 := funext fun j => Fin.elim0 j
           subst hd0
           refine Sigma.ext rfl (heq_of_eq ?_)
           funext j; exact Fin.elim0 j⟩
      rw [Nat.card_unique]
      simp [PowerSeries.coeff_one]
    · have : IsEmpty (GapTuple 0 m) :=
        ⟨fun ⟨⟨_, hd⟩, _⟩ => hm (by simpa using hd.symm)⟩
      rw [Nat.card_of_isEmpty]
      simp [PowerSeries.coeff_one, hm]
  | succ M ih =>
    classical
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (seriesT ^ M) * PowerSeries.coeff j seriesT) m]
    let toF : GapTuple (M + 1) m →
        Σ p : {p : ℕ × ℕ // p.1 + p.2 = m}, GapTuple M p.1.1 × Matching3NC p.1.2 := fun ⟨⟨d, hd⟩, g⟩ =>
      let s1 := ∑ j : Fin M, d j.castSucc
      let s2 := d (Fin.last M)
      have hsum : s1 + s2 = m := by
        have := Fin.sum_univ_castSucc d
        omega
      ⟨⟨(s1, s2), hsum⟩,
       ⟨⟨⟨fun j => d j.castSucc, rfl⟩, fun j => g j.castSucc⟩, g (Fin.last M)⟩⟩
    let invF : (Σ p : {p : ℕ × ℕ // p.1 + p.2 = m}, GapTuple M p.1.1 × Matching3NC p.1.2) →
        GapTuple (M + 1) m := fun ⟨⟨⟨s1, s2⟩, hp⟩, ⟨⟨⟨d1, hd1⟩, g1⟩, gm⟩⟩ =>
      let d : Fin (M + 1) → ℕ := Fin.snoc d1 s2
      have hsum : ∑ j : Fin (M + 1), d j = m := by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last, hd1]
        exact hp
      ⟨⟨d, hsum⟩, fun j =>
        Fin.lastCases
          (cast (congr_arg Matching3NC (show d (Fin.last M) = s2 by simp [d]).symm) gm)
          (fun i => cast (congr_arg Matching3NC (show d i.castSucc = d1 i by simp [d]).symm) (g1 i)) j⟩
    have heqv : GapTuple (M + 1) m ≃
        Σ p : {p : ℕ × ℕ // p.1 + p.2 = m}, GapTuple M p.1.1 × Matching3NC p.1.2 :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨⟨d, hd⟩, g⟩ => by
          have hd_eq : (Fin.snoc (fun j : Fin M => d j.castSucc) (d (Fin.last M)) : Fin (M + 1) → ℕ) = d := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
          refine Sigma.ext (Subtype.ext hd_eq) ?_
          refine Function.hfunext rfl fun j₁ j₂ hj => ?_
          cases eq_of_heq hj
          refine Fin.lastCases ?_ (fun i => ?_) j₁
          · dsimp only [toF, invF]; rw [Fin.lastCases_last]; exact cast_heq _ _
          · dsimp only [toF, invF]; rw [Fin.lastCases_castSucc]; exact cast_heq _ _
        right_inv := fun ⟨⟨⟨s1, s2⟩, hp⟩, ⟨⟨⟨d1, hd1⟩, g1⟩, gm⟩⟩ => by
          let d : Fin (M + 1) → ℕ := Fin.snoc d1 s2
          have h1 : (∑ j : Fin M, d j.castSucc) = s1 := by
            simp only [d, Fin.snoc_castSucc]; exact hd1
          have h2 : d (Fin.last M) = s2 := by simp [d]
          have hp_eq : (⟨(∑ j : Fin M, d j.castSucc, d (Fin.last M)),
              by rw [h1, h2]; exact hp⟩ : {p : ℕ × ℕ // p.1 + p.2 = m}) = ⟨(s1, s2), hp⟩ :=
            Subtype.ext (Prod.ext h1 h2)
          refine Sigma.ext hp_eq ?_
          have hprod : ∀ {α₁ α₂ β₁ β₂ : Type} (_ : α₁ = α₂) (_ : β₁ = β₂)
              (a₁ : α₁) (a₂ : α₂) (b₁ : β₁) (b₂ : β₂),
              HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁, b₁) (a₂, b₂) := by
            rintro _ _ _ _ rfl rfl _ _ _ _ ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
          refine hprod (congr_arg (GapTuple M) h1) (congr_arg Matching3NC h2) _ _ _ _ ?_ ?_
          · subst h1
            apply heq_of_eq
            refine Sigma.ext (Subtype.ext (funext fun i => by simp only [Fin.snoc_castSucc])) ?_
            refine Function.hfunext rfl fun i₁ i₂ hi => ?_
            cases eq_of_heq hi
            dsimp only [toF, invF]; rw [Fin.lastCases_castSucc]; exact cast_heq _ _
          · dsimp only [toF, invF]; rw [Fin.lastCases_last]; exact cast_heq _ _ }
    let eIdx : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} :=
      { toFun := fun i => ⟨(i.1, m - i.1), by omega⟩
        invFun := fun p => ⟨p.1.1, by omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun ⟨⟨s1, s2⟩, hp⟩ => Subtype.ext (Prod.ext rfl (by dsimp only; omega)) }
    have : Fintype {p : ℕ × ℕ // p.1 + p.2 = m} := Fintype.ofEquiv (Fin (m + 1)) eIdx
    have : ∀ k, Fintype (GapTuple M k) := fun _ => Fintype.ofFinite _
    have : ∀ k, Fintype (Matching3NC k) := fun _ => Fintype.ofFinite _
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    rw [← Equiv.sum_comp eIdx]
    simp only [eIdx, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((Fintype.card (GapTuple M i × Matching3NC (m - i)) : ℕ) : ℤ)) (m + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ih i, card_matching3NC_eq_a005700 (m - i)]
    simp [seriesT]

-- Prefix positions of the 2k core vertices given gap half-sizes d : Comps (2*k) (n - k)
private def gapPos {k n : ℕ} (d : Comps (2 * k) (n - k)) (j : Fin (2 * k)) : ℕ :=
  j.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => i < j), 2 * d.1 i

private lemma gapPos_zero {k n : ℕ} (hk : 1 ≤ k) (d : Comps (2 * k) (n - k)) :
    gapPos d ⟨0, by omega⟩ = 0 := by
  simp only [gapPos]
  have hempty : Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨0, by omega⟩) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [hempty]; simp

private lemma gapPos_succ {k n : ℕ} (d : Comps (2 * k) (n - k)) (j : ℕ) (hj : j + 1 < 2 * k) :
    gapPos d ⟨j + 1, hj⟩ = gapPos d ⟨j, by omega⟩ + 1 + 2 * d.1 ⟨j, by omega⟩ := by
  simp only [gapPos]
  have hfilt : Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j + 1, hj⟩) =
      insert ⟨j, by omega⟩ (Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j, by omega⟩)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hnot : (⟨j, by omega⟩ : Fin (2 * k)) ∉
      Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j, by omega⟩) := by
    simp [Fin.lt_def]
  rw [hfilt, Finset.sum_insert hnot]
  omega

private lemma gapPos_step_le {k n : ℕ} (d : Comps (2 * k) (n - k))
    {j₁ j₂ : Fin (2 * k)} (hlt : j₁ < j₂) :
    gapPos d j₁ + 1 + 2 * d.1 j₁ ≤ gapPos d j₂ := by
  obtain ⟨t, ht⟩ : ∃ t, j₁.1 + 1 + t = j₂.1 := ⟨j₂.1 - (j₁.1 + 1), by have : j₁.1 < j₂.1 := hlt; omega⟩
  induction t generalizing j₂ with
  | zero =>
    have hj2 : j₂ = ⟨j₁.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj2, gapPos_succ d j₁.1 (by omega)]
  | succ t ih =>
    have hprev := ih (j₂ := ⟨j₁.1 + 1 + t, by omega⟩) (show j₁.1 < j₁.1 + 1 + t by omega) rfl
    have hj2 : j₂ = ⟨j₁.1 + 1 + t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj2, gapPos_succ d (j₁.1 + 1 + t) (by omega)]
    omega

private lemma gapPos_strictMono {k n : ℕ} (d : Comps (2 * k) (n - k)) :
    StrictMono (gapPos d) := fun _ _ hlt => by
  have := gapPos_step_le d hlt; omega

private lemma gapPos_end_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (d : Comps (2 * k) (n - k)) (j : Fin (2 * k)) :
    gapPos d j + 1 + 2 * d.1 j ≤ 2 * n := by
  have hlast : gapPos d ⟨2 * k - 1, by omega⟩ + 1 + 2 * d.1 ⟨2 * k - 1, by omega⟩ = 2 * n := by
    simp only [gapPos]
    have huniv : insert (⟨2 * k - 1, by omega⟩ : Fin (2 * k))
        (Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩)) = Finset.univ := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def, iff_true]
      omega
    have hnot : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∉
        Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩) := by
      simp [Fin.lt_def]
    have hsum : ∑ i : Fin (2 * k), 2 * d.1 i = 2 * (n - k) := by
      rw [← Finset.mul_sum, d.2]
    have hins := Finset.sum_insert (f := fun i : Fin (2 * k) => 2 * d.1 i) hnot
    rw [huniv, hsum] at hins
    omega
  by_cases hjeq : j = ⟨2 * k - 1, by omega⟩
  · rw [hjeq, hlast]
  · have hlt : j < ⟨2 * k - 1, by omega⟩ := by
      show j.1 < 2 * k - 1
      have : j.1 ≠ 2 * k - 1 := fun h => hjeq (Fin.ext h)
      omega
    have := gapPos_step_le d hlt
    omega

private lemma gapPos_lt {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (d : Comps (2 * k) (n - k)) (j : Fin (2 * k)) :
    gapPos d j < 2 * n := by
  have := gapPos_end_le hk hkn d j; omega

-- Unique block index j : Fin (2 * k) containing x : Fin (2 * n)
private def locateGap {k n : ℕ} (hk : 1 ≤ k) (_hkn : k ≤ n)
    (d : Comps (2 * k) (n - k)) (x : Fin (2 * n)) : Fin (2 * k) :=
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun j => gapPos d j ≤ x.1)
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S, gapPos_zero hk d]⟩
  S.max' hS

private lemma locateGap_spec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (d : Comps (2 * k) (n - k)) (x : Fin (2 * n)) :
    gapPos d (locateGap hk hkn d x) ≤ x.1 ∧
    x.1 < gapPos d (locateGap hk hkn d x) + 1 + 2 * d.1 (locateGap hk hkn d x) := by
  set j := locateGap hk hkn d x
  have hj_mem : j ∈ Finset.univ.filter (fun i => gapPos d i ≤ x.1) :=
    Finset.max'_mem _ _
  have hle : gapPos d j ≤ x.1 := (Finset.mem_filter.mp hj_mem).2
  refine ⟨hle, ?_⟩
  by_cases hlast : j.1 + 1 < 2 * k
  · have hnot : (⟨j.1 + 1, hlast⟩ : Fin (2 * k)) ∉ Finset.univ.filter (fun i => gapPos d i ≤ x.1) := by
      intro hm
      have := Finset.le_max' (Finset.univ.filter (fun i => gapPos d i ≤ x.1)) _ hm
      change j.1 + 1 ≤ j.1 at this
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    rw [gapPos_succ d j.1 hlast] at hnot
    exact hnot
  · have hjeq : j = ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have htot : gapPos d j + 1 + 2 * d.1 j = 2 * n := by
      rw [hjeq]; simp only [gapPos]
      have huniv : insert (⟨2 * k - 1, by omega⟩ : Fin (2 * k))
          (Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩)) = Finset.univ := by
        ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def, iff_true]; omega
      have hnot : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∉
          Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩) := by simp [Fin.lt_def]
      have hsum : ∑ i : Fin (2 * k), 2 * d.1 i = 2 * (n - k) := by rw [← Finset.mul_sum, d.2]
      have hins := Finset.sum_insert (f := fun i : Fin (2 * k) => 2 * d.1 i) hnot
      rw [huniv, hsum] at hins; omega
    omega

private lemma locateGap_unique {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (d : Comps (2 * k) (n - k)) (x : Fin (2 * n)) (j : Fin (2 * k))
    (h1 : gapPos d j ≤ x.1) (h2 : x.1 < gapPos d j + 1 + 2 * d.1 j) :
    locateGap hk hkn d x = j := by
  have hs := locateGap_spec hk hkn d x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := gapPos_step_le d hlt; omega
  · have := gapPos_step_le d hgt; omega

-- Assemble a Matching3NC n from (k, connected core m0, gap sizes d, gap matchings g)
private def assembleFnAt {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (x : Fin (2 * n)) (j : Fin (2 * k))
    (hs : gapPos d j ≤ x.1 ∧ x.1 < gapPos d j + 1 + 2 * d.1 j) : Fin (2 * n) :=
  if h : x.1 = gapPos d j then
    ⟨gapPos d (m0.1.1 j), gapPos_lt hk hkn d (m0.1.1 j)⟩
  else
    let off : Fin (2 * d.1 j) := ⟨x.1 - (gapPos d j + 1), by omega⟩
    ⟨gapPos d j + 1 + ((g j).1.1 off).1, by
      have hlt := ((g j).1.1 off).2
      have hend := gapPos_end_le hk hkn d j
      omega⟩

private def assembleFn {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (x : Fin (2 * n)) : Fin (2 * n) :=
  assembleFnAt hk hkn m0 d g x (locateGap hk hkn d x) (locateGap_spec hk hkn d x)

private lemma assembleFn_core {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (j : Fin (2 * k)) :
    assembleFn hk hkn m0 d g ⟨gapPos d j, gapPos_lt hk hkn d j⟩ =
      ⟨gapPos d (m0.1.1 j), gapPos_lt hk hkn d (m0.1.1 j)⟩ := by
  have hloc : locateGap hk hkn d ⟨gapPos d j, gapPos_lt hk hkn d j⟩ = j :=
    locateGap_unique hk hkn d _ j le_rfl (by dsimp only; omega)
  have hstep : ∀ (j' : Fin (2 * k)) (hs : gapPos d j' ≤ gapPos d j ∧
      gapPos d j < gapPos d j' + 1 + 2 * d.1 j'), j' = j →
      assembleFnAt hk hkn m0 d g ⟨gapPos d j, gapPos_lt hk hkn d j⟩ j' hs =
        ⟨gapPos d (m0.1.1 j), gapPos_lt hk hkn d (m0.1.1 j)⟩ := by
    rintro _ _ rfl
    simp only [assembleFnAt, ↓reduceDIte]
  exact hstep _ _ hloc

private lemma assembleFn_gap {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (j : Fin (2 * k)) (off : Fin (2 * d.1 j)) :
    assembleFn hk hkn m0 d g ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk hkn d j; omega⟩ =
      ⟨gapPos d j + 1 + ((g j).1.1 off).1, by
        have := ((g j).1.1 off).2; have := gapPos_end_le hk hkn d j; omega⟩ := by
  have hloc : locateGap hk hkn d ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk hkn d j; omega⟩ = j :=
    locateGap_unique hk hkn d _ j (by dsimp only; omega) (by dsimp only; omega)
  have hne : gapPos d j + 1 + off.1 ≠ gapPos d j := by omega
  have hstep : ∀ (j' : Fin (2 * k)) (hs : gapPos d j' ≤ gapPos d j + 1 + off.1 ∧
      gapPos d j + 1 + off.1 < gapPos d j' + 1 + 2 * d.1 j'), j' = j →
      assembleFnAt hk hkn m0 d g ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk hkn d j; omega⟩ j' hs =
        ⟨gapPos d j + 1 + ((g j).1.1 off).1, by
          have := ((g j).1.1 off).2; have := gapPos_end_le hk hkn d j; omega⟩ := by
    rintro j' _ hj
    subst j'
    unfold assembleFnAt
    rw [dif_neg hne]
    apply Fin.ext
    dsimp only
    have hoff : (⟨gapPos d j + 1 + off.1 - (gapPos d j + 1), by omega⟩ : Fin (2 * d.1 j)) = off :=
      Fin.ext (by dsimp only; omega)
    rw [hoff]
  exact hstep _ _ hloc

private def assemblePM {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j)) :
    PerfectMatching n :=
  ⟨assembleFn hk hkn m0 d g, by
    constructor
    · intro x
      set j := locateGap hk hkn d x
      have hs : gapPos d j ≤ x.1 ∧ x.1 < gapPos d j + 1 + 2 * d.1 j := locateGap_spec hk hkn d x
      by_cases hx : x.1 = gapPos d j
      · have hx' : x = ⟨gapPos d j, gapPos_lt hk hkn d j⟩ := Fin.ext hx
        rw [hx', assembleFn_core, assembleFn_core, pm_invol]
      · let off : Fin (2 * d.1 j) := ⟨x.1 - (gapPos d j + 1), by omega⟩
        have hx' : x = ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk hkn d j; omega⟩ :=
          Fin.ext (by dsimp only [off]; omega)
        rw [hx', assembleFn_gap, assembleFn_gap]
        apply Fin.ext; dsimp only; rw [pm_invol]
    · intro x heq
      set j := locateGap hk hkn d x
      have hs : gapPos d j ≤ x.1 ∧ x.1 < gapPos d j + 1 + 2 * d.1 j := locateGap_spec hk hkn d x
      by_cases hx : x.1 = gapPos d j
      · have hx' : x = ⟨gapPos d j, gapPos_lt hk hkn d j⟩ := Fin.ext hx
        rw [hx', assembleFn_core] at heq
        have hv : gapPos d (m0.1.1 j) = gapPos d j := congr_arg Fin.val heq
        exact pm_ne m0.1 j ((gapPos_strictMono d).injective hv)
      · let off : Fin (2 * d.1 j) := ⟨x.1 - (gapPos d j + 1), by omega⟩
        have hx' : x = ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk hkn d j; omega⟩ :=
          Fin.ext (by dsimp only [off]; omega)
        rw [hx', assembleFn_gap] at heq
        have hv := congr_arg Fin.val heq
        dsimp only at hv
        exact pm_ne (g j).1 off (Fin.ext (by omega))⟩

private lemma assemble_no_cross_core_gap {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (x y : Fin (2 * n))
    (hx_core : x.1 = gapPos d (locateGap hk hkn d x))
    (hy_gap : y.1 ≠ gapPos d (locateGap hk hkn d y)) :
    ¬ ((x < y ∧ y < (assemblePM hk hkn m0 d g).1 x ∧ (assemblePM hk hkn m0 d g).1 x < (assemblePM hk hkn m0 d g).1 y) ∨
       (y < x ∧ x < (assemblePM hk hkn m0 d g).1 y ∧ (assemblePM hk hkn m0 d g).1 y < (assemblePM hk hkn m0 d g).1 x)) := by
  set jx := locateGap hk hkn d x
  set jy := locateGap hk hkn d y
  have hsy : gapPos d jy ≤ y.1 ∧ y.1 < gapPos d jy + 1 + 2 * d.1 jy := locateGap_spec hk hkn d y
  have hx_eq : x = ⟨gapPos d jx, gapPos_lt hk hkn d jx⟩ := Fin.ext hx_core
  have hmx : ((assemblePM hk hkn m0 d g).1 x).1 = gapPos d (m0.1.1 jx) := by
    change (assembleFn hk hkn m0 d g x).1 = _; rw [hx_eq, assembleFn_core]
  have hmy : gapPos d jy + 1 ≤ ((assemblePM hk hkn m0 d g).1 y).1 ∧
      ((assemblePM hk hkn m0 d g).1 y).1 < gapPos d jy + 1 + 2 * d.1 jy := by
    let off : Fin (2 * d.1 jy) := ⟨y.1 - (gapPos d jy + 1), by omega⟩
    have hy' : y = ⟨gapPos d jy + 1 + off.1, by have := gapPos_end_le hk hkn d jy; omega⟩ :=
      Fin.ext (by dsimp only [off]; omega)
    change gapPos d jy + 1 ≤ (assembleFn hk hkn m0 d g y).1 ∧
      (assembleFn hk hkn m0 d g y).1 < gapPos d jy + 1 + 2 * d.1 jy
    rw [hy', assembleFn_gap]; dsimp only; have := ((g jy).1.1 off).2; omega
  have hnot_in : ∀ j : Fin (2 * k), gapPos d j ≤ gapPos d jy ∨ gapPos d jy + 1 + 2 * d.1 jy ≤ gapPos d j := by
    intro j
    rcases le_or_gt j jy with hle | hgt
    · left; exact (gapPos_strictMono d).monotone hle
    · right; exact gapPos_step_le d hgt
  have h1 := hnot_in jx
  have h2 := hnot_in (m0.1.1 jx)
  rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
  · have : x.1 < y.1 := c1; have : y.1 < ((assemblePM hk hkn m0 d g).1 x).1 := c2
    have : ((assemblePM hk hkn m0 d g).1 x).1 < ((assemblePM hk hkn m0 d g).1 y).1 := c3
    omega
  · have : y.1 < x.1 := c1; have : x.1 < ((assemblePM hk hkn m0 d g).1 y).1 := c2
    have : ((assemblePM hk hkn m0 d g).1 y).1 < ((assemblePM hk hkn m0 d g).1 x).1 := c3
    omega

private lemma assemble_no_cross_diff_gaps {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (m0 : Matching3NC k) (d : Comps (2 * k) (n - k)) (g : ∀ j : Fin (2 * k), Matching3NC (d.1 j))
    (x y : Fin (2 * n))
    (hx_gap : x.1 ≠ gapPos d (locateGap hk hkn d x))
    (hy_gap : y.1 ≠ gapPos d (locateGap hk hkn d y))
    (hdiff : locateGap hk hkn d x ≠ locateGap hk hkn d y) :
    ¬ ((x < y ∧ y < (assemblePM hk hkn m0 d g).1 x ∧ (assemblePM hk hkn m0 d g).1 x < (assemblePM hk hkn m0 d g).1 y) ∨
       (y < x ∧ x < (assemblePM hk hkn m0 d g).1 y ∧ (assemblePM hk hkn m0 d g).1 y < (assemblePM hk hkn m0 d g).1 x)) := by
  set jx := locateGap hk hkn d x
  set jy := locateGap hk hkn d y
  have hsx : gapPos d jx ≤ x.1 ∧ x.1 < gapPos d jx + 1 + 2 * d.1 jx := locateGap_spec hk hkn d x
  have hsy : gapPos d jy ≤ y.1 ∧ y.1 < gapPos d jy + 1 + 2 * d.1 jy := locateGap_spec hk hkn d y
  have hmx_range : gapPos d jx + 1 ≤ ((assemblePM hk hkn m0 d g).1 x).1 ∧
      ((assemblePM hk hkn m0 d g).1 x).1 < gapPos d jx + 1 + 2 * d.1 jx := by
    let off : Fin (2 * d.1 jx) := ⟨x.1 - (gapPos d jx + 1), by omega⟩
    have hx' : x = ⟨gapPos d jx + 1 + off.1, by have := gapPos_end_le hk hkn d jx; omega⟩ :=
      Fin.ext (by dsimp only [off]; omega)
    change gapPos d jx + 1 ≤ (assembleFn hk hkn m0 d g x).1 ∧
      (assembleFn hk hkn m0 d g x).1 < gapPos d jx + 1 + 2 * d.1 jx
    rw [hx', assembleFn_gap]; dsimp only; have := ((g jx).1.1 off).2; omega
  have hmy_range : gapPos d jy + 1 ≤ ((assemblePM hk hkn m0 d g).1 y).1 ∧
      ((assemblePM hk hkn m0 d g).1 y).1 < gapPos d jy + 1 + 2 * d.1 jy := by
    let off : Fin (2 * d.1 jy) := ⟨y.1 - (gapPos d jy + 1), by omega⟩
    have hy' : y = ⟨gapPos d jy + 1 + off.1, by have := gapPos_end_le hk hkn d jy; omega⟩ :=
      Fin.ext (by dsimp only [off]; omega)
    change gapPos d jy + 1 ≤ (assembleFn hk hkn m0 d g y).1 ∧
      (assembleFn hk hkn m0 d g y).1 < gapPos d jy + 1 + 2 * d.1 jy
    rw [hy', assembleFn_gap]; dsimp only; have := ((g jy).1.1 off).2; omega
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have hsep := gapPos_step_le d hlt
    rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
    · have : y.1 < ((assemblePM hk hkn m0 d g).1 x).1 := c2; omega
    · have : y.1 < x.1 := c1; omega
  · have hsep := gapPos_step_le d hgt
    rintro (⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩)
    · have : x.1 < y.1 := c1; omega
    · have : x.1 < ((assemblePM hk hkn m0 d g).1 y).1 := c2; omega

private def assemble {n : ℕ} (_hn : 1 ≤ n) :
    (Σ k : {k : ℕ // 1 ≤ k ∧ k ≤ n},
      {m0 : Matching3NC k.1 // IsConnectedMatching m0.1} × GapTuple (2 * k.1) (n - k.1)) →
    Matching3NC n := fun ⟨⟨k, hk, hkn⟩, ⟨⟨m0, _⟩, ⟨d, g⟩⟩⟩ =>
  ⟨assemblePM hk hkn m0 d g, by
    rintro ⟨a, b, c, hab, hbc, hcm, hmab, hmbc⟩
    have hcross_ab : a < b ∧ b < (assemblePM hk hkn m0 d g).1 a ∧
        (assemblePM hk hkn m0 d g).1 a < (assemblePM hk hkn m0 d g).1 b :=
      ⟨hab, lt_trans hbc hcm, hmab⟩
    have hcross_bc : b < c ∧ c < (assemblePM hk hkn m0 d g).1 b ∧
        (assemblePM hk hkn m0 d g).1 b < (assemblePM hk hkn m0 d g).1 c :=
      ⟨hbc, lt_trans hcm hmab, hmbc⟩
    by_cases ha : a.1 = gapPos d (locateGap hk hkn d a)
    · have hb : b.1 = gapPos d (locateGap hk hkn d b) := by
        by_contra hbn
        exact assemble_no_cross_core_gap hk hkn m0 d g a b ha hbn (Or.inl hcross_ab)
      have hc : c.1 = gapPos d (locateGap hk hkn d c) := by
        by_contra hcn
        exact assemble_no_cross_core_gap hk hkn m0 d g b c hb hcn (Or.inl hcross_bc)
      set ja := locateGap hk hkn d a
      set jb := locateGap hk hkn d b
      set jc := locateGap hk hkn d c
      have ha' : a = ⟨gapPos d ja, gapPos_lt hk hkn d ja⟩ := Fin.ext ha
      have hb' : b = ⟨gapPos d jb, gapPos_lt hk hkn d jb⟩ := Fin.ext hb
      have hc' : c = ⟨gapPos d jc, gapPos_lt hk hkn d jc⟩ := Fin.ext hc
      have hma : (assemblePM hk hkn m0 d g).1 a = ⟨gapPos d (m0.1.1 ja), gapPos_lt hk hkn d (m0.1.1 ja)⟩ := by
        change assembleFn hk hkn m0 d g a = _; rw [ha', assembleFn_core]
      have hmb : (assemblePM hk hkn m0 d g).1 b = ⟨gapPos d (m0.1.1 jb), gapPos_lt hk hkn d (m0.1.1 jb)⟩ := by
        change assembleFn hk hkn m0 d g b = _; rw [hb', assembleFn_core]
      have hmc : (assemblePM hk hkn m0 d g).1 c = ⟨gapPos d (m0.1.1 jc), gapPos_lt hk hkn d (m0.1.1 jc)⟩ := by
        change assembleFn hk hkn m0 d g c = _; rw [hc', assembleFn_core]
      have hlt_inv : ∀ u v : Fin (2 * k), gapPos d u < gapPos d v → u < v := fun u v h =>
        (gapPos_strictMono d).lt_iff_lt.mp h
      apply m0.2
      refine ⟨ja, jb, jc, hlt_inv _ _ (by rw [← ha, ← hb]; exact hab),
        hlt_inv _ _ (by rw [← hb, ← hc]; exact hbc),
        hlt_inv _ _ (by have : c.1 < ((assemblePM hk hkn m0 d g).1 a).1 := hcm; rw [hma] at this; rw [← hc]; exact this),
        hlt_inv _ _ (by have : ((assemblePM hk hkn m0 d g).1 a).1 < ((assemblePM hk hkn m0 d g).1 b).1 := hmab; rw [hma, hmb] at this; exact this),
        hlt_inv _ _ (by have : ((assemblePM hk hkn m0 d g).1 b).1 < ((assemblePM hk hkn m0 d g).1 c).1 := hmbc; rw [hmb, hmc] at this; exact this)⟩
    · have hb : b.1 ≠ gapPos d (locateGap hk hkn d b) := fun hbc' =>
        assemble_no_cross_core_gap hk hkn m0 d g b a hbc' ha (Or.inr hcross_ab)
      have hc : c.1 ≠ gapPos d (locateGap hk hkn d c) := fun hcc' =>
        assemble_no_cross_core_gap hk hkn m0 d g c b hcc' hb (Or.inr hcross_bc)
      have hjab : locateGap hk hkn d a = locateGap hk hkn d b := by
        by_contra hne; exact assemble_no_cross_diff_gaps hk hkn m0 d g a b ha hb hne (Or.inl hcross_ab)
      have hjbc : locateGap hk hkn d b = locateGap hk hkn d c := by
        by_contra hne; exact assemble_no_cross_diff_gaps hk hkn m0 d g b c hb hc hne (Or.inl hcross_bc)
      set j := locateGap hk hkn d a
      have hsa : gapPos d j ≤ a.1 ∧ a.1 < gapPos d j + 1 + 2 * d.1 j := locateGap_spec hk hkn d a
      have hsb := locateGap_spec hk hkn d b; rw [← hjab] at hsb hb
      have hsc := locateGap_spec hk hkn d c; rw [← hjbc, ← hjab] at hsc hc
      let oa : Fin (2 * d.1 j) := ⟨a.1 - (gapPos d j + 1), by omega⟩
      let ob : Fin (2 * d.1 j) := ⟨b.1 - (gapPos d j + 1), by omega⟩
      let oc : Fin (2 * d.1 j) := ⟨c.1 - (gapPos d j + 1), by omega⟩
      have ha' : a = ⟨gapPos d j + 1 + oa.1, by have := gapPos_end_le hk hkn d j; omega⟩ :=
        Fin.ext (by dsimp only [oa]; omega)
      have hb' : b = ⟨gapPos d j + 1 + ob.1, by have := gapPos_end_le hk hkn d j; omega⟩ :=
        Fin.ext (by dsimp only [ob]; omega)
      have hc' : c = ⟨gapPos d j + 1 + oc.1, by have := gapPos_end_le hk hkn d j; omega⟩ :=
        Fin.ext (by dsimp only [oc]; omega)
      have hma : ((assemblePM hk hkn m0 d g).1 a).1 = gapPos d j + 1 + ((g j).1.1 oa).1 := by
        change (assembleFn hk hkn m0 d g a).1 = _; rw [ha', assembleFn_gap]
      have hmb : ((assemblePM hk hkn m0 d g).1 b).1 = gapPos d j + 1 + ((g j).1.1 ob).1 := by
        change (assembleFn hk hkn m0 d g b).1 = _; rw [hb', assembleFn_gap]
      have hmc : ((assemblePM hk hkn m0 d g).1 c).1 = gapPos d j + 1 + ((g j).1.1 oc).1 := by
        change (assembleFn hk hkn m0 d g c).1 = _; rw [hc', assembleFn_gap]
      apply (g j).2
      refine ⟨oa, ob, oc, ?_, ?_, ?_, ?_, ?_⟩
      · show oa.1 < ob.1; have : a.1 < b.1 := hab; dsimp only [oa, ob]; omega
      · show ob.1 < oc.1; have : b.1 < c.1 := hbc; dsimp only [ob, oc]; omega
      · show oc.1 < ((g j).1.1 oa).1
        have h1 : c.1 < ((assemblePM hk hkn m0 d g).1 a).1 := hcm
        rw [hma] at h1; dsimp only [oc]; omega
      · show ((g j).1.1 oa).1 < ((g j).1.1 ob).1; have : ((assemblePM hk hkn m0 d g).1 a).1 < ((assemblePM hk hkn m0 d g).1 b).1 := hmab; rw [hma, hmb] at this; omega
      · show ((g j).1.1 ob).1 < ((g j).1.1 oc).1; have : ((assemblePM hk hkn m0 d g).1 b).1 < ((assemblePM hk hkn m0 d g).1 c).1 := hmbc; rw [hmb, hmc] at this; omega⟩

-- Connected component of 0 in `assemble` is EXACTLY the core vertices `{gapPos d j | j}`!
private noncomputable def coreVerts {n : ℕ} (hn : 1 ≤ n) (m : Matching3NC n) : Finset (Fin (2 * n)) := by
  classical
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  have hz0_lt : z0 < m.1.1 z0 := lt_of_le_of_ne (Nat.zero_le _) (pm_ne m.1 z0).symm
  let c0 : LeftEndpoint m.1 := ⟨z0, hz0_lt⟩
  exact Finset.univ.filter fun x =>
    ∃ u : LeftEndpoint m.1, (crossingGraph m.1).Reachable c0 u ∧ (x = u.1 ∨ x = m.1.1 u.1)

private lemma coreVerts_assemble {n : ℕ} (hn : 1 ≤ n)
    (k : {k : ℕ // 1 ≤ k ∧ k ≤ n})
    (m0 : {m0 : Matching3NC k.1 // IsConnectedMatching m0.1})
    (d : Comps (2 * k.1) (n - k.1)) (g : ∀ j : Fin (2 * k.1), Matching3NC (d.1 j)) :
    coreVerts hn (assemble hn ⟨k, ⟨m0, ⟨d, g⟩⟩⟩) =
      Finset.univ.image (fun j : Fin (2 * k.1) => (⟨gapPos d j, gapPos_lt k.2.1 k.2.2 d j⟩ : Fin (2 * n))) := by
  classical
  rcases k with ⟨k, hk, hkn⟩
  rcases m0 with ⟨m0, hm0⟩
  set m := assemble hn ⟨⟨k, hk, hkn⟩, ⟨⟨m0, hm0⟩, ⟨d, g⟩⟩⟩
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  have hz0_lt : z0 < m.1.1 z0 := lt_of_le_of_ne (Nat.zero_le _) (pm_ne m.1 z0).symm
  let c0 : LeftEndpoint m.1 := ⟨z0, hz0_lt⟩
  let z0' : Fin (2 * k) := ⟨0, by omega⟩
  have hz0'_lt : z0' < m0.1.1 z0' := lt_of_le_of_ne (Nat.zero_le _) (pm_ne m0.1 z0').symm
  let c0' : LeftEndpoint m0.1 := ⟨z0', hz0'_lt⟩
  -- Map a left endpoint of m0 to a left endpoint of m
  let liftE : LeftEndpoint m0.1 → LeftEndpoint m.1 := fun u' =>
    ⟨⟨gapPos d u'.1, gapPos_lt hk hkn d u'.1⟩, by
      show gapPos d u'.1 < (assembleFn hk hkn m0 d g ⟨gapPos d u'.1, gapPos_lt hk hkn d u'.1⟩).1
      rw [assembleFn_core]; exact gapPos_strictMono d u'.2⟩
  have hlift_adj : ∀ u v : LeftEndpoint m0.1,
      (crossingGraph m0.1).Adj u v → (crossingGraph m.1).Adj (liftE u) (liftE v) := by
    intro u v hadj
    have hmu : m.1.1 (liftE u).1 = ⟨gapPos d (m0.1.1 u.1), gapPos_lt hk hkn d (m0.1.1 u.1)⟩ :=
      assembleFn_core hk hkn m0 d g u.1
    have hmv : m.1.1 (liftE v).1 = ⟨gapPos d (m0.1.1 v.1), gapPos_lt hk hkn d (m0.1.1 v.1)⟩ :=
      assembleFn_core hk hkn m0 d g v.1
    rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · left; refine ⟨gapPos_strictMono d a1, ?_, ?_⟩
      · rw [hmu]; exact gapPos_strictMono d a2
      · rw [hmu, hmv]; exact gapPos_strictMono d a3
    · right; refine ⟨gapPos_strictMono d a1, ?_, ?_⟩
      · rw [hmv]; exact gapPos_strictMono d a2
      · rw [hmv, hmu]; exact gapPos_strictMono d a3
  have hlift_walk : ∀ {u v : LeftEndpoint m0.1},
      (crossingGraph m0.1).Walk u v → (crossingGraph m.1).Reachable (liftE u) (liftE v) := by
    intro u v p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hlift_adj _ _ hadj).reachable.trans ih
  have hlift_c0 : liftE c0' = c0 := by
    apply Subtype.ext; apply Fin.ext; exact gapPos_zero hk d
  -- Every vertex reachable from c0 in m is a core vertex (i.e. x.1 = gapPos d (locateGap x))
  have hreach_core : ∀ {u v : LeftEndpoint m.1},
      (crossingGraph m.1).Walk u v →
      u.1.1 = gapPos d (locateGap hk hkn d u.1) →
      v.1.1 = gapPos d (locateGap hk hkn d v.1) := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | cons hadj _ ih =>
      apply ih
      by_contra hnot
      exact assemble_no_cross_core_gap hk hkn m0 d g _ _ hu hnot hadj
  have hloc0_eq : z0.1 = gapPos d (locateGap hk hkn d z0) := by
    have hloc0 : locateGap hk hkn d z0 = ⟨0, by omega⟩ :=
      locateGap_unique hk hkn d z0 ⟨0, by omega⟩
        (by rw [gapPos_zero hk d])
        (by rw [gapPos_zero hk d]; dsimp only [z0]; omega)
    rw [hloc0, gapPos_zero hk d]
  ext x
  simp only [coreVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨u, hreach, hx | hx⟩
    · have hu_core : u.1.1 = gapPos d (locateGap hk hkn d u.1) :=
        hreach.elim fun p => hreach_core p hloc0_eq
      exact ⟨locateGap hk hkn d u.1, Fin.ext (by rw [hx, hu_core])⟩
    · have hu_core : u.1.1 = gapPos d (locateGap hk hkn d u.1) :=
        hreach.elim fun p => hreach_core p hloc0_eq
      set j := locateGap hk hkn d u.1
      have hu' : u.1 = ⟨gapPos d j, gapPos_lt hk hkn d j⟩ := Fin.ext hu_core
      refine ⟨m0.1.1 j, ?_⟩
      rw [hx]
      change ⟨gapPos d (m0.1.1 j), gapPos_lt hk hkn d (m0.1.1 j)⟩ = assembleFn hk hkn m0 d g u.1
      rw [hu', assembleFn_core]
  · rintro ⟨j, rfl⟩
    by_cases hj : j < m0.1.1 j
    · refine ⟨liftE ⟨j, hj⟩, ?_, Or.inl rfl⟩
      change (crossingGraph m.1).Reachable c0 (liftE ⟨j, hj⟩)
      rw [← hlift_c0]
      exact (hm0.preconnected c0' ⟨j, hj⟩).elim hlift_walk
    · have hmj : m0.1.1 j < j := lt_of_le_of_ne (le_of_not_gt hj) (pm_ne m0.1 j)
      have hmj_lt : m0.1.1 j < m0.1.1 (m0.1.1 j) := by rw [pm_invol]; exact hmj
      refine ⟨liftE ⟨m0.1.1 j, hmj_lt⟩, ?_, Or.inr ?_⟩
      · change (crossingGraph m.1).Reachable c0 (liftE ⟨m0.1.1 j, hmj_lt⟩)
        rw [← hlift_c0]
        exact (hm0.preconnected c0' ⟨m0.1.1 j, hmj_lt⟩).elim hlift_walk
      · change ⟨gapPos d j, gapPos_lt hk hkn d j⟩ = assembleFn hk hkn m0 d g _
        rw [assembleFn_core, pm_invol]

private lemma assemble_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (assemble hn) := by
  rintro ⟨⟨k₁, hk1, hkn1⟩, ⟨⟨m0₁, hm1⟩, ⟨d₁, g₁⟩⟩⟩ ⟨⟨k₂, hk2, hkn2⟩, ⟨⟨m0₂, hm2⟩, ⟨d₂, g₂⟩⟩⟩ heq
  have hcv := congr_arg (coreVerts hn) heq
  rw [coreVerts_assemble hn ⟨k₁, hk1, hkn1⟩ ⟨m0₁, hm1⟩ d₁ g₁,
      coreVerts_assemble hn ⟨k₂, hk2, hkn2⟩ ⟨m0₂, hm2⟩ d₂ g₂] at hcv
  have hinj1 : Function.Injective (fun j : Fin (2 * k₁) => (⟨gapPos d₁ j, gapPos_lt hk1 hkn1 d₁ j⟩ : Fin (2 * n))) := by
    intro i j h; exact (gapPos_strictMono d₁).injective (congr_arg Fin.val h)
  have hinj2 : Function.Injective (fun j : Fin (2 * k₂) => (⟨gapPos d₂ j, gapPos_lt hk2 hkn2 d₂ j⟩ : Fin (2 * n))) := by
    intro i j h; exact (gapPos_strictMono d₂).injective (congr_arg Fin.val h)
  have hcard := congr_arg Finset.card hcv
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq
  -- Both gapPos d₁ and gapPos d₂ enumerate the same Finset in strictly increasing order -> equal!
  have hgp_eq : ∀ j : Fin (2 * k₁), gapPos d₁ j = gapPos d₂ j := by
    have hmem : ∀ j : Fin (2 * k₁), ∃ j', gapPos d₁ j = gapPos d₂ j' := by
      intro j
      have h1 : (⟨gapPos d₁ j, gapPos_lt hk1 hkn1 d₁ j⟩ : Fin (2 * n)) ∈
          Finset.univ.image (fun j : Fin (2 * k₁) => (⟨gapPos d₁ j, gapPos_lt hk1 hkn1 d₁ j⟩ : Fin (2 * n))) :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rw [hcv, Finset.mem_image] at h1
      rcases h1 with ⟨j', _, hEq⟩
      exact ⟨j', (congr_arg Fin.val hEq).symm⟩
    have hmem2 : ∀ j : Fin (2 * k₁), ∃ j', gapPos d₂ j = gapPos d₁ j' := by
      intro j
      have h1 : (⟨gapPos d₂ j, gapPos_lt hk2 hkn2 d₂ j⟩ : Fin (2 * n)) ∈
          Finset.univ.image (fun j : Fin (2 * k₁) => (⟨gapPos d₂ j, gapPos_lt hk2 hkn2 d₂ j⟩ : Fin (2 * n))) :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rw [← hcv, Finset.mem_image] at h1
      rcases h1 with ⟨j', _, hEq⟩
      exact ⟨j', (congr_arg Fin.val hEq).symm⟩
    intro j
    rcases j with ⟨i, hi⟩
    induction i with
    | zero => rw [gapPos_zero hk1 d₁, gapPos_zero hk1 d₂]
    | succ i ih =>
      have hprev := ih (by omega)
      rcases hmem ⟨i + 1, hi⟩ with ⟨j', hj'⟩
      rcases hmem2 ⟨i + 1, hi⟩ with ⟨j'', hj''⟩
      have h1 : i < j'.1 := by
        have hlt : gapPos d₂ ⟨i, by dsimp only; omega⟩ < gapPos d₂ j' := by
          rw [← hprev, ← hj']; exact gapPos_strictMono d₁ (show (⟨i, by omega⟩ : Fin (2 * k₁)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
        exact (gapPos_strictMono d₂).lt_iff_lt.mp hlt
      have h2 : i < j''.1 := by
        have hlt : gapPos d₁ ⟨i, by dsimp only; omega⟩ < gapPos d₁ j'' := by
          rw [hprev, ← hj'']; exact gapPos_strictMono d₂ (show (⟨i, by omega⟩ : Fin (2 * k₁)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
        exact (gapPos_strictMono d₁).lt_iff_lt.mp hlt
      have hle1 : gapPos d₂ ⟨i + 1, hi⟩ ≤ gapPos d₂ j' :=
        (gapPos_strictMono d₂).monotone (show (⟨i + 1, hi⟩ : Fin (2 * k₁)) ≤ j' by show i + 1 ≤ j'.1; omega)
      have hle2 : gapPos d₁ ⟨i + 1, hi⟩ ≤ gapPos d₁ j'' :=
        (gapPos_strictMono d₁).monotone (show (⟨i + 1, hi⟩ : Fin (2 * k₁)) ≤ j'' by show i + 1 ≤ j''.1; omega)
      omega
  have hd_eq : d₁ = d₂ := by
    apply Subtype.ext; funext j
    by_cases hlast : j.1 + 1 < 2 * k₁
    · have hs1 := gapPos_succ d₁ j.1 hlast
      have hs2 := gapPos_succ d₂ j.1 hlast
      have h1 := hgp_eq ⟨j.1 + 1, hlast⟩
      have h2 := hgp_eq j
      have hj_eq : (⟨j.1, by omega⟩ : Fin (2 * k₁)) = j := Fin.ext rfl
      rw [hj_eq] at hs1 hs2
      omega
    · have hsum1 : ∑ i : Fin (2 * k₁), d₁.1 i = n - k₁ := d₁.2
      have hsum2 : ∑ i : Fin (2 * k₁), d₂.1 i = n - k₁ := d₂.2
      have hrest : ∀ i : Fin (2 * k₁), i ≠ j → d₁.1 i = d₂.1 i := by
        intro i hne
        have hilt : i.1 + 1 < 2 * k₁ := by
          have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          dsimp only at *; omega
        have hs1 := gapPos_succ d₁ i.1 hilt
        have hs2 := gapPos_succ d₂ i.1 hilt
        have h1 := hgp_eq ⟨i.1 + 1, hilt⟩
        have h2 := hgp_eq i
        have hi_eq : (⟨i.1, by omega⟩ : Fin (2 * k₁)) = i := Fin.ext rfl
        rw [hi_eq] at hs1 hs2; omega
      have heq_s : ∑ i ∈ Finset.univ.erase j, d₁.1 i = ∑ i ∈ Finset.univ.erase j, d₂.1 i :=
        Finset.sum_congr rfl fun i hi => hrest i (Finset.ne_of_mem_erase hi)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum1 hsum2
      omega
  subst hd_eq
  have hm0_eq : m0₁ = m0₂ := by
    apply Subtype.ext; apply Subtype.ext; funext j
    have hfun := congr_fun (congr_arg (fun x : Matching3NC n => x.1.1) heq)
      ⟨gapPos d₁ j, gapPos_lt hk1 hkn1 d₁ j⟩
    change assembleFn hk1 hkn1 m0₁ d₁ g₁ _ = assembleFn hk1 hkn1 m0₂ d₁ g₂ _ at hfun
    rw [assembleFn_core, assembleFn_core] at hfun
    exact (gapPos_strictMono d₁).injective (congr_arg Fin.val hfun)
  subst hm0_eq
  have hg_eq : g₁ = g₂ := by
    funext j
    apply Subtype.ext; apply Subtype.ext; funext off
    have hfun := congr_fun (congr_arg (fun x : Matching3NC n => x.1.1) heq)
      ⟨gapPos d₁ j + 1 + off.1, by have := gapPos_end_le hk1 hkn1 d₁ j; omega⟩
    change assembleFn hk1 hkn1 m0₁ d₁ g₁ _ = assembleFn hk1 hkn1 m0₁ d₁ g₂ _ at hfun
    rw [assembleFn_gap, assembleFn_gap] at hfun
    have hv := congr_arg Fin.val hfun
    dsimp only at hv
    exact Fin.ext (by omega)
  subst hg_eq
  rfl

-- Helper: any fixed-point-free involution on a Finset implies its cardinality is even (2 * left count)
private lemma card_even_of_fpf_invol {α : Type*} [LinearOrder α] (S : Finset α)
    (f : α → α) (hclosed : ∀ x ∈ S, f x ∈ S)
    (hinvol : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    ∃ d : ℕ, S.card = 2 * d := by
  classical
  let L := S.filter (fun x => x < f x)
  let R := S.filter (fun x => f x < x)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hunion : L ∪ R = S := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hlt⟩
      rw [Finset.mem_filter]
      exact ⟨hclosed x hxS, by rw [hinvol x hxS]; exact hlt⟩
    · intro x hx y hy hxy
      have := congr_arg f hxy
      rw [hinvol x (Finset.mem_filter.mp hx).1, hinvol y (Finset.mem_filter.mp hy).1] at this
      exact this
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hlt⟩
      refine ⟨f y, Finset.mem_filter.mpr ⟨hclosed y hyS, by rw [hinvol y hyS]; exact hlt⟩, hinvol y hyS⟩
  refine ⟨L.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  omega

private lemma assemble_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (assemble hn) := by
  classical
  intro m
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  have hz0_lt : z0 < m.1.1 z0 := lt_of_le_of_ne (Nat.zero_le _) (pm_ne m.1 z0).symm
  let c0 : LeftEndpoint m.1 := ⟨z0, hz0_lt⟩
  let C0 : Set (LeftEndpoint m.1) := {u | (crossingGraph m.1).Reachable c0 u}
  let V0 : Finset (Fin (2 * n)) := coreVerts hn m
  have hV0_mem : ∀ x : Fin (2 * n), x ∈ V0 ↔ ∃ u : LeftEndpoint m.1, u ∈ C0 ∧ (x = u.1 ∨ x = m.1.1 u.1) := by
    intro x; simp [V0, coreVerts, C0, c0, z0]
  have hV0_closed : ∀ x ∈ V0, m.1.1 x ∈ V0 := by
    intro x hx
    rw [hV0_mem] at hx ⊢
    rcases hx with ⟨u, hu, rfl | rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
    · exact ⟨u, hu, Or.inl (pm_invol m.1 u.1)⟩
  have hz0_V0 : z0 ∈ V0 := (hV0_mem z0).mpr ⟨c0, SimpleGraph.Reachable.refl c0, Or.inl rfl⟩
  -- V0 has even cardinality 2 * k with 1 ≤ k ≤ n
  rcases card_even_of_fpf_invol V0 m.1.1 hV0_closed (fun x _ => pm_invol m.1 x) (fun x _ => pm_ne m.1 x) with ⟨k, hk_card⟩
  have hk_pos : 1 ≤ k := by
    have hpos : 0 < V0.card := Finset.card_pos.mpr ⟨z0, hz0_V0⟩
    omega
  have hk_le : k ≤ n := by
    have hle : V0.card ≤ 2 * n := by
      have := Finset.card_le_univ V0
      simpa using this
    omega
  -- Order isomorphism e0 : Fin (2 * k) ≃o V0
  let e0 : Fin (2 * k) ≃o V0 := V0.orderIsoOfFin hk_card
  have he0_mono : StrictMono (fun i : Fin (2 * k) => (e0 i).1) := fun i j hij => e0.strictMono hij
  have he0_zero : (e0 ⟨0, by omega⟩).1 = z0 := by
    apply le_antisymm
    · have hle : (e0 ⟨0, by omega⟩) ≤ ⟨z0, hz0_V0⟩ := by
        have hidx : (⟨0, by omega⟩ : Fin (2 * k)) ≤ e0.symm ⟨z0, hz0_V0⟩ := Nat.zero_le _
        simpa using e0.monotone hidx
      exact hle
    · exact Nat.zero_le _
  -- Build connected core m0 on Fin (2 * k)
  let m0fn : Fin (2 * k) → Fin (2 * k) := fun i => e0.symm ⟨m.1.1 (e0 i).1, hV0_closed _ (e0 i).2⟩
  have hm0_val : ∀ i : Fin (2 * k), (e0 (m0fn i)).1 = m.1.1 (e0 i).1 := fun i => by
    simp [m0fn]
  let m0PM : PerfectMatching k :=
    ⟨m0fn, by
      constructor
      · intro i
        apply he0_mono.injective
        dsimp only
        rw [hm0_val, hm0_val, pm_invol]
      · intro i heq
        have h1 := congr_arg (fun j => (e0 j).1) heq
        rw [hm0_val] at h1
        exact pm_ne m.1 (e0 i).1 h1⟩
  have hm0_3nc : IsThreeNoncrossing m0PM := by
    rintro ⟨a, b, c, hab, hbc, hcm, hmab, hmbc⟩
    apply m.2
    refine ⟨(e0 a).1, (e0 b).1, (e0 c).1, he0_mono hab, he0_mono hbc, ?_, ?_, ?_⟩
    · rw [← hm0_val a]; exact he0_mono hcm
    · rw [← hm0_val a, ← hm0_val b]; exact he0_mono hmab
    · rw [← hm0_val b, ← hm0_val c]; exact he0_mono hmbc
  have hm0_conn : IsConnectedMatching m0PM := by
    let z0' : Fin (2 * k) := ⟨0, by omega⟩
    have hz0'_lt : z0' < m0PM.1 z0' := lt_of_le_of_ne (Nat.zero_le _) (pm_ne m0PM z0').symm
    let c0' : LeftEndpoint m0PM := ⟨z0', hz0'_lt⟩
    have : Nonempty (LeftEndpoint m0PM) := ⟨c0'⟩
    -- Every u ∈ C0 maps back to a LeftEndpoint of m0PM via e0.symm
    have hdown_mem : ∀ u : LeftEndpoint m.1, u ∈ C0 → u.1 ∈ V0 := fun u hu =>
      (hV0_mem u.1).mpr ⟨u, hu, Or.inl rfl⟩
    let downE : ∀ u : LeftEndpoint m.1, u ∈ C0 → LeftEndpoint m0PM := fun u hu =>
      ⟨e0.symm ⟨u.1, hdown_mem u hu⟩, by
        apply he0_mono.lt_iff_lt.mp
        rw [hm0_val]
        simp only [OrderIso.apply_symm_apply]
        exact u.2⟩
    have hdown_adj : ∀ (u v : LeftEndpoint m.1) (hu : u ∈ C0) (hv : v ∈ C0),
        (crossingGraph m.1).Adj u v → (crossingGraph m0PM).Adj (downE u hu) (downE v hv) := by
      intro u v hu hv hadj
      have hu1 : (e0 (downE u hu).1).1 = u.1 := by simp [downE]
      have hv1 : (e0 (downE v hv).1).1 = v.1 := by simp [downE]
      have hmu : (e0 (m0PM.1 (downE u hu).1)).1 = m.1.1 u.1 := by rw [hm0_val, hu1]
      have hmv : (e0 (m0PM.1 (downE v hv).1)).1 = m.1.1 v.1 := by rw [hm0_val, hv1]
      rcases hadj with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · left; exact ⟨he0_mono.lt_iff_lt.mp (by rw [hu1, hv1]; exact a1),
          he0_mono.lt_iff_lt.mp (by rw [hv1, hmu]; exact a2),
          he0_mono.lt_iff_lt.mp (by rw [hmu, hmv]; exact a3)⟩
      · right; exact ⟨he0_mono.lt_iff_lt.mp (by rw [hv1, hu1]; exact a1),
          he0_mono.lt_iff_lt.mp (by rw [hu1, hmv]; exact a2),
          he0_mono.lt_iff_lt.mp (by rw [hmv, hmu]; exact a3)⟩
    have hdown_walk : ∀ {u v : LeftEndpoint m.1} (hu : u ∈ C0) (p : (crossingGraph m.1).Walk u v),
        (crossingGraph m0PM).Reachable (downE u hu) (downE v (hu.trans p.reachable)) := by
      intro u v hu p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u w v hadj p' ih =>
        have hw : w ∈ C0 := hu.trans hadj.reachable
        exact (hdown_adj u w hu hw hadj).reachable.trans (ih hw)
    have hdown_c0 : downE c0 (SimpleGraph.Reachable.refl c0) = c0' := by
      apply Subtype.ext; apply he0_mono.injective
      simp only [downE, OrderIso.apply_symm_apply, c0', z0', he0_zero]; rfl
    have hreach_all : ∀ u' : LeftEndpoint m0PM, (crossingGraph m0PM).Reachable c0' u' := by
      intro u'
      have hu_lt : (e0 u'.1).1 < m.1.1 (e0 u'.1).1 := by
        rw [← hm0_val u'.1]; exact he0_mono u'.2
      let u : LeftEndpoint m.1 := ⟨(e0 u'.1).1, hu_lt⟩
      have huC0 : u ∈ C0 := by
        rcases (hV0_mem (e0 u'.1).1).mp (e0 u'.1).2 with ⟨w, hw, hEq | hEq⟩
        · have : u = w := Subtype.ext hEq; exact this ▸ hw
        · exfalso
          have hlt1 : w.1 < m.1.1 w.1 := w.2
          have hlt2 : u.1 < m.1.1 u.1 := u.2
          have : m.1.1 u.1 = w.1 := by change m.1.1 (e0 u'.1).1 = w.1; rw [hEq, pm_invol]
          have : u.1 = m.1.1 w.1 := hEq
          omega
      have hu_down : downE u huC0 = u' := by
        apply Subtype.ext; apply he0_mono.injective; simp [downE, u]
      rw [← hdown_c0, ← hu_down]
      exact huC0.elim fun p => hdown_walk (SimpleGraph.Reachable.refl c0) p
    exact ⟨fun u' v' => (hreach_all u').symm.trans (hreach_all v')⟩
  -- Crucial: no chord outside C0 straddles any vertex of V0!
  have hno_straddle : ∀ (w : LeftEndpoint m.1), w ∉ C0 →
      ∀ v ∈ V0, ¬ (w.1 < v ∧ v < m.1.1 w.1) := by
    intro w hwC0 v hvV0 ⟨h1, h2⟩
    have hnot_eq : ∀ x ∈ V0, x ≠ w.1 ∧ x ≠ m.1.1 w.1 := by
      intro x hx
      rcases (hV0_mem x).mp hx with ⟨u, huC0, rfl | rfl⟩
      · refine ⟨fun h => hwC0 ((Subtype.ext h : u = w) ▸ huC0), fun h => ?_⟩
        have hmu : m.1.1 u.1 = w.1 := by rw [h, pm_invol]
        have := u.2; have := w.2; omega
      · refine ⟨fun h => ?_, fun h => hwC0 ((Subtype.ext (pm_injective m.1 h) : u = w) ▸ huC0)⟩
        have hmu : u.1 = m.1.1 w.1 := by rw [← h, pm_invol]
        have := u.2; have := w.2; omega
    let P : LeftEndpoint m.1 → Prop := fun u => w.1 < u.1 ∧ u.1 < m.1.1 w.1
    have hP_dich : ∀ u : LeftEndpoint m.1, u ∈ C0 →
        (P u → w.1 < u.1 ∧ u.1 < m.1.1 u.1 ∧ m.1.1 u.1 < m.1.1 w.1) ∧
        (¬ P u → (u.1 < w.1 ∨ m.1.1 w.1 < u.1) ∧ (m.1.1 u.1 < w.1 ∨ m.1.1 w.1 < m.1.1 u.1)) := by
      intro u huC0
      have hu_ne := hnot_eq u.1 ((hV0_mem u.1).mpr ⟨u, huC0, Or.inl rfl⟩)
      have hmu_ne := hnot_eq (m.1.1 u.1) ((hV0_mem _).mpr ⟨u, huC0, Or.inr rfl⟩)
      have hnadj : ¬ (crossingGraph m.1).Adj u w := fun hadj => hwC0 (huC0.trans hadj.reachable)
      simp only [crossingGraph, not_or, not_and] at hnadj
      have hlt_u := u.2
      constructor
      · intro hP; refine ⟨hP.1, hlt_u, ?_⟩
        by_contra hge
        exact hnadj.2 hP.1 hP.2 (lt_of_le_of_ne (le_of_not_gt hge) hmu_ne.2.symm)
      · intro hnP
        have hu_out : u.1 < w.1 ∨ m.1.1 w.1 < u.1 := by
          by_contra h; push Not at h
          exact hnP ⟨lt_of_le_of_ne h.1 hu_ne.1.symm, lt_of_le_of_ne h.2 hu_ne.2⟩
        refine ⟨hu_out, ?_⟩
        rcases hu_out with ha | hb
        · by_contra h; push Not at h
          exact hnadj.1 ha (lt_of_le_of_ne h.1 hmu_ne.1.symm) (lt_of_le_of_ne h.2 hmu_ne.2)
        · exact Or.inr (lt_trans hb hlt_u)
    have hP_adj : ∀ u₁ u₂ : LeftEndpoint m.1, u₁ ∈ C0 → (crossingGraph m.1).Adj u₁ u₂ → (P u₁ ↔ P u₂) := by
      intro u₁ u₂ hu1 hadj
      have hu2 : u₂ ∈ C0 := hu1.trans hadj.reachable
      have d1 := hP_dich u₁ hu1; have d2 := hP_dich u₂ hu2
      constructor
      · intro hP1; by_contra hP2
        rcases d1.1 hP1 with ⟨a1, _, a3⟩; rcases d2.2 hP2 with ⟨b1, b2⟩
        rcases hadj with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> rcases b1 with x | x <;> rcases b2 with y | y <;>
          exact absurd (by omega : False) id
      · intro hP2; by_contra hP1
        rcases d2.1 hP2 with ⟨a1, _, a3⟩; rcases d1.2 hP1 with ⟨b1, b2⟩
        rcases hadj with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> rcases b1 with x | x <;> rcases b2 with y | y <;>
          exact absurd (by omega : False) id
    have hP_walk : ∀ {u₁ u₂ : LeftEndpoint m.1}, u₁ ∈ C0 → (crossingGraph m.1).Walk u₁ u₂ → (P u₁ ↔ P u₂) := by
      intro u₁ u₂ hu1 p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hP_adj _ _ hu1 hadj).trans (ih (hu1.trans hadj.reachable))
    rcases (hV0_mem v).mp hvV0 with ⟨u, huC0, hv_eq⟩
    have hPu : P u := by
      by_contra hnP
      rcases (hP_dich u huC0).2 hnP with ⟨a1, a2⟩
      rcases hv_eq with rfl | rfl <;> rcases a1 with x | x <;> rcases a2 with y | y <;> omega
    have hPc0 : P c0 := (huC0.symm.elim (fun p => hP_walk huC0 p)).mp hPu
    exact Nat.not_lt_zero w.1.1 hPc0.1
  -- Define the 2k open gaps between consecutive elements of V0
  let nextPos (j : Fin (2 * k)) : ℕ :=
    if h : j.1 + 1 < 2 * k then (e0 ⟨j.1 + 1, h⟩).1.1 else 2 * n
  let gapSet (j : Fin (2 * k)) : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun x => (e0 j).1.1 < x.1 ∧ x.1 < nextPos j
  have hgap_notV0 : ∀ (j : Fin (2 * k)) (x : Fin (2 * n)), x ∈ gapSet j → x ∉ V0 := by
    intro j x hx hxV0
    rcases Finset.mem_filter.mp hx with ⟨_, hgt, hlt⟩
    let jx := e0.symm ⟨x, hxV0⟩
    have hjx_eq : (e0 jx).1 = x := by simp [jx]
    have h1 : j < jx := he0_mono.lt_iff_lt.mp (by rw [hjx_eq]; exact hgt)
    have h2 : j.1 + 1 ≤ jx.1 := h1
    have hj_lt : j.1 + 1 < 2 * k := by omega
    have h3 : (e0 ⟨j.1 + 1, hj_lt⟩).1.1 ≤ (e0 jx).1.1 := he0_mono.monotone (show (⟨j.1 + 1, hj_lt⟩ : Fin (2 * k)) ≤ jx from h2)
    rw [hjx_eq] at h3
    simp only [nextPos, dif_pos hj_lt] at hlt
    omega
  have hgap_closed : ∀ (j : Fin (2 * k)) (x : Fin (2 * n)), x ∈ gapSet j → m.1.1 x ∈ gapSet j := by
    intro j x hx
    have hx_notV0 := hgap_notV0 j x hx
    have hmx_notV0 : m.1.1 x ∉ V0 := fun hmV0 => hx_notV0 (by rw [← pm_invol m.1 x]; exact hV0_closed _ hmV0)
    rcases Finset.mem_filter.mp hx with ⟨_, hgt, hlt⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- Show (e0 j).1.1 < (m.1.1 x).1
      by_contra hle
      have hmx_lt : m.1.1 x < (e0 j).1 := lt_of_le_of_ne (le_of_not_gt hle) (fun h => hmx_notV0 (h ▸ (e0 j).2))
      have hmx_lt_x : m.1.1 x < x := lt_trans hmx_lt hgt
      have hmx_left : m.1.1 x < m.1.1 (m.1.1 x) := by rw [pm_invol]; exact hmx_lt_x
      let w : LeftEndpoint m.1 := ⟨m.1.1 x, hmx_left⟩
      have hw_notC0 : w ∉ C0 := fun hw => hmx_notV0 ((hV0_mem _).mpr ⟨w, hw, Or.inl rfl⟩)
      exact hno_straddle w hw_notC0 (e0 j).1 (e0 j).2 ⟨hmx_lt, by dsimp only [w]; rw [pm_invol]; exact hgt⟩
    · -- Show (m.1.1 x).1 < nextPos j
      by_cases hlast : j.1 + 1 < 2 * k
      · simp only [nextPos, dif_pos hlast] at hlt ⊢
        by_contra hge
        have hv_lt : (e0 ⟨j.1 + 1, hlast⟩).1 < m.1.1 x :=
          lt_of_le_of_ne (le_of_not_gt hge) (fun h => hmx_notV0 (h ▸ (e0 ⟨j.1 + 1, hlast⟩).2))
        have hx_lt_mx : x < m.1.1 x := lt_trans hlt hv_lt
        let w : LeftEndpoint m.1 := ⟨x, hx_lt_mx⟩
        have hw_notC0 : w ∉ C0 := fun hw => hx_notV0 ((hV0_mem _).mpr ⟨w, hw, Or.inl rfl⟩)
        exact hno_straddle w hw_notC0 (e0 ⟨j.1 + 1, hlast⟩).1 (e0 ⟨j.1 + 1, hlast⟩).2 ⟨hlt, hv_lt⟩
      · simp only [nextPos, dif_neg hlast]; exact (m.1.1 x).2
  -- Gap sizes are even: gapSet j has cardinality nextPos j - ((e0 j).1.1 + 1) = 2 * d j
  have hgap_card_eq : ∀ j : Fin (2 * k), (gapSet j).card = nextPos j - ((e0 j).1.1 + 1) := by
    intro j
    have hle : (e0 j).1.1 + 1 ≤ nextPos j := by
      dsimp only [nextPos]; split_ifs with h
      · exact he0_mono (show j < ⟨j.1 + 1, h⟩ from Nat.lt_succ_self j.1)
      · exact (e0 j).1.2
    have hbij : (gapSet j).card = (Finset.Ico ((e0 j).1.1 + 1) (nextPos j)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; exact Fin.ext h
      · intro y hy; rw [Finset.mem_Ico] at hy
        have hylt : y < 2 * n := by
          dsimp only [nextPos] at hy; split_ifs at hy with h
          · exact lt_trans hy.2 (e0 ⟨j.1 + 1, h⟩).1.2
          · exact hy.2
        exact ⟨⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hgap_even : ∀ j : Fin (2 * k), ∃ d : ℕ, nextPos j - ((e0 j).1.1 + 1) = 2 * d := fun j => by
    rw [← hgap_card_eq j]
    exact card_even_of_fpf_invol (gapSet j) m.1.1 (hgap_closed j) (fun x _ => pm_invol m.1 x) (fun x _ => pm_ne m.1 x)
  let dfn : Fin (2 * k) → ℕ := fun j => Classical.choose (hgap_even j)
  have hdf_spec : ∀ j : Fin (2 * k), nextPos j = (e0 j).1.1 + 1 + 2 * dfn j := by
    intro j
    have hspec : nextPos j - ((e0 j).1.1 + 1) = 2 * dfn j := Classical.choose_spec (hgap_even j)
    have hle : (e0 j).1.1 + 1 ≤ nextPos j := by
      dsimp only [nextPos]; split_ifs with h
      · exact he0_mono (show j < ⟨j.1 + 1, h⟩ from Nat.lt_succ_self j.1)
      · exact (e0 j).1.2
    omega
  -- Show (e0 j).1.1 = j.1 + ∑ i < j, 2 * dfn i by induction on j.1!
  have he0_eq_sum : ∀ j : Fin (2 * k),
      (e0 j).1.1 = j.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => i < j), 2 * dfn i := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have hempty : Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨0, hj⟩) = ∅ := by
        ext i; simp [Fin.lt_def]
      rw [hempty, Finset.sum_empty, he0_zero]; rfl
    | succ j ih =>
      have hprev := ih (by omega)
      have hstep := hdf_spec ⟨j, by omega⟩
      simp only [nextPos, dif_pos hj] at hstep
      have hfilt : Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j + 1, hj⟩) =
          insert ⟨j, by omega⟩ (Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j, by omega⟩)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
      have hnot : (⟨j, by omega⟩ : Fin (2 * k)) ∉
          Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨j, by omega⟩) := by simp [Fin.lt_def]
      rw [hfilt, Finset.sum_insert hnot]
      dsimp only at hprev ⊢
      omega
  have hd_sum : ∑ j : Fin (2 * k), dfn j = n - k := by
    have hlast := hdf_spec ⟨2 * k - 1, by omega⟩
    have hnot_lt : ¬ (2 * k - 1 + 1 < 2 * k) := by omega
    simp only [nextPos, dif_neg hnot_lt] at hlast
    rw [he0_eq_sum ⟨2 * k - 1, by omega⟩] at hlast
    have huniv : insert (⟨2 * k - 1, by omega⟩ : Fin (2 * k))
        (Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩)) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def, iff_true]; omega
    have hnot : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∉
        Finset.univ.filter (fun i : Fin (2 * k) => i < ⟨2 * k - 1, by omega⟩) := by simp [Fin.lt_def]
    have hins := Finset.sum_insert (f := fun i : Fin (2 * k) => 2 * dfn i) hnot
    rw [huniv, ← Finset.mul_sum] at hins
    dsimp only at hlast
    omega
  let d : Comps (2 * k) (n - k) := ⟨dfn, hd_sum⟩
  have hdf : ∀ j : Fin (2 * k), nextPos j = (e0 j).1.1 + 1 + 2 * d.1 j := hdf_spec
  have he0_eq_gp : ∀ j : Fin (2 * k), (e0 j).1.1 = gapPos d j := he0_eq_sum
  -- Build gap matchings g j : Matching3NC (d.1 j)
  let gfn : ∀ j : Fin (2 * k), Fin (2 * d.1 j) → Fin (2 * d.1 j) := fun j off =>
    let x : Fin (2 * n) := ⟨(e0 j).1.1 + 1 + off.1, by
      have := hdf j; have hnext : nextPos j ≤ 2 * n := by
        dsimp only [nextPos]; split_ifs with h
        · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
        · exact le_rfl
      omega⟩
    have hx_gap : x ∈ gapSet j := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only [x]; omega, ?_⟩
      dsimp only [x]; have := hdf j; omega
    have hmx_gap := hgap_closed j x hx_gap
    have hmx_b := (Finset.mem_filter.mp hmx_gap).2
    ⟨(m.1.1 x).1 - ((e0 j).1.1 + 1), by have := hdf j; omega⟩
  have hg_val : ∀ (j : Fin (2 * k)) (off : Fin (2 * d.1 j)),
      (e0 j).1.1 + 1 + (gfn j off).1 =
        (m.1.1 ⟨(e0 j).1.1 + 1 + off.1, by
          have := hdf j; have hnext : nextPos j ≤ 2 * n := by
            dsimp only [nextPos]; split_ifs with h
            · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
            · exact le_rfl
          omega⟩).1 := by
    intro j off
    dsimp only [gfn]
    have hx_gap : (⟨(e0 j).1.1 + 1 + off.1, by
        have := hdf j; have hnext : nextPos j ≤ 2 * n := by
          dsimp only [nextPos]; split_ifs with h
          · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
          · exact le_rfl
        omega⟩ : Fin (2 * n)) ∈ gapSet j := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, by have := hdf j; dsimp only; omega⟩
    have hmx_b := (Finset.mem_filter.mp (hgap_closed j _ hx_gap)).2
    omega
  let g : ∀ j : Fin (2 * k), Matching3NC (d.1 j) := fun j =>
    ⟨⟨gfn j, by
      constructor
      · intro off
        apply Fin.ext
        have h1 := hg_val j off
        have h2 := hg_val j (gfn j off)
        have hmk : (⟨(e0 j).1.1 + 1 + (gfn j off).1, by
            have := hdf j; have hnext : nextPos j ≤ 2 * n := by
              dsimp only [nextPos]; split_ifs with h
              · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
              · exact le_rfl
            omega⟩ : Fin (2 * n)) = m.1.1 ⟨(e0 j).1.1 + 1 + off.1, by
            have := hdf j; have hnext : nextPos j ≤ 2 * n := by
              dsimp only [nextPos]; split_ifs with h
              · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
              · exact le_rfl
            omega⟩ := Fin.ext h1
        rw [hmk, pm_invol] at h2
        dsimp only at h2; omega
      · intro off heq
        have h1 := hg_val j off
        rw [heq] at h1
        exact pm_ne m.1 _ (Fin.ext h1.symm)⟩,
     by
      rintro ⟨a, b, c, hab, hbc, hcm, hmab, hmbc⟩
      have hnext : nextPos j ≤ 2 * n := by
        dsimp only [nextPos]; split_ifs with h
        · exact le_of_lt (e0 ⟨j.1 + 1, h⟩).1.2
        · exact le_rfl
      have hsp := hdf j
      let fa : Fin (2 * n) := ⟨(e0 j).1.1 + 1 + a.1, by omega⟩
      let fb : Fin (2 * n) := ⟨(e0 j).1.1 + 1 + b.1, by omega⟩
      let fc : Fin (2 * n) := ⟨(e0 j).1.1 + 1 + c.1, by omega⟩
      have hma : (m.1.1 fa).1 = (e0 j).1.1 + 1 + (gfn j a).1 := (hg_val j a).symm
      have hmb : (m.1.1 fb).1 = (e0 j).1.1 + 1 + (gfn j b).1 := (hg_val j b).symm
      have hmc : (m.1.1 fc).1 = (e0 j).1.1 + 1 + (gfn j c).1 := (hg_val j c).symm
      apply m.2
      refine ⟨fa, fb, fc, ?_, ?_, ?_, ?_, ?_⟩
      · show fa.1 < fb.1; have : a.1 < b.1 := hab; dsimp only [fa, fb]; omega
      · show fb.1 < fc.1; have : b.1 < c.1 := hbc; dsimp only [fb, fc]; omega
      · show fc.1 < (m.1.1 fa).1; have : c.1 < (gfn j a).1 := hcm; rw [hma]; dsimp only [fc]; omega
      · show (m.1.1 fa).1 < (m.1.1 fb).1; have : (gfn j a).1 < (gfn j b).1 := hmab; rw [hma, hmb]; omega
      · show (m.1.1 fb).1 < (m.1.1 fc).1; have : (gfn j b).1 < (gfn j c).1 := hmbc; rw [hmb, hmc]; omega⟩
  -- Assemble reproduces m identically!
  let m0' : Matching3NC k := ⟨m0PM, hm0_3nc⟩
  refine ⟨⟨⟨k, hk_pos, hk_le⟩, ⟨⟨m0', hm0_conn⟩, ⟨d, g⟩⟩⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; funext x
  change assembleFn hk_pos hk_le m0' d g x = m.1.1 x
  set j := locateGap hk_pos hk_le d x
  have hs : gapPos d j ≤ x.1 ∧ x.1 < gapPos d j + 1 + 2 * d.1 j := locateGap_spec hk_pos hk_le d x
  by_cases hx : x.1 = gapPos d j
  · have hx' : x = ⟨gapPos d j, gapPos_lt hk_pos hk_le d j⟩ := Fin.ext hx
    rw [hx', assembleFn_core]
    apply Fin.ext
    dsimp only [m0']
    rw [← he0_eq_gp (m0PM.1 j), hm0_val j]
    have hx_e0 : (e0 j).1 = ⟨gapPos d j, gapPos_lt hk_pos hk_le d j⟩ := Fin.ext (he0_eq_gp j)
    rw [hx_e0]
  · let off : Fin (2 * d.1 j) := ⟨x.1 - (gapPos d j + 1), by omega⟩
    have hx' : x = ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk_pos hk_le d j; omega⟩ :=
      Fin.ext (by dsimp only [off]; omega)
    rw [hx', assembleFn_gap]
    apply Fin.ext
    dsimp only [g]
    have hval := hg_val j off
    have harg : (⟨(e0 j).1.1 + 1 + off.1, by
        have := he0_eq_gp j; have := gapPos_end_le hk_pos hk_le d j; omega⟩ : Fin (2 * n)) =
        ⟨gapPos d j + 1 + off.1, by have := gapPos_end_le hk_pos hk_le d j; omega⟩ :=
      Fin.ext (by dsimp only; rw [he0_eq_gp j])
    calc gapPos d j + 1 + (gfn j off).1
        = (e0 j).1.1 + 1 + (gfn j off).1 := by rw [he0_eq_gp j]
      _ = (m.1.1 ⟨(e0 j).1.1 + 1 + off.1, by
            have := he0_eq_gp j; have := gapPos_end_le hk_pos hk_le d j; omega⟩).1 := hval
      _ = (m.1.1 ⟨gapPos d j + 1 + off.1, by
            have := gapPos_end_le hk_pos hk_le d j; omega⟩).1 :=
          congr_arg (fun y => (m.1.1 y).1) harg

private lemma a005700_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (a005700 n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (a194091 k : ℤ) * PowerSeries.coeff (n - k) (seriesT ^ (2 * k)) := by
  classical
  have heqv := Equiv.ofBijective (assemble hn) ⟨assemble_injective hn, assemble_surjective hn⟩
  have hcard : Nat.card (Matching3NC n) =
      Nat.card (Σ k : {k : ℕ // 1 ≤ k ∧ k ≤ n},
        {m0 : Matching3NC k.1 // IsConnectedMatching m0.1} × GapTuple (2 * k.1) (n - k.1)) :=
    (Nat.card_congr heqv).symm
  rw [card_matching3NC_eq_a005700 n] at hcard
  have : Fintype {k : ℕ // 1 ≤ k ∧ k ≤ n} := by
    refine Fintype.ofEquiv (Finset.Icc 1 n)
      { toFun := fun ⟨k, hk⟩ => ⟨k, Finset.mem_Icc.mp hk⟩
        invFun := fun ⟨k, hk⟩ => ⟨k, Finset.mem_Icc.mpr hk⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : ∀ k : {k : ℕ // 1 ≤ k ∧ k ≤ n}, Fintype {m0 : Matching3NC k.1 // IsConnectedMatching m0.1} :=
    fun _ => Fintype.ofFinite _
  have : ∀ k : {k : ℕ // 1 ≤ k ∧ k ≤ n}, Fintype (GapTuple (2 * k.1) (n - k.1)) :=
    fun _ => Fintype.ofFinite _
  have hcard_int : (a005700 n : ℤ) =
      ∑ k : {k : ℕ // 1 ≤ k ∧ k ≤ n},
        ((Nat.card {m0 : Matching3NC k.1 // IsConnectedMatching m0.1} : ℤ) *
         (Nat.card (GapTuple (2 * k.1) (n - k.1)) : ℤ)) := by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [hcard_int]
  rw [← Finset.sum_attach (Finset.Icc 1 n)]
  refine Finset.sum_bij (fun k _ => ⟨k.1, Finset.mem_Icc.mpr k.2⟩)
    (fun k _ => Finset.mem_attach _ _)
    (fun k₁ _ k₂ _ h => Subtype.ext (congr_arg (fun x : Finset.Icc 1 n => x.1) h))
    (fun k _ => ⟨⟨k.1, Finset.mem_Icc.mp k.2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro k _
  have hcl1 := clause1 k.1 k.2.1
  rw [card_gapTuple_eq_coeff_pow, ← connectedMatchingCount, ← hcl1]

private theorem clause2 :
    PowerSeries.subst (PowerSeries.X * seriesT ^ 2) seriesA = seriesT - 1 := by
  let f : PowerSeries ℤ := PowerSeries.X * seriesT ^ 2
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    simp [f]
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  have hfpow : ∀ d : ℕ, f ^ d = PowerSeries.X ^ d * seriesT ^ (2 * d) := fun d => by
    simp only [f, mul_pow, ← pow_mul, mul_comm 2 d]
  have hfcoeff : ∀ n d : ℕ, PowerSeries.coeff n (f ^ d) =
      if d ≤ n then PowerSeries.coeff (n - d) (seriesT ^ (2 * d)) else 0 := fun n d => by
    rw [hfpow d, PowerSeries.coeff_X_pow_mul']
  apply PowerSeries.ext
  intro n
  have hsub := PowerSeries.coeff_subst hs seriesA (Finsupp.single () n)
  change PowerSeries.coeff n (PowerSeries.subst f seriesA) =
    ∑ᶠ d : ℕ, PowerSeries.coeff d seriesA * PowerSeries.coeff n (f ^ d) at hsub
  rw [hsub, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · by_cases hn0 : n = 0
    · subst hn0
      have ht0 : a005700 0 = 1 := by simp [a005700, catalan_zero, catalan_succ]
      simp [seriesA, a194091, seriesT, ht0]
    · have hn1 : 1 ≤ n := by omega
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hzero : PowerSeries.coeff 0 seriesA * PowerSeries.coeff n (f ^ 0) = 0 := by
        simp [seriesA, a194091]
      rw [hzero, zero_add]
      have hsum : ∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff k seriesA * PowerSeries.coeff n (f ^ k) =
          ∑ k ∈ Finset.Icc 1 n, (a194091 k : ℤ) * PowerSeries.coeff (n - k) (seriesT ^ (2 * k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [hfcoeff n k, if_pos hkn]
        simp [seriesA]
      rw [hsum, ← a005700_recurrence n hn1]
      simp [seriesT, PowerSeries.coeff_one, hn0]
  · intro d hd
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra hge
    have hgt : ¬ (d ≤ n) := by omega
    rw [hfcoeff n d, if_neg hgt, mul_zero] at hd
    exact hd rfl

/-! ### Section 5: Computing `a194091 11 .. a194091 18` via fast verified recurrence -/

-- Fast memoized Catalan sequence up to index 20
private def catListAux : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
      let L := catListAux n
      let nxt := (List.range (n + 1)).foldl (fun acc i => acc + L.getD i 0 * L.getD (n - i) 0) 0
      L ++ [nxt]

private lemma catListAux_length (n : ℕ) : (catListAux n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [catListAux, ih]

private lemma catListAux_prefix (n k : ℕ) (hk : k ≤ n) :
    (catListAux n).getD k 0 = (catListAux k).getD k 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · have hlt : k < (catListAux n).length := by rw [catListAux_length]; omega
      simp only [catListAux, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      exact ih (by omega)

private lemma list_foldl_add_eq_sum (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc i => acc + f i) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, Nat.add_assoc]

private lemma list_range_map_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private lemma catListAux_eq_catalan (n k : ℕ) (hk : k ≤ n) :
    (catListAux n).getD k 0 = catalan k := by
  rw [catListAux_prefix n k hk]
  clear hk n
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => simp [catListAux, catalan_zero]
  | succ k =>
    have hlen : (catListAux k).length = k + 1 := catListAux_length k
    have hlast : (catListAux (k + 1)).getD (k + 1) 0 =
        ((List.range (k + 1)).map (fun i => (catListAux k).getD i 0 * (catListAux k).getD (k - i) 0)).sum := by
      simp only [catListAux, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp [list_foldl_add_eq_sum]
    rw [hlast, list_range_map_sum, catalan_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [catListAux_prefix k i.1 (by omega), catListAux_prefix k (k - i.1) (by omega),
      ih i.1 (by omega), ih (k - i.1) (by omega)]

private def cat20 : List ℕ := catListAux 20

private def tVal (n : ℕ) : ℕ :=
  cat20.getD n 0 * cat20.getD (n + 2) 0 - cat20.getD (n + 1) 0 ^ 2

private lemma tVal_eq_a005700 (n : ℕ) (hn : n ≤ 18) : tVal n = a005700 n := by
  simp only [tVal, cat20, a005700,
    catListAux_eq_catalan 20 n (by omega),
    catListAux_eq_catalan 20 (n + 2) (by omega),
    catListAux_eq_catalan 20 (n + 1) (by omega)]

-- Truncated power-series multiplication of Lists of length 19 (degrees 0..18)
private def tList19 : List ℕ := (List.range 19).map tVal

private def polyMul19 (p q : List ℕ) : List ℕ :=
  (List.range 19).map fun m =>
    (List.range (m + 1)).foldl (fun acc i => acc + p.getD i 0 * q.getD (m - i) 0) 0

private def tPow19 : ℕ → List ℕ
  | 0 => 1 :: List.replicate 18 0
  | M + 1 => polyMul19 (tPow19 M) tList19

private lemma tPow19_eq_coeff (M m : ℕ) (hm : m ≤ 18) :
    ((tPow19 M).getD m 0 : ℤ) = PowerSeries.coeff m (seriesT ^ M) := by
  induction M generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases m with
    | zero => simp [tPow19]
    | succ m =>
      simp only [tPow19, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      have hlt : m < 18 := by omega
      simp [hlt]
  | succ M ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hget : (tPow19 (M + 1)).getD m 0 =
        ∑ i ∈ Finset.range (m + 1), (tPow19 M).getD i 0 * tList19.getD (m - i) 0 := by
      simp only [tPow19, polyMul19, List.getD_eq_getElem?_getD]
      have hlt : m < 19 := by omega
      rw [List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some, list_foldl_add_eq_sum, zero_add, list_range_map_sum]
      exact Fin.sum_univ_eq_sum_range (fun x => (tPow19 M)[x]?.getD 0 * tList19[m - x]?.getD 0) (m + 1)
    rw [hget, Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (seriesT ^ M) * PowerSeries.coeff j seriesT) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htget : tList19.getD (m - i) 0 = a005700 (m - i) := by
      simp only [tList19, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      exact tVal_eq_a005700 (m - i) (by omega)
    rw [Nat.cast_mul, ih i (by omega), htget]
    simp [seriesT]

-- Fast memoized sequence for a194091 0..18
private def aListAux : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
      let L := aListAux n
      let s := (List.range n).foldl
        (fun acc i => acc + L.getD (i + 1) 0 * ((tPow19 (2 * (i + 1))).getD (n - i) 0 : ℤ)) 0
      L ++ [(tVal (n + 1) : ℤ) - s]

private lemma aListAux_length (n : ℕ) : (aListAux n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [aListAux, ih]

private lemma aListAux_prefix (n k : ℕ) (hk : k ≤ n) :
    (aListAux n).getD k 0 = (aListAux k).getD k 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · have hlt : k < (aListAux n).length := by rw [aListAux_length]; omega
      simp only [aListAux, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      exact ih (by omega)

private lemma list_foldl_add_int_eq_sum (L : List ℕ) (f : ℕ → ℤ) (init : ℤ) :
    L.foldl (fun acc i => acc + f i) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, add_assoc]

private lemma list_range_map_sum_int (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private lemma aListAux_eq_a194091 (n : ℕ) (hn : n ≤ 18) :
    (aListAux 18).getD n 0 = (a194091 n : ℤ) := by
  rw [aListAux_prefix 18 n hn]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simp [aListAux, a194091]
  | succ n =>
    have hlen : (aListAux n).length = n + 1 := aListAux_length n
    have hlast : (aListAux (n + 1)).getD (n + 1) 0 =
        (tVal (n + 1) : ℤ) -
          ∑ i : Fin n, (aListAux n).getD (i.1 + 1) 0 * ((tPow19 (2 * (i.1 + 1))).getD (n - i.1) 0 : ℤ) := by
      simp only [aListAux, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp [list_foldl_add_int_eq_sum, list_range_map_sum_int]
    have hrec := a005700_recurrence (n + 1) (by omega)
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hrec
    have hc0 : PowerSeries.coeff 0 (seriesT ^ (2 * (n + 1))) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
      have ht0 : PowerSeries.constantCoeff seriesT = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [seriesT, a005700, catalan_zero, catalan_succ]
      rw [ht0, one_pow]
    rw [Nat.sub_self, hc0, mul_one] at hrec
    have hsum_eq :
        ∑ i : Fin n, (aListAux n).getD (i.1 + 1) 0 * ((tPow19 (2 * (i.1 + 1))).getD (n - i.1) 0 : ℤ) =
        ∑ k ∈ Finset.Icc 1 n, (a194091 k : ℤ) * PowerSeries.coeff (n + 1 - k) (seriesT ^ (2 * k)) := by
      refine Finset.sum_bij (fun i _ => i.1 + 1)
        (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
          by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩) ?_
      intro i _
      rw [aListAux_prefix n (i.1 + 1) (by omega), ih (i.1 + 1) (by omega) (by omega),
        tPow19_eq_coeff (2 * (i.1 + 1)) (n - i.1) (by omega)]
      have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
      rw [hsub]
    rw [hlast, tVal_eq_a005700 (n + 1) hn, hsum_eq]
    omega

private lemma a194091_val (n v : ℕ) (hn : n ≤ 18) (hv : (aListAux 18).getD n 0 = (v : ℤ)) :
    a194091 n = v := by
  have h := aListAux_eq_a194091 n hn
  rw [hv] at h
  exact Int.ofNat.inj h.symm

end OMA.P_oeis_a194091

theorem OMA.solution : type_of% @OMA.S_oeis_a194091.main := by
  refine ⟨OMA.P_oeis_a194091.clause1, OMA.P_oeis_a194091.clause2,
    OMA.P_oeis_a194091.a194091_val 11 23031395 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 12 218862682 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 13 2134993642 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 14 21301755122 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 15 216752986922 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 16 2243977451994 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 17 23590001630055 (by omega) (by decide),
    OMA.P_oeis_a194091.a194091_val 18 251411579942151 (by omega) (by decide)⟩
