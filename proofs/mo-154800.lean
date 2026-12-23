import OMAStatements.S_mo_154800
import Mathlib

open OMA.S_mo_154800

theorem S154800_fwd (H : Type*) [Order.Frame H] (hT : TrivialScales H)
    (u v : ℚ → H) (hu : IsCut u) (hv : IsCut v)
    (hne : (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤) :
    ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤) := by
  have two : ∀ w : ℚ → H, IsCut w → ∀ q, w q = ⊤ ∨ w q = ⊥ := by
    intro w hw q
    by_cases h : w q = ⊤
    · exact Or.inl h
    · right
      rw [hw.rounded q, iSup_eq_bot]
      intro r
      rcases hT w hw.located q r.1 r.2 with h1 | h1
      · exact absurd h1 h
      · exact h1
  by_contra hno
  apply hne
  rw [iInf_eq_top]
  intro q
  have h12 : u q = ⊤ → v q = ⊤ := fun h => by_contra fun h' => hno ⟨q, Or.inl ⟨h, h'⟩⟩
  have h21 : v q = ⊤ → u q = ⊤ := fun h => by_contra fun h' => hno ⟨q, Or.inr ⟨h, h'⟩⟩
  have huv : u q = v q := by
    rcases two u hu q with h1 | h1
    · rw [h1, h12 h1]
    · rcases two v hv q with h2 | h2
      · rw [h2, h21 h2]
      · rw [h1, h2]
  rw [huv]
  simp

theorem S154800_bwd (H : Type*) [Order.Frame H]
    (hR : ∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤)) : TrivialScales H := by
  intro a ha p0 q0 hpq
  by_contra hcon
  have hp0 : a p0 ≠ ⊤ := fun h => hcon (Or.inl h)
  have hq0 : a q0 ≠ ⊥ := fun h => hcon (Or.inr h)
  have hbt : (⊥ : H) ≠ ⊤ := fun h => hq0 (eq_bot_iff.mpr (by rw [h]; exact le_top))
  have hmono : ∀ p q : ℚ, p < q → a q ≤ a p := by
    intro p q h
    have h1 := ha p q h
    calc a q = a q ⊓ (a p ⊔ (a q ⇨ ⊥)) := by rw [h1, inf_top_eq]
      _ = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := inf_sup_left _ _ _
      _ ≤ a p := sup_le inf_le_right (by rw [inf_himp]; exact inf_le_right.trans bot_le)
  obtain ⟨b, hb⟩ : ∃ b : ℚ → H, ∀ q, b q = if q < p0 then ⊤ else if q0 < q then ⊥ else a q :=
    ⟨_, fun _ => rfl⟩
  have hbtop : ∀ q, q < p0 → b q = ⊤ := fun q h => by rw [hb, if_pos h]
  have hbbot : ∀ q, q0 < q → b q = ⊥ := fun q h => by
    rw [hb, if_neg (not_lt.mpr (hpq.le.trans h.le)), if_pos h]
  have hba : ∀ q, p0 ≤ q → q ≤ q0 → b q = a q := fun q h h' => by
    rw [hb, if_neg (not_lt.mpr h), if_neg (not_lt.mpr h')]
  have hbmono : ∀ p q : ℚ, p < q → b q ≤ b p := by
    intro p q h
    by_cases h1 : p < p0
    · rw [hbtop p h1]; exact le_top
    · by_cases h2 : q0 < q
      · rw [hbbot q h2]; exact bot_le
      · rw [hba p (not_lt.mp h1) (h.le.trans (not_lt.mp h2)),
          hba q ((not_lt.mp h1).trans h.le) (not_lt.mp h2)]
        exact hmono p q h
  have hbloc : ∀ p q : ℚ, p < q → b p ⊔ (b q ⇨ ⊥) = ⊤ := by
    intro p q h
    by_cases h1 : p < p0
    · rw [hbtop p h1]; simp
    · by_cases h2 : q0 < q
      · rw [hbbot q h2]; simp
      · rw [hba p (not_lt.mp h1) (h.le.trans (not_lt.mp h2)),
          hba q ((not_lt.mp h1).trans h.le) (not_lt.mp h2)]
        exact ha p q h
  obtain ⟨u, hu⟩ : ∃ u : ℚ → H, ∀ q, u q = ⨆ r : {r : ℚ // q < r}, b r.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℚ → H, ∀ q, v q = if q < p0 then ⊤ else ⊥ := ⟨_, fun _ => rfl⟩
  have hble : ∀ q r : ℚ, q < r → b r ≤ u q := by
    intro q r h
    rw [hu]
    exact le_iSup (fun r : {r : ℚ // q < r} => b r.1) ⟨r, h⟩
  have hule : ∀ q, u q ≤ b q := by
    intro q
    rw [hu]
    exact iSup_le fun r => hbmono q r.1 r.2
  have hutop : ∀ q, q < p0 → u q = ⊤ := by
    intro q h
    apply top_le_iff.mp
    have h1 : q < (q + p0) / 2 := by linarith
    have h2 : (q + p0) / 2 < p0 := by linarith
    rw [← hbtop _ h2]
    exact hble q _ h1
  have hcu : IsCut u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply top_le_iff.mp
      rw [← hutop (p0 - 1) (by linarith)]
      exact le_iSup u (p0 - 1)
    · apply top_le_iff.mp
      have h1 : u q0 = ⊥ := by
        rw [hu, iSup_eq_bot]
        intro r
        exact hbbot r.1 r.2
      have h2 : (u q0 ⇨ ⊥) = ⊤ := by rw [h1]; simp
      rw [← h2]
      exact le_iSup (fun q => u q ⇨ ⊥) q0
    · intro q
      apply le_antisymm
      · rw [hu q]
        apply iSup_le
        intro r
        have h1 : q < (q + r.1) / 2 := by linarith [r.2]
        have h2 : (q + r.1) / 2 < r.1 := by linarith [r.2]
        exact (hble _ r.1 h2).trans
          (le_iSup (fun r : {r : ℚ // q < r} => u r.1) ⟨(q + r.1) / 2, h1⟩)
      · apply iSup_le
        intro r
        rw [hu r.1]
        apply iSup_le
        intro s
        exact hble q s.1 (r.2.trans s.2)
    · intro p q h
      apply top_le_iff.mp
      have h1 : p < (p + q) / 2 := by linarith
      have h2 : (p + q) / 2 < q := by linarith
      rw [← hbloc _ q h2]
      exact sup_le_sup (hble p _ h1) (himp_le_himp_right (hule q))
  have hcv : IsCut v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply top_le_iff.mp
      have h1 : v (p0 - 1) = ⊤ := by rw [hv, if_pos (by linarith)]
      rw [← h1]
      exact le_iSup v (p0 - 1)
    · apply top_le_iff.mp
      have h1 : v p0 = ⊥ := by rw [hv, if_neg (lt_irrefl _)]
      have h2 : (v p0 ⇨ ⊥) = ⊤ := by rw [h1]; simp
      rw [← h2]
      exact le_iSup (fun q => v q ⇨ ⊥) p0
    · intro q
      by_cases h : q < p0
      · rw [hv q, if_pos h]
        symm
        apply top_le_iff.mp
        have h1 : q < (q + p0) / 2 := by linarith
        have h2 : (q + p0) / 2 < p0 := by linarith
        have h3 : v ((q + p0) / 2) = ⊤ := by rw [hv, if_pos h2]
        rw [← h3]
        exact le_iSup (fun r : {r : ℚ // q < r} => v r.1) ⟨(q + p0) / 2, h1⟩
      · rw [hv q, if_neg h]
        symm
        rw [iSup_eq_bot]
        intro r
        rw [hv, if_neg (not_lt.mpr ((not_lt.mp h).trans r.2.le))]
    · intro p q h
      by_cases h1 : p < p0
      · rw [hv p, if_pos h1]; simp
      · rw [hv q, if_neg (not_lt.mpr ((not_lt.mp h1).trans h.le))]; simp
  have hne : (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ := by
    intro h
    have h1 := iInf_eq_top.mp h p0
    have h2 : u p0 ⇨ v p0 = ⊤ := (inf_eq_top_iff.mp h1).1
    have h3 : u p0 ≤ v p0 := himp_eq_top_iff.mp h2
    rw [hv p0, if_neg (lt_irrefl _)] at h3
    have h4 : a q0 ≤ u p0 := by
      rw [← hba q0 hpq.le le_rfl]
      exact hble p0 q0 hpq
    exact hq0 (le_bot_iff.mp (h4.trans h3))
  obtain ⟨q, hq | hq⟩ := hR u v hcu hcv hne
  · have h1 : p0 ≤ q := by
      by_contra h
      exact hq.2 (by rw [hv, if_pos (not_le.mp h)])
    have h2 : u q ≤ a p0 := by
      refine (hule q).trans ?_
      by_cases h3 : q0 < q
      · rw [hbbot q h3]; exact bot_le
      · rw [hba q h1 (not_lt.mp h3)]
        rcases h1.eq_or_lt with h4 | h4
        · rw [h4]
        · exact hmono p0 q h4
    rw [hq.1] at h2
    exact hp0 (top_le_iff.mp h2)
  · have h1 : q < p0 := by
      by_contra h
      have h2 := hq.1
      rw [hv, if_neg h] at h2
      exact hbt h2
    exact hq.2 (hutop q h1)

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  intro H _
  exact ⟨fun hT u v hu hv hne => S154800_fwd H hT u v hu hv hne, fun hR => S154800_bwd H hR⟩
