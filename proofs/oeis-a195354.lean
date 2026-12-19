import OMAStatements.S_oeis_a195354
import Mathlib

theorem Ysearch_some (n : ℕ) : ∀ k q, OMA.S_oeis_a195354.search n k = some q →
    q ≤ k ∧ OMA.S_oeis_a195354.Valid n q ∧ ∀ s, s ≤ k → OMA.S_oeis_a195354.Valid n s → s ≤ q := by
  intro k
  induction k with
  | zero =>
    intro q h
    simp only [OMA.S_oeis_a195354.search] at h
    split_ifs at h with hv
    cases h
    exact ⟨le_rfl, hv, fun s hs _ => hs⟩
  | succ k ih =>
    intro q h
    simp only [OMA.S_oeis_a195354.search] at h
    split_ifs at h with hv
    · cases h
      exact ⟨le_rfl, hv, fun s hs _ => hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih q h
      refine ⟨by omega, h2, fun s hs hvs => ?_⟩
      rcases Nat.lt_or_ge s (k + 1) with hlt | hge
      · exact h3 s (by omega) hvs
      · have : s = k + 1 := by omega
        subst this; exact absurd hvs hv

theorem Ysearch_none (n : ℕ) : ∀ k, OMA.S_oeis_a195354.search n k = none →
    ∀ s, s ≤ k → ¬ OMA.S_oeis_a195354.Valid n s := by
  intro k
  induction k with
  | zero =>
    intro h s hs
    simp only [OMA.S_oeis_a195354.search] at h
    split_ifs at h with hv
    have : s = 0 := by omega
    subst this; exact hv
  | succ k ih =>
    intro h s hs
    simp only [OMA.S_oeis_a195354.search] at h
    split_ifs at h with hv
    rcases Nat.lt_or_ge s (k + 1) with hlt | hge
    · exact ih h s (by omega)
    · have : s = k + 1 := by omega
      subst this; exact hv

theorem Yvalid_of (n r s : ℕ) (hr : Nat.Prime r) (hs : Nat.Prime s) (h : n = 2 * r + s) :
    OMA.S_oeis_a195354.Valid n s := by
  have e : (n - s) / 2 = r := by omega
  refine ⟨hs, ?_, ?_⟩
  · rw [e]; exact hr
  · rw [e]; exact h

theorem Ysel (n p : ℕ) : OMA.S_oeis_a195354.selected n = some p ↔ OMA.S_oeis_a195354.Best n p := by
  unfold OMA.S_oeis_a195354.selected
  constructor
  · intro h
    split_ifs at h with hc
    obtain ⟨q, hq, hqp⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hqn, hv, hmax⟩ := Ysearch_some n n q hq
    obtain ⟨hq1, hq2, hq3⟩ := hv
    refine ⟨hc.1, hc.2, hqp ▸ hq2, q, hq1, by rw [← hqp]; exact hq3, fun r s hr hs hn => ?_⟩
    exact hmax s (by omega) (Yvalid_of n r s hr hs hn)
  · rintro ⟨h5, hodd, hp, q, hq, hn, hmax⟩
    rw [if_pos ⟨h5, hodd⟩]
    have hvq : OMA.S_oeis_a195354.Valid n q := Yvalid_of n p q hp hq hn
    cases hs : OMA.S_oeis_a195354.search n n with
    | none => exact absurd hvq (Ysearch_none n n hs q (by omega))
    | some q' =>
      obtain ⟨hq'n, hv', hmax'⟩ := Ysearch_some n n q' hs
      have h1 : q ≤ q' := hmax' q (by omega) hvq
      have h2 : q' ≤ q := hmax ((n - q') / 2) q' hv'.2.1 hv'.1 hv'.2.2
      have : q' = q := le_antisymm h2 h1
      subst this
      simp only [Option.map_some, Option.some.injEq]
      omega

theorem Ybest_uniq (n p p' : ℕ) (h : OMA.S_oeis_a195354.Best n p) (h' : OMA.S_oeis_a195354.Best n p') :
    p = p' := by
  rw [← Ysel] at h h'
  rw [h] at h'
  exact Option.some.inj h'

theorem Yrun_inv (N : ℕ) :
    (∀ m r, m ≤ N → OMA.S_oeis_a195354.Best m r → r ≤ (OMA.S_oeis_a195354.run N).1) ∧
    ((OMA.S_oeis_a195354.run N).1 = 0 ∨
      ∃ m, m ≤ N ∧ OMA.S_oeis_a195354.Best m (OMA.S_oeis_a195354.run N).1) ∧
    ∀ n p, (n, p) ∈ (OMA.S_oeis_a195354.run N).2 ↔
      n ≤ N ∧ OMA.S_oeis_a195354.Best n p ∧
        ∀ m r, m < n → OMA.S_oeis_a195354.Best m r → r < p := by
  induction N with
  | zero =>
    refine ⟨fun m r hm hb => ?_, Or.inl rfl, fun n p => ?_⟩
    · have : m = 0 := by omega
      subst this; exact absurd hb.1 (by norm_num)
    · simp only [OMA.S_oeis_a195354.run, List.not_mem_nil, false_iff]
      rintro ⟨hn, hb, _⟩
      have : n = 0 := by omega
      subst this; exact absurd hb.1 (by norm_num)
  | succ k ih =>
    simp only [OMA.S_oeis_a195354.run]
    generalize OMA.S_oeis_a195354.run k = st at ih ⊢
    obtain ⟨b, out⟩ := st
    obtain ⟨ia, ib, ic⟩ := ih
    simp only at ia ib ic ⊢
    cases hs : OMA.S_oeis_a195354.selected (k + 1) with
    | none =>
      have hnb : ∀ r, ¬ OMA.S_oeis_a195354.Best (k + 1) r := fun r hr => by
        rw [← Ysel, hs] at hr; cases hr
      simp only
      refine ⟨fun m r hm hb => ?_, ?_, fun n p => ?_⟩
      · rcases Nat.lt_or_ge m (k + 1) with hlt | hge
        · exact ia m r (by omega) hb
        · have : m = k + 1 := by omega
          subst this; exact absurd hb (hnb r)
      · rcases ib with h0 | ⟨m, hm, hb⟩
        · exact Or.inl h0
        · exact Or.inr ⟨m, by omega, hb⟩
      · rw [ic]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_or_ge n (k + 1) with hlt | hge
          · exact ⟨by omega, h2, h3⟩
          · have : n = k + 1 := by omega
            subst this; exact absurd h2 (hnb p)
    | some p0 =>
      have hb0 : OMA.S_oeis_a195354.Best (k + 1) p0 := (Ysel _ _).1 hs
      simp only
      by_cases hlt : b < p0
      · rw [if_pos hlt]
        simp only
        refine ⟨fun m r hm hb => ?_, Or.inr ⟨k + 1, le_rfl, hb0⟩, fun n p => ?_⟩
        · rcases Nat.lt_or_ge m (k + 1) with hl | hge
          · exact (ia m r (by omega) hb).trans hlt.le
          · have : m = k + 1 := by omega
            subst this; exact (Ybest_uniq _ _ _ hb hb0).le
        · rw [List.mem_append, ic, List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩)
            · exact ⟨by omega, h2, h3⟩
            · exact ⟨le_rfl, hb0, fun m r hm hb => lt_of_le_of_lt (ia m r (by omega) hb) hlt⟩
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_or_ge n (k + 1) with hl | hge
            · exact Or.inl ⟨by omega, h2, h3⟩
            · have : n = k + 1 := by omega
              subst this
              exact Or.inr ⟨rfl, Ybest_uniq _ _ _ h2 hb0⟩
      · rw [if_neg hlt]
        refine ⟨fun m r hm hb => ?_, ?_, fun n p => ?_⟩
        · rcases Nat.lt_or_ge m (k + 1) with hl | hge
          · exact ia m r (by omega) hb
          · have : m = k + 1 := by omega
            subst this; rw [Ybest_uniq _ _ _ hb hb0]; omega
        · rcases ib with h0 | ⟨m, hm, hb⟩
          · exact Or.inl h0
          · exact Or.inr ⟨m, by omega, hb⟩
        · rw [ic]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_or_ge n (k + 1) with hl | hge
            · exact ⟨by omega, h2, h3⟩
            · have : n = k + 1 := by omega
              subst this
              have hp : p = p0 := Ybest_uniq _ _ _ h2 hb0
              subst hp
              exfalso
              rcases ib with h0 | ⟨m, hm, hb⟩
              · have := hb0.2.2.1.pos; omega
              · have := h3 m b (by omega) hb; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a195354.main :=
  ⟨Ysel, fun N n p => (Yrun_inv N).2.2 n p⟩
