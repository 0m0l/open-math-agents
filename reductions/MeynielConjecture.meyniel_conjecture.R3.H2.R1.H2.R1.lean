import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Stationary cops guarding the complement of an induced subgraph can be added
to any winning team on the induced subgraph. If the robber leaves it, a
stationary cop can capture on the next move. This is the guarded-core idea in
@RSMT98's December 2 note on Meyniel's conjecture, applied here to the actual
finite-horizon capture predicate and to induced trees.
-/

open SimpleGraph MeynielConjecture

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1

variable {V : Type} {G : SimpleGraph V} {k d : ℕ}

private theorem catches_next (t : ℕ) (c : Fin k → V) {r : V}
    (h : ∃ i, Step G (c i) r) : CopsCatchWithin G k (t + 1) c r := by
  obtain ⟨i, hi⟩ := h
  let c' (j : Fin k) := if j = i then r else c j
  refine Or.inr ⟨c', ?_, Or.inl ⟨i, by simp [c']⟩⟩
  intro j
  by_cases hj : j = i
  · subst j
    simpa [c'] using hi
  · exact Or.inl (by simp [c', hj])

private def positions {S : Set V} (c : Fin k → S) (g : Fin d → V) : Fin (k + d) → V :=
  fun i => Sum.elim (fun j => (c j).val) g (finSumFinEquiv.symm i)

private theorem guard_lift_rounds {S : Set V} (g : Fin d → V)
    (hguard : ∀ v, v ∉ S → ∃ j, Step G (g j) v) :
    ∀ (t : ℕ) (c : Fin k → S) (r : S), CopsCatchWithin (G.induce S) k t c r →
      CopsCatchWithin G (k + d) (t + 1) (positions c g) r.val := by
  classical
  intro t
  induction t with
  | zero =>
    intro c r h
    obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨finSumFinEquiv (.inl i), by simp [positions, hi]⟩
  | succ t ih =>
    intro c r h
    rcases h with ⟨i, hi⟩ | ⟨c', hm, hr⟩
    · exact Or.inl ⟨finSumFinEquiv (.inl i), by simp [positions, hi]⟩
    · refine Or.inr ⟨positions c' g, ?_, ?_⟩
      · intro i
        cases hi : (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k + d)).symm i with
        | inl j =>
          have hMove : Step G (c j).val (c' j).val :=
            (hm j).elim (fun h => Or.inl (congrArg Subtype.val h)) Or.inr
          simpa [positions, hi] using hMove
        | inr j => exact Or.inl (by simp [positions, hi])
      · rcases hr with ⟨i, hi⟩ | hs
        · exact Or.inl ⟨finSumFinEquiv (.inl i), by simp [positions, hi]⟩
        · refine Or.inr (fun w hw => ?_)
          by_cases hS : w ∈ S
          · let w' : S := ⟨w, hS⟩
            have hStep : Step (G.induce S) r w' :=
              hw.elim (fun e => Or.inl (Subtype.ext e)) Or.inr
            exact ih c' w' (hs w' hStep)
          · obtain ⟨j, hj⟩ := hguard w hS
            exact catches_next t _ ⟨finSumFinEquiv (.inr j), by simpa [positions] using hj⟩

/-- A guard team can keep the robber within the arena of a winning strategy. -/
theorem copsWin_guarded {S : Set V} (g : Fin d → V)
    (hguard : ∀ v, v ∉ S → ∃ j, Step G (g j) v) (h : CopsWin (G.induce S) k) :
    CopsWin G (k + d) := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨positions c g, fun r => ?_⟩
  by_cases hS : r ∈ S
  · obtain ⟨t, ht⟩ := hc ⟨r, hS⟩
    exact ⟨t + 1, guard_lift_rounds g hguard t c ⟨r, hS⟩ ht⟩
  · obtain ⟨j, hj⟩ := hguard r hS
    exact ⟨1, catches_next 0 _ ⟨finSumFinEquiv (.inr j), by simpa [positions] using hj⟩⟩

-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/55 (via LTS Wiki), @philipsaint.
-- Retain the winning-strategy part of the proof for trees.
private theorem tree_copsWin [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (ha : G.IsAcyclic) :
    CopsWin G 1 := by
  classical
  obtain ⟨c0⟩ := hc.nonempty
  have huniq : ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q := fun p q hp hq =>
    congrArg Subtype.val ((ha.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  have hwins : ∀ n c r (p : G.Walk c0 r) (hp : p.IsPath) (hm : c ∈ p.support),
      Fintype.card V ≤ n + (p.takeUntil c hm).length + 1 →
      CopsCatchWithin G 1 n (fun _ => c) r := by
    intro n
    induction n with
    | zero =>
      intro c r p hp hm hn
      have h1 : p.length + 1 ≤ Fintype.card V := by
        rw [← Walk.length_support]
        exact hp.support_nodup.length_le_card
      have h2 := congrArg Walk.length (p.take_spec hm)
      rw [Walk.length_append] at h2
      exact ⟨0, Walk.eq_of_length_eq_zero (by omega : (p.dropUntil c hm).length = 0)⟩
    | succ n ih =>
      intro c r p hp hm hn
      by_cases hcr : c = r
      · exact .inl ⟨0, hcr⟩
      cases hq : p.dropUntil c hm with
      | nil => exact absurd rfl hcr
      | @cons _ c' _ hadj q =>
        have hspec := p.take_spec hm
        rw [hq] at hspec
        have hc'm : c' ∈ p.support := by
          rw [← hspec, Walk.support_append]
          exact List.mem_append_right _ (by simp)
        have hdepth : (p.takeUntil c' hc'm).length = (p.takeUntil c hm).length + 1 := by
          have hsub : (p.takeUntil c hm).concat hadj = p.takeUntil c' hc'm :=
            huniq _ _ ((hp.takeUntil hm).concat (fun hc' => by
              have hnd := hp.support_nodup
              rw [← hspec, Walk.support_append] at hnd
              exact (List.nodup_append.mp hnd).2.2 c' hc' c' (by simp) rfl) hadj) (hp.takeUntil hc'm)
          rw [← hsub, Walk.length_concat]
        refine .inr ⟨fun _ => c', fun _ => .inr hadj, ?_⟩
        by_cases hc'r : c' = r
        · exact .inl ⟨0, hc'r⟩
        refine .inr fun r' hs => ?_
        rcases hs with rfl | hrr
        · exact ih c' r p hp hc'm (by omega)
        · by_cases hr' : r' ∈ p.support
          · have hdrop : p.dropUntil r' hr' = Walk.cons hrr.symm .nil :=
              huniq _ _ (hp.dropUntil hr') (Walk.IsPath.cons Walk.IsPath.nil (by simp [hrr.ne']))
            have hmem : c' ∈ (p.takeUntil r' hr').support := by
              have hs := congrArg Walk.support (p.take_spec hr')
              rw [Walk.support_append, hdrop] at hs
              rcases List.mem_append.mp (hs ▸ hc'm) with h1 | h1
              · exact h1
              · simp [hc'r] at h1
            have hteq := huniq _ _ ((hp.takeUntil hr').takeUntil hmem) (hp.takeUntil hc'm)
            exact ih c' r' _ (hp.takeUntil hr') hmem (by rw [hteq]; omega)
          · have hp' : (p.concat hrr).IsPath := hp.concat hr' hrr
            have hmem : c' ∈ (p.concat hrr).support := by
              rw [Walk.support_concat]
              exact List.mem_append_left _ hc'm
            have hteq := huniq _ _ (hp'.takeUntil hmem) (hp.takeUntil hc'm)
            exact ih c' r' _ hp' hmem (by rw [hteq]; omega)
  refine ⟨fun _ => c0, fun r => ?_⟩
  obtain ⟨w⟩ := hc c0 r
  exact ⟨Fintype.card V, hwins _ c0 r w.toPath.1 w.toPath.2 (Walk.start_mem_support _) (by omega)⟩

/-- The residual for triangle-free graphs. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      G.CliqueFree 3 → copNumber G ^ 2 ≤ C * n

/-- The residual for graphs with a triangle. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      ¬ G.CliqueFree 3 → copNumber G ^ 2 ≤ C * n

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1.H2 := by
  classical
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  have hC : 1 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  refine ⟨max C₁ C₂, hC, fun n G hc hn hf => ?_⟩
  have hN : n ≤ max C₁ C₂ * n := by simpa only [one_mul] using Nat.mul_le_mul_right n hC
  by_cases hd : ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v
  · obtain ⟨d, g, hsize, hg⟩ := hd
    have hWin : CopsWin G d := ⟨g, fun r => ⟨1, catches_next 0 g (hg r)⟩⟩
    have hCop : copNumber G ≤ d := Nat.sInf_le hWin
    exact (Nat.pow_le_pow_left hCop 2).trans (hsize.trans hN)
  · by_cases hs : ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v
    · obtain ⟨d, g, S, hsize, ht, hg⟩ := hs
      letI : Fintype ↥(S : Set (Fin n)) := Fintype.ofFinite _
      have hWin := copsWin_guarded g (S := (S : Set (Fin n))) hg
        (tree_copsWin _ ht.connected ht.isAcyclic)
      have hCop : copNumber G ≤ 1 + d := Nat.sInf_le hWin
      rw [Nat.add_comm] at hCop
      exact (Nat.pow_le_pow_left hCop 2).trans (hsize.trans hN)
    · by_cases ht : G.CliqueFree 3
      · exact (h₁ n G hc hn hf hd hs ht).trans (Nat.mul_le_mul_right n (le_max_left _ _))
      · exact (h₂ n G hc hn hf hd hs ht).trans (Nat.mul_le_mul_right n (le_max_right _ _))

end OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1
