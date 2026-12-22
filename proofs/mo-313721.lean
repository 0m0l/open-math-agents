import OMAStatements.S_mo_313721
import Mathlib
theorem hq2aux_313721_A {V : Type*} (paths : List (List V)) (h : ∀ p ∈ paths, p ≠ []) :
    OMA.S_mo_313721.edgeCount paths + paths.length = paths.flatten.length := by
  induction paths with
  | nil => simp [OMA.S_mo_313721.edgeCount]
  | cons p ps ih =>
    have hp : 0 < p.length := List.length_pos_of_ne_nil (h p (by simp))
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [OMA.S_mo_313721.edgeCount, List.map_cons, List.sum_cons, List.length_cons,
      List.flatten_cons, List.length_append] at ih' ⊢
    omega

theorem hq2aux_313721_B {V : Type*} [Fintype V] [DecidableEq V] (l : List V) (hnd : l.Nodup)
    (hall : ∀ v : V, v ∈ l) : l.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hnd]
  have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))
  rw [this, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  classical
  have key : ∀ paths, OMA.S_mo_313721.IsSpanningPathCollection G paths →
      OMA.S_mo_313721.edgeCount paths + paths.length = Fintype.card V ∧ 1 ≤ paths.length := by
    intro paths ⟨h1, h2, h3⟩
    have hA := hq2aux_313721_A paths (fun p hp => (h1 p hp).1)
    have hB := hq2aux_313721_B paths.flatten h2 h3
    refine ⟨hA.trans hB, ?_⟩
    rcases paths with _ | ⟨q, qs⟩
    · exact absurd (h3 (Classical.arbitrary V)) (by simp)
    · simp
  refine ⟨fun paths hp => ?_, ⟨?_, ?_⟩⟩
  · have := key paths hp
    omega
  · rintro ⟨paths, hp, he⟩
    have hk := key paths hp
    have hl : paths.length = 1 := by
      have hc : 0 < Fintype.card V := Fintype.card_pos
      omega
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨p, (h1 p (by simp)).2, ?_, ?_⟩
    · simpa using h2
    · intro v; simpa using h3 v
  · rintro ⟨p, hc, hnd, hall⟩
    have hne : p ≠ [] := by
      intro h; have := hall (Classical.arbitrary V); simp [h] at this
    refine ⟨[p], ⟨fun q hq => ?_, by simpa using hnd, fun v => by simpa using hall v⟩, ?_⟩
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨hne, hc⟩
    · have hB := hq2aux_313721_B p hnd hall
      simp [OMA.S_mo_313721.edgeCount, hB]
