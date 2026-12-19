import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4
import Mathlib

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

private theorem path_zero {V : Type} [Nonempty V] (G : Digraph V) :
    HasDirectedPathOfLength G 0 := by
  refine ⟨fun _ => Classical.arbitrary V, ?_, fun i => Fin.elim0 i⟩
  intro i j _
  exact Fin.ext (by omega)

private theorem path_prefix {V : Type} {G : Digraph V} {n m : ℕ}
    (hnm : n ≤ m) (hm : HasDirectedPathOfLength G m) :
    HasDirectedPathOfLength G n := by
  rcases hm with ⟨q, hq_inj, hq_adj⟩
  have hle : n + 1 ≤ m + 1 := Nat.add_le_add_right hnm 1
  refine ⟨fun i => q (Fin.castLE hle i), ?_, ?_⟩
  · intro i j hij
    exact Fin.castLE_injective hle (hq_inj hij)
  · intro i
    exact hq_adj (Fin.castLE hnm i)

private theorem extend_path {V : Type} {G : Digraph V} {m : ℕ}
    {q : Fin (m + 1) → V} (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin m, G.Adj (q i.castSucc) (q i.succ))
    {w : V} (hw_fresh : ∀ j : Fin (m + 1), q j ≠ w)
    (hw_arc : G.Adj (q (Fin.last m)) w) :
    HasDirectedPathOfLength G (m + 1) := by
  let q' : Fin (m + 2) → V := fun i =>
    if h : i.val ≤ m then q ⟨i.val, Nat.lt_succ_of_le h⟩ else w
  refine ⟨q', ?_, ?_⟩
  · intro i j hij
    dsimp only [q'] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (hq_inj hij))
    · exact (hw_fresh _ hij).elim
    · exact (hw_fresh _ hij.symm).elim
    · exact Fin.ext (by omega)
  · intro i
    have hcast : i.castSucc.val ≤ m := by
      have := i.isLt
      simp only [Fin.val_castSucc]
      omega
    by_cases hlt : i.val < m
    · have hsucc : i.succ.val ≤ m := by
        simp only [Fin.val_succ]
        omega
      dsimp only [q']
      rw [dif_pos hcast, dif_pos hsucc]
      exact hq_adj ⟨i.val, hlt⟩
    · have hi_eq : i.val = m := by
        have := i.isLt
        omega
      have hsucc : ¬ i.succ.val ≤ m := by
        simp only [Fin.val_succ]
        omega
      dsimp only [q']
      rw [dif_pos hcast, dif_neg hsucc]
      have hlast : (⟨i.castSucc.val, Nat.lt_succ_of_le hcast⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp [hi_eq])
      rw [hlast]
      exact hw_arc

private theorem max_path_back_indices {V : Type} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {m k : ℕ} (hor : IsOriented G)
    {q : Fin (m + 1) → V} (hdeg : k ≤ outdegree G (q (Fin.last m)))
    (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin m, G.Adj (q i.castSucc) (q i.succ))
    (hmax : ¬ HasDirectedPathOfLength G (m + 1)) :
    k ≤ (Finset.univ.filter (fun j : Fin (m + 1) => G.Adj (q (Fin.last m)) (q j))).card ∧
      ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => G.Adj (q (Fin.last m)) (q j)),
        j.val + 2 ≤ m := by
  let _ := Classical.decEq V
  let J := Finset.univ.filter (fun j : Fin (m + 1) => G.Adj (q (Fin.last m)) (q j))
  have hsub : Finset.univ.filter (fun w => G.Adj (q (Fin.last m)) w) ⊆ J.image q := by
    intro w hw
    have harc : G.Adj (q (Fin.last m)) w := (Finset.mem_filter.mp hw).2
    have hin : ∃ j : Fin (m + 1), q j = w := by
      by_contra hnot
      exact hmax (extend_path hq_inj hq_adj (fun j hj => hnot ⟨j, hj⟩) harc)
    rcases hin with ⟨j, rfl⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, harc⟩, rfl⟩
  have hcard : k ≤ J.card :=
    (hdeg.trans (Finset.card_le_card hsub)).trans Finset.card_image_le
  refine ⟨hcard, ?_⟩
  intro j hj
  have harc : G.Adj (q (Fin.last m)) (q j) := (Finset.mem_filter.mp hj).2
  have hne_last : j.val ≠ m := by
    intro heq
    have hj_last : j = Fin.last m := Fin.ext heq
    rw [hj_last] at harc
    exact hor _ _ harc harc
  have hlt : j.val < m := by omega
  have hne_pred : j.val + 1 ≠ m := by
    intro heq
    let i : Fin m := ⟨j.val, hlt⟩
    have hi_cast : i.castSucc = j := Fin.ext rfl
    have hi_succ : i.succ = Fin.last m := Fin.ext heq
    have hfwd := hq_adj i
    rw [hi_cast, hi_succ] at hfwd
    exact hor _ _ hfwd harc
  omega

private theorem path3_chords {V : Type} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hor : IsOriented G) (hdeg : ∀ v, 2 ≤ outdegree G v)
    {q : Fin 4 → V} (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin 3, G.Adj (q i.castSucc) (q i.succ))
    (hmax : ¬ HasDirectedPathOfLength G 4) :
    G.Adj (q 3) (q 0) ∧ G.Adj (q 3) (q 1) := by
  have ⟨hcard, hbound⟩ :=
    max_path_back_indices (m := 3) (k := 2) hor (hdeg (q (Fin.last 3))) hq_inj hq_adj hmax
  let J := Finset.univ.filter (fun j : Fin 4 => G.Adj (q (Fin.last 3)) (q j))
  have hcard' : 2 ≤ J.card := hcard
  have h0 : (0 : Fin 4) ∈ J := by
    by_contra h0
    have hsub : J ⊆ ({1} : Finset (Fin 4)) := by
      intro j hj
      have hb := hbound j hj
      have hne : j ≠ 0 := fun h => h0 (h ▸ hj)
      have hj1 : j = 1 := Fin.ext (by omega)
      exact Finset.mem_singleton.mpr hj1
    have hle : J.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  have h1 : (1 : Fin 4) ∈ J := by
    by_contra h1
    have hsub : J ⊆ ({0} : Finset (Fin 4)) := by
      intro j hj
      have hb := hbound j hj
      have hne : j ≠ 1 := fun h => h1 (h ▸ hj)
      have hj0 : j = 0 := Fin.ext (by omega)
      exact Finset.mem_singleton.mpr hj0
    have hle : J.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
  exact ⟨hlast ▸ (Finset.mem_filter.mp h0).2, hlast ▸ (Finset.mem_filter.mp h1).2⟩

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4.H1 := by
  intro V _ _ G _ k hor hdeg hk
  obtain ⟨m, hm_path, hm_max⟩ :
      ∃ m, HasDirectedPathOfLength G m ∧ ¬ HasDirectedPathOfLength G (m + 1) := by
    classical
    let S := (Finset.range (Fintype.card V)).filter (fun m => HasDirectedPathOfLength G m)
    have h0_mem : 0 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, path_zero G⟩
    refine ⟨S.max' ⟨0, h0_mem⟩, (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2, ?_⟩
    intro hnext
    rcases hnext with ⟨p, hp_inj, hp_adj⟩
    have hlt : S.max' ⟨0, h0_mem⟩ + 1 < Fintype.card V := by
      simpa using Fintype.card_le_of_injective p hp_inj
    have hmem : S.max' ⟨0, h0_mem⟩ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨p, hp_inj, hp_adj⟩⟩
    have hle := Finset.le_max' S _ hmem
    omega
  by_cases hgoal : 2 * k ≤ m
  · exact path_prefix hgoal hm_path
  · rcases hm_path with ⟨q, hq_inj, hq_adj⟩
    have ⟨hcard, hbound⟩ :=
      max_path_back_indices hor (hdeg (q (Fin.last m))) hq_inj hq_adj hm_max
    interval_cases k
    · omega
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hcard)
      have := hbound j hj
      omega
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hcard)
      have hm_ge2 : 2 ≤ m := by
        have := hbound j₀ hj₀
        omega
      have hm_ne2 : m ≠ 2 := by
        intro hm2
        subst hm2
        let J := Finset.univ.filter (fun j : Fin 3 => G.Adj (q (Fin.last 2)) (q j))
        have hcard' : 2 ≤ J.card := hcard
        have hsub : J ⊆ ({0} : Finset (Fin 3)) := by
          intro j hj
          have hb := hbound j hj
          have hj0 : j = 0 := Fin.ext (by omega)
          exact Finset.mem_singleton.mpr hj0
        have hle : J.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega
      have hm3 : m = 3 := by omega
      subst hm3
      obtain ⟨h30, h31⟩ := path3_chords hor hdeg hq_inj hq_adj hm_max
      let q₂ : Fin 4 → V := fun i => q (i + 2)
      have hq₂_inj : Function.Injective q₂ := by
        intro i j hij
        exact add_right_cancel (hq_inj hij)
      have hq₂_adj : ∀ i : Fin 3, G.Adj (q₂ i.castSucc) (q₂ i.succ) := by
        intro i
        fin_cases i
        · exact hq_adj 2
        · exact h30
        · exact hq_adj 0
      obtain ⟨_, h13⟩ := path3_chords hor hdeg hq₂_inj hq₂_adj hm_max
      exact (hor (q 3) (q 1) h31 h13).elim
