import OMAStatements.S_mo_143389
import Mathlib

open OMA.S_mo_143389

private def boundSeq (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => (N + 1) * (2 * boundSeq N d + 1) + 1

private lemma boundSeq_mono (N : ℕ) : Monotone (boundSeq N) := by
  refine monotone_nat_of_le_succ fun d => ?_
  dsimp [boundSeq]
  nlinarith

private def vis {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (z : V) : ℕ :=
  ((Finset.range (T + 1)).filter (fun t => w t = z)).card

private lemma uses_mono {V : Type} [DecidableEq V] (w : ℕ → V) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (a b : V) : uses w t₁ a b ≤ uses w t₂ a b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma uses_le_two_mul_vis {V : Type} [DecidableEq V] (w : ℕ → V) (T : ℕ) (z u : V) :
    uses w T z u ≤ 2 * vis w T u := by
  let A := (Finset.range T).filter (fun s => w s = u)
  let B := (Finset.range T).filter (fun s => w (s + 1) = u)
  have hsub : (Finset.range T).filter (fun s => s(w s, w (s + 1)) = s(z, u)) ⊆ A ∪ B := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range, Sym2.eq_iff] at hs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, A, B]
    rcases hs.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨hs.1, h2⟩
    · exact Or.inl ⟨hs.1, h1⟩
  have hA : A.card ≤ vis w T u := by
    refine Finset.card_le_card ?_
    exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ T))
  have hB : B.card ≤ vis w T u := by
    refine Finset.card_le_card_of_injOn Nat.succ ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B] at hs ⊢
      exact ⟨Nat.succ_lt_succ hs.1, hs.2⟩
    · intro a _ b _ h
      exact Nat.succ.inj h
  calc
    uses w T z u ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ vis w T u + vis w T u := Nat.add_le_add hA hB
    _ = 2 * vis w T u := by omega

private lemma vis_step_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : ℕ → V} (hw : IsGreedyWalk G w) {T m : ℕ} {z u : V}
    (hadj : G.Adj z u) (hm : uses w T z u ≤ m) :
    vis w T z ≤ (Fintype.card V + 1) * (m + 1) + 1 := by
  have hvis : vis w T z ≤ ((Finset.range T).filter (fun t => w t = z)).card + 1 := by
    rw [vis, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem]
      simp [Finset.mem_filter, Finset.mem_range]
    · omega
  let S := (Finset.range T).filter (fun t => w t = z)
  let Sback := S.filter (fun t => t ≠ 0 ∧ w (t - 1) = u)
  let Sy := fun y : V => S.filter (fun t => w (t + 1) = y ∧ uses w t z y ≤ m)
  have hSback : Sback.card ≤ m := by
    refine le_trans (Finset.card_le_card_of_injOn (fun t => t - 1) ?_ ?_) hm
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Sback, S] at ht ⊢
      rcases ht with ⟨⟨htT, hwt⟩, ht0, hprev⟩
      have hs : t - 1 + 1 = t := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)
      refine ⟨by omega, ?_⟩
      rw [hs, hprev, hwt, Sym2.eq_swap]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Sback] at ha hb
      dsimp only at hab
      omega
  have hSy : ∀ y : V, (Sy y).card ≤ m + 1 := by
    intro y
    by_cases hne : (Sy y).Nonempty
    · let tmax := (Sy y).max' hne
      have htmax : tmax ∈ Sy y := Finset.max'_mem (Sy y) hne
      have hcard : ((Sy y).erase tmax).card ≤ uses w tmax z y := by
        refine Finset.card_le_card ?_
        intro s hs
        rw [Finset.mem_erase] at hs
        have hle : s ≤ tmax := Finset.le_max' (Sy y) s hs.2
        have hlt : s < tmax := lt_of_le_of_ne hle hs.1
        have hs' := hs.2
        simp only [Finset.mem_filter, S, Sy] at hs'
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, by rw [hs'.1.2, hs'.2.1]⟩
      have huse : uses w tmax z y ≤ m := by
        simp only [Finset.mem_filter, Sy] at htmax
        exact htmax.2.2
      have h1 : (Sy y).card - 1 ≤ m := by
        have := Finset.card_erase_of_mem htmax
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hcov : S ⊆ insert 0 (Sback ∪ Finset.univ.biUnion Sy) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem ?_
      have hS := ht
      simp only [Finset.mem_filter, Finset.mem_range, S] at hS
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [Nat.succ_eq_add_one] at hs
      by_cases hprev : w s = u
      · refine Finset.mem_union_left _ ?_
        simp only [Finset.mem_filter, Sback]
        exact ⟨ht, ht0, by rw [hs]; simp [hprev]⟩
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨w (t + 1), Finset.mem_univ _, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨ht, rfl, ?_⟩
        have hadj' : G.Adj (w (s + 1)) u := by
          rw [← hs, hS.2]
          exact hadj
        have hgreedy := (hw.2.2 s u hadj' (Ne.symm hprev)).2
        rw [← hs, hS.2] at hgreedy
        have hs2 : s + 2 = t + 1 := by omega
        rw [hs2] at hgreedy
        exact le_trans hgreedy (le_trans (uses_mono w (Nat.le_of_lt hS.1) z u) hm)
  have hScard : S.card ≤ 1 + Sback.card + (Finset.univ.biUnion Sy).card := by
    calc
      S.card ≤ (insert 0 (Sback ∪ Finset.univ.biUnion Sy)).card := Finset.card_le_card hcov
      _ ≤ (Sback ∪ Finset.univ.biUnion Sy).card + 1 := Finset.card_insert_le _ _
      _ ≤ Sback.card + (Finset.univ.biUnion Sy).card + 1 := by
        exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ = 1 + Sback.card + (Finset.univ.biUnion Sy).card := by omega
  have hbi : (Finset.univ.biUnion Sy).card ≤ Fintype.card V * (m + 1) := by
    calc
      (Finset.univ.biUnion Sy).card ≤ ∑ y : V, (Sy y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y : V, (m + 1) := Finset.sum_le_sum fun y _ => hSy y
      _ = Fintype.card V * (m + 1) := by simp
  have hSbound : S.card ≤ (Fintype.card V + 1) * (m + 1) := by
    have : 1 + m + Fintype.card V * (m + 1) = (Fintype.card V + 1) * (m + 1) := by ring
    omega
  exact le_trans hvis (Nat.add_le_add_right hSbound 1)

private lemma vis_walk_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : ℕ → V} (hw : IsGreedyWalk G w) {T : ℕ} {v : V} (hv : ∀ t ≤ T, w t ≠ v) :
    ∀ {z : V} (q : G.Walk z v), vis w T z ≤ boundSeq (Fintype.card V) q.length := by
  intro z q
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, boundSeq, vis]
    rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro t ht
      rw [Finset.mem_range] at ht
      exact hv t (by omega)
  | cons hadj q' ih =>
    rw [SimpleGraph.Walk.length_cons, boundSeq]
    exact vis_step_bound hw hadj (le_trans (uses_le_two_mul_vis w T _ _) (Nat.mul_le_mul_left 2 (ih hv)))

theorem OMA.solution : type_of% @OMA.S_mo_143389.main := by
  refine ⟨fun N => N * boundSeq N N, ?_⟩
  intro V _ _ G hG w hw v
  by_contra hnv
  push_neg at hnv
  set N := Fintype.card V
  set T := N * boundSeq N N
  have hvis_all : ∀ z : V, vis w T z ≤ boundSeq N N := by
    intro z
    have hreach : G.Reachable z v := hG.preconnected z v
    obtain ⟨q0⟩ := hreach
    let q := q0.toPath
    have hlen : q.1.length ≤ N := by
      have := q.2.length_lt
      omega
    exact le_trans (vis_walk_bound hw hnv q.1) (boundSeq_mono N hlen)
  have hsum : T + 1 = ∑ z : V, vis w T z := by
    have hcard : (Finset.range (T + 1)).card = T + 1 := Finset.card_range (T + 1)
    rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ)]
    · simp only [vis]
    · intro t _
      exact Finset.mem_univ _
  have hsum_le : ∑ z : V, vis w T z ≤ T := by
    calc
      ∑ z : V, vis w T z ≤ ∑ _z : V, boundSeq N N := Finset.sum_le_sum fun z _ => hvis_all z
      _ = N * boundSeq N N := by simp [N]
      _ = T := rfl
  omega
