import OMAReductions.R_arxiv_2109_07875_R1
import Mathlib

open private GridVertex rectangle cylinder cycleCount winding rectangular contractible from OMAStatements.S_arxiv_2109_07875

section Helpers

private def rotV {m n : ℕ} (k : Fin (n + 3)) :
    GridVertex m (n + 3) ≃ GridVertex m (n + 3) :=
  Equiv.prodCongr (Equiv.refl (Fin (m + 1))) (Equiv.addRight k)

private def rotHom {m n : ℕ} (k : Fin (n + 3)) :
    rectangle m (n + 3) →g cylinder m (n + 3) where
  toFun := rotV k
  map_rel' {u v} huv := by
    rw [rectangle, SimpleGraph.boxProd_adj] at huv
    rw [cylinder, SimpleGraph.boxProd_adj]
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨h1, by simp [rotV, h2]⟩
    · right
      refine ⟨?_, h2⟩
      rw [SimpleGraph.pathGraph_adj] at h1
      change (SimpleGraph.cycleGraph ((n + 1) + 2)).Adj (u.2 + k) (v.2 + k)
      rw [SimpleGraph.cycleGraph_adj]
      rcases h1 with h | h
      · right
        rw [add_sub_add_right_eq_sub]
        have h1' : (u.2 + 1 : Fin (n + 3)) = v.2 := by
          ext
          simp only [Fin.val_add, Fin.val_one]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact h
        rw [← h1', add_sub_cancel_left]
      · left
        rw [add_sub_add_right_eq_sub]
        have h1' : (v.2 + 1 : Fin (n + 3)) = u.2 := by
          ext
          simp only [Fin.val_add, Fin.val_one]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact h
        rw [← h1', add_sub_cancel_left]

private lemma rotHom_isHamiltonianCycle {m n : ℕ} (k : Fin (n + 3))
    {x : GridVertex m (n + 3)} {w : (rectangle m (n + 3)).Walk x x}
    (hw : w.IsHamiltonianCycle) :
    (w.map (rotHom k)).IsHamiltonianCycle := by
  refine ⟨hw.toIsCycle.map (rotV k).injective, ?_⟩
  intro v
  have hne : w ≠ .nil := hw.ne_nil
  cases w with
  | nil => exact absurd rfl hne
  | cons h q =>
    have htail : (SimpleGraph.Walk.cons h q).tail.support = q.support := by
      simp only [SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
      cases q <;> rfl
    have htail_map :
        ((SimpleGraph.Walk.cons h q).map (rotHom k)).tail.support =
          (q.map (rotHom k)).support := by
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
      cases q <;> rfl
    rw [htail_map, SimpleGraph.Walk.support_map]
    have hf : (rotHom k : GridVertex m (n + 3) → GridVertex m (n + 3)) = rotV k := rfl
    have hbij : v = rotV k ((rotV k).symm v) := ((rotV k).apply_symm_apply v).symm
    conv_lhs => rw [hbij, hf]
    rw [@List.count_map_of_injective _ _ instBEqOfDecidableEq _ instBEqOfDecidableEq _ _ _ (rotV k).injective, ← htail]
    exact hw.isHamiltonian_tail ((rotV k).symm v)

private lemma walk_darts_telescope {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    {u v : V} (p : G.Walk u v) :
    (p.darts.map fun d => f d.snd - f d.fst).sum = f v - f u := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma winding_rotHom {m n : ℕ} (k : Fin (n + 3))
    {x : GridVertex m (n + 3)} (w : (rectangle m (n + 3)).Walk x x) :
    winding (w.map (rotHom k)) = 0 := by
  unfold winding
  rw [SimpleGraph.Walk.darts_map, List.map_map]
  let f : GridVertex m (n + 3) → ℤ := fun v => if v.2.val + k.val < n + 3 then 0 else 1
  have hterm : ∀ d ∈ w.darts,
      (fun d =>
        if d.fst.1 = d.snd.1 then
          if d.fst.2.val + 1 = n + 3 ∧ d.snd.2.val = 0 then (1 : ℤ)
          else if d.fst.2.val = 0 ∧ d.snd.2.val + 1 = n + 3 then -1 else 0
        else 0) ((rotHom k).mapDart d) = f d.snd - f d.fst := by
    intro d _
    have hadj : ((SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.pathGraph (n + 3))).Adj
        d.fst d.snd := d.adj
    rw [SimpleGraph.boxProd_adj] at hadj
    change (if d.fst.1 = d.snd.1 then
        if (d.fst.2 + k).val + 1 = n + 3 ∧ (d.snd.2 + k).val = 0 then (1 : ℤ)
        else if (d.fst.2 + k).val = 0 ∧ (d.snd.2 + k).val + 1 = n + 3 then -1 else 0
      else 0) = f d.snd - f d.fst
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : d.fst.1 ≠ d.snd.1 := (SimpleGraph.pathGraph (m + 1)).ne_of_adj h1
      simp only [if_neg hne, f, h2, sub_self]
    · simp only [if_pos h2, f]
      rw [SimpleGraph.pathGraph_adj] at h1
      simp only [Fin.val_add]
      have hfst := d.fst.2.isLt
      have hsnd := d.snd.2.isLt
      have hk := k.isLt
      have hmod : ∀ a < n + 3, (a + k.val) % (n + 3) =
          if a + k.val < n + 3 then a + k.val else a + k.val - (n + 3) := by
        intro a ha
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hmod _ hfst, hmod _ hsnd]
      split_ifs <;> omega
  have hmap : List.map
      ((fun d =>
        if d.fst.1 = d.snd.1 then
          if d.fst.2.val + 1 = n + 3 ∧ d.snd.2.val = 0 then (1 : ℤ)
          else if d.fst.2.val = 0 ∧ d.snd.2.val + 1 = n + 3 then -1 else 0
        else 0) ∘ (rotHom k).mapDart) w.darts =
      List.map (fun d => f d.snd - f d.fst) w.darts :=
    List.map_congr_left hterm
  rw [hmap, walk_darts_telescope, sub_self]

private def hasSeam {m n : ℕ} (a : Fin (n + 3))
    (E : Set (Sym2 (GridVertex m (n + 3)))) : Prop :=
  ∃ u v : GridVertex m (n + 3), s(u, v) ∈ E ∧ u.2 = a ∧ v.2 = a + 1

private lemma walk_adj_of_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (p : G.Walk x y) (h : s(u, v) ∈ p.edgeSet) : G.Adj u v := by
  induction p with
  | nil => simp at h
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.edgeSet_cons, Set.mem_insert_iff] at h
    rcases h with h | h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · exact ih h

private lemma not_hasSeam_last {m n : ℕ} {x : GridVertex m (n + 3)}
    (w : (rectangle m (n + 3)).Walk x x) :
    ¬ hasSeam ⟨n + 2, by omega⟩ w.edgeSet := by
  rintro ⟨u, v, huv, hu, hv⟩
  have hadj : ((SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.pathGraph (n + 3))).Adj u v :=
    walk_adj_of_mem_edgeSet w huv
  rw [SimpleGraph.boxProd_adj] at hadj
  have hu' : u.2.val = n + 2 := congrArg Fin.val hu
  have hv' : v.2.val = 0 := by
    have := congrArg Fin.val hv
    simp only [Fin.val_add, Fin.val_one] at this
    have hmod : (n + 2 + 1) % (n + 3) = 0 := Nat.mod_self (n + 3)
    omega
  rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩
  · have : u.2.val = v.2.val := congrArg Fin.val h2
    omega
  · rw [SimpleGraph.pathGraph_adj] at h1
    omega

private lemma walk_crosses_col {m n : ℕ} {y z : GridVertex m (n + 3)}
    (p : (rectangle m (n + 3)).Walk y z) {a : ℕ} (hy : y.2.val ≤ a) (hz : a < z.2.val) :
    ∃ u v : GridVertex m (n + 3),
      s(u, v) ∈ p.edgeSet ∧ u.2.val = a ∧ v.2.val = a + 1 := by
  induction p with
  | nil => omega
  | @cons y y' z h q ih =>
    by_cases hy' : y'.2.val ≤ a
    · obtain ⟨u, v, huv, hu, hv⟩ := ih hy' hz
      exact ⟨u, v, by simp [SimpleGraph.Walk.edgeSet_cons, huv], hu, hv⟩
    · refine ⟨y, y', by simp [SimpleGraph.Walk.edgeSet_cons], ?_, ?_⟩
      · change ((SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.pathGraph (n + 3))).Adj y y' at h
        rw [SimpleGraph.boxProd_adj] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have : y.2.val = y'.2.val := congrArg Fin.val h2
          omega
        · rw [SimpleGraph.pathGraph_adj] at h1
          omega
      · change ((SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.pathGraph (n + 3))).Adj y y' at h
        rw [SimpleGraph.boxProd_adj] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have : y.2.val = y'.2.val := congrArg Fin.val h2
          omega
        · rw [SimpleGraph.pathGraph_adj] at h1
          omega

private lemma hasSeam_of_lt {m n : ℕ} {x : GridVertex m (n + 3)}
    {w : (rectangle m (n + 3)).Walk x x} (hw : w.IsHamiltonianCycle)
    (a : Fin (n + 3)) (ha : a.val < n + 2) :
    hasSeam a w.edgeSet := by
  have hmem : ∀ v : GridVertex m (n + 3), v ∈ w.support := by
    intro v
    have hne : w ≠ .nil := hw.ne_nil
    cases w with
    | nil => exact absurd rfl hne
    | cons h q =>
      have htail : (SimpleGraph.Walk.cons h q).tail.support = q.support := by
        simp only [SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
        cases q <;> rfl
      have hv := hw.isHamiltonian_tail v
      rw [htail] at hv
      have hv' : v ∈ q.support :=
        (@List.count_pos_iff _ instBEqOfDecidableEq _ _ _).mp (by rw [hv]; exact Nat.zero_lt_one)
      simp [SimpleGraph.Walk.support_cons, hv']
  let u₀ : GridVertex m (n + 3) := (⟨0, Nat.zero_lt_succ m⟩, ⟨0, by omega⟩)
  let u₁ : GridVertex m (n + 3) := (⟨0, Nat.zero_lt_succ m⟩, ⟨n + 2, by omega⟩)
  have hmk : ∀ u v : GridVertex m (n + 3),
      u.2.val = a.val → v.2.val = a.val + 1 → u.2 = a ∧ v.2 = a + 1 := by
    intro u v hu hv
    refine ⟨Fin.ext hu, Fin.ext ?_⟩
    simp only [Fin.val_add, Fin.val_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hv
  by_cases hx : x.2.val ≤ a.val
  · have hu₁ : u₁ ∈ w.support := hmem u₁
    obtain ⟨u, v, huv, hu, hv⟩ :=
      walk_crosses_col (w.takeUntil u₁ hu₁) hx (show a.val < u₁.2.val by dsimp [u₁]; omega)
    have hspec : (w.takeUntil u₁ hu₁).edgeSet ∪ (w.dropUntil u₁ hu₁).edgeSet = w.edgeSet := by
      rw [← SimpleGraph.Walk.edgeSet_append, w.take_spec hu₁]
    have huv' : s(u, v) ∈ w.edgeSet := by
      rw [← hspec]
      exact Or.inl huv
    exact ⟨u, v, huv', hmk u v hu hv⟩
  · have hu₀ : u₀ ∈ w.support := hmem u₀
    obtain ⟨u, v, huv, hu, hv⟩ :=
      walk_crosses_col (w.dropUntil u₀ hu₀) (show u₀.2.val ≤ a.val by dsimp [u₀]; omega) (by omega)
    have hspec : (w.takeUntil u₀ hu₀).edgeSet ∪ (w.dropUntil u₀ hu₀).edgeSet = w.edgeSet := by
      rw [← SimpleGraph.Walk.edgeSet_append, w.take_spec hu₀]
    have huv' : s(u, v) ∈ w.edgeSet := by
      rw [← hspec]
      exact Or.inr huv
    exact ⟨u, v, huv', hmk u v hu hv⟩

private lemma hasSeam_rot_iff {m n : ℕ} (k : Fin (n + 3))
    (E : Set (Sym2 (GridVertex m (n + 3)))) (a : Fin (n + 3)) :
    hasSeam (a + k) (Sym2.map (rotV k) '' E) ↔ hasSeam a E := by
  constructor
  · rintro ⟨u', v', ⟨e, he, hmap⟩, hu', hv'⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨u, v, he, ?_, ?_⟩
        · exact add_right_cancel (show u.2 + k = a + k from hu')
        · exact add_right_cancel (show v.2 + k = (a + 1) + k by
            calc
              v.2 + k = (a + k) + 1 := hv'
              _ = (a + 1) + k := by abel)
      · refine ⟨v, u, by rwa [Sym2.eq_swap], ?_, ?_⟩
        · exact add_right_cancel (show v.2 + k = a + k from hu')
        · exact add_right_cancel (show u.2 + k = (a + 1) + k by
            calc
              u.2 + k = (a + k) + 1 := hv'
              _ = (a + 1) + k := by abel)
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨rotV k u, rotV k v, ⟨s(u, v), huv, Sym2.map_mk _ _ _⟩, ?_, ?_⟩
    · change u.2 + k = a + k
      rw [hu]
    · change v.2 + k = (a + k) + 1
      rw [hv]
      abel

end Helpers

theorem OMA.solution : OMA.R_arxiv_2109_07875_R1.H1 := by
  intro m n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  let RectSet : Set (Set (Sym2 (GridVertex m (n' + 3)))) :=
    {E | ∃ (x : GridVertex m (n' + 3)) (w : (rectangle m (n' + 3)).Walk x x),
      w.IsHamiltonianCycle ∧ True ∧ w.edgeSet = E}
  let ConSet : Set (Set (Sym2 (GridVertex m (n' + 3)))) :=
    {E | ∃ (x : GridVertex m (n' + 3)) (w : (cylinder m (n' + 3)).Walk x x),
      w.IsHamiltonianCycle ∧ winding w = 0 ∧ w.edgeSet = E}
  change (n' + 3) * RectSet.ncard ≤ ConSet.ncard
  let Φ : Fin (n' + 3) × Set (Sym2 (GridVertex m (n' + 3))) →
      Set (Sym2 (GridVertex m (n' + 3))) :=
    fun p => Sym2.map (rotV p.1) '' p.2
  let S : Set (Fin (n' + 3) × Set (Sym2 (GridVertex m (n' + 3)))) :=
    (Set.univ : Set (Fin (n' + 3))) ×ˢ RectSet
  have hcard : S.ncard = (n' + 3) * RectSet.ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  have hsub : Φ '' S ⊆ ConSet := by
    rintro _ ⟨⟨k, E⟩, ⟨_, x, w, hw, _, rfl⟩, rfl⟩
    refine ⟨(rotHom k) x, w.map (rotHom k), rotHom_isHamiltonianCycle k hw, winding_rotHom k w, ?_⟩
    rw [SimpleGraph.Walk.edgeSet_map]
    rfl
  have hinj : Set.InjOn Φ S := by
    rintro ⟨k₁, E₁⟩ ⟨_, x₁, w₁, hw₁, _, rfl⟩ ⟨k₂, E₂⟩ ⟨_, x₂, w₂, hw₂, _, rfl⟩ hEq
    change Sym2.map (rotV k₁) '' w₁.edgeSet = Sym2.map (rotV k₂) '' w₂.edgeSet at hEq
    have hk : k₁ = k₂ := by
      by_contra hne
      let last : Fin (n' + 3) := ⟨n' + 2, by omega⟩
      have h1 : ¬ hasSeam (last + k₁) (Sym2.map (rotV k₁) '' w₁.edgeSet) := by
        rw [hasSeam_rot_iff]
        exact not_hasSeam_last w₁
      have h2 : hasSeam (last + k₁) (Sym2.map (rotV k₂) '' w₂.edgeSet) := by
        have heq : last + k₁ = (last + k₁ - k₂) + k₂ := by abel
        rw [heq, hasSeam_rot_iff]
        refine hasSeam_of_lt hw₂ (last + k₁ - k₂) ?_
        have hdiff : last + k₁ - k₂ ≠ last := by
          intro h
          apply hne
          have : k₁ - k₂ = 0 := by
            have := congrArg (fun z => z - last) h
            simpa [add_sub_assoc] using this
          exact sub_eq_zero.mp this
        have hlt := (last + k₁ - k₂).isLt
        have hval : (last + k₁ - k₂).val ≠ n' + 2 := fun hv =>
          hdiff (Fin.ext hv)
        omega
      exact h1 (hEq ▸ h2)
    subst hk
    have hE : w₁.edgeSet = w₂.edgeSet :=
      Set.image_injective.mpr (Sym2.map.injective (rotV k₁).injective) hEq
    exact Prod.ext rfl hE
  calc
    (n' + 3) * RectSet.ncard = S.ncard := hcard.symm
    _ = (Φ '' S).ncard := (Set.InjOn.ncard_image hinj).symm
    _ ≤ ConSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite ConSet)
