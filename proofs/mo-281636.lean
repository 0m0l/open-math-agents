import OMAStatements.S_mo_281636

open OMA.S_mo_281636

private theorem inCatalogue {n : ℕ} (h : ℕ) (t : Tree n) :
    t.depth ≤ h → t ∈ catalogue n h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf b => intro _; simp [catalogue]
    | query q l r => simp [Tree.depth]
  | succ h ih =>
    cases t with
    | leaf b => intro _; simp [catalogue]
    | query q l r =>
      intro ht
      have hm : max l.depth r.depth ≤ h := by
        exact Nat.le_of_succ_le_succ ht
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨(q, l, r), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨ih l ((le_max_left _ _).trans hm),
          ih r ((le_max_right _ _).trans hm)⟩⟩, rfl⟩

private def readAll {n : ℕ} (queries : List (Fin n))
    (u : (Fin n → Bool) → Bool) : Tree n :=
  match queries with
  | [] => .leaf (u (fun _ => false))
  | q :: qs => .query q (readAll qs (fun a => u (Function.update a q false)))
      (readAll qs (fun a => u (Function.update a q true)))

private theorem readAllCorrect {n : ℕ} (queries : List (Fin n))
    (u : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    (readAll queries u).run a = u (fun q => if q ∈ queries then a q else false) := by
  induction queries generalizing u with
  | nil => simp [readAll, Tree.run]
  | cons q qs ih =>
    have haux : Function.update (fun j => if j ∈ qs then a j else false) q (a q) =
        fun j => if j ∈ q :: qs then a j else false := by
      funext j
      by_cases hj : j = q
      · subst j
        simp
      · simp [hj]
    cases ha : a q <;> simp only [readAll, Tree.run, ha, Bool.false_eq_true, if_false, if_true,
      ih] <;> simpa only [ha] using congrArg u haux

private theorem readAllCost {n : ℕ} (queries : List (Fin n))
    (u : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    (readAll queries u).cost a ≤ queries.length := by
  induction queries generalizing u with
  | nil => simp [readAll, Tree.cost]
  | cons q qs ih =>
    cases hq : a q <;>
      simp [readAll, Tree.cost, hq, ih]

private theorem pruneUninformative {m n : ℕ} (a : Fin m → Fin n → Bool)
    (u : (Fin n → Bool) → Bool) (t : Tree n) (s : Finset (Fin m))
    (ht : correct s a u t) :
    ∃ v : Tree n, correct s a u v ∧ v.depth ≤ s.card ∧
      ∀ w ∈ s, v.cost (a w) ≤ t.cost (a w) := by
  induction t generalizing s with
  | leaf b => exact ⟨.leaf b, ht, Nat.zero_le _, fun _ _ => le_rfl⟩
  | query q l r ihl ihr =>
    let sl := s.filter fun w => a w q = false
    let sr := s.filter fun w => a w q = true
    have left_mem {w : Fin m} (hw : w ∈ s) (hq : a w q = false) : w ∈ sl :=
      Finset.mem_filter.mpr ⟨hw, hq⟩
    have right_mem {w : Fin m} (hw : w ∈ s) (hq : a w q = true) : w ∈ sr :=
      Finset.mem_filter.mpr ⟨hw, hq⟩
    have hsl : correct sl a u l := by
      intro w hw
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hw
      simpa [Tree.run, hb] using ht w hs
    have hsr : correct sr a u r := by
      intro w hw
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hw
      simpa [Tree.run, hb] using ht w hs
    obtain ⟨vl, hl, hld, hlc⟩ := ihl sl hsl
    obtain ⟨vr, hr, hrd, hrc⟩ := ihr sr hsr
    by_cases hL : sl.Nonempty
    · by_cases hR : sr.Nonempty
      · obtain ⟨wl, hwl⟩ := hL
        obtain ⟨wr, hwr⟩ := hR
        obtain ⟨hwlS, hwlQ⟩ := Finset.mem_filter.mp hwl
        obtain ⟨hwrS, hwrQ⟩ := Finset.mem_filter.mp hwr
        have hlLt : sl.card < s.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro h
          have hbad := (Finset.mem_filter.mp (show wr ∈ sl from h ▸ hwrS)).2
          simp [hwrQ] at hbad
        have hrLt : sr.card < s.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro h
          have hbad := (Finset.mem_filter.mp (show wl ∈ sr from h ▸ hwlS)).2
          simp [hwlQ] at hbad
        refine ⟨.query q vl vr, ?_, ?_, ?_⟩
        · intro w hw
          cases hb : a w q
          · simpa [Tree.run, hb] using hl w (left_mem hw hb)
          · simpa [Tree.run, hb] using hr w (right_mem hw hb)
        · exact Nat.succ_le_of_lt
            (max_lt ((hld.trans_lt hlLt)) ((hrd.trans_lt hrLt)))
        · intro w hw
          cases hb : a w q
          · simpa [Tree.cost, hb] using Nat.add_le_add_right (hlc w (left_mem hw hb)) 1
          · simpa [Tree.cost, hb] using Nat.add_le_add_right (hrc w (right_mem hw hb)) 1
      · have onlyL : ∀ w ∈ s, a w q = false := by
          intro w hw
          cases hb : a w q
          · rfl
          · exact (hR ⟨w, right_mem hw hb⟩).elim
        refine ⟨vl, fun w hw => hl w (left_mem hw (onlyL w hw)),
          hld.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_⟩
        intro w hw
        have hb := onlyL w hw
        simpa [Tree.cost, hb] using (hlc w (left_mem hw hb)).trans (Nat.le_succ _)
    · have onlyR : ∀ w ∈ s, a w q = true := by
        intro w hw
        cases hb : a w q
        · exact (hL ⟨w, left_mem hw hb⟩).elim
        · rfl
      refine ⟨vr, fun w hw => hr w (right_mem hw (onlyR w hw)),
        hrd.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_⟩
      intro w hw
      have hb := onlyR w hw
      simpa [Tree.cost, hb] using (hrc w (right_mem hw hb)).trans (Nat.le_succ _)

private theorem optimalTreesSpec {m n : ℕ} (rows : Finset (Fin m))
    (a : Fin m → Fin n → Bool) (u : (Fin n → Bool) → Bool) :
    (optimalTrees rows a u).Nonempty ∧ ∀ best ∈ optimalTrees rows a u,
      correct rows a u best ∧ totalCost rows a best ≤ rows.card * n ∧
      ∀ t : Tree n, correct rows a u t → totalCost rows a best ≤ totalCost rows a t := by
  classical
  let all := readAll (List.finRange n) u
  have hall : correct rows a u all := by
    intro w hw
    dsimp [all]
    rw [readAllCorrect]
    congr 1
    funext q
    simp
  have hallcost : totalCost rows a all ≤ rows.card * n := by
    unfold totalCost
    calc
      _ ≤ ∑ w ∈ rows, n := Finset.sum_le_sum fun w _ => by
        simpa [all] using readAllCost (List.finRange n) u (a w)
      _ = _ := by simp
  let feasible := feasibleTrees rows a u
  have memFeasible (t : Tree n) : t ∈ feasible ↔ t ∈ catalogue n rows.card ∧
      correct rows a u t := Finset.mem_filter
  have existsFeasible : feasible.Nonempty := by
    obtain ⟨v, hv, hd, _⟩ := pruneUninformative a u all rows hall
    exact ⟨v, (memFeasible v).mpr ⟨inCatalogue _ v hd, hv⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image feasible (totalCost rows a) existsFeasible
  refine ⟨⟨t, Finset.mem_filter.mpr ⟨ht, hmin⟩⟩, ?_⟩
  intro best hbest
  obtain ⟨hfeasible, hleast⟩ := Finset.mem_filter.mp hbest
  have optimal (v : Tree n) (hv : correct rows a u v) :
      totalCost rows a best ≤ totalCost rows a v := by
    obtain ⟨w, hw, hd, hc⟩ := pruneUninformative a u v rows hv
    have hmem : w ∈ feasible := (memFeasible w).mpr ⟨inCatalogue _ w hd, hw⟩
    exact (hleast w hmem).trans (Finset.sum_le_sum hc)
  exact ⟨((memFeasible best).mp hfeasible).2, (optimal all hall).trans hallcost, optimal⟩

theorem OMA.solution : type_of% @OMA.S_mo_281636.main := by
  intro m n knotType representative unknot hrep
  let u := fun bits => decide (knotType bits = unknot)
  have classOfRepresentative (k : Fin m) : knotType (representative k) = k := hrep k
  have hcorrect (t : Tree n) :
      correct Finset.univ representative u t ↔
        ∀ k, t.run (representative k) = decide (k = unknot) := by
    simp [correct, u, classOfRepresentative]
  obtain ⟨hne, hspec⟩ := optimalTreesSpec Finset.univ representative u
  refine ⟨hne, ?_⟩
  intro best hbest
  obtain ⟨hc, hbound, hmin⟩ := hspec best hbest
  have hm : 0 < m := Nat.zero_lt_of_lt unknot.isLt
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hcost : totalCost Finset.univ representative best ≤ m * n := by
    simpa using hbound
  refine ⟨(hcorrect best).mp hc, ?_, ?_⟩
  · rw [meanCost, div_le_iff₀ hmQ, mul_comm]
    exact_mod_cast hcost
  · intro t ht
    apply div_le_div_of_nonneg_right _ hmQ.le
    exact_mod_cast hmin t ((hcorrect t).mpr ht)
