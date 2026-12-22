import OMAReductions.R_opg_m_n_cycle_covers_R1_H1_R1

-- Credit: @longvvy

open scoped BigOperators
open OMA.S_opg_m_n_cycle_covers

private abbrev K := ZMod 2

private noncomputable def incidence {V : Type} (e : Sym2 V) (v : V) : K := by
  classical
  exact if v ∈ e then 1 else 0

private lemma row {V : Type} [DecidableEq V] (W : Finset V) (v : V) (e : Sym2 V) :
    (∑ w ∈ W, (if s(v,w) = e then 1 else 0 : K)) =
      if ∃ w ∈ W, s(v,w) = e then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨w, hw, he⟩ := h
    rw [← he]
    simp only [Sym2.congr_right, Finset.sum_ite_eq', if_pos hw]
  · apply Finset.sum_eq_zero
    intro w hw
    exact if_neg fun he => h ⟨w, hw, he⟩

private lemma countRows {V : Type} [DecidableEq V] (W : Finset V) (v : V)
    (E : Finset (Sym2 V)) :
    ((W.filter fun w => s(v,w) ∈ E).card : K) =
      ∑ e ∈ E, ∑ w ∈ W, (if s(v,w) = e then 1 else 0 : K) := by
  classical
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro w _
  simp [Finset.sum_ite_eq]

private lemma degreeSum {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (v : V) :
    ((Finset.univ.filter fun w => s(v,w) ∈ E).card : K) =
      ∑ e ∈ E, incidence e v := by
  classical
  rw [countRows]
  apply Finset.sum_congr rfl
  intro e _
  rw [row]
  simp [incidence, Sym2.mem_iff_exists, eq_comm]

set_option maxHeartbeats 800000 in
private lemma cutSum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (U : Finset V) :
    (∑ v ∈ U, ∑ e ∈ E, incidence e v) =
      ((∑ v ∈ U, ((Finset.univ \ U).filter fun w => s(v,w) ∈ E).card : ℕ) : K) := by
  classical
  simp only [Nat.cast_sum, countRows (Finset.univ \ U)]
  rw [Finset.sum_comm, Finset.sum_comm (s := U)]
  apply Finset.sum_congr rfl
  intro e he
  revert he
  refine Sym2.inductionOn e fun a b he => ?_
  have hab : a ≠ b := (G.mem_edgeFinset.mp (hE he)).ne
  simp_rw [row, Sym2.eq_iff, incidence, Sym2.mem_iff]
  have hleft : ∀ v : V, (if v = a ∨ v = b then 1 else 0 : K) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    intro v
    by_cases ha : v = a <;> by_cases hb : v = b <;> simp_all
  have hright : ∀ v : V,
      (if ∃ w ∈ Finset.univ \ U, v = a ∧ w = b ∨ v = b ∧ w = a then 1 else 0 : K) =
      (if v = a ∧ b ∉ U then 1 else 0) + (if v = b ∧ a ∉ U then 1 else 0) := by
    intro v
    by_cases ha : v = a <;> by_cases hb : v = b <;> simp_all
  trans ∑ v ∈ U, ((if v = a ∧ b ∉ U then 1 else 0 : K) +
    (if v = b ∧ a ∉ U then 1 else 0))
  · simp only [hleft, Finset.sum_add_distrib]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp only [ha, hb, not_true_eq_false, not_false_eq_true, and_true, and_false,
        if_false, Finset.sum_const_zero, Finset.sum_ite_eq', if_true, zero_add, add_zero,
        show (1 : K) + 1 = 0 by decide]
  · apply Finset.sum_congr rfl
    intro v _
    by_cases hx : ∃ w ∈ Finset.univ \ U, v = a ∧ w = b ∨ v = b ∧ w = a
    · simpa only [if_pos hx] using (hright v).symm
    · simpa only [if_neg hx] using (hright v).symm

theorem OMA.solution : OMA.R_opg_m_n_cycle_covers_R1_H1_R1.H2 := by
  classical
  intro V _ _ G _ A F hA hF hcut
  let B := G.edgeFinset \ A
  let col : B → V → K := fun e => incidence (e : Sym2 V)
  let b : V → K := ∑ e ∈ F, incidence e
  let P := Submodule.span K (Set.range col)
  have hspan : b ∈ P := by
    by_contra hn
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let w : V → K := fun v => f (Pi.single v 1)
    let U := Finset.univ.filter fun v => w v = 1
    have hw (v : V) : w v = if v ∈ U then 1 else 0 := by
      have cases := (by decide : ∀ z : K, z = 0 ∨ z = 1) (w v)
      rcases cases with h | h <;> simp [U, h]
    have eval (x : V → K) : f x = ∑ v ∈ U, x v := by
      have hdecomp : (∑ v, x v • Pi.single v (1 : K)) = x := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      conv_lhs => rw [← hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul, ← show ∀ v, w v = f (Pi.single v 1) from fun _ => rfl]
      simp [hw, mul_ite]
    have hboundary : ∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A := by
      intro u hu v hv hadj
      by_contra hnA
      let e : B := ⟨s(u,v), Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hadj, hnA⟩⟩
      have hcol : col e ∈ P := Submodule.subset_span ⟨e, rfl⟩
      have hz : f (col e) = 0 := by
        have hm : f (col e) ∈ P.map f := ⟨col e, hcol, rfl⟩
        rw [hmap] at hm
        exact (Submodule.mem_bot K).mp hm
      rw [eval] at hz
      have hone : (∑ x ∈ U, col e x) = 1 := by
        calc
          _ = ∑ x ∈ U, (if x = u then 1 else 0 : K) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxv : x ≠ v := fun h => hv (h ▸ hx)
            simp [col, e, incidence, Sym2.mem_iff, hxv]
          _ = 1 := by simp only [Finset.sum_ite_eq', if_pos hu]
      exact one_ne_zero (hone.symm.trans hz)
    apply hf
    rw [eval]
    simp only [b, Finset.sum_apply]
    rw [cutSum G F (hF.trans hA) U]
    exact (hcut U hboundary).natCast_zmod_two
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  let C : Finset (Sym2 V) := (B.attach.filter fun e => c e = 1).image Subtype.val
  have hCB : C ⊆ B := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact j.property
  have hdisj : Disjoint F C := Finset.disjoint_left.mpr fun e he hC =>
    (Finset.mem_sdiff.mp (hCB hC)).2 (hF he)
  have hsum : (∑ e ∈ C, incidence e) = b := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rw [← hc, Finset.sum_filter]
    apply Finset.sum_congr (by simp)
    intro e _
    rcases (by decide : ∀ z : K, z = 0 ∨ z = 1) (c e) with h | h <;>
      simp [h, col]
  refine ⟨F ∪ C, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact G.mem_edgeFinset.mp (hA (hF h))
    · exact G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hCB h)).1
  · intro v
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [degreeSum, Finset.sum_union hdisj]
    have hv := congrFun hsum v
    simp only [Finset.sum_apply, b] at hv
    rw [hv]
    exact (by decide : ∀ z : K, z + z = 0) _
  · intro e he
    simp only [Finset.mem_union]
    exact or_iff_left fun h => (Finset.mem_sdiff.mp (hCB h)).2 he
