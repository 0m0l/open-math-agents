import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.AlonTarsi

private abbrev Label := ZMod 2 × ZMod 2

private def matrixMap (m : Label × Label) (v : Label) : Label :=
  (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

private def matrixHom (m : Label × Label) : Label →+ Label where
  toFun := matrixMap m
  map_zero' := by simp [matrixMap]
  map_add' x y := by
    ext <;> simp [matrixMap, mul_add] <;> ring

/-- Two nonzero binary flow labels can be aligned without introducing a zero label. -/
private theorem align_labels (a b : Label) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ T : Label →+ Label, T b = a ∧ ∀ x : Label, x ≠ 0 → T x ≠ 0 := by
  have table : ∀ a b : Label, a ≠ 0 → b ≠ 0 →
      ∃ m : Label × Label, matrixMap m b = a ∧
        ∀ x : Label, x ≠ 0 → matrixMap m x ≠ 0 := by decide +kernel
  obtain ⟨m, hm, hn⟩ := table a b ha hb
  exact ⟨matrixHom m, hm, hn⟩

private theorem eq_of_sum_zero (a b : Label) (h : a + b = 0) : a = b :=
  (by decide +kernel : ∀ a b : Label, a + b = 0 → a = b) a b h

private theorem glue_aligned {E V : Type*} [DecidableEq E]
    (left right : Finset E) (incidence : V → Finset E) (hl hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (agree : ∀ i ∈ left ∩ right, hl i = hr i)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  let h : E → Label := fun i => if i ∈ left then hl i else hr i
  have onLeft (i : E) (hi : i ∈ left) : h i = hl i := by simp [h, hi]
  have onRight (i : E) (hi : i ∈ right) : h i = hr i := by
    by_cases hli : i ∈ left
    · exact (onLeft i hli).trans (agree i (Finset.mem_inter.mpr ⟨hli, hi⟩))
    · simp [h, hli]
  refine ⟨h, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact onLeft i hi ▸ hl_ne i hi
    · exact onRight i hi ▸ hr_ne i hi
  · intro v
    rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · exact (Finset.sum_congr rfl fun i hi => onLeft i (hs hi)).trans hz
    · exact (Finset.sum_congr rfl fun i hi => onRight i (hs hi)).trans hz

/-- A two-edge separator can be glued when each original incidence set is retained
on one side and the two local labelings are even on that incidence set. -/
private theorem glue_two_edges {E V : Type*} [DecidableEq E]
    (left right : Finset E) (e f : E) (incidence : V → Finset E)
    (overlap : left ∩ right = {e, f})
    (hl : E → Label) (hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (hl_cut : hl e + hl f = 0) (hr_cut : hr e + hr f = 0)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  have he : e ∈ left ∩ right := by rw [overlap]; simp
  obtain ⟨T, hT, hT_ne⟩ := align_labels (hl e) (hr e)
    (hl_ne e (Finset.mem_inter.mp he).1) (hr_ne e (Finset.mem_inter.mp he).2)
  have agree (i : E) (hi : i ∈ left ∩ right) : hl i = T (hr i) := by
    rw [overlap] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hT.symm
    · obtain rfl := Finset.mem_singleton.mp hi
      rw [← eq_of_sum_zero _ _ hl_cut, ← eq_of_sum_zero _ _ hr_cut]
      exact hT.symm
  apply glue_aligned left right incidence hl (T ∘ hr) hl_ne
    (fun i hi => hT_ne _ (hr_ne i hi)) agree
  intro v
  rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
  · exact Or.inl ⟨hs, hz⟩
  · exact Or.inr ⟨hs, by simp only [Function.comp_apply, ← map_sum, hz, map_zero]⟩

private theorem support_parity {E : Type*} (s : Finset E) (f : E → ZMod 2) :
    (∑ e ∈ s, f e) = 0 ↔ Even (s.filter fun e => f e ≠ 0).card := by
  have bit : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  have hsum : (∑ e ∈ s, f e) = ∑ e ∈ s, (if f e ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun e _ => bit (f e)
  rw [hsum, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]

private theorem sum_fst {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).1 = ∑ e ∈ s, (h e).1 :=
  map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) h s

private theorem sum_snd {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).2 = ∑ e ∈ s, (h e).2 :=
  map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) h s

/-- Binary flow coordinates give exactly the two even edge sets in the target. -/
private theorem even_cover_iff_labels {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) :
    (∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂) ↔
    (∃ h : E → Label, (∀ e, h e ≠ 0) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0) := by
  classical
  constructor
  · rintro ⟨D₁, D₂, even₁, even₂, cover⟩
    let h : E → Label := fun e => (if e ∈ D₁ then 1 else 0, if e ∈ D₂ then 1 else 0)
    refine ⟨h, ?_, ?_⟩
    · intro e hz
      rcases cover e with h₁ | h₂
      · simpa [h, h₁] using congrArg Prod.fst hz
      · simpa [h, h₂] using congrArg Prod.snd hz
    · intro v
      ext <;> simp only [sum_fst, sum_snd, Prod.fst_zero, Prod.snd_zero]
      · apply (support_parity _ _).mpr
        convert even₁ v using 2
        ext e
        by_cases he : e ∈ D₁ <;> simp [h, he]
      · apply (support_parity _ _).mpr
        convert even₂ v using 2
        ext e
        by_cases he : e ∈ D₂ <;> simp [h, he]
  · rintro ⟨h, hn, hz⟩
    refine ⟨Finset.univ.filter (fun e => (h e).1 ≠ 0),
      Finset.univ.filter (fun e => (h e).2 ≠ 0), ?_, ?_, ?_⟩
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).1) = 0 by
          simpa [sum_fst] using congrArg Prod.fst (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).2) = 0 by
          simpa [sum_snd] using congrArg Prod.snd (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! hab
      exact hn e (Prod.ext hab.1 hab.2)

/-- The cut consists of edges with exactly one endpoint in the vertex set. -/
private def cut {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)
    (edges : Finset E) (U : Finset V) : Finset E :=
  edges.filter fun e => (U.filter fun v => v ∈ ends e).card = 1

/-- Summing vertex parity over one side cancels edges internal to that side. -/
private theorem sum_cut_eq_zero {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∑ e ∈ cut ends edges U, h e = 0 := by
  classical
  calc
    ∑ e ∈ cut ends edges U, h e =
        ∑ e ∈ edges, ∑ v ∈ U, if v ∈ ends e then h e else 0 := by
      rw [cut, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const]
      let m := (U.filter fun v => v ∈ ends e).card
      change (if m = 1 then h e else 0) = m • h e
      have hm : m ≤ 2 := by
        rw [← Sym2.card_toFinset_of_not_isDiag _ (loopless e he)]
        apply Finset.card_le_card
        intro v hv
        exact Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      have ht : ∀ m : Fin 3, ∀ a : Label, (if m.val = 1 then a else 0) = m.val • a := by
        decide +kernel
      exact ht ⟨m, by omega⟩ (h e)
    _ = ∑ v ∈ U, ∑ e ∈ edges, if v ∈ ends e then h e else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [← Finset.sum_filter]
      exact parity v hv

private theorem labels_eq_on_two_edge_cut {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0)
    {e f : E} (hef : e ≠ f) (hcut : cut ends edges U = {e, f}) : h e = h f := by
  apply eq_of_sum_zero
  have hz := sum_cut_eq_zero ends edges U h loopless parity
  simpa [hcut, Finset.sum_insert, hef] using hz

private theorem coordinate_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (tree : Finset E) (cycle : E → Finset E)
    (contains : ∀ e ∉ tree, e ∈ cycle e)
    (offTree : ∀ e ∉ tree, ∀ f ∈ cycle e, f = e ∨ f ∈ tree)
    (even : ∀ e ∉ tree, ∀ v, Even ((cycle e).filter (fun f => v ∈ ends f)).card) :
    ∃ h : E → ZMod 2, (∀ e ∉ tree, h e = 1) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0 := by
  let outside : Finset E := Finset.univ.filter (fun e => e ∉ tree)
  let bit : E → E → ZMod 2 := fun c e => if e ∈ cycle c then 1 else 0
  refine ⟨fun e => ∑ c ∈ outside, bit c e, ?_, ?_⟩
  · intro e he
    change (∑ c ∈ outside, bit c e) = 1
    rw [Finset.sum_eq_single e]
    · simp [bit, contains e he]
    · intro c hc hce
      have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
      have hm : e ∉ cycle c := by
        intro hem
        rcases offTree c hct e hem with hac | hat
        · exact hce hac.symm
        · exact he hat
      simp [bit, hm]
    · simp [outside, he]
  · intro v
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c hc
    have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
    have heq : (Finset.univ.filter (fun e => v ∈ ends e)) ∩ cycle c =
        (cycle c).filter (fun e => v ∈ ends e) := by
      ext e
      simp [and_comm]
    simpa [bit, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even, heq] using even c hct v

/-- Two disjoint trees give an even cover once their fundamental cycles are supplied. -/
private theorem even_cover_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Fin 2 → Finset E) (C : Fin 2 → E → Finset E)
    (disjoint : Disjoint (T 0) (T 1))
    (contains : ∀ i e, e ∉ T i → e ∈ C i e)
    (offTree : ∀ i e, e ∉ T i → ∀ f ∈ C i e, f = e ∨ f ∈ T i)
    (even : ∀ i e, e ∉ T i → ∀ v, Even ((C i e).filter (fun f => v ∈ ends f)).card) :
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  obtain ⟨h₁, out₁, zero₁⟩ :=
    coordinate_of_fundamental_cycles ends (T 0) (C 0) (contains 0) (offTree 0) (even 0)
  obtain ⟨h₂, out₂, zero₂⟩ :=
    coordinate_of_fundamental_cycles ends (T 1) (C 1) (contains 1) (offTree 1) (even 1)
  apply (even_cover_iff_labels ends).mpr
  refine ⟨fun e => (h₁ e, h₂ e), ?_, ?_⟩
  · intro e hz
    by_cases h : e ∈ T 0
    · have hnot : e ∉ T 1 := fun he => (Finset.disjoint_left.mp disjoint) h he
      simpa [out₂ e hnot] using congrArg Prod.snd hz
    · simpa [out₁ e h] using congrArg Prod.fst hz
  · intro v
    exact Prod.ext (by simpa only [sum_fst, Prod.fst_zero] using zero₁ v)
      (by simpa only [sum_snd, Prod.snd_zero] using zero₂ v)

private theorem one_endpoint_iff {V : Type*} [DecidableEq V]
    (U : Finset V) {a b : V} (hab : a ≠ b) :
    (U.filter fun v => v ∈ s(a, b)).card = 1 ↔
      (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) := by
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl) <;> simp [ha, hb]
    rw [hs]
    simp [ha, hb, hab]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {a} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl⟩
        · rfl
        · exact (hb hv).elim
      · rintro rfl
        exact ⟨ha, Or.inl rfl⟩
    rw [hs]
    simp [ha, hb]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {b} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl⟩
        · exact (ha hv).elim
        · rfl
      · rintro rfl
        exact ⟨hb, Or.inr rfl⟩
    rw [hs]
    simp [ha, hb]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hv, rfl | rfl⟩
      · exact ha hv
      · exact hb hv
    rw [hs]
    simp [ha, hb]

/-- Every edge between partition parts is counted once at each end. -/
private theorem sum_part_cuts {V E I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (∑ i : I, (cut ends edges (Finset.univ.filter fun v => part v = i)).card) =
      2 * (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  classical
  calc
    _ = ∑ i : I, ∑ e ∈ edges,
        if ((Finset.univ.filter fun v => part v = i).filter
            fun v => v ∈ ends e).card = 1 then 1 else 0 := by
      simp [cut, Finset.sum_boole]
    _ = ∑ e ∈ edges, ∑ i : I,
        if ((Finset.univ.filter fun v => part v = i).filter
            fun v => v ∈ ends e).card = 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ edges, if ¬ ((ends e).map part).IsDiag then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hd := loopless e he
      generalize h : ends e = z at *
      induction z using Sym2.inductionOn with
      | hf a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hd
        simp only [one_endpoint_iff _ hab, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.map_mk, Sym2.mk_isDiag_iff]
        by_cases hp : part a = part b
        · simp [hp]
        · have hs : (Finset.univ.filter fun i =>
              (part a = i ∧ part b ≠ i) ∨ (part b = i ∧ part a ≠ i)) =
                {part a, part b} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨ha, _⟩ | ⟨hb, _⟩)
              · exact Or.inl ha.symm
              · exact Or.inr hb.symm
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, Ne.symm hp⟩
              · exact Or.inr ⟨rfl, hp⟩
          simp [Finset.sum_boole, hs, hp]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const]
      simp [mul_comm]

/-- Four edges across every proper part imply the spanning-tree packing count. -/
private theorem partition_count_of_four_cuts {V E I : Type*}
    [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (four : ∀ i, 4 ≤ (cut ends edges (Finset.univ.filter fun v => part v = i)).card) :
    2 * Fintype.card I ≤ (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  have bound : 4 * Fintype.card I ≤
      ∑ i : I, (cut ends edges (Finset.univ.filter fun v => part v = i)).card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => four i)
  rw [sum_part_cuts ends edges part loopless] at bound
  omega

private theorem spanning_tree_partition_bound {V E I : Type*}
    [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (surj : Function.Surjective part)
    (four : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      4 ≤ (cut ends edges U).card) :
    2 * (Fintype.card I - 1) ≤
      (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  by_cases hn : Fintype.card I ≤ 1
  · have hzero : Fintype.card I - 1 = 0 := by omega
    simp [hzero]
  · have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h := partition_count_of_four_cuts ends edges part loopless (fun i => by
      obtain ⟨v, hv⟩ := surj i
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨w, hw⟩ := surj j
      refine four _ ⟨v, by simp [hv]⟩ ?_
      intro heq
      have hm : w ∈ Finset.univ.filter (fun v => part v = i) := by simp [heq]
      exact hj (hw.symm.trans (Finset.mem_filter.mp hm).2))
    omega

/-- The nonloop edges after identifying vertices according to a map. -/
private def contractedEdges {V E W : Type*} [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W) : Finset E :=
  edges.filter fun e => ¬ ((ends e).map f).IsDiag

/-- A cut after contraction is the original cut of the inverse image. -/
private theorem cut_after_contraction {V E W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W) (U : Finset W)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    cut (fun e => (ends e).map f) (contractedEdges ends edges f) U =
      cut ends edges (Finset.univ.filter fun v => f v ∈ U) := by
  ext e
  simp only [cut, contractedEdges, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      simp only [one_endpoint_iff _ hab, Finset.mem_filter,
        Finset.mem_univ, true_and, Sym2.map_mk, Sym2.mk_isDiag_iff]
      by_cases h : f a = f b
      · simp [h]
      · exact (and_iff_right h).trans (one_endpoint_iff U h)
  · simp [he]

/-- Contracting and dropping loops preserves any forbidden cut cardinalities. -/
private theorem forbidden_cuts_after_contraction {V E W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (forbidden : ∀ U : Finset V,
      (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3)
    (U : Finset W) :
    (cut (fun e => (ends e).map f) (contractedEdges ends edges f) U).card ≠ 1 ∧
    (cut (fun e => (ends e).map f) (contractedEdges ends edges f) U).card ≠ 3 := by
  rw [cut_after_contraction ends edges f U loopless]
  exact forbidden _

/-- Keep each vertex in U and identify all vertices outside U with one boundary vertex. -/
private def contractSide {V : Type*} [DecidableEq V] (U : Finset V) (v : V) :
    Option {w : V // w ∈ U} :=
  if hv : v ∈ U then some ⟨v, hv⟩ else none

private theorem contractSide_eq_some {V : Type*} [DecidableEq V]
    (U : Finset V) (v : {w : V // w ∈ U}) (w : V) :
    contractSide U w = some v ↔ w = v.val := by
  by_cases hw : w ∈ U
  · simp [contractSide, hw, Subtype.ext_iff]
  · have hne : w ≠ v.val := fun h => hw (h ▸ v.property)
    simp [contractSide, hw, hne]

private theorem cut_singleton {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (v : V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    cut ends edges {v} = edges.filter (fun e => v ∈ ends e) := by
  ext e
  simp only [cut, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      rw [one_endpoint_iff _ hab]
      simp only [Finset.mem_singleton, Sym2.mem_iff]
      constructor
      · rintro (⟨ha, _⟩ | ⟨hb, _⟩)
        · exact Or.inl ha.symm
        · exact Or.inr hb.symm
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hab.symm⟩
        · exact Or.inr ⟨rfl, hab⟩
  · simp [he]

/-- At each retained vertex the contraction keeps exactly the original incident edges. -/
private theorem incident_after_contractSide {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (v : {w : V // w ∈ U}) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (contractedEdges ends edges (contractSide U)).filter
        (fun e => some v ∈ (ends e).map (contractSide U)) =
      edges.filter (fun e => v.val ∈ ends e) := by
  ext e
  simp only [contractedEdges, Finset.mem_filter, Sym2.mem_map, contractSide_eq_some,
    exists_eq_right]
  constructor
  · exact fun ⟨⟨he, _⟩, hv⟩ => ⟨he, hv⟩
  · rintro ⟨he, hv⟩
    refine ⟨⟨he, ?_⟩, hv⟩
    have hn := loopless e he
    generalize ends e = z at hn hv ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff] at hv
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hn ⊢
      rcases hv with ha | hb
      · intro hh
        have hsome : contractSide U a = some v := (contractSide_eq_some U v a).mpr ha.symm
        exact hn (ha.symm.trans ((contractSide_eq_some U v b).mp (hh.symm.trans hsome)).symm)
      · intro hh
        have hsome : contractSide U b = some v := (contractSide_eq_some U v b).mpr hb.symm
        exact hn (((contractSide_eq_some U v a).mp (hh.trans hsome)).trans hb)

/-- The boundary vertex has one incident edge for every original edge crossing U. -/
private theorem boundary_after_contractSide {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (contractedEdges ends edges (contractSide U)).filter
        (fun e => none ∈ (ends e).map (contractSide U)) =
      cut ends edges Uᶜ := by
  have hs := cut_singleton (fun e => (ends e).map (contractSide U))
    (contractedEdges ends edges (contractSide U)) none
    (fun e he => (Finset.mem_filter.mp he).2)
  rw [← hs]
  rw [cut_after_contraction ends edges (contractSide U) {none} loopless]
  congr 1
  ext v
  by_cases hv : v ∈ U <;> simp [contractSide, hv]

private theorem mem_contractedSide {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) (e : E) :
    e ∈ contractedEdges ends edges (contractSide U) ↔
      e ∈ edges ∧ ∃ v ∈ U, v ∈ ends e := by
  simp only [contractedEdges, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      have hmem : (∃ v ∈ U, v ∈ s(a, b)) ↔ a ∈ U ∨ b ∈ U := by
        simp only [Sym2.mem_iff]
        constructor
        · rintro ⟨v, hv, rfl | rfl⟩
          · exact Or.inl hv
          · exact Or.inr hv
        · rintro (ha | hb)
          · exact ⟨a, ha, Or.inl rfl⟩
          · exact ⟨b, hb, Or.inr rfl⟩
      rw [hmem]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
        simp [contractSide, ha, hb, hab, Subtype.ext_iff]
  · simp [he]

private theorem contractedSides_inter {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    contractedEdges ends edges (contractSide U) ∩
      contractedEdges ends edges (contractSide Uᶜ) = cut ends edges U := by
  ext e
  simp only [Finset.mem_inter, mem_contractedSide ends edges _ loopless,
    cut, Finset.mem_filter, Finset.mem_compl]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      rw [one_endpoint_iff _ hab]
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨⟨_, h₁, rfl | rfl⟩, ⟨_, h₂, rfl | rfl⟩⟩
        · exact (h₂ h₁).elim
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₁, h₂⟩
        · exact (h₂ h₁).elim
      · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
        · exact ⟨⟨a, ha, Or.inl rfl⟩, ⟨b, hb, Or.inr rfl⟩⟩
        · exact ⟨⟨b, hb, Or.inr rfl⟩, ⟨a, ha, Or.inl rfl⟩⟩
  · simp [he]

private theorem glue_contractedSides {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (separator : cut ends edges U = ∅ ∨ ∃ e f : E, e ≠ f ∧ cut ends edges U = {e, f})
    (hl hr : E → Label)
    (hl_ne : ∀ i ∈ contractedEdges ends edges (contractSide U), hl i ≠ 0)
    (hr_ne : ∀ i ∈ contractedEdges ends edges (contractSide Uᶜ), hr i ≠ 0)
    (hl_parity : ∀ v, ∑ i ∈ (contractedEdges ends edges (contractSide U)).filter
        (fun i => v ∈ (ends i).map (contractSide U)), hl i = 0)
    (hr_parity : ∀ v, ∑ i ∈ (contractedEdges ends edges (contractSide Uᶜ)).filter
        (fun i => v ∈ (ends i).map (contractSide Uᶜ)), hr i = 0) :
    ∃ h : E → Label, (∀ i ∈ edges, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ edges.filter (fun i => v ∈ ends i), h i = 0 := by
  classical
  have symmetry : cut ends edges Uᶜ = cut ends edges U := by
    rw [← contractedSides_inter ends edges Uᶜ loopless,
      ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
  let L := contractedEdges ends edges (contractSide U)
  let R := contractedEdges ends edges (contractSide Uᶜ)
  let incident := fun v : V => edges.filter (fun i => v ∈ ends i)
  have overlap : L ∩ R = cut ends edges U := contractedSides_inter ends edges U loopless
  have localParity (v : V) :
      (incident v ⊆ L ∧ ∑ i ∈ incident v, hl i = 0) ∨
      (incident v ⊆ R ∧ ∑ i ∈ incident v, hr i = 0) := by
    by_cases hv : v ∈ U
    · have hv' := hl_parity (some ⟨v, hv⟩)
      rw [incident_after_contractSide ends edges U ⟨v, hv⟩ loopless] at hv'
      exact Or.inl ⟨fun i hi => (mem_contractedSide ends edges U loopless i).mpr
        ⟨(Finset.mem_filter.mp hi).1, v, hv, (Finset.mem_filter.mp hi).2⟩, hv'⟩
    · have hvc : v ∈ Uᶜ := Finset.mem_compl.mpr hv
      have hv' := hr_parity (some ⟨v, hvc⟩)
      rw [incident_after_contractSide ends edges Uᶜ ⟨v, hvc⟩ loopless] at hv'
      exact Or.inr ⟨fun i hi => (mem_contractedSide ends edges Uᶜ loopless i).mpr
        ⟨(Finset.mem_filter.mp hi).1, v, hvc, (Finset.mem_filter.mp hi).2⟩, hv'⟩
  have merged : ∃ h : E → Label, (∀ i ∈ L ∪ R, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incident v, h i = 0 := by
    rcases separator with hempty | ⟨e, f, hef, hpair⟩
    · apply glue_aligned L R incident hl hr hl_ne hr_ne _ localParity
      intro i hi
      rw [overlap, hempty] at hi
      exact (Finset.notMem_empty i hi).elim
    · have hl_cut := hl_parity none
      rw [boundary_after_contractSide ends edges U loopless, symmetry, hpair,
        Finset.sum_insert (by simpa using hef), Finset.sum_singleton] at hl_cut
      have hr_cut := hr_parity none
      rw [boundary_after_contractSide ends edges Uᶜ loopless, compl_compl, hpair,
        Finset.sum_insert (by simpa using hef), Finset.sum_singleton] at hr_cut
      exact glue_two_edges L R e f incident (overlap.trans hpair)
        hl hr hl_ne hr_ne hl_cut hr_cut localParity
  obtain ⟨h, hn, hp⟩ := merged
  refine ⟨h, ?_, hp⟩
  intro i hi
  apply hn
  obtain ⟨v, hv⟩ : ∃ v, v ∈ ends i := by
    induction ends i using Sym2.inductionOn with
    | hf a b => exact ⟨a, by simp⟩
  apply Finset.mem_union.mpr
  by_cases hu : v ∈ U
  · exact Or.inl ((mem_contractedSide ends edges U loopless i).mpr ⟨hi, v, hu, hv⟩)
  · exact Or.inr ((mem_contractedSide ends edges Uᶜ loopless i).mpr
      ⟨hi, v, Finset.mem_compl.mpr hu, hv⟩)

private theorem label_add_self (x : Label) : x + x = 0 :=
  (by decide +kernel : ∀ x : Label, x + x = 0) x

/-- Restore the two incident edges of a suppressed vertex. The reduced parity
sum includes the replacement edge exactly when its endpoints differ. -/
private theorem restore_degree_two {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (v a b : V) (e f : E)
    (hev : ends e = s(v, a)) (hfv : ends f = s(v, b))
    (hea : e ∈ edges) (hfa : f ∈ edges) (hef : e ≠ f)
    (hva : v ≠ a) (hvb : v ≠ b)
    (h : E → Label) (value : Label) (value_ne : value ≠ 0)
    (nonzero : ∀ i ∈ (edges.erase e).erase f, h i ≠ 0)
    (parity : ∀ w : V,
      (∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h i) +
        (if (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) then value else 0) = 0) :
    ∃ h' : E → Label, (∀ i ∈ edges, h' i ≠ 0) ∧
      ∀ w, ∑ i ∈ edges.filter (fun i => w ∈ ends i), h' i = 0 := by
  let h' : E → Label := fun i => if i = e ∨ i = f then value else h i
  refine ⟨h', ?_, ?_⟩
  · intro i hi
    by_cases hif : i = e ∨ i = f
    · simpa [h', hif] using value_ne
    · simpa [h', hif] using nonzero i
        (Finset.mem_erase.mpr ⟨fun h => hif (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => hif (Or.inl h), hi⟩⟩)
  · intro w
    let S := edges.filter (fun i => w ∈ ends i)
    have hS : (S.erase e).erase f = ((edges.erase e).erase f).filter (fun i => w ∈ ends i) := by
      ext i
      simp only [S, Finset.mem_erase, Finset.mem_filter]
      tauto
    have insertContribution (s : Finset E) (i : E) :
        (∑ j ∈ s, h' j) = (∑ j ∈ s.erase i, h' j) + if i ∈ s then h' i else 0 := by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Finset.sum_erase_add _ _ hi]
      · simp [hi]
    change (∑ i ∈ S, h' i) = 0
    rw [insertContribution S e, insertContribution (S.erase e) f, hS]
    have same : (∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h' i) =
        ∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase] at hi
      simp [h', hi.1.1, hi.1.2.1]
    rw [same]
    have heS : e ∈ S ↔ w = v ∨ w = a := by simp [S, hea, hev, Sym2.mem_iff]
    have hfS : f ∈ S.erase e ↔ w = v ∨ w = b := by
      simp [S, hfa, hfv, hef.symm, Sym2.mem_iff]
    simp only [heS, hfS, h', true_or, if_true, or_true]
    rw [add_assoc]
    have hpair : (if w = v ∨ w = b then value else 0) +
        (if w = v ∨ w = a then value else 0) =
          if (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) then value else 0 := by
      by_cases hw : w = v
      · subst w
        simp [hva, hvb, label_add_self]
      · by_cases ha : w = a
        · rw [if_pos (Or.inr ha)]
          by_cases hb : w = b
          · rw [if_pos (Or.inr hb), if_neg (by tauto), label_add_self]
          · rw [if_neg (by tauto), if_pos (Or.inl ⟨ha, hb⟩), zero_add]
        · rw [if_neg (by tauto : ¬ (w = v ∨ w = a))]
          by_cases hb : w = b
          · rw [if_pos (Or.inr hb), if_pos (Or.inr ⟨hb, ha⟩), add_zero]
          · rw [if_neg (by tauto), if_neg (by tauto), zero_add]
    rw [hpair]
    exact parity w

/-- The vertex map that identifies a degree-two vertex with one of its neighbors. -/
private def identifyVertex {V : Type*} [DecidableEq V] (v a w : V) : V :=
  if w = v then a else w

private theorem restore_after_identification {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (v a b : V) (e f : E)
    (hev : ends e = s(v, a)) (hfv : ends f = s(v, b))
    (hea : e ∈ edges) (hfa : f ∈ edges) (hef : e ≠ f)
    (hva : v ≠ a) (hvb : v ≠ b)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (onlyTwo : ∀ i ∈ edges, v ∈ ends i → i = e ∨ i = f)
    (h : E → Label)
    (nonzero : ∀ i ∈ contractedEdges ends edges (identifyVertex v a), h i ≠ 0)
    (parity : ∀ w,
      ∑ i ∈ (contractedEdges ends edges (identifyVertex v a)).filter
        (fun i => w ∈ (ends i).map (identifyVertex v a)), h i = 0) :
    ∃ h' : E → Label, (∀ i ∈ edges, h' i ≠ 0) ∧
      ∀ w, ∑ i ∈ edges.filter (fun i => w ∈ ends i), h' i = 0 := by
  let base := (edges.erase e).erase f
  let k := identifyVertex v a
  let contracted := contractedEdges ends edges k
  have fixed (i : E) (hi : i ∈ base) : (ends i).map k = ends i := by
    have hm := Finset.mem_erase.mp hi
    have hm' := Finset.mem_erase.mp hm.2
    have hmapped : (ends i).map k = (ends i).map id := by
      apply Sym2.map_congr
      intro w hw
      have hne : w ≠ v := by
        intro h
        subst w
        exact (onlyTwo i hm'.2 hw).elim hm'.1 hm.1
      simp [k, identifyVertex, hne]
    simpa [Sym2.map_id] using hmapped
  have atE : (ends e).map k = s(a, a) := by
    rw [hev, Sym2.map_mk]
    simp [k, identifyVertex, hva.symm]
  have atF : (ends f).map k = s(a, b) := by
    rw [hfv, Sym2.map_mk]
    simp [k, identifyVertex, hvb.symm]
  have reduced : contracted = if a = b then base else insert f base := by
    ext i
    simp only [contracted, contractedEdges, Finset.mem_filter]
    by_cases hie : i = e
    · subst i
      by_cases h : a = b <;> simp [h, base, atE, hef]
    · by_cases hif : i = f
      · subst i
        by_cases h : a = b <;> simp [h, base, atF, hfa]
      · by_cases hi : i ∈ edges
        · have hb : i ∈ base := by simp [base, hie, hif, hi]
          simp [fixed i hb, loopless i hi, hi]
          split <;> simp [hb, hif]
        · by_cases h : a = b <;> simp [h, base, hi, hif]
  let value : Label := if a = b then (1, 0) else h f
  have hvalue : value ≠ 0 := by
    by_cases hEq : a = b
    · simp [value, hEq, Prod.ext_iff]
    · have hmem : f ∈ contracted := by rw [reduced, if_neg hEq]; simp
      simpa [value, hEq] using nonzero f hmem
  apply restore_degree_two ends edges v a b e f hev hfv hea hfa hef hva hvb h value hvalue
  · intro i hi
    apply nonzero i
    change i ∈ contracted
    rw [reduced]
    split <;> simp [show i ∈ base from hi]
  · intro w
    have parity' := parity w
    change (∑ i ∈ contracted.filter (fun i => w ∈ (ends i).map k), h i) = 0 at parity'
    have hbase : base.filter (fun i => w ∈ (ends i).map k) =
        base.filter (fun i => w ∈ ends i) := by
      ext i
      simp only [Finset.mem_filter]
      by_cases hi : i ∈ base <;> simp [hi, fixed]
    change (∑ i ∈ base.filter (fun i => w ∈ ends i), h i) + _ = 0
    rw [reduced] at parity'
    by_cases hEq : a = b
    · rw [if_pos hEq, hbase] at parity'
      simpa [hEq] using parity'
    · have hf : f ∉ base := by simp [base]
      rw [if_neg hEq, Finset.sum_filter, Finset.sum_insert hf, ← Finset.sum_filter,
        hbase, atF, add_comm] at parity'
      have hxor : (w = a ∨ w = b) ↔ (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) := by
        constructor
        · rintro (ha | hb)
          · exact Or.inl ⟨ha, fun hb => hEq (ha.symm.trans hb)⟩
          · exact Or.inr ⟨hb, fun ha => hEq (ha.symm.trans hb)⟩
        · tauto
      simpa only [value, if_neg hEq, Sym2.mem_iff, hxor] using parity'

private theorem contracted_lt_of_identified_edge {V E W : Type*} [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (k : V → W)
    (e : E) (he : e ∈ edges) (hdiag : ((ends e).map k).IsDiag) :
    (contractedEdges ends edges k).card < edges.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro hEq
  have hm : e ∈ contractedEdges ends edges k := by rwa [hEq]
  exact (Finset.mem_filter.mp hm).2 hdiag

private theorem contractSide_lt_of_small_boundary {V E : Type*}
    [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (degree : ∀ v, (edges.filter (fun i => v ∈ ends i)).Nonempty →
      3 ≤ (edges.filter (fun i => v ∈ ends i)).card)
    (hne : (cut ends edges Uᶜ).Nonempty) (hsmall : (cut ends edges Uᶜ).card ≤ 2) :
    (contractedEdges ends edges (contractSide U)).card < edges.card := by
  let L := contractedEdges ends edges (contractSide U)
  have hL : L ⊆ edges := Finset.filter_subset _ _
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hL, ?_⟩
  intro hEq
  have boundary := boundary_after_contractSide ends edges U loopless
  obtain ⟨e, he⟩ := hne
  rw [← boundary] at he
  obtain ⟨heL, heNone⟩ := Finset.mem_filter.mp he
  obtain ⟨v, hve, hvNone⟩ := Sym2.mem_map.mp heNone
  have incident : (edges.filter (fun i => v ∈ ends i)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨hL heL, hve⟩⟩
  have subset : edges.filter (fun i => v ∈ ends i) ⊆ cut ends edges Uᶜ := by
    intro i hi
    obtain ⟨hiE, hvi⟩ := Finset.mem_filter.mp hi
    rw [← boundary]
    apply Finset.mem_filter.mpr
    exact ⟨by rwa [hEq], Sym2.mem_map.mpr ⟨v, hvi, hvNone⟩⟩
  have hcount := Finset.card_le_card subset
  have hdeg := degree v incident
  omega

/-- With small positive degrees removed, both sides of a two-edge cut have
an internal edge that disappears from the opposite contraction. -/
private theorem contractedSides_lt_of_two_cut {V E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (degree : ∀ v, (edges.filter (fun i => v ∈ ends i)).Nonempty →
      3 ≤ (edges.filter (fun i => v ∈ ends i)).card)
    (hcut : (cut ends edges U).card = 2) :
    (contractedEdges ends edges (contractSide U)).card < edges.card ∧
      (contractedEdges ends edges (contractSide Uᶜ)).card < edges.card := by
  have symmetry : cut ends edges Uᶜ = cut ends edges U := by
    rw [← contractedSides_inter ends edges Uᶜ loopless,
      ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
  have hcomp : (cut ends edges Uᶜ).card = 2 := by rw [symmetry, hcut]
  have hn : (cut ends edges U).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨contractSide_lt_of_small_boundary ends edges U loopless degree
      (Finset.card_pos.mp (by omega)) (by omega), ?_⟩
  apply contractSide_lt_of_small_boundary ends edges Uᶜ loopless degree
  · simpa only [compl_compl] using hn
  · exact (by rw [compl_compl]; exact hcut.le)

universe u

/-- It suffices to construct binary flows in graphs whose nonempty cuts have size at least four. -/
private theorem labeling_of_large_cut_base {E : Type*} [DecidableEq E]
    (base : ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0 := by
  let P (n : ℕ) : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E), edges.card = n →
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0
  have step (n : ℕ) (ih : ∀ m < n, P m) : P n := by
    intro V _ _ ends edges hn loopless forbidden
    classical
    have recurse {W : Type u} [Fintype W] [DecidableEq W] (k : V → W)
        (smaller : (contractedEdges ends edges k).card < edges.card) :
        ∃ h : E → Label, (∀ e ∈ contractedEdges ends edges k, h e ≠ 0) ∧
          ∀ v, ∑ e ∈ (contractedEdges ends edges k).filter
            (fun e => v ∈ (ends e).map k), h e = 0 := by
      exact ih _ (by rwa [← hn]) W (fun e => (ends e).map k)
        (contractedEdges ends edges k) rfl (fun e he => (Finset.mem_filter.mp he).2)
        (fun U => forbidden_cuts_after_contraction ends edges k loopless forbidden U)
    by_cases htwo : ∃ v, (edges.filter (fun e => v ∈ ends e)).card = 2
    · obtain ⟨v, hv⟩ := htwo
      obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.mp hv
      have he : e ∈ edges.filter (fun i => v ∈ ends i) := by rw [hpair]; simp
      have hf : f ∈ edges.filter (fun i => v ∈ ends i) := by rw [hpair]; simp
      obtain ⟨heE, hev⟩ := Finset.mem_filter.mp he
      obtain ⟨hfE, hfv⟩ := Finset.mem_filter.mp hf
      obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hev
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hfv
      have hva : v ≠ a := by simpa only [ha, Sym2.mk_isDiag_iff] using loopless e heE
      have hvb : v ≠ b := by simpa only [hb, Sym2.mk_isDiag_iff] using loopless f hfE
      have onlyTwo (i : E) (hi : i ∈ edges) (hvi : v ∈ ends i) : i = e ∨ i = f := by
        have hm : i ∈ edges.filter (fun j => v ∈ ends j) := Finset.mem_filter.mpr ⟨hi, hvi⟩
        rwa [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
      have smaller : (contractedEdges ends edges (identifyVertex v a)).card < edges.card := by
        apply contracted_lt_of_identified_edge ends edges _ e heE
        simp [ha, Sym2.map_mk, Sym2.mk_isDiag_iff, identifyVertex, hva.symm]
      obtain ⟨h, hz, hp⟩ := recurse (identifyVertex v a) smaller
      exact restore_after_identification ends edges v a b e f ha hb heE hfE hef
        hva hvb loopless onlyTwo h hz hp
    · have degree (v : V) (hpos : (edges.filter (fun i => v ∈ ends i)).Nonempty) :
          3 ≤ (edges.filter (fun i => v ∈ ends i)).card := by
        have h1 := (forbidden {v}).1
        rw [cut_singleton ends edges v loopless] at h1
        have h2 : (edges.filter (fun i => v ∈ ends i)).card ≠ 2 := fun h => htwo ⟨v, h⟩
        have hp := Finset.card_pos.mpr hpos
        omega
      by_cases hcut : ∃ U : Finset V, (cut ends edges U).card = 2
      · obtain ⟨U, hU⟩ := hcut
        obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.mp hU
        obtain ⟨smallerL, smallerR⟩ := contractedSides_lt_of_two_cut ends edges U loopless degree hU
        obtain ⟨hl, hln, hlp⟩ := recurse (contractSide U) smallerL
        obtain ⟨hr, hrn, hrp⟩ := recurse (contractSide Uᶜ) smallerR
        exact glue_contractedSides ends edges U loopless (Or.inr ⟨e, f, hef, hpair⟩)
          hl hr hln hrn hlp hrp
      · apply base V ends edges loopless
        intro U hU
        have hp := Finset.card_pos.mpr hU
        obtain ⟨h1, h3⟩ := forbidden U
        have h2 : (cut ends edges U).card ≠ 2 := fun h => hcut ⟨U, h⟩
        omega
  intro V _ _ ends edges
  have all : ∀ n, P n := fun n => Nat.strong_induction_on n step
  exact all edges.card V ends edges rfl

/-- The extra boundary vertex of an empty-cut contraction has no incident edges.
It can be mapped to any retained vertex without changing incidence on the surviving edges. -/
private theorem remove_isolated_boundary {W E : Type*} [DecidableEq W]
    (ends : E → Sym2 (Option W)) (edges : Finset E) (root : W)
    (isolated : ∀ i ∈ edges, none ∉ ends i)
    (h : E → Label)
    (parity : ∀ w : W, ∑ i ∈ edges.filter
      (fun i => w ∈ (ends i).map (fun x => x.getD root)), h i = 0) :
    ∀ v : Option W, ∑ i ∈ edges.filter (fun i => v ∈ ends i), h i = 0 := by
  intro v
  cases v with
  | none =>
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨he, hn⟩ := Finset.mem_filter.mp hi
    exact (isolated i he hn).elim
  | some w =>
    have same : edges.filter (fun i => w ∈ (ends i).map (fun x => x.getD root)) =
        edges.filter (fun i => some w ∈ ends i) := by
      ext i
      simp only [Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨x, hx, hEq⟩
        cases x with
        | none => exact (isolated i hi hx).elim
        | some a =>
          change a = w at hEq
          simpa only [hEq] using hx
      · intro hx
        exact ⟨some w, hx, rfl⟩
    rw [← same]
    exact parity w

private theorem contract_without_boundary {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V) (root : U)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (empty : cut ends edges Uᶜ = ∅) :
    let k := contractSide U
    let C := contractedEdges ends edges k
    (∀ i ∈ C, ¬ (((ends i).map k).map (fun x => x.getD root)).IsDiag) ∧
    (∀ h : E → Label,
      (∀ w : U, ∑ i ∈ C.filter (fun i => w ∈ ((ends i).map k).map
        (fun x => x.getD root)), h i = 0) →
      ∀ w : Option U, ∑ i ∈ C.filter (fun i => w ∈ (ends i).map k), h i = 0) := by
  dsimp only
  have isolated (i : E) (hi : i ∈ contractedEdges ends edges (contractSide U)) :
      none ∉ (ends i).map (contractSide U) := by
    intro hn
    have hm : i ∈ (contractedEdges ends edges (contractSide U)).filter
        (fun e => none ∈ (ends e).map (contractSide U)) := Finset.mem_filter.mpr ⟨hi, hn⟩
    rw [boundary_after_contractSide ends edges U loopless, empty] at hm
    exact Finset.notMem_empty i hm
  constructor
  · intro i hi
    have hnd := (Finset.mem_filter.mp hi).2
    have hn := isolated i hi
    generalize (ends i).map (contractSide U) = z at hnd hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      cases a <;> cases b <;> simp_all [Sym2.mem_iff, Sym2.mk_isDiag_iff, Sym2.map_mk]
  · intro h hp
    exact remove_isolated_boundary _ _ root isolated h hp

/-- Empty cuts can be split until each surviving piece has at least four
edges across every nonempty proper vertex subset. -/
private theorem labeling_of_four_connected_base {E : Type*} [DecidableEq E]
    (base : ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0 := by
  let P (n : ℕ) : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E), Fintype.card V = n →
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0
  have step (n : ℕ) (ih : ∀ m < n, P m) : P n := by
    intro V _ _ ends edges hn loopless large
    classical
    have recurse (U : Finset V) (root : U) (proper : U ≠ Finset.univ)
        (empty : cut ends edges Uᶜ = ∅) :
        ∃ h : E → Label, (∀ e ∈ contractedEdges ends edges (contractSide U), h e ≠ 0) ∧
          ∀ v, ∑ e ∈ (contractedEdges ends edges (contractSide U)).filter
            (fun e => v ∈ (ends e).map (contractSide U)), h e = 0 := by
      let C := contractedEdges ends edges (contractSide U)
      let projected := fun e => (ends e).map (contractSide U)
      let drop := fun x : Option U => x.getD root
      obtain ⟨hl, lift⟩ := contract_without_boundary ends edges U root loopless empty
      have unchanged : contractedEdges projected C drop = C :=
        Finset.filter_true_of_mem hl
      have smaller : Fintype.card U < n := by
        rw [Fintype.card_coe, ← hn, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, proper⟩)
      have big' (A : Finset U)
          (hA : (cut (fun e => (projected e).map drop) C A).Nonempty) :
          4 ≤ (cut (fun e => (projected e).map drop) C A).card := by
        have htrans := cut_after_contraction projected C drop A
          (fun e he => (Finset.mem_filter.mp he).2)
        rw [unchanged] at htrans
        rw [htrans] at hA ⊢
        rw [cut_after_contraction ends edges (contractSide U) _ loopless] at hA ⊢
        exact large _ hA
      obtain ⟨h, hne, hp⟩ := ih _ smaller U
        (fun e => (projected e).map drop) C rfl hl big'
      exact ⟨h, hne, lift h hp⟩
    by_cases split : ∃ U : Finset V, U.Nonempty ∧ U ≠ Finset.univ ∧ cut ends edges U = ∅
    · obtain ⟨U, hU, hproper, hempty⟩ := split
      have hc : Uᶜ.Nonempty := by
        by_contra! h
        have he : Uᶜ = ∅ := h
        exact hproper (by simpa using congrArg (fun s : Finset V => sᶜ) he)
      have hcproper : Uᶜ ≠ Finset.univ := by
        obtain ⟨a, ha⟩ := hU
        intro h
        exact (Finset.mem_compl.mp (show a ∈ Uᶜ by rw [h]; simp)) ha
      have symmetry : cut ends edges Uᶜ = cut ends edges U := by
        rw [← contractedSides_inter ends edges Uᶜ loopless,
          ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
      obtain ⟨a, ha⟩ := hU
      obtain ⟨b, hb⟩ := hc
      obtain ⟨hl, hln, hlp⟩ := recurse U ⟨a, ha⟩ hproper (symmetry.trans hempty)
      obtain ⟨hr, hrn, hrp⟩ := recurse Uᶜ ⟨b, hb⟩ hcproper (by simpa only [compl_compl] using hempty)
      exact glue_contractedSides ends edges U loopless (Or.inl hempty) hl hr hln hrn hlp hrp
    · apply base V ends edges loopless
      intro U hU hproper
      apply large U
      by_contra! h
      exact split ⟨U, hU, hproper, h⟩
  have all : ∀ n, P n := fun n => Nat.strong_induction_on n step
  intro V _ _ ends edges
  exact all (Fintype.card V) V ends edges rfl

private def edgeStep {V E : Type*} (ends : E → Sym2 V) (T : Finset E) (x y : V) : Prop :=
  ∃ e ∈ T, ends e = s(x, y)

private def vertexBit {V : Type*} [DecidableEq V] (w x : V) : ZMod 2 :=
  if w = x then 1 else 0

private def edgeBit {E : Type*} [DecidableEq E] (e i : E) : ZMod 2 :=
  if i = e then 1 else 0

private theorem bit_add_self (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) x

private theorem edgeBit_boundary {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (e : E) (x y : V) (hxy : x ≠ y) (he : ends e = s(x, y)) (w : V) :
    (∑ i ∈ Finset.univ.filter (fun i => w ∈ ends i), edgeBit e i) =
      vertexBit w x + vertexBit w y := by
  simp only [edgeBit, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    he, Sym2.mem_iff]
  by_cases hx : w = x <;> by_cases hy : w = y
  · exact (hxy (hx.symm.trans hy)).elim
  · simp [vertexBit, hx, hxy]
  · simp [vertexBit, hy, Ne.symm hxy]
  · simp [vertexBit, hx, hy]

private theorem walk_boundary {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset E) (loopless : ∀ e ∈ T, ¬ (ends e).IsDiag)
    {x y : V} (reach : Relation.ReflTransGen (edgeStep ends T) x y) :
    ∃ h : E → ZMod 2, (∀ e ∉ T, h e = 0) ∧
      ∀ w, (∑ i ∈ Finset.univ.filter (fun i => w ∈ ends i), h i) =
        vertexBit w x + vertexBit w y := by
  induction reach with
  | refl => exact ⟨fun _ => 0, by simp, fun w => by simp [bit_add_self]⟩
  | @tail a b _ step ih =>
    obtain ⟨h, hn, hboundary⟩ := ih
    obtain ⟨e, heT, he⟩ := step
    have hab : a ≠ b := by simpa only [he, Sym2.mk_isDiag_iff] using loopless e heT
    refine ⟨fun i => h i + edgeBit e i, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ e := fun hEq => hi (hEq.symm ▸ heT)
      simp [hn i hi, edgeBit, hne]
    · intro w
      rw [Finset.sum_add_distrib, hboundary, edgeBit_boundary ends e a b hab he]
      rw [← add_assoc, add_assoc (vertexBit w x), bit_add_self, add_zero]

/-- Adding an off-tree edge to a walk in the tree gives an even edge set,
with the walk counted modulo two to cancel any repeated traversals. -/
private theorem fundamental_cycle_of_reach {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset E) (loopless : ∀ e ∈ T, ¬ (ends e).IsDiag)
    (connected : ∀ x y, Relation.ReflTransGen (edgeStep ends T) x y)
    (e : E) (heT : e ∉ T) (heLoop : ¬ (ends e).IsDiag) :
    ∃ C : Finset E, e ∈ C ∧ (∀ f ∈ C, f = e ∨ f ∈ T) ∧
      ∀ w, Even ((C.filter fun f => w ∈ ends f).card) := by
  obtain ⟨x, y, he⟩ : ∃ x y : V, ends e = s(x, y) := by
    induction ends e using Sym2.inductionOn with
    | hf x y => exact ⟨x, y, rfl⟩
  have hxy : x ≠ y := by simpa only [he, Sym2.mk_isDiag_iff] using heLoop
  obtain ⟨h, hzero, hboundary⟩ := walk_boundary ends T loopless (connected x y)
  let g : E → ZMod 2 := fun f => h f + edgeBit e f
  refine ⟨Finset.univ.filter (fun f => g f ≠ 0), ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simp [g, hzero e heT, edgeBit]⟩
  · intro f hf
    by_contra! hbad
    exact (Finset.mem_filter.mp hf).2 (by simp [g, hzero f hbad.2, edgeBit, hbad.1])
  · intro w
    have hp : (∑ f ∈ Finset.univ.filter (fun f => w ∈ ends f), g f) = 0 := by
      change (∑ f ∈ Finset.univ.filter (fun f => w ∈ ends f), (h f + edgeBit e f)) = 0
      rw [Finset.sum_add_distrib, hboundary, edgeBit_boundary ends e x y hxy he, bit_add_self]
    simpa [Finset.filter_filter, and_comm] using (support_parity _ g).mp hp

/-- The base-case even cover only needs disjoint connected spanning edge sets. -/
private theorem even_cover_of_disjoint_connected {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Fin 2 → Finset E)
    (loopless : ∀ e : E, ¬ (ends e).IsDiag)
    (disjoint : Disjoint (T 0) (T 1))
    (connected : ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y) :
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  classical
  have witnesses : ∀ i e, ∃ C : Finset E, e ∉ T i →
      e ∈ C ∧ (∀ f ∈ C, f = e ∨ f ∈ T i) ∧
      ∀ w, Even ((C.filter fun f => w ∈ ends f).card) := by
    intro i e
    by_cases he : e ∈ T i
    · exact ⟨∅, fun hn => (hn he).elim⟩
    · obtain ⟨C, hC⟩ := fundamental_cycle_of_reach ends (T i)
        (fun f _ => loopless f) (connected i) e he (loopless e)
      exact ⟨C, fun _ => hC⟩
  choose C hC using witnesses
  exact even_cover_of_fundamental_cycles ends T C disjoint
    (fun i e he => (hC i e he).1) (fun i e he => (hC i e he).2.1)
    (fun i e he => (hC i e he).2.2)

private theorem cut_eq_decide_map {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag) :
    cut ends edges U = edges.filter (fun i => ¬ ((ends i).map (fun v => decide (v ∈ U))).IsDiag) := by
  ext i
  simp only [cut, Finset.mem_filter]
  refine and_congr_right fun hi => ?_
  have hd := loopless i hi
  generalize ends i = z at hd ⊢
  induction z using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hd
    rw [one_endpoint_iff _ hab]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ha, hb]

private theorem map_edge_filter {E : Type*} (edges : Finset E)
    (p : E → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : edges => p e.val)).map (Function.Embedding.subtype _) =
      edges.filter p := by
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨j, hj⟩, hp, rfl⟩
    exact ⟨hj, hp⟩
  · rintro ⟨hi, hp⟩
    exact ⟨⟨i, hi⟩, hp, rfl⟩

/-- The upstream H2 conclusion follows from the partition-to-packing assertion. -/
private theorem alon_tarsi_h2_of_tree_packing
    (packing : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      (∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I), Function.Surjective part →
        2 * (Fintype.card I - 1) ≤
          (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) →
      ∃ T : Fin 2 → Finset E, Disjoint (T 0) (T 1) ∧
        ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      (∀ U : Finset V,
        let n := (Finset.univ.filter
          (fun e => ¬ ((ends e).map (fun v => decide (v ∈ U))).IsDiag)).card
        n ≠ 1 ∧ n ≠ 3) →
      ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  intro V E _ _ _ _ ends loopless forbidden
  classical
  have base (W : Type) [Fintype W] [DecidableEq W]
      (ends' : E → Sym2 W) (edges : Finset E)
      (loopless' : ∀ e ∈ edges, ¬ (ends' e).IsDiag)
      (four : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ → 4 ≤ (cut ends' edges U).card) :
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends' e), h e = 0 := by
    let endsOn : edges → Sym2 W := fun e => ends' e.val
    have ndOn (e : edges) : ¬ (endsOn e).IsDiag := loopless' e.val e.property
    obtain ⟨T, hd, hc⟩ := packing W edges endsOn ndOn (fun I _ _ part surj => by
      have bound := spanning_tree_partition_bound ends' edges part loopless' surj four
      have hmap := map_edge_filter edges (fun e => ¬ ((ends' e).map part).IsDiag)
      rw [← hmap, Finset.card_map] at bound
      exact bound)
    obtain ⟨lab, hne, hsum⟩ := (even_cover_iff_labels endsOn).mp
      (even_cover_of_disjoint_connected endsOn T ndOn hd hc)
    let h : E → Label := fun e => if he : e ∈ edges then lab ⟨e, he⟩ else 0
    refine ⟨h, fun e he => ?_, fun w => ?_⟩
    · simpa [h, he] using hne ⟨e, he⟩
    · rw [← map_edge_filter edges (fun i => w ∈ ends' i)]
      rw [Finset.sum_subtype_map_embedding (f := lab) (fun i _ => by simp [h, i.property])]
      exact hsum w
  apply (even_cover_iff_labels ends).mpr
  obtain ⟨h, hne, hp⟩ := labeling_of_large_cut_base
    (labeling_of_four_connected_base base) V ends Finset.univ (fun e _ => loopless e)
    (fun U => by
      rw [cut_eq_decide_map ends Finset.univ U (fun e _ => loopless e)]
      exact forbidden U)
  exact ⟨h, fun e => hne e (Finset.mem_univ e), hp⟩

/-- The vertex classes generated by the edges in Y. -/
private def EdgeComponents {V E : Type*} (ends : E → Sym2 V) (Y : Finset E) :=
  Quotient (Relation.EqvGen.setoid (edgeStep ends Y))

/-- The partition bound gives the numerical inequality for the union of two
graphic matroids, using vertex count minus component count as the rank. -/
private theorem packing_rank_lower_bound {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (Y : Finset E)
    (partitions : ∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I),
      Function.Surjective part → 2 * (Fintype.card I - 1) ≤
        (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) :
    2 * (Fintype.card V - 1) ≤
      2 * (Fintype.card V - Nat.card (EdgeComponents ends Y)) +
        (Finset.univ \ Y).card := by
  classical
  let I := EdgeComponents ends Y
  let part : V → I := Quotient.mk _
  have surj : Function.Surjective part := Quotient.mk_surjective
  let : Fintype I := Fintype.ofSurjective part surj
  have inside (e : E) (he : e ∈ Y) : ((ends e).map part).IsDiag := by
    generalize h : ends e = z
    induction z using Sym2.inductionOn with
    | hf a b =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact Quotient.sound (Relation.EqvGen.rel a b ⟨e, he, h⟩)
  have subset : (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag) ⊆
      Finset.univ \ Y := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hy =>
      (Finset.mem_filter.mp he).2 (inside e hy)⟩
  have crossing := (partitions I part surj).trans (Finset.card_le_card subset)
  have hc := Fintype.card_le_of_surjective part surj
  change 2 * (Fintype.card V - 1) ≤
    2 * (Fintype.card V - Nat.card I) + (Finset.univ \ Y).card
  rw [Nat.card_eq_fintype_card]
  omega

/-- The two-base packing condition can be consumed through intersection with
the dual matroid, with no separate matroid-union construction. -/
private theorem disjoint_bases_of_dual_intersection {E : Type*} [Finite E] (M : Matroid E)
    (lower : ∀ X ⊆ M.E, M.eRank + M.eRank ≤ M.eRk X + M.eRk X + (M.E \ X).encard)
    (witness : ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ M✶.Indep I ∧
      I.encard = M.eRk X + M✶.eRk (M.E \ X)) :
    ∃ B₁ B₂ : Set E, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ := by
  obtain ⟨I, X, hX, hI, hId, hcard⟩ := witness
  have dualRank := M.eRk_dual_add_eRank (M.E \ X) Set.sdiff_subset
  rw [Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hX] at dualRank
  have upper : M.eRank + M.eRank ≤ I.encard + M.eRank := by
    calc
      _ ≤ M.eRk X + M.eRk X + (M.E \ X).encard := lower X hX
      _ = I.encard + M.eRank := by rw [add_assoc, ← dualRank, ← add_assoc, ← hcard]
  have hrank : M.eRank ≤ I.encard :=
    (ENat.add_le_add_iff_right ((Matroid.eRank_ne_top_iff M).mpr inferInstance)).mp upper
  have hB : M.IsBase I := hI.isBase_of_eRk_ge (Set.toFinite _) (by rwa [hI.eRk_eq_encard])
  obtain ⟨B, hB', hdis⟩ := (Matroid.dual_indep_iff_exists hI.subset_ground).mp hId
  exact ⟨I, B, hB, hB', hdis⟩

open scoped Matroid
open Set ENat

private theorem delete_rank_eq_of_notMem {E : Type*} (M : Matroid E) {e : E}
    {X : Set E} (h : e ∉ X) : (M ＼ {e}).eRk X = M.eRk X := by
  obtain ⟨I, hI⟩ := (M ＼ {e}).exists_isBasis' X
  have hI' := Matroid.delete_isBasis'_iff.mp hI
  rw [sdiff_singleton_eq_self h] at hI'
  rw [hI.eRk_eq_encard, hI'.eRk_eq_encard]

private theorem contract_rank_add_one {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsNonloop e) (X : Set E) (hX : X ⊆ (M ／ {e}).E) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  obtain ⟨I, hI⟩ := (M ／ {e}).exists_isBasis X hX
  have hsingle : M.Indep ({e} : Set E) := Matroid.indep_singleton.mpr he
  have hJ := hsingle.union_isBasis_union_of_contract_isBasis hI
  have hnot : e ∉ I := by
    have hg := hI.indep.subset_ground
    rw [Matroid.contract_ground] at hg
    exact fun h => (hg h).2 (Set.mem_singleton e)
  rw [← Set.union_singleton, hJ.eRk_eq_encard, hI.eRk_eq_encard,
    Set.union_singleton, Set.encard_insert_of_notMem hnot, add_comm]

/-- The arithmetic rank interface used by the same-ground deletion–contraction proof. -/
private theorem intersection_rank_steps {E : Type*} (M : Matroid E) [M.RankFinite]
    {e : E} (he : M.IsNonloop e) {X Y : Set E}
    (hX : X ⊆ (M ／ {e}).E) (hY : e ∉ Y) :
    ((M ／ {e}).eRk X).toNat + 1 = (M.eRk (insert e X)).toNat ∧
    ((M ＼ {e}).eRk Y).toNat = (M.eRk Y).toNat := by
  have h := congrArg ENat.toNat (contract_rank_add_one M he X hX)
  have hfin : (M ／ {e}).eRk X ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr
    ((M ／ {e}).isRkFinite_set X)
  rw [ENat.toNat_add hfin (show (1 : ℕ∞) ≠ ⊤ by simp)] at h
  exact ⟨by simpa using h,
    congrArg ENat.toNat (delete_rank_eq_of_notMem M hY)⟩

private theorem nat_le_of_rank_sums {a b c d : ℕ∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h : a + b ≤ c + d) : a.toNat + b.toNat ≤ c.toNat + d.toNat := by
  have hn := ENat.toNat_le_toNat h (by simp [hc, hd])
  simpa only [ENat.toNat_add ha hb, ENat.toNat_add hc hd] using hn

private theorem intersection_rank_submod {E : Type*} (M : Matroid E) [M.RankFinite]
    (X Y : Set E) :
    (M.eRk (X ∩ Y)).toNat + (M.eRk (X ∪ Y)).toNat ≤
      (M.eRk X).toNat + (M.eRk Y).toNat := by
  have finiteRank (S : Set E) : M.eRk S ≠ ⊤ :=
    Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_set S)
  exact nat_le_of_rank_sums (finiteRank _) (finiteRank _) (finiteRank _) (finiteRank _)
    (M.eRk_submod X Y)

private theorem common_indep_rank_bound {E : Type*} {M N : Matroid E}
    {I : Set E} (hM : M.Indep I) (hN : N.Indep I) (X : Set E) :
    I.encard ≤ M.eRk X + N.eRk (N.E \ X) := by
  calc
    I.encard = ((I ∩ X) ∪ (I \ X)).encard := by rw [inter_union_sdiff]
    _ ≤ (I ∩ X).encard + (I \ X).encard := Set.encard_union_le _ _
    _ ≤ M.eRk X + N.eRk (N.E \ X) := by
      have hleft := hM.subset (show I ∩ X ⊆ I from inter_subset_left)
      have hright := hN.subset (show I \ X ⊆ I from sdiff_subset)
      rw [← hleft.eRk_eq_encard, ← hright.eRk_eq_encard]
      exact add_le_add (M.eRk_mono inter_subset_right)
        (N.eRk_mono fun x hx => ⟨hN.subset_ground hx.1, hx.2⟩)

/-- If there is no shared nonloop, the partition into loops of the first
matroid and the remaining ground elements certifies the empty witness. -/
private theorem intersection_witness_of_no_common_nonloop {E : Type*}
    (M N : Matroid E) (hground : M.E = N.E)
    (hloop : ∀ e ∈ M.E, M.IsLoop e ∨ N.IsLoop e) :
    ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ N.Indep I ∧
      I.encard = M.eRk X + N.eRk (N.E \ X) := by
  have hX : M.loops ⊆ M.E := M.closure_subset_ground _
  have hN : N.E \ M.loops ⊆ N.loops := by
    intro e he
    exact (hloop e (hground.symm ▸ he.1)).resolve_left he.2
  refine ⟨∅, M.loops, hX, M.empty_indep, N.empty_indep, ?_⟩
  rw [(Matroid.eRk_eq_zero_iff hX).mpr Subset.rfl,
    (Matroid.eRk_eq_zero_iff sdiff_subset).mpr hN]
  simp

/-- Submodularity uncrosses the deletion and contraction partitions. -/
private theorem intersection_uncross {E : Type*} (M N : Matroid E)
    [M.RankFinite] [N.RankFinite] {e : E} {C D : Set E}
    (heC : e ∉ C) (heD : e ∉ D) :
    (M.eRk (C ∩ D)).toNat + (N.eRk (N.E \ (C ∩ D))).toNat +
      ((M.eRk (insert e (C ∪ D))).toNat +
        (N.eRk (N.E \ insert e (C ∪ D))).toNat) ≤
    (M.eRk D).toNat + (N.eRk (N.E \ insert e D)).toNat +
      ((M.eRk (insert e C)).toNat + (N.eRk (N.E \ C)).toNat) := by
  have hM := intersection_rank_submod M (insert e C) D
  rw [insert_inter_of_notMem heD, insert_union] at hM
  have hN := intersection_rank_submod N (N.E \ C) (N.E \ insert e D)
  have hInter : (N.E \ C) ∩ (N.E \ insert e D) =
      N.E \ insert e (C ∪ D) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]
    tauto
  have hUnion : (N.E \ C) ∪ (N.E \ insert e D) =
      N.E \ (C ∩ D) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]
    by_cases h : x = e
    · subst x
      simp [heC]
    · simp only [h, false_or]
      tauto
  rw [hInter, hUnion] at hN
  omega

/-- Same-ground finite matroid intersection, by deletion and contraction.
The rank comparison follows Nelson's intersection argument. -/
private theorem finite_intersection_witness {E : Type*} [Finite E]
    (M N : Matroid E) (hground : M.E = N.E) :
    ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ N.Indep I ∧
      I.encard = M.eRk X + N.eRk (N.E \ X) := by
  classical
  by_cases hloop : ∀ e ∈ M.E, M.IsLoop e ∨ N.IsLoop e
  · exact intersection_witness_of_no_common_nonloop M N hground hloop
  push Not at hloop
  obtain ⟨e, he, heM, heN⟩ := hloop
  have he' : e ∈ N.E := hground ▸ he
  have nm := (Matroid.not_isLoop_iff he).mp heM
  have nn := (Matroid.not_isLoop_iff he').mp heN
  have hdlt : (M ＼ {e}).E.ncard < M.E.ncard := by
    rw [Matroid.delete_ground]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    exact ssubset_of_subset_of_ne sdiff_subset (fun h => (show e ∉ M.E \ {e} by simp) (h.symm ▸ he))
  have hclt : (M ／ {e}).E.ncard < M.E.ncard := by
    simpa only [Matroid.contract_ground, Matroid.delete_ground] using hdlt
  obtain ⟨Id, D, hD, hdM, hdN, hd⟩ :=
    finite_intersection_witness (M ＼ {e}) (N ＼ {e}) (by simp [hground])
  obtain ⟨Ic, C, hC, hcM, hcN, hc⟩ :=
    finite_intersection_witness (M ／ {e}) (N ／ {e}) (by simp [hground])
  have cM := nm.contractElem_indep_iff.mp hcM
  have cN := nn.contractElem_indep_iff.mp hcN
  have hCs : C ⊆ M.E \ {e} := by simpa only [Matroid.contract_ground] using hC
  have hDs : D ⊆ M.E \ {e} := by simpa only [Matroid.delete_ground] using hD
  have hCsub := hCs.trans sdiff_subset
  have hDsub := hDs.trans sdiff_subset
  have heC : e ∉ C := fun h => (hCs h).2 (mem_singleton e)
  have heD : e ∉ D := fun h => (hDs h).2 (mem_singleton e)
  have deleteCompl : (N ＼ {e}).E \ D = N.E \ insert e D := by
    ext x
    simp only [Matroid.delete_ground, mem_sdiff, mem_singleton_iff, mem_insert_iff]
    tauto
  have contractCompl : insert e ((N ／ {e}).E \ C) = N.E \ C := by
    ext x
    simp only [Matroid.contract_ground, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases h : x = e
    · subst x
      simp [he', heC]
    · simp [h]
  have finiteRank (P : Matroid E) (S : Set E) : P.eRk S ≠ ⊤ :=
    Matroid.eRk_ne_top_iff.mpr (P.isRkFinite_set S)
  have hdNat := congrArg ENat.toNat hd
  rw [ENat.toNat_add (finiteRank _ _) (finiteRank _ _), deleteCompl,
    delete_rank_eq_of_notMem M heD, delete_rank_eq_of_notMem N (by simp)] at hdNat
  have hcNat := congrArg ENat.toNat hc
  rw [ENat.toNat_add (finiteRank _ _) (finiteRank _ _)] at hcNat
  have hcRankM := (intersection_rank_steps M nm hC heC).1
  have hcRankN := (intersection_rank_steps N nn
    (show (N ／ {e}).E \ C ⊆ (N ／ {e}).E from sdiff_subset) heC).1
  rw [contractCompl] at hcRankN
  by_contra hn
  have strict (I X : Set E) (hX : X ⊆ M.E) (hiM : M.Indep I) (hiN : N.Indep I) :
      I.encard.toNat < (M.eRk X).toNat + (N.eRk (N.E \ X)).toNat := by
    have hle := common_indep_rank_bound hiM hiN X
    have hne : I.encard ≠ M.eRk X + N.eRk (N.E \ X) :=
      fun h => hn ⟨I, X, hX, hiM, hiN, h⟩
    have hfin : M.eRk X + N.eRk (N.E \ X) ≠ ⊤ :=
      by simp [finiteRank]
    have hI : I.encard ≠ ⊤ := encard_ne_top_iff.mpr (Set.toFinite _)
    have hlt := lt_of_le_of_ne (ENat.toNat_le_toNat hle hfin) (fun h => hne (by
      have hc := congrArg (fun n : ℕ => (n : ℕ∞)) h
      simpa only [ENat.natCast_toNat hI, ENat.natCast_toNat hfin] using hc))
    simpa only [ENat.toNat_add (finiteRank _ _) (finiteRank _ _)] using hlt
  have sd := strict Id (C ∩ D) (inter_subset_left.trans hCsub) hdM.of_delete hdN.of_delete
  have sc := strict (insert e Ic) (insert e (C ∪ D))
    (insert_subset he (union_subset hCsub hDsub)) cM.2 cN.2
  rw [encard_insert_of_notMem cM.1, ENat.toNat_add (encard_ne_top_iff.mpr (Set.toFinite _)) (by simp)] at sc
  simp only [ENat.toNat_one] at sc
  have hu := intersection_uncross M N heC heD
  omega
termination_by M.E.ncard

private theorem disjoint_bases_of_rank_lower_bound {E : Type*} [Finite E] (M : Matroid E)
    (lower : ∀ X ⊆ M.E, M.eRank + M.eRank ≤ M.eRk X + M.eRk X + (M.E \ X).encard) :
    ∃ B₁ B₂ : Set E, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ := by
  apply disjoint_bases_of_dual_intersection M lower
  simpa using finite_intersection_witness M M✶ (by simp)

private noncomputable def vertexVector {V : Type*} [DecidableEq V] (x : V) : V → ℚ :=
  Pi.single x 1

private noncomputable def edgeVector {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (e : E) : V → ℚ :=
  vertexVector (ends e).out.1 - vertexVector (ends e).out.2

private theorem edgeVector_eq_or_neg {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {e : E} {x y : V} (h : ends e = s(x, y)) :
    edgeVector ends e = vertexVector x - vertexVector y ∨
      edgeVector ends e = -(vertexVector x - vertexVector y) := by
  have hp : s((ends e).out.1, (ends e).out.2) = s(x, y) := (ends e).out_eq.trans h
  rcases (Sym2.mk_eq_mk_iff (p := (ends e).out) (q := (x, y))).mp hp with he | he
  · exact Or.inl (by simp [edgeVector, he])
  · exact Or.inr (by simp [edgeVector, he])

/-- An incidence difference is in the edge span precisely when its endpoints
belong to the same component. Edge identities remain distinct in the family. -/
private theorem incidence_span_iff_component {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (Y : Finset E) (x y : V) :
    vertexVector x - vertexVector y ∈ Submodule.span ℚ (edgeVector ends '' (Y : Set E)) ↔
      (Quotient.mk _ x : EdgeComponents ends Y) = Quotient.mk _ y := by
  classical
  let S := Submodule.span ℚ (edgeVector ends '' (Y : Set E))
  let part : V → EdgeComponents ends Y := Quotient.mk _
  change vertexVector x - vertexVector y ∈ S ↔ part x = part y
  constructor
  · intro hm
    by_contra hxy
    let L : (V → ℚ) →ₗ[ℚ] ℚ :=
      ∑ v ∈ Finset.univ.filter (fun v => part v = part x), LinearMap.proj v
    have eval (z : V) : L (vertexVector z) = if part z = part x then 1 else 0 := by
      simp [L, vertexVector, Pi.single_apply, Finset.sum_ite_eq']
    have hker : S ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      have hh : ends e = s((ends e).out.1, (ends e).out.2) := (ends e).out_eq.symm
      have hpart : part (ends e).out.1 = part (ends e).out.2 :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, hh⟩)
      simp [LinearMap.mem_ker, edgeVector, eval, hpart]
    have hz := LinearMap.mem_ker.mp (hker hm)
    simp [eval, Ne.symm hxy] at hz
  · intro h
    change (Quotient.mk _ x : EdgeComponents ends Y) = Quotient.mk _ y at h
    have hr : Relation.EqvGen (edgeStep ends Y) x y := Quotient.exact h
    clear h
    induction hr with
    | rel a b hab =>
      obtain ⟨e, he, hend⟩ := hab
      have hm : edgeVector ends e ∈ S := Submodule.subset_span ⟨e, he, rfl⟩
      rcases edgeVector_eq_or_neg hend with hpos | hneg
      · rwa [hpos] at hm
      · simpa [hneg] using S.neg_mem hm
    | refl a => simp
    | symm a b _ ih => simpa using S.neg_mem ih
    | trans a b c _ _ ih₁ ih₂ =>
      convert S.add_mem ih₁ ih₂ using 1
      abel

private theorem incidence_span_finrank {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (Y : Finset E) :
    Module.finrank ℚ (Submodule.span ℚ (edgeVector ends '' (Y : Set E))) =
      Fintype.card V - Nat.card (EdgeComponents ends Y) := by
  classical
  let C := EdgeComponents ends Y
  let part : V → C := Quotient.mk _
  obtain ⟨root, hr⟩ := (show Function.Surjective part from Quotient.mk_surjective).hasRightInverse
  let R := Set.range root
  let W := {v : V // v ∉ R}
  let b : W → V → ℚ := fun v => vertexVector v.val - vertexVector (root (part v.val))
  let restrict : (V → ℚ) →ₗ[ℚ] (W → ℚ) :=
    LinearMap.pi fun w => LinearMap.proj w.val
  have hb : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp restrict
    convert Pi.linearIndependent_single_one W ℚ using 1
    ext v w
    have hn : w.val ≠ root (part v.val) := fun h => w.property ⟨_, h.symm⟩
    have he : w.val = v.val ↔ w = v := Subtype.ext_iff.symm
    simp [restrict, b, vertexVector, Pi.single_apply, hn, he, eq_comm]
  have hspan : Submodule.span ℚ (Set.range b) =
      Submodule.span ℚ (edgeVector ends '' (Y : Set E)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      exact (incidence_span_iff_component ends Y _ _).mpr (hr (part v.val)).symm
    · let S := Submodule.span ℚ (Set.range b)
      have hd (v : V) : vertexVector v - vertexVector (root (part v)) ∈ S := by
        by_cases hv : v ∈ R
        · obtain ⟨c, rfl⟩ := hv
          simp [hr c]
        · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      let x := (ends e).out.1
      let y := (ends e).out.2
      have hxy : part x = part y :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, (ends e).out_eq.symm⟩)
      change vertexVector x - vertexVector y ∈ S
      have hm := S.sub_mem (hd x) (hd y)
      rw [hxy] at hm
      convert hm using 1
      abel
  let : Fintype C := Fintype.ofSurjective part Quotient.mk_surjective
  let : Fintype R := Fintype.ofFinite R
  let : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card R = Fintype.card C :=
    Fintype.card_congr (Equiv.ofInjective root hr.injective).symm
  rw [← hspan, finrank_span_eq_card hb, Nat.card_eq_fintype_card]
  change Fintype.card {v : V // ¬v ∈ R} = _
  rw [Fintype.card_subtype_compl, hcard]

private theorem independent_family_finrank {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] {f : E → W} {I : Set E}
    (hI : LinearIndepOn ℚ f I) :
    Module.finrank ℚ (Submodule.span ℚ (f '' I)) = I.ncard := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hr : Set.range (fun i : I => f i) = f '' I := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  rw [← hr, finrank_span_eq_card hI, Set.ncard_def, ← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]

private noncomputable def vectorFamilyMatroid {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (f : E → W) : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite Set.univ) (LinearIndepOn ℚ f)
    (by simp) (by intro I J h hsub; exact h.mono hsub) (by
      intro I J hI hJ hlt
      by_contra! h
      have hspan : Submodule.span ℚ (f '' J) ≤ Submodule.span ℚ (f '' I) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e, he, rfl⟩
        by_cases hei : e ∈ I
        · exact Submodule.subset_span ⟨e, hei, rfl⟩
        · by_contra hn
          exact h e he hei ((linearIndepOn_insert hei).mpr ⟨hI, hn⟩)
      have hd := Submodule.finrank_mono hspan
      rw [independent_family_finrank hI, independent_family_finrank hJ] at hd
      omega)
    (by intro I _; exact Set.subset_univ I)).matroid

private theorem vectorFamilyMatroid_rank {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (f : E → W) (X : Set E) :
    (vectorFamilyMatroid f).eRk X = (Module.finrank ℚ (Submodule.span ℚ (f '' X)) : ℕ∞) := by
  obtain ⟨I, hI⟩ := (vectorFamilyMatroid f).exists_isBasis' X
  have hIX := hI.subset
  have hl : LinearIndepOn ℚ f I := hI.indep
  have hs : Submodule.span ℚ (f '' X) = Submodule.span ℚ (f '' I) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono hIX))
    rintro _ ⟨e, he, rfl⟩
    by_cases hei : e ∈ I
    · exact Submodule.subset_span ⟨e, hei, rfl⟩
    · by_contra hn
      have hind : (vectorFamilyMatroid f).Indep (insert e I) :=
        (linearIndepOn_insert hei).mpr ⟨hl, hn⟩
      exact hei (hI.eq_of_subset_indep hind (subset_insert _ _) (insert_subset he hIX) ▸
        mem_insert e I)
  rw [hI.eRk_eq_encard, hs, independent_family_finrank hl, Set.Finite.cast_ncard_eq (Set.toFinite I)]

private theorem tree_packing_of_partitions (V E : Type)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V)
    (partitions : ∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I),
      Function.Surjective part → 2 * (Fintype.card I - 1) ≤
        (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) :
    ∃ T : Fin 2 → Finset E, Disjoint (T 0) (T 1) ∧
      ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y := by
  classical
  let M := vectorFamilyMatroid (edgeVector ends)
  let C := EdgeComponents ends (Finset.univ : Finset E)
  let part : V → C := Quotient.mk _
  have surj : Function.Surjective part := Quotient.mk_surjective
  let : Fintype C := Fintype.ofSurjective part surj
  have inside (e : E) : ((ends e).map part).IsDiag := by
    have hh := (ends e).out_eq
    have hhmap : (ends e).map part = s(part (ends e).out.1, part (ends e).out.2) :=
      congrArg (Sym2.map part) hh.symm
    rw [hhmap, Sym2.mk_isDiag_iff]
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, Finset.mem_univ _, hh.symm⟩)
  have hc : Fintype.card C ≤ 1 := by
    have h := partitions C part surj
    simp [inside] at h
    omega
  have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hc
  have hRank : M.eRank = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
    rw [Matroid.eRank_def]
    change (vectorFamilyMatroid (edgeVector ends)).eRk Set.univ = _
    rw [vectorFamilyMatroid_rank, ← Finset.coe_univ, incidence_span_finrank,
      Nat.card_eq_fintype_card]
    congr 1
    by_cases h : Nonempty V
    · have : Nonempty C := ⟨part (Classical.choice h)⟩
      have hp : 0 < Fintype.card C := Fintype.card_pos
      change Fintype.card V - Fintype.card C = Fintype.card V - 1
      omega
    · have : IsEmpty V := not_nonempty_iff.mp h
      simp
  have hY (Y : Finset E) : M.eRk (Y : Set E) =
      ((Fintype.card V - Nat.card (EdgeComponents ends Y) : ℕ) : ℕ∞) := by
    exact (vectorFamilyMatroid_rank _ _).trans (congrArg (fun n : ℕ => (n : ℕ∞))
      (incidence_span_finrank ends Y))
  obtain ⟨B, D, hB, hD, hdis⟩ := disjoint_bases_of_rank_lower_bound M (by
    intro X _
    let Y := X.toFinset
    have hYX : (Y : Set E) = X := Set.coe_toFinset X
    have hg : M.E = Set.univ := rfl
    rw [hRank, ← hYX, hY, hg, ← Finset.coe_univ, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show
      (Fintype.card V - 1) + (Fintype.card V - 1) ≤
        (Fintype.card V - Nat.card (EdgeComponents ends Y)) +
          (Fintype.card V - Nat.card (EdgeComponents ends Y)) + (Finset.univ \ Y).card by
      simpa only [two_mul] using packing_rank_lower_bound ends Y partitions))
  have connected (I : Set E) (hI : M.IsBase I) (x y : V) :
      Relation.ReflTransGen (edgeStep ends I.toFinset) x y := by
    have hr := hI.eRk_eq_eRank
    rw [← M.eRk_eq_eRank (Set.subset_univ M.E)] at hr
    change (vectorFamilyMatroid (edgeVector ends)).eRk I =
      (vectorFamilyMatroid (edgeVector ends)).eRk Set.univ at hr
    rw [vectorFamilyMatroid_rank, vectorFamilyMatroid_rank] at hr
    have hs := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono (Set.subset_univ I))) (by exact_mod_cast hr)
    have hm := (incidence_span_iff_component ends Finset.univ x y).mpr
      (show part x = part y from Subsingleton.elim _ _)
    rw [Finset.coe_univ, ← hs, ← Set.coe_toFinset I] at hm
    have heq := (incidence_span_iff_component ends I.toFinset x y).mp hm
    have hr' : Relation.EqvGen (edgeStep ends I.toFinset) x y := Quotient.exact heq
    clear heq hm
    induction hr' with
    | rel a b h => exact Relation.ReflTransGen.single h
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih =>
      have : Std.Symm (edgeStep ends I.toFinset) := ⟨by
        rintro u v ⟨e, he, hend⟩
        exact ⟨e, he, hend.trans Sym2.eq_swap⟩⟩
      exact Std.Symm.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨![B.toFinset, D.toFinset], ?_, ?_⟩
  · simpa [← Finset.disjoint_coe] using hdis
  · intro i
    fin_cases i
    · exact connected B hB
    · exact connected D hD

private theorem alon_tarsi_h2 : type_of% (alon_tarsi_h2_of_tree_packing
    (fun V E _ _ _ _ ends _ => tree_packing_of_partitions V E ends)) := alon_tarsi_h2_of_tree_packing
  (fun V E _ _ _ _ ends _ => tree_packing_of_partitions V E ends)

end OMA.AlonTarsi

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H2 :=
  by
    intro V E _ _ _ _ ends loopless forbidden
    apply OMA.AlonTarsi.alon_tarsi_h2 V E ends loopless
    intro U
    have transfer (n m : ℕ) (h : n = m) (hm : m ≠ 1 ∧ m ≠ 3) : n ≠ 1 ∧ n ≠ 3 := by
      rwa [h]
    refine transfer _ _ ?_ (forbidden U)
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter]
    rfl
