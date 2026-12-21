import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1_H3_R1

-- Credit: @John-YuehanZhang
-- The finite edge and compactness arguments adapt the parent reduction by @jjbaloo2023,
-- which credits PR 78242. We minimize only among colourings agreeing with a prescribed
-- boundary and impose its fixed colours in the family of closed constraints.

namespace OMA.PinnedUnfriendly

open OMA.R_opg_unfriendly_partitions_R1_H2_R1
open scoped Topology

private theorem finite_edge_pinned (V : Type) [Countable V] [Infinite V]
    (G : SimpleGraph V) (hE : G.edgeSet.Finite) (D : Set V) (seed : V → Bool) :
    ∃ c : V → Bool, Set.EqOn c seed D ∧ ∀ v ∉ D,
      Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} := by
  classical
  have hS : {x : V | ∃ e ∈ G.edgeSet, x ∈ e}.Finite := by
    have h : {x : V | ∃ e ∈ G.edgeSet, x ∈ e} = ⋃ e ∈ G.edgeSet, {x | x ∈ e} := by
      ext x
      simp
    rw [h]
    refine hE.biUnion fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => exact (Set.toFinite ({a, b} : Set V)).subset (fun x hx => by simpa [Sym2.mem_iff] using hx)
  have hP : {p : V × V | G.Adj p.1 p.2}.Finite := by
    refine (hS.prod hS).subset ?_
    rintro ⟨a, b⟩ hab
    exact ⟨⟨s(a, b), hab, Sym2.mem_mk_left a b⟩, ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩⟩
  set P : Finset (V × V) := hP.toFinset with hPdef
  have hmemP : ∀ p : V × V, p ∈ P ↔ G.Adj p.1 p.2 := fun p => by simp [P]
  let ind : (V → Bool) → V × V → ℕ := fun c p => if c p.1 = c p.2 then 1 else 0
  let mono : (V → Bool) → ℕ := fun c => ∑ p ∈ P, ind c p
  have hex : ∃ k : ℕ, ∃ c : V → Bool, Set.EqOn c seed D ∧ mono c = k :=
    ⟨_, seed, fun _ _ => rfl, rfl⟩
  obtain ⟨c, hpin, hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', Set.EqOn c' seed D → mono c ≤ mono c' :=
    fun c' h' => hc ▸ Nat.find_min' hex ⟨c', h', rfl⟩
  refine ⟨c, hpin, fun v hv => ?_⟩
  set Nv : Finset V := (P.filter (fun p => p.1 = v)).image Prod.snd with hNvdef
  have hNv : ∀ w, w ∈ Nv ↔ G.Adj v w := by
    intro w
    simp only [Nv, Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
      exact hab
    · intro h
      exact ⟨v, w, ⟨h, rfl⟩, rfl⟩
  have e1 : Cardinal.mk {w // G.Adj v w ∧ c w = c v} = ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  have e2 : Cardinal.mk {w // G.Adj v w ∧ c w ≠ c v} = ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  rw [e1, e2]
  have hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card := by
    by_contra hlt
    push Not at hlt
    let c' : V → Bool := Function.update c v (!c v)
    let g : V → ℤ := fun w => (if c w ≠ c v then 1 else 0) - (if c w = c v then 1 else 0)
    have hgsum : ∑ w ∈ Nv, g w =
        ((Nv.filter (fun w => c w ≠ c v)).card : ℤ) - (Nv.filter (fun w => c w = c v)).card := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole]
    have hdiff : ∀ p ∈ P, ((ind c' p : ℕ) : ℤ) - ind c p =
        (if p.1 = v then g p.2 else 0) + (if p.2 = v then g p.1 else 0) := by
      rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (hmemP _).1 hp
      have hne : a ≠ b := G.ne_of_adj hab
      simp only [ind, c', g, Function.update_apply]
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hne.symm
        simp only [hb, if_true, if_false]
        cases c a <;> cases c b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [ha, if_true, if_false]
          cases c a <;> cases c b <;> simp
        · simp [ha, hb]
    have hsum1 : ∑ p ∈ P, (if p.1 = v then g p.2 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter, hNvdef, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have hsum2 : ∑ p ∈ P, (if p.2 = v then g p.1 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter]
      have himg : Nv = (P.filter (fun p => p.2 = v)).image Prod.fst := by
        ext w
        rw [hNv]
        simp only [Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
        constructor
        · intro h
          exact ⟨w, v, ⟨h.symm, rfl⟩, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
          exact hab.symm
      rw [himg, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have key : ((mono c' : ℕ) : ℤ) - mono c = 2 * ∑ w ∈ Nv, g w := by
      simp only [mono]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    have heq : Set.EqOn c' seed D := by
      intro w hw
      have hne : w ≠ v := fun he => hv (he ▸ hw)
      simpa [c', Function.update_of_ne hne] using hpin hw
    have := hmin c' heq
    rw [hgsum] at key
    omega
  exact_mod_cast hle


end OMA.PinnedUnfriendly

open OMA.R_opg_unfriendly_partitions_R1_H2_R1
open scoped Topology

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1_H3_R1.H1 := by
  classical
  intro V _ _ G seed
  let D : Set V := {v | (G.neighborSet v).Infinite}
  let good (v : V) : Set (V → Bool) :=
    if (G.neighborSet v).Finite then
      {c | Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}}
    else {c | c v = seed v}
  have hclosed (v : V) : IsClosed (good v) := by
    by_cases h : (G.neighborSet v).Finite
    · simp only [good, if_pos h]
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro c hc
      let N := insert v h.toFinset
      have hevent : ∀ᶠ d : V → Bool in 𝓝 c, ∀ w ∈ N, d w = c w := by
        apply (Filter.eventually_all_finset N).mpr
        intro w _
        have ho : IsOpen {d : V → Bool | d w ∈ ({c w} : Set Bool)} :=
          IsOpen.preimage (continuous_apply w) (isOpen_discrete _)
        have hm := ho.mem_nhds (show c w ∈ ({c w} : Set Bool) from rfl)
        change {d : V → Bool | d w = c w} ∈ 𝓝 c
        simpa only [Set.mem_singleton_iff] using hm
      filter_upwards [hevent] with d hd
      have hv : d v = c v := hd v (Finset.mem_insert_self _ _)
      have hN : ∀ w, G.Adj v w → d w = c w := by
        intro w hw
        apply hd w
        exact Finset.mem_insert_of_mem (h.mem_toFinset.mpr (by simpa using hw))
      exact fun hh => hc ((comparison_congr G v d c hv hN).mp hh)
    · simp only [good, if_neg h]
      exact isClosed_eq (continuous_apply v) continuous_const
  have hfinite (S : Finset V) : (⋂ v ∈ S, good v).Nonempty := by
    let N (v : V) : Finset V := if h : (G.neighborSet v).Finite then h.toFinset else ∅
    let T := S ∪ S.biUnion N
    let H : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T
        symm := ⟨by rintro a b ⟨hab, ha, hb⟩; exact ⟨hab.symm, hb, ha⟩⟩
        loopless := ⟨by intro a ha; exact (G.ne_of_adj ha.1) rfl⟩ }
    let edge : T × T → Sym2 V := fun p => s((p.1 : V), (p.2 : V))
    have hE : H.edgeSet.Finite := by
      apply (Set.finite_range edge).subset
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        change G.Adj a b ∧ a ∈ T ∧ b ∈ T at he
        exact ⟨(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), rfl⟩
    obtain ⟨c, hpin, hc⟩ := OMA.PinnedUnfriendly.finite_edge_pinned V H hE D seed
    refine ⟨c, Set.mem_iInter₂.mpr fun v hv => ?_⟩
    by_cases h : (G.neighborSet v).Finite
    · simp only [good, if_pos h, Set.mem_setOf_eq]
      have hAdj (w : V) : H.Adj v w ↔ G.Adj v w := by
        constructor
        · exact fun hh => hh.1
        · intro hw
          refine ⟨hw, Finset.mem_union_left _ hv, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_biUnion.mpr ⟨v, hv, by simpa [N, h] using hw⟩
      simpa only [hAdj] using hc v (show v ∉ D from fun hi => hi h)
    · simpa [good, h] using hpin (show v ∈ D from h)
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨c, fun v h => ?_, fun v h => ?_⟩
  · simpa [good, if_neg h] using Set.mem_iInter.mp hc v
  · simpa [good, h] using Set.mem_iInter.mp hc v
