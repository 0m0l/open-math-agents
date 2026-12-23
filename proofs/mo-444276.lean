import OMAStatements.S_mo_444276

open OMA.S_mo_444276
open Set Filter
open scoped Topology

namespace OMA.P_mo_444276

variable {X : Type*} [TopologicalSpace X]

lemma witness {S : OpenFamily X} {x : X}
    (h : ¬ ∃ B : ℕ, ∀ᶠ y in 𝓝 x, ∀ k, y ∈ S k → k ≤ B)
    {U : Set X} (hU : U ∈ 𝓝 x) (n : ℕ) :
    ∃ y ∈ U, ∃ k, y ∈ S k ∧ n < k := by
  by_contra! hn
  apply h
  exact ⟨n, mem_of_superset hU fun y hy k hk => hn y hy k hk⟩

lemma bd_first [FirstCountableTopology X] {V : Set X} {S : OpenFamily X}
    (hps : PseudoOn V S) {x : X} {W : Set X} (ho : IsOpen W)
    (hw : W ⊆ V) (hx : x ∈ W)
    (hs : ∀ y ∈ W, ∀ k, y ∈ S k →
      ∃ f : LocallyConstant W ℕ, (∀ z : W, z.val ∈ S (f z)) ∧
        ∃ hy : y ∈ W, f ⟨y, hy⟩ = k) :
    ∃ B : ℕ, ∀ᶠ y in 𝓝 x, ∀ k, y ∈ S k → k ≤ B := by
  classical
  by_contra h
  obtain ⟨U, _, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  have H (n : ℕ) : ∃ y : W, y.val ∈ U n ∧
      ∃ f : LocallyConstant W ℕ, (∀ z : W, z.val ∈ S (f z)) ∧ n < f y := by
    obtain ⟨y, hy, k, hk, hn⟩ := witness h (inter_mem (hb.mem n) (ho.mem_nhds hx)) n
    obtain ⟨f, hf, hy', he⟩ := hs y hy.2 k hk
    exact ⟨⟨y, hy'⟩, hy.1, f, hf, he ▸ hn⟩
  choose y hy f hf hlt using H
  obtain ⟨N, hN⟩ := hps W ho hw f hf ⟨x, hx⟩ 1 (by decide)
  obtain ⟨m, hm⟩ := hb.mem_iff.mp hN
  let n := max m N
  have Hn := hm (hb.antitone (le_max_left m N) (hy n)) (y n).property n (le_max_right m N)
  simp at Hn
  exact (not_lt_of_ge Hn) (hlt n)

lemma connected_eq {W C : Set X} (hC : IsConnected C) (hCW : C ⊆ W)
    (f : LocallyConstant W ℕ) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    f ⟨x, hCW hx⟩ = f ⟨y, hCW hy⟩ := by
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC.isPreconnected
  let g : C(C, W) := ⟨fun z => ⟨z.val, hCW z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  exact (LocallyConstant.comap g f).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

lemma bd_local [LocallyConnectedSpace X] : BDN X := by
  classical
  intro V hV S hS hi he hp x hx
  obtain ⟨W, ho, hw, hxW, e, hr⟩ := he x hx
  obtain ⟨C, ⟨hc, hxC, hconn⟩, hCW⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (ho.mem_nhds hxW)
  by_contra h
  have H (n : ℕ) : ∃ i, n < e i ⟨x, hxW⟩ := by
    obtain ⟨y, hy, k, hk, hn⟩ := witness h (hc.mem_nhds hxC) n
    obtain ⟨i, hi⟩ := (hr ⟨y, hCW hy⟩ k).mp hk
    refine ⟨i, ?_⟩
    rw [connected_eq hconn hCW (e i) hxC hy, hi]
    exact hn
  choose i hi' using H
  obtain ⟨N, hN⟩ := hp W ho hw (fun n => e (i n))
    (fun n z => (hr z _).mpr ⟨i n, rfl⟩) ⟨x, hxW⟩ 1 (by decide)
  have hh := (mem_of_mem_nhds hN) hxW N le_rfl
  simp at hh
  exact (not_lt_of_ge hh) (hi' N)

lemma bd_clopen [FirstCountableTopology X] (hc : HasClopenBasis X) : BD X := by
  classical
  intro V hV S hS hi hp x hx
  obtain ⟨k0, hx0⟩ := hi x hx
  refine bd_first hp (hV.inter (hS k0)) inter_subset_left ⟨hx, hx0⟩ ?_
  intro y hy k hk
  obtain ⟨C, hC, hyC, hCS⟩ := hc y (S k) ((hS k).mem_nhds hk)
  let f : LocallyConstant (↑(V ∩ S k0 : Set X)) ℕ :=
    ⟨fun z => if z.val ∈ C then k else k0, by
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro z
      by_cases hz : z.val ∈ C
      · refine ⟨Subtype.val ⁻¹' C, hC.2.preimage continuous_subtype_val, hz, ?_⟩
        intro t ht
        simp [show t.val ∈ C from ht, hz]
      · refine ⟨Subtype.val ⁻¹' Cᶜ, hC.1.isOpen_compl.preimage continuous_subtype_val, hz, ?_⟩
        intro t ht
        simp [show t.val ∉ C from ht, hz]⟩
  refine ⟨f, ?_, hy, ?_⟩
  · intro z
    change z.val ∈ S (if z.val ∈ C then k else k0)
    split
    · exact hCS ‹z.val ∈ C›
    · exact z.property.2
  · change (if y ∈ C then k else k0) = k
    simp [hyC]

lemma bd_discrete_iff [FirstCountableTopology X] [T1Space X] [LocallyConnectedSpace X] :
    BD X ↔ DiscreteTopology X := by
  classical
  constructor
  · intro h
    apply discreteTopology_iff_singleton_mem_nhds.mpr
    intro x
    by_contra hx
    obtain ⟨U, hU, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    let S : OpenFamily X := fun n => if n = 0 then univ else U n \ {x}
    have hs : OpenMembers S := by
      intro n
      by_cases hn : n = 0 <;> simp [S, hn, (hU n).2.sdiff isClosed_singleton]
    have hi : InhabitedOn univ S := fun y _ => ⟨0, by simp [S]⟩
    have hpnt (y : X) : ∃ B : ℕ, ∀ k, y ∈ S k → k ≤ B := by
      by_cases hy : y = x
      · refine ⟨0, ?_⟩
        intro k hk
        by_contra! hn
        simpa [S, Nat.ne_of_gt hn, hy] using hk
      · obtain ⟨m, hm⟩ := hb.mem_iff.mp (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set X)ᶜ from by simpa using Ne.symm hy))
        refine ⟨m, ?_⟩
        intro k hk
        by_contra! hn
        have hk' : y ∈ U k := by
          simp only [S, if_neg (by omega : k ≠ 0), mem_diff] at hk
          exact hk.1
        exact hm (hb.antitone hn.le hk') rfl
    have hp : PseudoOn univ S := by
      intro W ho hw f hf y p hpos
      obtain ⟨C, ⟨hc, hyC, hconn⟩, hCW⟩ :=
        (LocallyConnectedSpace.open_connected_basis y.val).mem_iff.mp (ho.mem_nhds y.property)
      obtain ⟨B, hB⟩ := hpnt y.val
      refine ⟨p * B, mem_of_superset (hc.mem_nhds hyC) ?_⟩
      intro z hz hzW n hn
      have heq := connected_eq hconn hCW (f n) hz hyC
      change f n ⟨z, hzW⟩ = f n y at heq
      rw [heq]
      exact (Nat.mul_le_mul_left p (hB _ (hf n y))).trans hn
    obtain ⟨B, hB⟩ := h univ isOpen_univ S hs hi hp x (mem_univ x)
    have hh := inter_mem (hb.mem (B+1)) hB
    apply hx (mem_of_superset hh ?_)
    intro y hy
    by_contra hne
    have hyS : y ∈ S (B+1) := by simpa [S] using ⟨hy.1, hne⟩
    have := hy.2 (B+1) hyS
    omega
  · intro h
    haveI := h
    apply bd_clopen
    intro x U hU
    exact ⟨U, isClopen_discrete U, mem_of_mem_nhds hU, Subset.rfl⟩

end OMA.P_mo_444276

open OMA.P_mo_444276

theorem OMA.solution : type_of% @OMA.S_mo_444276.main := by
  refine ⟨?_, fun X _ _ => bd_local, fun X _ _ => bd_clopen, fun X _ _ _ _ => bd_discrete_iff⟩
  intro X _ _ V hV S hS hi he hp x hx
  obtain ⟨W, ho, hw, hxW, e, hr⟩ := he x hx
  refine bd_first hp ho hw hxW ?_
  intro y hy k hk
  obtain ⟨i, hi'⟩ := (hr ⟨y, hy⟩ k).mp hk
  exact ⟨e i, fun z => (hr z _).mpr ⟨i, rfl⟩, hy, hi'⟩
