import OMAStatements.S_mo_444276
open Filter Set
open scoped Topology

namespace OMA.S_mo_444276

variable {X : Type*} [TopologicalSpace X]

private theorem bounded_at_of_sections [FirstCountableTopology X]
    {V W : Set X} {S : OpenFamily X} (hW : IsOpen W) (hWV : W ⊆ V)
    (pseudo : PseudoOn V S) (x : X) (hxW : x ∈ W)
    (pick : ∀ (y : W) k, y.val ∈ S k → ∃ f : LocallyConstant W ℕ,
      (∀ z : W, z.val ∈ S (f z)) ∧ f y = k) :
    ∃ B : ℕ, ∀ᶠ y in 𝓝 x, ∀ k, y ∈ S k → k ≤ B := by
  classical
  by_contra noBound
  obtain ⟨U, basis⟩ := (𝓝 x).exists_antitone_basis
  have witness (n : ℕ) : ∃ y : W, y.val ∈ U n ∧ ∃ k, y.val ∈ S k ∧ n < k := by
    by_contra h
    refine noBound ⟨n, Filter.mem_of_superset (inter_mem (hW.mem_nhds hxW) (basis.mem n)) ?_⟩
    intro y hy k hk
    exact Nat.le_of_not_gt fun hnk => h ⟨⟨y, hy.1⟩, hy.2, k, hk, hnk⟩
  choose y hy k hk hlarge using witness
  choose f hf hvalue using fun n => pick (y n) (k n) (hk n)
  obtain ⟨N, hN⟩ := pseudo W hW hWV f hf ⟨x, hxW⟩ 1 Nat.one_pos
  obtain ⟨j, _, hj⟩ := basis.1.mem_iff.mp hN
  let n := max j N
  have hbad := hj (basis.antitone (le_max_left j N) (hy n)) (y n).property n (le_max_right j N)
  rw [one_mul, hvalue n] at hbad
  exact (not_lt_of_ge hbad) (hlarge n)

theorem bdn_firstCountable [FirstCountableTopology X] : BDN X := by
  intro V _ S _ _ enumerable pseudo x hx
  obtain ⟨W, hW, hWV, hxW, e, he⟩ := enumerable x hx
  apply bounded_at_of_sections hW hWV pseudo x hxW
  intro y k hy
  obtain ⟨n, hn⟩ := (he y k).mp hy
  exact ⟨e n, fun z => (he z _).mpr ⟨n, rfl⟩, hn⟩

theorem bd_firstCountable_clopen [FirstCountableTopology X]
    (hclopen : HasClopenBasis X) : BD X := by
  classical
  intro V hV S hS inhabited pseudo x hx
  obtain ⟨a, ha⟩ := inhabited x hx
  let W := V ∩ S a
  have hW : IsOpen W := hV.inter (hS a)
  apply bounded_at_of_sections hW inter_subset_left pseudo x ⟨hx, ha⟩
  intro y k hy
  obtain ⟨C, hC, hyC, hCS⟩ := hclopen y.val (S k) ((hS k).mem_nhds hy)
  have hCW : IsClopen (Subtype.val ⁻¹' C : Set W) := hC.preimage continuous_subtype_val
  let b : W → ℕ := fun z => if z.val ∈ C then k else a
  have hbc : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq b).2
    intro z
    by_cases hz : z.val ∈ C
    · filter_upwards [hCW.2.mem_nhds (show z ∈ Subtype.val ⁻¹' C from hz)] with w hw
      exact (if_pos (show w.val ∈ C from hw)).trans (if_pos hz).symm
    · filter_upwards [hCW.1.isOpen_compl.mem_nhds
        (show z ∈ (Subtype.val ⁻¹' C : Set W)ᶜ from hz)] with w hw
      exact (if_neg (show w.val ∉ C from hw)).trans (if_neg hz).symm
  refine ⟨⟨b, hbc⟩, ?_, if_pos hyC⟩
  intro z
  change z.val ∈ S (if z.val ∈ C then k else a)
  split
  · exact hCS ‹z.val ∈ C›
  · exact z.property.2

end OMA.S_mo_444276

open Set Filter Topology

namespace OMA.S_mo_444276

theorem discrete_of_bd (X : Type*) [TopologicalSpace X] [FirstCountableTopology X]
    [T1Space X] [LocallyConnectedSpace X] (hbd : BD X) : DiscreteTopology X := by
  classical
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  by_contra hx
  obtain ⟨U, hU, hbase⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  let S : OpenFamily X := fun k => if k = 0 then univ else U k
  have hSm : OpenMembers S := by
    intro k
    by_cases hk : k = 0
    · simp [S, hk]
    · simpa [S, hk] using (hU k).2
  have hSi : InhabitedOn univ S := by
    intro y hy
    exact ⟨0, by simp [S]⟩
  have hSp : PseudoOn univ S := by
    intro W hWo _ f hf w p hp
    obtain ⟨C, ⟨hCo, hwC, hCc⟩, hCW⟩ := (LocallyConnectedSpace.open_connected_basis w.val).mem_iff.mp
      (hWo.mem_nhds w.property)
    have hz_exists : ∃ z ∈ C, z ≠ x := by
      by_contra! hn
      have hwx : w.val = x := hn _ hwC
      have hxC : x ∈ C := hwx ▸ hwC
      have hC : C = {x} := eq_singleton_iff_unique_mem.mpr ⟨hxC, hn⟩
      exact hx (hC ▸ hCo)
    obtain ⟨z, hzC, hzx⟩ := hz_exists
    have hconn : IsPreconnected (Set.univ : Set C) :=
      (isPreconnected_iff_preconnectedSpace.mp hCc.isPreconnected).isPreconnected_univ
    have hf_eq (n : ℕ) (y₁ y₂ : C) : f n (Set.inclusion hCW y₁) = f n (Set.inclusion hCW y₂) := by
      have hloc : IsLocallyConstant (fun y : C => f n (Set.inclusion hCW y)) :=
        (f n).isLocallyConstant.comp_continuous (continuous_inclusion hCW)
      exact hloc.apply_eq_of_isPreconnected hconn (Set.mem_univ y₁) (Set.mem_univ y₂)
    have hxNotZ : x ∈ ({z} : Set X)ᶜ := by simpa using hzx.symm
    have hNhds : ({z} : Set X)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxNotZ
    obtain ⟨m, _, hm⟩ := hbase.toHasBasis.mem_iff.mp hNhds
    have hb (n : ℕ) : f n ⟨z, hCW hzC⟩ ≤ m := by
      by_contra! hn
      have hn0 : f n ⟨z, hCW hzC⟩ ≠ 0 := by omega
      have hzU : z ∈ U (f n ⟨z, hCW hzC⟩) := by
        simpa [S, hn0] using hf n ⟨z, hCW hzC⟩
      have hzNotZ : z ∈ ({z} : Set X)ᶜ := hm (hbase.antitone hn.le hzU)
      simp at hzNotZ
    refine ⟨p * m, ?_⟩
    filter_upwards [hCo.mem_nhds hwC] with y hyC hyW n hn
    have heq : f n ⟨y, hyW⟩ = f n ⟨z, hCW hzC⟩ := hf_eq n ⟨y, hyC⟩ ⟨z, hzC⟩
    rw [heq]
    exact (Nat.mul_le_mul_left p (hb n)).trans hn
  obtain ⟨B, hB⟩ := hbd univ isOpen_univ S hSm hSi hSp x (mem_univ x)
  have hxS : x ∈ S (B + 1) := by simpa [S] using (hU (B + 1)).1
  have hfalse := hB.self_of_nhds (B + 1) hxS
  omega

theorem bdn_locallyConnected (X : Type*) [TopologicalSpace X] [LocallyConnectedSpace X] : BDN X := by
  classical
  intro V _ S _ _ he hp x hxV
  obtain ⟨W, hWo, hWV, hxW, e, he⟩ := he x hxV
  obtain ⟨C, ⟨hCo, hxC, hCc⟩, hCW⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (hWo.mem_nhds hxW)
  have hconn : IsPreconnected (Set.univ : Set C) :=
    (isPreconnected_iff_preconnectedSpace.mp hCc.isPreconnected).isPreconnected_univ
  have he_eq (n : ℕ) (y₁ y₂ : C) : e n (Set.inclusion hCW y₁) = e n (Set.inclusion hCW y₂) := by
    have hloc : IsLocallyConstant (fun y : C => e n (Set.inclusion hCW y)) :=
      (e n).isLocallyConstant.comp_continuous (continuous_inclusion hCW)
    exact hloc.apply_eq_of_isPreconnected hconn (Set.mem_univ y₁) (Set.mem_univ y₂)
  have hS_eq (y : C) (k : ℕ) : y.val ∈ S k ↔ x ∈ S k := by
    change (Set.inclusion hCW y).val ∈ S k ↔ (Set.inclusion hCW (⟨x, hxC⟩ : C)).val ∈ S k
    rw [he, he]
    exact exists_congr fun n => by rw [he_eq n y ⟨x, hxC⟩]
  have hb : ∃ B : ℕ, ∀ k, x ∈ S k → k ≤ B := by
    by_contra! h
    choose k hkS hk using h
    let f : ℕ → LocallyConstant C ℕ := fun n => LocallyConstant.const C (k n)
    have hf (n : ℕ) (y : C) : y.val ∈ S (f n y) := (hS_eq y (k n)).mpr (hkS n)
    obtain ⟨N, hN⟩ := hp C hCo (hCW.trans hWV) f hf ⟨x, hxC⟩ 1 (by decide)
    have hN' : k N ≤ N := by simpa [f] using hN.self_of_nhds hxC N le_rfl
    exact (not_lt_of_ge hN') (hk N)
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  filter_upwards [hCo.mem_nhds hxC] with y hy k hk
  exact hB k ((hS_eq ⟨y, hy⟩ k).mp hk)

end OMA.S_mo_444276
namespace OMA.S_mo_444276

open Filter Set
open scoped Topology

theorem bd_of_discrete (X : Type*) [TopologicalSpace X] (h : DiscreteTopology X) : BD X := by
  let discrete : DiscreteTopology X := h
  apply bd_firstCountable_clopen
  intro x U hU
  exact ⟨{x}, ⟨isClosed_discrete _, isOpen_discrete _⟩, Set.mem_singleton x,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩

end OMA.S_mo_444276


open OMA.S_mo_444276

theorem OMA.solution : type_of% @OMA.S_mo_444276.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _
    exact bdn_firstCountable
  · intro X _ _
    exact bdn_locallyConnected X
  · intro X _ _ h
    exact bd_firstCountable_clopen h
  · intro X _ _ _ _
    exact ⟨discrete_of_bd X, bd_of_discrete X⟩
