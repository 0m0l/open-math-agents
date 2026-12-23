import OMAStatements.S_mo_492493

open OMA.S_mo_492493

namespace OMA.P_mo_492493

def Good (S : Set ZFSet.{0}) : Prop :=
  (∀ y ∈ S, ∀ z ∈ y, z ∈ S) ∧ ∀ y ∈ S, {z : ZFSet.{0} | z ∈ y ∧ z ∉ naturalNumbers}.Finite

theorem nat_trans {y z : ZFSet.{0}} (hz : z ∈ y) (hy : y ∈ naturalNumbers) :
    z ∈ naturalNumbers := by
  unfold naturalNumbers at *
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
  exact Ordinal.mem_toZFSet_iff.2 ⟨b, hb.trans ha, rfl⟩

theorem extend {S : Set ZFSet.{0}} {x : ZFSet.{0}} (hS : Good S) (hx : ∀ z ∈ x, z ∈ S)
    (hf : {z : ZFSet.{0} | z ∈ x ∧ z ∉ naturalNumbers}.Finite) : Good (insert x S) := by
  refine ⟨?_, ?_⟩
  · intro y hy z hz
    rcases hy with rfl | hy
    · exact Or.inr (hx z hz)
    · exact Or.inr (hS.1 y hy z hz)
  · intro y hy
    rcases hy with rfl | hy
    · exact hf
    · exact hS.2 y hy

theorem good_union {S T : Set ZFSet.{0}} (hS : Good S) (hT : Good T) : Good (S ∪ T) := by
  refine ⟨?_, ?_⟩
  · intro y hy z hz
    rcases hy with hy | hy
    · exact Or.inl (hS.1 y hy z hz)
    · exact Or.inr (hT.1 y hy z hz)
  · intro y hy
    rcases hy with hy | hy
    · exact hS.2 y hy
    · exact hT.2 y hy

theorem pair_notin (a b : ZFSet.{0}) : ZFSet.pair a b ∉ naturalNumbers := by
  intro h
  unfold naturalNumbers at h
  obtain ⟨k, hk, hkeq⟩ := Ordinal.mem_toZFSet_iff.1 h
  have hmem : ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Ordinal.toZFSet_zero] at hkeq
    rw [← hkeq] at hmem
    exact ZFSet.notMem_empty _ hmem
  have h0 : (0 : Ordinal.{0}).toZFSet ∈ k.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.2 (pos_iff_ne_zero.2 hk0)
  rw [Ordinal.toZFSet_zero, hkeq] at h0
  unfold ZFSet.pair at h0
  rcases ZFSet.mem_pair.1 h0 with h1 | h1
  · have : a ∈ (∅ : ZFSet.{0}) := by rw [h1]; simp
    exact ZFSet.notMem_empty _ this
  · have : a ∈ (∅ : ZFSet.{0}) := by rw [h1]; simp
    exact ZFSet.notMem_empty _ this

end OMA.P_mo_492493

open OMA.P_mo_492493 in
theorem OMA.solution : type_of% @OMA.S_mo_492493.main := by
  refine ⟨{x | ∃ S, Good S ∧ x ∈ S}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨S, hS, hx⟩ y hy
    exact ⟨S, hS, hS.1 x hx y hy⟩
  · have hE : Good (∅ : Set ZFSet.{0}) :=
      ⟨fun y hy => absurd hy (Set.notMem_empty y), fun y hy => absurd hy (Set.notMem_empty y)⟩
    refine ⟨insert ∅ ∅, extend hE (fun z hz => absurd hz (ZFSet.notMem_empty z)) ?_,
      Set.mem_insert _ _⟩
    exact Set.Finite.subset Set.finite_empty (fun z hz => absurd hz.1 (ZFSet.notMem_empty z))
  · have hN : Good {y : ZFSet.{0} | y ∈ naturalNumbers} := by
      refine ⟨fun y hy z hz => nat_trans hz hy, fun y hy => ?_⟩
      exact Set.Finite.subset Set.finite_empty (fun z hz => absurd (nat_trans hz.1 hy) hz.2)
    refine ⟨insert naturalNumbers {y : ZFSet.{0} | y ∈ naturalNumbers},
      extend hN (fun z hz => hz) ?_, Set.mem_insert _ _⟩
    exact Set.Finite.subset Set.finite_empty (fun z hz => absurd hz.1 hz.2)
  · rintro x ⟨S, hS, hx⟩ y ⟨T, hT, hy⟩
    refine ⟨insert ({x, y} : ZFSet.{0}) (S ∪ T), extend (good_union hS hT) ?_ ?_,
      Set.mem_insert _ _⟩
    · intro z hz
      rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy
    · refine Set.Finite.subset (Set.toFinite ({x, y} : Set ZFSet.{0})) ?_
      intro z hz
      rcases ZFSet.mem_pair.1 hz.1 with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
  · rintro x ⟨S, hS, hx⟩
    refine ⟨insert (ZFSet.sUnion x) S, extend hS ?_ ?_, Set.mem_insert _ _⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz
      exact hS.1 y (hS.1 x hx y hy) z hzy
    · refine Set.Finite.subset (Set.Finite.biUnion (hS.2 x hx)
        (fun y hy => hS.2 y (hS.1 x hx y hy.1))) ?_
      rintro z ⟨hz, hzn⟩
      obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz
      exact Set.mem_iUnion₂.2 ⟨y, ⟨hy, fun hyn => hzn (nat_trans hzy hyn)⟩, hzy, hzn⟩
  · rintro x ⟨S, hS, hx⟩ P
    refine ⟨insert (ZFSet.sep P x) S, extend hS ?_ ?_, Set.mem_insert _ _⟩
    · intro z hz
      exact hS.1 x hx z (ZFSet.mem_sep.1 hz).1
    · refine Set.Finite.subset (hS.2 x hx) ?_
      rintro z ⟨hz, hzn⟩
      exact ⟨(ZFSet.mem_sep.1 hz).1, hzn⟩
  · rintro ⟨S, hS, hp⟩
    have hf := hS.2 _ hp
    let f : ℕ → ZFSet.{0} := fun n =>
      ZFSet.pair ((n : Ordinal.{0}).toZFSet) ((n : Ordinal.{0}).toZFSet)
    have hinj : Function.Injective f := by
      intro m n h
      have h2 := (ZFSet.pair_inj.1 h).1
      exact_mod_cast Ordinal.toZFSet_injective h2
    refine Set.infinite_range_of_injective hinj (hf.subset ?_)
    rintro _ ⟨n, rfl⟩
    have hn : (n : Ordinal.{0}).toZFSet ∈ naturalNumbers :=
      Ordinal.mem_toZFSet_iff.2 ⟨n, Ordinal.nat_lt_omega0 n, rfl⟩
    exact ⟨ZFSet.pair_mem_prod.2 ⟨hn, hn⟩, pair_notin _ _⟩
