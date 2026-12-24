import OMAStatements.S_mo_413925
import Mathlib

-- ID: mo-413925
-- UTC: 2026-12-23T15:23:16Z
-- SHA: b2da55aa5547c8887367b48705ed6f8ecb27e479
-- Model: GPT-6

open OMA.S_mo_413925

theorem OMA.solution : type_of% @OMA.S_mo_413925.main := by
  classical
  intro G _ _ _ S
  have cover (K : AddSubgroup G) (y : G) (_ : K ≠ ⊤) (hk : K.index ≠ 0)
      (hy : addCoset y K ⊆ Sᶜ) :
      ∃ x : Fin (K.index - 1) → G, S ⊆ ⋃ i, addCoset (x i) K ∧
        (⋃ i, addCoset (x i) K) ≠ Set.univ ∧
        ∀ i, addCoset y K ∩ addCoset (x i) K = ∅ := by
    let : K.FiniteIndex := ⟨hk⟩
    let := Fintype.ofFinite (G ⧸ K)
    let q := QuotientAddGroup.mk' K
    have mem (a b : G) : a ∈ addCoset b K ↔ q a = q b :=
      QuotientAddGroup.eq_iff_sub_mem.symm
    have hc : Fintype.card {z : G ⧸ K // z ≠ q y} = K.index - 1 := by
      rw [Fintype.card_subtype_compl (fun z => z = q y), AddSubgroup.index_eq_card,
        Nat.card_eq_fintype_card]
      simp
    let e := (Fintype.equivFinOfCardEq hc).symm
    choose x hx using fun i => QuotientAddGroup.mk'_surjective K (e i).val
    have hn (i) : q (x i) ≠ q y := (hx i).symm ▸ (e i).property
    refine ⟨x, ?_, ?_, ?_⟩
    · intro a ha
      have h : q a ≠ q y := fun he => hy ((mem a y).mpr he) ha
      obtain ⟨i, hi⟩ := e.surjective ⟨q a, h⟩
      exact Set.mem_iUnion.mpr ⟨i, (mem a _).mpr
        ((congrArg Subtype.val hi).symm.trans (hx i).symm)⟩
    · apply (Set.ne_univ_iff_exists_notMem _).mpr
      refine ⟨y, ?_⟩
      intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact hn i ((mem _ _).mp hi).symm
    · intro i
      apply Set.eq_empty_of_forall_notMem
      intro a ha
      exact hn i (((mem _ _).mp ha.2).symm.trans ((mem _ _).mp ha.1))
  refine ⟨⟨?_, ?_⟩, cover⟩
  · intro h
    obtain ⟨n, H, x, _, hs, hu⟩ := h
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
    have sep (A : AddSubgroup G) (g : G) (hg : g ∉ A) :
        ∃ B : AddSubgroup G, B.FiniteIndex ∧ A ≤ B ∧ g ∉ B := by
      let q := QuotientAddGroup.mk' A
      have hq : q g ≠ 0 := mt (QuotientAddGroup.eq_zero_iff g).mp hg
      obtain ⟨m, ι, fi, p, hp, k, ⟨e⟩⟩ :=
        AddCommGroup.equiv_free_prod_directSum_zmod (G ⧸ A)
      have ker (D : Type) [AddCommGroup D] [Finite D] (f : (G ⧸ A) →+ D)
          (hf : f (q g) ≠ 0) : ∃ B : AddSubgroup G, B.FiniteIndex ∧ A ≤ B ∧ g ∉ B := by
        refine ⟨(f.comp q).ker, AddSubgroup.finiteIndex_ker _, ?_, hf⟩
        intro a ha
        change f (q a) = 0
        have h : q a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
        rw [h, map_zero]
      by_cases ht : (e (q g)).2 = 0
      · have hv : ∃ i, (e (q g)).1 i ≠ 0 := by
          by_contra! h
          apply hq
          apply e.injective
          rw [map_zero]
          exact Prod.ext (Finsupp.ext h) ht
        obtain ⟨i, hi⟩ := hv
        let a := (e (q g)).1 i
        let f : (G ⧸ A) →+ ℤ :=
          { toFun := fun z => (e z).1 i
            map_zero' := by simp
            map_add' := by intros; simp }
        apply ker (ZMod (a.natAbs + 1)) ((Int.castAddHom _).comp f)
        change (a : ZMod (a.natAbs + 1)) ≠ 0
        intro h
        have hle := Int.natAbs_le_of_dvd_ne_zero
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hi
        exact Nat.not_succ_le_self a.natAbs (by simpa only [Int.natAbs_natCast] using hle)
      · let : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
        let : Finite (DirectSum ι fun i => ZMod (p i ^ k i)) :=
          Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
        exact ker _ ((AddMonoidHom.snd _ _).comp e.toAddMonoidHom) ht
    choose B hb hle hn using fun i => sep (H i) (y - x i)
      (fun hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩))
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    obtain ⟨C, hc, _, hgc⟩ := sep ⊥ g hg
    let D : Option (Fin n) → AddSubgroup G := fun j => Option.elim j C B
    let K := ⨅ j, D j
    have hk : K.FiniteIndex := AddSubgroup.finiteIndex_iInf (f := D) (by
      rintro (_|i)
      · exact hc
      · exact hb i)
    refine ⟨K, y, ?_, hk.index_ne_zero, ?_⟩
    · intro h
      exact hgc ((iInf_le D none : K ≤ C) (show g ∈ K by rw [h]; trivial))
    · intro z hz hzs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hzs)
      have hzy : z - y ∈ B i := (iInf_le D (some i) : K ≤ B i) hz
      apply hn i
      simpa only [sub_sub_sub_cancel_left] using (B i).sub_mem (hle i hi) hzy
  · rintro ⟨K, y, hp, hk, hy⟩
    obtain ⟨x, h, h', _⟩ := cover K y hp hk hy
    exact ⟨_, fun _ => K, x, fun _ => hp, h, h'⟩
