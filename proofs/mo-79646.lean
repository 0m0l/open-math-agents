import OMAStatements.S_mo_79646
import Mathlib

open Set

namespace OMA.P79646

theorem frontier_sub {ι : Type} [Fintype ι] [PartialOrder ι] (x : ι → ℝ)
    (hx : x ∈ frontier (OMA.S_mo_79646.polytope ι)) :
    ∃ i, x i = 0 ∨ x i = 1 ∨ ∃ j, i ≠ j ∧ x i = x j := by
  have hc : IsClosed (OMA.S_mo_79646.polytope ι) := by
    have : OMA.S_mo_79646.polytope ι = (⋂ i, {y : ι → ℝ | y i ∈ Icc (0:ℝ) 1}) ∩
        ⋂ p : {p : ι × ι // p.1 ≤ p.2}, {y : ι → ℝ | y p.1.1 ≤ y p.1.2} := by
      ext y
      simp only [OMA.S_mo_79646.polytope, mem_setOf_eq, mem_inter_iff, mem_iInter, Subtype.forall,
        Prod.forall]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun p => ?_)
    · exact isClosed_Icc.preimage (continuous_apply i)
    · exact isClosed_le (continuous_apply _) (continuous_apply _)
  have hxP : x ∈ OMA.S_mo_79646.polytope ι := hc.frontier_subset hx
  by_contra h
  push Not at h
  have hU : IsOpen ((⋂ i, ({y : ι → ℝ | 0 < y i} ∩ {y | y i < 1})) ∩
      ⋂ p : {p : ι × ι // p.1 < p.2}, {y : ι → ℝ | y p.1.1 < y p.1.2}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)
    · exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)
  have hUP : ((⋂ i, ({y : ι → ℝ | 0 < y i} ∩ {y | y i < 1})) ∩
      ⋂ p : {p : ι × ι // p.1 < p.2}, {y : ι → ℝ | y p.1.1 < y p.1.2}) ⊆
      OMA.S_mo_79646.polytope ι := by
    intro y hy
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, Subtype.forall, Prod.forall] at hy
    refine ⟨fun i => ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩, fun i j hij => ?_⟩
    rcases eq_or_ne i j with rfl | hne
    · exact le_rfl
    · exact (hy.2 i j (lt_of_le_of_ne hij hne)).le
  have hxU : x ∈ ((⋂ i, ({y : ι → ℝ | 0 < y i} ∩ {y | y i < 1})) ∩
      ⋂ p : {p : ι × ι // p.1 < p.2}, {y : ι → ℝ | y p.1.1 < y p.1.2}) := by
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, Subtype.forall, Prod.forall]
    refine ⟨fun i => ⟨lt_of_le_of_ne (hxP.1 i).1 (h i).1.symm,
      lt_of_le_of_ne (hxP.1 i).2 (h i).2.1⟩, fun i j hij => ?_⟩
    exact lt_of_le_of_ne (hxP.2 i j hij.le) ((h i).2.2 j hij.ne)
  exact hx.2 (interior_maximal hUP hU hxU)

theorem card_det {ι : Type} [Fintype ι] [DecidableEq ι] {d k : ℕ} (hd : Fintype.card ι = d + 1)
    (i : ι) (s : Finset (ι → Fin k))
    (h : ∀ a ∈ s, ∀ b ∈ s, (∀ j, j ≠ i → a j = b j) → a = b) : s.card ≤ k ^ d := by
  have h1 := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset ({j // j ≠ i} → Fin k)))
    (fun a => fun j : {j // j ≠ i} => a j.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun a ha b hb hab => h a ha b hb fun j hj => congrFun hab ⟨j, hj⟩)
  have h2 : Fintype.card {j // j ≠ i} = d := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hd]; simp
  simpa [Fintype.card_fun, h2] using h1

theorem part1 {ι : Type} [Fintype ι] [PartialOrder ι] (d k : ℕ)
    (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    ({a : ι → Fin k | (OMA.S_mo_79646.cell a ∩ frontier (OMA.S_mo_79646.polytope ι)).Nonempty}).ncard
        ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by
  classical
  let S0 : ι → Finset (ι → Fin k) := fun i => Finset.univ.filter fun a => (a i : ℕ) = 0
  let S1 : ι → Finset (ι → Fin k) := fun i => Finset.univ.filter fun a => (a i : ℕ) + 1 = k
  let Sp : ι × ι → Finset (ι → Fin k) := fun p => (Finset.range 3).biUnion fun t =>
    Finset.univ.filter fun a => p.1 ≠ p.2 ∧ (a p.1 : ℕ) + t = a p.2 + 1
  let T := (Finset.univ.biUnion fun i => S0 i ∪ S1 i) ∪ (Finset.univ.biUnion Sp)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : {a : ι → Fin k | (OMA.S_mo_79646.cell a ∩
      frontier (OMA.S_mo_79646.polytope ι)).Nonempty} ⊆ (T : Set (ι → Fin k)) := by
    intro a ha
    obtain ⟨x, hxc, hxf⟩ := ha
    obtain ⟨i, hi⟩ := frontier_sub x hxf
    have hc : ∀ j, (a j : ℝ) ≤ x j * k ∧ x j * k ≤ (a j : ℝ) + 1 := by
      intro j
      have := hxc j
      rw [mem_Icc, div_le_iff₀ hkR, le_div_iff₀ hkR] at this
      exact this
    have fr : ∀ j, i ≠ j → x i = x j → (a i : ℕ) ≤ a j + 1 ∧ (a j : ℕ) ≤ a i + 1 := by
      intro j _ hx
      have g1 := (hc i).1
      have g2 := (hc i).2
      rw [hx] at g1 g2
      have e1 : (a i : ℝ) ≤ (a j : ℝ) + 1 := by linarith [(hc j).2]
      have e2 : (a j : ℝ) ≤ (a i : ℝ) + 1 := by linarith [(hc j).1]
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    apply Finset.mem_coe.2
    rcases hi with h0 | h1 | ⟨j, hij, hx⟩
    · refine Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))⟩))
      have := (hc i).1
      rw [h0, zero_mul] at this
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
    · refine Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))⟩))
      have := (hc i).2
      rw [h1, one_mul] at this
      have h2 : k ≤ (a i : ℕ) + 1 := by exact_mod_cast this
      have h3 := (a i).2
      omega
    · obtain ⟨f1, f2⟩ := fr j hij hx
      refine Finset.mem_union.2 (Or.inr (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨(a j : ℕ) + 1 - a i, Finset.mem_range.2 (by omega),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, ?_⟩⟩⟩))
      show (a i : ℕ) + ((a j : ℕ) + 1 - a i) = a j + 1
      omega
  have hS0 : ∀ i, (S0 i).card ≤ k ^ d := fun i => card_det hd i _ fun a ha b hb hab => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [S0, Finset.mem_filter] at ha hb
      exact Fin.ext (ha.2.trans hb.2.symm)
    · exact hab j hj
  have hS1 : ∀ i, (S1 i).card ≤ k ^ d := fun i => card_det hd i _ fun a ha b hb hab => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [S1, Finset.mem_filter] at ha hb
      exact Fin.ext (by omega)
    · exact hab j hj
  have hSp : ∀ p, (Sp p).card ≤ 3 * k ^ d := by
    intro p
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ t ∈ Finset.range 3, (Finset.univ.filter fun a : ι → Fin k =>
            p.1 ≠ p.2 ∧ (a p.1 : ℕ) + t = a p.2 + 1).card
        ≤ ∑ t ∈ Finset.range 3, k ^ d := by
          apply Finset.sum_le_sum
          intro t _
          apply card_det hd p.1
          intro a ha b hb hab
          simp only [Finset.mem_filter] at ha hb
          funext j
          by_cases hj : j = p.1
          · subst hj
            have := hab p.2 (Ne.symm ha.2.1)
            have h' : (a p.2 : ℕ) = b p.2 := congrArg Fin.val this
            exact Fin.ext (by omega)
          · exact hab j hj
      _ = 3 * k ^ d := by simp
  have hT : T.card ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by
    refine (Finset.card_union_le _ _).trans ?_
    have hA : (Finset.univ.biUnion fun i => S0 i ∪ S1 i).card ≤ (d + 1) * (2 * k ^ d) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ i, (S0 i ∪ S1 i).card ≤ ∑ _i : ι, 2 * k ^ d := by
            apply Finset.sum_le_sum
            intro i _
            exact (Finset.card_union_le _ _).trans (by linarith [hS0 i, hS1 i])
        _ = (d + 1) * (2 * k ^ d) := by simp [hd]
    have hB : (Finset.univ.biUnion Sp).card ≤ (d + 1) ^ 2 * (3 * k ^ d) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ p, (Sp p).card ≤ ∑ _p : ι × ι, 3 * k ^ d := Finset.sum_le_sum fun p _ => hSp p
        _ = (d + 1) ^ 2 * (3 * k ^ d) := by simp [hd, sq]
    nlinarith [hA, hB]
  calc _ ≤ (T : Set (ι → Fin k)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ _ := hT

theorem part2 {ι : Type} [Fintype ι] [PartialOrder ι] (d k : ℕ)
    (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    (k / (d + 1)) ^ (d + 1) ≤
        ({a : ι → Fin k | OMA.S_mo_79646.cell a ⊆ OMA.S_mo_79646.polytope ι}).ncard := by
  classical
  set q := k / (d + 1) with hq
  let _ : Fintype (LinearExtension ι) := inferInstanceAs (Fintype ι)
  let o : Fin (d + 1) ≃o LinearExtension ι := Fintype.orderIsoFinOfCardEq (LinearExtension ι) hd
  let e : ι → Fin (d + 1) := fun i => o.symm (toLinearExtension i)
  have he : ∀ i j, i < j → e i < e j := by
    intro i j hij
    apply o.symm.lt_iff_lt.mpr
    exact lt_of_le_of_ne (toLinearExtension.monotone hij.le) (fun h => hij.ne h)
  have hqk : (d + 1) * q ≤ k := by rw [hq]; exact Nat.mul_div_le k (d + 1)
  have hbound : ∀ (m : Fin (d + 1)) (c : Fin q), (m : ℕ) * q + c < k := by
    intro m c
    have h1 : ((m : ℕ) + 1) * q ≤ (d + 1) * q := Nat.mul_le_mul_right _ (by omega)
    have h2 := c.2
    nlinarith
  let F : (Fin (d + 1) → Fin q) → (ι → Fin k) := fun c i =>
    ⟨(e i : ℕ) * q + c (e i), hbound (e i) (c (e i))⟩
  have hF : Function.Injective F := by
    intro c c' h
    funext m
    have := congrFun h (o (m))
    simp only [F, e, Fin.mk.injEq] at this
    have hm : o.symm (toLinearExtension (o m)) = m := o.symm_apply_apply m
    rw [hm] at this
    exact Fin.ext (by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : Set.range F ⊆ {a : ι → Fin k | OMA.S_mo_79646.cell a ⊆ OMA.S_mo_79646.polytope ι} := by
    rintro _ ⟨c, rfl⟩ x hx
    have hc : ∀ j, (F c j : ℝ) ≤ x j * k ∧ x j * k ≤ (F c j : ℝ) + 1 := by
      intro j
      have := hx j
      rw [mem_Icc, div_le_iff₀ hkR, le_div_iff₀ hkR] at this
      exact this
    refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · have := (hc i).1
      have h0 : (0 : ℝ) ≤ (F c i : ℝ) := Nat.cast_nonneg _
      by_contra hneg
      push Not at hneg
      nlinarith
    · have := (hc i).2
      have h1 : ((F c i : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast (F c i).2
      by_contra hneg
      push Not at hneg
      nlinarith
    · rcases eq_or_ne i j with rfl | hne
      · exact le_rfl
      have hlt := he i j (lt_of_le_of_ne hij hne)
      have key : (F c i : ℕ) + 1 ≤ F c j := by
        simp only [F]
        have h2 := (c (e i)).2
        have h3 : ((e i : ℕ) + 1) * q ≤ (e j : ℕ) * q := Nat.mul_le_mul_right _ hlt
        nlinarith
      have keyR : ((F c i : ℕ) : ℝ) + 1 ≤ (F c j : ℕ) := by exact_mod_cast key
      have := (hc i).2
      have := (hc j).1
      by_contra hneg
      push Not at hneg
      nlinarith
  calc (k / (d + 1)) ^ (d + 1) = (Set.range F).ncard := by
        rw [Set.ncard_range_of_injective hF, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end OMA.P79646

theorem OMA.solution : type_of% @OMA.S_mo_79646.main := by
  intro ι _ _ d k hd hk
  exact ⟨OMA.P79646.part1 d k hd hk, OMA.P79646.part2 d k hd hk⟩
