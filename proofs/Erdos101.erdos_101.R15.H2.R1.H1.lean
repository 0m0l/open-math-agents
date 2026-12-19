import OMAReductions.R_Erdos101_erdos_101_R15_H2_R1

open EuclideanGeometry
open scoped BigOperators Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R1.H1 := by
  classical
  intro η hη
  let ρ : ℝ := η ^ 4
  have hρ : 0 < ρ := by positivity
  let N : ℕ := Nat.ceil (max (2 / η) (3 / (8 * ρ))) + 1
  refine ⟨ρ, hρ, N, ?_⟩
  intro S H hSN _hnc hHS hHcard hHdeg
  have hS_pos_nat : 0 < S.card := by
    have : 1 ≤ N := Nat.le_add_left 1 _
    exact lt_of_lt_of_le Nat.zero_lt_one (this.trans hSN)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hceil_le : max (2 / η) (3 / (8 * ρ)) ≤ (S.card : ℝ) := by
    have h1 : (Nat.ceil (max (2 / η) (3 / (8 * ρ))) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 1).trans hSN
    exact (Nat.le_ceil _).trans h1
  have hS_ge_eta : 2 / η ≤ (S.card : ℝ) := (le_max_left _ _).trans hceil_le
  have hS_ge_rho : 3 / (8 * ρ) ≤ (S.card : ℝ) := (le_max_right _ _).trans hceil_le
  have h2_le_H : (2 : ℝ) ≤ (H.card : ℝ) := by
    rw [div_le_iff₀ hη] at hS_ge_eta
    linarith
  have hH_gt_one : 1 < H.card := by
    by_contra hle
    have h1 : (H.card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_not_lt hle
    linarith
  have h3_le_8rho : 3 ≤ 8 * ρ * (S.card : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * ρ)] at hS_ge_rho
    linarith
  have hL4_fin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
        ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
      intro L hL
      obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
    exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub
  have hline_card : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hL.2
  have hline_eq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      ∀ {a b : ℝ²}, a ∈ L → b ∈ L → a ≠ b → line[ℝ, a, b] = L := by
    intro L hL a b ha hb hab
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
  let Nbr (b : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hNbr_bound : ∀ b ∈ H, 3 * η * (S.card : ℝ) ≤ ((Nbr b).card : ℝ) := by
    intro b hb
    have hbS : b ∈ S := hHS hb
    let L4 := hL4_fin.toFinset
    let Lb := L4.filter (fun L => b ∈ L)
    let fib (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun p => p ∈ L)).erase b
    have hsub : Lb.biUnion fib ⊆ Nbr b := by
      intro x hx
      obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxb, hxS⟩ := Finset.mem_erase.mp hxL
      have hxS' := Finset.mem_filter.mp hxS
      have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        hL4_fin.mem_toFinset.mp (Finset.mem_filter.mp hL).1
      have hbL : b ∈ L := (Finset.mem_filter.mp hL).2
      have hline : line[ℝ, b, x] = L := hline_eq hL4 hbL hxS'.2 hxb.symm
      exact Finset.mem_filter.mpr ⟨hxS'.1, hxb, hline ▸ hL4⟩
    have hdisj : Set.PairwiseDisjoint (Lb : Set (AffineSubspace ℝ ℝ²)) fib := by
      intro L1 hL1 L2 hL2 hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨hpb, hp1'⟩ := Finset.mem_erase.mp hp1
      obtain ⟨_, hp2'⟩ := Finset.mem_erase.mp hp2
      have h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        hL4_fin.mem_toFinset.mp (Finset.mem_filter.mp hL1).1
      have h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        hL4_fin.mem_toFinset.mp (Finset.mem_filter.mp hL2).1
      have hb1 : b ∈ L1 := (Finset.mem_filter.mp hL1).2
      have hb2 : b ∈ L2 := (Finset.mem_filter.mp hL2).2
      have e1 := hline_eq h1 (Finset.mem_filter.mp hp1').2 hb1 hpb
      have e2 := hline_eq h2 (Finset.mem_filter.mp hp2').2 hb2 hpb
      exact hne (e1.symm.trans e2)
    have hcard : ∀ L ∈ Lb, (fib L).card = 3 := by
      intro L hL
      have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        hL4_fin.mem_toFinset.mp (Finset.mem_filter.mp hL).1
      have hbL : b ∈ L := (Finset.mem_filter.mp hL).2
      have hbm : b ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hbS, hbL⟩
      rw [Finset.card_erase_of_mem hbm, hline_card hL4]
    have hbi : (Lb.biUnion fib).card = 3 * Lb.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hle : 3 * Lb.card ≤ (Nbr b).card := hbi ▸ Finset.card_le_card hsub
    have hle_real : (3 : ℝ) * (Lb.card : ℝ) ≤ ((Nbr b).card : ℝ) := by exact_mod_cast hle
    have hdeg := hHdeg b hb
    have hnc : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard = Lb.card := by
      have hset : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L} : Set (AffineSubspace ℝ ℝ²)) =
          (Lb : Set (AffineSubspace ℝ ℝ²)) := by
        ext L; simp [Lb, L4, hL4_fin.mem_toFinset]
      rw [hset, Set.ncard_coe_finset]
    rw [hnc] at hdeg
    linarith
  let dH (x : ℝ²) : ℕ := (H.filter (fun b => x ∈ Nbr b)).card
  have hdouble : ∑ b ∈ H, (Nbr b).card = ∑ x ∈ S, dH x := by
    have h1 : ∀ b ∈ H, (Nbr b).card = ∑ x ∈ S, if x ∈ Nbr b then 1 else 0 := by
      intro b _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [Nbr, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dH, Finset.card_eq_sum_ones, Finset.sum_filter]
  let Tall (u v : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hTall_sum : ∑ p ∈ H.offDiag, (Tall p.1 p.2).card = ∑ x ∈ S, (dH x * dH x - dH x) := by
    have h1 : ∀ p ∈ H.offDiag, (Tall p.1 p.2).card =
        ∑ x ∈ S, if x ∈ Nbr p.1 ∧ x ∈ Nbr p.2 then 1 else 0 := by
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [Tall, Nbr, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.offDiag_card]
    simp only [Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  have hsum_dH_lb : 3 * η ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, (dH x : ℝ) := by
    have h2 : ∑ b ∈ H, (3 * η * (S.card : ℝ)) ≤ ∑ b ∈ H, ((Nbr b).card : ℝ) :=
      Finset.sum_le_sum hNbr_bound
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (3 * η ^ 2 * (S.card : ℝ) ^ 2) ≤ (H.card : ℝ) * (3 * η * (S.card : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hHcard (by positivity : 0 ≤ 3 * η * (S.card : ℝ))
      linarith [show η * (S.card : ℝ) * (3 * η * (S.card : ℝ)) = 3 * η ^ 2 * (S.card : ℝ) ^ 2 by ring]
    have hcast : ∑ b ∈ H, ((Nbr b).card : ℝ) = ∑ x ∈ S, (dH x : ℝ) := by
      exact_mod_cast hdouble
    linarith
  have hsum_dH_ub : ∑ x ∈ S, (dH x : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : ∀ x ∈ S, (dH x : ℝ) ≤ (S.card : ℝ) := by
      intro x _
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ H).trans hHS)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    rw [sq]
    exact h2
  have hcs : (∑ x ∈ S, (dH x : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (dH x : ℝ) ^ 2 := by
    simpa [one_mul, mul_one] using
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => (dH x : ℝ)))
  have hsum_sq_lb : 9 * ρ * (S.card : ℝ) ^ 3 ≤ ∑ x ∈ S, (dH x : ℝ) ^ 2 := by
    have hsq_lb : (3 * η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 ≤ (∑ x ∈ S, (dH x : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 3 * η ^ 2 * (S.card : ℝ) ^ 2 by positivity]
    have h9 : (3 * η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 = (S.card : ℝ) * (9 * ρ * (S.card : ℝ) ^ 3) := by
      dsimp [ρ]; ring
    nlinarith
  have hTall_lb : 9 * ρ * (S.card : ℝ) ^ 3 - (S.card : ℝ) ^ 2 ≤
      ∑ p ∈ H.offDiag, ((Tall p.1 p.2).card : ℝ) := by
    have h1 : ∀ x ∈ S, (dH x : ℝ) ^ 2 - (dH x : ℝ) ≤ ((dH x * dH x - dH x : ℕ) : ℝ) := by
      intro x _
      rw [Nat.cast_sub (Nat.le_mul_self (dH x)), Nat.cast_mul, sq]
    have h2 : ∑ x ∈ S, ((dH x : ℝ) ^ 2 - (dH x : ℝ)) ≤
        ∑ x ∈ S, ((dH x * dH x - dH x : ℕ) : ℝ) := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib] at h2
    have hcast : ∑ x ∈ S, ((dH x * dH x - dH x : ℕ) : ℝ) =
        ∑ p ∈ H.offDiag, ((Tall p.1 p.2).card : ℝ) := by
      exact_mod_cast hTall_sum.symm
    linarith
  have hHoff_ne : H.offDiag.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hH_gt_one
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  have hHoff_le : (H.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hsub : H.offDiag ⊆ S ×ˢ S := fun p hp =>
      Finset.mem_product.mpr ⟨hHS (Finset.mem_offDiag.mp hp).1, hHS (Finset.mem_offDiag.mp hp).2.1⟩
    have hcard : H.offDiag.card ≤ (S ×ˢ S).card := Finset.card_le_card hsub
    rw [Finset.card_product] at hcard
    exact_mod_cast (by simpa [sq] using hcard)
  have hexists : ∃ p ∈ H.offDiag, 9 * ρ * (S.card : ℝ) - 1 ≤ ((Tall p.1 p.2).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ p ∈ H.offDiag, ((Tall p.1 p.2).card : ℝ) <
        ∑ _p ∈ H.offDiag, (9 * ρ * (S.card : ℝ) - 1) :=
      Finset.sum_lt_sum_of_nonempty hHoff_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hpos_rhs : 0 ≤ 9 * ρ * (S.card : ℝ) - 1 := by linarith
    have hmul : (H.offDiag.card : ℝ) * (9 * ρ * (S.card : ℝ) - 1) ≤
        (S.card : ℝ) ^ 2 * (9 * ρ * (S.card : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hHoff_le hpos_rhs
    have heq : (S.card : ℝ) ^ 2 * (9 * ρ * (S.card : ℝ) - 1) =
        9 * ρ * (S.card : ℝ) ^ 3 - (S.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨⟨u, v⟩, huv_mem, hTall_uv⟩ := hexists
  obtain ⟨huH, hvH, huv⟩ := Finset.mem_offDiag.mp huv_mem
  let T : Finset ℝ² := (Tall u v).filter (fun x => line[ℝ, u, x] ≠ line[ℝ, v, x])
  let bad : Finset ℝ² := (Tall u v).filter (fun x => line[ℝ, u, x] = line[ℝ, v, x])
  have hbad_le : bad.card ≤ 2 := by
    by_cases hne : bad.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0_tall := (Finset.mem_filter.mp hx0).1
      have hx0_eq : line[ℝ, u, x0] = line[ℝ, v, x0] := (Finset.mem_filter.mp hx0).2
      have hx0_tall' := Finset.mem_filter.mp hx0_tall
      have hLux0 : line[ℝ, u, x0] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hx0_tall'.2.2.2.1
      have huL : u ∈ line[ℝ, u, x0] := left_mem_affineSpan_pair ℝ u x0
      have hvL : v ∈ line[ℝ, u, x0] := by
        rw [hx0_eq]
        exact left_mem_affineSpan_pair ℝ v x0
      have hLuv_eq : line[ℝ, u, v] = line[ℝ, u, x0] := hline_eq hLux0 huL hvL huv
      have hLuv : line[ℝ, u, v] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hLuv_eq ▸ hLux0
      have hsub_bad : bad ⊆ ((S.filter (fun p => p ∈ line[ℝ, u, v])).erase u).erase v := by
        intro x hx
        have hx_tall := (Finset.mem_filter.mp hx).1
        have hx_eq : line[ℝ, u, x] = line[ℝ, v, x] := (Finset.mem_filter.mp hx).2
        have hx_tall' := Finset.mem_filter.mp hx_tall
        have hxS : x ∈ S := hx_tall'.1
        have hxu : x ≠ u := hx_tall'.2.1
        have hxv : x ≠ v := hx_tall'.2.2.1
        have hLux : line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hx_tall'.2.2.2.1
        have huLx : u ∈ line[ℝ, u, x] := left_mem_affineSpan_pair ℝ u x
        have hvLx : v ∈ line[ℝ, u, x] := by
          rw [hx_eq]
          exact left_mem_affineSpan_pair ℝ v x
        have hxLx : x ∈ line[ℝ, u, x] := right_mem_affineSpan_pair ℝ u x
        have hL_eq : line[ℝ, u, v] = line[ℝ, u, x] := hline_eq hLux huLx hvLx huv
        refine Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨hxS, ?_⟩⟩⟩
        rwa [hL_eq]
      have hcard_L : (S.filter (fun p => p ∈ line[ℝ, u, v])).card = 4 := hline_card hLuv
      have hu_mem : u ∈ S.filter (fun p => p ∈ line[ℝ, u, v]) :=
        Finset.mem_filter.mpr ⟨hHS huH, left_mem_affineSpan_pair ℝ u v⟩
      have hv_mem : v ∈ (S.filter (fun p => p ∈ line[ℝ, u, v])).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr
          ⟨hHS hvH, right_mem_affineSpan_pair ℝ u v⟩⟩
      have hcard_er : (((S.filter (fun p => p ∈ line[ℝ, u, v])).erase u).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem, hcard_L]
      exact (Finset.card_le_card hsub_bad).trans_eq hcard_er
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le 2
  have hT_plus_bad : T.card + bad.card = (Tall u v).card := by
    dsimp [T, bad]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : line[ℝ, u, x] = line[ℝ, v, x] <;> simp [h]
  have hT_lb : ρ * (S.card : ℝ) ≤ (T.card : ℝ) := by
    have h1 : ((Tall u v).card : ℝ) ≤ (T.card : ℝ) + 2 := by
      have h2 : (Tall u v).card ≤ T.card + 2 := hT_plus_bad ▸ Nat.add_le_add_left hbad_le T.card
      exact_mod_cast h2
    linarith
  refine ⟨u, huH, v, hvH, huv, T, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    hT_lb, ?_⟩
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  have hx_tall := Finset.mem_filter.mp hx'.1
  exact ⟨hx_tall.2.1, hx_tall.2.2.1, hx_tall.2.2.2.1, hx_tall.2.2.2.2, hx'.2⟩
