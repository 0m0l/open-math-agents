import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1.H2 := by
  classical
  intro d hd
  refine ⟨768 * d, 16 * d, by positivity, ?_⟩
  intro T hT hcap
  dsimp only
  set R : Set (AffineSubspace ℝ ℝ²) := linesWithPointsFor 4 (T : Set ℝ²)
  set Q := (T.powersetCard 4).filter (fun A =>
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → line[ℝ, p, q] ∈ R)
  intro hQ
  set n := T.card
  have hn_pos : 0 < n := by omega
  have hline_card : ∀ L ∈ R, (T.filter (· ∈ L)).card = 4 := by
    intro L hL
    have hnc : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := hL.2
    have hset : ((T.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  let Rf : Finset (AffineSubspace ℝ ℝ²) :=
    (((T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])).filter (· ∈ R)
  have hRf_mem : ∀ L, L ∈ Rf ↔ L ∈ R := by
    intro L
    simp only [Rf, mem_filter, mem_image, mem_product]
    constructor
    · exact fun h => h.2
    · intro hL
      refine ⟨?_, hL⟩
      rcases hL.1 with ⟨p, hp, q, hq, hpq, rfl⟩
      exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩
  have hRf_sub : (Rf : Set (AffineSubspace ℝ ℝ²)) ⊆ R := fun L hL => (hRf_mem L).mp hL
  have hRf_card : Rf.card ≤ n ^ 2 := by
    calc Rf.card
      _ ≤ (((T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])).card :=
          card_filter_le _ _
      _ ≤ ((T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)).card := card_image_le
      _ ≤ (T ×ˢ T).card := card_filter_le _ _
      _ = n ^ 2 := by rw [card_product, pow_two]
  let isDeg : Finset ℝ² → Prop := fun A =>
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ r ∈ line[ℝ, p, q]
  let Qdeg := Q.filter isDeg
  let Qnd := Q.filter (fun A => ¬ isDeg A)
  have hQ_split : Q.card = Qdeg.card + Qnd.card := by
    have h := card_filter_add_card_filter_not (s := Q) (p := isDeg)
    convert h.symm
  have hQdeg_le : Qdeg.card ≤ 4 * n ^ 3 := by
    let pairs := (T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2 ∧ line[ℝ, pq.1, pq.2] ∈ R)
    let Sdeg := pairs.biUnion (fun pq =>
      ((T.filter (· ∈ line[ℝ, pq.1, pq.2])) ×ˢ T).image (fun rs =>
        ({pq.1, pq.2, rs.1, rs.2} : Finset ℝ²)))
    have hsub : Qdeg ⊆ Sdeg := by
      intro A hA
      obtain ⟨hAQ, p, hp, q, hq, r, hr, hpq, hpr, hqr, hrL⟩ := mem_filter.mp hA
      simp only [Q, mem_filter] at hAQ
      obtain ⟨hApow, hAclique⟩ := hAQ
      obtain ⟨hAT, hAcard⟩ := mem_powersetCard.mp hApow
      have h3card : ({p, q, r} : Finset ℝ²).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hqr]
        · simp [hpq, hpr]
      have hsub3 : ({p, q, r} : Finset ℝ²) ⊆ A := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hdiff_ne : (A \ {p, q, r}).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hsub3, hAcard, h3card]
        omega
      obtain ⟨s, hs⟩ := hdiff_ne
      have hsA : s ∈ A := (mem_sdiff.mp hs).1
      have hAeq : ({p, q, r, s} : Finset ℝ²) = A := by
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · have hsnot : s ∉ ({p, q, r} : Finset ℝ²) := (mem_sdiff.mp hs).2
          have h4card : ({p, q, r, s} : Finset ℝ²).card = 4 := by
            have : ({p, q, r, s} : Finset ℝ²) = insert s {p, q, r} := by
              ext x; simp [or_comm, or_left_comm]
            rw [this, card_insert_of_notMem hsnot, h3card]
          omega
      rw [mem_biUnion]
      refine ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hAT hp, hAT hq⟩, hpq, hAclique p hp q hq hpq⟩, ?_⟩
      rw [mem_image]
      refine ⟨(r, s), mem_product.mpr ⟨mem_filter.mpr ⟨hAT hr, hrL⟩, hAT hsA⟩, hAeq⟩
    calc Qdeg.card
      _ ≤ Sdeg.card := card_le_card hsub
      _ ≤ ∑ pq ∈ pairs, (((T.filter (· ∈ line[ℝ, pq.1, pq.2])) ×ˢ T).image
            (fun rs => ({pq.1, pq.2, rs.1, rs.2} : Finset ℝ²))).card := card_biUnion_le
      _ ≤ ∑ pq ∈ pairs, ((T.filter (· ∈ line[ℝ, pq.1, pq.2])) ×ˢ T).card :=
          sum_le_sum fun _ _ => card_image_le
      _ = ∑ pq ∈ pairs, (4 * n) := by
          refine sum_congr rfl fun pq hpq => ?_
          rw [card_product, hline_card _ (mem_filter.mp hpq).2.2]
      _ = pairs.card * (4 * n) := by rw [sum_const, smul_eq_mul]
      _ ≤ (T ×ˢ T).card * (4 * n) := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = 4 * n ^ 3 := by rw [card_product]; ring
  have hQnd_ge : n ^ 4 ≤ 2 * d * Qnd.card := by
    have h4 : 8 * d * n ^ 3 ≤ n ^ 4 := by
      have hle1 : 8 * d ≤ 16 * d := by omega
      have hle2 : 8 * d ≤ n := le_trans hle1 hT
      calc 8 * d * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hle2
        _ = n ^ 4 := by ring
    have hQsum : n ^ 4 ≤ d * (Qdeg.card + Qnd.card) := by
      rw [← hQ_split]
      exact hQ
    nlinarith
  let goodG : AffineSubspace ℝ ℝ² → ℝ² → ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun L p q => Rf.filter (fun M =>
      2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L ∧ line[ℝ, p, x] ∈ R ∧ line[ℝ, q, x] ∈ R)).card)
  let gVal : AffineSubspace ℝ ℝ² → ℕ := fun L =>
    ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).sup (fun pq =>
      if pq.1 ≠ pq.2 then (goodG L pq.1 pq.2).card else 0)
  have hgVal_le : ∀ L, gVal L ≤ n ^ 2 := by
    intro L
    apply Finset.sup_le
    intro pq _
    split_ifs
    · exact (card_filter_le _ _).trans hRf_card
    · exact Nat.zero_le _
  have hQnd_le : Qnd.card ≤ 192 * ∑ L ∈ Rf, gVal L := by
    let Snd := Rf.biUnion (fun L =>
      (((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2)).biUnion (fun pq =>
        (goodG L pq.1 pq.2).biUnion (fun M =>
          ((T.filter (· ∈ M)) ×ˢ (T.filter (· ∈ M))).image (fun xy =>
            ({pq.1, pq.2, xy.1, xy.2} : Finset ℝ²)))))
    have hsub : Qnd ⊆ Snd := by
      intro A hA
      obtain ⟨hAQ, hAnd⟩ := mem_filter.mp hA
      simp only [Q, mem_filter] at hAQ
      obtain ⟨hApow, hAclique⟩ := hAQ
      obtain ⟨hAT, hAcard⟩ := mem_powersetCard.mp hApow
      obtain ⟨p, hp⟩ : A.Nonempty := by rw [← card_pos]; omega
      obtain ⟨q, hq⟩ : (A.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hp]; omega
      have hqA : q ∈ A := mem_of_mem_erase hq
      have hpq : p ≠ q := (ne_of_mem_erase hq).symm
      obtain ⟨x, hx⟩ : ((A.erase p).erase q).Nonempty := by
        rw [← card_pos, card_erase_of_mem hq, card_erase_of_mem hp]; omega
      have hxq : x ≠ q := ne_of_mem_erase hx
      have hxp : x ≠ p := ne_of_mem_erase (mem_of_mem_erase hx)
      have hxA : x ∈ A := mem_of_mem_erase (mem_of_mem_erase hx)
      obtain ⟨y, hy⟩ : (((A.erase p).erase q).erase x).Nonempty := by
        rw [← card_pos, card_erase_of_mem hx, card_erase_of_mem hq, card_erase_of_mem hp]; omega
      have hyx : y ≠ x := ne_of_mem_erase hy
      have hyq : y ≠ q := ne_of_mem_erase (mem_of_mem_erase hy)
      have hyp : y ≠ p := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy))
      have hyA : y ∈ A := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy))
      let L := line[ℝ, p, q]
      let M := line[ℝ, x, y]
      have hLR : L ∈ R := hAclique p hp q hqA hpq
      have hMR : M ∈ R := hAclique x hxA y hyA hyx.symm
      have hpL : p ∈ L := left_mem_affineSpan_pair ℝ p q
      have hqL : q ∈ L := right_mem_affineSpan_pair ℝ p q
      have hxM : x ∈ M := left_mem_affineSpan_pair ℝ x y
      have hyM : y ∈ M := right_mem_affineSpan_pair ℝ x y
      have hxnotL : x ∉ L := fun h => hAnd ⟨p, hp, q, hqA, x, hxA, hpq, hxp.symm, hxq.symm, h⟩
      have hynotL : y ∉ L := fun h => hAnd ⟨p, hp, q, hqA, y, hyA, hpq, hyp.symm, hyq.symm, h⟩
      have hMgood : M ∈ goodG L p q := by
        refine mem_filter.mpr ⟨(hRf_mem M).mpr hMR, ?_⟩
        have hpair : ({x, y} : Finset ℝ²) ⊆
            T.filter (fun z => z ∈ M ∧ z ∉ L ∧ line[ℝ, p, z] ∈ R ∧ line[ℝ, q, z] ∈ R) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hzx | hzy
          · rw [hzx]
            exact mem_filter.mpr ⟨hAT hxA, hxM, hxnotL, hAclique p hp x hxA hxp.symm, hAclique q hqA x hxA hxq.symm⟩
          · rw [hzy]
            exact mem_filter.mpr ⟨hAT hyA, hyM, hynotL, hAclique p hp y hyA hyp.symm, hAclique q hqA y hyA hyq.symm⟩
        calc 2 = ({x, y} : Finset ℝ²).card := (card_pair hyx.symm).symm
          _ ≤ _ := card_le_card hpair
      have hAeq : ({p, q, x, y} : Finset ℝ²) = A := by
        apply eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · have h4 : ({p, q, x, y} : Finset ℝ²).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hyx.symm]
            · simp [hxq.symm, hyq.symm]
            · simp [hpq, hxp.symm, hyp.symm]
          omega
      rw [mem_biUnion]
      refine ⟨L, (hRf_mem L).mpr hLR, ?_⟩
      rw [mem_biUnion]
      refine ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hAT hp, hpL⟩, mem_filter.mpr ⟨hAT hqA, hqL⟩⟩, hpq⟩, ?_⟩
      rw [mem_biUnion]
      refine ⟨M, hMgood, ?_⟩
      rw [mem_image]
      refine ⟨(x, y), mem_product.mpr ⟨mem_filter.mpr ⟨hAT hxA, hxM⟩, mem_filter.mpr ⟨hAT hyA, hyM⟩⟩, hAeq⟩
    calc Qnd.card
      _ ≤ Snd.card := card_le_card hsub
      _ ≤ ∑ L ∈ Rf, ((((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2)).biUnion (fun pq =>
            (goodG L pq.1 pq.2).biUnion (fun M =>
              ((T.filter (· ∈ M)) ×ˢ (T.filter (· ∈ M))).image (fun xy =>
                ({pq.1, pq.2, xy.1, xy.2} : Finset ℝ²))))).card := card_biUnion_le
      _ ≤ ∑ L ∈ Rf, 192 * gVal L := by
          refine sum_le_sum fun L hL => ?_
          have hTL : (T.filter (· ∈ L)).card = 4 := hline_card L ((hRf_mem L).mp hL)
          have hpair_le : (((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2)).card ≤ 12 := by
            have hdiag : ((T.filter (· ∈ L)).image (fun p => (p, p))) ⊆ (T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L)) := by
              intro x hx
              rcases mem_image.mp hx with ⟨p, hp, rfl⟩
              exact mem_product.mpr ⟨hp, hp⟩
            have hdisj : Disjoint (((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2))
                ((T.filter (· ∈ L)).image (fun p => (p, p))) := by
              rw [disjoint_left]
              intro x hx1 hx2
              rcases mem_image.mp hx2 with ⟨p, _, rfl⟩
              exact (mem_filter.mp hx1).2 rfl
            have hunion : (((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2)) ∪
                ((T.filter (· ∈ L)).image (fun p => (p, p))) ⊆ (T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L)) :=
              union_subset (filter_subset _ _) hdiag
            have hcard_u := card_le_card hunion
            rw [card_union_of_disjoint hdisj, card_product, hTL] at hcard_u
            have himg : ((T.filter (· ∈ L)).image (fun p => (p, p))).card = 4 := by
              rw [card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h), hTL]
            omega
          calc _ ≤ ∑ pq ∈ ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2),
                  ((goodG L pq.1 pq.2).biUnion (fun M =>
                    ((T.filter (· ∈ M)) ×ˢ (T.filter (· ∈ M))).image (fun xy =>
                      ({pq.1, pq.2, xy.1, xy.2} : Finset ℝ²)))).card := card_biUnion_le
            _ ≤ ∑ pq ∈ ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2),
                  (16 * gVal L) := by
                refine sum_le_sum fun pq hpq => ?_
                have hne : pq.1 ≠ pq.2 := (mem_filter.mp hpq).2
                have hpq_mem : pq ∈ (T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L)) := (mem_filter.mp hpq).1
                have hg_le : (goodG L pq.1 pq.2).card ≤ gVal L := by
                  have h := Finset.le_sup (f := fun x : ℝ² × ℝ² =>
                    if x.1 ≠ x.2 then (goodG L x.1 x.2).card else 0) hpq_mem
                  rw [if_pos hne] at h
                  exact h
                calc _ ≤ ∑ M ∈ goodG L pq.1 pq.2,
                        (((T.filter (· ∈ M)) ×ˢ (T.filter (· ∈ M))).image (fun xy =>
                          ({pq.1, pq.2, xy.1, xy.2} : Finset ℝ²))).card := card_biUnion_le
                  _ ≤ ∑ M ∈ goodG L pq.1 pq.2, ((T.filter (· ∈ M)) ×ˢ (T.filter (· ∈ M))).card :=
                      sum_le_sum fun _ _ => card_image_le
                  _ = ∑ M ∈ goodG L pq.1 pq.2, 16 := by
                      refine sum_congr rfl fun M hM => ?_
                      have hMR : M ∈ R := (hRf_mem M).mp (mem_filter.mp hM).1
                      rw [card_product, hline_card M hMR]
                  _ = (goodG L pq.1 pq.2).card * 16 := by rw [sum_const, smul_eq_mul]
                  _ ≤ 16 * gVal L := by omega
            _ = (((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).filter (fun pq => pq.1 ≠ pq.2)).card * (16 * gVal L) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ 12 * (16 * gVal L) := Nat.mul_le_mul_right _ hpair_le
            _ = 192 * gVal L := by ring
      _ = 192 * ∑ L ∈ Rf, gVal L := by rw [mul_sum]
  let k := 768 * d
  let F := Rf.filter (fun L => n ^ 2 ≤ k * gVal L)
  have hsum_ge : n ^ 4 ≤ 384 * d * ∑ L ∈ Rf, gVal L := by
    calc n ^ 4 ≤ 2 * d * Qnd.card := hQnd_ge
      _ ≤ 2 * d * (192 * ∑ L ∈ Rf, gVal L) := Nat.mul_le_mul_left _ hQnd_le
      _ = 384 * d * ∑ L ∈ Rf, gVal L := by ring
  have hF_card : n ^ 2 ≤ k * F.card := by
    have hsplit_sum : ∑ L ∈ Rf, gVal L =
        (∑ L ∈ F, gVal L) + (∑ L ∈ Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L)), gVal L) := by
      simpa [F] using (Finset.sum_filter_add_sum_filter_not Rf (fun L => n ^ 2 ≤ k * gVal L) gVal).symm
    have hpart1 : ∑ L ∈ F, gVal L ≤ F.card * n ^ 2 := by
      calc ∑ L ∈ F, gVal L ≤ ∑ _L ∈ F, n ^ 2 := sum_le_sum fun L _ => hgVal_le L
        _ = F.card * n ^ 2 := by rw [sum_const, smul_eq_mul]
    have hpart2 : k * (∑ L ∈ Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L)), gVal L) ≤ Rf.card * n ^ 2 := by
      rw [mul_sum]
      calc ∑ L ∈ Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L)), k * gVal L
        _ ≤ ∑ _L ∈ Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L)), n ^ 2 := by
            refine sum_le_sum fun L hL => ?_
            have := (mem_filter.mp hL).2
            omega
        _ = (Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L))).card * n ^ 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ Rf.card * n ^ 2 := Nat.mul_le_mul_right _ (card_filter_le _ _)
    have hmul : k * (∑ L ∈ Rf, gVal L) ≤ k * F.card * n ^ 2 + n ^ 4 := by
      rw [hsplit_sum, mul_add]
      have h1 : k * ∑ L ∈ F, gVal L ≤ k * F.card * n ^ 2 := by
        calc k * ∑ L ∈ F, gVal L ≤ k * (F.card * n ^ 2) := Nat.mul_le_mul_left _ hpart1
          _ = k * F.card * n ^ 2 := by ring
      have h2 : k * ∑ L ∈ Rf.filter (fun L => ¬ (n ^ 2 ≤ k * gVal L)), gVal L ≤ n ^ 4 := by
        calc _ ≤ Rf.card * n ^ 2 := hpart2
          _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ hRf_card
          _ = n ^ 4 := by ring
      omega
    have hge2 : 2 * n ^ 4 ≤ k * ∑ L ∈ Rf, gVal L := by
      have : k = 2 * (384 * d) := by dsimp [k]; ring
      rw [this, mul_assoc]
      exact Nat.mul_le_mul_left 2 hsum_ge
    have hn2_pos : 0 < n ^ 2 := by positivity
    have : n ^ 2 * n ^ 2 ≤ (k * F.card) * n ^ 2 := by
      have : n ^ 4 = n ^ 2 * n ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right this hn2_pos
  refine ⟨F, (coe_subset.mpr (filter_subset _ _)).trans hRf_sub, hF_card, ?_⟩
  intro L hL
  have hLRf : L ∈ Rf := (mem_filter.mp hL).1
  have hLg : n ^ 2 ≤ k * gVal L := (mem_filter.mp hL).2
  have hTL_card : (T.filter (· ∈ L)).card = 4 := hline_card L ((hRf_mem L).mp hLRf)
  have hprod_ne : ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).Nonempty := by
    rw [← card_pos, card_product, hTL_card]; omega
  obtain ⟨pq, hpq_mem, hpq_max⟩ := Finset.exists_mem_eq_sup _ hprod_ne
    (fun x : ℝ² × ℝ² => if x.1 ≠ x.2 then (goodG L x.1 x.2).card else 0)
  have hpq_ne : pq.1 ≠ pq.2 := by
    by_contra heq
    have hg0 : gVal L = 0 := by
      change ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).sup _ = 0
      rw [hpq_max]; simp [heq]
    rw [hg0, mul_zero] at hLg
    have : 0 < n ^ 2 := by positivity
    omega
  have hp_mem : pq.1 ∈ T.filter (· ∈ L) := (mem_product.mp hpq_mem).1
  have hq_mem : pq.2 ∈ T.filter (· ∈ L) := (mem_product.mp hpq_mem).2
  have hGcard : n ^ 2 ≤ k * (goodG L pq.1 pq.2).card := by
    have hge : gVal L = (goodG L pq.1 pq.2).card := by
      change ((T.filter (· ∈ L)) ×ˢ (T.filter (· ∈ L))).sup _ = _
      rw [hpq_max]; simp [hpq_ne]
    rwa [← hge]
  refine ⟨pq.1, (mem_filter.mp hp_mem).1, pq.2, (mem_filter.mp hq_mem).1,
    (mem_filter.mp hp_mem).2, (mem_filter.mp hq_mem).2, hpq_ne,
    goodG L pq.1 pq.2, (coe_subset.mpr (filter_subset _ _)).trans hRf_sub, hGcard, ?_⟩
  intro M hM
  exact (mem_filter.mp hM).2
