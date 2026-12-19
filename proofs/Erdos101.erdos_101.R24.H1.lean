import OMAReductions.R_Erdos101_erdos_101_R24

/-!
# Proof of Erdos101.erdos_101.R24.H1

Random 2-coloring of `S` yields a `(2, 2)` bipartition `(SL0, SR0, B0)` with
`(3 * η / 8) * |S|^2 ≤ |B0|` (since `C(4, 2) / 2^4 = 6 / 16 = 3 / 8`),
followed by iterative minimum-degree peeling at threshold `(3 * η / 16) * |S|`.
-/

open EuclideanGeometry
open scoped Classical Finset BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R24.H1 := by
  intro S B η hη hB4 hBdense
  by_cases hB0 : B.card = 0
  · have hS0 : S.card = 0 := by
      have hle : η * (S.card : ℝ) ^ 2 ≤ 0 := by simpa [hB0] using hBdense
      have hsq : (S.card : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (S.card : ℝ)]
      have hSR : (S.card : ℝ) = 0 := sq_eq_zero_iff.mp hsq
      exact_mod_cast hSR
    refine ⟨∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.empty_subset _, by simp [hS0], fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hS4 : 4 ≤ S.card := by
    obtain ⟨L0, hL0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
    have hle := Finset.card_filter_le S (fun p => p ∈ L0)
    rw [hB4 L0 hL0] at hle
    exact hle
  -- Step 1: Random 2-coloring c : S → Bool gives (SL0, SR0, B0) with |B0| ≥ (3*η/8) * |S|^2.
  let Col := {p // p ∈ S} → Bool
  let partL : Col → Finset ℝ² := fun c => S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = false)
  let partR : Col → Finset ℝ² := fun c => S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = true)
  let bal : Col → AffineSubspace ℝ ℝ² → Prop := fun c L =>
    ((partL c).filter (fun p => p ∈ L)).card = 2 ∧ ((partR c).filter (fun p => p ∈ L)).card = 2
  -- For each L ∈ B, at least 6 * 2^(|S| - 4) colorings balance L.
  have hcount_L : ∀ L ∈ B, 6 * 2 ^ (S.card - 4) ≤ (Finset.univ.filter (fun c : Col => bal c L)).card := by
    intro L hL
    let FL := S.filter (fun p => p ∈ L)
    have hFL_card : FL.card = 4 := hB4 L hL
    have hFL_sub : FL ⊆ S := Finset.filter_subset _ _
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < FL.card)
    have hcard3 : (FL.erase p0).card = 3 := by
      rw [Finset.card_erase_of_mem hp0, hFL_card]
    obtain ⟨p1, p2, p3, h12, h13, h23, herase⟩ := Finset.card_eq_three.mp hcard3
    have hp1_er : p1 ∈ FL.erase p0 := by rw [herase]; simp
    have hp2_er : p2 ∈ FL.erase p0 := by rw [herase]; simp
    have hp3_er : p3 ∈ FL.erase p0 := by rw [herase]; simp
    have h01 : p0 ≠ p1 := (Finset.mem_erase.mp hp1_er).1.symm
    have h02 : p0 ≠ p2 := (Finset.mem_erase.mp hp2_er).1.symm
    have h03 : p0 ≠ p3 := (Finset.mem_erase.mp hp3_er).1.symm
    have hp1 : p1 ∈ FL := (Finset.mem_erase.mp hp1_er).2
    have hp2 : p2 ∈ FL := (Finset.mem_erase.mp hp2_er).2
    have hp3 : p3 ∈ FL := (Finset.mem_erase.mp hp3_er).2
    have hFL_eq : FL = {p0, p1, p2, p3} := by
      rw [← Finset.insert_erase hp0, herase]
    -- 6 balanced patterns on Fin 4 → Bool.
    let Pats : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun f : Fin 4 → Bool => (Finset.univ.filter (fun i => f i = false)).card = 2)
    have hPats_card : Pats.card = 6 := by decide
    let emb : (Fin 4 → Bool) × ({p // p ∈ S \ FL} → Bool) → Col := fun ⟨f, rest⟩ x =>
      if h0 : x.1 = p0 then f 0
      else if h1 : x.1 = p1 then f 1
      else if h2 : x.1 = p2 then f 2
      else if h3 : x.1 = p3 then f 3
      else rest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        rw [hFL_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0, h1, h2, h3⟩⟩⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨f1, r1⟩ ⟨f2, r2⟩ hEq
      have hf : f1 = f2 := by
        funext i
        fin_cases i
        · have := congrFun hEq ⟨p0, hFL_sub hp0⟩; simpa [emb] using this
        · have := congrFun hEq ⟨p1, hFL_sub hp1⟩; simpa [emb, h01.symm] using this
        · have := congrFun hEq ⟨p2, hFL_sub hp2⟩; simpa [emb, h02.symm, h12.symm] using this
        · have := congrFun hEq ⟨p3, hFL_sub hp3⟩; simpa [emb, h03.symm, h13.symm, h23.symm] using this
      have hr : r1 = r2 := by
        funext x
        have hxS : x.1 ∈ S := (Finset.mem_sdiff.mp x.2).1
        have hxNot : x.1 ∉ ({p0, p1, p2, p3} : Finset ℝ²) := hFL_eq ▸ (Finset.mem_sdiff.mp x.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxNot
        have := congrFun hEq ⟨x.1, hxS⟩
        simpa [emb, hxNot.1, hxNot.2.1, hxNot.2.2.1, hxNot.2.2.2] using this
      exact Prod.ext hf hr
    let idxPt : Fin 4 → ℝ² := ![p0, p1, p2, p3]
    have hidx_inj : Function.Injective idxPt := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [idxPt] at hij ⊢ <;>
        first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
              | exact absurd hij.symm h01 | exact absurd hij h12 | exact absurd hij h13
              | exact absurd hij.symm h02 | exact absurd hij.symm h12 | exact absurd hij h23
              | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23
    have hemb_bal : ∀ f ∈ Pats, ∀ rest : {p // p ∈ S \ FL} → Bool, bal (emb (f, rest)) L := by
      intro f hf rest
      have hf2 : (Finset.univ.filter (fun i : Fin 4 => f i = false)).card = 2 :=
        (Finset.mem_filter.mp hf).2
      have hL_eq : (partL (emb (f, rest))).filter (fun p => p ∈ L) =
          (Finset.univ.filter (fun i : Fin 4 => f i = false)).image idxPt := by
        ext p
        simp only [partL, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hpS, _, hcol⟩, hpL⟩
          have hpFL : p ∈ ({p0, p1, p2, p3} : Finset ℝ²) :=
            hFL_eq ▸ Finset.mem_filter.mpr ⟨hpS, hpL⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpFL
          rcases hpFL with rfl | rfl | rfl | rfl
          · exact ⟨0, by simpa [emb] using hcol, rfl⟩
          · exact ⟨1, by simpa [emb, h01.symm] using hcol, rfl⟩
          · exact ⟨2, by simpa [emb, h02.symm, h12.symm] using hcol, rfl⟩
          · exact ⟨3, by simpa [emb, h03.symm, h13.symm, h23.symm] using hcol, rfl⟩
        · rintro ⟨i, hfi, rfl⟩
          fin_cases i
          · exact ⟨⟨hFL_sub hp0, hFL_sub hp0, by simpa [emb, idxPt] using hfi⟩,
              (Finset.mem_filter.mp hp0).2⟩
          · exact ⟨⟨hFL_sub hp1, hFL_sub hp1, by simpa [emb, idxPt, h01.symm] using hfi⟩,
              (Finset.mem_filter.mp hp1).2⟩
          · exact ⟨⟨hFL_sub hp2, hFL_sub hp2, by simpa [emb, idxPt, h02.symm, h12.symm] using hfi⟩,
              (Finset.mem_filter.mp hp2).2⟩
          · exact ⟨⟨hFL_sub hp3, hFL_sub hp3,
              by simpa [emb, idxPt, h03.symm, h13.symm, h23.symm] using hfi⟩,
              (Finset.mem_filter.mp hp3).2⟩
      have hcardL : ((partL (emb (f, rest))).filter (fun p => p ∈ L)).card = 2 := by
        rw [hL_eq, Finset.card_image_of_injective _ hidx_inj, hf2]
      have hR_eq : (partR (emb (f, rest))).filter (fun p => p ∈ L) =
          FL \ ((partL (emb (f, rest))).filter (fun p => p ∈ L)) := by
        ext p
        simp only [partL, partR, FL, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpS, _, htr⟩, hpL⟩
          refine ⟨⟨hpS, hpL⟩, ?_⟩
          rintro ⟨⟨_, _, hfl⟩, _⟩
          rw [htr] at hfl
          exact Bool.noConfusion hfl
        · rintro ⟨⟨hpS, hpL⟩, hnotL⟩
          refine ⟨⟨hpS, hpS, ?_⟩, hpL⟩
          cases hval : emb (f, rest) ⟨p, hpS⟩
          · exfalso; exact hnotL ⟨⟨hpS, hpS, hval⟩, hpL⟩
          · rfl
      have hsubL : (partL (emb (f, rest))).filter (fun p => p ∈ L) ⊆ FL := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpL', hpinL⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpL').1, hpinL⟩
      have hcardR : ((partR (emb (f, rest))).filter (fun p => p ∈ L)).card = 2 := by
        rw [hR_eq, Finset.card_sdiff_of_subset hsubL, hFL_card, hcardL]
      exact ⟨hcardL, hcardR⟩
    let Dom := Pats ×ˢ (Finset.univ : Finset ({p // p ∈ S \ FL} → Bool))
    have hDom_card : Dom.card = 6 * 2 ^ (S.card - 4) := by
      rw [Finset.card_product, hPats_card, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff_of_subset hFL_sub, hFL_card]
    have hsub : Dom.image emb ⊆ Finset.univ.filter (fun c : Col => bal c L) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨f, rest⟩, hmem, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_bal f (Finset.mem_product.mp hmem).1 rest⟩
    rw [← hDom_card, ← Finset.card_image_of_injective _ hemb_inj]
    exact Finset.card_le_card hsub
  -- Double count over c : Col and L ∈ B.
  have hdouble : ∑ c : Col, (B.filter (fun L => bal c L)).card =
      ∑ L ∈ B, (Finset.univ.filter (fun c : Col => bal c L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : B.card * (6 * 2 ^ (S.card - 4)) ≤ ∑ c : Col, (B.filter (fun L => bal c L)).card := by
    rw [hdouble]
    calc B.card * (6 * 2 ^ (S.card - 4)) = ∑ _L ∈ B, (6 * 2 ^ (S.card - 4)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ B, (Finset.univ.filter (fun c : Col => bal c L)).card :=
          Finset.sum_le_sum hcount_L
  have hCol_card : (Finset.univ : Finset Col).card = 2 ^ S.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hex_c : ∃ c : Col, (3 * η / 8) * (S.card : ℝ) ^ 2 ≤ ((B.filter (fun L => bal c L)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    have hstrict : ∑ c : Col, ((B.filter (fun L => bal c L)).card : ℝ) <
        ∑ _c : Col, ((3 * η / 8) * (S.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
    rw [Finset.sum_const, hCol_card, nsmul_eq_mul] at hstrict
    push_cast at hstrict
    have hsumR : (B.card : ℝ) * (6 * (2 : ℝ) ^ (S.card - 4)) ≤
        ∑ c : Col, ((B.filter (fun L => bal c L)).card : ℝ) := by
      have hR := Nat.cast_le (α := ℝ).mpr hsum_ge
      push_cast at hR
      exact hR
    have hpow : (2 : ℝ) ^ S.card = 16 * (2 : ℝ) ^ (S.card - 4) := by
      have hadd : S.card = (S.card - 4) + 4 := by omega
      conv_lhs => rw [hadd, pow_add]
      norm_num
      ring
    have hprod_ge : (2 : ℝ) ^ S.card * ((3 * η / 8) * (S.card : ℝ) ^ 2) ≤
        (B.card : ℝ) * (6 * (2 : ℝ) ^ (S.card - 4)) := by
      rw [hpow]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (S.card - 4) := by positivity
      nlinarith
    linarith
  obtain ⟨c0, hc0⟩ := hex_c
  let SL0 := partL c0
  let SR0 := partR c0
  let B0 := B.filter (fun L => bal c0 L)
  have hSL0_sub : SL0 ⊆ S := Finset.filter_subset _ _
  have hSR0_sub : SR0 ⊆ S := Finset.filter_subset _ _
  have hdisj0 : Disjoint SL0 SR0 := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hp, hfl⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, htr⟩
    rw [hfl] at htr
    exact Bool.noConfusion htr
  -- Step 2: Peel SL0 ∪ SR0 at threshold θ = (3 * η / 16) * |S|.
  let θ : ℝ := (3 * η / 16) * (S.card : ℝ)
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hpeel : ∀ (k : ℕ) (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL.card + SR.card = k →
      SL ⊆ SL0 → SR ⊆ SR0 → B' ⊆ B0 →
      (∀ L ∈ B', (SL.filter (fun p => p ∈ L)).card = 2 ∧ (SR.filter (fun p => p ∈ L)).card = 2) →
      (3 * η / 8) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) + ((S.card - k : ℕ) : ℝ) * θ →
      ∃ (SL' SR' : Finset ℝ²) (B'' : Finset (AffineSubspace ℝ ℝ²)),
        SL' ⊆ S ∧ SR' ⊆ S ∧ Disjoint SL' SR' ∧ B'' ⊆ B ∧
        (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) ∧
        (∀ L ∈ B'', (SL'.filter (fun p => p ∈ L)).card = 2 ∧ (SR'.filter (fun p => p ∈ L)).card = 2) ∧
        ∀ p ∈ SL' ∪ SR', θ ≤ ((B''.filter (fun L => p ∈ L)).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro SL SR B' hk hSL hSR hB' hbal hinv
      by_cases hgood : ∀ p ∈ SL ∪ SR, θ ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨SL, SR, B', hSL.trans hSL0_sub, hSR.trans hSR0_sub,
          hdisj0.mono hSL hSR, hB'.trans (Finset.filter_subset _ _), ?_, hbal, hgood⟩
        have hsub_le : ((S.card - k : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sub_le S.card k
        have hmul : ((S.card - k : ℕ) : ℝ) * θ ≤ (3 * η / 16) * (S.card : ℝ) ^ 2 := by
          have : (S.card : ℝ) * θ = (3 * η / 16) * (S.card : ℝ) ^ 2 := by dsimp only [θ]; ring
          nlinarith
        linarith
      · push Not at hgood
        obtain ⟨p, hpU, hpdeg⟩ := hgood
        let B_hit := B'.filter (fun L => p ∈ L)
        let B1 := B' \ B_hit
        have hB1_sub : B1 ⊆ B' := Finset.sdiff_subset
        have hB1_card : (B'.card : ℝ) = (B1.card : ℝ) + (B_hit.card : ℝ) := by
          have hsub : B_hit ⊆ B' := Finset.filter_subset _ _
          have h1 : B1.card = B'.card - B_hit.card := Finset.card_sdiff_of_subset hsub
          have h2 : B_hit.card ≤ B'.card := Finset.card_le_card hsub
          have h3 : B'.card = B1.card + B_hit.card := by omega
          exact_mod_cast h3
        have hk_le_S : k ≤ S.card := by
          have hdisj' : Disjoint SL SR := hdisj0.mono hSL hSR
          have hunion : (SL ∪ SR).card = SL.card + SR.card := Finset.card_union_of_disjoint hdisj'
          have hsubU : SL ∪ SR ⊆ S := Finset.union_subset (hSL.trans hSL0_sub) (hSR.trans hSR0_sub)
          have hle := Finset.card_le_card hsubU
          omega
        rcases Finset.mem_union.mp hpU with hpL | hpR
        · let SL1 := SL.erase p
          have hSL1_card : SL1.card + SR.card = k - 1 := by
            have h1 : SL1.card = SL.card - 1 := Finset.card_erase_of_mem hpL
            have hpos : 1 ≤ SL.card := Finset.card_pos.mpr ⟨p, hpL⟩
            omega
          have hk_pos : 1 ≤ k := by
            have : 1 ≤ SL.card := Finset.card_pos.mpr ⟨p, hpL⟩
            omega
          have hS_step : ((S.card - (k - 1) : ℕ) : ℝ) = ((S.card - k : ℕ) : ℝ) + 1 := by
            have : S.card - (k - 1) = (S.card - k) + 1 := by omega
            exact_mod_cast this
          have hinv1 : (3 * η / 8) * (S.card : ℝ) ^ 2 ≤ (B1.card : ℝ) + ((S.card - (k - 1) : ℕ) : ℝ) * θ := by
            rw [hS_step]; linarith
          have hbal1 : ∀ L ∈ B1,
              (SL1.filter (fun q => q ∈ L)).card = 2 ∧ (SR.filter (fun q => q ∈ L)).card = 2 := by
            intro L hL
            have hLB' : L ∈ B' := (Finset.mem_sdiff.mp hL).1
            have hpnotL : p ∉ L := by
              have hnot := (Finset.mem_sdiff.mp hL).2
              simp only [B_hit, Finset.mem_filter, hLB', true_and] at hnot
              exact hnot
            have hfilt : SL1.filter (fun q => q ∈ L) = SL.filter (fun q => q ∈ L) := by
              ext q
              simp only [SL1, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqSL⟩, hqL⟩; exact ⟨hqSL, hqL⟩
              · rintro ⟨hqSL, hqL⟩; exact ⟨⟨fun h => hpnotL (h ▸ hqL), hqSL⟩, hqL⟩
            rw [hfilt]
            exact hbal L hLB'
          exact ih (k - 1) (by omega) SL1 SR B1 hSL1_card
            ((Finset.erase_subset p SL).trans hSL) hSR (hB1_sub.trans hB') hbal1 hinv1
        · let SR1 := SR.erase p
          have hSR1_card : SL.card + SR1.card = k - 1 := by
            have h1 : SR1.card = SR.card - 1 := Finset.card_erase_of_mem hpR
            have hpos : 1 ≤ SR.card := Finset.card_pos.mpr ⟨p, hpR⟩
            omega
          have hk_pos : 1 ≤ k := by
            have : 1 ≤ SR.card := Finset.card_pos.mpr ⟨p, hpR⟩
            omega
          have hS_step : ((S.card - (k - 1) : ℕ) : ℝ) = ((S.card - k : ℕ) : ℝ) + 1 := by
            have : S.card - (k - 1) = (S.card - k) + 1 := by omega
            exact_mod_cast this
          have hinv1 : (3 * η / 8) * (S.card : ℝ) ^ 2 ≤ (B1.card : ℝ) + ((S.card - (k - 1) : ℕ) : ℝ) * θ := by
            rw [hS_step]; linarith
          have hbal1 : ∀ L ∈ B1,
              (SL.filter (fun q => q ∈ L)).card = 2 ∧ (SR1.filter (fun q => q ∈ L)).card = 2 := by
            intro L hL
            have hLB' : L ∈ B' := (Finset.mem_sdiff.mp hL).1
            have hpnotL : p ∉ L := by
              have hnot := (Finset.mem_sdiff.mp hL).2
              simp only [B_hit, Finset.mem_filter, hLB', true_and] at hnot
              exact hnot
            have hfilt : SR1.filter (fun q => q ∈ L) = SR.filter (fun q => q ∈ L) := by
              ext q
              simp only [SR1, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqSR⟩, hqL⟩; exact ⟨hqSR, hqL⟩
              · rintro ⟨hqSR, hqL⟩; exact ⟨⟨fun h => hpnotL (h ▸ hqL), hqSR⟩, hqL⟩
            rw [hfilt]
            exact hbal L hLB'
          exact ih (k - 1) (by omega) SL SR1 B1 hSR1_card
            hSL ((Finset.erase_subset p SR).trans hSR) (hB1_sub.trans hB') hbal1 hinv1
  have hcard0 : SL0.card + SR0.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj0]
    congr 1
    ext p
    simp only [SL0, SR0, partL, partR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      cases hval : c0 ⟨p, hp⟩
      · left; exact ⟨hp, hp, hval⟩
      · right; exact ⟨hp, hp, hval⟩
  exact hpeel S.card SL0 SR0 B0 hcard0 Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl
    (fun L hL => (Finset.mem_filter.mp hL).2)
    (by rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact hc0)
