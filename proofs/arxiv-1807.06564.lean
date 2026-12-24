import OMAStatements.S_arxiv_1807_06564

open Finset

namespace OMA.S_arxiv_1807_06564

private noncomputable def aSeq (θ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (m + θ / 2) / (Real.Gamma (m + 1) * Real.Gamma (θ / 2))

private lemma aSeq_zero (θ : ℝ) (hθ : 0 < θ) : aSeq θ 0 = 1 := by
  unfold aSeq
  simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul]
  exact div_self (ne_of_gt (Real.Gamma_pos_of_pos (by linarith)))

private lemma aSeq_succ (θ : ℝ) (hθ : 0 < θ) (m : ℕ) :
    (m + 1 : ℝ) * aSeq θ (m + 1) = (m + θ / 2) * aSeq θ m := by
  unfold aSeq
  have hpos1 : (0 : ℝ) < (m : ℝ) + θ / 2 := by positivity
  have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hg1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + θ / 2) =
      ((m : ℝ) + θ / 2) * Real.Gamma ((m : ℝ) + θ / 2) := by
    push_cast
    rw [show (m : ℝ) + 1 + θ / 2 = ((m : ℝ) + θ / 2) + 1 by ring]
    exact Real.Gamma_add_one (ne_of_gt hpos1)
  have hg2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) =
      ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) := by
    push_cast
    exact Real.Gamma_add_one (ne_of_gt hpos2)
  rw [hg1, hg2]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hpos2
  have hgm1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hpos2)
  have hgth : Real.Gamma (θ / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  field_simp

private lemma aSeq_sum (θ : ℝ) (hθ : 0 < θ) :
    ∀ k : ℕ, 2 * ((k : ℝ) + 1) * aSeq θ (k + 1) = θ * ∑ j ∈ range (k + 1), aSeq θ j
  | 0 => by
    simp only [Nat.cast_zero, zero_add, range_one, sum_singleton, aSeq_zero θ hθ, mul_one]
    have h := aSeq_succ θ hθ 0
    simp only [Nat.cast_zero, zero_add, one_mul, aSeq_zero θ hθ, mul_one] at h
    linarith
  | k + 1 => by
    rw [sum_range_succ, mul_add θ, ← aSeq_sum θ hθ k]
    have h := aSeq_succ θ hθ (k + 1)
    push_cast at h ⊢
    linarith

private noncomputable def W {α : Type*} [Fintype α] [DecidableEq α] (θ : ℝ) (s : Finset α) : ℝ :=
  ∑ X ∈ (univ : Finset (Finpartition s)).filter (fun X => ∀ B ∈ X.parts, Even B.card),
    θ ^ X.parts.card * ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ)

private lemma W_empty {α : Type*} [Fintype α] [DecidableEq α] (θ : ℝ) : W θ (∅ : Finset α) = 1 := by
  unfold W
  have hparts : ∀ X : Finpartition (∅ : Finset α), X.parts = ∅ := by
    intro X
    rw [eq_empty_iff_forall_notMem]
    intro B hB
    have hle : B ⊆ ∅ := by
      rw [← X.sup_parts]
      exact le_sup (f := id) hB
    rw [subset_empty] at hle
    subst hle
    exact X.bot_notMem hB
  have huniv : (univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by
    ext X
    simp only [mem_univ, mem_singleton, true_iff]
    exact Finpartition.ext (by rw [hparts X, hparts ⊥])
  rw [huniv, filter_singleton, if_pos (by simp [hparts ⊥]), sum_singleton, hparts ⊥]
  simp

private lemma W_eq_card {α : Type*} [Fintype α] [DecidableEq α] (θ : ℝ) (hθ : 0 < θ) :
    ∀ k : ℕ, ∀ s : Finset α, s.card = 2 * k →
      W θ s = ((2 * k).factorial : ℝ) * aSeq θ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro s hs
      simp only [mul_zero, card_eq_zero] at hs
      subst hs
      rw [W_empty, Nat.factorial_zero, Nat.cast_one, one_mul, aSeq_zero θ hθ]
    | succ k =>
      intro s hs
      unfold W
      have hne : s.Nonempty := card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hne
      have hex : ∀ X : Finpartition s, ∃ B ∈ X.parts, x₀ ∈ B := fun X => by
        have h := hx₀
        rw [← X.sup_parts, sup_eq_biUnion] at h
        simpa only [id_eq] using mem_biUnion.mp h
      let pick (X : Finpartition s) : Finset α := Classical.choose (hex X)
      have hpick_mem (X : Finpartition s) : pick X ∈ X.parts :=
        (Classical.choose_spec (hex X)).1
      have hpick_x (X : Finpartition s) : x₀ ∈ pick X :=
        (Classical.choose_spec (hex X)).2
      have hpick_uniq (X : Finpartition s) {C : Finset α} (hC : C ∈ X.parts) (hxC : x₀ ∈ C) :
          C = pick X := by
        by_contra hneC
        have hdisj := (supIndep_iff_pairwiseDisjoint.mp X.supIndep) hC (hpick_mem X) hneC
        exact (disjoint_left.mp hdisj) hxC (hpick_x X)
      let S_left := (univ : Finset (Finpartition s)).filter (fun X => ∀ B ∈ X.parts, Even B.card)
      let S_B := s.powerset.filter (fun B => x₀ ∈ B ∧ Even B.card)
      let S_right := S_B.sigma (fun B =>
        (univ : Finset (Finpartition (s \ B))).filter (fun Y => ∀ C ∈ Y.parts, Even C.card))
      have hbij : ∑ X ∈ S_left, θ ^ X.parts.card * ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ) =
          ∑ p ∈ S_right, (θ * ((p.1.card - 1).factorial : ℝ)) *
            (θ ^ p.2.parts.card * ∏ C ∈ p.2.parts, ((C.card - 1).factorial : ℝ)) := by
        refine sum_bij
          (fun X _ => ⟨pick X,
            { parts := X.parts.erase (pick X)
              supIndep := X.supIndep.subset (erase_subset _ _)
              sup_parts := by
                ext y
                simp only [sup_eq_biUnion, id_eq, mem_biUnion, mem_erase, ne_eq, mem_sdiff]
                constructor
                · rintro ⟨C, ⟨hCB, hCX⟩, hyC⟩
                  refine ⟨?_, ?_⟩
                  · rw [← X.sup_parts, sup_eq_biUnion]
                    exact mem_biUnion.mpr ⟨C, hCX, hyC⟩
                  · intro hyB
                    have hdisj := (supIndep_iff_pairwiseDisjoint.mp X.supIndep) hCX (hpick_mem X) hCB
                    exact (disjoint_left.mp hdisj) hyC hyB
                · rintro ⟨hys, hyB⟩
                  rw [← X.sup_parts, sup_eq_biUnion] at hys
                  obtain ⟨C, hCX, hyC⟩ := mem_biUnion.mp hys
                  refine ⟨C, ⟨?_, hCX⟩, hyC⟩
                  rintro rfl
                  exact hyB hyC
              bot_notMem := fun h => X.bot_notMem (mem_of_mem_erase h) }⟩)
          ?_ ?_ ?_ ?_
        · intro X hX
          rw [mem_filter] at hX
          simp only [S_right, mem_sigma, S_B, mem_filter, mem_powerset, mem_univ, true_and]
          refine ⟨⟨?_, hpick_x X, hX.2 (pick X) (hpick_mem X)⟩, fun C hC => hX.2 C (mem_of_mem_erase hC)⟩
          rw [← X.sup_parts]
          exact le_sup (f := id) (hpick_mem X)
        · intro X₁ _ X₂ _ h12
          have hp12 : pick X₁ = pick X₂ := congrArg Sigma.fst h12
          have hparts_erase : X₁.parts.erase (pick X₁) = X₂.parts.erase (pick X₂) :=
            congrArg (fun q : Σ B : Finset α, Finpartition (s \ B) => q.2.parts) h12
          apply Finpartition.ext
          rw [← insert_erase (hpick_mem X₁), ← insert_erase (hpick_mem X₂), hparts_erase, hp12]
        · intro p hp
          simp only [S_right, mem_sigma, S_B, mem_filter, mem_powerset, mem_univ, true_and] at hp
          obtain ⟨⟨hps, hpx, hpeven⟩, hpYeven⟩ := hp
          have hpnot : p.1 ∉ p.2.parts := by
            intro hmem
            have hle : p.1 ⊆ s \ p.1 := by
              rw [← p.2.sup_parts]
              exact le_sup (f := id) hmem
            exact (mem_sdiff.mp (hle hpx)).2 hpx
          let X : Finpartition s :=
            { parts := insert p.1 p.2.parts
              supIndep := by
                rw [supIndep_iff_pairwiseDisjoint, coe_insert]
                refine (supIndep_iff_pairwiseDisjoint.mp p.2.supIndep).insert (fun C hC _ => ?_)
                have hCs : C ⊆ s \ p.1 := by
                  rw [← p.2.sup_parts]
                  exact le_sup (f := id) hC
                exact disjoint_left.mpr (fun y hyp hyC => (mem_sdiff.mp (hCs hyC)).2 hyp)
              sup_parts := by
                rw [sup_insert, id_eq, p.2.sup_parts]
                exact sup_sdiff_cancel_right hps
              bot_notMem := by
                simp only [mem_insert, not_or]
                refine ⟨?_, p.2.bot_notMem⟩
                intro hbot
                rw [bot_eq_empty] at hbot
                rw [← hbot] at hpx
                exact notMem_empty x₀ hpx }
          refine ⟨X, ?_, ?_⟩
          · simp only [S_left, mem_filter, mem_univ, true_and]
            intro C hC
            rcases mem_insert.mp hC with rfl | hCY
            · exact hpeven
            · exact hpYeven C hCY
          · have hpickX : pick X = p.1 := (hpick_uniq X (mem_insert_self p.1 p.2.parts) hpx).symm
            have hsigma_eq : ∀ {B₁ B₂ : Finset α} (hB : B₁ = B₂)
                (Y₁ : Finpartition (s \ B₁)) (Y₂ : Finpartition (s \ B₂)),
                Y₁.parts = Y₂.parts → (⟨B₁, Y₁⟩ : Σ B, Finpartition (s \ B)) = ⟨B₂, Y₂⟩ := by
              rintro B₁ _ rfl Y₁ Y₂ hp'
              congr 1
              exact Finpartition.ext hp'
            refine hsigma_eq hpickX _ p.2 ?_
            show X.parts.erase (pick X) = p.2.parts
            rw [hpickX]
            exact erase_insert hpnot
        · intro X _
          dsimp only
          have hcard : X.parts.card = (X.parts.erase (pick X)).card + 1 :=
            (card_erase_add_one (hpick_mem X)).symm
          have hprod : ∏ C ∈ X.parts, ((C.card - 1).factorial : ℝ) =
              ((pick X).card - 1).factorial *
                ∏ C ∈ X.parts.erase (pick X), ((C.card - 1).factorial : ℝ) :=
            (mul_prod_erase X.parts (fun C => ((C.card - 1).factorial : ℝ)) (hpick_mem X)).symm
          rw [hcard, hprod, pow_succ']
          ring
      rw [hbij]
      simp only [S_right, sum_sigma, ← mul_sum]
      change ∑ B ∈ S_B, (θ * ((B.card - 1).factorial : ℝ)) * W θ (s \ B) =
        ((2 * (k + 1)).factorial : ℝ) * aSeq θ (k + 1)
      have hgroup : ∑ B ∈ S_B, (θ * ((B.card - 1).factorial : ℝ)) * W θ (s \ B) =
          ∑ j ∈ range (k + 1), ∑ B ∈ S_B.filter (fun B => B.card / 2 - 1 = j),
            (θ * ((B.card - 1).factorial : ℝ)) * W θ (s \ B) := by
        symm
        refine sum_fiberwise_of_maps_to (fun B hB => ?_) _
        simp only [S_B, mem_filter, mem_powerset] at hB
        have hpos : 0 < B.card := card_pos.mpr ⟨x₀, hB.2.1⟩
        have hle : B.card ≤ 2 * (k + 1) := hs ▸ card_le_card hB.1
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hB.2.2
        rw [mem_range]
        omega
      rw [hgroup]
      have hterm : ∀ j ∈ range (k + 1),
          ∑ B ∈ S_B.filter (fun B => B.card / 2 - 1 = j),
            (θ * ((B.card - 1).factorial : ℝ)) * W θ (s \ B) =
          θ * ((2 * k + 1).factorial : ℝ) * aSeq θ (k - j) := by
        intro j hj
        rw [mem_range] at hj
        have hconst : ∀ B ∈ S_B.filter (fun B => B.card / 2 - 1 = j),
            (θ * ((B.card - 1).factorial : ℝ)) * W θ (s \ B) =
            θ * ((2 * j + 1).factorial : ℝ) * (((2 * (k - j)).factorial : ℝ) * aSeq θ (k - j)) := by
          intro B hB
          simp only [mem_filter, S_B, mem_powerset] at hB
          obtain ⟨⟨hBs, hxB, heven⟩, hjB⟩ := hB
          have hpos : 0 < B.card := card_pos.mpr ⟨x₀, hxB⟩
          obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
          have hBcard : B.card = 2 * j + 2 := by omega
          have hsBcard : (s \ B).card = 2 * (k - j) := by
            rw [card_sdiff_of_subset hBs, hs, hBcard]
            omega
          have hW := ih (k - j) (by omega) (s \ B) hsBcard
          rw [hW, hBcard, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
        have hcount : (S_B.filter (fun B => B.card / 2 - 1 = j)).card =
            Nat.choose (2 * k + 1) (2 * j + 1) := by
          have hcard_erase : (s.erase x₀).card = 2 * k + 1 := by
            rw [card_erase_of_mem hx₀, hs]
            omega
          rw [← hcard_erase, ← card_powersetCard]
          refine card_bij (fun B _ => B.erase x₀) ?_ ?_ ?_
          · intro B hB
            simp only [mem_filter, S_B, mem_powerset] at hB
            obtain ⟨⟨hBs, hxB, heven⟩, hjB⟩ := hB
            have hpos : 0 < B.card := card_pos.mpr ⟨x₀, hxB⟩
            obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
            have hBcard : B.card = 2 * j + 2 := by omega
            rw [mem_powersetCard]
            refine ⟨erase_subset_erase x₀ hBs, ?_⟩
            rw [card_erase_of_mem hxB, hBcard]
            omega
          · intro B₁ h₁ B₂ h₂ heq
            simp only [mem_filter, S_B] at h₁ h₂
            rw [← insert_erase h₁.1.2.1, ← insert_erase h₂.1.2.1, heq]
          · intro B' hB'
            rw [mem_powersetCard] at hB'
            obtain ⟨hB's, hB'card⟩ := hB'
            have hxB' : x₀ ∉ B' := fun h => (mem_erase.mp (hB's h)).1 rfl
            refine ⟨insert x₀ B', ?_, erase_insert hxB'⟩
            simp only [mem_filter, S_B, mem_powerset]
            have hBcard : (insert x₀ B').card = 2 * j + 2 := by
              rw [card_insert_of_notMem hxB', hB'card]
            refine ⟨⟨insert_subset_iff.mpr ⟨hx₀, hB's.trans (erase_subset _ _)⟩,
              mem_insert_self _ _, ?_⟩, ?_⟩
            · rw [hBcard]
              exact ⟨j + 1, by omega⟩
            · rw [hBcard]
              omega
        rw [hcount]
        have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j + 1 ≤ 2 * k + 1)
        have hsub : 2 * k + 1 - (2 * j + 1) = 2 * (k - j) := by omega
        rw [hsub] at hchoose
        have hchooseR : (Nat.choose (2 * k + 1) (2 * j + 1) : ℝ) *
            ((2 * j + 1).factorial : ℝ) * ((2 * (k - j)).factorial : ℝ) =
            ((2 * k + 1).factorial : ℝ) := by
          exact_mod_cast hchoose
        calc (Nat.choose (2 * k + 1) (2 * j + 1) : ℝ) *
              (θ * ((2 * j + 1).factorial : ℝ) * (((2 * (k - j)).factorial : ℝ) * aSeq θ (k - j)))
            = θ * ((Nat.choose (2 * k + 1) (2 * j + 1) : ℝ) *
                ((2 * j + 1).factorial : ℝ) * ((2 * (k - j)).factorial : ℝ)) * aSeq θ (k - j) := by ring
          _ = θ * ((2 * k + 1).factorial : ℝ) * aSeq θ (k - j) := by rw [hchooseR]
      rw [sum_congr rfl hterm, ← mul_sum]
      have hrefl : ∑ j ∈ range (k + 1), aSeq θ (k - j) = ∑ j ∈ range (k + 1), aSeq θ j := by
        simpa [Nat.add_sub_cancel] using sum_range_reflect (fun j => aSeq θ j) (k + 1)
      rw [hrefl, mul_comm θ, mul_assoc, ← aSeq_sum θ hθ k]
      have hfact : (2 * (k + 1)).factorial = (2 * (k + 1)) * (2 * k + 1).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      rw [hfact]
      push_cast
      ring

end OMA.S_arxiv_1807_06564

open OMA.S_arxiv_1807_06564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_06564.main := by
  intro θ hθ k
  unfold Meven M
  have hterm : ∀ X ∈ (univ : Finset (Finpartition (univ : Finset (Fin (2 * k))))).filter
      (fun X => ∀ B ∈ X.parts, Even B.card),
      θ ^ X.parts.card * Real.Gamma θ * (∏ B ∈ X.parts, Real.Gamma (B.card : ℝ)) /
        Real.Gamma (θ + ((2 * k : ℕ) : ℝ)) =
      (θ ^ X.parts.card * ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ)) *
        (Real.Gamma θ / Real.Gamma (θ + ((2 * k : ℕ) : ℝ))) := by
    intro X _
    have hprod : ∏ B ∈ X.parts, Real.Gamma (B.card : ℝ) =
        ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ) := by
      refine prod_congr rfl (fun B hB => ?_)
      have hne : B.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hemp
        rw [← bot_eq_empty] at hemp
        exact X.bot_notMem (hemp ▸ hB)
      have hpos : 0 < B.card := card_pos.mpr hne
      rw [show (B.card : ℝ) = ((B.card - 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast (Nat.sub_add_cancel hpos).symm]
      exact Real.Gamma_nat_eq_factorial (B.card - 1)
    rw [hprod]
    ring
  rw [sum_congr rfl hterm, ← sum_mul]
  change W θ (univ : Finset (Fin (2 * k))) *
      (Real.Gamma θ / Real.Gamma (θ + ((2 * k : ℕ) : ℝ))) =
    Real.Gamma (2 * k + 1) * Real.Gamma (k + θ / 2) * Real.Gamma θ /
      (Real.Gamma (2 * k + θ) * Real.Gamma (k + 1) * Real.Gamma (θ / 2))
  rw [W_eq_card θ hθ k (univ : Finset (Fin (2 * k))) (by simp)]
  unfold aSeq
  have hfact : Real.Gamma (2 * (k : ℝ) + 1) = ((2 * k).factorial : ℝ) := by
    rw [show (2 : ℝ) * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (2 * k)
  rw [hfact]
  have hden : Real.Gamma (θ + ((2 * k : ℕ) : ℝ)) = Real.Gamma (2 * (k : ℝ) + θ) := by
    congr 1
    push_cast
    ring
  rw [hden]
  ring
