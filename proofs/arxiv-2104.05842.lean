import OMAStatements.S_arxiv_2104_05842
import Mathlib

open OMA.S_arxiv_2104_05842
open scoped BigOperators Classical

private lemma orbit_chart_polyannulus {X : Type} (O : Finset X) (N k : ℕ) (hN : 1 ≤ N)
    (B : Fin N → Set X)
    (x : Fin N → Fin k → X → ℂ) (C h : ℝ)
    (hOne : O.Nonempty) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hcov : ∀ s ∈ O, ∃ α : Fin N, s ∈ B α)
    (hnorm : ∀ α : Fin N, ∀ s ∈ O.filter (· ∈ B α), ∀ i : Fin k,
      0 < ‖x α i s‖ ∧ ‖x α i s‖ < 1)
    (hsum : ∀ α : Fin N, ∀ i : Fin k,
      ∑ s ∈ O.filter (· ∈ B α), (-Real.log ‖x α i s‖) ≤ C * (O.card : ℝ) * h) :
    let ε : ℝ := Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h))
    ∃ α : Fin N,
      let good := (O.filter (· ∈ B α)).filter (fun s => ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1)
      O.card ≤ 2 * N * good.card := by
  intro ε
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_ge : O.card ≤ ∑ α : Fin N, (O.filter (· ∈ B α)).card := by
    have hsub : O ⊆ Finset.univ.biUnion (fun α : Fin N => O.filter (· ∈ B α)) := by
      intro s hs
      obtain ⟨α, hα⟩ := hcov s hs
      exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finset.mem_filter.mpr ⟨hs, hα⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  obtain ⟨α, _, hα_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun α => (O.filter (· ∈ B α)).card) hN_ne
  let Oα : Finset X := O.filter (· ∈ B α)
  have hO_le : O.card ≤ N * Oα.card := by
    calc O.card ≤ ∑ β : Fin N, (O.filter (· ∈ B β)).card := hsum_ge
      _ ≤ ∑ _β : Fin N, Oα.card := Finset.sum_le_sum fun β _ => hα_max β (Finset.mem_univ β)
      _ = N * Oα.card := by simp [Oα]
  have hOα_ne : Oα.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    push Not at h0
    have hO0 : Oα.card = 0 := Nat.eq_zero_of_le_zero h0
    rw [hO0, mul_zero] at hO_le
    exact not_le_of_gt (Finset.card_pos.mpr hOne) hO_le
  refine ⟨α, ?_⟩
  let good : Finset X := Oα.filter (fun s => ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1)
  by_cases hk : k = 0
  · subst hk
    have hge : good = Oα := by
      ext s; simp [good]
    change O.card ≤ 2 * N * good.card
    rw [hge]
    calc O.card ≤ N * Oα.card := hO_le
      _ ≤ 2 * N * Oα.card := Nat.mul_le_mul_right _ (by omega)
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hOα_real : (O.card : ℝ) ≤ (N : ℝ) * (Oα.card : ℝ) := by exact_mod_cast hO_le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hCh_pos : 0 < C * h := by
      obtain ⟨s0, hs0⟩ := hOα_ne
      have hi0 : 0 < (-Real.log ‖x α ⟨0, hk_pos⟩ s0‖) := by
        have := hnorm α s0 hs0 ⟨0, hk_pos⟩
        exact neg_pos.mpr (Real.log_neg this.1 this.2)
      have hsum_pos : 0 < ∑ s ∈ Oα, (-Real.log ‖x α ⟨0, hk_pos⟩ s‖) :=
        Finset.sum_pos' (fun s hs => by
          have := hnorm α s hs ⟨0, hk_pos⟩
          exact neg_nonneg.mpr (Real.log_nonpos this.1.le this.2.le)) ⟨s0, hs0, hi0⟩
      have hle : 0 < C * (O.card : ℝ) * h := lt_of_lt_of_le hsum_pos (hsum α ⟨0, hk_pos⟩)
      have hOpos : (0 : ℝ) < (O.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hOne
      nlinarith
    let bad (i : Fin k) : Finset X := Oα.filter (fun s => ‖x α i s‖ ≤ ε)
    have hbad_le : ∀ i : Fin k, 2 * k * (bad i).card ≤ Oα.card := by
      intro i
      have hT_pos : 0 < 2 * (k : ℝ) * (N : ℝ) * C * h := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk_r) hN_pos) hCh_pos
        linarith
      have hmarkov : ((bad i).card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h) ≤
          ∑ s ∈ Oα, (-Real.log ‖x α i s‖) := by
        have h1 : ((bad i).card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h) =
            ∑ _s ∈ bad i, (2 * (k : ℝ) * (N : ℝ) * C * h) := by simp
        rw [h1]
        calc ∑ _s ∈ bad i, (2 * (k : ℝ) * (N : ℝ) * C * h)
            ≤ ∑ s ∈ bad i, (-Real.log ‖x α i s‖) := Finset.sum_le_sum fun s hs => by
              have hso : s ∈ Oα := (Finset.mem_filter.mp hs).1
              have hleε : ‖x α i s‖ ≤ ε := (Finset.mem_filter.mp hs).2
              have hpos : 0 < ‖x α i s‖ := (hnorm α s hso i).1
              have hlog : Real.log ‖x α i s‖ ≤ -(2 * (k : ℝ) * (N : ℝ) * C * h) := by
                have := Real.log_le_log hpos hleε
                simpa [ε, Real.log_exp] using this
              linarith
          _ ≤ ∑ s ∈ Oα, (-Real.log ‖x α i s‖) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ => by
                have := hnorm α s hs i
                exact neg_nonneg.mpr (Real.log_nonpos this.1.le this.2.le)
      have hbound : ((bad i).card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h) ≤
          (Oα.card : ℝ) * ((N : ℝ) * C * h) := by
        calc ((bad i).card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h)
            ≤ C * (O.card : ℝ) * h := le_trans hmarkov (hsum α i)
          _ ≤ C * ((N : ℝ) * (Oα.card : ℝ)) * h := by nlinarith
          _ = (Oα.card : ℝ) * ((N : ℝ) * C * h) := by ring
      have hreal : 2 * (k : ℝ) * ((bad i).card : ℝ) ≤ (Oα.card : ℝ) := by
        have hfac : 0 < (N : ℝ) * C * h := by rw [mul_assoc]; exact mul_pos hN_pos hCh_pos
        nlinarith
      exact_mod_cast hreal
    let badAll : Finset X := Finset.univ.biUnion bad
    have hbadAll_le : 2 * badAll.card ≤ Oα.card := by
      have hsum_bad : 2 * k * badAll.card ≤ k * Oα.card := by
        calc 2 * k * badAll.card
            ≤ 2 * k * ∑ i : Fin k, (bad i).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ i : Fin k, (2 * k * (bad i).card) := by rw [Finset.mul_sum]
          _ ≤ ∑ _i : Fin k, Oα.card := Finset.sum_le_sum fun i _ => hbad_le i
          _ = k * Oα.card := by simp
      exact Nat.le_of_mul_le_mul_left (by linarith) hk_pos
    have hpart : Oα.card ≤ good.card + badAll.card := by
      have hsub : Oα ⊆ good ∪ badAll := by
        intro s hs
        by_cases hg : ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hg⟩)
        · push Not at hg
          obtain ⟨i, hi⟩ := hg
          have hlt1 : ‖x α i s‖ < 1 := (hnorm α s hs i).2
          have hleε : ‖x α i s‖ ≤ ε := by
            by_contra hgt
            exact not_lt_of_ge (hi (lt_of_not_ge hgt)) hlt1
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨hs, hleε⟩⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hgood2 : Oα.card ≤ 2 * good.card := by omega
    calc O.card ≤ N * Oα.card := hO_le
      _ ≤ N * (2 * good.card) := Nat.mul_le_mul_left _ hgood2
      _ = 2 * N * good.card := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_05842.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X O N k hN B x C h hOne hC hh hcov hnorm hsum
    exact orbit_chart_polyannulus O N k hN B x C h hOne hC hh hcov hnorm hsum
  · intro X O A f hAO hA
    have hid : ∀ z : ℂ, max 0 (Real.log ‖z⁻¹‖) = max 0 (-Real.log ‖z‖) := fun z => by
      simp [norm_inv, Real.log_inv]
    refine ⟨hid, ?_⟩
    calc ∑ s ∈ A, (-Real.log ‖f s‖)
        ≤ ∑ s ∈ A, max 0 (-Real.log ‖f s‖) :=
          Finset.sum_le_sum fun s _ => le_max_right _ _
      _ = ∑ s ∈ A, max 0 (Real.log ‖(f s)⁻¹‖) :=
          Finset.sum_congr rfl fun s _ => (hid (f s)).symm
      _ ≤ ∑ s ∈ O, max 0 (Real.log ‖(f s)⁻¹‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAO fun s _ _ => le_max_left _ _
  · intro X ι _ S O N k hN B x C h hC hh hdisj hunion hne hcov hnorm hsum ε inPoly
    have hO_sub : ∀ j : ι, O j ⊆ S := fun j => by
      rw [← hunion]
      exact Finset.subset_biUnion_of_mem O (Finset.mem_univ j)
    have hS_card : S.card = ∑ j : ι, (O j).card := by
      rw [← hunion, Finset.card_biUnion hdisj]
    have hper : ∀ j : ι, ∃ α : Fin N,
        (O j).card ≤ 2 * N * ((O j).filter (fun s => inPoly α s)).card := by
      intro j
      obtain ⟨α, hα⟩ := orbit_chart_polyannulus (O j) N k hN B x C h (hne j) hC hh
        (fun s hs => hcov s (hO_sub j hs))
        (fun β s hs i => hnorm β s (Finset.filter_subset_filter _ (hO_sub j) hs) i)
        (hsum j)
      refine ⟨α, ?_⟩
      have heq : ((O j).filter (· ∈ B α)).filter (fun s => ∀ i : Fin k, ε < ‖x α i s‖ ∧ ‖x α i s‖ < 1) =
          (O j).filter (fun s => inPoly α s) := by
        ext s; simp [inPoly, and_assoc]
      rwa [heq] at hα
    have hU : S.card ≤ 2 * N * (S.filter (fun s => ∃ α : Fin N, inPoly α s)).card := by
      have hcard_u : (S.filter (fun s => ∃ α : Fin N, inPoly α s)).card =
          ∑ j : ι, ((O j).filter (fun s => ∃ α : Fin N, inPoly α s)).card := by
        rw [← hunion, Finset.filter_biUnion, Finset.card_biUnion]
        exact hdisj.mono fun j => Finset.filter_subset _ _
      rw [hS_card, hcard_u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨α, hα⟩ := hper j
      calc (O j).card
          ≤ 2 * N * ((O j).filter (fun s => inPoly α s)).card := hα
        _ ≤ 2 * N * ((O j).filter (fun s => ∃ β : Fin N, inPoly β s)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card fun s hs => by
              simp only [Finset.mem_filter] at hs ⊢
              exact ⟨hs.1, ⟨α, hs.2⟩⟩)
    refine ⟨hU, ?_⟩
    have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨α, _, hα_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun β : Fin N => (S.filter (fun s => inPoly β s)).card) hN_ne
    refine ⟨α, ?_⟩
    have hsum_α : (S.filter (fun s => ∃ β : Fin N, inPoly β s)).card ≤
        N * (S.filter (fun s => inPoly α s)).card := by
      have hsub : S.filter (fun s => ∃ β : Fin N, inPoly β s) ⊆
          Finset.univ.biUnion (fun β : Fin N => S.filter (fun s => inPoly β s)) := by
        intro s hs
        obtain ⟨hsS, β, hβ⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β, Finset.mem_filter.mpr ⟨hsS, hβ⟩⟩
      calc (S.filter (fun s => ∃ β : Fin N, inPoly β s)).card
          ≤ ∑ β : Fin N, (S.filter (fun s => inPoly β s)).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ _β : Fin N, (S.filter (fun s => inPoly α s)).card :=
            Finset.sum_le_sum fun β _ => hα_max β (Finset.mem_univ β)
        _ = N * (S.filter (fun s => inPoly α s)).card := by simp
    calc S.card
        ≤ 2 * N * (S.filter (fun s => ∃ β : Fin N, inPoly β s)).card := hU
      _ ≤ 2 * N * (N * (S.filter (fun s => inPoly α s)).card) := Nat.mul_le_mul_left _ hsum_α
      _ = 2 * N * N * (S.filter (fun s => inPoly α s)).card := by ring
