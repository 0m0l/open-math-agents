import OMAStatements.S_mo_345667
import Mathlib

namespace OMA_H_S

theorem weight_min {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Set (Fin m →₀ ℕ)) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, ∑ i, (u i : ℝ) * w i ≤ ∑ i, (v i : ℝ) * w i := by
  have hpwo : S.IsPWO := by
    have : WellQuasiOrderedLE (Fin m →₀ ℕ) := inferInstance
    exact Set.isPWO_of_wellQuasiOrderedLE S
  set M := {u | Minimal (· ∈ S) u} with hM
  have hfin : M.Finite := by
    have ha : IsAntichain (· ≤ ·) M := setOf_minimal_antichain _
    exact ha.finite_of_partiallyWellOrderedOn (hpwo.mono (fun x hx => hx.1))
  have hex : ∀ v ∈ S, ∃ u ∈ M, u ≤ v := by
    intro v hv
    have wf : WellFounded ((· < ·) : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) → Prop) := wellFounded_lt
    obtain ⟨u, hu, hmin⟩ := wf.has_min {u | u ∈ S ∧ u ≤ v} ⟨v, hv, le_refl v⟩
    refine ⟨u, ⟨hu.1, fun y hy hyu => ?_⟩, hu.2⟩
    by_contra hc
    exact hmin y ⟨hy, hyu.trans hu.2⟩ (lt_of_le_not_ge hyu hc)
  have hMne : M.Nonempty := by
    obtain ⟨v, hv⟩ := hS
    obtain ⟨u, hu, _⟩ := hex v hv
    exact ⟨u, hu⟩
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image M (fun u => ∑ i, (u i : ℝ) * w i) hfin hMne
  refine ⟨u, hu.1, fun v hv => ?_⟩
  obtain ⟨u', hu', hle⟩ := hex v hv
  refine le_trans (hmin u' hu') (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) (hw i)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_345667.main := by
  intro m K _ dotR dotZ dotN dualCone toricAlg trop
  classical
  have hsingle : ∀ (i : Fin m) (w : Fin m → ℝ), dotR (Pi.single i 1) w = w i := by
    intro i w
    simp [dotR, Pi.single_apply]
  have hcast : ∀ i : Fin m, (fun j => (((Pi.single i 1 : Fin m → ℤ) j : ℤ) : ℝ)) = Pi.single i (1:ℝ) := by
    intro i; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    have h1 : (∀ w ∈ σ, ∀ i : Fin m, 0 ≤ w i) ↔ (∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ) := by
      constructor
      · intro h i w hw
        rw [hsingle]; exact h w hw i
      · intro h w hw i
        have := h i w hw
        rwa [hsingle] at this
    refine ⟨h1, ?_, ?_⟩
    · intro h i
      apply Algebra.subset_adjoin
      refine ⟨Pi.single i 1, ?_, rfl⟩
      show (fun j => (((Pi.single i 1 : Fin m → ℤ) j : ℤ) : ℝ)) ∈ dualCone σ
      rw [hcast]; exact h i
    · intro h i w hw
      rw [hsingle]
      by_contra hneg
      push Not at hneg
      -- functions supported on exponents nonnegative at w
      let P : (Fin m → ℤ) → Prop := fun u => 0 ≤ ∑ j, (u j : ℝ) * w j
      have key : ∀ x ∈ toricAlg σ, ∀ u ∈ x.coeff.support, P u := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨v, hv, rfl⟩ := hx
          intro u hu
          have : u = v := by
            have := Finsupp.support_single_subset (a := v) (b := (1:K)) (by simpa using hu)
            simpa using this
          subst this
          exact hv w hw
        | algebraMap r =>
          intro u hu
          have : u = 0 := by
            rw [AddMonoidAlgebra.coe_algebraMap] at hu
            have := Finsupp.support_single_subset (a := (0 : Fin m → ℤ)) (b := r) (by simpa using hu)
            simpa using this
          subst this
          simp [P]
        | add x y _ _ hx hy =>
          intro u hu
          rw [AddMonoidAlgebra.coeff_add] at hu
          rcases Finset.mem_union.1 (Finsupp.support_add hu) with h | h
          exacts [hx u h, hy u h]
        | mul x y _ _ hx hy =>
          intro u hu
          have := AddMonoidAlgebra.support_coeff_mul_subset x y hu
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
          have h1 := hx a ha
          have h2 := hy b hb
          simp only [P, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
          linarith
      have := key _ (h i) (Pi.single i 1) (by simp)
      simp only [P] at this
      have e : ∑ j, (((Pi.single i 1 : Fin m → ℤ) j : ℤ) : ℝ) * w j = w i := by
        have := hsingle i w
        simp only [dotR] at this
        rw [← this]
        exact Finset.sum_congr rfl (fun j _ => by rw [← congrFun (hcast i) j])
      rw [e] at this
      linarith
  · intro w
    constructor
    · intro hw f hf
      have hne : {u : Fin m →₀ ℕ | MvPowerSeries.coeff u f ≠ 0}.Nonempty := by
        by_contra h
        apply hf
        ext u
        by_contra hu
        exact h ⟨u, by simpa using hu⟩
      obtain ⟨u, hu, hmin⟩ := OMA_H_S.weight_min w hw _ hne
      refine ⟨u, hu, ?_, fun v hv => hmin v hv⟩
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
    · intro h i
      obtain ⟨u, hu, h0, _⟩ := h (MvPowerSeries.monomial (Finsupp.single i 1) 1) (by
        intro h0
        have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h0
        simp at this)
      have : u = Finsupp.single i 1 := by
        by_contra hne
        exact hu (by rw [MvPowerSeries.coeff_monomial, if_neg hne])
      subst this
      simpa [dotN, Finsupp.single_apply] using h0
  · intro w hw f g hf hg val
    have hadd : ∀ a b : Fin m →₀ ℕ, dotN (a + b) w = dotN a w + dotN b w := by
      intro a b
      simp [dotN, add_mul, Finset.sum_add_distrib]
    have hbdd : ∀ h : MvPowerSeries (Fin m) K,
        BddBelow (Set.range fun u : {u : Fin m →₀ ℕ // MvPowerSeries.coeff u h ≠ 0} => dotN u.1 w) := by
      intro h
      refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
    have hne : ∀ h : MvPowerSeries (Fin m) K, h ≠ 0 → Nonempty {u : Fin m →₀ ℕ // MvPowerSeries.coeff u h ≠ 0} := by
      intro h hh
      by_contra c
      apply hh
      ext u
      by_contra hu
      exact c ⟨⟨u, by simpa using hu⟩⟩
    have hle : ∀ (h : MvPowerSeries (Fin m) K) u, MvPowerSeries.coeff u h ≠ 0 → val h ≤ dotN u w :=
      fun h u hu => ciInf_le (hbdd h) ⟨u, hu⟩
    -- lexicographically refined minimal exponent
    have lead : ∀ h : MvPowerSeries (Fin m) K, h ≠ 0 → ∃ u, MvPowerSeries.coeff u h ≠ 0 ∧ val h = dotN u w ∧
        ∀ v, MvPowerSeries.coeff v h ≠ 0 → dotN v w = dotN u w → toLex u ≤ toLex v := by
      intro h hh
      obtain ⟨u0, hu0⟩ := hne h hh
      obtain ⟨u1, hu1, hmin⟩ := OMA_H_S.weight_min w hw {u | MvPowerSeries.coeff u h ≠ 0} ⟨u0, hu0⟩
      let T : Set (Lex (Fin m →₀ ℕ)) := {v | MvPowerSeries.coeff (ofLex v) h ≠ 0 ∧ dotN (ofLex v) w = dotN u1 w}
      have hT : T.Nonempty := ⟨toLex u1, hu1, rfl⟩
      have wf : WellFounded ((· < ·) : Lex (Fin m →₀ ℕ) → Lex (Fin m →₀ ℕ) → Prop) := wellFounded_lt
      obtain ⟨v, hv, hvmin⟩ := wf.has_min T hT
      refine ⟨ofLex v, hv.1, ?_, ?_⟩
      · rw [hv.2]
        have := hne h hh
        exact le_antisymm (hle h u1 hu1) (le_ciInf fun x => hmin x.1 x.2)
      · intro x hx hxe
        exact not_lt.1 (hvmin (toLex x) ⟨hx, hxe.trans hv.2⟩)
    obtain ⟨a, ha, hva, hal⟩ := lead f hf
    obtain ⟨b, hb, hvb, hbl⟩ := lead g hg
    have hc : MvPowerSeries.coeff (a + b) (f * g) = MvPowerSeries.coeff a f * MvPowerSeries.coeff b g := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_single (a, b) ?_ ?_
      · rintro ⟨x, y⟩ hxy hne'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        by_contra hcon
        have hx := left_ne_zero_of_mul hcon
        have hy := right_ne_zero_of_mul hcon
        have h1 := hle f x hx
        have h2 := hle g y hy
        have h3 : dotN x w + dotN y w = dotN a w + dotN b w := by
          rw [← hadd, ← hadd, hxy]
        have e1 : dotN x w = dotN a w := by linarith
        have e2 : dotN y w = dotN b w := by linarith
        have l1 := hal x hx e1
        have l2 := hbl y hy e2
        have hs : toLex x + toLex y = toLex a + toLex b := congrArg toLex hxy
        have hxa : toLex x = toLex a := by
          rcases l1.lt_or_eq with l | l
          · exact absurd hs (ne_of_gt (add_lt_add_of_lt_of_le l l2))
          · exact l.symm
        have hxa' : x = a := toLex.injective hxa
        subst hxa'
        have hyb : y = b := add_left_cancel hxy
        exact hne' (by rw [hyb])
      · intro h
        exact (h (by simp)).elim
    have hab : MvPowerSeries.coeff (a + b) (f * g) ≠ 0 := by
      rw [hc]; exact mul_ne_zero ha hb
    have hfg : f * g ≠ 0 := by
      intro h; apply hab; rw [h]; simp
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · have := hle _ _ hab
      rw [hadd] at this
      linarith
    · have := hne _ hfg
      refine le_ciInf fun ⟨u, hu⟩ => ?_
      rw [MvPowerSeries.coeff_mul] at hu
      obtain ⟨⟨x, y⟩, hxy, hcon⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have h1 := hle f x (left_ne_zero_of_mul hcon)
      have h2 := hle g y (right_ne_zero_of_mul hcon)
      show val f + val g ≤ dotN u w
      rw [← hxy, hadd]
      linarith
    · intro h
      have := hne _ h
      refine le_ciInf fun ⟨u, hu⟩ => ?_
      rw [map_add] at hu
      by_cases hx : MvPowerSeries.coeff u f = 0
      · rw [hx, zero_add] at hu
        exact le_trans (min_le_right _ _) (hle g u hu)
      · exact le_trans (min_le_left _ _) (hle f u hx)
  · intro f hf
    set S := f.coeff.support with hS
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hf
      rw [hS, Finsupp.support_eq_empty] at h
      exact AddMonoidAlgebra.coeff_injective (by simpa using h)
    have hlin : ∀ u : Fin m → ℤ, IsLinearMap ℝ (fun w => dotZ u w) := by
      intro u
      constructor
      · intro x y; simp [dotZ, mul_add, Finset.sum_add_distrib]
      · intro c x
        simp only [dotZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    have hcont : ∀ u : Fin m → ℤ, Continuous (fun w => dotZ u w) := by
      intro u
      exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
    let C : (Fin m → ℤ) × (Fin m → ℤ) → Set (Fin m → ℝ) := fun p =>
      {w | dotZ p.1 w = dotZ p.2 w ∧ ∀ u ∈ S, dotZ p.1 w ≤ dotZ u w}
    have hC : ∀ p, IsClosed (C p) ∧ Convex ℝ (C p) ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C p, c • w ∈ C p := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · have : C p = {w | dotZ p.1 w = dotZ p.2 w} ∩ ⋂ u ∈ S, {w | dotZ p.1 w ≤ dotZ u w} := by
          ext w; simp [C]
        rw [this]
        exact (isClosed_eq (hcont _) (hcont _)).inter
          (isClosed_biInter fun u _ => isClosed_le (hcont _) (hcont _))
      · intro x hx y hy a b ha hb _
        have e : ∀ u, dotZ u (a • x + b • y) = a * dotZ u x + b * dotZ u y := by
          intro u
          rw [(hlin u).map_add, (hlin u).map_smul, (hlin u).map_smul, smul_eq_mul, smul_eq_mul]
        refine ⟨by rw [e, e, hx.1, hy.1], fun u hu => ?_⟩
        rw [e, e]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 u hu) ha) (mul_le_mul_of_nonneg_left (hy.2 u hu) hb)
      · intro c hc w hw
        have e : ∀ u, dotZ u (c • w) = c * dotZ u w := by
          intro u; rw [(hlin u).map_smul, smul_eq_mul]
        refine ⟨by rw [e, e, hw.1], fun u hu => ?_⟩
        rw [e, e]
        exact mul_le_mul_of_nonneg_left (hw.2 u hu) hc
    let s := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image C
    have hs : ∀ D ∈ s, IsClosed D ∧ Convex ℝ D ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ D, c • w ∈ D := by
      intro D hD
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hD
      exact hC p
    have heq : trop f = ⋃ D ∈ s, D := by
      ext w
      simp only [s, Finset.set_biUnion_finset_image, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨a, ha, b, hb, hab, h⟩
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, h⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, h⟩
        exact ⟨a, ha, b, hb, hab, h⟩
    refine ⟨?_, ?_, ⟨s, hs, heq⟩, ?_⟩
    · rw [heq]
      exact s.finite_toSet.isClosed_biUnion fun D hD => (hs D hD).1
    · intro c hc w hw
      rw [heq] at hw ⊢
      simp only [Set.mem_iUnion] at hw ⊢
      obtain ⟨D, hD, h⟩ := hw
      exact ⟨D, hD, (hs D hD).2.2 c hc.le w h⟩
    · constructor
      · intro h
        by_contra hcard
        have h1 : 1 < S.card := by
          have := hSne.card_pos; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
        have h0 : (0 : Fin m → ℝ) ∈ trop f := by
          refine ⟨a, ha, b, hb, hab, ?_, fun u _ => ?_⟩ <;> simp [dotZ]
        rw [h] at h0
        exact h0
      · intro h
        rw [Set.eq_empty_iff_forall_notMem]
        rintro w ⟨a, ha, b, hb, hab, _⟩
        exact hab (Finset.card_le_one.1 (le_of_eq h) a ha b hb)
