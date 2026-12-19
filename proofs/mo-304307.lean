import OMAStatements.S_mo_304307
import Mathlib

open Module Submodule

namespace MiquelCircles

-- Three projective lines that meet pairwise are concurrent unless they are
-- distinct and coplanar.
private theorem concurrent {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] (L M N U V W : Submodule ℝ H)
    (hL : finrank ℝ L = 2) (hM : finrank ℝ M = 2) (hN : finrank ℝ N = 2)
    (hU : finrank ℝ U ≤ 3) (hV : finrank ℝ V ≤ 3) (hW : finrank ℝ W ≤ 3)
    (hLM : L ⊔ M ≤ U) (hMN : M ⊔ N ≤ V) (hNL : N ⊔ L ≤ W)
    (hne : ¬ (U = V ∧ V = W)) : L ⊓ M ⊓ N ≠ ⊥ := by
  intro hbot
  have meet_pos {I J K : Submodule ℝ H}
      (hi : finrank ℝ I = 2) (hj : finrank ℝ J = 2)
      (hk : finrank ℝ K ≤ 3) (h : I ⊔ J ≤ K) : 0 < finrank ℝ (I ⊓ J : Submodule ℝ H) := by
    have := finrank_sup_add_finrank_inf_eq I J
    have := Submodule.finrank_mono h
    omega
  have hLMpos := meet_pos hL hM hU hLM
  have hMNpos := meet_pos hM hN hV hMN
  have hNLpos := meet_pos hN hL hW hNL
  have hLMne : L ≠ M := by
    intro h
    have hz : M ⊓ N = ⊥ := by simpa [h] using hbot
    rw [hz, finrank_bot] at hMNpos
    exact (Nat.lt_irrefl 0) hMNpos
  have hMNne : M ≠ N := by
    intro h
    have hz : N ⊓ L = ⊥ := by simpa [h, inf_assoc, inf_comm] using hbot
    rw [hz, finrank_bot] at hNLpos
    exact (Nat.lt_irrefl 0) hNLpos
  have hNLne : N ≠ L := by
    intro h
    have hz : L ⊓ M = ⊥ := by simpa [h, inf_assoc, inf_left_comm] using hbot
    rw [hz, finrank_bot] at hLMpos
    exact (Nat.lt_irrefl 0) hLMpos
  have span_eq {I J K : Submodule ℝ H}
      (hi : finrank ℝ I = 2) (hj : finrank ℝ J = 2)
      (hk : finrank ℝ K ≤ 3) (h : I ⊔ J ≤ K) (hij : I ≠ J) : I ⊔ J = K := by
    have hin : ¬ J ≤ I := fun hji => hij (eq_of_le_of_finrank_le hji (by omega)).symm
    have hlt : I < I ⊔ J :=
      lt_of_le_of_ne le_sup_left (fun he => hin (he ▸ le_sup_right))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact eq_of_le_of_finrank_le h (by omega)
  have le_join {I J K : Submodule ℝ H} (hi : finrank ℝ I = 2)
      (hij : 0 < finrank ℝ (I ⊓ J : Submodule ℝ H))
      (hik : 0 < finrank ℝ (I ⊓ K : Submodule ℝ H))
      (h : I ⊓ J ⊓ K = ⊥) : I ≤ J ⊔ K := by
    have hd : (I ⊓ J) ⊓ (I ⊓ K) = ⊥ := by
      rw [← inf_assoc, inf_eq_left.mpr (inf_le_left : I ⊓ J ≤ I), h]
    have hr := finrank_sup_add_finrank_inf_eq (I ⊓ J) (I ⊓ K)
    rw [hd, finrank_bot, add_zero] at hr
    have he : (I ⊓ J) ⊔ (I ⊓ K) = I :=
      eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) (by omega)
    rw [← he]
    exact sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
  have hLle : L ≤ M ⊔ N := le_join hL hLMpos (by rw [inf_comm]; exact hNLpos) hbot
  have hMle : M ≤ N ⊔ L :=
    le_join hM hMNpos (by rw [inf_comm]; exact hLMpos)
      (by simpa [inf_assoc, inf_left_comm, inf_comm] using hbot)
  have hNle : N ≤ L ⊔ M :=
    le_join hN hNLpos (by rw [inf_comm]; exact hMNpos)
      (by simpa [inf_assoc, inf_left_comm, inf_comm] using hbot)
  rw [← span_eq hL hM hU hLM hLMne, ← span_eq hM hN hV hMN hMNne,
    ← span_eq hN hL hW hNL hNLne] at hne
  exact hne ⟨le_antisymm (sup_le hLle le_sup_left) (sup_le le_sup_right hNle),
    le_antisymm (sup_le hMle le_sup_left) (sup_le le_sup_right hLle)⟩

section HomogeneousCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def liftPoint (p : E) : E × ℝ := (p, 1)

private theorem lift_mem {p a b c : E} (hp : p ∈ affineSpan ℝ {a, b, c}) :
    liftPoint p ∈ span ℝ {liftPoint a, liftPoint b, liftPoint c} := by
  let f : E →ᵃ[ℝ] E × ℝ := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E (1 : ℝ))
  have h := AffineSubspace.mem_map_of_mem f hp
  rw [AffineSubspace.map_span] at h
  have h' := affineSpan_subset_span h
  change liftPoint p ∈ (↑(span ℝ {liftPoint a, liftPoint b, liftPoint c}) : Set (E × ℝ))
  simpa only [Set.image_insert_eq, Set.image_singleton, f, AffineMap.prod_apply,
    AffineMap.id_apply, AffineMap.const_apply, liftPoint] using h'

private theorem lift_independent {ι : Type*} [Fintype ι] {p : ι → E}
    (hp : AffineIndependent ℝ p) : LinearIndependent ℝ (fun i => liftPoint (p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have hsum := congrArg (LinearMap.snd ℝ E ℝ) hw
  have hv := congrArg (LinearMap.fst ℝ E ℝ) hw
  apply hp.eq_zero_of_sum_eq_zero (s := Finset.univ) ?_ ?_ i (Finset.mem_univ _)
  · simpa [map_sum, liftPoint] using hsum
  · simpa [map_sum, liftPoint] using hv

private theorem unit_pair_independent {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hne : b ≠ a) (hneg : b ≠ -a) : LinearIndependent ℝ ![a, b] := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  refine (LinearIndependent.pair_iff' ha0).2 (fun r hr => ?_)
  have habs : |r| = 1 := by
    simpa [← hr, norm_smul, ha, Real.norm_eq_abs] using hb
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 habs with h | h
  · exact hne (by simpa [h] using hr.symm)
  · exact hneg (by simpa [h] using hr.symm)

private theorem lift_pair_rank {a b : E} (h : LinearIndependent ℝ ![a, b]) :
    finrank ℝ (span ℝ {liftPoint a, liftPoint b}) = 2 := by
  have hi : LinearIndependent ℝ ![liftPoint a, liftPoint b] := by
    apply LinearIndependent.of_comp (LinearMap.fst ℝ E ℝ)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have hs : Set.range ![liftPoint a, liftPoint b] = {liftPoint a, liftPoint b} :=
    Matrix.range_cons_cons_empty _ _ _
  rw [← hs]
  exact (finrank_span_eq_card hi).trans (Fintype.card_fin 2)

private theorem range_triple {V : Type*} (a b c : V) :
    Set.range ![a, b, c] = {a, b, c} := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

private theorem lift_triple_rank_le (a b c : E) :
    finrank ℝ (span ℝ {liftPoint a, liftPoint b, liftPoint c}) ≤ 3 := by
  rw [← range_triple]
  exact (finrank_range_le_card (R := ℝ) _).trans_eq (Fintype.card_fin 3)

private theorem project_pair {a b : E} {q : E × ℝ}
    (h : q ∈ span ℝ {liftPoint a, liftPoint b}) : q.1 ∈ span ℝ {a, b} := by
  obtain ⟨s, t, he⟩ := mem_span_pair.1 h
  exact mem_span_pair.2 ⟨s, t, congrArg Prod.fst he⟩

private theorem project_ne_zero {a b : E} {q : E × ℝ}
    (hi : LinearIndependent ℝ ![a, b]) (hq : q ≠ 0)
    (h : q ∈ span ℝ {liftPoint a, liftPoint b}) : q.1 ≠ 0 := by
  intro he
  obtain ⟨s, t, rfl⟩ := mem_span_pair.1 h
  obtain ⟨rfl, rfl⟩ := hi.eq_zero_of_pair he
  exact hq (by simp)

end HomogeneousCoordinates

end MiquelCircles

open MiquelCircles

theorem OMA.solution : type_of% @OMA.S_mo_304307.main := by
  intro n A B C D E F X Y Z _ hB hC hABC hD hE hF hDBC _ _
    _ _ _ _ _ hDB hCD _ _ hX hY hZ
    hX₁ hX₂ hXD hXD' hY₁ hY₂ hYE hYE' hZ₁ hZ₂ hZF hZF'
  let U := span ℝ {liftPoint B, liftPoint F, liftPoint D}
  let V := span ℝ {liftPoint C, liftPoint D, liftPoint E}
  let W := span ℝ {liftPoint A, liftPoint E, liftPoint F}
  let L := span ℝ {liftPoint D, liftPoint X}
  let M := span ℝ {liftPoint E, liftPoint Y}
  let N := span ℝ {liftPoint F, liftPoint Z}
  have hL := unit_pair_independent hD hX hXD hXD'
  have hM := unit_pair_independent hE hY hYE hYE'
  have hN := unit_pair_independent hF hZ hZF hZF'
  have hLU : L ≤ U := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hX₁))
  have hLV : L ≤ V := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hX₂))
  have hMV : M ≤ V := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hY₁))
  have hMW : M ≤ W := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hY₂))
  have hNW : N ≤ W := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hZ₁))
  have hNU : N ≤ U := span_le.2 (Set.pair_subset (subset_span (by simp)) (lift_mem hZ₂))
  -- The lifts of B, C, D span a three-dimensional space whose projection excludes A.
  have hne : ¬ (V = W ∧ W = U) := by
    rintro ⟨hVW, hWU⟩
    have hBC : B ≠ C := fun h =>
      (by decide : (1 : Fin 3) ≠ 2) (hABC.injective (show ![A, B, C] 1 = ![A, B, C] 2 from h))
    have hs : EuclideanGeometry.Cospherical
        ({B, C, D} : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      refine ⟨0, 1, ?_⟩
      simp [hB, hC, hD]
    have hi := lift_independent (hs.affineIndependent_of_ne hBC hDB.symm hCD)
    have hi' : LinearIndependent ℝ ![liftPoint B, liftPoint C, liftPoint D] := by
      convert hi using 1
      funext i
      fin_cases i <;> rfl
    let T := span ℝ {liftPoint B, liftPoint C, liftPoint D}
    have hT : finrank ℝ T = 3 := by
      change finrank ℝ (span ℝ {liftPoint B, liftPoint C, liftPoint D}) = 3
      rw [← range_triple]
      exact (finrank_span_eq_card hi').trans (Fintype.card_fin 3)
    have hTV : T ≤ V := span_le.2 <| Set.insert_subset_iff.2
      ⟨by rw [hVW, hWU]; exact subset_span (by simp),
        Set.pair_subset (subset_span (by simp)) (subset_span (by simp))⟩
    have hEq : T = V := eq_of_le_of_finrank_le hTV ((lift_triple_rank_le C D E).trans_eq hT.symm)
    have hAV : liftPoint A ∈ V := by
      rw [hVW]
      exact subset_span (by simp)
    rw [← hEq] at hAV
    have hAspan : A ∉ span ℝ {B, C} := by
      have h := (linearIndependent_finCons.mp hABC).2
      have hs : Set.range ![B, C] = {B, C} := Matrix.range_cons_cons_empty _ _ _
      rw [← hs]
      exact h
    obtain ⟨a, b, c, he⟩ := mem_span_triple.1 hAV
    have hproj : a • B + b • C + c • D = A := congrArg Prod.fst he
    exact hAspan (hproj ▸ add_mem (add_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp)))) (smul_mem _ _ hDBC))
  have hmeet := concurrent L M N V W U (lift_pair_rank hL) (lift_pair_rank hM)
    (lift_pair_rank hN) (lift_triple_rank_le C D E) (lift_triple_rank_le A E F)
    (lift_triple_rank_le B F D) (sup_le hLV hMV) (sup_le hMW hNW) (sup_le hNU hLU) hne
  obtain ⟨q, ⟨⟨hqL, hqM⟩, hqN⟩, hq0⟩ := (Submodule.ne_bot_iff _).1 hmeet
  have hp0 := project_ne_zero hL hq0 hqL
  refine ⟨‖q.1‖⁻¹ • q.1, ?_, smul_mem _ _ (project_pair hqL),
    smul_mem _ _ (project_pair hqM), smul_mem _ _ (project_pair hqN)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
