import OMAStatements.S_mo_486646

open OMA.S_mo_486646
open scoped Pointwise BigOperators Classical
open Finset Filter


private noncomputable def indic {G : Type} (P : G → Prop) :
    lp (fun _ : G => ℝ) ⊤ := by
  classical
  refine ⟨fun x => if P x then 1 else 0, memℓp_infty ?_⟩
  refine ⟨1, ?_⟩
  rintro y ⟨x, rfl⟩
  change ‖(if P x then (1 : ℝ) else 0)‖ ≤ 1
  split <;> simp

private theorem indic_apply {G : Type} (P : G → Prop) (x : G) :
    indic P x = (if P x then (1 : ℝ) else 0) := by
  classical
  rfl

set_option maxHeartbeats 2000000 in
private theorem no_double {G : Type} [Group G] (hm : IsAmenable G)
    (K : Finset G) (hK : ∀ A : Finset G, 2 * A.card ≤ (K * A).card) : False := by
  classical
  obtain ⟨m, h1, hp, hi⟩ := hm
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun p : Bool × G => K.image (fun k => k * p.2))).mp (by
      intro S
      let A := S.image Prod.snd
      have hs : S ⊆ (univ : Finset Bool) ×ˢ A := by
        intro p hp
        exact mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ hp⟩
      have hu : K * A = S.biUnion (fun p => K.image (fun k => k * p.2)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨k, hk, a, ha, rfl⟩ := Finset.mem_mul.mp hx
          obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
          exact mem_biUnion.mpr ⟨p, hp, mem_image_of_mem _ hk⟩
        · intro hx
          obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
          exact Finset.mem_mul.mpr ⟨k, hk, p.2, mem_image_of_mem _ hp, rfl⟩
      rw [← hu]
      calc
        S.card ≤ ((univ : Finset Bool) ×ˢ A).card := card_le_card hs
        _ = 2 * A.card := by simp
        _ ≤ _ := hK A)
  let D := (univ : Finset Bool) ×ˢ K
  let U := fun p : Bool × G => indic (fun x => f (p.1, x) = p.2 * x)
  let V := fun p : Bool × G => indic (fun x => f (p.1, p.2⁻¹ * x) = p.2 * (p.2⁻¹ * x))
  have heq : ∀ p, m (V p) = m (U p) := by
    intro p
    apply hi p.2
    intro x
    simp [U, V, indic_apply]
  have hU : ∀ x, (∑ p ∈ D, U p) x = 2 := by
    intro x
    rw [lp.coeFn_sum, Finset.sum_product]
    simp only [Finset.sum_apply, U, indic_apply]
    have H : ∀ b : Bool, (∑ k ∈ K, if f (b, x) = k * x then (1 : ℝ) else 0) = 1 := by
      intro b
      obtain ⟨k, hk, he⟩ := mem_image.mp (hmem (b,x))
      rw [Finset.sum_eq_single k]
      · simp [he]
      · intro j hj hne
        apply if_neg
        intro e
        exact hne (mul_right_cancel (e.symm.trans he.symm))
      · exact fun h => (h hk).elim
    simp [H]
  have hV : ∀ x, (∑ p ∈ D, V p) x ≤ 1 := by
    intro x
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, V, indic_apply, mul_inv_cancel_left]
    by_cases H : ∃ p ∈ D, f (p.1, p.2⁻¹ * x) = x
    · obtain ⟨p, hp', he⟩ := H
      rw [Finset.sum_eq_single p]
      · simp [he]
      · intro q hq hn
        apply if_neg
        intro e
        have hh := hf (e.trans he.symm)
        have hfirst := congrArg Prod.fst hh
        have hsecond := congrArg Prod.snd hh
        have hk : q.2 = p.2 := inv_injective (mul_right_cancel hsecond)
        exact hn (Prod.ext hfirst hk)
      · exact fun h => (h hp').elim
    · push_neg at H
      rw [Finset.sum_eq_zero (fun p hp => if_neg (H p hp))]
      norm_num
  have hC : ∀ x, (indic (fun _ : G => True)) x = 1 := by
    simp [indic_apply]
  have hpos := hp ((indic (fun _ : G => True)) - ∑ p ∈ D, V p) (by
    intro x
    change 0 ≤ (indic (fun _ : G => True)) x - (∑ p ∈ D, V p) x
    rw [hC]
    exact sub_nonneg.mpr (hV x))
  have hsum : (∑ p ∈ D, U p) = (2 : ℝ) • indic (fun _ : G => True) := by
    ext x
    rw [hU]
    change (2 : ℝ) = 2 * indic (fun _ : G => True) x
    rw [hC, mul_one]
  rw [map_sub, map_sum, h1 _ hC] at hpos
  have hmass := congrArg m hsum
  rw [map_sum, map_smul, h1 _ hC, smul_eq_mul, mul_one] at hmass
  simp_rw [heq] at hpos
  linarith

private theorem finite_folner {G : Type} [Group G] (hm : IsAmenable G)
    (S : Finset G) (e : ℝ) (he : 0 < e) :
    ∃ A : Finset G, A.Nonempty ∧ ∀ g ∈ S,
      ((symmDiff A (A.image (g * ·))).card : ℝ) / A.card < e := by
  classical
  by_contra H
  push_neg at H
  let K := insert 1 S
  have expand : ∀ A : Finset G, (1 + e / 2) * A.card ≤ ((K * A).card : ℝ) := by
    intro A
    by_cases ha : A.Nonempty
    · obtain ⟨g, hg, hbad⟩ := H A ha
      have hc : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
      have hbad' := (le_div_iff₀ hc).mp hbad
      let B := A.image (g * ·)
      have hB : B.card = A.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
      have hsub : A ∪ B ⊆ K * A := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact Finset.mem_mul.mpr ⟨1, by simp [K], x, hx, one_mul _⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact Finset.mul_mem_mul (mem_insert_of_mem hg) hy
      have hdiff : (symmDiff A B).card + 2 * A.card = 2 * (A ∪ B).card := by
        have hd : Disjoint (A \ B) (B \ A) :=
          Finset.disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
        rw [Finset.symmDiff_def, card_union_of_disjoint hd]
        have h₁ := card_sdiff_add_card A B
        have h₂ := card_sdiff_add_card B A
        rw [union_comm B A] at h₂
        omega
      have hdiff' : ((symmDiff A B).card : ℝ) + 2 * A.card = 2 * ((A ∪ B).card : ℝ) := by
        exact_mod_cast hdiff
      have hu : ((A ∪ B).card : ℝ) ≤ ((K * A).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      change e * (A.card : ℝ) ≤ (symmDiff A B).card at hbad'
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp ha]
  have iter : ∀ n : ℕ, ∀ A : Finset G,
      (1 + e / 2) ^ n * A.card ≤ ((K ^ n * A).card : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro A
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih A) (by positivity)).trans (expand _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show 1 < 1 + e / 2 by linarith)
  apply no_double hm (K ^ n)
  intro A
  have hh := (mul_le_mul_of_nonneg_right hn.le (show 0 ≤ (A.card : ℝ) by positivity)).trans (iter n A)
  exact_mod_cast hh

theorem OMA.solution : type_of% @OMA.S_mo_486646.main := by
  classical
  intro G _ hm
  let J := Finset G × ℕ
  let F : J → Finset G := fun j =>
    (finite_folner hm j.1 (1 / (j.2 + 1)) (by positivity)).choose
  have hF (j : J) := (finite_folner hm j.1 (1 / (j.2 + 1)) (by positivity)).choose_spec
  refine ⟨J, inferInstance, inferInstance, inferInstance, F, fun j => (hF j).1, ?_⟩
  intro g
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall (fun j => ?_), fun b hb => ?_⟩
  · exact hb.trans_le (by positivity)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
    refine eventually_atTop.2 ⟨({g}, n), fun j hj => ?_⟩
    have hg : g ∈ j.1 := hj.1 (by simp)
    have hjn : (n : ℝ) ≤ j.2 := by exact_mod_cast hj.2
    apply ((hF j).2 g hg).trans
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ hb).mp hn
    nlinarith
