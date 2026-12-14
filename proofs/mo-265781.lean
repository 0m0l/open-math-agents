import OMAStatements.S_mo_265781

open scoped BigOperators Topology Matrix
open Filter

namespace Mo265781

open OMA.S_mo_265781

private theorem walk_nonneg {n : ℕ} (G : Sample n) (i j : Fin n) :
    0 ≤ walk G i j := by
  classical
  unfold walk
  split_ifs <;> positivity

private theorem walk_rows {n : ℕ} (G : Sample n) (i : Fin n) :
    ∑ j, walk G i j = 1 := by
  classical
  by_cases h : degree G i = 0
  · simp [walk, h]
  · have hd : (degree G i : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [walk, h, if_false]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    change (degree G i : ℝ) * (degree G i : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ hd

private theorem walk_pow_nonneg {n : ℕ} (G : Sample n) (k : ℕ) (i j : Fin n) :
    0 ≤ (walk G ^ k) i j := by
  classical
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih i u) (walk_nonneg G u j)

private theorem walk_pow_rows {n : ℕ} (G : Sample n) (k : ℕ) (i : Fin n) :
    ∑ j, (walk G ^ k) i j = 1 := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, walk_rows, mul_one, ih]

private noncomputable def support {n : ℕ} (G : Sample n) (k : ℕ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => (walk G ^ k) i j ≠ 0

private theorem support_card {n : ℕ} (G : Sample n) (hpos : ∀ i, 0 < degree G i)
    (D : ℕ) (hD : ∀ i, degree G i ≤ D) (k : ℕ) (i : Fin n) :
    (support G k i).card ≤ D ^ k := by
  classical
  induction k with
  | zero =>
    have heq : support G 0 i = {i} := by
      ext j
      simp [support, Matrix.one_apply, eq_comm]
    simp [heq]
  | succ k ih =>
    let N : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun v => adjacent G u v = true
    have hsub : support G (k + 1) i ⊆ (support G k i).biUnion N := by
      intro j hj
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and,
        pow_succ, Matrix.mul_apply] at hj
      by_contra h
      apply hj
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u ∈ support G k i
      · have hn : j ∉ N u := fun hm => h (Finset.mem_biUnion.mpr ⟨u, hu, hm⟩)
        have hf : adjacent G u j = false := by
          simpa [N] using hn
        simp [walk, (hpos u).ne', hf]
      · have hz : (walk G ^ k) i u = 0 := by simpa [support] using hu
        simp [hz]
    calc
      (support G (k + 1) i).card ≤ ((support G k i).biUnion N).card :=
        Finset.card_le_card hsub
      _ ≤ (support G k i).card * D :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hD u)
      _ ≤ D ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right D ih

private theorem stationary_rows {n : ℕ} (G : Sample n) (i : Fin n)
    (hpos : 0 < degree G i) : ∑ j, stationary G j = 1 := by
  have hd : 0 < ∑ j, (degree G j : ℝ) := by
    refine lt_of_lt_of_le (show (0 : ℝ) < degree G i by exact_mod_cast hpos) ?_
    exact Finset.single_le_sum (f := fun j => (degree G j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  simp [stationary, ← Finset.sum_div, hd.ne']

private theorem distance_of_support {n : ℕ} (G : Sample n) (k : ℕ) (i : Fin n)
    (hpos : 0 < degree G i) (b : ℝ) (hb : ∀ j, stationary G j ≤ b) :
    1 - (support G k i).card * b ≤ distance G k i := by
  classical
  let m (j : Fin n) : ℝ := if j ∈ support G k i then stationary G j else 0
  have hm : ∑ j, m j ≤ (support G k i).card * b := by
    dsimp only [m]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc
      ∑ j ∈ support G k i, stationary G j ≤ ∑ _j ∈ support G k i, b :=
        Finset.sum_le_sum (fun j _ => hb j)
      _ = _ := by simp
  have ht : ∑ j, ((walk G ^ k) i j + stationary G j - 2 * m j) ≤
      ∑ j, |(walk G ^ k) i j - stationary G j| := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ support G k i
    · simpa [m, hj, show (walk G ^ k) i j + stationary G j - 2 * stationary G j =
        (walk G ^ k) i j - stationary G j by ring] using
        le_abs_self ((walk G ^ k) i j - stationary G j)
    · have hz : (walk G ^ k) i j = 0 := by simpa [support] using hj
      simpa [m, hj, hz] using neg_le_abs (-stationary G j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    walk_pow_rows, stationary_rows G i hpos] at ht
  unfold distance
  linarith


private def edgeWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private noncomputable def weight {n : ℕ} (p : ℝ) (G : Sample n) : ℝ :=
  ∏ e, edgeWeight p (G e)

private noncomputable def expect {n : ℕ} (p : ℝ) (f : Sample n → ℝ) : ℝ :=
  ∑ G, weight p G * f G

private theorem expect_prod {n : ℕ} (p : ℝ) (f : Edge n → Bool → ℝ) :
    expect p (fun G => ∏ e, f e (G e)) =
      ∏ e, ((1 - p) * f e false + p * f e true) := by
  classical
  simp only [expect, weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e (b : Bool) => edgeWeight p b * f e b)]
  apply Finset.prod_congr rfl
  intro e _
  simp [edgeWeight, add_comm]

private theorem weight_sum {n : ℕ} (p : ℝ) : ∑ G : Sample n, weight p G = 1 := by
  classical
  simpa [expect] using (expect_prod (n := n) p (fun _ _ => 1))

private theorem weight_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (G : Sample n) : 0 ≤ weight p G :=
  Finset.prod_nonneg fun e _ => by
    unfold edgeWeight
    split_ifs <;> linarith

private theorem probability_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {A B : Sample n → Prop} (h : ∀ G, A G → B G) :
    probability n p A ≤ probability n p B := by
  classical
  unfold probability
  apply Finset.sum_le_sum
  intro G _
  change (if A G then weight p G else 0) ≤ (if B G then weight p G else 0)
  by_cases ha : A G
  · simp [ha, h G ha]
  · split_ifs with hb
    · exact weight_nonneg hp hp' G
    · rfl

private theorem probability_compl {n : ℕ} (p : ℝ) (A : Sample n → Prop) :
    probability n p (fun G => ¬ A G) = 1 - probability n p A := by
  classical
  rw [← weight_sum (n := n) p]
  unfold probability
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro G _
  by_cases h : A G <;> simp [weight, edgeWeight, h]

private theorem probability_le_one {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Sample n → Prop) : probability n p A ≤ 1 := by
  have hh := probability_mono hp hp' (A := A) (B := fun _ => True) (fun _ _ => trivial)
  classical
  exact hh.trans_eq (by simpa [probability, weight, edgeWeight] using weight_sum (n := n) p)

private theorem probability_exists_le {n : ℕ} {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : ι → Sample n → Prop) :
    probability n p (fun G => ∃ i, A i G) ≤ ∑ i, probability n p (A i) := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro G _
  have hnonneg (i : ι) : 0 ≤ (if A i G then weight p G else 0) := by
    split_ifs <;> simp [weight_nonneg hp hp' G]
  by_cases h : ∃ i, A i G
  · rw [if_pos h]
    change weight p G ≤ ∑ i, if A i G then weight p G else 0
    obtain ⟨i, hi⟩ := h
    simpa [hi] using Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => hnonneg i

private theorem probability_bound {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Sample n → Prop) (f : Sample n → ℝ) (h0 : ∀ G, 0 ≤ f G)
    (c : ℝ) (hc : 0 < c) (h : ∀ G, A G → c ≤ f G) :
    probability n p A ≤ expect p f / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  unfold probability expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro G _
  change (if A G then weight p G else 0) * c ≤ weight p G * f G
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left (h G ha) (weight_nonneg hp hp' G)
  · simpa using mul_nonneg (weight_nonneg hp hp' G) (h0 G)

private def completeEdge {n : ℕ} (i j : Fin n) (h : j ≠ i) : Edge n :=
  if hij : i < j then ⟨(i, j), hij⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hij) h⟩

private def otherEnd {n : ℕ} (i : Fin n) (e : Edge n) : Fin n :=
  if e.val.1 = i then e.val.2 else e.val.1

private theorem otherEnd_completeEdge {n : ℕ} (i j : Fin n) (h : j ≠ i) :
    otherEnd i (completeEdge i j h) = j := by
  unfold completeEdge
  split_ifs <;> simp [otherEnd, h]

private theorem completeEdge_incidence {n : ℕ} (i j : Fin n) (h : j ≠ i) :
    (completeEdge i j h).val.1 = i ∨ (completeEdge i j h).val.2 = i := by
  unfold completeEdge
  split_ifs <;> simp

private theorem completeEdge_surj {n : ℕ} (i : Fin n) (e : Edge n)
    (he : e.val.1 = i ∨ e.val.2 = i) :
    ∃ j : Fin n, ∃ h : j ≠ i, completeEdge i j h = e := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  rcases he with (rfl | rfl)
  · refine ⟨v, ne_of_gt huv, ?_⟩
    simp [completeEdge, huv]
  · refine ⟨u, ne_of_lt huv, ?_⟩
    simp [completeEdge, not_lt_of_ge huv.le]

private theorem adjacent_completeEdge {n : ℕ} (G : Sample n) (i j : Fin n) (h : j ≠ i) :
    adjacent G i j = G (completeEdge i j h) := by
  unfold adjacent completeEdge
  by_cases hij : i < j
  · simp [hij]
  · simp [hij, lt_of_le_of_ne (le_of_not_gt hij) h]

private def incidentEdges {n : ℕ} (i : Fin n) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.val.1 = i ∨ e.val.2 = i

private theorem incident_card {n : ℕ} (i : Fin n) : (incidentEdges i).card = n - 1 := by
  classical
  calc
    (incidentEdges i).card = (Finset.univ.erase i).card := by
      symm
      refine Finset.card_bij (fun j hj => completeEdge i j (Finset.ne_of_mem_erase hj))
        (fun j hj => ?_) (fun j hj k hk heq => ?_) (fun e he => ?_)
      · simpa [incidentEdges] using completeEdge_incidence i j (Finset.ne_of_mem_erase hj)
      · simpa only [otherEnd_completeEdge] using congrArg (otherEnd i) heq
      · obtain ⟨j, hj, rfl⟩ := completeEdge_surj i e (by simpa [incidentEdges] using he)
        exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
    _ = n - 1 := by simp

private theorem degree_incident {n : ℕ} (G : Sample n) (i : Fin n) :
    degree G i = ((incidentEdges i).filter fun e => G e = true).card := by
  classical
  unfold degree
  have hd (j : Fin n) (hj : j ∈ Finset.univ.filter
      (fun j => adjacent G i j = true)) : j ≠ i := by
    intro h
    subst j
    simpa [adjacent] using (Finset.mem_filter.mp hj).2
  refine Finset.card_bij (fun j hj => completeEdge i j (hd j hj))
    (fun j hj => ?_) (fun j hj k hk heq => ?_) (fun e he => ?_)
  · have hadj : adjacent G i j = true := (Finset.mem_filter.mp hj).2
    rw [adjacent_completeEdge G i j (hd j hj)] at hadj
    exact Finset.mem_filter.mpr ⟨by
      simpa [incidentEdges] using completeEdge_incidence i j (hd j hj), hadj⟩
  · simpa only [otherEnd_completeEdge] using congrArg (otherEnd i) heq
  · obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨j, hj, rfl⟩ := completeEdge_surj i e (by simpa [incidentEdges] using he₁)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rwa [adjacent_completeEdge G i j hj]

private theorem degree_moment {n : ℕ} (p : ℝ) (i : Fin n) (z : ℝ) :
    expect p (fun G => z ^ degree G i) = (1 - p + p * z) ^ (n - 1) := by
  classical
  let f : Edge n → Bool → ℝ := fun e b =>
    if e ∈ incidentEdges i ∧ b = true then z else 1
  have hf (G : Sample n) : (∏ e, f e (G e)) = z ^ degree G i := by
    rw [degree_incident G i]
    have h (e : Edge n) : f e (G e) =
        if e ∈ (incidentEdges i).filter (fun e => G e = true) then z else 1 := by
      simp [f]
    simp only [h, Finset.prod_ite_mem_eq, Finset.prod_const]
  simp_rw [← hf]
  rw [expect_prod]
  have he (e : Edge n) : (1 - p) * f e false + p * f e true =
      if e ∈ incidentEdges i then 1 - p + p * z else 1 := by
    by_cases h : e ∈ incidentEdges i <;> simp [f, h]
  simp only [he, Finset.prod_ite_mem_eq, Finset.prod_const, incident_card]

private theorem degree_exp_moment {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : Fin n) (t : ℝ) :
    expect p (fun G => Real.exp (t * (degree G i : ℝ))) ≤
      Real.exp ((n - 1 : ℕ) * (p * (Real.exp t - 1))) := by
  simp_rw [mul_comm t, Real.exp_nat_mul]
  rw [degree_moment]
  have h0 : 0 ≤ 1 - p + p * Real.exp t := by
    have := mul_nonneg hp (Real.exp_pos t).le
    linarith
  apply pow_le_pow_left₀ h0
  linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]

private theorem probability_degree_upper {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : Fin n) :
    probability n p (fun G => 4 * ((n : ℝ) * p) < (degree G i : ℝ)) ≤
      Real.exp (-((n : ℝ) * p / 8)) := by
  let d := (n : ℝ) * p
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hp
  have hx : Real.exp 1 - 1 ≤ 2 := by
    linarith [Real.exp_one_lt_d9]
  have hμ : ((n - 1 : ℕ) : ℝ) * p ≤ d := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hp
  have hμ₀ : 0 ≤ ((n - 1 : ℕ) : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  apply le_trans (probability_bound hp hp' _
    (fun G => Real.exp (1 * (degree G i : ℝ))) (fun _ => (Real.exp_pos _).le)
    (Real.exp (4 * d)) (Real.exp_pos _) (fun G h => Real.exp_le_exp.mpr (by simpa [d] using h.le)))
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [← Real.exp_add]
  apply (degree_exp_moment hp hp' i 1).trans
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_left hx hμ₀
  linarith [show ((n - 1 : ℕ) : ℝ) * (p * (Real.exp 1 - 1)) =
    (((n - 1 : ℕ) : ℝ) * p) * (Real.exp 1 - 1) by ring]

private theorem probability_degree_lower {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin n) :
    probability n p (fun G => (degree G i : ℝ) < (n : ℝ) * p / 8) ≤
      Real.exp (-((n : ℝ) * p / 8)) := by
  let d := (n : ℝ) * p
  have hx : Real.exp (-1) - 1 ≤ -(1 / 2 : ℝ) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Real.exp_neg]
    have hi : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num : 0 < (2 : ℝ))]
      linarith
    linarith
  have hμ : d / 2 ≤ ((n - 1 : ℕ) : ℝ) * p := by
    have hn' : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hn'' : n ≤ 2 * (n - 1) := by omega
      have h : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn''
      linarith
    dsimp [d]
    linarith [mul_le_mul_of_nonneg_right hn' hp]
  have hμ₀ : 0 ≤ ((n - 1 : ℕ) : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  apply le_trans (probability_bound hp hp' _
    (fun G => Real.exp (-1 * (degree G i : ℝ))) (fun _ => (Real.exp_pos _).le)
    (Real.exp (-(d / 8))) (Real.exp_pos _) (fun G h => Real.exp_le_exp.mpr (by
      have hh : (degree G i : ℝ) < d / 8 := h
      linarith)))
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [← Real.exp_add]
  apply (degree_exp_moment hp hp' i (-1)).trans
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_left hx hμ₀
  linarith [show ((n - 1 : ℕ) : ℝ) * (p * (Real.exp (-1) - 1)) =
    (((n - 1 : ℕ) : ℝ) * p) * (Real.exp (-1) - 1) by ring]

private def degreeEvent {n : ℕ} (d : ℝ) (G : Sample n) : Prop :=
  ∀ i, d / 8 ≤ (degree G i : ℝ) ∧ (degree G i : ℝ) ≤ 4 * d

private theorem degree_failure {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    probability n p (fun G => ¬ degreeEvent ((n : ℝ) * p) G) ≤
      2 * (n : ℝ) * Real.exp (-((n : ℝ) * p / 8)) := by
  classical
  let A (j : Fin n ⊕ Fin n) (G : Sample n) : Prop :=
    match j with
    | .inl i => (degree G i : ℝ) < (n : ℝ) * p / 8
    | .inr i => 4 * ((n : ℝ) * p) < (degree G i : ℝ)
  have h : ∀ G, ¬ degreeEvent ((n : ℝ) * p) G → ∃ j, A j G := by
    intro G hG
    obtain ⟨i, hi⟩ := not_forall.mp hG
    rw [not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr i, hi⟩
  refine (probability_mono hp hp' h).trans ((probability_exists_le hp hp' A).trans ?_)
  calc
    _ ≤ ∑ _j : Fin n ⊕ Fin n, Real.exp (-((n : ℝ) * p / 8)) := by
      apply Finset.sum_le_sum
      intro j _
      cases j with
      | inl i => exact probability_degree_lower hn hp hp' i
      | inr i => exact probability_degree_upper hp hp' i
    _ = _ := by simp [two_mul]

private theorem probability_transfer {p err : ℕ → ℝ} {A B : (n : ℕ) → Sample n → Prop}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (herr : Tendsto err atTop (𝓝 0))
    (hA : ∀ᶠ n in atTop, probability n (p n) (fun G => ¬ A n G) ≤ err n)
    (hAB : ∀ᶠ n in atTop, ∀ G, A n G → B n G) :
    Tendsto (fun n => probability n (p n) (B n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - err n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [hp, hA, hAB] with n hn he hab
    have hm := probability_mono hn.1 hn.2 hab
    rw [probability_compl] at he
    linarith
  · filter_upwards [hp] with n hn
    exact probability_le_one hn.1 hn.2 (B n)

private theorem density_identity {a : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_sub hn', Real.rpow_one]
  field_simp

private theorem density_valid {a : ℝ} (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (a - 1) ∧ (n : ℝ) ^ (a - 1) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩

private theorem degree_error_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) * Real.exp (-((n : ℝ) ^ a / 8))) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    a⁻¹ (1 / 8) (by norm_num)).comp hx
  have h2 := tendsto_const_nhds (x := (2 : ℝ)) |>.mul ht
  simp only [mul_zero] at h2
  apply h2.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpow : ((n : ℝ) ^ a) ^ a⁻¹ = (n : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_inv_cancel₀ ha.ne', Real.rpow_one]
  change 2 * (((n : ℝ) ^ a) ^ a⁻¹ * Real.exp (-(1 / 8) * ((n : ℝ) ^ a))) = _
  rw [hpow, ← mul_assoc, show -(1 / 8 : ℝ) * (n : ℝ) ^ a = -((n : ℝ) ^ a / 8) by ring]

private theorem stationary_le {n : ℕ} (G : Sample n) (d : ℝ) (hd : 0 < d)
    (hG : degreeEvent d G) (hn : 0 < n) (j : Fin n) :
    stationary G j ≤ 32 / (n : ℝ) := by
  have htotal : (n : ℝ) * (d / 8) ≤ ∑ i, (degree G i : ℝ) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => (hG i).1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < ∑ i, (degree G i : ℝ) :=
    lt_of_lt_of_le (mul_pos hn' (by positivity)) htotal
  unfold stationary
  apply (div_le_div_iff₀ ht hn').mpr
  nlinarith [mul_le_mul_of_nonneg_right (hG j).2 hn'.le]

-- A walk of length k can reach at most the maximum degree raised to k vertices.
private theorem lower_distance {n : ℕ} (G : Sample n) (d : ℝ) (hd : 0 < d)
    (hG : degreeEvent d G) (hn : 0 < n) (k : ℕ) (i : Fin n) :
    1 - (4 * d) ^ k * (32 / (n : ℝ)) ≤ distance G k i := by
  classical
  have hp (j : Fin n) : 0 < degree G j := by
    exact_mod_cast (show (0 : ℝ) < (degree G j : ℝ) from
      lt_of_lt_of_le (by positivity) (hG j).1)
  let D := Finset.univ.sup (degree G)
  have hD (j : Fin n) : degree G j ≤ D := Finset.le_sup (Finset.mem_univ j)
  have hdD : (D : ℝ) ≤ 4 * d := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ (show (Finset.univ : Finset (Fin n)).Nonempty
      from ⟨i, Finset.mem_univ _⟩) (degree G)
    have : D = degree G j := hj
    rw [this]
    exact (hG j).2
  have hs : ((support G k i).card : ℝ) ≤ (4 * d) ^ k := by
    apply le_trans (show ((support G k i).card : ℝ) ≤ (D : ℝ) ^ k by
      exact_mod_cast support_card G hp D hD k i)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdD _
  have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ 32 / (n : ℝ) by positivity)
  linarith [distance_of_support G k i (hp i) _ (stationary_le G d hd hG hn)]

private theorem slow_mixing (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hak : a * (k : ℝ) < 1) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ∀ i : Fin n, 0 < degree G i ∧ 1 - ε < distance G k i))
      atTop (𝓝 1) := by
  refine probability_transfer (A := fun n => degreeEvent ((n : ℝ) ^ a))
    (density_valid ha') (degree_error_tendsto ha) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ), density_valid ha'] with n hn hp
    have he := degree_failure hn hp.1 hp.2
    rwa [density_identity (by omega : 0 < n)] at he
  · have ht0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (a * (k : ℝ) - 1)) atTop (𝓝 0) := by
      rw [show a * (k : ℝ) - 1 = -(1 - a * (k : ℝ)) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hak)).comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => ((4 : ℝ) * (n : ℝ) ^ a) ^ k * (32 / (n : ℝ)))
        atTop (𝓝 0) := by
      have hc := tendsto_const_nhds (x := (4 : ℝ) ^ k * 32) |>.mul ht0
      simp only [mul_zero] at hc
      apply hc.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [Real.rpow_sub hn', Real.rpow_one, Real.rpow_mul_natCast (Nat.cast_nonneg n), mul_pow]
      ring
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)] with n hsmall hn
    intro G hG i
    have hn' : 0 < n := by omega
    have hd : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by exact_mod_cast hn') _
    constructor
    · exact_mod_cast (show (0 : ℝ) < (degree G i : ℝ) from
        lt_of_lt_of_le (by positivity) (hG i).1)
    · have hl := lower_distance G ((n : ℝ) ^ a) hd hG hn' k i
      change (4 * (n : ℝ) ^ a) ^ k * (32 / (n : ℝ)) < ε at hsmall
      linarith

open scoped Matrix.Norms.L2Operator

private theorem adjacent_symm {n : ℕ} (G : Sample n) (i j : Fin n) :
    adjacent G i j = adjacent G j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [adjacent, h, not_lt_of_ge h.le]
  · rfl
  · simp [adjacent, h, not_lt_of_ge h.le]

private noncomputable def centered {n : ℕ} (G : Sample n) (p : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if adjacent G i j then 1 else 0) - (if i = j then 0 else p)

private theorem centered_symm {n : ℕ} (G : Sample n) (p : ℝ) :
    IsSelfAdjoint (centered G p) := by
  change (centered G p).conjTranspose = centered G p
  ext i j
  simp [centered, Matrix.conjTranspose_apply, adjacent_symm G j i, eq_comm (a := j) (b := i)]

private theorem detailed_balance {n : ℕ} (G : Sample n) (hG : ∀ i, 0 < degree G i)
    (i j : Fin n) : stationary G i * walk G i j = stationary G j * walk G j i := by
  have hi : (degree G i : ℝ) ≠ 0 := by exact_mod_cast (hG i).ne'
  have hj : (degree G j : ℝ) ≠ 0 := by exact_mod_cast (hG j).ne'
  simp only [stationary, walk, (hG i).ne', (hG j).ne', if_false, adjacent_symm G j i]
  split_ifs
  · simp [div_eq_mul_inv, mul_right_comm, hi, hj]
  · simp

private theorem stationary_invariant {n : ℕ} (G : Sample n) (hG : ∀ i, 0 < degree G i)
    (j : Fin n) : ∑ i, stationary G i * walk G i j = stationary G j := by
  simp_rw [detailed_balance G hG _ j]
  rw [← Finset.mul_sum, walk_rows, mul_one]

private noncomputable def eucl {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖

private theorem eucl_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ eucl x :=
  norm_nonneg _

private theorem eucl_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    eucl x ^ 2 = ∑ j, x j ^ 2 := by
  simp [eucl, EuclideanSpace.norm_sq_eq]

private theorem eucl_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    eucl (x - y) ≤ eucl x + eucl y := by
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

private theorem eucl_scale {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    eucl (fun j => c * x j) = |c| * eucl x := by
  apply (sq_eq_sq₀ (eucl_nonneg _) (mul_nonneg (abs_nonneg _) (eucl_nonneg _))).mp
  simp only [eucl_sq, mul_pow, sq_abs, Finset.mul_sum]

private theorem eucl_le_abs_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    eucl x ≤ ∑ j, |x j| := by
  classical
  apply (sq_le_sq₀ (eucl_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)).mp
  rw [eucl_sq, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [← sq_abs (x j), pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun l _ => abs_nonneg (x l)) hj) (abs_nonneg _)

private theorem abs_sum_le_eucl {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ j, |x j|) ≤ Real.sqrt (Fintype.card ι) * eucl x := by
  classical
  apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (eucl_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), eucl_sq]
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun j => |x j|)

private theorem eucl_center_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ)
    (hx : ∑ j, x j = 0) : eucl x ≤ eucl (fun j => x j + c) := by
  classical
  apply (sq_le_sq₀ (eucl_nonneg _) (eucl_nonneg _)).mp
  rw [eucl_sq, eucl_sq]
  simp_rw [show ∀ j, (x j + c) ^ 2 = x j ^ 2 + (2 * c) * x j + c ^ 2 from fun j => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg c)

-- Subtracting the mean from the weighted adjacency update removes the constant term.
private theorem centered_mul_bound {n : ℕ} (G : Sample n) (p d : ℝ) (hp : 0 ≤ p)
    (hd : 0 < d) (hG : degreeEvent d G) (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
    eucl ((walk G).transpose *ᵥ x) ≤
      ((‖centered G p‖ + p) * (8 / d)) * eucl x := by
  classical
  let z (j : Fin n) := x j / (degree G j : ℝ)
  let w := (walk G).transpose *ᵥ x
  let y := (centered G p *ᵥ z) - fun i => p * z i
  have hdeg (i : Fin n) : 0 < (degree G i : ℝ) := lt_of_lt_of_le (by positivity) (hG i).1
  have hd' (i : Fin n) : degree G i ≠ 0 := by exact_mod_cast (hdeg i).ne'
  have hsum : ∑ j, w j = 0 := by
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simpa only [← Finset.sum_mul, walk_rows, one_mul] using hx
  have hy (i : Fin n) : y i = w i - p * ∑ j, z j := by
    have he (j : Fin n) : centered G p i j * z j =
        walk G j i * x j - p * z j + (if i = j then p * z i else 0) := by
      by_cases h : i = j
      · subst j
        simp [centered, walk, adjacent, hd']
      · simp only [centered, h, if_false, walk, hd', adjacent_symm G j i, add_zero]
        split_ifs <;> simp [z, div_eq_mul_inv]
        all_goals ring
    simp only [y, Pi.sub_apply, Matrix.mulVec, dotProduct, he,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, w, Matrix.transpose_apply]
    ring
  have hey : y = fun i => w i + -(p * ∑ j, z j) := by
    funext i
    rw [hy, sub_eq_add_neg]
  have hw : eucl w ≤ eucl y := by
    rw [hey]
    exact eucl_center_le _ _ hsum
  have hz : eucl z ≤ (8 / d) * eucl x := by
    apply (sq_le_sq₀ (eucl_nonneg _) (mul_nonneg (by positivity) (eucl_nonneg _))).mp
    rw [mul_pow, eucl_sq, eucl_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← sq_abs (z j), ← sq_abs (x j), ← mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [show 8 / d = ((d / 8) : ℝ)⁻¹ by field_simp, abs_div, abs_of_pos (hdeg j), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (hG j).1
  have hAz : eucl (centered G p *ᵥ z) ≤ ‖centered G p‖ * eucl z := by
    exact Matrix.l2_opNorm_mulVec (centered G p) (WithLp.toLp 2 z)
  calc
    eucl w ≤ eucl y := hw
    _ ≤ eucl (centered G p *ᵥ z) + eucl (fun i => p * z i) := eucl_sub_le _ _
    _ ≤ (‖centered G p‖ + p) * eucl z := by
      rw [eucl_scale, abs_of_nonneg hp, add_mul]
      linarith
    _ ≤ ((‖centered G p‖ + p) * (8 / d)) * eucl x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (add_nonneg (norm_nonneg _) hp)

private theorem fast_distance {n : ℕ} (G : Sample n) (p d : ℝ) (hp : 0 ≤ p)
    (hd : 0 < d) (hG : degreeEvent d G) (k : ℕ) (i : Fin n) :
    distance G k i ≤ Real.sqrt n * (((‖centered G p‖ + p) * (8 / d)) ^ k) := by
  classical
  have hpos (j : Fin n) : 0 < degree G j := by
    exact_mod_cast (show (0 : ℝ) < (degree G j : ℝ) from
      lt_of_lt_of_le (by positivity) (hG j).1)
  let r := (‖centered G p‖ + p) * (8 / d)
  have hr : 0 ≤ r := mul_nonneg (add_nonneg (norm_nonneg _) hp) (by positivity)
  let x (l : ℕ) (j : Fin n) := (walk G ^ l) i j - stationary G j
  have hsum (l : ℕ) : ∑ j, x l j = 0 := by
    simp only [x, Finset.sum_sub_distrib, walk_pow_rows, stationary_rows G i (hpos i), sub_self]
  have hrec (l : ℕ) : x (l + 1) = (walk G).transpose *ᵥ x l := by
    funext j
    simp only [x, pow_succ, Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ u, walk G u j * stationary G u) = stationary G j by
      simpa only [mul_comm (walk G _ j)] using stationary_invariant G hpos j]
    exact congrArg (· - stationary G j) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hbd (l : ℕ) : eucl (x l) ≤ 2 * r ^ l := by
    induction l with
    | zero =>
      refine (eucl_le_abs_sum _).trans ?_
      have hs : ∑ j, |x 0 j| ≤ ∑ j, ((walk G ^ 0) i j + stationary G j) := by
        apply Finset.sum_le_sum
        intro j _
        have hsta : 0 ≤ stationary G j := by unfold stationary; positivity
        have hwalk : 0 ≤ (walk G ^ (0 : ℕ)) i j := walk_pow_nonneg G 0 i j
        exact (abs_sub ((walk G ^ (0 : ℕ)) i j) (stationary G j)).trans_eq
          (by rw [abs_of_nonneg hwalk, abs_of_nonneg hsta])
      rw [Finset.sum_add_distrib, walk_pow_rows, stationary_rows G i (hpos i)] at hs
      simpa only [pow_zero, mul_one, one_add_one_eq_two] using hs
    | succ l ih =>
      rw [hrec l]
      calc
        _ ≤ r * eucl (x l) := centered_mul_bound G p d hp hd hG _ (hsum l)
        _ ≤ r * (2 * r ^ l) := mul_le_mul_of_nonneg_left ih hr
        _ = 2 * r ^ (l + 1) := by rw [pow_succ]; ring
  have hs := abs_sum_le_eucl (x k)
  have ht := hs.trans (mul_le_mul_of_nonneg_left (hbd k) (Real.sqrt_nonneg _))
  simp only [Fintype.card_fin] at ht
  change (∑ j, |x k j|) / 2 ≤ Real.sqrt n * r ^ k
  linarith


private theorem matrix_norm_sq_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  classical
  let S := ∑ i, ∑ j, A i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hn : ‖A‖ ≤ Real.sqrt S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (A i) (WithLp.ofLp x)
  simpa [Real.sq_sqrt hS] using pow_le_pow_left₀ (norm_nonneg A) hn 2

private theorem norm_pow_le_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsSelfAdjoint A) (m : ℕ) :
    ‖A‖ ^ (2 ^ m * 2) ≤ Matrix.trace (A ^ (2 ^ m * 2)) := by
  classical
  have hpow : IsSelfAdjoint (A ^ (2 ^ m : ℕ)) := hA.pow _
  have hsymm (i j : Fin n) : (A ^ (2 ^ m : ℕ)) j i = (A ^ (2 ^ m : ℕ)) i j := by
    change (A ^ (2 ^ m : ℕ)).conjTranspose = _ at hpow
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hpow i) j
  rw [pow_mul, pow_mul, ← hA.norm_pow_two_pow m]
  simp only [pow_two (A ^ _), Matrix.trace, Matrix.diag, Matrix.mul_apply, hsymm,
    ← pow_two]
  exact matrix_norm_sq_bound (A ^ (2 ^ m : ℕ))

private noncomputable def pathProduct {ι : Type*} (A : Matrix ι ι ℝ)
    {l : ℕ} (v : Fin (l + 1) → ι) : ℝ :=
  ∏ t : Fin l, A (v t.castSucc) (v t.succ)

private theorem pathProduct_cons {ι : Type*} (A : Matrix ι ι ℝ)
    {l : ℕ} (v : Fin (l + 1) → ι) (i : ι) :
    pathProduct A (Fin.cons i v) = A i (v 0) * pathProduct A v := by
  rw [pathProduct, Fin.prod_univ_succ]
  simp only [pathProduct, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]

private theorem pow_paths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (l : ℕ) (i j : ι) :
    (A ^ l) i j = ∑ v : Fin (l + 1) → ι,
      if v 0 = i ∧ v (Fin.last l) = j then pathProduct A v else 0 := by
  classical
  induction l generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [← (Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm _)]
    by_cases h : i = j
    · simp [pathProduct, Fin.last, h]
    · have hh (x : ι) : ¬ (x = i ∧ x = j) := fun hx => h (hx.1.symm.trans hx.2)
      simp [Fin.last, h, hh]
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l + 2) => ι)) _), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single (v 0), Finset.sum_eq_single i]
    · have he : (Fin.consEquiv (fun _ : Fin (l + 2) => ι)) (i, v) = Fin.cons i v := by
        funext t
        rfl
      rw [he]
      by_cases h : v (Fin.last l) = j <;> simp [h, pathProduct_cons]
    · intro x _ hx
      simp [hx]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

private theorem trace_paths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (l : ℕ) :
    Matrix.trace (A ^ l) = ∑ v : Fin (l + 1) → ι,
      if v 0 = v (Fin.last l) then pathProduct A v else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, pow_paths]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (v 0)]
  · simp [eq_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private def stepEdge {n l : ℕ} (v : Fin (l + 1) → Fin n)
    (h : ∀ t : Fin l, v t.succ ≠ v t.castSucc) (t : Fin l) : Edge n :=
  completeEdge (v t.castSucc) (v t.succ) (h t)

private def edgeSign {l n : ℕ} (v : Fin (l + 1) → Fin n) (t : Fin l) : Bool :=
  decide (v t.castSucc < v t.succ)

private def edgeDestination {n : ℕ} (e : Edge n) (s : Bool) : Fin n :=
  if s then e.val.2 else e.val.1

private theorem edgeDestination_step {l n : ℕ} (v : Fin (l + 1) → Fin n)
    (h : ∀ t : Fin l, v t.succ ≠ v t.castSucc) (t : Fin l) :
    edgeDestination (stepEdge v h t) (edgeSign v t) = v t.succ := by
  by_cases ht : v t.castSucc < v t.succ <;>
    simp [edgeDestination, stepEdge, completeEdge, edgeSign, ht]

private def edgeValue (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

private theorem pathProduct_of_steps {n l : ℕ} (G : Sample n) (p : ℝ)
    (v : Fin (l + 1) → Fin n) (hv : ∀ t : Fin l, v t.succ ≠ v t.castSucc) :
    pathProduct (centered G p) v = ∏ t : Fin l, edgeValue p (G (stepEdge v hv t)) := by
  classical
  apply Finset.prod_congr rfl
  intro t _
  have hadj : adjacent G (v t.castSucc) (v t.succ) = G (stepEdge v hv t) :=
    adjacent_completeEdge G _ _ (hv t)
  unfold centered edgeValue
  simp only [hadj, (hv t).symm, if_false]

private theorem pathProduct_of_loop {n l : ℕ} (G : Sample n) (p : ℝ)
    (v : Fin (l + 1) → Fin n) (t : Fin l) (ht : v t.succ = v t.castSucc) :
    pathProduct (centered G p) v = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [ht, centered, adjacent]

private def multiplicity {ι κ : Type*} [Fintype ι] [DecidableEq κ] (e : ι → κ) (a : κ) : ℕ :=
  (Finset.univ.filter fun t => e t = a).card

private noncomputable def edgeMoment (p : ℝ) (r : ℕ) : ℝ :=
  (1 - p) * (-p) ^ r + p * (1 - p) ^ r

private theorem expect_edges {n l : ℕ} (p : ℝ) (e : Fin l → Edge n) :
    expect p (fun G => ∏ t, edgeValue p (G (e t))) =
      ∏ a, edgeMoment p (multiplicity e a) := by
  classical
  calc
    _ = expect p (fun G => ∏ a : Edge n, edgeValue p (G a) ^ multiplicity e a) := by
      congr 1
      funext G
      have hfold := Finset.prod_fiberwise_eq_prod_filter (Finset.univ : Finset (Fin l))
        Finset.univ e (fun t => edgeValue p (G (e t)))
      simp only [Finset.mem_univ, Finset.filter_true] at hfold
      rw [← hfold]
      apply Finset.prod_congr rfl
      intro a _
      unfold multiplicity
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    _ = _ := by
      rw [expect_prod p (fun a b => edgeValue p b ^ multiplicity e a)]
      simp [edgeValue, edgeMoment]

private theorem edgeMoment_small {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r : ℕ) (hr : 2 ≤ r) :
    |edgeMoment p r| ≤ p := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have hq' : 1 - p ≤ 1 := by linarith
  unfold edgeMoment
  calc
    _ ≤ |(1 - p) * (-p) ^ r| + |p * (1 - p) ^ r| := abs_add_le _ _
    _ = (1 - p) * p ^ r + p * (1 - p) ^ r := by
      simp [abs_mul, abs_pow, abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1 - p) * p ^ 2 + p * (1 - p) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp' hr) hq)
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq' hr) hp)
    _ ≤ p := by nlinarith [sq_nonneg p]

-- Independence factors the moment by edge, so any edge used once makes it vanish.
private theorem edge_word_bound {n l : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (e : Fin l → Edge n) :
    expect p (fun G => ∏ t, edgeValue p (G (e t))) ≤
      if ∀ a ∈ Finset.univ.image e, 2 ≤ multiplicity e a then p ^ (Finset.univ.image e).card
      else 0 := by
  classical
  rw [expect_edges]
  by_cases h : ∀ a ∈ Finset.univ.image e, 2 ≤ multiplicity e a
  · rw [if_pos h]
    have heq : (∏ a : Edge n, edgeMoment p (multiplicity e a)) =
        ∏ a ∈ Finset.univ.image e, edgeMoment p (multiplicity e a) := by
      rw [← Finset.prod_ite_mem_eq (Finset.univ.image e)]
      apply Finset.prod_congr rfl
      intro a _
      by_cases ha : a ∈ Finset.univ.image e
      · simp [ha]
      · have hz : multiplicity e a = 0 := by
          unfold multiplicity
          apply Finset.card_eq_zero.mpr
          exact Finset.filter_eq_empty_iff.mpr fun t ht hta =>
            ha (Finset.mem_image.mpr ⟨t, ht, hta⟩)
        simp [ha, hz, edgeMoment]
    rw [heq]
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun a ha =>
      edgeMoment_small hp hp' _ (h a ha))
  · rw [if_neg h]
    push Not at h
    obtain ⟨a, ha, hlt⟩ := h
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp ha
    have hpos : 0 < multiplicity e a :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hta⟩⟩
    have hone : multiplicity e a = 1 := by omega
    have hzero : edgeMoment p (multiplicity e a) = 0 := by
      rw [hone]
      simp [edgeMoment]
      ring
    rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero]

private theorem multiplicities_bound {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι → κ) (h : ∀ a ∈ Finset.univ.image e, 2 ≤ multiplicity e a) :
    (Finset.univ.image e).card * 2 ≤ Fintype.card ι := by
  classical
  calc
    _ = ∑ _ ∈ Finset.univ.image e, 2 := by simp
    _ ≤ ∑ a ∈ Finset.univ.image e, multiplicity e a := Finset.sum_le_sum h
    _ = _ := by
      unfold multiplicity
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp


private noncomputable def firstOccurrence {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq κ] (e : ι → κ) (t : ι) : ι :=
  (Finset.univ.filter fun s => e s = e t).min' ⟨t, by simp⟩

private theorem firstOccurrence_le {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq κ] (e : ι → κ) (t : ι) : firstOccurrence e t ≤ t :=
  Finset.min'_le _ _ (by simp)

private theorem firstOccurrence_value {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq κ] (e : ι → κ) (t : ι) : e (firstOccurrence e t) = e t := by
  have hm : firstOccurrence e t ∈ Finset.univ.filter (fun s => e s = e t) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

private theorem firstOccurrence_eq {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq κ] (e : ι → κ) {s t : ι} (h : e s = e t) :
    firstOccurrence e s = firstOccurrence e t := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [firstOccurrence_value, h])
  · exact Finset.min'_le _ _ (by simp [firstOccurrence_value, h])

private theorem firstOccurrence_image_card {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq κ] (e : ι → κ) :
    (Finset.univ.image (firstOccurrence e)).card = (Finset.univ.image e).card := by
  refine Finset.card_bij (fun t _ => e t) (fun t _ => Finset.mem_image.mpr ⟨t, by simp, rfl⟩)
    (fun s hs t ht hst => ?_) (fun a ha => ?_)
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    exact firstOccurrence_eq e (by simpa only [firstOccurrence_value] using hst)
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨firstOccurrence e t, Finset.mem_image.mpr ⟨t, by simp, rfl⟩, firstOccurrence_value e t⟩

private abbrev OffDiagonal (n l : ℕ) :=
  {v : Fin (l + 1) → Fin n // ∀ t : Fin l, v t.succ ≠ v t.castSucc}

private abbrev PathCode (l : ℕ) := (Fin l → Fin l) × (Fin l → Bool)

private noncomputable def pathCode {n l : ℕ} (v : OffDiagonal n l) : PathCode l :=
  (firstOccurrence (stepEdge v.val v.property), edgeSign v.val)

-- Edge repetitions and orientations determine a path from its first vertex and the
-- destination of each edge at its first occurrence.
private theorem pathCode_count (n l : ℕ) (q : PathCode l) :
    (Finset.univ.filter fun v : OffDiagonal n l => pathCode v = q).card ≤
      n * n ^ (Finset.univ.image q.1).card := by
  classical
  let S := Finset.univ.filter fun v : OffDiagonal n l => pathCode v = q
  let T := Finset.univ.image q.1
  let enc (v : ↥S) : Fin n × (↥T → Fin n) :=
    (v.val.val 0, fun t => v.val.val t.val.succ)
  have hq (v : ↥S) : pathCode v.val = q := (Finset.mem_filter.mp v.property).2
  have hpat (v : ↥S) (t : Fin l) :
      firstOccurrence (stepEdge v.val.val v.val.property) t = q.1 t :=
    congrFun (congrArg Prod.fst (hq v)) t
  have hsign (v : ↥S) (t : Fin l) : edgeSign v.val.val t = q.2 t :=
    congrFun (congrArg Prod.snd (hq v)) t
  have hi : Function.Injective enc := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    suffices hprefix : ∀ j ≤ i, v.val.val j = w.val.val j from hprefix i le_rfl
    induction i using Fin.induction with
    | zero =>
      intro j hj
      have hzero : j = 0 := le_antisymm hj (Fin.zero_le _)
      simpa only [hzero] using congrArg Prod.fst h
    | succ t ih =>
      intro j hj
      by_cases hj' : j = t.succ
      · subst j
        let s := q.1 t
        have hs : s ≤ t := by
          simpa only [hpat v t, s] using
            firstOccurrence_le (stepEdge v.val.val v.val.property) t
        by_cases hst : s = t
        · have hmem : t ∈ T := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, hst⟩
          exact congrFun (congrArg Prod.snd h) (⟨t, hmem⟩ : ↥T)
        · have hlt : s < t := lt_of_le_of_ne hs hst
          have h₁ : s.castSucc ≤ t.castSucc := by exact hs
          have h₂ : s.succ ≤ t.castSucc := by
            change s.val + 1 ≤ t.val
            exact hlt
          have he : stepEdge v.val.val v.val.property s = stepEdge w.val.val w.val.property s := by
            unfold stepEdge
            have hA := ih _ h₁
            have hB := ih _ h₂
            revert hA hB
            exact fun _ _ => by congr
          have heV : stepEdge v.val.val v.val.property s = stepEdge v.val.val v.val.property t := by
            simpa only [hpat v t, s] using firstOccurrence_value (stepEdge v.val.val v.val.property) t
          have heW : stepEdge w.val.val w.val.property s = stepEdge w.val.val w.val.property t := by
            simpa only [hpat w t, s] using firstOccurrence_value (stepEdge w.val.val w.val.property) t
          rw [← edgeDestination_step v.val.val v.val.property t,
            ← edgeDestination_step w.val.val w.val.property t, ← heV, ← heW, he, hsign v, hsign w]
      · apply ih
        have hjlt : j < t.succ := lt_of_le_of_ne hj hj'
        exact Nat.lt_succ_iff.mp hjlt
  have hc := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

private noncomputable def pathMajorant {n l : ℕ} (p : ℝ) (v : OffDiagonal n l) : ℝ :=
  let e := stepEdge v.val v.property
  if ∀ a ∈ Finset.univ.image e, 2 ≤ multiplicity e a then p ^ (Finset.univ.image e).card else 0

private theorem pathMajorant_nonneg {n l : ℕ} {p : ℝ} (hp : 0 ≤ p) (v : OffDiagonal n l) :
    0 ≤ pathMajorant p v := by
  dsimp only [pathMajorant]
  split_ifs <;> positivity

private theorem pathMajorant_sum {n l : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hd : 1 ≤ (n : ℝ) * p) :
    (∑ v : OffDiagonal n l, pathMajorant p v) ≤
      (l : ℝ) ^ l * (2 : ℝ) ^ l * ((n : ℝ) * ((n : ℝ) * p) ^ (l / 2)) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ pathCode (pathMajorant p)]
  calc
    _ ≤ ∑ q : PathCode l, (n : ℝ) * ((n : ℝ) * p) ^ (l / 2) := by
      apply Finset.sum_le_sum
      intro q _
      let T := Finset.univ.image q.1
      let S := Finset.univ.filter fun v : OffDiagonal n l => pathCode v = q
      by_cases hr : T.card ≤ l / 2
      · have hv (v : OffDiagonal n l) (hm : v ∈ S) :
            pathMajorant p v ≤ p ^ T.card := by
          have hq : pathCode v = q := (Finset.mem_filter.mp hm).2
          have ht : (Finset.univ.image (stepEdge v.val v.property)).card = T.card := by
            rw [← firstOccurrence_image_card]
            exact congrArg (fun f : Fin l → Fin l => (Finset.univ.image f).card)
              (congrArg Prod.fst hq)
          dsimp only [pathMajorant]
          split_ifs <;> simp [ht, pow_nonneg hp]
        calc
          ∑ v ∈ S, pathMajorant p v ≤ ∑ _ ∈ S, p ^ T.card := Finset.sum_le_sum hv
          _ = (S.card : ℝ) * p ^ T.card := by simp
          _ ≤ ((n : ℝ) * (n : ℝ) ^ T.card) * p ^ T.card := by
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast pathCode_count n l q) (pow_nonneg hp _)
          _ = (n : ℝ) * ((n : ℝ) * p) ^ T.card := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hr) (Nat.cast_nonneg _)
      · have hz (v : OffDiagonal n l) (hm : v ∈ S) : pathMajorant p v = 0 := by
          have hq : pathCode v = q := (Finset.mem_filter.mp hm).2
          have ht : (Finset.univ.image (stepEdge v.val v.property)).card = T.card := by
            rw [← firstOccurrence_image_card]
            exact congrArg (fun f : Fin l → Fin l => (Finset.univ.image f).card)
              (congrArg Prod.fst hq)
          dsimp only [pathMajorant]
          split_ifs with h
          · exfalso
            have hh := multiplicities_bound _ h
            rw [ht, Fintype.card_fin] at hh
            omega
          · rfl
        change ∑ v ∈ S, pathMajorant p v ≤ _
        rw [Finset.sum_eq_zero hz]
        positivity
    _ = _ := by simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]

private theorem trace_expect_bound {n : ℕ} (l : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 1 ≤ (n : ℝ) * p) :
    expect p (fun G : Sample n => Matrix.trace (centered G p ^ l)) ≤
      (l : ℝ) ^ l * (2 : ℝ) ^ l * ((n : ℝ) * ((n : ℝ) * p) ^ (l / 2)) := by
  classical
  simp_rw [expect, trace_paths, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ v : Fin (l + 1) → Fin n, expect p (fun G => if v 0 = v (Fin.last l)
    then pathProduct (centered G p) v else 0)) ≤ _
  have hb (v : Fin (l + 1) → Fin n) :
      expect p (fun G => if v 0 = v (Fin.last l) then pathProduct (centered G p) v else 0) ≤
        if hv : ∀ t : Fin l, v t.succ ≠ v t.castSucc then pathMajorant p ⟨v, hv⟩ else 0 := by
    by_cases hv : ∀ t : Fin l, v t.succ ≠ v t.castSucc
    · rw [dif_pos hv]
      by_cases hclosed : v 0 = v (Fin.last l)
      · simp only [if_pos hclosed, pathProduct_of_steps _ _ _ hv]
        exact edge_word_bound hp hp' _
      · simp only [if_neg hclosed, expect, mul_zero, Finset.sum_const_zero]
        exact pathMajorant_nonneg hp _
    · rw [dif_neg hv]
      obtain ⟨t, ht⟩ := not_forall.mp hv
      simp [expect, pathProduct_of_loop _ _ _ t (not_not.mp ht)]
  refine (Finset.sum_le_sum fun v _ => hb v).trans ?_
  have hsum : (∑ v : Fin (l + 1) → Fin n,
        if hv : ∀ t : Fin l, v t.succ ≠ v t.castSucc then pathMajorant p ⟨v, hv⟩ else 0) =
      ∑ v : OffDiagonal n l, pathMajorant p v := by
    let ok (v : Fin (l + 1) → Fin n) := ∀ t : Fin l, v t.succ ≠ v t.castSucc
    let f (v : Fin (l + 1) → Fin n) : ℝ :=
      if h : ok v then pathMajorant p ⟨v, h⟩ else 0
    change (∑ v, f v) = _
    calc
      _ = ∑ v ∈ Finset.univ.filter ok, f v := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : ok v
        · exact (if_pos h).symm
        · rw [if_neg h]
          exact dif_neg h
      _ = _ := by
        rw [Finset.sum_subtype (p := ok)]
        · exact Finset.sum_congr rfl fun v _ => dif_pos v.property
        · simp
  rw [hsum]
  exact pathMajorant_sum hp hd


private theorem probability_or_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A B : Sample n → Prop) :
    probability n p (fun G => A G ∨ B G) ≤ probability n p A + probability n p B := by
  classical
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  have hw : 0 ≤ ∏ e : Edge n, (if G e then p else 1 - p) := weight_nonneg hp hp' G
  by_cases ha : A G <;> by_cases hb : B G <;> simp [ha, hb, hw]

private theorem probability_norm_large {n : ℕ} (hn : 0 < n) (a b : ℝ) (m : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 1 ≤ (n : ℝ) * p)
    (hpdef : (n : ℝ) * p = (n : ℝ) ^ a) :
    probability n p (fun G => (n : ℝ) ^ b < ‖centered G p‖) ≤
      ((2 ^ m * 2 : ℕ) : ℝ) ^ (2 ^ m * 2 : ℕ) * (2 : ℝ) ^ (2 ^ m * 2 : ℕ) *
        (n : ℝ) ^ (1 + (a - 2 * b) * ((2 ^ m : ℕ) : ℝ)) := by
  classical
  let L : ℕ := 2 ^ m * 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnb : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn' _
  have hL : L / 2 = 2 ^ m := by simp [L]
  refine (probability_bound hp hp' _ (fun G => Matrix.trace (centered G p ^ L))
    (fun G => (pow_nonneg (norm_nonneg _) _).trans (norm_pow_le_trace _ (centered_symm G p) m))
    (((n : ℝ) ^ b) ^ L) (pow_pos hnb _) (fun G h =>
      (pow_le_pow_left₀ hnb.le h.le _).trans (norm_pow_le_trace _ (centered_symm G p) m))).trans ?_
  refine (div_le_div_of_nonneg_right (trace_expect_bound L hp hp' hd) (pow_nonneg hnb.le _)).trans_eq ?_
  change ((L : ℝ) ^ L * (2 : ℝ) ^ L * ((n : ℝ) * ((n : ℝ) * p) ^ (L / 2))) /
    (((n : ℝ) ^ b) ^ L) = _
  rw [hpdef, hL, ← Real.rpow_mul_natCast hn'.le, ← Real.rpow_mul_natCast hn'.le]
  have hm : (n : ℝ) * (n : ℝ) ^ (a * ((2 ^ m : ℕ) : ℝ)) =
      (n : ℝ) ^ (1 + a * ((2 ^ m : ℕ) : ℝ)) := by
    rw [Real.rpow_add hn', Real.rpow_one]
  rw [hm, mul_div_assoc, ← Real.rpow_sub hn']
  congr 2
  push_cast [L]
  ring

private theorem distance_bound_limit (a b : ℝ) (k : ℕ)
    (hab : (1 / 2 : ℝ) + (b - a) * (k : ℝ) < 0) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (16 * (n : ℝ) ^ (b - a)) ^ k)
      atTop (𝓝 0) := by
  let s := (1 / 2 : ℝ) + (b - a) * (k : ℝ)
  have hs : 0 < -s := neg_pos.mpr hab
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := (16 : ℝ) ^ k) |>.mul ht
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change (16 : ℝ) ^ k * (n : ℝ) ^ s = _
  rw [Real.sqrt_eq_rpow, mul_pow, ← Real.rpow_mul_natCast hn'.le, show s = _ from rfl,
    Real.rpow_add hn']
  ring

private theorem fast_mixing (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hak : 1 < a * (k : ℝ)) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ∀ i : Fin n, 0 < degree G i ∧ distance G k i < ε))
      atTop (𝓝 1) := by
  have hk : 0 < (k : ℝ) := by
    by_contra! h
    have hk0 : (k : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    norm_num [hk0] at hak
  let b := (3 * a - (k : ℝ)⁻¹) / 4
  have hkb : (k : ℝ)⁻¹ < a := by
    rw [inv_eq_one_div, div_lt_iff₀ hk]
    exact hak
  have hb : 0 < b := by dsimp [b]; linarith
  have hba : 0 < 2 * b - a := by dsimp [b]; linarith
  have hbk : (1 / 2 : ℝ) + (b - a) * (k : ℝ) < 0 := by
    dsimp [b]
    nlinarith only [hak, inv_mul_cancel₀ hk.ne']
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * b - a))
  have h2m : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hexp : 1 + (a - 2 * b) * ((2 ^ m : ℕ) : ℝ) < 0 := by
    have hbound := (div_lt_iff₀ hba).mp (hm.trans_le h2m)
    nlinarith only [hbound]
  let C : ℝ := ((2 ^ m * 2 : ℕ) : ℝ) ^ (2 ^ m * 2 : ℕ) * (2 : ℝ) ^ (2 ^ m * 2 : ℕ)
  let s := 1 + (a - 2 * b) * ((2 ^ m : ℕ) : ℝ)
  let p (n : ℕ) := (n : ℝ) ^ (a - 1)
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ) ^ s) atTop (𝓝 0) := by
    have ht' := (tendsto_rpow_neg_atTop (neg_pos.mpr (show s < 0 from hexp))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [neg_neg, mul_zero, Function.comp_def] using tendsto_const_nhds.mul ht'
  let A (n : ℕ) (G : Sample n) : Prop :=
    degreeEvent ((n : ℝ) ^ a) G ∧ ‖centered G (p n)‖ ≤ (n : ℝ) ^ b
  have herr : Tendsto (fun n : ℕ => 2 * (n : ℝ) * Real.exp (-((n : ℝ) ^ a / 8)) +
      C * (n : ℝ) ^ s) atTop (𝓝 0) := by
    simpa only [add_zero] using (degree_error_tendsto ha).add ht
  refine probability_transfer (p := p) (A := A) (density_valid ha') herr ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ), density_valid ha'] with n hn hp
    have hn' : 0 < n := by omega
    have hd := density_identity (a := a) hn'
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hd1 : 1 ≤ (n : ℝ) * p n := by
      change 1 ≤ (n : ℝ) * (n : ℝ) ^ (a - 1)
      rw [hd]
      exact Real.one_le_rpow hn1 ha.le
    have hf := degree_failure hn hp.1 hp.2
    rw [hd] at hf
    have hNorm := probability_norm_large hn' a b m hp.1 hp.2 hd1 hd
    have he := probability_or_le (n := n) hp.1 hp.2 (fun G => ¬ degreeEvent ((n : ℝ) ^ a) G)
      (fun G => (n : ℝ) ^ b < ‖centered G (p n)‖)
    apply le_trans (probability_mono hp.1 hp.2 (fun G h => ?_)) (le_trans he (add_le_add hf hNorm))
    simpa only [A, not_and_or, not_le] using h
  · filter_upwards [(distance_bound_limit a b k hbk).eventually (gt_mem_nhds hε),
        eventually_ge_atTop (1 : ℕ), density_valid ha'] with n hsmall hn hp
    intro G hG i
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hd : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn' _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnb : 1 ≤ (n : ℝ) ^ b := Real.one_le_rpow hn1 hb.le
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) < (degree G i : ℝ) from
        lt_of_lt_of_le (by positivity) (hG.1 i).1)
    · have hr : (‖centered G (p n)‖ + p n) * (8 / (n : ℝ) ^ a) ≤
          16 * (n : ℝ) ^ (b - a) := by
        have h : ‖centered G (p n)‖ + p n ≤ 2 * (n : ℝ) ^ b := by
          have h₁ := hG.2
          have h₂ : p n ≤ 1 := hp.2
          linarith
        calc
          _ ≤ (2 * (n : ℝ) ^ b) * (8 / (n : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_right h (by positivity)
          _ = _ := by rw [Real.rpow_sub hn']; ring
      have hr₀ : 0 ≤ (‖centered G (p n)‖ + p n) * (8 / (n : ℝ) ^ a) :=
        mul_nonneg (add_nonneg (norm_nonneg _) hp.1) (by positivity)
      apply (fast_distance G (p n) ((n : ℝ) ^ a) hp.1 hd hG.1 k i).trans_lt
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hr k) (Real.sqrt_nonneg _)).trans_lt hsmall

end Mo265781

theorem OMA.solution : type_of% @OMA.S_mo_265781.main := by
  intro a ha ha' k ε hε
  exact ⟨Mo265781.fast_mixing a ha ha' k ε hε, Mo265781.slow_mixing a ha ha' k ε hε⟩
