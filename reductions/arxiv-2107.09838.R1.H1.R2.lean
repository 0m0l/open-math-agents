import OMAReductions.R_arxiv_2107_09838_R1

-- Credit: @DoyeonKim3604
-- Source: https://arxiv.org/abs/2107.09838, equation (2.1).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/234957
-- The cycle computation for triples and the four-functions proof of Harris
-- below are adapted from that PR. The two face reductions are separate.

namespace OMA.R_arxiv_2107_09838_R1_H1_R2

open OMA.S_arxiv_2107_09838 Equiv Finset

/-- The remaining arities of the lower-event inequality. -/
def H1 : Prop := by
  classical
  exact ∀ (d n : ℕ) (A : Fin n → Set (Fin d → Bool)), 4 ≤ n →
    (∀ i, IsLowerSet (A i)) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n),
      (-1 : ℝ) ^ ((cycles σ).card - 1) *
        ∏ c ∈ cycles σ,
          (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ ↦ (1 : ℝ)) b) /
            (2 : ℝ) ^ d

/-- Three saturated lower events with no coordinate forcing two true on its lower face
or two false on its upper face. Each conditional covariance and each correction
to the mean score on opposite faces must be strictly negative. -/
def H2 : Prop := by
  classical
  exact ∀ (d : ℕ) (A B C : Set (Fin d → Bool)),
    IsLowerSet A → IsLowerSet B → IsLowerSet C →
    (let saturated (X Y Z : Set (Fin d → Bool)) :=
        ∀ x, x ∉ X → ∃ y ≤ x, y ∉ X ∧ y ∈ Y ∧ y ∈ Z
     saturated A B C ∧ saturated B C A ∧ saturated C A B) →
    (let allowed (X Y : Set (Fin d → Bool)) :=
        ∀ i : Fin d, ¬ ((∀ x, x i = false → x ∈ X ∩ Y) ∨ (∀ x, x i = true → x ∉ X ∪ Y))
     allowed A B ∧ allowed B C ∧ allowed C A) →
    (let p (X : Set (Fin d → Bool)) := (∑ x, X.indicator (fun _ => (1 : ℝ)) x) / (2 : ℝ)^d
     let Δ (i : Fin d) (X : Set (Fin d → Bool)) := p (X ∩ {x | x i = false}) - p (X ∩ {x | x i = true})
     (p (A ∩ (B ∩ C)) * p A < p (A ∩ B) * p (A ∩ C) ∧
      p (B ∩ (C ∩ A)) * p B < p (B ∩ C) * p (B ∩ A) ∧
      p (C ∩ (A ∩ B)) * p C < p (C ∩ A) * p (C ∩ B)) →
     (∀ i, Δ i (A ∩ B)*Δ i C + Δ i (A ∩ C)*Δ i B + Δ i (B ∩ C)*Δ i A <
       p A*Δ i B*Δ i C + p B*Δ i A*Δ i C + p C*Δ i A*Δ i B) →
     0 ≤ 2 * p (A ∩ (B ∩ C)) -
       (p (A ∩ B) * p C + p (A ∩ C) * p B + p (B ∩ C) * p A) + p A * p B * p C)

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1.H1 := by
  set_option maxHeartbeats 4000000 in
  exact by
    classical
    intro outside core
    let orbit {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
      univ.filter fun j => ∃ k : Fin n.factorial, (σ ^ (k : ℕ)) i = j

    have mem_orbit {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
        j ∈ orbit σ i ↔ σ.SameCycle i j := by
      simp only [orbit, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact Perm.sameCycle_pow_right.mpr Perm.SameCycle.rfl
      · intro h
        obtain ⟨k, hk, h⟩ := h.exists_pow_eq'
        have horder : orderOf σ ≤ n.factorial := by
          simpa only [Fintype.card_perm, Fintype.card_fin] using
            (orderOf_le_card_univ (x := σ))
        exact ⟨⟨k, hk.trans_le horder⟩, h⟩

    let cycleSets {n : ℕ} (σ : Perm (Fin n)) : Finset (Finset (Fin n)) :=
      univ.image (orbit σ)

    have cycleSets_eq {n : ℕ} (σ : Perm (Fin n)) :
        cycleSets σ = OMA.S_arxiv_2107_09838.cycles σ := by
      classical
      have ho : orbit σ = (fun i => univ.filter (σ.SameCycle i)) := by
        funext i
        ext j
        simp [mem_orbit]
      change univ.image (orbit σ) = univ.image (fun i => univ.filter (σ.SameCycle i))
      rw [ho]

    let profile (n : ℕ) : Multiset (Finset (Finset (Fin n))) :=
      (univ : Finset (Perm (Fin n))).val.map cycleSets

    let profiles3 : Multiset (Finset (Finset (Fin 3))) :=
      ↑([{{0}, {1}, {2}},
        {{0}, {1, 2}},
        {{0, 1}, {2}},
        {{0, 1, 2}},
        {{0, 1, 2}},
        {{0, 2}, {1}}] : List (Finset (Finset (Fin 3))))

    have profile_eq3 : profile 3 = profiles3 := by
      decide +kernel

    let evaluate {n : ℕ} (m : Finset (Fin n) → ℝ) : ℝ :=
      ∑ σ : Perm (Fin n), (-1 : ℝ) ^ ((cycleSets σ).card - 1) *
        ∏ c ∈ cycleSets σ, m c

    have evaluate_profile {n : ℕ} (m : Finset (Fin n) → ℝ) :
        evaluate m = ((profile n).map (fun c => (-1 : ℝ) ^ (c.card - 1) * ∏ b ∈ c, m b)).sum := by
      unfold profile
      rw [Multiset.map_map]
      rfl

    have evaluate_three (m : Finset (Fin 3) → ℝ) :
        evaluate m =
          2 * m {0, 1, 2} - (m {0, 1} * m {2} + m {0, 2} * m {1} + m {1, 2} * m {0}) +
            m {0} * m {1} * m {2} := by
      rw [evaluate_profile, profile_eq3]
      unfold profiles3
      simp (disch := decide) only [Multiset.map_coe, Multiset.sum_coe, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Finset.card_insert_of_notMem, Finset.card_singleton,
        Finset.prod_insert, Finset.prod_singleton]
      norm_num
      ring

    let mass {d n : ℕ} (A : Fin n → Set (Fin d → Bool))
        (c : Finset (Fin n)) : ℝ :=
      (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ)^d

    let correlation {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) : ℝ :=
      evaluate (mass A)

    have correlation_eq {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) :
        correlation A =
          ∑ σ : Perm (Fin n), (-1 : ℝ)^((OMA.S_arxiv_2107_09838.cycles σ).card - 1) *
          ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
            (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ)^d := by
      simp only [correlation, evaluate, mass, cycleSets_eq]

    let hit {Ω : Type} (A : Set Ω) (x : Ω) : ℝ :=
      A.indicator (fun _ => 1) x

    have hit_nonneg {Ω : Type} (A : Set Ω) (x : Ω) : 0 ≤ hit A x := by
      classical
      by_cases h : x ∈ A <;> simp [hit, h]

    have hit_inter {Ω : Type} (A B : Set Ω) (x : Ω) :
        hit (A ∩ B) x = hit A x * hit B x := by
      classical
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hit, ha, hb]

    let count {Ω : Type} [Fintype Ω] (A : Set Ω) : ℝ :=
      ∑ x, hit A x

    have mass_single {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) (i : Fin n) :
        mass A {i} = count (A i) / (2 : ℝ)^d := by
      simp only [mass, Finset.prod_singleton, count, hit]

    have mass_pair {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) {i j : Fin n}
        (hij : i ≠ j) : mass A {i, j} = count (A i ∩ A j) / (2 : ℝ)^d := by
      simp only [mass, Finset.prod_pair hij, count, hit_inter]
      rfl

    have mass_triple {d n : ℕ} (A : Fin n → Set (Fin d → Bool)) {i j k : Fin n}
        (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        mass A {i, j, k} = count (A i ∩ (A j ∩ A k)) / (2 : ℝ)^d := by
      have hi : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
      simp only [mass, Finset.prod_insert hi, Finset.prod_pair hjk, count, hit_inter]
      rfl

    have mul_count_le {d : ℕ} (V W X Y : Set (Fin d → Bool))
        (h : ∀ x ∈ V, ∀ y ∈ W, x ⊓ y ∈ X ∧ x ⊔ y ∈ Y) :
        count V * count W ≤ count X * count Y := by
      classical
      apply four_functions_theorem_univ (hit V) (hit W) (hit X) (hit Y)
        (hit_nonneg V) (hit_nonneg W) (hit_nonneg X) (hit_nonneg Y)
      intro x y
      by_cases hx : x ∈ V
      · by_cases hy : y ∈ W
        · obtain ⟨hi, hs⟩ := h x hx y hy
          simp [hit, hx, hy, hi, hs]
        · simpa [hit, hy] using mul_nonneg (hit_nonneg X (x ⊓ y)) (hit_nonneg Y (x ⊔ y))
      · simpa [hit, hx] using mul_nonneg (hit_nonneg X (x ⊓ y)) (hit_nonneg Y (x ⊔ y))

    have ordinary_correlation {d : ℕ} (V W : Set (Fin d → Bool))
        (hV : IsLowerSet V) (hW : IsLowerSet W) :
        count V * count W ≤ (2 : ℝ)^d * count (V ∩ W) := by
      have h := mul_count_le V W (V ∩ W) Set.univ (fun x hx y hy =>
        ⟨⟨hV inf_le_left hx, hW inf_le_right hy⟩, Set.mem_univ _⟩)
      have hsize : count (Set.univ : Set (Fin d → Bool)) = (2 : ℝ)^d := by
        simp [count, hit]
      simpa only [hsize, mul_comm (count (V ∩ W))] using h


    let prob {d : ℕ} (A : Set (Fin d → Bool)) : ℝ :=
      count A / (2 : ℝ)^d

    have prob_nonneg {d : ℕ} (A : Set (Fin d → Bool)) : 0 ≤ prob A :=
      div_nonneg (sum_nonneg fun x _ => hit_nonneg A x) (by positivity)

    have prob_one {d : ℕ} :
        prob (Set.univ : Set (Fin d → Bool)) = 1 := by
      simp [prob, count, hit]

    have prob_zero {d : ℕ} :
        prob (∅ : Set (Fin d → Bool)) = 0 := by
      simp [prob, count, hit]

    have prob_mono {d : ℕ} {A B : Set (Fin d → Bool)} (h : A ⊆ B) :
        prob A ≤ prob B := by
      classical
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ A
      · simp [hit, hx, h hx]
      · simpa [hit, hx] using hit_nonneg B x

    have prob_le_one {d : ℕ} (A : Set (Fin d → Bool)) :
        prob A ≤ 1 := (prob_mono (Set.subset_univ A)).trans_eq prob_one

    have harris {d : ℕ} {A B : Set (Fin d → Bool)}
        (hA : IsLowerSet A) (hB : IsLowerSet B) : prob A * prob B ≤ prob (A ∩ B) := by
      unfold prob
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right (ordinary_correlation A B hA hB)
        (show (0 : ℝ) ≤ 2^d by positivity)
      linarith only [h]

    have missing {d : ℕ} (A B C : Set (Fin d → Bool)) :
        prob (A ∩ C) + prob (B ∩ C) ≤ prob C + prob (A ∩ (B ∩ C)) := by
      classical
      unfold prob
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold count
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;>
        norm_num [hit, ha, hb, hc]

    let score {d : ℕ} (A B C : Set (Fin d → Bool)) : ℝ :=
      2 * prob (A ∩ (B ∩ C)) -
        (prob (A ∩ B) * prob C + prob (A ∩ C) * prob B + prob (B ∩ C) * prob A) +
        prob A * prob B * prob C

    have score_eq {d : ℕ} (A : Fin 3 → Set (Fin d → Bool)) :
        correlation A = score (A 0) (A 1) (A 2) := by
      unfold correlation
      rw [evaluate_three]
      simp (disch := decide) only [mass_single, mass_pair, mass_triple]
      rfl

    let sectionMap {d : ℕ} (i : Fin (d+1)) (b : Bool)
        (x : Fin d → Bool) (j : Fin (d+1)) : Bool :=
      Fin.cons (α := fun _ : Fin (d+1) => Bool) b x (Equiv.swap 0 i j)

    let face {d : ℕ} (i : Fin (d+1)) (b : Bool)
        (A : Set (Fin (d+1) → Bool)) : Set (Fin d → Bool) :=
      (sectionMap i b) ⁻¹' A

    have sec_mono {d : ℕ} (i : Fin (d+1)) {a b : Bool} {x y : Fin d → Bool}
        (hab : a ≤ b) (hxy : x ≤ y) : sectionMap i a x ≤ sectionMap i b y := by
      intro j
      unfold sectionMap
      generalize Equiv.swap 0 i j = k
      cases k using Fin.cases with
      | zero => simpa using hab
      | succ k => simpa using hxy k

    have face_lower {d : ℕ} (i : Fin (d+1)) (b : Bool)
        {A : Set (Fin (d+1) → Bool)} (h : IsLowerSet A) : IsLowerSet (face i b A) :=
      fun _ _ hxy hy => h (sec_mono i le_rfl hxy) hy

    have slice_prob {d : ℕ} (i : Fin (d+1)) (A : Set (Fin (d+1) → Bool)) :
        prob A = (prob (face i false A) + prob (face i true A)) / 2 := by
      let e : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) :=
        (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).trans
          (Equiv.piCongrLeft' (fun _ : Fin (d+1) => Bool) (Equiv.swap 0 i))
      have hc : count A = count (face i true A) + count (face i false A) := by
        unfold count
        rw [← e.sum_comp (hit A), Fintype.sum_prod_type, Fintype.sum_bool]
        rfl
      unfold prob
      rw [hc, pow_succ]
      ring

    have face_inter {d : ℕ} (i : Fin (d+1)) (b : Bool)
        (A B : Set (Fin (d+1) → Bool)) :
        face i b (A ∩ B) = face i b A ∩ face i b B := rfl

    /- A face on which both events are true. The third event has no support restriction. -/
    have low_full (a b c u v w t d : ℝ) (hs : 0 ≤ 2*t - (u*c+v*b+w*a) + a*b*c)
        (ht : u*c ≤ t) (hm : v+w ≤ c+t) (hcd : c ≤ d) (ha : a ≤ 1)
        (hb : b ≤ 1) (hu : u ≤ 1) :
        0 ≤ 2*((d+t)/2) -
          ((1+u)/2*((d+c)/2) + (d+v)/2*((1+b)/2) + (d+w)/2*((1+a)/2)) +
          (1+a)/2*((1+b)/2)*((d+c)/2) := by
      have hcorr := mul_nonneg (sub_nonneg.mpr hcd)
        (add_nonneg (sub_nonneg.mpr hu)
          (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)))
      have hcorr' := mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr hu)
      linarith only [hs, ht, hm, hcorr, hcorr']

    /- A face on which both events vanish. -/
    have high_empty (a b c u v w t d : ℝ) (hs : 0 ≤ 2*t - (u*c+v*b+w*a) + a*b*c)
        (ht : u*c ≤ t) (hp : 0 ≤ t) (hdc : d ≤ c) (hab : a*b ≤ u) (hu : 0 ≤ u) :
        0 ≤ 2*((t+0)/2) -
          ((u+0)/2*((c+d)/2) + (v+0)/2*((b+0)/2) + (w+0)/2*((a+0)/2)) +
          (a+0)/2*((b+0)/2)*((c+d)/2) := by
      have hcorr := mul_nonneg (sub_nonneg.mpr hdc) (add_nonneg hu (sub_nonneg.mpr hab))
      linarith only [hs, ht, hp, hcorr]

    have reduce_pair {d : ℕ}
        (ih : ∀ A B C : Set (Fin d → Bool),
          IsLowerSet A → IsLowerSet B → IsLowerSet C → 0 ≤ score A B C)
        {A B C : Set (Fin (d+1) → Bool)} (ha : IsLowerSet A) (hb : IsLowerSet B)
        (hc : IsLowerSet C) (i : Fin (d+1))
        (hm : (∀ x, x i = false → x ∈ A ∩ B) ∨ (∀ x, x i = true → x ∉ A ∪ B)) :
        0 ≤ score A B C := by
      have hC : prob (face i true C) ≤ prob (face i false C) :=
        prob_mono fun _ hx => hc (sec_mono i (by decide : false ≤ true) le_rfl) hx
      have hs (b : Bool) := ih _ _ _ (face_lower i b ha) (face_lower i b hb) (face_lower i b hc)
      have ht (b : Bool) : prob (face i b A ∩ face i b B) * prob (face i b C) ≤
          prob (face i b A ∩ (face i b B ∩ face i b C)) := by
        rw [← Set.inter_assoc]
        exact harris ((face_lower i b ha).inter (face_lower i b hb)) (face_lower i b hc)
      have hi (b : Bool) (x : Fin d → Bool) : sectionMap i b x i = b := by
        simp [sectionMap]
      unfold score
      rw [slice_prob i (A ∩ (B ∩ C)), slice_prob i (A ∩ B), slice_prob i (A ∩ C),
        slice_prob i (B ∩ C), slice_prob i A, slice_prob i B, slice_prob i C]
      rcases hm with h | h
      · have ea : face i false A = Set.univ :=
          Set.eq_univ_of_forall fun x => (h _ (hi false x)).1
        have eb : face i false B = Set.univ :=
          Set.eq_univ_of_forall fun x => (h _ (hi false x)).2
        simp only [face_inter, ea, eb, Set.univ_inter, prob_one]
        exact low_full _ _ _ _ _ _ _ _ (hs true) (ht true)
          (missing _ _ _) hC (prob_le_one _) (prob_le_one _) (prob_le_one _)
      · have ea : face i true A = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx => h _ (hi true x) (Or.inl hx)
        have eb : face i true B = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx => h _ (hi true x) (Or.inr hx)
        simp only [face_inter, ea, eb, Set.empty_inter, prob_zero]
        exact high_empty _ _ _ _ _ _ _ _ (hs false) (ht false) (prob_nonneg _)
          hC (harris (face_lower i false ha) (face_lower i false hb)) (prob_nonneg _)

    have rotate {d : ℕ} (A B C : Set (Fin d → Bool)) :
        score A B C = score B C A := by
      unfold score
      rw [Set.inter_comm C A, Set.inter_comm B (A ∩ C), Set.inter_assoc A C B,
        Set.inter_comm C B, Set.inter_comm B A]
      ring

    have one {d : ℕ} (A : Fin 1 → Set (Fin d → Bool)) :
        0 ≤ correlation A := by
      have hp : profile 1 = ↑([{{0}}] : List (Finset (Finset (Fin 1)))) := by decide +kernel
      unfold correlation
      rw [evaluate_profile, hp]
      simpa [mass_single, prob] using prob_nonneg (A 0)

    have two {d : ℕ} (A : Fin 2 → Set (Fin d → Bool))
        (ha : ∀ i, IsLowerSet (A i)) : 0 ≤ correlation A := by
      have hp : profile 2 =
          ↑([{{0}, {1}}, {{0,1}}] : List (Finset (Finset (Fin 2)))) := by decide +kernel
      unfold correlation
      rw [evaluate_profile, hp]
      simp (disch := decide) only [Multiset.map_coe, Multiset.sum_coe, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Finset.card_insert_of_notMem, Finset.card_singleton,
        Finset.prod_insert, Finset.prod_singleton, mass_pair, mass_single]
      have h := harris (ha 0) (ha 1)
      unfold prob at h
      norm_num
      linarith only [h]

    /- Ordinary Harris inequalities allow the conditional-covariance test even at
    probability zero. This is the conditional test from PR 234957 in normalized form. -/
    have cond {d : ℕ} {A B C : Set (Fin d → Bool)}
        (ha : IsLowerSet A) (hb : IsLowerSet B) (hc : IsLowerSet C)
        (h : prob (A ∩ B) * prob (A ∩ C) ≤ prob (A ∩ (B ∩ C)) * prob A) :
        0 ≤ score A B C := by
      by_cases hn : A.Nonempty
      · have hp : 0 < prob A := by
          obtain ⟨x,hx⟩ := hn
          refine div_pos (sum_pos' (fun y _ => hit_nonneg A y) ?_) (by positivity)
          exact ⟨x, mem_univ _, by simp [hit, hx]⟩
        have h₁ := mul_nonneg hp.le (sub_nonneg.mpr (harris ha (hb.inter hc)))
        have h₂ := mul_nonneg (sub_nonneg.mpr (harris ha hb)) (sub_nonneg.mpr (harris ha hc))
        apply nonneg_of_mul_nonneg_right _ hp
        unfold score
        linarith only [h, h₁, h₂]
      · rw [Set.not_nonempty_iff_eq_empty.mp hn]
        simp [score, prob_zero]

    have three_negative {d : ℕ} {A B C : Set (Fin d → Bool)}
        (ha : IsLowerSet A) (hb : IsLowerSet B) (hc : IsLowerSet C)
        (h : ¬ 0 ≤ score A B C) :
        prob (A ∩ (B ∩ C)) * prob A < prob (A ∩ B) * prob (A ∩ C) ∧
        prob (B ∩ (C ∩ A)) * prob B < prob (B ∩ C) * prob (B ∩ A) ∧
        prob (C ∩ (A ∩ B)) * prob C < prob (C ∩ A) * prob (C ∩ B) := by
      have h' := h
      rw [rotate A B C] at h'
      have h'' := h
      rw [← rotate C A B] at h''
      exact ⟨lt_of_not_ge fun hh => h (cond ha hb hc hh),
        lt_of_not_ge fun hh => h' (cond hb hc ha hh),
        lt_of_not_ge fun hh => h'' (cond hc ha hb hh)⟩

    let diff {d : ℕ} (i : Fin d) (X : Set (Fin d → Bool)) : ℝ :=
      prob (X ∩ {x | x i = false}) - prob (X ∩ {x | x i = true})

    have diff_eq {d : ℕ} (i : Fin (d+1)) (X : Set (Fin (d+1) → Bool)) :
        diff i X = (prob (face i false X) - prob (face i true X)) / 2 := by
      have hx (a b : Bool) : face i a {x | x i = b} =
          if a = b then Set.univ else ∅ := by
        ext x
        by_cases h : a = b <;> simp [face, sectionMap, h]
      unfold diff
      rw [slice_prob i (X ∩ {x | x i = false}), slice_prob i (X ∩ {x | x i = true})]
      simp [face_inter, hx, prob_zero]
      ring

    /- Exact correction to the average of the scores on opposite faces. -/
    have across {d : ℕ} (i : Fin (d+1)) (A B C : Set (Fin (d+1) → Bool)) :
        score A B C =
          (score (face i false A) (face i false B) (face i false C) +
           score (face i true A) (face i true B) (face i true C)) / 2 +
          ((diff i (A ∩ B)*diff i C + diff i (A ∩ C)*diff i B + diff i (B ∩ C)*diff i A) -
            (prob A*diff i B*diff i C + prob B*diff i A*diff i C + prob C*diff i A*diff i B)) := by
      unfold score
      simp only [diff_eq i, slice_prob i, face_inter]
      ring

    /- Enlarge one event without increasing the three-way intersection.
    Harris makes every such enlargement nonincreasing for the score. -/
    let saturated {d : ℕ} (A B C : Set (Fin d → Bool)) :=
      ∀ x, x ∉ A → ∃ y ≤ x, y ∉ A ∧ y ∈ B ∧ y ∈ C
    have expand {d : ℕ} {A B C : Set (Fin d → Bool)} (hA : IsLowerSet A)
        (hB : IsLowerSet B) (hC : IsLowerSet C) :
        ∃ D, IsLowerSet D ∧ A ⊆ D ∧ saturated D B C ∧ score D B C ≤ score A B C := by
      let D : Set (Fin d → Bool) := {x | ∀ y ≤ x, y ∈ B → y ∈ C → y ∈ A}
      have hD : IsLowerSet D := by
        intro x y hxy hx z hz
        exact hx z (hz.trans hxy)
      have hs : A ⊆ D := fun _ hx _ h _ _ => hA h hx
      have he : D ∩ (B ∩ C) = A ∩ (B ∩ C) := by
        ext x
        exact ⟨fun hx => ⟨hx.1 x le_rfl hx.2.1 hx.2.2, hx.2⟩, fun hx => ⟨hs hx.1, hx.2⟩⟩
      refine ⟨D, hD, hs, ?_, ?_⟩
      · intro x hx
        change ¬ (∀ y ≤ x, y ∈ B → y ∈ C → y ∈ A) at hx
        push Not at hx
        obtain ⟨y, hy, hb, hc, ha⟩ := hx
        exact ⟨y, hy, fun h => ha (h y le_rfl hb hc), hb, hc⟩
      · have h₁ := mul_le_mul_of_nonneg_right
          (prob_mono (Set.inter_subset_inter_left B hs)) (prob_nonneg C)
        have h₂ := mul_le_mul_of_nonneg_right
          (prob_mono (Set.inter_subset_inter_left C hs)) (prob_nonneg B)
        have h₃ := mul_nonneg (sub_nonneg.mpr (harris hB hC)) (sub_nonneg.mpr (prob_mono hs))
        unfold score
        rw [he]
        linarith only [h₁, h₂, h₃]
    have via_sat {d : ℕ}
        (hh : ∀ A B C : Set (Fin d → Bool), IsLowerSet A → IsLowerSet B → IsLowerSet C →
          (saturated A B C ∧ saturated B C A ∧ saturated C A B) → 0 ≤ score A B C)
        (A B C : Set (Fin d → Bool)) (hA : IsLowerSet A)
        (hB : IsLowerSet B) (hC : IsLowerSet C) : 0 ≤ score A B C := by
      obtain ⟨P, hP, hAP, sP, hp⟩ := expand hA hB hC
      obtain ⟨Q, hQ, hBQ, sQ, hq⟩ := expand hB hC hP
      obtain ⟨R, hR, hCR, sR, hr⟩ := expand hC hP hQ
      rw [rotate P B C] at hp
      rw [rotate Q C P] at hq
      rw [rotate R P Q] at hr
      refine le_trans (hh P Q R hP hQ hR ⟨?_, ?_, sR⟩) (hr.trans (hq.trans hp))
      · intro x hx
        obtain ⟨y, hy, h, hb, hc⟩ := sP x hx
        exact ⟨y, hy, h, hBQ hb, hCR hc⟩
      · intro x hx
        obtain ⟨y, hy, h, hc, hp'⟩ := sQ x hx
        exact ⟨y, hy, h, hCR hc, hp'⟩

    have tri (d : ℕ) (A B C : Set (Fin d → Bool))
        (hA : IsLowerSet A) (hB : IsLowerSet B) (hC : IsLowerSet C) :
        0 ≤ score A B C := by
      induction d with
      | zero =>
        revert A B C
        apply via_sat
        intro A B C hA hB hC sat
        by_contra bad
        exact bad (core 0 A B C hA hB hC sat
          ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
          (three_negative hA hB hC bad) (fun i => Fin.elim0 i))
      | succ d ih =>
        revert A B C
        apply via_sat
        intro A B C hA hB hC sat
        let allowed (X Y : Set (Fin (d+1) → Bool)) :=
          ∀ i : Fin (d+1), ¬ ((∀ x, x i = false → x ∈ X ∩ Y) ∨
            (∀ x, x i = true → x ∉ X ∪ Y))
        by_cases h : allowed A B ∧ allowed B C ∧ allowed C A
        · by_contra bad
          apply bad
          refine core _ A B C hA hB hC sat h (three_negative hA hB hC bad) ?_
          intro i
          apply lt_of_not_ge
          intro hok
          apply bad
          rw [across i A B C]
          have hs (b : Bool) := ih _ _ _ (face_lower i b hA) (face_lower i b hB) (face_lower i b hC)
          exact add_nonneg (div_nonneg (add_nonneg (hs false) (hs true)) (by norm_num))
            (sub_nonneg.mpr hok)
        · simp only [not_and_or, allowed, not_forall, not_not] at h
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
          · exact reduce_pair ih hA hB hC i hi
          · rw [rotate A B C]
            exact reduce_pair ih hB hC hA i hi
          · rw [← rotate C A B]
            exact reduce_pair ih hC hA hB i hi
    intro d n A hn hA
    by_cases h : n = 3
    · subst n
      rw [← correlation_eq A, score_eq]
      exact tri d _ _ _ (hA 0) (hA 1) (hA 2)
    · by_cases h₁ : n = 1
      · subst n
        rw [← correlation_eq A]
        exact one A
      by_cases h₂ : n = 2
      · subst n
        rw [← correlation_eq A]
        exact two A hA
      exact outside d n A (by omega) hA

end OMA.R_arxiv_2107_09838_R1_H1_R2
