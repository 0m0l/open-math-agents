import OMAStatements.S_arxiv_2503_05311
/- References:
Anirban Basak and Shaibal Karmakar, Upper tail bounds for irregular graphs (2025, v4 2026), Conjecture 1.10 and Section 1.5, https://arxiv.org/html/2503.05311v4
Asaf Cohen Antonir, Matan Harel, Frank Mousset, and Wojciech Samotij, Upper tails for irregular graphs beyond the mean-field regime (2026), Section 1.2, https://arxiv.org/html/2606.14564v1
-/

open OMA.S_arxiv_2503_05311
open Filter
open scoped Topology BigOperators

namespace OMA.BipartiteTail


/- The graph and its parameters. -/

def bipartite (t : ℕ) : SimpleGraph (Fin (2 + t)) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> omega⟩

instance (t : ℕ) : DecidableRel (bipartite t).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

def center {t : ℕ} := Fin.castAdd (n := 2) t
def leaf {t : ℕ} := Fin.natAdd (m := t) 2

theorem center_ne_leaf {t : ℕ} (a : Fin 2) (b : Fin t) :
    center a ≠ leaf b := by
  intro h
  have := congrArg Fin.val h
  simp [center, leaf] at this
  omega

def bipartiteEdge {t : ℕ} (x : Fin 2 × Fin t) : Sym2 (Fin (2+t)) :=
  s(center x.1, leaf x.2)

theorem bipartiteEdge_injective {t : ℕ} : Function.Injective (@bipartiteEdge t) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply Prod.ext
    · apply Fin.ext
      have he := congrArg Fin.val h₁
      exact he
    · apply Fin.ext
      have := congrArg Fin.val h₂
      simp [leaf] at this
      omega
  · exact (center_ne_leaf a d h₁).elim

theorem bipartiteEdge_mem {t : ℕ} (e : Sym2 (Fin (2+t))) :
    e ∈ (bipartite t).edgeSet ↔ ∃ x, bipartiteEdge x = e := by
  induction e using Sym2.ind with
  | _ i j =>
    constructor
    · intro h
      rw [SimpleGraph.mem_edgeSet] at h
      change (_ ∧ _) ∨ (_ ∧ _) at h
      rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
      · refine ⟨(⟨i.val,hi⟩, ⟨j.val - 2, by omega⟩), ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by
          simp [leaf]
          omega)⟩)
      · refine ⟨(⟨j.val,hj⟩, ⟨i.val - 2, by omega⟩), ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext (by
          simp [leaf]
          omega)⟩)
    · rintro ⟨⟨a,b⟩, he⟩
      rw [← he, bipartiteEdge, SimpleGraph.mem_edgeSet]
      exact Or.inl ⟨a.isLt, by simp [leaf]⟩

theorem edgeFinset_eq {t : ℕ} (I : Fintype ↑(bipartite t).edgeSet) :
    @SimpleGraph.edgeFinset _ (bipartite t) I = Finset.univ.image bipartiteEdge := by
  classical
  ext e
  simp [SimpleGraph.mem_edgeFinset, bipartiteEdge_mem]

theorem edge_ncard (t : ℕ) : (bipartite t).edgeSet.ncard = 2 * t := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  have he : (Set.toFinite (bipartite t).edgeSet).toFinset = (bipartite t).edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [he, edgeFinset_eq _, Finset.card_image_of_injective _ bipartiteEdge_injective]
  simp

theorem adj_center_leaf {t : ℕ} (a : Fin 2) (b : Fin t) :
    (bipartite t).Adj (center a) (leaf b) :=
  Or.inl ⟨a.isLt, by simp [leaf]⟩

theorem degree_max (t : ℕ) (ht : 2 ≤ t) : (bipartite t).maxDegree = t := by
  have left (a : Fin 2) : (bipartite t).degree (center a) = t := by
    change ((bipartite t).neighborFinset (center a)).card = t
    have h : (bipartite t).neighborFinset (center a) = Finset.univ.image leaf := by
      ext i
      induction i using Fin.addCases with
      | left b =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · intro h
          have h' : (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val) := h
          omega
        · rintro ⟨c,hc⟩
          exact (center_ne_leaf b c hc.symm).elim
      | right b =>
        exact iff_of_true (by simpa [leaf] using adj_center_leaf a b) (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    rw [h, Finset.card_image_of_injective _ (show Function.Injective (@leaf t) from Fin.natAdd_injective t 2)]
    simp
  have right (b : Fin t) : (bipartite t).degree (leaf b) = 2 := by
    change ((bipartite t).neighborFinset (leaf b)).card = 2
    have h : (bipartite t).neighborFinset (leaf b) = Finset.univ.image center := by
      ext i
      induction i using Fin.addCases with
      | left a =>
        exact iff_of_true (by simpa [center] using (adj_center_leaf a b).symm)
          (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      | right c =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · intro h
          have h' : ((2 + b.val < 2) ∧ 2 ≤ 2 + c.val) ∨
              ((2 + c.val < 2) ∧ 2 ≤ 2 + b.val) := h
          omega
        · rintro ⟨a,ha⟩
          exact (center_ne_leaf a c ha).elim
    rw [h, Finset.card_image_of_injective _ (show Function.Injective (@center t) from Fin.castAdd_injective 2 t)]
    simp
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro i
    induction i using Fin.addCases with
    | left a => exact (left a).le
    | right b => exact (right b).trans_le ht
  · exact (left 0).symm.trans_le (SimpleGraph.degree_le_maxDegree _ _)

theorem fractional_gt (t : ℕ) (ht : 1 < t) : 1 < fractionalIndependence (bipartite t) := by
  classical
  have h : ∀ a ∈ {a : ℝ | ∃ x : Fin (2 + t) → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧
      (∀ i j, (bipartite t).Adj i j → x i + x j ≤ 1) ∧ a = ∑ i, x i}, a ≤ 2 + t := by
    rintro a ⟨x, hx, _, rfl⟩
    calc
      ∑ i, x i ≤ ∑ _i : Fin (2+t), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hx i).2
      _ = 2 + t := by simp
  refine (Nat.one_lt_cast.mpr ht).trans_le (le_csSup ⟨2 + t, h⟩ ?_)
  let x (i : Fin (2+t)) : ℝ := if i.val < 2 then 0 else 1
  refine ⟨x, fun i => ?_, fun i j hij => ?_, ?_⟩
  · unfold x
    split <;> norm_num
  · change (_ ∧ _) ∨ (_ ∧ _) at hij
    rcases hij with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · simp only [x, if_pos hi, if_neg (not_lt.mpr hj), zero_add, le_refl]
    · simp only [x, if_pos hj, if_neg (not_lt.mpr hi), add_zero, le_refl]
  · rw [← (finSumFinEquiv (m := 2) (n := t)).sum_comp x, Fintype.sum_sum_type]
    have ha (a : Fin 2) : x (Fin.castAdd t a) = 0 := by
      exact if_pos a.isLt
    have hb (b : Fin t) : x (Fin.natAdd 2 b) = 1 := by
      apply if_neg
      change ¬ 2 + b.val < 2
      omega
    simp [ha, hb]

theorem strictly_balanced (t : ℕ) (ht : 2 ≤ t) : StrictlyBalanced (bipartite t) := by
  classical
  intro J hJ hne
  let A := Finset.univ.filter fun a : Fin 2 => center a ∈ J.verts
  let B := Finset.univ.filter fun b : Fin t => leaf b ∈ J.verts
  have hA : A.card ≤ 2 := by simpa using Finset.card_le_univ A
  have hB : B.card ≤ t := by simpa using Finset.card_le_univ B
  have hv : J.verts.ncard = A.card + B.card := by
    rw [Set.ncard_eq_toFinset_card]
    let E := finSumFinEquiv (m := 2) (n := t)
    have hh : (Set.toFinite J.verts).toFinset = (A.disjSum B).map E.toEmbedding := by
      ext v
      induction v using Fin.addCases with
      | left a =>
        have he : E (Sum.inl a) = Fin.castAdd t a := rfl
        rw [← he]
        rw [Set.Finite.mem_toFinset]
        simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inl_mem_disjSum]
        rw [he]
        exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          fun h => (Finset.mem_filter.mp h).2⟩
      | right b =>
        have he : E (Sum.inr b) = Fin.natAdd 2 b := rfl
        rw [← he]
        rw [Set.Finite.mem_toFinset]
        simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inr_mem_disjSum]
        rw [he]
        exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          fun h => (Finset.mem_filter.mp h).2⟩
    rw [hh, Finset.card_map, Finset.card_disjSum]
  have hvpos : 0 < A.card + B.card := by
    rw [← hv, Set.ncard_eq_toFinset_card, Finset.card_pos]
    simpa using hne
  have hedges : J.edgeSet.ncard ≤ A.card * B.card := by
    rw [Set.ncard_eq_toFinset_card]
    rw [← Finset.card_product, ← Finset.card_image_of_injective _ bipartiteEdge_injective]
    apply Finset.card_le_card
    intro e he
    have h : e ∈ J.edgeSet := by simpa using he
    obtain ⟨⟨a,b⟩, rfl⟩ := (bipartiteEdge_mem e).mp (J.edgeSet_subset h)
    have ha : J.Adj (center a) (leaf b) := SimpleGraph.Subgraph.mem_edgeSet.mp h
    exact Finset.mem_image.mpr ⟨(a,b), by simp [A, B, J.edge_vert ha, J.edge_vert (J.symm.symm _ _ ha)], rfl⟩
  rw [edge_ncard, hv]
  by_cases hfull : A.card = 2 ∧ B.card = t
  · have huv : J.verts = Set.univ := by
      have hcard : (Set.toFinite J.verts).toFinset.card = 2 + t := by
        rw [← Set.ncard_eq_toFinset_card, hv, hfull.1, hfull.2]
      have he : (Set.toFinite J.verts).toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard, Finset.card_univ, Fintype.card_fin])
      ext i
      have hi : i ∈ (Set.toFinite J.verts).toFinset := by rw [he]; simp
      simpa using hi
    have hs : J.edgeSet ⊂ (bipartite t).edgeSet := by
      refine ssubset_of_subset_of_ne J.edgeSet_subset ?_
      intro heq
      apply hJ.ne
      apply SimpleGraph.Subgraph.ext
      · exact huv
      · funext i j
        apply propext
        rw [← SimpleGraph.Subgraph.mem_edgeSet, heq, SimpleGraph.mem_edgeSet]
        rfl
    have hlt := Set.ncard_lt_ncard hs
    rw [edge_ncard] at hlt
    rw [hfull.1, hfull.2]
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  · calc
      J.edgeSet.ncard * (2+t) ≤ (A.card * B.card) * (2+t) := Nat.mul_le_mul_right _ hedges
      _ < 2 * t * (A.card + B.card) := by
        have ha : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
        rcases ha with ha | ha | ha
        · simp only [ha, Nat.zero_mul, Nat.zero_add]
          exact Nat.mul_pos (by omega) (by omega)
        · rw [ha, Nat.one_mul]
          nlinarith [Nat.mul_le_mul_left t hB, Nat.mul_le_mul_left 2 hB]
        · rw [ha]
          have hb : B.card < t := by omega
          have hh := Nat.mul_lt_mul_of_pos_left hb (show 0 < (4 : ℕ) by decide)
          nlinarith

/- A uniform quadratic lower bound for Bernoulli relative entropy. -/

theorem scale_log_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne']
  have he : x * (y / x - 1) = y - x := by field_simp
  rw [he] at h
  linarith

theorem entropy_nonneg {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ entropyCost p q := by
  have h₁ := scale_log_lower hq.1 hp.1
  have h₂ := scale_log_lower (sub_nonneg.mpr hq.2) (sub_pos.mpr hp.2)
  unfold entropyCost
  linarith

theorem entropy_sq {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Icc 0 1)
    (hlog : 8 ≤ -Real.log p) :
    (-Real.log p) * (max (q-p) 0)^2 / 8 ≤ entropyCost p q := by
  have h₀ := scale_log_lower (sub_nonneg.mpr hq.2) (sub_pos.mpr hp.2)
  by_cases hpq : q ≤ p
  · rw [max_eq_right (sub_nonpos.mpr hpq)]
    simpa using entropy_nonneg hp hq
  have hpq' : p < q := lt_of_not_ge hpq
  have hqpos : 0 < q := hp.1.trans hpq'
  rw [max_eq_left (sub_nonneg.mpr hpq'.le)]
  have hlogpos : 0 ≤ -Real.log p := by linarith
  have hsq : (q-p)^2 ≤ q := by
    have h : 0 ≤ (q-p) * (1 - (q-p)) := mul_nonneg (sub_nonneg.mpr hpq'.le)
      (by linarith [hq.2, hp.1])
    nlinarith [hp.1]
  have hsppos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp.1
  have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have he : (Real.sqrt p)^2 = p := Real.sq_sqrt hp.1.le
  have heq : (Real.sqrt q)^2 = q := Real.sq_sqrt hqpos.le
  by_cases hlarge : Real.sqrt p ≤ q
  · have hlogq := Real.log_le_log hsppos hlarge
    rw [Real.log_sqrt hp.1.le] at hlogq
    have h₁ : (-Real.log p) / 2 ≤ Real.log (q/p) := by
      rw [Real.log_div hqpos.ne' hp.1.ne']
      linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hq.1
    have h₃ := mul_le_mul_of_nonneg_left hlog hq.1
    have h₄ := mul_le_mul_of_nonneg_left hsq hlogpos
    unfold entropyCost
    linarith [hp.1]
  · have hsmall : q ≤ Real.sqrt p := (lt_of_not_ge hlarge).le
    have hhel : (Real.sqrt q - Real.sqrt p)^2 ≤ entropyCost p q := by
      have h := scale_log_lower hsqpos.le hsppos
      have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.sqrt q by positivity)
      rw [Real.log_div hsqpos.ne' hsppos.ne', Real.log_sqrt hqpos.le,
        Real.log_sqrt hp.1.le] at hm
      unfold entropyCost
      rw [Real.log_div hqpos.ne' hp.1.ne']
      calc
        _ = 2 * Real.sqrt q * (Real.sqrt q - Real.sqrt p) + (p-q) := by
          nlinarith
        _ ≤ _ := by
          calc
            _ ≤ 2 * Real.sqrt q * (Real.sqrt q * (Real.log q / 2 - Real.log p / 2)) +
                (1-q) * Real.log ((1-q)/(1-p)) := add_le_add hm (by simpa only [sub_sub_sub_cancel_left] using h₀)
            _ = _ := by linear_combination (Real.log q - Real.log p) * heq
    have hdiff : (q-p)^2 ≤ 4 * q * (Real.sqrt q - Real.sqrt p)^2 := by
      have hs : 0 ≤ Real.sqrt q - Real.sqrt p := sub_nonneg.mpr (Real.sqrt_le_sqrt hpq'.le)
      have hh : (Real.sqrt q + Real.sqrt p)^2 ≤ 4*q := by
        calc
          _ ≤ (2 * Real.sqrt q)^2 := by gcongr; linarith
          _ = _ := by nlinarith
      calc
        _ = (Real.sqrt q + Real.sqrt p)^2 * (Real.sqrt q - Real.sqrt p)^2 := by
          rw [← mul_pow, add_mul, mul_sub, mul_sub]
          congr 1
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    have hlogp : (-Real.log p) * Real.sqrt p ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsppos)
      rw [Real.log_inv, Real.log_sqrt hp.1.le] at h
      have hm := mul_le_mul_of_nonneg_right h hsppos.le
      have hright : ((Real.sqrt p)⁻¹ - 1) * Real.sqrt p = 1 - Real.sqrt p := by
        field_simp
      rw [hright] at hm
      linarith
    have hh : (-Real.log p) * q ≤ 2 :=
      (mul_le_mul_of_nonneg_left hsmall hlogpos).trans hlogp
    calc
      _ ≤ (4 * ((-Real.log p) * q)) * (Real.sqrt q - Real.sqrt p)^2 / 8 := by
        have hm := mul_le_mul_of_nonneg_left hdiff hlogpos
        linarith only [hm]
      _ ≤ (Real.sqrt q - Real.sqrt p)^2 := by
        have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.sqrt q - Real.sqrt p))
        linarith only [hm]
      _ ≤ _ := hhel

/- Bounds on weighted copies using the squared row norms. -/

theorem descFactorial_lower {n v b : ℕ} (h : b + v ≤ n) :
    b^v ≤ n.descFactorial v := by
  rw [Nat.descFactorial_eq_prod_range]
  have hh : ∀ i ∈ Finset.range v, b ≤ n-i := ?_
  · simpa only [Finset.card_range] using Finset.pow_card_le_prod (Finset.range v) (fun i => n-i) b hh
  · intro i hi
    have := Finset.mem_range.mp hi
    omega

theorem homogeneous_copies (t n : ℕ) (p : ℝ) :
    weightedCopies (bipartite t) (fun _ : Sym2 (Fin n) => p) =
      (n.descFactorial (2+t) : ℝ) * p^(2*t) := by
  classical
  unfold weightedCopies
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, nsmul_eq_mul]
  have h (I : Fintype ↑(bipartite t).edgeSet) :
      (@SimpleGraph.edgeFinset _ (bipartite t) I).card = 2*t := by
    rw [edgeFinset_eq I, Finset.card_image_of_injective _ bipartiteEdge_injective]
    simp
  rw [h _]

theorem homogeneous_lower {t n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hn : 2 * (2+t)^2 ≤ n)
    (hnp : (n:ℝ) * p^2 = 1) :
    (n:ℝ)^2 / 2 ≤ weightedCopies (bipartite t) (fun _ : Sym2 (Fin n) => p) := by
  rw [homogeneous_copies]
  let v := 2+t
  have hvle : v ≤ n := by dsimp [v] at *; nlinarith
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := descFactorial_lower (b := n-v) (v := v) (n := n) (by omega)
  have hpow : ((n:ℝ)-v)^v ≤ (n.descFactorial v : ℝ) := by exact_mod_cast hh
  have hrat' : 2*(v : ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast (show 2*v^2 ≤ n from hn)
  have hrat : (v : ℝ)^2 ≤ (n:ℝ)/2 := by linarith
  have hBern : (1:ℝ)/2 ≤ (1 - (v:ℝ)/n)^v := by
    have h := one_add_mul_le_pow (a := -(v:ℝ)/n) (by
      have hvle' : (v:ℝ) ≤ (n:ℝ) := by exact_mod_cast hvle
      have : (v:ℝ)/n ≤ 1 := (div_le_iff₀ hnpos).2 (by simpa using hvle')
      rw [neg_div]
      linarith) v
    have hx : (v:ℝ) * ((v:ℝ)/n) ≤ 1/2 := by
      rw [← mul_div_assoc, ← pow_two]
      exact (div_le_iff₀ hnpos).2 (by linarith)
    simp only [neg_div, ← sub_eq_add_neg, mul_neg] at h
    linarith
  have hbase : (n:ℝ) - v = (n:ℝ) * (1 - (v:ℝ)/n) := by field_simp
  have hx : (n:ℝ)^v * p^(2*t) = (n:ℝ)^2 := by
    dsimp [v]
    rw [pow_add, pow_mul, mul_assoc, ← mul_pow, hnp, one_pow, mul_one]
  calc
    _ = ((n:ℝ)^v * p^(2*t)) * (1/2) := by rw [hx]; ring
    _ ≤ ((n:ℝ)^v * p^(2*t)) * (1 - (v:ℝ)/n)^v :=
      mul_le_mul_of_nonneg_left hBern (by positivity)
    _ = ((n:ℝ)-v)^v * p^(2*t) := by rw [hbase, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

def pairFun (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun x i := if i = 0 then x.1 else x.2
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv x := by
    ext <;> simp

noncomputable def qmat {n : ℕ} (q : Sym2 (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  if i=j then 0 else q s(i,j)

theorem qmat_nonneg {n : ℕ} {q : Sym2 (Fin n) → ℝ}
    (hq : ∀ e, q e ∈ Set.Icc 0 1) (i j) : 0 ≤ qmat q i j := by
  unfold qmat
  split
  · exact le_rfl
  · exact (hq _).1

theorem copies_le_codegrees {t n : ℕ} {q : Sym2 (Fin n) → ℝ}
    (hq : ∀ e, q e ∈ Set.Icc 0 1) :
    weightedCopies (bipartite t) q ≤ ∑ i : Fin n, ∑ j : Fin n,
      (∑ k : Fin n, qmat q i k * qmat q j k)^t := by
  classical
  let f (x : (Fin n × Fin n) × (Fin t → Fin n)) : ℝ :=
    ∏ k : Fin t, qmat q x.1.1 (x.2 k) * qmat q x.1.2 (x.2 k)
  let E : (Fin (2+t) → Fin n) ≃ (Fin n × Fin n) × (Fin t → Fin n) :=
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin n))).trans
      (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin t) (Fin n))).trans
      (Equiv.prodCongr (pairFun (Fin n)) (Equiv.refl _))
  let e : (Fin (2+t) ↪ Fin n) ↪ (Fin n × Fin n) × (Fin t → Fin n) :=
    ⟨fun x => E x, fun x y h => Function.Embedding.ext fun i => congrFun (E.injective h) i⟩
  calc
    _ = ∑ x : Fin (2+t) ↪ Fin n, f (e x) := by
      unfold weightedCopies
      apply Finset.sum_congr rfl
      intro x _
      rw [edgeFinset_eq _, Finset.prod_image bipartiteEdge_injective.injOn, Fintype.prod_prod_type]
      simp only [bipartiteEdge, Sym2.map_mk, f, e, E]
      rw [Finset.prod_comm]
      apply Fintype.prod_congr
      intro k
      rw [Fin.prod_univ_two]
      change q s(x (center 0), x (leaf k)) * q s(x (center 1), x (leaf k)) =
        qmat q (x (center 0)) (x (leaf k)) * qmat q (x (center 1)) (x (leaf k))
      rw [qmat, qmat, if_neg (x.injective.ne (center_ne_leaf 0 k)),
        if_neg (x.injective.ne (center_ne_leaf 1 k))]
    _ ≤ ∑ x, f x := by
      rw [← Finset.sum_map Finset.univ e f]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro x _ _
      exact Finset.prod_nonneg fun k _ => mul_nonneg (qmat_nonneg hq _ _) (qmat_nonneg hq _ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rw [← Fintype.sum_prod_type (fun x : Fin n × Fin n => (∑ k : Fin n, qmat q x.1 k * qmat q x.2 k)^t)]
      apply Fintype.sum_congr
      intro x
      change (∑ y : Fin t → Fin n, ∏ k : Fin t, qmat q x.1 (y k) * qmat q x.2 (y k)) = _
      rw [← Fintype.prod_sum (fun (_ : Fin t) (j : Fin n) => qmat q x.1 j * qmat q x.2 j)]
      simp

theorem pow_add_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    a^(m+1)+b^(m+1) ≤ (a+b)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = a^m.succ*a + b^m.succ*b := by rw [pow_succ a, pow_succ b]
      _ ≤ (a^m.succ+b^m.succ)*(a+b) := by
        nlinarith only [mul_nonneg (pow_nonneg ha m.succ) hb, mul_nonneg (pow_nonneg hb m.succ) ha]
      _ ≤ _ := by
        rw [pow_succ (a+b)]
        exact mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)

theorem sum_pow_lower {α : Type*} [DecidableEq α] (s : Finset α)
    (x : α → ℝ) (h : ∀ i, 0 ≤ x i) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ s, (x i)^m ≤ (∑ i ∈ s, x i)^m := by
  induction s using Finset.induction_on with
  | empty => simp [hm.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (add_le_add le_rfl ih).trans
      (pow_add_lower (h a) (Finset.sum_nonneg fun i _ => h i) m)

noncomputable def rowEnergy {n : ℕ} (p : ℝ) (q : Sym2 (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (max (qmat q i j - p) 0)^2

theorem weighted_upper {r n : ℕ} {p : ℝ} {q : Sym2 (Fin n) → ℝ}
    (hr : 0 < r) (hq : ∀ e, q e ∈ Set.Icc 0 1)
    (hnp : (n:ℝ) * p^2 = 1) :
    weightedCopies (bipartite (2*r)) q ≤ (4:ℝ)^(2*r) *
       ((n:ℝ) + (∑ i, rowEnergy p q i)^r)^2 := by
  let D (i : Fin n) : ℝ := ∑ j, (qmat q i j)^2
  let S := ∑ i, rowEnergy p q i
  have hS (i) : 0 ≤ rowEnergy p q i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hrow (i) : D i ≤ 2 * (1 + rowEnergy p q i) := by
    calc
      _ ≤ ∑ j : Fin n, 2 * (p^2 + (max (qmat q i j-p) 0)^2) := by
        apply Finset.sum_le_sum
        intro j _
        have h₁ : qmat q i j ≤ p + max (qmat q i j-p) 0 := by
          linarith [le_max_left (qmat q i j-p) 0]
        have h₂ := pow_le_pow_left₀ (qmat_nonneg hq i j) h₁ 2
        nlinarith [sq_nonneg (p-max (qmat q i j-p) 0)]
      _ = _ := by simp [rowEnergy, ← Finset.mul_sum, Finset.sum_add_distrib, hnp]
  have hrowpow (i) : (D i)^r ≤ (4:ℝ)^r * (1+(rowEnergy p q i)^r) := by
    let a := rowEnergy p q i
    have hD : 0 ≤ D i := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc
      _ ≤ (2 * (1+a))^r := pow_le_pow_left₀ hD (hrow i) _
      _ ≤ (4 * max 1 a)^r := pow_le_pow_left₀ (mul_nonneg (by norm_num) (by linarith [show 0 ≤ a from hS i])) (by
        have h₁ := le_max_left 1 a
        have h₂ := le_max_right 1 a
        linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total 1 a with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left zero_le_one
        · rw [max_eq_left h, one_pow]
          exact le_add_of_nonneg_right (pow_nonneg (hS i) _)
  have hpair (i j : Fin n) :
      (∑ k : Fin n, qmat q i k * qmat q j k)^(2*r) ≤ D i ^ r * D j ^ r := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) _
  have hsum : ∑ i, (D i)^r ≤ (4:ℝ)^r * ((n:ℝ)+S^r) := calc
    _ ≤ ∑ i, (4:ℝ)^r * (1+(rowEnergy p q i)^r) := Finset.sum_le_sum fun i _ => hrowpow i
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_pow_lower _ _ hS r hr)) (by positivity)
  calc
    _ ≤ _ := copies_le_codegrees hq
    _ ≤ ∑ i, ∑ j, D i ^ r * D j ^ r := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hpair i j
    _ = (∑ i, (D i)^r)^2 := by rw [pow_two, Finset.sum_mul]; simp only [Finset.mul_sum]
    _ ≤ ((4:ℝ)^r * ((n:ℝ)+S^r))^2 := by
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg
        (Finset.sum_nonneg fun j _ => sq_nonneg _) _) hsum _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm r]

theorem energy_sum {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (q : Sym2 (Fin n) → ℝ) :
    (∑ i, rowEnergy p q i) =
      2 * ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (max (q e-p) 0)^2 := by
  classical
  let f (x : Fin n × Fin n) : ℝ := (max (qmat q x.1 x.2-p) 0)^2
  let g (x : Fin n × Fin n) : Sym2 (Fin n) := s(x.1,x.2)
  change (∑ i : Fin n, ∑ j : Fin n, f (i,j)) = _
  rw [← Fintype.sum_prod_type, ← Finset.sum_fiberwise Finset.univ g f]
  have h (e : Sym2 (Fin n)) :
      (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)) with g x = e, f x) =
      if e.IsDiag then 0 else 2 * (max (q e-p) 0)^2 := by
    induction e using Sym2.ind with
    | _ i j =>
      have hu : {x ∈ (Finset.univ : Finset (Fin n × Fin n)) | g x = s(i,j)} = {(i,j),(j,i)} := by
        ext x
        rcases x with ⟨a,b⟩
        simp [g, Prod.ext_iff]
      rw [hu]
      by_cases hij : i=j
      · subst j
        simp [f, qmat, max_eq_right (neg_nonpos.mpr hp)]
      · have hx : (i,j) ≠ (j,i) := fun h => hij (congrArg Prod.fst h)
        have hs : s(j,i) = s(i,j) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr hx), Finset.sum_singleton]
        simp only [Sym2.mk_isDiag_iff, hij, if_false, f, qmat, Ne.symm hij, hs, two_mul]
  have h' (e : Sym2 (Fin n)) :
      (∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)) with g x = e, f x) =
      if ¬e.IsDiag then 2 * (max (q e-p) 0)^2 else 0 := by
    rw [h]
    by_cases he : e.IsDiag <;> simp [he]
  simp only [h', ← Finset.sum_filter, Finset.mul_sum]
  congr 1
  ext e
  simp [Sym2.mem_diagSet]

theorem energy_cost {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hlog : 8 ≤ -Real.log p) {q : Sym2 (Fin n) → ℝ} (hq : ∀ e, q e ∈ Set.Icc 0 1) :
    (-Real.log p) * (∑ i, rowEnergy p q i) / 16 ≤
      ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, entropyCost p (q e) := by
  rw [energy_sum hp.1.le]
  calc
    _ = ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (-Real.log p) *
        (max (q e-p) 0)^2 / 8 := by
      rw [← mul_assoc]
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ ≤ _ := Finset.sum_le_sum fun e _ => entropy_sq hp (hq e) hlog

/- Finite product probabilities and independent block events. -/

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def mass {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (x : α → Bool) : ℝ :=
  ∏ i, coin p (x i)

noncomputable def prob {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ)
    (P : (α → Bool) → Prop) : ℝ := by
  classical
  exact ∑ x, if P x then mass p x else 0

theorem mass_nonneg {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : α → Bool) : 0 ≤ mass p x := by
  apply Finset.prod_nonneg
  intro i _
  unfold coin
  split
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

theorem prob_mono {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {P Q : (α → Bool) → Prop} (h : ∀ x, P x → Q x) : prob p P ≤ prob p Q := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro x _
  by_cases hP : P x
  · rw [if_pos hP, if_pos (h x hP)]
  · rw [if_neg hP]
    split
    · exact mass_nonneg hp x
    · exact le_rfl

theorem sum_mass {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) : ∑ x : α → Bool, mass p x = 1 := by
  classical
  unfold mass
  rw [← Fintype.prod_sum]
  simp [coin]

theorem prob_compl {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ)
    (P : (α → Bool) → Prop) : prob p (fun x => ¬P x) = 1 - prob p P := by
  classical
  have h : prob p (fun x => ¬P x) + prob p P = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (sum_mass (α := α) p)
    intro x _
    by_cases hx : P x <;> simp [hx]
  linarith

theorem prob_all {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*} [∀ i, Fintype (β i)]
    (f : (i : α) → β i → ℝ) (P : (i : α) → β i → Prop) : by
    classical
    exact (∑ x : (i : α) → β i, if ∀ i, P i (x i) then ∏ i, f i (x i) else 0) =
      ∏ i, ∑ x : β i, if P i x then f i x else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, P i (x i)
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem prob_relabel {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : ℝ)
    (e : α ≃ β) (P : (α → Bool) → Prop) :
    prob p (fun x => P (x ∘ e)) = prob p P := by
  classical
  unfold prob
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool))
  intro x
  change (if P (x ∘ e) then mass p x else 0) =
    (if P (x ∘ e) then mass p (x ∘ e) else 0)
  unfold mass
  simp only [Function.comp_apply, e.prod_comp (fun i => coin p (x i))]

theorem prob_sum_left {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : ℝ)
    (P : (α → Bool) → Prop) : prob p (fun x : α ⊕ β → Bool => P (x ∘ Sum.inl)) = prob p P := by
  classical
  unfold prob
  calc
    _ = ∑ x : (α → Bool) × (β → Bool), if P x.1 then mass p x.1 * mass p x.2 else 0 := by
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bool)
      intro x
      rw [mass, Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      split
      · simp only [← Finset.mul_sum, sum_mass, mul_one]
      · simp

theorem prob_prod_blocks {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : ℝ)
    (P : α → (β → Bool) → Prop) :
    prob p (fun x : α × β → Bool => ∀ i : α, P i (fun j : β => x (i,j))) =
      ∏ i, prob p (P i) := by
  classical
  unfold prob
  rw [← prob_all (fun _ x => mass p x) P]
  apply Fintype.sum_equiv (Equiv.curry α β Bool)
  intro x
  unfold mass
  rw [Fintype.prod_prod_type]
  by_cases h : ∀ i : α, P i (fun j : β => x (i,j))
  · rw [if_pos h]
    exact (if_pos (show ∀ i, P i ((Equiv.curry α β Bool) x i) from h)).symm
  · rw [if_neg h]
    exact (if_neg (show ¬ ∀ i, P i ((Equiv.curry α β Bool) x i) from h)).symm

theorem prob_select {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : ℝ)
    (e : α ↪ β) (P : (α → Bool) → Prop) :
    prob p (fun x => P (x ∘ e)) = prob p P := by
  classical
  let E := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range e))
  have h : ∀ x : β → Bool, (x ∘ E) ∘ Sum.inl = x ∘ e := by
    intro x
    funext i
    rfl
  calc
    _ = prob p (fun x => (fun y => P (y ∘ Sum.inl)) (x ∘ E)) := by
      apply congrArg (prob p)
      funext x
      change P (x ∘ e) = P ((x ∘ E) ∘ Sum.inl)
      rw [h]
    _ = _ := (prob_relabel p E _).trans (prob_sum_left p P)

def good (x : Fin 2 → Bool) : Prop := x 0 = true ∧ x 1 = true

theorem prob_good (p : ℝ) : prob p good = p^2 := by
  classical
  have h (x : Fin 2 → Bool) : good x ↔ x = fun _ => true := by
    constructor
    · rintro ⟨h0,h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · rintro rfl
      exact ⟨rfl,rfl⟩
  simp [prob, h, mass, coin, pow_two]

theorem prob_at_least_one {L : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hL : (L : ℝ) * p^2 ≤ 1) :
    (L : ℝ) * p^2 / 2 ≤ prob p (fun x : Fin L × Fin 2 → Bool =>
      ∃ j : Fin L, good (fun a => x (j,a))) := by
  classical
  have hneg : prob p (fun x : Fin L × Fin 2 → Bool =>
      ¬∃ j : Fin L, good (fun a => x (j,a))) = (1-p^2)^L := by
    simp_rw [not_exists]
    rw [prob_prod_blocks p (fun (_ : Fin L) x => ¬ good x)]
    simp [prob_compl, prob_good]
  rw [prob_compl] at hneg
  let z := (1-p^2)^L
  have hp2 : 0 ≤ 1-p^2 := by nlinarith [hp.1, hp.2, mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have hz : 0 ≤ z := pow_nonneg hp2 _
  have hprod : z * (1 + (L:ℝ)*p^2) ≤ 1 := calc
    _ ≤ z * (1 + p^2)^L := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by nlinarith [sq_nonneg p]) _) hz
    _ = (1 - p^4)^L := by unfold z; rw [← mul_pow]; congr 1; ring
    _ ≤ 1^L := pow_le_pow_left₀ (by
      have h := mul_nonneg hp2 (show 0 ≤ 1 + p^2 by positivity)
      nlinarith) (by linarith [show 0 ≤ p^4 by positivity]) _
    _ = 1 := one_pow _
  have hprob : prob p (fun x : Fin L × Fin 2 → Bool => ∃ j : Fin L, good (fun a => x (j,a))) =
      1-z := by change 1 - _ = z at hneg; linarith
  rw [hprob]
  have hmul : (L:ℝ)*p^2 ≤ (1-z) * (1+(L:ℝ)*p^2) := by linarith
  have hzle : z ≤ 1 := by nlinarith [mul_nonneg hz (show 0 ≤ (L:ℝ)*p^2 by positivity)]
  have htwo : (1-z) * (1 + (L:ℝ)*p^2) ≤ (1-z)*2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/- The edge-coordinate law of the random graph and the common-neighbor event. -/

abbrev GraphEdge (n : ℕ) := {e : Sym2 (Fin n) // ¬e.IsDiag}

theorem top_mem {n : ℕ} (e : Sym2 (Fin n)) :
    e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ↔ ¬e.IsDiag := by
  rw [SimpleGraph.edgeSet_top]
  exact not_congr Sym2.mem_diagSet

noncomputable def graphBits (n : ℕ) : SimpleGraph (Fin n) ≃ (GraphEdge n → Bool) := by
  classical
  let build (x : GraphEdge n → Bool) := SimpleGraph.fromEdgeSet
    {e | ∃ u : GraphEdge n, u.val = e ∧ x u = true}
  have hb (x : GraphEdge n → Bool) (e : GraphEdge n) :
      e.val ∈ (build x).edgeSet ↔ x e = true := by
    unfold build
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, e.prop, not_false_eq_true, and_true]
    constructor
    · rintro ⟨u,h,hu⟩
      rwa [Subtype.ext h] at hu
    · exact fun h => ⟨e,rfl,h⟩
  refine ⟨fun G e => decide (e.val ∈ G.edgeSet), build, ?_, ?_⟩
  · intro G
    apply SimpleGraph.edgeSet_inj.mp
    ext e
    by_cases he : e.IsDiag
    · have h₁ : e ∉ G.edgeSet := fun h => (top_mem e).mp (SimpleGraph.edgeSet_mono le_top h) he
      have h₂ : e ∉ (build (fun u => decide (u.val ∈ G.edgeSet))).edgeSet :=
        fun h => (top_mem e).mp (SimpleGraph.edgeSet_mono le_top h) he
      simp [h₁,h₂]
    · simpa only [decide_eq_true_eq] using hb (fun u => decide (u.val ∈ G.edgeSet)) ⟨e,he⟩
  · intro x
    funext e
    have h := hb x e
    cases hx : x e <;> simp_all

theorem graphBits_true {n : ℕ} (G : SimpleGraph (Fin n)) (e : GraphEdge n) :
    graphBits n G e = true ↔ e.val ∈ G.edgeSet := by
  classical
  change decide (e.val ∈ G.edgeSet) = true ↔ _
  simp

theorem graph_mass {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) :
    mass p (graphBits n G) = p^G.edgeSet.ncard * (1-p)^(n.choose 2-G.edgeSet.ncard) := by
  classical
  let P (e : GraphEdge n) : Prop := e.val ∈ G.edgeSet
  have hcard : Fintype.card {e // P e} = G.edgeSet.ncard := by
    let E : {e // P e} ≃ G.edgeSet :=
      ⟨fun e => ⟨e.val.val,e.prop⟩,
       fun e => ⟨⟨e.val,(top_mem _).mp (SimpleGraph.edgeSet_mono le_top e.prop)⟩,e.prop⟩,
       fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr E, Set.ncard_eq_toFinset_card']
    exact (SimpleGraph.edgeFinset_card (G := G)).symm
  have hcompl : Fintype.card {e // ¬P e} = n.choose 2 - G.edgeSet.ncard := by
    rw [Fintype.card_subtype_compl, hcard]
    change Fintype.card {e : Sym2 (Fin n) // ¬e.IsDiag} - _ = _
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  unfold mass
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1
  · rw [← hcard]
    apply Finset.prod_eq_pow_card
    intro e _
    simp [coin, (graphBits_true G e.val).mpr e.prop]
  · rw [← hcompl]
    apply Finset.prod_eq_pow_card
    intro e _
    have he : graphBits n G e.val ≠ true := fun h => e.prop ((graphBits_true G e.val).mp h)
    simp [coin, he]

theorem upperTail_as_prob {t n : ℕ} (p δ : ℝ) :
    upperTail (bipartite t) n p δ =
      prob p (fun x => (1+δ) * (n:ℝ)^(2+t) * p^((bipartite t).edgeSet.ncard) ≤
        (((graphBits n).symm x).labelledCopyCount (bipartite t) : ℝ)) := by
  classical
  unfold upperTail prob
  apply Fintype.sum_equiv (graphBits n)
  intro G
  simp [graph_mass]

def blockEdge {n K L : ℕ} (c : Fin 2 ↪ Fin n) (w : Fin K × Fin L ↪ Fin n)
    (h : ∀ a x, c a ≠ w x) : Fin K × (Fin L × Fin 2) ↪ GraphEdge n where
  toFun x := ⟨s(c x.2.2, w (x.1,x.2.1)), fun hh => h x.2.2 _ (Sym2.mk_isDiag_iff.mp hh)⟩
  inj' x y he := by
    have he' := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases he' with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · have hcw := c.injective h₁
      have hww := w.injective h₂
      have hfst := congrArg (@Prod.fst (Fin K) (Fin L)) hww
      have hsnd := congrArg (@Prod.snd (Fin K) (Fin L)) hww
      exact Prod.ext hfst (Prod.ext hsnd hcw)
    · exact (h _ _ h₁).elim

def splitVertices {t n : ℕ} (c : Fin 2 → Fin n) (d : Fin t → Fin n) :
    Fin (2+t) → Fin n := Fin.addCases c d

@[simp] theorem splitVertices_left {t n : ℕ} (c : Fin 2 → Fin n) (d : Fin t → Fin n) (a : Fin 2) :
    splitVertices c d (Fin.castAdd t a) = c a := Fin.addCases_left a

@[simp] theorem splitVertices_right {t n : ℕ} (c : Fin 2 → Fin n) (d : Fin t → Fin n) (b : Fin t) :
    splitVertices c d (Fin.natAdd 2 b) = d b := Fin.addCases_right b

def commonCopy {t K n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin 2 ↪ Fin n) (d : Fin K ↪ Fin n) (h : ∀ a i, c a ≠ d i)
    (hAdj : ∀ a i, G.Adj (c a) (d i)) (f : Fin t ↪ Fin K) : (bipartite t).Copy G where
  toHom := ⟨splitVertices c (d ∘ f), by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rename_i a b
      have hh : (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val) := hij
      omega
    · simpa only [splitVertices_left, splitVertices_right, Function.comp_apply] using hAdj _ _
    · simpa only [splitVertices_left, splitVertices_right, Function.comp_apply] using (hAdj _ _).symm
    · rename_i a b
      have hh : (2+a.val < 2 ∧ 2 ≤ 2+b.val) ∨ (2+b.val < 2 ∧ 2 ≤ 2+a.val) := hij
      omega⟩
  injective' := by
    change Function.Injective (splitVertices c (d ∘ f))
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [splitVertices_left, splitVertices_right, Function.comp_apply] at hij
    · exact congrArg (Fin.castAdd t) (c.injective hij)
    · exact (h _ _ hij).elim
    · exact (h _ _ hij.symm).elim
    · exact congrArg (Fin.natAdd 2) (f.injective (d.injective hij))

theorem commonCopy_injective {t K n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin 2 ↪ Fin n) (d : Fin K ↪ Fin n) (h : ∀ a i, c a ≠ d i)
    (hAdj : ∀ a i, G.Adj (c a) (d i)) :
    Function.Injective (commonCopy G c d h hAdj (t := t)) := by
  intro f g hfg
  apply Function.Embedding.ext
  intro j
  have hx := congrArg (fun w : (bipartite t).Copy G => w (Fin.natAdd 2 j)) hfg
  change splitVertices c (d ∘ f) (Fin.natAdd 2 j) =
    splitVertices c (d ∘ g) (Fin.natAdd 2 j) at hx
  simp only [splitVertices_right, Function.comp_apply] at hx
  exact d.injective hx

theorem copy_count_common {t K n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin 2 ↪ Fin n) (d : Fin K ↪ Fin n) (h : ∀ a i, c a ≠ d i)
    (hAdj : ∀ a i, G.Adj (c a) (d i)) :
    K.descFactorial t ≤ G.labelledCopyCount (bipartite t) := by
  classical
  have hle (I : Fintype ((bipartite t).Copy G)) :
      K.descFactorial t ≤ @Fintype.card _ I := by
    have hl := @Fintype.card_le_of_injective (Fin t ↪ Fin K) ((bipartite t).Copy G) _ I
      (commonCopy G c d h hAdj (t := t)) (commonCopy_injective G c d h hAdj)
    simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using hl
  unfold SimpleGraph.labelledCopyCount
  exact hle _

theorem tail_blocks {t n K L : ℕ} {p δ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hL : (L:ℝ)*p^2 ≤ 1)
    (hcount : (1+δ) * (n:ℝ)^(2+t) * p^(2*t) ≤ (K.descFactorial t : ℝ))
    (c : Fin 2 ↪ Fin n) (w : Fin K × Fin L ↪ Fin n)
    (hw : ∀ a v, c a ≠ w v) :
    ((L:ℝ)*p^2/2)^K ≤ upperTail (bipartite t) n p δ := by
  classical
  let P (x : Fin K × (Fin L × Fin 2) → Bool) : Prop :=
    ∀ i : Fin K, ∃ j : Fin L, good (fun a => x (i,j,a))
  have hprod : ((L:ℝ)*p^2/2)^K ≤ prob p P := by
    unfold P
    rw [prob_prod_blocks p (fun (_ : Fin K) x => ∃ j : Fin L, good (fun a => x (j,a)))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (prob_at_least_one hp hL) _
  rw [upperTail_as_prob]
  refine hprod.trans ((prob_select p (blockEdge c w hw) P).ge.trans (prob_mono hp ?_))
  intro x hx
  let G := (graphBits n).symm x
  have hbits : graphBits n G = x := (graphBits n).apply_symm_apply x
  choose j hj using (show ∀ i : Fin K, ∃ j : Fin L,
    good (fun a => x (blockEdge c w hw (i,j,a))) from hx)
  let d : Fin K ↪ Fin n :=
    ⟨fun i => w (i,j i), fun a b h => congrArg Prod.fst (w.injective h)⟩
  have hadj (a : Fin 2) (i : Fin K) : G.Adj (c a) (d i) := by
    rw [← SimpleGraph.mem_edgeSet]
    have he : graphBits n G (blockEdge c w hw (i,j i,a)) = true := by
      rw [hbits]
      have h := hj i
      fin_cases a
      · exact h.1
      · exact h.2
    exact (graphBits_true G _).mp he
  rw [edge_ncard]
  exact hcount.trans (Nat.cast_le.mpr (copy_count_common G c d (fun a i => hw a (i,j i)) hadj))

/- Comparison along the subsequence of perfect powers. -/

noncomputable def density (n : ℕ) : ℝ :=
  if 2 ≤ n then (n:ℝ)^(-(1:ℝ)/2) else 1/2

theorem density_sq {n : ℕ} (hn : 2 ≤ n) :
    density n ^ 2 = (n:ℝ)⁻¹ := by
  rw [density, if_pos hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_neg_one]

theorem density_mem (n : ℕ) : density n ∈ Set.Ioo 0 1 := by
  by_cases hn : 2 ≤ n
  · have hp : 0 < density n := by
      rw [density, if_pos hn]
      have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hs := density_sq hn
    have hi : (n:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn'
    exact ⟨hp, by nlinarith⟩
  · norm_num [density, hn]

theorem density_sparse {t : ℕ} (ht : 2 < t) :
    Tendsto (fun n : ℕ => density n / (n:ℝ)^(-(1:ℝ)/(bipartite t).maxDegree)) atTop (𝓝 0) := by
  rw [degree_max t (by omega)]
  have ht' : (2:ℝ) < t := by exact_mod_cast ht
  have ha : 0 < (1:ℝ)/2 - 1/(t:ℝ) := by
    have h : (1:ℝ)/(t:ℝ) < 1/2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    linarith
  refine ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change (n:ℝ)^(-((1:ℝ)/2 - 1/(t:ℝ))) = _
  rw [density, if_pos hn, ← Real.rpow_sub hn']
  congr 1
  ring

theorem density_denom {t n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^(2+t) * density n ^ (2*t) = (n:ℝ)^2 := by
  rw [pow_add, pow_mul (density n), mul_assoc, ← mul_pow, density_sq hn]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [hn']

theorem density_expectation (t : ℕ) :
    Tendsto (fun n : ℕ =>
      (Real.log n)^(fractionalIndependence (bipartite t) /
        (fractionalIndependence (bipartite t)-1)) /
        ((n:ℝ)^(2+t)*density n ^ (bipartite t).edgeSet.ncard)) atTop (𝓝 0) := by
  let a := fractionalIndependence (bipartite t)/(fractionalIndependence (bipartite t)-1)
  have h := (isLittleO_log_rpow_rpow_atTop a (s := 2) (by norm_num)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  change (Real.log n)^a / (n:ℝ)^(2:ℝ) = _
  rw [edge_ncard, density_denom hn]
  norm_cast

theorem variation_lower {r b n : ℕ} {p : ℝ} (hr : 4 ≤ r)
    (hbn : b^r = n) (hn : 2*(2+2*r)^2 ≤ n) (h8 : 8 ≤ n) (hp : p ∈ Set.Ioo 0 1)
    (hnp : (n:ℝ)*p^2 = 1) (hlog : 8 ≤ -Real.log p) :
    (-Real.log p)*(b:ℝ)/16 ≤ variationalCost (bipartite (2*r)) n p ((8:ℝ)^(2*r)/2) := by
  classical
  let t := 2*r
  let δ := (8:ℝ)^t
  have hnb : (b:ℝ)^r = (n:ℝ) := by exact_mod_cast hbn
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ : 2 ≤ δ := calc
    _ ≤ (8:ℝ)^1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [t]; omega)
  have hpower : (4:ℝ)^t * 16 ≤ δ := by
    change _ ≤ (8:ℝ)^t
    rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [t]; omega)
  unfold variationalCost
  change _ ≤ sInf {s : ℝ | ∃ q : Sym2 (Fin n) → ℝ,
    (∀ e, q e ∈ Set.Icc 0 1) ∧
      (1+δ/2)*weightedCopies (bipartite t) (fun _ => p) ≤ weightedCopies (bipartite t) q ∧
      s = _}
  apply le_csInf
  · refine ⟨_, fun _ => (1:ℝ), (fun _ => by norm_num), ?_, rfl⟩
    rw [homogeneous_copies, homogeneous_copies, one_pow, mul_one]
    have h8' : (8:ℝ) ≤ n := by exact_mod_cast h8
    have h8p : 8*p^2 ≤ 1 := (mul_le_mul_of_nonneg_right h8' (sq_nonneg p)).trans_eq hnp
    have hf : (1+δ/2)*p^(2*t) ≤ 1 := calc
      _ ≤ δ*p^(2*t) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.1.le _)
      _ = (8*p^2)^t := by dsimp [δ]; rw [pow_mul p, mul_pow]
      _ ≤ 1^t := pow_le_pow_left₀ (by positivity) h8p _
      _ = 1 := one_pow _
    rw [mul_comm (↑(n.descFactorial (2+t)) : ℝ), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hf
  · rintro s ⟨q,hq,hfeasible,rfl⟩
    have hS : (b:ℝ) ≤ ∑ i, rowEnergy p q i := by
      by_contra! h
      have hSpr : (∑ i, rowEnergy p q i)^r ≤ n := by
        rw [← hnb]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _) h.le _
      have hw := weighted_upper (show 0 < r by omega) hq hnp
      have hu : weightedCopies (bipartite t) q ≤ (4:ℝ)^t * (2*(n:ℝ))^2 := by
        refine hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
        · exact add_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _) _)
        · linarith
      have hd := homogeneous_lower hp.1.le hn hnp
      have hl : (1+δ/2) * ((n:ℝ)^2/2) ≤ weightedCopies (bipartite t) q :=
        (mul_le_mul_of_nonneg_left hd (by positivity)).trans hfeasible
      have hh := mul_le_mul_of_nonneg_right hpower ((sq_nonneg (n:ℝ)))
      nlinarith only [hu, hl, hh, sq_pos_of_pos hnpos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by linarith))
      (by norm_num : (0:ℝ) ≤ 16)).trans (energy_cost hp hlog hq)

theorem blocks_at_power {r b : ℕ} (hr : 4 ≤ r) (hb : 32 ≤ b) (ht : 2*r ≤ b)
    (hd : 2 ≤ b^r) :
    -Real.log (upperTail (bipartite (2*r)) (b^r) (density (b^r)) ((8:ℝ)^(2*r))) ≤
      48*(b:ℝ)*Real.log b := by
  classical
  let n := b^r
  let L := b^(r-2)
  let K := 16*b
  let t := 2*r
  let p := density n
  let δ := (8:ℝ)^t
  have hp := density_mem n
  have hbr : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hbp : 0 < (b:ℝ) := by linarith
  have hlb : 0 < L := pow_pos (by omega) _
  have hnl : L*b^2 = n := by
    dsimp [L,n]
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have hcap : 2+K*L ≤ n := by
    rw [← hnl]
    change 2+(16*b)*L ≤ L*b^2
    have h : 2+16*b ≤ b^2 := by nlinarith [Nat.mul_le_mul_right b hb]
    have hh := Nat.mul_le_mul_right L h
    nlinarith
  let c : Fin 2 ↪ Fin n := Fin.castLEEmb hd
  let w : Fin K × Fin L ↪ Fin n :=
    ⟨fun i => Fin.castLE hcap (Fin.natAdd 2 (finProdFinEquiv i)),
      fun i j h => finProdFinEquiv.injective (Fin.ext (by
        have hh := congrArg Fin.val h
        change 2 + (finProdFinEquiv i).val = 2 + (finProdFinEquiv j).val at hh
        omega))⟩
  have hdis (a : Fin 2) (x : Fin K × Fin L) : c a ≠ w x := by
    intro h
    have hh := congrArg Fin.val h
    change a.val = 2 + (finProdFinEquiv x).val at hh
    omega
  have hLp : (L:ℝ)*p^2 = ((b:ℝ)^2)⁻¹ := by
    have he : (L:ℝ)*(b:ℝ)^2 = (n:ℝ) := by exact_mod_cast hnl
    rw [density_sq hd, ← he, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hlb.ne'), one_mul]
  have hL : (L:ℝ)*p^2 ≤ 1 := by
    rw [hLp]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hcount : (1+δ) * (n:ℝ)^(2+t) * p^(2*t) ≤ (K.descFactorial t:ℝ) := by
    have hpow : (n:ℝ)^2 = (b:ℝ)^t := by
      dsimp [n,t]
      rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
    rw [mul_assoc, density_denom hd, hpow]
    have h₁ : (1:ℝ)+δ ≤ (9:ℝ)^t := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by dsimp [t]; omega)
      have h := pow_add_lower (a := 1) (b := 8) (by norm_num) (by norm_num) m
      norm_num at h
      simpa [δ, hm] using h
    calc
      _ ≤ (9:ℝ)^t * (b:ℝ)^t := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = (9*(b:ℝ))^t := (mul_pow _ _ _).symm
      _ ≤ _ := by
        exact_mod_cast descFactorial_lower (n := K) (b := 9*b) (v := t)
          (by dsimp [K,t]; omega)
  have htail := tail_blocks ⟨hp.1.le,hp.2.le⟩ hL hcount c w hdis
  have he : (L:ℝ)*p^2/2 = (2*(b:ℝ)^2)⁻¹ := by
    rw [hLp, mul_inv]
    ring
  rw [he] at htail
  have hlt := Real.log_le_log (show 0 < ((2*(b:ℝ)^2)⁻¹)^K by positivity) htail
  rw [Real.log_pow, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hlt
  have hlog : Real.log 2 ≤ Real.log (b:ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (K:ℝ) by positivity)
  dsimp [K] at hlt hh
  push_cast at hlt hh
  change -Real.log (upperTail (bipartite t) n p δ) ≤ _
  linarith

theorem fails_at_power (r : ℕ) (hrlarge : 3072 < r) :
    ¬ ∀ᶠ n in atTop, (1/2 : ℝ) *
      variationalCost (bipartite (2*r)) n (density n) ((8:ℝ)^(2*r)/2) ≤
        -Real.log (upperTail (bipartite (2*r)) n (density n) ((8:ℝ)^(2*r))) := by
  intro hfinal
  let t := 2*r
  have hr : 4 ≤ r := by omega
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfinal
  have hlogevent : ∀ᶠ b : ℕ in atTop, 8 ≤ Real.log (b:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)
  obtain ⟨b, hbN, hb32, hbt, hbn, hblog⟩ :=
    (show ∀ᶠ b : ℕ in atTop, N ≤ b ∧ 32 ≤ b ∧ t ≤ b ∧ 2*(2+t)^2 ≤ b ∧ 8 ≤ Real.log (b:ℝ) from by
      filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (32:ℕ), eventually_ge_atTop t,
        eventually_ge_atTop (2*(2+t)^2), hlogevent] with b h1 h2 h3 h4 h5
      exact ⟨h1,h2,h3,h4,h5⟩).exists
  let n := b^r
  have hbn' : b ≤ n := Nat.le_pow (by omega : 0 < r)
  have hn : 2 ≤ n := by omega
  have h8 : 8 ≤ n := by omega
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog : -Real.log (density n) = (r:ℝ)/2 * Real.log (b:ℝ) := by
    rw [density, if_pos hn, Real.log_rpow (by exact_mod_cast (show 0 < n by omega))]
    dsimp [n]
    rw [Nat.cast_pow, Real.log_pow]
    ring
  have hlogp : 8 ≤ -Real.log (density n) := by
    rw [hlog]
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hcoef : 1 ≤ (r:ℝ)/2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) (show 0 ≤ Real.log (b:ℝ) by linarith)]
  have hs := variation_lower hr (show b^r = n by rfl)
    (hbn.trans hbn') h8 (density_mem n) (by
      rw [density_sq hn]
      exact mul_inv_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega))) hlogp
  have hu := blocks_at_power hr hb32 hbt hn
  have hl := hN n (hbN.trans hbn')
  rw [hlog] at hs
  have hs' : (r:ℝ)/64 * (b:ℝ)*Real.log (b:ℝ) ≤
      (1/2:ℝ)*variationalCost (bipartite t) n (density n) ((8:ℝ)^t/2) := by
    linarith only [hs]
  have hcontr := hs'.trans (hl.trans hu)
  have hlarge : (3072:ℝ) < r := by exact_mod_cast hrlarge
  have hh := mul_pos (show 0 < (r:ℝ)/64 - 48 by linarith)
    (mul_pos hbpos (show 0 < Real.log (b:ℝ) by linarith))
  nlinarith only [hcontr, hh]

end OMA.BipartiteTail

open OMA.BipartiteTail

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_05311.main) := by
  intro h
  let r : ℕ := 4096
  let t := 2*r
  have ht : 2 < t := by decide
  let δ : ℝ := 8^t
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdeg : 0 < (bipartite t).maxDegree := by
    rw [degree_max t (by omega)]
    omega
  have hfinal := h (2+t) (bipartite t) (strictly_balanced t (by omega)) hdeg
    (fractional_gt t (by omega)) (1/2) δ (by norm_num) hδ
    density density_mem (density_sparse ht) (density_expectation t)
  apply fails_at_power r (by decide)
  filter_upwards [hfinal] with n hn
  have he : (1:ℝ)-1/2 = 1/2 := by norm_num
  have hl := hn.1
  have heδ : δ * (1/2) = δ/2 := by simp only [div_eq_mul_inv, one_mul]
  rw [he, heδ] at hl
  exact hl
