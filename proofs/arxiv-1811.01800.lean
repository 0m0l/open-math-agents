import OMAStatements.S_arxiv_1811_01800

/- References:
Laurent Massoulié, Ludovic Stephan, and Don Towsley, Planting trees in graphs, and finding them back (2019), https://arxiv.org/abs/1811.01800
Nina Kamčev et al., Detecting planted trees in sparse random graphs (2025), https://doi.org/10.4171/owr/2025/42
Herman Chernoff, A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the Sum of Observations (1952), https://doi.org/10.1214/aoms/1177729330
-/

namespace OMA.PlantedTreeCounterexample

open Finset Filter OMA.S_arxiv_1811_01800
open scoped BigOperators Topology

-- A fixed-point crossing bounds the critical density from above.
private lemma poisson_lower (D : ℕ) (hD : 24 ≤ D) {x : ℝ} (hx : 3 * (D : ℝ) / 2 ≤ x) :
    (1 : ℝ) / 2 ≤ poissonTail D x := by
  have hD' : (24 : ℝ) ≤ D := by exact_mod_cast hD
  have hx0 : 0 ≤ x := by linarith
  have he : (4 : ℝ) / 3 ≤ Real.exp (1/3) := by
    linarith [Real.add_one_le_exp (1/3)]
  have hsum : (∑ j ∈ range D, x ^ j / (j.factorial : ℝ))
      ≤ Real.exp ((D : ℝ) / 3) * Real.exp (3*x/4) := by
    calc
      _ ≤ ∑ j ∈ range D, Real.exp ((D : ℝ) / 3) * ((3*x/4)^j / (j.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hpow : ((4 : ℝ)/3)^j ≤ Real.exp ((D : ℝ)/3) := by
          rw [show (D : ℝ)/3 = (D : ℝ)*(1/3) by ring, Real.exp_nat_mul]
          exact (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (mem_range.mp hj))).trans
            (pow_le_pow_left₀ (by norm_num) he _)
        calc
          x^j / (j.factorial : ℝ) = ((4 : ℝ)/3)^j * ((3*x/4)^j / (j.factorial : ℝ)) := by
            rw [← mul_div_assoc, ← mul_pow]
            congr 2
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) D) (by positivity)
  have hmass : Real.exp (-x) * (∑ j ∈ range D, x ^ j / (j.factorial : ℝ)) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-x) * (Real.exp ((D : ℝ) / 3) * Real.exp (3*x/4)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.exp (-x + ((D : ℝ) / 3 + 3*x/4)) := by rw [Real.exp_add, Real.exp_add (↑D / 3)]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg]
        simpa [one_div] using
          (one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) (by linarith [Real.add_one_le_exp 1]))
  unfold poissonTail
  linarith

private lemma density_le (D : ℕ) (hD : 24 ≤ D) :
    criticalDensity D ≤ 3 * (D : ℝ) := by
  unfold criticalDensity
  by_cases hs : ({c : ℝ | 0 < c ∧ ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail D (c * p)}).Nonempty
  · apply csSup_le hs
    intro c hc
    change 0 < c ∧ ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail D (c * p) at hc
    by_contra! h
    apply hc.2
    let f : ℝ → ℝ := fun p => poissonTail D (c*p) - p
    have hf : Continuous f := by
      unfold f poissonTail
      fun_prop
    have hleft : 0 ≤ f (1/2) := by
      dsimp [f]
      have hh := poisson_lower D hD (x := c * (1/2)) (by linarith)
      linarith
    have hright : f 1 ≤ 0 := by
      dsimp [f, poissonTail]
      have hh : 0 ≤ Real.exp (-(c * 1)) * (∑ j ∈ range D, (c * 1) ^ j / (j.factorial : ℝ)) := by
        have := hc.1
        positivity
      linarith
    obtain ⟨p, hp, hfp⟩ := intermediate_value_Icc' (show (1:ℝ)/2 ≤ 1 by norm_num)
      hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f (1/2)) from ⟨hright, hleft⟩)
    refine ⟨p, ⟨by linarith [hp.1], hp.2⟩, ?_⟩
    dsimp [f] at hfp
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    positivity

-- Independent edge weights, with optional forced edges.
private def productMass {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℝ) (G : Finset α) : ℝ :=
  ∏ e, if e ∈ G then a e else b e

private lemma sum_productMass {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℝ) :
    (∑ G : Finset α, productMass a b G) = ∏ e, (a e + b e) := by
  classical
  rw [Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro G _
  rw [productMass, Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff]

private noncomputable def mass {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (A G : Finset α) : ℝ :=
  productMass (fun e => if e ∈ A then 1 else p) (fun e => if e ∈ A then 0 else 1-p) G

private lemma mass_formula {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (A G : Finset α) :
    mass p A G = if A ⊆ G then p ^ (G \ A).card * (1-p) ^ (Fintype.card α - G.card) else 0 := by
  classical
  rw [mass, productMass, Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]
  split_ifs with h
  · rw [Finset.prod_ite]
    have hd : Disjoint (univ \ G) A := by
      rw [Finset.disjoint_left]
      intro e he heA
      exact (Finset.mem_sdiff.mp he).2 (h heA)
    rw [Finset.prod_congr rfl (fun e he => if_neg (Finset.disjoint_left.mp hd he))]
    simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset]
  · obtain ⟨e, heA, heG⟩ := Finset.not_subset.mp h
    have hz : (∏ x ∈ (Finset.univ \ G), if x ∈ A then (0 : ℝ) else 1-p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heG⟩) (if_pos heA)
    rw [hz, mul_zero]

private lemma mass_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A G : Finset α) : 0 ≤ mass p A G := by
  rw [mass_formula]
  split_ifs
  · positivity
  · rfl

private lemma mass_total {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (A : Finset α) : ∑ G : Finset α, mass p A G = 1 := by
  simp only [mass, sum_productMass]
  apply Finset.prod_eq_one
  intro e _
  split_ifs <;> ring

private lemma mass_null {n : ℕ} (p : ℝ) (G : Graph n) :
    mass p ∅ G = nullMass p G := by
  simp [mass_formula, nullMass]

private lemma mass_conditional {D h n : ℕ} (p : ℝ) (f : Planting D h n) (G : Graph n) :
    mass p (plantedEdges f) G = conditionalMass p f G := by
  rw [mass_formula, conditionalMass]

private lemma indicator_prod {α : Type*} [Fintype α] [DecidableEq α] (R G : Finset α) :
    (∏ e : α, if e ∈ R ∧ e ∉ G then (0 : ℝ) else 1) = if R ⊆ G then 1 else 0 := by
  split_ifs with h
  · apply Finset.prod_eq_one
    intro e _
    exact if_neg (fun he => he.2 (h he.1))
  · obtain ⟨e, heR, heG⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_pos ⟨heR, heG⟩)

private lemma pow_card_inter {α : Type*} [DecidableEq α] (G C : Finset α) (t : ℝ) :
    (∏ e ∈ G, if e ∈ C then t else (1 : ℝ)) = t ^ (G ∩ C).card := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter]
  simp

private lemma weighted_mass {α : Type*} [Fintype α] [DecidableEq α]
    (p t : ℝ) (A R C : Finset α) :
    (∑ G : Finset α, mass p A G * (if R ⊆ G then t ^ (G ∩ C).card else 0)) =
      ∏ e : α, ((if e ∈ A then 1 else p) * (if e ∈ C then t else 1) +
        if e ∈ A ∨ e ∈ R then 0 else 1-p) := by
  classical
  rw [← sum_productMass]
  apply Finset.sum_congr rfl
  intro G _
  have heq : (if R ⊆ G then t ^ (G ∩ C).card else 0) =
      (∏ e : α, if e ∈ R ∧ e ∉ G then (0 : ℝ) else 1) *
      (∏ e : α, if e ∈ G ∧ e ∈ C then t else (1 : ℝ)) := by
    rw [indicator_prod]
    have ht : (∏ e : α, if e ∈ G ∧ e ∈ C then t else (1 : ℝ)) =
        ∏ e ∈ G, if e ∈ C then t else (1 : ℝ) := by
      have hr := Finset.prod_ite (s := (Finset.univ : Finset α)) (p := fun e => e ∈ G)
        (f := fun e => if e ∈ C then t else (1 : ℝ)) (g := fun _ => (1 : ℝ))
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const_one, mul_one] at hr
      convert hr using 1
      exact Finset.prod_congr rfl (fun e _ => by by_cases he : e ∈ G <;> simp [he])
    rw [ht, pow_card_inter]
    split_ifs <;> simp
  rw [heq, ← mul_assoc, mass, productMass, productMass, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hG : e ∈ G <;> by_cases hA : e ∈ A <;> by_cases hR : e ∈ R <;>
    by_cases hC : e ∈ C <;> simp [hG, hA, hR, hC]

private lemma prod_extend {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    (∏ e ∈ S, f e) = ∏ e : α, if e ∈ S then f e else 1 := by
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma weighted_alt {α : Type*} [Fintype α] [DecidableEq α]
    (p t : ℝ) (A C : Finset α) :
    (∑ G : Finset α, mass p A G * t ^ (G ∩ C).card) =
      t ^ (A ∩ C).card * (1 + p * (t-1)) ^ (C \ A).card := by
  classical
  have h := weighted_mass p t A ∅ C
  simp only [Finset.empty_subset, if_true, Finset.notMem_empty, or_false] at h
  rw [h, ← Finset.prod_const, ← Finset.prod_const, prod_extend (A ∩ C), prod_extend (C \ A),
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hA : e ∈ A <;> by_cases hC : e ∈ C <;> simp [hA,hC] <;> ring

private lemma weighted_null {α : Type*} [Fintype α] [DecidableEq α]
    (p t : ℝ) (R C : Finset α) (hd : Disjoint R C) :
    (∑ G : Finset α, mass p ∅ G * (if R ⊆ G then t ^ (G ∩ C).card else 0)) =
      p ^ R.card * (1 + p * (t-1)) ^ C.card := by
  classical
  rw [weighted_mass, ← Finset.prod_const, ← Finset.prod_const, prod_extend R, prod_extend C,
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hR : e ∈ R
  · simp [hR, Finset.disjoint_left.mp hd hR]
  · by_cases hC : e ∈ C <;> simp [hR,hC] <;> ring

-- Count the internal edges and the outgoing edges of the top levels.
private def pairEdge {n : ℕ} (a b : Fin n) (h : a ≠ b) : Edge n :=
  if hab : a < b then ⟨(a,b),hab⟩ else ⟨(b,a), lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h)⟩

private lemma pairEdge_endpoints {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    ((pairEdge a b h).val.1 = a ∧ (pairEdge a b h).val.2 = b) ∨
    ((pairEdge a b h).val.1 = b ∧ (pairEdge a b h).val.2 = a) := by
  unfold pairEdge
  split <;> simp

private lemma pairEdge_eq {n : ℕ} {a b x y : Fin n} (h : a ≠ b) (k : x ≠ y)
    (he : pairEdge a b h = pairEdge x y k) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have h1 := pairEdge_endpoints h
  have h2 := pairEdge_endpoints k
  rw [he] at h1
  rcases h1 with ⟨h1,h1'⟩ | ⟨h1,h1'⟩ <;> rcases h2 with ⟨h2,h2'⟩ | ⟨h2,h2'⟩
  · exact Or.inl ⟨h1.symm.trans h2, h1'.symm.trans h2'⟩
  · exact Or.inr ⟨h1.symm.trans h2, h1'.symm.trans h2'⟩
  · exact Or.inr ⟨h1'.symm.trans h2', h1.symm.trans h2⟩
  · exact Or.inl ⟨h1'.symm.trans h2', h1.symm.trans h2⟩

private lemma eq_pairEdge {n : ℕ} {a b : Fin n} (h : a ≠ b) (e : Edge n)
    (he : (a = e.val.1 ∧ b = e.val.2) ∨ (a = e.val.2 ∧ b = e.val.1)) :
    pairEdge a b h = e := by
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [pairEdge, ha, hb, e.property]
  · have hh : ¬ e.val.2 < e.val.1 := not_lt_of_gt e.property
    simp [pairEdge, ha, hb, hh]

private def child {k : ℕ} (j : Fin (k-1)) : Fin k :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

private def parent {k : ℕ} (D : ℕ) (j : Fin (k-1)) : Fin k :=
  ⟨j.val / D, lt_of_le_of_lt (Nat.div_le_self ..) (by have := j.isLt; omega)⟩

private lemma parent_lt {k D : ℕ} (j : Fin (k-1)) : parent D j < child j :=
  Nat.lt_succ_of_le (Nat.div_le_self ..)

private def branch {k n : ℕ} (D : ℕ) (f : Fin k ↪ Fin n) : Fin (k-1) ↪ Edge n :=
  ⟨fun j => pairEdge (f (parent D j)) (f (child j))
      (fun h => (ne_of_lt (parent_lt j)) (f.injective h)), by
    intro j l h
    rcases pairEdge_eq _ _ h with ⟨_,hc⟩ | ⟨hp,hc⟩
    · have he := congrArg Fin.val (f.injective hc)
      exact Fin.ext (by simp [child] at he; exact he)
    · have h1 := (f.injective hp)
      have h2 := (f.injective hc)
      have hj := parent_lt (D := D) j
      have hl := parent_lt (D := D) l
      rw [h1, h2] at hj
      exact False.elim ((not_lt_of_gt hl) hj)⟩

private def branchSet {k n : ℕ} (D : ℕ) (f : Fin k ↪ Fin n) : Graph n :=
  Finset.univ.map (branch D f)

private lemma card_branchSet {k n : ℕ} (D : ℕ) (f : Fin k ↪ Fin n) :
    (branchSet D f).card = k-1 := by simp [branchSet]

private lemma branchSet_eq {D h n : ℕ} (f : Planting D h n) :
    branchSet D f = plantedEdges f := by
  classical
  ext e
  simp only [branchSet, Finset.mem_map, Finset.mem_univ, true_and, plantedEdges,
    Finset.mem_filter]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨parent D j, child j, ⟨by simp [child], by simp [parent, child]⟩, ?_⟩
    rcases pairEdge_endpoints (fun h => (ne_of_lt (parent_lt (D := D) j)) (f.injective h)) with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.symm, h.1.symm⟩
  · rintro ⟨i, j, ⟨hj, hi⟩, he⟩
    let l : Fin (treeSize D h - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hc : child l = j := Fin.ext (by dsimp [l, child]; omega)
    have hp : parent D l = i := Fin.ext (by simpa [parent,l] using hi.symm)
    refine ⟨l, eq_pairEdge (fun ht => (ne_of_lt (parent_lt (D := D) l)) (f.injective ht)) e ?_⟩
    simpa only [hc, hp] using he

private def cut {n : ℕ} (S : Finset (Fin n)) : Graph n :=
  Finset.univ.filter fun e =>
    (e.val.1 ∈ S ∧ e.val.2 ∉ S) ∨ (e.val.2 ∈ S ∧ e.val.1 ∉ S)

private lemma pairEdge_cut {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (h : a ≠ b) :
    pairEdge a b h ∈ cut S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  rcases pairEdge_endpoints h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [cut, ha, hb, or_comm]

private lemma card_cut {n : ℕ} (S : Finset (Fin n)) :
    (cut S).card = S.card * (n-S.card) := by
  classical
  have h : (S ×ˢ Sᶜ).card = (cut S).card := by
    have hd : ∀ a ∈ S ×ˢ Sᶜ, (a : Fin n × Fin n).1 ≠ a.2 := by
      intro a ha he
      simp only [Finset.mem_product, Finset.mem_compl] at ha
      exact ha.2 (he ▸ ha.1)
    refine Finset.card_bij (fun a ha => pairEdge a.1 a.2 (hd a ha)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_product, Finset.mem_compl] at ha
      exact (pairEdge_cut S _).2 (Or.inl ha)
    · intro a ha b hb hab
      have has := Finset.mem_product.mp ha
      have hbs := Finset.mem_product.mp hb
      rcases pairEdge_eq _ _ hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Prod.ext h1 h2
      · exact False.elim ((Finset.mem_compl.mp hbs.2) (h1 ▸ has.1))
    · intro e he
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with he | he
      · exact ⟨e.val, Finset.mem_product.mpr ⟨he.1, Finset.mem_compl.mpr he.2⟩,
          eq_pairEdge _ e (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨(e.val.2,e.val.1), Finset.mem_product.mpr ⟨he.1, Finset.mem_compl.mpr he.2⟩,
          eq_pairEdge _ e (Or.inr ⟨rfl,rfl⟩)⟩
  rw [← h, Finset.card_product, Finset.card_compl, Fintype.card_fin]

private def imageVerts {k n : ℕ} (f : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map f

private lemma card_verts {k n : ℕ} (f : Fin k ↪ Fin n) : (imageVerts f).card = k := by
  simp [imageVerts]

private lemma disjoint_branch_cut {k n : ℕ} (D : ℕ) (f : Fin k ↪ Fin n) :
    Disjoint (branchSet D f) (cut (imageVerts f)) := by
  rw [Finset.disjoint_left]
  intro e he hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
  have h1 : f (parent D j) ∈ imageVerts f := by simp [imageVerts]
  have h2 : f (child j) ∈ imageVerts f := by simp [imageVerts]
  have hh := (pairEdge_cut (imageVerts f) (fun ht => (ne_of_lt (parent_lt (D := D) j)) (f.injective ht))).1 hc
  simp [h1,h2] at hh

private lemma treeSize_succ (D h : ℕ) : treeSize D (h+1) = D * treeSize D h + 1 := by
  unfold treeSize
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

private lemma treeSize_pos (D h : ℕ) : 0 < treeSize D h := by
  cases h with
  | zero => simp [treeSize]
  | succ h => rw [treeSize_succ]; omega

private def topTree {n D h : ℕ} (f : Planting D (h+1) n) (hD : 0 < D) : Planting D h n :=
  (Fin.castLEEmb (by rw [treeSize_succ]; exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hD))).trans f

private lemma mem_verts_top {n D h : ℕ} (f : Planting D (h+1) n) (hD : 0 < D)
    (j : Fin (treeSize D (h+1))) :
    f j ∈ imageVerts (topTree f hD) ↔ j.val < treeSize D h := by
  simp only [imageVerts, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    have he := congrArg Fin.val (f.injective ha)
    change a.val = j.val at he
    rw [← he]
    exact a.isLt
  · intro hj
    exact ⟨⟨j.val,hj⟩, rfl⟩

private lemma top_branch {n D h : ℕ} (f : Planting D (h+1) n) (hD : 0 < D)
    (j : Fin (treeSize D (h+1) - 1)) (hj : j.val + 1 < treeSize D h) :
    branch D f j ∈ branchSet D (topTree f hD) := by
  let l : Fin (treeSize D h - 1) := ⟨j.val, by omega⟩
  refine Finset.mem_map.mpr ⟨l, Finset.mem_univ _, ?_⟩
  rfl

private lemma top_branch_subset {n D h : ℕ} (f : Planting D (h+1) n) (hD : 0 < D) :
    branchSet D (topTree f hD) ⊆ branchSet D f := by
  intro e he
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
  have hle : treeSize D h ≤ treeSize D (h+1) := by
    rw [treeSize_succ]
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hD)
  exact Finset.mem_map.mpr ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, rfl⟩

private lemma outer_branch_subset {n D h : ℕ} (f : Planting D (h+1) n) (hD : 0 < D) :
    branchSet D f \ branchSet D (topTree f hD) ⊆
      branchSet D f ∩ cut (imageVerts (topTree f hD)) := by
  intro e he
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_inter.mpr ⟨ha, ?_⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
  have hp : (parent D j).val < treeSize D h := by
    apply (Nat.div_lt_iff_lt_mul hD).2
    have hj := j.isLt
    have he : treeSize D (h+1) - 1 = treeSize D h * D := by
      rw [treeSize_succ, Nat.add_sub_cancel, Nat.mul_comm]
    exact hj.trans_le (Nat.le_of_eq he)
  have hc : ¬ (child j).val < treeSize D h :=
    fun hc => hb (top_branch f hD j hc)
  exact (pairEdge_cut _ (fun ht => (ne_of_lt (parent_lt (D := D) j)) (f.injective ht))).2
    (Or.inl ⟨(mem_verts_top f hD _).2 hp, fun hh => hc ((mem_verts_top f hD _).1 hh)⟩)

-- Exponential moment estimates for the two graph laws.
private abbrev arity : ℕ := 4096
private abbrev rate : ℝ := 16384
private abbrev cutThreshold : ℕ := 18432

private lemma upper_tail {α : Type*} [Fintype α] [DecidableEq α]
    (R C : Finset α) (hd : Disjoint R C) {m n : ℕ}
    (hC : C.card ≤ m*n) (hn : 0 < n) (hp' : rate / (n : ℝ) ≤ 1) :
    let p := rate / (n : ℝ)
    (∑ G : Finset α, if R ⊆ G ∧ cutThreshold*m ≤ (G ∩ C).card then mass p ∅ G else 0) ≤
      p ^ R.card * Real.exp (-(m : ℝ) * 16) := by
  classical
  dsimp only
  let p : ℝ := rate / (n : ℝ)
  let t : ℝ := Real.exp (1/16)
  change (∑ G : Finset α, if R ⊆ G ∧ cutThreshold*m ≤ (G ∩ C).card then mass p ∅ G else 0) ≤ _
  have hp : 0 ≤ p := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : t ≤ 16/15 := by
    dsimp [t]
    convert Real.exp_bound_div_one_sub_of_interval (x := (1:ℝ)/16) (by norm_num) (by norm_num) using 1 <;> norm_num
  have ht1 : 1 ≤ t := by
    dsimp [t]
    exact Real.one_le_exp (by norm_num)
  have hest : 1 + p*(t-1) ≤ Real.exp (p/15) := by
    have hh := mul_le_mul_of_nonneg_left (show t-1 ≤ 1/15 by linarith) hp
    linarith [Real.add_one_le_exp (p/15)]
  let u : ℝ := Real.exp (-(cutThreshold * m : ℕ) / 16)
  have hsum :
      (∑ G : Finset α, if R ⊆ G ∧ cutThreshold*m ≤ (G ∩ C).card then mass p ∅ G else 0) ≤
        u * (∑ G : Finset α, mass p ∅ G * (if R ⊆ G then t ^ (G ∩ C).card else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro G _
    by_cases hR : R ⊆ G
    · by_cases hh : cutThreshold*m ≤ (G ∩ C).card
      · simp only [hR, hh, and_self, if_true]
        have hm : (1 : ℝ) ≤ u * t ^ (G ∩ C).card := by
          dsimp [u,t]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.one_le_exp
          have hhc : ((cutThreshold * m : ℕ) : ℝ) ≤ ((G ∩ C).card : ℝ) := by exact_mod_cast hh
          linarith
        calc
          mass p ∅ G ≤ mass p ∅ G * (u * t ^ (G ∩ C).card) := le_mul_of_one_le_right (mass_nonneg hp hp' _ _) hm
          _ = _ := by ring
      · simp only [hR, hh, and_false, if_false, if_true]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mass_nonneg hp hp' _ _) (pow_nonneg (Real.exp_pos _).le _))
    · simp [hR]
  rw [weighted_null p t R C hd] at hsum
  refine hsum.trans ?_
  have hpower : (1 + p*(t-1)) ^ C.card ≤ Real.exp ((C.card : ℝ) * (p/15)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hest _
  have hcross : (C.card : ℝ) * (p/15) ≤ (m : ℝ) * (rate/15) := by
    have hh : (C.card : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hC
    calc
      _ ≤ ((m : ℝ) * (n : ℝ)) * (p/15) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by dsimp [p]; field_simp
  calc
    u * (p ^ R.card * (1 + p*(t-1)) ^ C.card)
        ≤ u * (p ^ R.card * Real.exp ((C.card : ℝ) * (p/15))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower (pow_nonneg hp _)) (Real.exp_pos _).le
    _ = p ^ R.card * Real.exp (-(cutThreshold * m : ℕ) / 16 + (C.card : ℝ) * (p/15)) := by
      dsimp [u]
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
      apply Real.exp_le_exp.mpr
      push_cast
      change -(18432 * (m : ℝ)) / 16 + (C.card : ℝ) * (p/15) ≤ -(m : ℝ) * 16
      change (C.card : ℝ) * (p/15) ≤ (m : ℝ) * (16384/15) at hcross
      linarith [show (0:ℝ) ≤ m by positivity]

private lemma lower_tail {α : Type*} [Fintype α] [DecidableEq α]
    (A C : Finset α) (P : Finset α → Prop) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {m : ℕ}
    (hm : 1 ≤ m)
    (hA : (arity-1)*m ≤ (A ∩ C).card)
    (hC : (15/4 : ℝ) * (arity : ℝ) * (m : ℝ) ≤ p * ((C \ A).card : ℝ))
    (hP : ∀ G, P G → (G ∩ C).card ≤ cutThreshold*m) :
    letI : DecidablePred P := fun G => Classical.propDecidable (P G)
    (∑ G : Finset α, if P G then mass p A G else 0) ≤ 1/4 := by
  classical
  let t : ℝ := Real.exp (-(1/16))
  let u : ℝ := Real.exp ((cutThreshold * m : ℕ) / 16)
  have ht : t ≤ 16/17 := by
    dsimp [t]
    rw [Real.exp_neg]
    simpa [one_div] using
      (one_div_le_one_div_of_le (show (0:ℝ) < 17/16 by norm_num)
        (show (17:ℝ)/16 ≤ Real.exp (1/16) by linarith [Real.add_one_le_exp (1/16)]))
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have hbase : 0 ≤ 1 + p*(t-1) := by nlinarith
  have hest : 1 + p*(t-1) ≤ Real.exp (-p/17) := by
    have hh := mul_le_mul_of_nonneg_left (show t-1 ≤ -(1/17) by linarith) hp
    linarith [Real.add_one_le_exp (-p/17)]
  have hsum :
      (∑ G : Finset α, if P G then mass p A G else 0) ≤
        u * (∑ G : Finset α, mass p A G * t ^ (G ∩ C).card) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro G _
    by_cases hg : P G
    · rw [if_pos hg]
      have hpow : (1 : ℝ) ≤ u * t ^ (G ∩ C).card := by
        dsimp [u,t]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.one_le_exp
        have hh : ((G ∩ C).card : ℝ) ≤ ((cutThreshold * m : ℕ) : ℝ) := by exact_mod_cast hP G hg
        linarith
      calc
        _ ≤ mass p A G * (u * t ^ (G ∩ C).card) := le_mul_of_one_le_right (mass_nonneg hp hp' _ _) hpow
        _ = _ := by ring
    · rw [if_neg hg]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mass_nonneg hp hp' _ _) (pow_nonneg ht0 _))
  rw [weighted_alt p t A C] at hsum
  refine hsum.trans ?_
  have hpower : (1 + p*(t-1)) ^ (C \ A).card ≤ Real.exp (((C \ A).card : ℝ) * (-p/17)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hbase hest _
  calc
    u * (t ^ (A ∩ C).card * (1 + p*(t-1)) ^ (C \ A).card)
        ≤ u * (t ^ (A ∩ C).card * Real.exp (((C \ A).card : ℝ) * (-p/17))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower (pow_nonneg ht0 _)) (Real.exp_pos _).le
    _ = Real.exp ((cutThreshold * m : ℕ) / 16 + ((A ∩ C).card : ℝ) * (-(1/16)) +
        ((C \ A).card : ℝ) * (-p/17)) := by
      dsimp [u,t]
      rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (-2) := by
      apply Real.exp_le_exp.mpr
      have hAc : (4095 : ℝ) * (m : ℝ) ≤ ((A ∩ C).card : ℝ) := by exact_mod_cast hA
      change (15/4 : ℝ) * 4096 * (m : ℝ) ≤ p * ((C \ A).card : ℝ) at hC
      have hmc : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      change (18432 * (m : ℝ)) / 16 + ((A ∩ C).card : ℝ) * (-(1/16)) +
        ((C \ A).card : ℝ) * (-p/17) ≤ -2
      linarith
    _ ≤ 1/4 := by
      rw [Real.exp_neg]
      simpa [one_div] using
        (one_div_le_one_div_of_le (show (0:ℝ) < 4 by norm_num)
          (show (4:ℝ) ≤ Real.exp 2 by
            have h := Real.add_one_le_exp 1
            rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
            nlinarith))

-- The test looks for an embedded top tree with sufficiently many outgoing edges.
private def qualifies {h n : ℕ} (f : Planting arity h n) (G : Graph n) : Prop :=
  branchSet arity f ⊆ G ∧ cutThreshold * treeSize arity h ≤ (G ∩ cut (imageVerts f)).card

private instance {h n : ℕ} (f : Planting arity h n) (G : Graph n) : Decidable (qualifies f G) := by
  unfold qualifies
  infer_instance

private def observes (h : ℕ) {n : ℕ} (G : Graph n) : Prop :=
  ∃ f : Planting arity h n, qualifies f G

private lemma exp_rate_bound : rate * Real.exp (-16) ≤ 1/2 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp : (2:ℝ)^16 ≤ Real.exp 16 := by
    rw [show (16:ℝ) = (16:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  norm_num at hp
  change (16384:ℝ) ≤ 1/2 * Real.exp 16
  linarith

private lemma null_test {h n : ℕ} (hn : 0 < n) (hp' : rate / (n : ℝ) ≤ 1) :
    letI : DecidablePred (observes h (n := n)) := fun G => Classical.propDecidable (observes h G)
    (∑ G : Graph n, if observes h G then nullMass (rate / (n : ℝ)) G else 0) ≤
      (n : ℝ) * (1/2) ^ treeSize arity h := by
  classical
  let m := treeSize arity h
  let p : ℝ := rate / (n : ℝ)
  have hm : 0 < m := treeSize_pos arity h
  have hp : 0 ≤ p := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG (G : Graph n) :
      (if observes h G then mass p ∅ G else 0) ≤
        ∑ f : Planting arity h n, if qualifies f G then mass p ∅ G else 0 := by
    by_cases hh : observes h G
    · rw [if_pos hh]
      obtain ⟨f,hf⟩ := hh
      exact (by
        have hs := Finset.single_le_sum (s := (univ : Finset (Planting arity h n)))
          (f := fun a => if qualifies a G then mass p ∅ G else 0)
          (fun a _ => by split_ifs; exact mass_nonneg hp hp' _ _; exact le_rfl)
          (Finset.mem_univ f)
        simpa only [hf, if_true] using hs)
    · rw [if_neg hh]
      apply Finset.sum_nonneg
      intro f _
      split_ifs <;> first | exact mass_nonneg hp hp' _ _ | exact le_rfl
  have hF (f : Planting arity h n) :
      (∑ G : Graph n, if qualifies f G then mass p ∅ G else 0) ≤
        p^(m-1) * Real.exp (-(m:ℝ)*16) := by
    have hc : (cut (imageVerts f)).card ≤ m*n := by
      rw [card_cut, card_verts]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simpa only [qualifies, card_branchSet] using
      upper_tail (branchSet arity f) (cut (imageVerts f)) (disjoint_branch_cut arity f) hc hn hp'
  have hCard : (Fintype.card (Planting arity h n) : ℝ) ≤ (n : ℝ)^m := by
    have h := Fintype.card_le_of_injective (fun f : Planting arity h n => (f : Fin m → Fin n))
      (fun f g he => Function.Embedding.ext (fun i => congrFun he i))
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  change (∑ G : Graph n, if observes h G then nullMass p G else 0) ≤ _
  simp only [← mass_null]
  calc
    _ ≤ ∑ G : Graph n, ∑ f : Planting arity h n, if qualifies f G then mass p ∅ G else 0 :=
      Finset.sum_le_sum (fun G _ => hG G)
    _ = ∑ f : Planting arity h n, ∑ G : Graph n, if qualifies f G then mass p ∅ G else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _f : Planting arity h n, p^(m-1) * Real.exp (-(m:ℝ)*16) :=
      Finset.sum_le_sum (fun f _ => hF f)
    _ = (Fintype.card (Planting arity h n) : ℝ) * (p^(m-1) * Real.exp (-(m:ℝ)*16)) := by
      simp [nsmul_eq_mul]
    _ ≤ (n : ℝ)^m * (p^(m-1) * Real.exp (-(m:ℝ)*16)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = n * (rate^(m-1) * Real.exp (-16)^m) := by
      rw [show -(m:ℝ)*16 = (m:ℝ)*(-16) by ring, Real.exp_nat_mul]
      rw [show (n:ℝ)^m = (n:ℝ)^(m-1)*n by nth_rw 1 [show m = m-1+1 by omega]; rw [pow_succ]]
      dsimp [p]
      rw [div_pow]
      have hn0 : (n:ℝ)^(m-1) ≠ 0 := pow_ne_zero _ hn'.ne'
      field_simp
    _ ≤ n * ((rate * Real.exp (-16))^m) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) exp_rate_bound m) (by positivity)

private lemma alternative_test_one {h n : ℕ} (hn : 16*(treeSize arity h + arity) ≤ n)
    (hp' : rate / (n : ℝ) ≤ 1) (f : Planting arity (h+1) n) :
    letI : DecidablePred (observes h (n := n)) := fun G => Classical.propDecidable (observes h G)
    3/4 ≤ ∑ G : Graph n, if observes h G then conditionalMass (rate / (n : ℝ)) f G else 0 := by
  classical
  let m := treeSize arity h
  let p : ℝ := rate / (n : ℝ)
  let A := branchSet arity f
  have hD : 0 < arity := by decide
  let ftop := topTree f hD
  let C := cut (imageVerts ftop)
  have hp : 0 ≤ p := by positivity
  have hm : 0 < m := treeSize_pos arity h
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnR : (16:ℝ)*((m:ℝ)+(arity:ℝ)) ≤ n := by exact_mod_cast hn
  have hmn : m ≤ n := by omega
  have hAc : A.card = arity*m := by
    dsimp [A,m]
    rw [card_branchSet, treeSize_succ, Nat.add_sub_cancel]
  have hC : C.card = m*(n-m) := by rw [card_cut, card_verts]
  have hforced : (arity-1)*m ≤ (A ∩ C).card := by
    have hh := Finset.card_le_card (outer_branch_subset f hD)
    rw [Finset.card_sdiff_of_subset (top_branch_subset f hD), card_branchSet arity ftop] at hh
    change A.card - (m-1) ≤ (A ∩ C).card at hh
    rw [hAc] at hh
    rw [Nat.sub_mul, one_mul]
    have hle : arity*m - m ≤ arity*m - (m-1) := Nat.sub_le_sub_left (Nat.sub_le ..) _
    exact hle.trans hh
  have hunforced : (15/4 : ℝ) * (arity : ℝ) * (m : ℝ) ≤ p * ((C \ A).card : ℝ) := by
    have hcard := Finset.card_inter_add_card_sdiff C A
    have hsub : (C ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have hcard' : ((C ∩ A).card : ℝ) + ((C \ A).card : ℝ) = (m : ℝ)*((n:ℝ)-m) := by
      rw [hC] at hcard
      exact_mod_cast (show (↑(C ∩ A).card : ℝ) + ↑(C \ A).card =
        (m : ℝ)*((n:ℝ)-m) by rw [← Nat.cast_add, hcard, Nat.cast_mul, Nat.cast_sub hmn])
    have hs' : ((C ∩ A).card : ℝ) ≤ (arity : ℝ) * (m : ℝ) := by rw [hAc] at hsub; exact_mod_cast hsub
    have hb : (m:ℝ)*((n:ℝ)-m-arity) ≤ ((C \ A).card : ℝ) := by linarith
    have hratio : (15/16 : ℝ) * (n : ℝ) ≤ (n:ℝ)-m-arity := by
      change (15/16 : ℝ) * n ≤ (n:ℝ)-m-4096
      change (16:ℝ)*((m:ℝ)+4096) ≤ n at hnR
      linarith only [hnR]
    calc
      _ = (m:ℝ)*((15/16 : ℝ) * (n : ℝ))*p := by
        dsimp [p, rate, arity]
        field_simp
        <;> ring
      _ ≤ (m:ℝ)*((n:ℝ)-m-arity)*p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hp
      _ ≤ _ := by rw [mul_comm p]; exact mul_le_mul_of_nonneg_right hb hp
  have hbad : (∑ G : Graph n, if ¬ observes h G then mass p A G else 0) ≤ 1/4 := by
    refine le_trans (Finset.sum_le_sum ?_) (lower_tail A C
      (fun G => (G ∩ C).card ≤ cutThreshold*m) hp hp' hm hforced hunforced (fun _ hx => hx))
    intro G _
    by_cases ho : observes h G
    · simp only [ho, not_true_eq_false, if_false]
      split_ifs <;> first | exact mass_nonneg hp hp' _ _ | exact le_rfl
    · simp only [ho, not_false_eq_true, if_true]
      by_cases ha : A ⊆ G
      · have ht : (G ∩ C).card ≤ cutThreshold*m := by
          by_contra! hc
          have hR := (top_branch_subset f hD).trans ha
          exact ho ⟨ftop, hR, Nat.le_of_lt hc⟩
        rw [if_pos ht]
      · have hz : mass p A G = 0 := by rw [mass_formula, if_neg ha]
        rw [hz]
        split_ifs <;> exact le_rfl
  have hsplit : (∑ G : Graph n, if observes h G then mass p A G else 0) +
      (∑ G : Graph n, if ¬ observes h G then mass p A G else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← mass_total p A]
    apply Finset.sum_congr rfl
    intro G _
    by_cases ho : observes h G <;> simp [ho]
  have he (G : Graph n) : conditionalMass p f G = mass p A G := by
    rw [← mass_conditional, ← branchSet_eq]
  change 3/4 ≤ ∑ G : Graph n, if observes h G then conditionalMass p f G else 0
  calc
    3/4 ≤ ∑ G : Graph n, if observes h G then mass p A G else 0 := by linarith only [hsplit, hbad]
    _ = _ := Finset.sum_congr rfl (fun G _ => by rw [he G])

private lemma alternative_test {h n : ℕ} (hn : 16*(treeSize arity h + arity) ≤ n)
    (hnK : treeSize arity (h+1) ≤ n) (hp' : rate / (n : ℝ) ≤ 1) :
    letI : DecidablePred (observes h (n := n)) := fun G => Classical.propDecidable (observes h G)
    3/4 ≤ ∑ G : Graph n, if observes h G then alternativeMass arity (h+1) (rate / (n : ℝ)) G else 0 := by
  classical
  let p : ℝ := rate / (n : ℝ)
  let F := Planting arity (h+1) n
  have hcard : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hnK⟩
  change 3/4 ≤ ∑ G : Graph n, if observes h G then alternativeMass arity (h+1) p G else 0
  calc
    3/4 ≤ (∑ f : F, ∑ G : Graph n, if observes h G then conditionalMass p f G else 0) /
        (Fintype.card F : ℝ) := by
      apply (le_div_iff₀ hcard).2
      calc
        _ = ∑ _f : F, (3/4:ℝ) := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun f _ => alternative_test_one hn hp' f)
    _ = (∑ G : Graph n, ∑ f : F, if observes h G then conditionalMass p f G else 0) /
        (Fintype.card F : ℝ) := by rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro G _
      by_cases ho : observes h G <;> simp [ho, alternativeMass, F]

private lemma distance_bound {h n : ℕ} (hn : 0 < n)
    (hlarge : 16*(treeSize arity h + arity) ≤ n) (hnK : treeSize arity (h+1) ≤ n)
    (hp' : rate / (n : ℝ) ≤ 1) (hq : (n : ℝ)*(1/2)^treeSize arity h ≤ 1/4) :
    (1:ℝ)/4 ≤ detectionDistance arity (h+1) n rate := by
  classical
  let p : ℝ := rate / (n : ℝ)
  have hl := alternative_test hlarge hnK hp'
  have hu := (null_test hn hp').trans hq
  have hd :
      (∑ G : Graph n, if observes h G then alternativeMass arity (h+1) p G else 0) -
        (∑ G : Graph n, if observes h G then nullMass p G else 0) ≤
      ∑ G : Graph n, |alternativeMass arity (h+1) p G - nullMass p G| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro G _
    by_cases ho : observes h G
    · simpa only [ho, if_true] using le_abs_self (alternativeMass arity (h+1) p G - nullMass p G)
    · simpa only [ho, if_false, sub_self] using abs_nonneg (alternativeMass arity (h+1) p G - nullMass p G)
  unfold detectionDistance
  change (1:ℝ)/4 ≤ (∑ G : Graph n, |alternativeMass arity (h+1) p G - nullMass p G|) / 2
  linarith

-- Use fourth powers of the planted sizes to obtain a cofinal subsequence.
private def sampleSize (h : ℕ) : ℕ := treeSize arity (h+1)^4

private lemma treeSize_arity_strict : StrictMono (treeSize arity) := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [treeSize_succ]
  have h := Nat.le_mul_of_pos_left (treeSize arity h) (show 0 < arity by decide)
  omega

private lemma sample_strict : StrictMono sampleSize := by
  intro a b hab
  unfold sampleSize
  exact pow_lt_pow_left₀ (treeSize_arity_strict (Nat.add_lt_add_right hab 1)) (by positivity) (by decide)

private noncomputable def depth (n : ℕ) : ℕ := by
  classical
  exact if ∃ h, sampleSize h = n then Function.invFun sampleSize n + 1 else 0

private lemma depth_sample (h : ℕ) : depth (sampleSize h) = h+1 := by
  unfold depth
  rw [if_pos ⟨h, rfl⟩, Function.leftInverse_invFun sample_strict.injective h]

private lemma depth_size_bound {n : ℕ} (hn : 1 ≤ n) : treeSize arity (depth n)^4 ≤ n := by
  classical
  by_cases h : ∃ k, sampleSize k = n
  · exact le_of_eq (by unfold depth; rw [if_pos h]; exact Function.invFun_eq h)
  · unfold depth
    simpa [h, treeSize] using hn

private lemma depth_fits : ∀ᶠ n in atTop, treeSize arity (depth n) ≤ n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (show treeSize arity (depth n) ≤ treeSize arity (depth n)^4 by
    simpa using Nat.pow_le_pow_right (treeSize_pos arity (depth n)) (show 1 ≤ 4 by decide)).trans
      (depth_size_bound hn)

private lemma depth_small :
    Tendsto (fun n : ℕ => (treeSize arity (depth n) : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hs)
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk : (treeSize arity (depth n) : ℝ)^4 ≤ (n : ℝ) := by exact_mod_cast depth_size_bound hn
    have hk₂ : (treeSize arity (depth n) : ℝ)^2 ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by simpa only [← pow_mul] using hk)
    have hk₁ : (treeSize arity (depth n) : ℝ) ≤ Real.sqrt (Real.sqrt n) :=
      Real.le_sqrt_of_sq_le hk₂
    change (treeSize arity (depth n) : ℝ) / Real.sqrt n ≤ (Real.sqrt (Real.sqrt n))⁻¹
    have hp : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hnR)
    calc
      _ ≤ Real.sqrt (Real.sqrt n) / Real.sqrt n :=
        div_le_div_of_nonneg_right hk₁ (Real.sqrt_nonneg _)
      _ = _ := by
        let x := Real.sqrt (Real.sqrt (n:ℝ))
        have hx : x^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
        calc
          x / Real.sqrt n = x / x^2 := congrArg (fun t : ℝ => x/t) hx.symm
          _ = x⁻¹ := by field_simp

private lemma sample_null_small :
    ∀ᶠ h in atTop, (sampleSize h : ℝ) * (1/2)^treeSize arity h ≤ 1/4 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4
    (r := (1:ℝ)/2) (by norm_num)).comp treeSize_arity_strict.tendsto_atTop
  have hh := tendsto_const_nhds.mul ht (a := (4097:ℝ)^4)
  have hh' : Tendsto (fun h : ℕ => (4097:ℝ)^4 *
      ((treeSize arity h : ℝ)^4 * (1/2)^treeSize arity h)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using hh
  filter_upwards [hh'.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with h he
  refine le_trans ?_ (le_of_lt he)
  have hm : (1:ℝ) ≤ (treeSize arity h : ℝ) := by exact_mod_cast treeSize_pos arity h
  have hk : (treeSize arity (h+1) : ℝ) ≤ (4097:ℝ) * (treeSize arity h : ℝ) := by
    rw [treeSize_succ]
    push_cast
    change (4096:ℝ) * (treeSize arity h : ℝ) + 1 ≤ _
    linarith
  unfold sampleSize
  push_cast
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (by positivity)

private lemma sample_large (h : ℕ) : 16*(treeSize arity h + arity) ≤ sampleSize h := by
  let k := treeSize arity (h+1)
  let m := treeSize arity h
  have hm : 0 < m := treeSize_pos arity h
  have hk : k = 4096*m + 1 := treeSize_succ arity h
  have hk' : 4097 ≤ k := by omega
  have hmk : m ≤ k := by
    rw [hk]
    exact (Nat.le_mul_of_pos_left m (show 0 < 4096 by decide)).trans (Nat.le_add_right _ _)
  have h4096 : 4096 ≤ k := (show 4096 ≤ 4097 by decide).trans hk'
  have h1 : 16*(m+4096) ≤ 32*k := by
    have he := Nat.mul_le_mul_left 16 (Nat.add_le_add hmk h4096)
    rwa [← Nat.two_mul, ← Nat.mul_assoc] at he
  have h2 : 32*k ≤ k^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right k ((show 32 ≤ 4097 by decide).trans hk')
  exact (h1.trans h2).trans (Nat.pow_le_pow_right ((by decide : 0 < 4097).trans_le hk') (by decide))

private lemma sample_rate (h : ℕ) : rate / (sampleSize h : ℝ) ≤ 1 := by
  let k := treeSize arity (h+1)
  have hk : 4097 ≤ k := by
    dsimp [k]
    rw [treeSize_succ]
    have hm := treeSize_pos arity h
    change 4097 ≤ 4096 * treeSize arity h + 1
    omega
  have hs : 0 < sampleSize h := by unfold sampleSize; positivity
  apply (div_le_iff₀ (show (0:ℝ) < sampleSize h by exact_mod_cast hs)).mpr
  rw [one_mul]
  have hh : 16384 ≤ sampleSize h :=
    (show 16384 ≤ 4097^4 by decide).trans (Nat.pow_le_pow_left hk 4)
  change (16384:ℝ) ≤ (sampleSize h : ℝ)
  exact_mod_cast hh

private lemma depth_detectable :
    ¬ Tendsto (fun n : ℕ => detectionDistance arity (depth n) n rate) atTop (𝓝 0) := by
  intro ht
  have hs := ht.comp sample_strict.tendsto_atTop
  have hl : ∀ᶠ h in atTop,
      (1:ℝ)/4 ≤ detectionDistance arity (depth (sampleSize h)) (sampleSize h) rate := by
    filter_upwards [sample_null_small] with h hh
    rw [depth_sample]
    have hnK : treeSize arity (h+1) ≤ sampleSize h := by
      unfold sampleSize
      simpa using Nat.pow_le_pow_right (treeSize_pos arity (h+1)) (show 1 ≤ 4 by decide)
    exact distance_bound ((treeSize_pos arity (h+1)).trans_le hnK)
      (sample_large h) hnK (sample_rate h) hh
  have hf := ge_of_tendsto hs hl
  norm_num at hf

private lemma above_threshold : criticalDensity arity < rate := by
  exact (density_le arity (by decide)).trans_lt (by norm_num [arity, rate])

end OMA.PlantedTreeCounterexample

open OMA.PlantedTreeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_01800.main) := by
  intro h
  exact depth_detectable ((h arity rate depth (by decide) (by norm_num [rate])
    above_threshold depth_fits).1 depth_small)

