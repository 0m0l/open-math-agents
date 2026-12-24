import OMAStatements.S_mo_46708
import Mathlib

namespace X46708
open OMA.S_mo_46708

theorem mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge n) :
    e ∈ edges G ↔ G.Adj e.val.1 e.val.2 := by
  classical
  simp [edges]

theorem count_labels {n q : ℕ} (A : Finset (Edge n)) :
    (∑ label : Fin n → Fin q, ∏ e ∈ A, (if label e.val.1 = label e.val.2 then (1:ℝ) else 0))
      = (q : ℝ) ^ Nat.card (spanningGraph A).ConnectedComponent := by
  classical
  have h1 : ∀ label : Fin n → Fin q,
      (∏ e ∈ A, (if label e.val.1 = label e.val.2 then (1:ℝ) else 0))
      = if (∀ e ∈ A, label e.val.1 = label e.val.2) then 1 else 0 := by
    intro label
    split_ifs with h
    · exact Finset.prod_eq_one (fun e he => by simp [h e he])
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact Finset.prod_eq_zero he (by simp [hne])
  simp_rw [h1]
  rw [Finset.sum_boole]
  set H := spanningGraph A
  have hadj : ∀ x y, H.Adj x y → ∃ p ∈ A, s(x, y) = s(p.val.1, p.val.2) := by
    intro x y h
    simp only [H, spanningGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq] at h
    exact h.1
  have key : ∀ label : Fin n → Fin q, (∀ e ∈ A, label e.val.1 = label e.val.2) →
      ∀ x y (p : H.Walk x y), label x = label y := by
    intro label hl x y p
    induction p with
    | nil => rfl
    | cons h p ih =>
      rename_i a b c
      rw [← ih]
      obtain ⟨e, he, hs⟩ := hadj _ _ h
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hl e he
      · rw [h1, h2]; exact (hl e he).symm
  have hA : ∀ e ∈ A, H.Adj e.val.1 e.val.2 := by
    intro e he
    simp only [H, spanningGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq]
    exact ⟨⟨e, he, rfl⟩, ne_of_lt e.2⟩
  let eqv : {l : Fin n → Fin q // ∀ e ∈ A, l e.val.1 = l e.val.2} ≃ (H.ConnectedComponent → Fin q) :=
    { toFun := fun l => SimpleGraph.ConnectedComponent.lift l.1 (fun v w p _ => key l.1 l.2 v w p)
      invFun := fun g => ⟨fun x => g (H.connectedComponentMk x), fun e he => by
          simp only
          congr 1
          exact SimpleGraph.ConnectedComponent.eq.mpr (hA e he).reachable⟩
      left_inv := fun l => by rfl
      right_inv := fun g => by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind
        rfl }
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_subtype] at hc
  rw [hc, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  push_cast
  rfl

theorem part2 (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)) :
    randomCluster (q : ℝ) v n G = spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G := by
  classical
  unfold spinValue randomCluster
  have hl : ∀ label : Fin n → Fin q,
      ∏ e ∈ edges G, (1 + (if label e.val.1 = label e.val.2 then v else 0))
      = ∑ A ∈ (edges G).powerset,
          v ^ A.card * ∏ e ∈ A, (if label e.val.1 = label e.val.2 then (1:ℝ) else 0) := by
    intro label
    simp_rw [add_comm (1:ℝ)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.prod_const_one, mul_one, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    split_ifs <;> simp
  simp_rw [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [← Finset.mul_sum, count_labels, mul_comm]

section matching
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem pt_fun {l : LocalLabels G} {u v v' : Fin n} (h : PointsTo l u v) (h' : PointsTo l u v') :
    v = v' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  rw [hx] at hy
  cases hy
  rfl

theorem label_ext {l l' : LocalLabels G} (h : ∀ u v, PointsTo l u v ↔ PointsTo l' u v) : l = l' := by
  funext u
  cases hl : l u with
  | none =>
    cases hl' : l' u with
    | none => rfl
    | some y =>
      have : PointsTo l u y.val := (h u y.val).mpr ⟨y, hl', rfl⟩
      obtain ⟨x, hx, _⟩ := this
      rw [hl] at hx
      cases hx
  | some x =>
    have : PointsTo l' u x.val := (h u x.val).mp ⟨x, hl, rfl⟩
    obtain ⟨y, hy, hyx⟩ := this
    rw [hy]
    congr 1
    exact (Subtype.ext hyx).symm

def Ends (e : Edge n) (u v : Fin n) : Prop :=
  (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.2 = u ∧ e.val.1 = v)

theorem exists_edge {u v : Fin n} (h : u ≠ v) : ∃ e : Edge n, Ends e u v := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨⟨(u, v), h1⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(v, u), h1⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem ends_eq {e f : Edge n} {u v : Fin n} (he : Ends e u v) (hf : Ends f u v) : e = f := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨c, d⟩, hcd⟩ := f
  simp only [Ends] at he hf
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp_all <;> subst_vars <;> first | exact ⟨rfl, rfl⟩ | exact absurd (hab.trans hcd) (lt_irrefl _)

theorem ends_symm {e : Edge n} {u v : Fin n} (h : Ends e u v) : Ends e v u := by
  unfold Ends at *
  tauto

theorem disj_unique {A : Finset (Edge n)} (hA : DisjointEdges A) {e f : Edge n} (he : e ∈ A) (hf : f ∈ A)
    {u v w : Fin n} (h1 : Ends e u v) (h2 : Ends f u w) : v = w := by
  by_cases hef : e = f
  · subst hef
    unfold Ends at h1 h2
    have := e.2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> subst_vars <;>
      first | rfl | (exfalso; simp_all) | omega
  · have := hA e he f hf hef
    unfold Ends at h1 h2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> subst_vars <;> simp_all

noncomputable def labelOf (A : Finset (Edge n)) : LocalLabels G := by
  classical
  exact fun u => if h : ∃ v, G.Adj u v ∧ ∃ e ∈ A, Ends e u v then
    some ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else none

theorem pt_labelOf {A : Finset (Edge n)} (hsub : A ⊆ edges G) (hA : DisjointEdges A) (u v : Fin n) :
    PointsTo (labelOf G A) u v ↔ ∃ e ∈ A, Ends e u v := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold labelOf at hx
    split_ifs at hx with h
    cases hx
    exact (Classical.choose_spec h).2
  · rintro ⟨e, he, hends⟩
    have hadj : G.Adj u v := by
      have := (mem_edges G e).mp (hsub he)
      unfold Ends at hends
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this
      · exact this.symm
    have h : ∃ v, G.Adj u v ∧ ∃ e ∈ A, Ends e u v := ⟨v, hadj, e, he, hends⟩
    refine ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, ?_, ?_⟩
    · unfold labelOf
      rw [dif_pos h]
    · obtain ⟨f, hf, hfe⟩ := (Classical.choose_spec h).2
      exact (disj_unique hA he hf hends hfe).symm

def Cons (l : LocalLabels G) : Prop :=
  ∀ e ∈ edges G, (PointsTo l e.val.1 e.val.2 ↔ PointsTo l e.val.2 e.val.1)

noncomputable def Mset (l : LocalLabels G) : Finset (Edge n) := by
  classical
  exact (edges G).filter (fun e => PointsTo l e.val.1 e.val.2)

theorem mem_Mset (l : LocalLabels G) (e : Edge n) :
    e ∈ Mset G l ↔ e ∈ edges G ∧ PointsTo l e.val.1 e.val.2 := by
  classical
  unfold Mset
  simp

theorem pt_adj {l : LocalLabels G} {u v : Fin n} (h : PointsTo l u v) : G.Adj u v := by
  obtain ⟨x, _, rfl⟩ := h
  exact x.2

theorem pt_ends_of_cons {l : LocalLabels G} (hc : Cons G l) {e : Edge n} (he : e ∈ edges G)
    {u v : Fin n} (h : Ends e u v) : PointsTo l u v ↔ PointsTo l e.val.1 e.val.2 := by
  unfold Ends at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hc e he).symm

theorem Mset_disj {l : LocalLabels G} (hc : Cons G l) : DisjointEdges (Mset G l) := by
  intro e he f hf hef
  rw [mem_Mset] at he hf
  have he2 := (hc e he.1).mp he.2
  have hf2 := (hc f hf.1).mp hf.2
  have he' := e.2
  have hf' := f.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have := pt_fun G he.2 (h ▸ hf.2)
    exact hef (Subtype.ext (Prod.ext h this))
  · have := pt_fun G he.2 (h ▸ hf2)
    omega
  · have := pt_fun G he2 (h ▸ hf.2)
    omega
  · have := pt_fun G he2 (h ▸ hf2)
    exact hef (Subtype.ext (Prod.ext this h))

theorem labelOf_cons {A : Finset (Edge n)} (hsub : A ⊆ edges G) (hA : DisjointEdges A) :
    Cons G (labelOf G A) := by
  intro e _
  rw [pt_labelOf G hsub hA, pt_labelOf G hsub hA]
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, ends_symm h⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, ends_symm h⟩

theorem Mset_labelOf {A : Finset (Edge n)} (hsub : A ⊆ edges G) (hA : DisjointEdges A) :
    Mset G (labelOf G A) = A := by
  ext e
  rw [mem_Mset, pt_labelOf G hsub hA]
  constructor
  · rintro ⟨_, f, hf, h⟩
    have : f = e := ends_eq h (Or.inl ⟨rfl, rfl⟩)
    exact this ▸ hf
  · intro he
    exact ⟨hsub he, e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem labelOf_Mset {l : LocalLabels G} (hc : Cons G l) :
    labelOf G (Mset G l) = l := by
  have hsub : Mset G l ⊆ edges G := fun e he => ((mem_Mset G l e).mp he).1
  apply label_ext
  intro u v
  rw [pt_labelOf G hsub (Mset_disj G hc)]
  constructor
  · rintro ⟨e, he, h⟩
    rw [mem_Mset] at he
    exact (pt_ends_of_cons G hc he.1 h).mpr he.2
  · intro h
    have hadj := pt_adj G h
    obtain ⟨e, he⟩ := exists_edge hadj.ne
    have hmem : e ∈ edges G := by
      rw [mem_edges]
      unfold Ends at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hadj
      · rw [h1, h2]; exact hadj.symm
    refine ⟨e, ?_, he⟩
    rw [mem_Mset]
    exact ⟨hmem, (pt_ends_of_cons G hc hmem he).mp h⟩

theorem part4 (w : Edge n → ℝ) : matchingSpinValue G w = matchingValue G w := by
  classical
  unfold matchingSpinValue matchingValue
  have hprod : ∀ l : LocalLabels G, (∏ e ∈ edges G,
      if PointsTo l e.val.1 e.val.2 then
        (if PointsTo l e.val.2 e.val.1 then w e else 0)
      else (if PointsTo l e.val.2 e.val.1 then 0 else 1))
      = if Cons G l then ∏ e ∈ Mset G l, w e else 0 := by
    intro l
    split_ifs with hc
    · unfold Mset
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl (fun e he => ?_)
      have := hc e he
      by_cases h1 : PointsTo l e.val.1 e.val.2
      · rw [if_pos h1, if_pos h1, if_pos (this.mp h1)]
      · rw [if_neg h1, if_neg h1, if_neg (fun h => h1 (this.mpr h))]
    · obtain ⟨e, he, hne⟩ : ∃ e ∈ edges G,
          ¬ (PointsTo l e.val.1 e.val.2 ↔ PointsTo l e.val.2 e.val.1) := by
        by_contra hh
        exact hc (fun e he => by
          by_contra h'
          exact hh ⟨e, he, h'⟩)
      apply Finset.prod_eq_zero he
      by_cases h1 : PointsTo l e.val.1 e.val.2
      · have h2 : ¬ PointsTo l e.val.2 e.val.1 := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
        rw [if_pos h1, if_neg h2]
      · have h2 : PointsTo l e.val.2 e.val.1 := by
          by_contra h2
          exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        rw [if_neg h1, if_pos h2]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun l => Mset G l) (fun A => labelOf G A) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun e he => ((mem_Mset G l e).mp he).1, Mset_disj G hl⟩
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact labelOf_cons G hA.1 hA.2
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact labelOf_Mset G hl
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA
    exact Mset_labelOf G hA.1 hA.2
  · intro l _
    rfl

end matching

section spin

theorem spin_bot {q : ℕ} (W : Fin q → Fin q → ℝ) : spinValue W (⊥ : SimpleGraph (Fin 1)) = q := by
  classical
  have : edges (⊥ : SimpleGraph (Fin 1)) = ∅ := by
    ext e; simp [mem_edges]
  simp [spinValue, this]

theorem edges_C4 : edges (SimpleGraph.cycleGraph 4) =
    {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} := by
  ext e
  rw [mem_edges]
  revert e
  decide

theorem sum_fin4 {q : ℕ} (F : (Fin 4 → Fin q) → ℝ) :
    ∑ l, F l = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  let eqv : (Fin 4 → Fin q) ≃ Fin q × Fin q × Fin q × Fin q :=
    { toFun := fun l => (l 0, l 1, l 2, l 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun l => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [← eqv.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem spin_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) :
    spinValue W (SimpleGraph.cycleGraph 4) = ∑ a, ∑ c, (∑ b, W a b * W b c) ^ 2 := by
  classical
  unfold spinValue
  rw [edges_C4]
  rw [sum_fin4]
  simp [Finset.prod_insert]
  simp_rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
    (fun c _ => Finset.sum_congr rfl (fun d _ => ?_)))
  rw [hW d b]
  ring

theorem entry_bound {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) (i j : Fin q) :
    |W i j| ≤ Real.sqrt (Real.sqrt (∑ a, ∑ c, (∑ b, W a b * W b c) ^ 2)) := by
  have h1 : W i j ^ 2 ≤ ∑ b, W i b * W b i := by
    have : ∀ b, W i b * W b i = W i b ^ 2 := fun b => by rw [hW b i]; ring
    simp_rw [this]
    exact Finset.single_le_sum (f := fun b => W i b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ b, W i b * W b i) ^ 2 ≤ ∑ a, ∑ c, (∑ b, W a b * W b c) ^ 2 := by
    calc (∑ b, W i b * W b i) ^ 2 ≤ ∑ c, (∑ b, W i b * W b c) ^ 2 :=
          Finset.single_le_sum (f := fun c => (∑ b, W i b * W b c) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ c, (∑ b, W a b * W b c) ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  have h3 : (W i j ^ 2) ^ 2 ≤ ∑ a, ∑ c, (∑ b, W a b * W b c) ^ 2 :=
    le_trans (pow_le_pow_left₀ (sq_nonneg _) h1 2) h2
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [← Real.sqrt_sq (sq_nonneg (W i j))]
  exact Real.sqrt_le_sqrt h3

theorem spin_cont {q n : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous (fun W : Fin q → Fin q → ℝ => spinValue W G) := by
  unfold spinValue
  fun_prop

theorem part1 (f : GraphParameter) : HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1) := by
  constructor
  · rintro ⟨q, W, hW, hf⟩
    have hC := spin_C4 W hW
    rw [hf] at hC
    refine ⟨q, by rw [← hf, spin_bot], by rw [hC]; positivity,
      fun N => ⟨W, fun i j => ⟨hW i j, hC ▸ entry_bound W hW i j⟩, fun n G _ => ?_⟩⟩
    rw [hf, sub_self, abs_zero]
    positivity
  · rintro ⟨q, -, -, hN⟩
    choose W hWs hWf using hN
    set B := Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))
    have hK : IsCompact (Set.univ.pi (fun _ : Fin q => Set.univ.pi (fun _ : Fin q => Set.Icc (-B) B))) :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
    have hmem : ∀ N, W N ∈ Set.univ.pi (fun _ : Fin q => Set.univ.pi (fun _ : Fin q => Set.Icc (-B) B)) := by
      intro N i _ j _
      exact abs_le.mp (hWs N i j).2
    obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have hev : ∀ i j, Filter.Tendsto (fun k => W (φ k) i j) Filter.atTop (nhds (a i j)) := by
      intro i j
      exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hlim
    refine ⟨q, a, fun i j => ?_, fun n G => ?_⟩
    · exact tendsto_nhds_unique (hev i j) ((hev j i).congr (fun k => ((hWs (φ k) i j).1).symm))
    · have h1 : Filter.Tendsto (fun k => spinValue (W (φ k)) G) Filter.atTop (nhds (spinValue a G)) :=
        (spin_cont G).continuousAt.tendsto.comp hlim
      have h2 : Filter.Tendsto (fun k => spinValue (W (φ k)) G) Filter.atTop (nhds (f n G)) := by
        have hφt := hφ.tendsto_atTop
        have h0 : Filter.Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) ?_ h0
        filter_upwards [hφt.eventually_ge_atTop n] with k hk
        rw [Real.norm_eq_abs]
        exact hWf (φ k) n G hk
      exact tendsto_nhds_unique h1 h2

theorem rc_bot (q v : ℝ) : randomCluster q v 1 ⊥ = q := by
  classical
  have : edges (⊥ : SimpleGraph (Fin 1)) = ∅ := by ext e; simp [mem_edges]
  have hc : Nat.card (spanningGraph (∅ : Finset (Edge 1))).ConnectedComponent = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨(spanningGraph ∅).connectedComponentMk 0⟩⟩
    induction a using SimpleGraph.ConnectedComponent.ind
    induction b using SimpleGraph.ConnectedComponent.ind
    rename_i x y
    rw [Subsingleton.elim x y]
  simp [randomCluster, this]

theorem part3 (q v : ℝ) : HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ) := by
  constructor
  · rintro ⟨m, W, -, h⟩
    refine ⟨m, ?_⟩
    have := h 1 ⊥
    rw [spin_bot, rc_bot] at this
    exact this.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun i j : Fin m => 1 + (if i = j then v else 0), fun i j => ?_,
      fun n G => (part2 n m v G).symm⟩
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]

end spin

end X46708

theorem OMA.solution : type_of% @OMA.S_mo_46708.main :=
  ⟨fun f => X46708.part1 f, fun n q v G => X46708.part2 n q v G, fun q v => X46708.part3 q v,
    fun n G w => X46708.part4 G w⟩
