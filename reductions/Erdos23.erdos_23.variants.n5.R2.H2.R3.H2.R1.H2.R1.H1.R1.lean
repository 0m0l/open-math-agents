import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.H1
-- Credit: @NotAnonymous33

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1

/-
A proper partial coloring leaves a residual set R. Order it by f and
extend the coloring one vertex at a time. At most half the already
colored neighbors are charged, rounded down. There is a second bound:
we can avoid the larger fixed color class in the neighborhood. Both
bounds hold together for each vertex. Thus any obstruction passes
a family of numerical tests on every induced bipartite subgraph.

It follows that at most seventeen vertices can be covered by two
independent sets. The maximum adjacent degree sum is then 16 or 17.
In the first branch there are at most 88 edges. In the second the
degree-nine vertices form an independent set of size at most eight,
forcing at most 92 edges. Taking adjacent neighborhoods as the initial
color classes leaves respectively six or five vertices to inspect.

Credits: @ANaka (note 627725) and @by14 (note 825098) on the residual
split, @qu1r0ra for the parent degree estimates.
-/

open Finset SimpleGraph
open scoped Classical BigOperators

private theorem insert_cost (K : SimpleGraph (Fin 22)) (S : Finset (Fin 22))
    (v : Fin 22) (hv : v ∉ S) (c : Fin 22 → Bool) (b : Bool) :
    let d := fun x => if x = v then b else c x
    (∑ x ∈ insert v S, ∑ y ∈ insert v S, if K.Adj x y ∧ d x = d y then 1 else (0 : ℕ)) =
    (∑ x ∈ S, ∑ y ∈ S, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
      2 * (∑ y ∈ S, if K.Adj v y ∧ c y = b then 1 else (0 : ℕ)) := by
  intro d
  have same (x : Fin 22) (hx : x ∈ S) : d x = c x :=
    if_neg (show x ≠ v from fun e => hv (e ▸ hx))
  have row : (∑ y ∈ S, if K.Adj v y ∧ d v = d y then 1 else (0 : ℕ)) =
      ∑ y ∈ S, if K.Adj v y ∧ c y = b then 1 else (0 : ℕ) := by
    apply sum_congr rfl
    intro y hy
    simp only [same y hy, show d v = b from if_pos rfl, @eq_comm Bool b (c y)]
  have col : (∑ x ∈ S, if K.Adj x v ∧ d x = d v then 1 else (0 : ℕ)) =
      ∑ x ∈ S, if K.Adj v x ∧ c x = b then 1 else (0 : ℕ) := by
    apply sum_congr rfl
    intro x hx
    rw [same x hx, show d v = b from if_pos rfl, K.adj_comm x v]
  have core : (∑ x ∈ S, ∑ y ∈ S, if K.Adj x y ∧ d x = d y then 1 else (0 : ℕ)) =
      ∑ x ∈ S, ∑ y ∈ S, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [same x hx, same y hy]
  simp only [sum_insert hv, sum_add_distrib, row, col, core, K.loopless.irrefl v,
    false_and, if_false, zero_add]
  omega

set_option maxHeartbeats 1800000 in
private theorem ordered_extension (K : SimpleGraph (Fin 22)) (W : Finset (Fin 22))
    (seed : Fin 22 → Bool) (proper : ∀ x ∈ W, ∀ y ∈ W, K.Adj x y → seed x ≠ seed y)
    (f : Fin 22 → ℕ) :
    let B := fun x : Fin 22 =>
      let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
      let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
      min (t / 2) (t - max (a true) (a false))
    ∃ c : Fin 22 → Bool,
      (∑ x, ∑ y, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) ≤ 2 * ∑ x ∈ Wᶜ, B x := by
  intro B
  have aux (R : Finset (Fin 22)) (hr : Disjoint R W) :
      ∃ c : Fin 22 → Bool, (∀ x ∈ W, c x = seed x) ∧
      (∑ x ∈ W ∪ R, ∑ y ∈ W ∪ R, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) ≤
        2 * ∑ x ∈ R, B x := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases ne : R.Nonempty
      · obtain ⟨v,hv,top⟩ := R.exists_max_image f ne
        let U := R.erase v
        let S := W ∪ U
        have sub : W ⊆ S := subset_union_left
        have out : v ∉ W := disjoint_left.mp hr hv
        have vs : v ∉ S := by simp [S,U,out]
        obtain ⟨c,keep,old⟩ := ih U (erase_ssubset hv) (Disjoint.mono_left (erase_subset _ _) hr)
        let n (b : Bool) := ∑ y ∈ S, if K.Adj v y ∧ c y = b then 1 else (0 : ℕ)
        let a (b : Bool) := ∑ y ∈ W, if K.Adj v y ∧ seed y = b then 1 else (0 : ℕ)
        let t := ∑ y, if K.Adj v y ∧ (y ∈ W ∨ f y ≤ f v) then 1 else (0 : ℕ)
        have low (b : Bool) : a b ≤ n b := by
          calc
            a b = ∑ y ∈ W, if K.Adj v y ∧ c y = b then 1 else (0 : ℕ) :=
              sum_congr rfl fun y hy => by rw [keep y hy]
            _ ≤ n b := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
        have tot : n true + n false ≤ t := by
          unfold n t
          rw [← sum_add_distrib]
          refine le_trans (b := ∑ y ∈ S, if K.Adj v y ∧ (y ∈ W ∨ f y ≤ f v) then 1 else (0 : ℕ))
            (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; omega))
          intro y hy
          have le : y ∈ W ∨ f y ≤ f v := (mem_union.mp hy).imp_right fun h =>
            top y (mem_of_mem_erase h)
          cases cy : c y <;> by_cases e : K.Adj v y <;> simp [e, le]
        obtain ⟨b,cheap⟩ : ∃ b : Bool, n b ≤ B v := by
          change ∃ b : Bool, n b ≤ min (t/2) (t - max (a true) (a false))
          have h₁ := low true
          have h₂ := low false
          by_cases h : n true ≤ n false
          · exact ⟨true,by omega⟩
          · exact ⟨false,by omega⟩
        refine ⟨fun x => if x = v then b else c x, fun x hx =>
          (if_neg (show x ≠ v from fun e => out (e ▸ hx))).trans (keep x hx), ?_⟩
        have sr : W ∪ R = insert v S := by
          ext x
          simp only [S,U,mem_union,mem_insert,mem_erase]
          by_cases h : x = v <;> simp [h,hv]
        have total : (∑ x ∈ R, B x) = B v + ∑ x ∈ U, B x := (add_sum_erase R B hv).symm
        rw [sr,insert_cost K S v vs c b,total]
        change (∑ x ∈ S, ∑ y ∈ S, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) +
            2 * n b ≤ 2 * (B v + ∑ x ∈ U, B x)
        change (∑ x ∈ S, ∑ y ∈ S, if K.Adj x y ∧ c x = c y then 1 else (0 : ℕ)) ≤
            2 * ∑ x ∈ U, B x at old
        omega
      · rw [not_nonempty_iff_eq_empty.mp ne]
        refine ⟨seed, fun _ _ => rfl, ?_⟩
        simp only [union_empty, sum_empty, mul_zero, Nat.le_zero]
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        exact if_neg (fun h => proper x hx y hy h.1 h.2)
  obtain ⟨c,_,hc⟩ := aux Wᶜ (disjoint_left.mpr fun _ hw h => mem_compl.mp hw h)
  exact ⟨c, by simpa only [union_compl] using hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.lean#L47-L58 (via LTS Wiki)
private lemma square_sum (K : SimpleGraph (Fin 22)) :
    (∑ v, ∑ i ∈ K.neighborFinset v, K.degree i) = ∑ i, K.degree i ^ 2 := by
  simp_rw [K.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have term (v : Fin 22) : (if K.Adj v i then K.degree i else 0) =
      (if K.Adj i v then (1 : ℕ) else 0) * K.degree i := by
    rw [K.adj_comm v i]
    by_cases h : K.Adj i v <;> simp [h]
  simp_rw [term, ← sum_mul, ← card_filter, ← K.neighborFinset_eq_filter,
    K.card_neighborFinset_eq_degree, pow_two]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.lean#L60-L67 (via LTS Wiki)
private lemma square_lower (d b : ℕ) : (2 * b + 1) * d ≤ d ^ 2 + b * (b + 1) := by
  have h : (2 * (b : ℤ) + 1) * (d : ℤ) ≤ (d : ℤ) ^ 2 + (b : ℤ) * ((b : ℤ) + 1) := by
    by_cases small : (d : ℤ) ≤ b
    · nlinarith [mul_nonneg (show 0 ≤ (b : ℤ) - d by omega)
        (show 0 ≤ (b : ℤ) + 1 - d by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (d : ℤ) - b by omega)
        (show 0 ≤ (d : ℤ) - b - 1 by omega)]
  exact_mod_cast h

private lemma block_size (K : SimpleGraph (Fin 22))
    (strong : (∀ (W : Finset (Fin 22)) (seed : Fin 22 → Bool),
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y → seed x ≠ seed y) →
    W.card ≤ 17 ∧ ∀ f : Fin 22 → ℕ,
    let B := fun x : Fin 22 =>
      let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
      let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
      min (t / 2) (t - max (a true) (a false))
    17 ≤ ∑ x ∈ Wᶜ, B x))
    (A D : Finset (Fin 22)) (disj : Disjoint A D)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ K.Adj x y) (ib : ∀ x ∈ D, ∀ y ∈ D, ¬ K.Adj x y) :
    A.card + D.card ≤ 17 := by
  rw [← card_union_of_disjoint disj]
  refine (strong (A ∪ D) (fun x => decide (x ∈ A)) ?_).1
  intro x hx y hy edge
  rcases mem_union.mp hx with ax|dx <;> rcases mem_union.mp hy with ay|dy
  · exact (ia x ax y ay edge).elim
  · have h : y ∉ A := fun a => disjoint_left.mp disj a dy
    simp [ax,h]
  · have h : x ∉ A := fun a => disjoint_left.mp disj a dx
    simp [h,ay]
  · exact (ib x dx y dy edge).elim

private lemma edge_moment (K : SimpleGraph (Fin 22)) (r : ℕ)
    (cap : ∀ x y, K.Adj x y → K.degree x + K.degree y ≤ r) :
    30 * K.edgeFinset.card ≤ r * K.edgeFinset.card + 1232 := by
  have lin := sum_le_sum (s := univ) (fun i _ => square_lower (K.degree i) 7)
  simp only [sum_add_distrib, ← mul_sum, K.sum_degrees_eq_twice_card_edges, sum_const,
    card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.reduceMul, Nat.reduceAdd] at lin
  have localCap (x : Fin 22) :
      K.degree x ^ 2 + (∑ y ∈ K.neighborFinset x, K.degree y) ≤ r * K.degree x := by
    have h := sum_le_sum (s := K.neighborFinset x) (fun y hy =>
      cap x y ((K.mem_neighborFinset x y).mp hy))
    simpa only [sum_add_distrib,sum_const,K.card_neighborFinset_eq_degree,
      Nat.nsmul_eq_mul,pow_two,mul_comm r] using h
  have h := sum_le_sum (s := univ) (fun i _ => localCap i)
  simp only [sum_add_distrib,square_sum,← mul_sum,K.sum_degrees_eq_twice_card_edges] at h
  rw [← mul_assoc, mul_comm r 2, mul_assoc] at h
  omega

def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
  (∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 9) →
  (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 →
  (univ.filter (fun i => K.degree i = 9)).card ≤ 8 →
  84 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 88 →
  (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
  (∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 16) →
  (∃ u v, K.Adj u v ∧ K.degree u + K.degree v = 16) →
  (∀ (W : Finset (Fin 22)) (seed : Fin 22 → Bool),
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y → seed x ≠ seed y) →
    W.card ≤ 17 ∧ ∀ f : Fin 22 → ℕ,
    let B := fun x : Fin 22 =>
      let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
      let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
      min (t / 2) (t - max (a true) (a false))
    17 ≤ ∑ x ∈ Wᶜ, B x) →
  ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
  (∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 9) →
  (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 →
  (univ.filter (fun i => K.degree i = 9)).card ≤ 8 →
  84 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 92 →
  (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
  (∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 17) →
  (∃ u v, K.Adj u v ∧ K.degree u + K.degree v = 17) →
  (∀ (W : Finset (Fin 22)) (seed : Fin 22 → Bool),
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y → seed x ≠ seed y) →
    W.card ≤ 17 ∧ ∀ f : Fin 22 → ℕ,
    let B := fun x : Fin 22 =>
      let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
      let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
      min (t / 2) (t - max (a true) (a false))
    17 ≤ ∑ x ∈ Wᶜ, B x) →
  ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro small large K sat deg few lower _ root
  by_contra miss
  have bad (c : Fin 22 → Bool) :
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 :=
    le_of_not_gt fun h => miss ⟨c,h⟩
  have strong : (∀ (W : Finset (Fin 22)) (seed : Fin 22 → Bool),
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y → seed x ≠ seed y) →
    W.card ≤ 17 ∧ ∀ f : Fin 22 → ℕ,
    let B := fun x : Fin 22 =>
      let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
      let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
      min (t / 2) (t - max (a true) (a false))
    17 ≤ ∑ x ∈ Wᶜ, B x) := by
    intro W seed proper
    have score (f : Fin 22 → ℕ) :
        let B := fun x : Fin 22 =>
          let t := ∑ y, if K.Adj x y ∧ (y ∈ W ∨ f y ≤ f x) then 1 else (0 : ℕ)
          let a := fun b : Bool => ∑ y ∈ W, if K.Adj x y ∧ seed y = b then 1 else (0 : ℕ)
          min (t / 2) (t - max (a true) (a false))
        17 ≤ ∑ x ∈ Wᶜ, B x := by
      obtain ⟨c,hc⟩ := ordered_extension K W seed proper f
      exact (show 17 ≤ _ from by have := (bad c).trans hc; omega)
    refine ⟨?_,score⟩
    have h := score (fun _ => 0)
    have cap : 17 ≤ ∑ _x ∈ Wᶜ, (4 : ℕ) := by
      refine h.trans (sum_le_sum ?_)
      intro x _
      apply le_trans (min_le_left _ _)
      have hd := (deg x).2
      rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter] at hd
      simp only [le_refl, or_true, and_true]
      omega
    simp only [sum_const, Nat.nsmul_eq_mul, card_compl, Fintype.card_fin] at cap
    omega
  have free (v : Fin 22) : ∀ x ∈ K.neighborFinset v, ∀ y ∈ K.neighborFinset v, ¬ K.Adj x y :=
    fun x hx y hy edge => sat.1 _ (is3Clique_triple_iff.mpr
      ⟨(K.mem_neighborFinset v x).mp hx,(K.mem_neighborFinset v y).mp hy,edge⟩)
  -- Disjointness as in adjacent_degree_cap of the parent.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.lean#L97-L119 (via LTS Wiki)
  have cap (x y : Fin 22) (edge : K.Adj x y) : K.degree x + K.degree y ≤ 17 := by
    have sep : Disjoint (K.neighborFinset x) (K.neighborFinset y) :=
      disjoint_left.mpr fun i xi yi => sat.1 _ (is3Clique_triple_iff.mpr
        ⟨edge,(K.mem_neighborFinset x i).mp xi,(K.mem_neighborFinset y i).mp yi⟩)
    simpa only [K.card_neighborFinset_eq_degree] using
      block_size K strong _ _ sep (free x) (free y)
  let D := univ.filter fun i => K.degree i = 9
  have nine (x : Fin 22) (hx : x ∈ D) : K.degree x = 9 := (mem_filter.mp hx).2
  have stable : ∀ x ∈ D, ∀ y ∈ D, ¬ K.Adj x y := by
    intro x hx y hy e
    have h := cap x y e
    rw [nine x hx, nine y hy] at h
    omega
  have count : D.card ≤ 8 := by
    by_cases ne : D.Nonempty
    · obtain ⟨x,hx⟩ := ne
      have sep : Disjoint D (K.neighborFinset x) :=
        disjoint_left.mpr fun y hy h => stable x hx y hy ((K.mem_neighborFinset x y).mp h)
      have h := block_size K strong _ _ sep stable (free x)
      rw [K.card_neighborFinset_eq_degree, nine x hx] at h
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]
  by_cases top : ∃ x y, K.Adj x y ∧ K.degree x + K.degree y = 17
  · have point (x : Fin 22) : K.degree x ≤ 8 + if K.degree x = 9 then 1 else 0 := by
      have := (deg x).2
      split <;> omega
    have h := sum_le_sum (s := univ) (fun i _ => point i)
    simp only [K.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, ← card_filter] at h
    change 2 * K.edgeFinset.card ≤ 22 * 8 + D.card at h
    exact miss (large K sat deg few count lower (by omega) root cap top strong)
  have cap' (x y : Fin 22) (e : K.Adj x y) : K.degree x + K.degree y ≤ 16 := by
    have ne : K.degree x + K.degree y ≠ 17 := fun h => top ⟨x,y,e,h⟩
    have := cap x y e
    omega
  have hit : ∃ x y, K.Adj x y ∧ K.degree x + K.degree y = 16 := by
    by_contra no
    have h := edge_moment K 15 (by
      intro x y e
      have ne : K.degree x + K.degree y ≠ 16 := fun h => no ⟨x,y,e,h⟩
      have := cap' x y e
      omega)
    omega
  have moment := edge_moment K 16 cap'
  exact miss (small K sat deg few count lower (by omega) root cap' hit strong)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1
