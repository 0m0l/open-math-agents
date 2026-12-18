import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1
import Mathlib
/-
## The degree-eleven case on 23 vertices

Remove a vertex and its eleven neighbours. The remaining graph B has eleven
vertices and at least twenty edges. Each removed neighbour sees an independent
set T in B of size five to seven, and these sets cover B by maximality.

Put the centre outside the chosen side W of B. Each removed neighbour then
costs at most min (|T ∩ W|, 1 + |T \\ W|) monochromatic edges. A certificate is
one or two cuts. The sum of their costs, averaged over these cuts, is strictly
less than twenty even if all eleven neighbours choose the worst allowed T.
The bound is strict and the number of monochromatic edges is integral.

To check the certificates, label a maximum-degree vertex of B last, and put
its d neighbours first. Here 4 ≤ d ≤ 6. The right block has at most six
vertices including an independent four. After classifying it, maximize a
weighted score to order the rows of the cross block and simultaneously order
interchangeable columns. A prefix recursion checks every remaining possibility.
Each certificate is indexed by a byte. A bit in a 2048-bit integer represents
one possible T, so the penalty bounds can be checked in parallel by set operations.

The neighbourhood extension adapts the ordered edge count in the order-22
reduction in open-math-agents (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7630f886f2e6d13f2e2f24e9b3dca6371ff74ce/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2.lean
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Split211

def pop (m a : ℕ) : ℕ := ((Finset.range m).filter (fun i => a.testBit i)).card

def key (d a : ℕ) : ℕ := pop (10-d) a * 64 + a

def rel (d : ℕ) (H L : List ℕ) (i j : ℕ) : Bool :=
  if i < d then
    if j < d then false else if j = 10 then true else (L.getD i 0).testBit (j-d)
  else if j < d then
    if i = 10 then true else (L.getD j 0).testBit (i-d)
  else if i = 10 ∨ j = 10 then false else (H.getD (i-d) 0).testBit (j-d)

def okRow (d : ℕ) (H : List ℕ) (a : ℕ) : Prop :=
  a < 2^(10-d) ∧ pop (10-d) a < d ∧
  ∀ i < 10-d, a.testBit i = true → (a &&& H.getD i 0) = 0

def fits (d : ℕ) (H L : List ℕ) : Prop :=
  L.length = d ∧ (∀ a ∈ L, okRow d H a) ∧
  40 ≤ (H.map (pop (10-d))).sum + 2*d + 2*(L.map (pop (10-d))).sum ∧
  ∀ i < 10-d, pop (10-d) (H.getD i 0) + (L.filter (fun a => a.testBit i)).length ≤ d

def independent (d : ℕ) (H L : List ℕ) (t : ℕ) : Prop :=
  ∀ i j : Fin 11, t.testBit i.val = true → t.testBit j.val = true →
    rel d H L i.val j.val = false

def mono (d : ℕ) (H L : List ℕ) (w : ℕ) : ℕ :=
  ∑ i : Fin 11, ∑ j : Fin 11,
    if rel d H L i.val j.val = true ∧ w.testBit i.val = w.testBit j.val then 1 else 0

def penalty (t w : ℕ) : ℕ :=
  min (pop 11 (t &&& w)) (1 + (pop 11 t - pop 11 (t &&& w)))

def wins (d : ℕ) (H L : List ℕ) : Prop :=
  ∃ Ws : List ℕ, ∀ t < 2048, 5 ≤ pop 11 t → pop 11 t ≤ 7 → independent d H L t →
    (Ws.map (fun w => mono d H L w + 22 * penalty t w)).sum < 40 * Ws.length

def internal (d : ℕ) (H : List ℕ) (w : ℕ) : ℕ :=
  ∑ i : Fin 11, ∑ j : Fin 11, if d ≤ i.val ∧ d ≤ j.val ∧ rel d H [] i.val j.val = true ∧
    w.testBit i.val = w.testBit j.val then 1 else 0

def rowCost (d w i a : ℕ) : ℕ :=
  let v := pop (10-d) (a &&& (w >>> d))
  (if w.testBit i = w.testBit 10 then 1 else 0) +
    (if w.testBit i then v else pop (10-d) a - v)

def rowCosts (d w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: L => rowCost d w i a + rowCosts d w (i+1) L

private theorem fibres_total {X : Type} [Fintype X] (g : X → Fin 4) :
    Fintype.card {x // g x = 0} + (Fintype.card {x // g x = 1} +
      (Fintype.card {x // g x = 2} + Fintype.card {x // g x = 3})) = Fintype.card X := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Fintype.card_sigma] at he
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at he
  exact he

private theorem match_fibres {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Fin 4) (g : Y → Fin 4) (h : Fintype.card X = Fintype.card Y)
    (h₀ : Fintype.card {x // f x = 0} = Fintype.card {y // g y = 0})
    (h₁ : Fintype.card {x // f x = 1} = Fintype.card {y // g y = 1})
    (h₂ : Fintype.card {x // f x = 2} = Fintype.card {y // g y = 2}) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  have eq (b : Fin 4) : Fintype.card {x // f x = b} = Fintype.card {y // g y = b} := by
    fin_cases b
    · exact h₀
    · exact h₁
    · exact h₂
    · change Fintype.card {x // f x = 3} = Fintype.card {y // g y = 3}
      have := fibres_total f
      have := fibres_total g
      omega
  let e (b : Fin 4) := Fintype.equivOfCardEq (eq b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  intro x
  exact (e (f x) ⟨x,rfl⟩).prop

private theorem size_code {V : Type} [Fintype V] (f : V → Fin 4) (k : Fin 4)
    (S : Finset V) (hs : ∀ i, f i = k ↔ i ∈ S) :
    Fintype.card {i // f i = k} = S.card := by
  rw [Fintype.card_subtype]
  exact congrArg Finset.card (by ext x; simp [hs])

private theorem split_ordered_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (∑ y : V, if G.Adj x y then (1:ℕ) else 0) = G.degree x := by
  rw [← sum_filter,←neighborFinset_eq_filter]
  simp

/-- Label a maximum-degree vertex last, its neighbours first, then four
independent vertices belonging to a common independent set with it. -/
theorem normal_form {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : A → Finset V)
    (hV : Fintype.card V = 11)
    (he : 40 ≤ ∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0)
    (hI : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ G.Adj x y)
    (hs : ∀ a, 5 ≤ (T a).card ∧ (T a).card ≤ 7)
    (hcover : ∀ x, ∃ a, x ∈ T a) :
    ∃ d : ℕ, 4 ≤ d ∧ d ≤ 6 ∧ ∃ e : Fin 11 ≃ V,
      G.degree (e 10) = d ∧ (∀ x, G.degree x ≤ d) ∧
      (∀ i : Fin 11, G.Adj (e i) (e 10) ↔ i.val < d) ∧
      (∀ i j : Fin 11, d ≤ i.val → i.val < d+4 → d ≤ j.val → j.val < d+4 →
        ¬ G.Adj (e i) (e j)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,_,hmax⟩ := exists_max_image univ (fun x => G.degree x) univ_nonempty
  let d := G.degree v
  obtain ⟨a,ha⟩ := hcover v
  have hdis : Disjoint (G.neighborFinset v) (T a) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    exact hI a v ha x hx' ((G.mem_neighborFinset v x).mp hx)
  have hlo : 4 ≤ d := by
    have H := sum_le_card_nsmul univ (fun x => G.degree x) d hmax
    rw [card_univ,hV,smul_eq_mul] at H
    simp_rw [split_ordered_degree] at he
    omega
  have hhi : d ≤ 6 := by
    have H := card_le_univ (G.neighborFinset v ∪ T a)
    rw [card_union_of_disjoint hdis,card_neighborFinset_eq_degree,hV] at H
    have := (hs a).1
    dsimp [d]
    omega
  have hfour : 4 ≤ ((T a).erase v).card := by
    rw [card_erase_of_mem ha]
    have := (hs a).1
    omega
  obtain ⟨B,hB,cB⟩ := exists_subset_card_eq hfour
  have bv (x : V) (hx : x ∈ B) : x ≠ v ∧ x ∈ T a := mem_erase.mp (hB hx)
  have bn (x : V) (hx : x ∈ B) : ¬ G.Adj x v := hI a x (bv x hx).2 v ha
  let f (i : Fin 11) : Fin 4 := if i.val < d then 0 else
    if i.val < d+4 then 1 else if i = 10 then 2 else 3
  let g (x : V) : Fin 4 := if G.Adj x v then 0 else
    if x ∈ B then 1 else if x = v then 2 else 3
  have f₀ (i : Fin 11) : f i = 0 ↔ i.val < d := by unfold f; split_ifs <;> omega
  have f₁ (i : Fin 11) : f i = 1 ↔ d ≤ i.val ∧ i.val < d+4 := by unfold f; split_ifs <;> omega
  have f₂ (i : Fin 11) : f i = 2 ↔ i = 10 := by unfold f; split_ifs <;> omega
  have g₀ (x : V) : g x = 0 ↔ G.Adj x v := by
    unfold g
    split_ifs with h b j <;> simp [*]
  have g₁ (x : V) : g x = 1 ↔ x ∈ B := by
    by_cases bx : x ∈ B
    · simp [g,bx,bn x bx]
    · rw [iff_false_intro bx]
      unfold g
      split_ifs <;> simp [*]
  have g₂ (x : V) : g x = 2 ↔ x = v := by
    by_cases xv : x = v
    · subst x
      have nb : v ∉ B := fun h => (bv v h).1 rfl
      simp [g,nb]
    · unfold g
      split_ifs <;> simp [*]
  let b₀ : Fin 11 := ⟨d,by omega⟩
  let b₁ : Fin 11 := ⟨d+4,by omega⟩
  have sz₀ : Fintype.card {i // f i = 0} = Fintype.card {x // g x = 0} := by
    rw [size_code f 0 (Iio b₀) (fun i => by rw [f₀,mem_Iio]; rfl),
      size_code g 0 (G.neighborFinset v) (fun x => by rw [g₀,mem_neighborFinset,adj_comm]),
      Fin.card_Iio,card_neighborFinset_eq_degree]
  have sz₁ : Fintype.card {i // f i = 1} = Fintype.card {x // g x = 1} := by
    rw [size_code f 1 (Ico b₀ b₁) (fun i => by rw [f₁,mem_Ico]; rfl),
      size_code g 1 B g₁,Fin.card_Ico,cB]
    dsimp [b₀,b₁]
    omega
  have sz₂ : Fintype.card {i // f i = 2} = Fintype.card {x // g x = 2} := by
    rw [size_code f 2 {10} (fun i => (f₂ i).trans mem_singleton.symm),
      size_code g 2 {v} (fun x => (g₂ x).trans mem_singleton.symm),card_singleton,card_singleton]
  obtain ⟨e,heq⟩ := match_fibres f g (by rw [Fintype.card_fin,hV]) sz₀ sz₁ sz₂
  have hv : e 10 = v := (g₂ _).mp ((heq _).trans ((f₂ _).mpr rfl))
  refine ⟨d,hlo,hhi,e,congrArg (fun x => G.degree x) hv,fun x => hmax x (mem_univ _),?_,?_⟩
  · intro i
    rw [hv,←g₀,heq,f₀]
  · intro i j i₁ i₂ j₁ j₂
    have ib : e i ∈ B := (g₁ _).mp ((heq _).trans ((f₁ _).mpr ⟨i₁,i₂⟩))
    have jb : e j ∈ B := (g₁ _).mp ((heq _).trans ((f₁ _).mpr ⟨j₁,j₂⟩))
    exact hI a _ (bv _ ib).2 _ (bv _ jb).2

theorem split_sum (d : ℕ) (hd : d ≤ 10) (f : ℕ → ℕ) :
    (∑ i : Fin 11, f i.val) =
      (∑ i ∈ range d, f i) + (∑ i ∈ range (10-d), f (d+i)) + f 10 := by
  rw [← Finset.sum_range, Finset.sum_range_succ,← Finset.sum_range_add,Nat.add_sub_of_le hd]

private theorem sum_list_at (s : List ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range s.length, f (s.getD i 0)) = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih,List.map_cons,List.sum_cons]
    omega

private theorem sum_filter_at (s : List ℕ) (p : ℕ → Bool) :
    (∑ i ∈ range s.length, if p (s.getD i 0) then (1:ℕ) else 0) = (s.filter p).length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases h : p a = true <;> simp [h]

private theorem column_total (s : List ℕ) (n : ℕ) :
    (∑ j ∈ range n, (s.filter (fun a => a.testBit j)).length) = (s.map (pop n)).sum := by
  simp_rw [←sum_filter_at]
  rw [sum_comm]
  simp only [←card_filter]
  exact sum_list_at s (pop n)

private def rowCount (d : ℕ) (H L : List ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin 11, if rel d H L i j.val then 1 else 0

private theorem root_row {d : ℕ} (H L : List ℕ) (hd : d ≤ 10) :
    rowCount d H L 10 = d := by
  unfold rowCount
  rw [split_sum d hd (fun j => if rel d H L 10 j then 1 else 0)]
  have left : (∑ j ∈ range d, if rel d H L 10 j then 1 else 0) = d := by
    calc
      _ = ∑ _j ∈ range d, (1:ℕ) := by
        apply sum_congr rfl
        intro j hj
        simp [rel,not_lt.mpr hd,mem_range.mp hj]
      _ = _ := by simp
  have right : (∑ j ∈ range (10-d), if rel d H L 10 (d+j) then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [rel,not_lt.mpr hd]
  rw [left,right]
  simp [rel,not_lt.mpr hd]

private theorem left_row {d i : ℕ} (H L : List ℕ) (hd : d ≤ 10) (hi : i < d) :
    rowCount d H L i = pop (10-d) (L.getD i 0) + 1 := by
  unfold rowCount
  rw [split_sum d hd (fun j => if rel d H L i j then 1 else 0)]
  have left : (∑ j ∈ range d, if rel d H L i j then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [rel,hi,mem_range.mp hj]
  have right : (∑ j ∈ range (10-d), if rel d H L i (d+j) then 1 else 0) =
      pop (10-d) (L.getD i 0) := by
    rw [pop,card_filter]
    apply sum_congr rfl
    intro j hj
    have ne : d+j ≠ 10 := by have := mem_range.mp hj; omega
    simp [rel,hi,ne]
  rw [left,right]
  simp [rel,hi,not_lt.mpr hd]

private theorem right_row {d i : ℕ} (H L : List ℕ) (hd : d ≤ 10) (hL : L.length = d)
    (hi : i < 10-d) :
    rowCount d H L (d+i) =
      pop (10-d) (H.getD i 0) + (L.filter (fun a => a.testBit i)).length := by
  have ne : d+i ≠ 10 := by omega
  unfold rowCount
  rw [split_sum d hd (fun j => if rel d H L (d+i) j then 1 else 0)]
  have left : (∑ j ∈ range d, if rel d H L (d+i) j then 1 else 0) =
      (L.filter (fun a => a.testBit i)).length := by
    rw [←sum_filter_at,hL]
    apply sum_congr rfl
    intro j hj
    simp [rel,ne,mem_range.mp hj]
  have right : (∑ j ∈ range (10-d), if rel d H L (d+i) (d+j) then 1 else 0) =
      pop (10-d) (H.getD i 0) := by
    rw [pop,card_filter]
    apply sum_congr rfl
    intro j hj
    have ne' : d+j ≠ 10 := by have := mem_range.mp hj; omega
    simp [rel,ne,ne']
  rw [left,right]
  simp [rel,not_lt.mpr hd,add_comm]

private theorem total_rows {d : ℕ} (H L : List ℕ) (hd : d ≤ 10)
    (hH : H.length = 10-d) (hL : L.length = d) :
    (∑ i : Fin 11, rowCount d H L i.val) =
      (H.map (pop (10-d))).sum + 2*d + 2*(L.map (pop (10-d))).sum := by
  rw [split_sum d hd (rowCount d H L),root_row H L hd]
  have left : (∑ i ∈ range d, rowCount d H L i) =
      (L.map (pop (10-d))).sum + d := by
    calc
      _ = ∑ i ∈ range d, (pop (10-d) (L.getD i 0) + 1) :=
        sum_congr rfl fun _ h => left_row H L hd (mem_range.mp h)
      _ = _ := by
        have h := sum_list_at L (pop (10-d))
        rw [hL] at h
        rw [sum_add_distrib,h]
        simp
  have right : (∑ i ∈ range (10-d), rowCount d H L (d+i)) =
      (H.map (pop (10-d))).sum + (L.map (pop (10-d))).sum := by
    calc
      _ = ∑ i ∈ range (10-d), (pop (10-d) (H.getD i 0) +
            (L.filter (fun a => a.testBit i)).length) :=
        sum_congr rfl fun _ h => right_row H L hd hL (mem_range.mp h)
      _ = _ := by
        have h := sum_list_at H (pop (10-d))
        rw [hH] at h
        rw [sum_add_distrib,h,column_total]
  rw [left,right]
  omega

private theorem decode_left_edge {V : Type} (G : SimpleGraph V)
    {d : ℕ} {H L : List ℕ} {e : Fin 11 ≃ V}
    (hr : ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true)
    (x : Fin 11) (hx : x.val < d) {i : ℕ} (hi : i < 10-d)
    (hit : (L.getD x.val 0).testBit i = true) :
    G.Adj (e x) (e ⟨d+i,by omega⟩) := by
  have ne : d+i ≠ 10 := by omega
  rw [hr]
  simpa [rel,hx,ne] using hit

private theorem decode_right_edge {V : Type} (G : SimpleGraph V)
    {d : ℕ} {H L : List ℕ} {e : Fin 11 ≃ V}
    (hr : ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true)
    {i j : ℕ} (hi : i < 10-d) (hj : j < 10-d)
    (hit : (H.getD i 0).testBit j = true) :
    G.Adj (e ⟨d+i,by omega⟩) (e ⟨d+j,by omega⟩) := by
  have ne : d+i ≠ 10 := by omega
  have ne' : d+j ≠ 10 := by omega
  rw [hr]
  simpa [rel,ne,ne'] using hit

/-- Row degrees give the numerical bounds on the masks. Triangle-freeness
rules out a shared bit between a left mask and any right row it meets. -/
theorem label_fits {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (H L : List ℕ) (e : Fin 11 ≃ V)
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hH : H.length = 10-d) (_hHb : ∀ a ∈ H, a < 2^(10-d))
    (hL : L.length = d) (hLb : ∀ a ∈ L, a < 2^(10-d))
    (hr : ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true)
    (ht : G.CliqueFree 3)
    (he : 40 ≤ ∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0)
    (hmax : ∀ x, G.degree x ≤ d) : fits d H L := by
  have dh : d ≤ 10 := by omega
  have row (x : Fin 11) : rowCount d H L x.val = G.degree (e x) := by
    rw [←split_ordered_degree]
    exact Fintype.sum_equiv e _ _ fun i => by simp only [hr]
  have total : 40 ≤ ∑ i : Fin 11, rowCount d H L i.val := by
    simp_rw [split_ordered_degree] at he
    exact he.trans_eq (Fintype.sum_equiv e _ _ row).symm
  rw [total_rows _ _ dh hH hL] at total
  refine ⟨hL,?_,total,?_⟩
  · intro a ha
    have low := hLb a ha
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
    let x : Fin 11 := ⟨k.val, by omega⟩
    have hx : x.val < d := by dsimp [x]; omega
    have ea : L.getD x.val 0 = a := (List.getD_eq_get L 0 k).trans hk
    have bound := (row x).trans_le (hmax _)
    rw [left_row H L dh hx,ea] at bound
    refine ⟨low,by omega,?_⟩
    intro i hi hit
    have ai := decode_left_edge G hr x hx hi (ea.symm ▸ hit)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < 10-d
    · by_cases aj : a.testBit j = true
      · have aj' := decode_left_edge G hr x hx hj (ea.symm ▸ aj)
        have miss : ¬ (H.getD i 0).testBit j = true := by
          intro h
          exact ht _ (is3Clique_triple_iff.mpr ⟨ai,aj',decode_right_edge G hr hi hj h⟩)
        have hm : (H.getD i 0).testBit j = false := Bool.eq_false_iff.mpr miss
        rw [hm]
        simp
      · simp [aj]
    · have h : a < 2^j := low.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow h]
  · intro i hi
    have bound := (row ⟨d+i,by omega⟩).trans_le (hmax _)
    exact (right_row H L dh hL hi).symm.trans_le bound

/-- At a maximum of a weighted sum, an allowed transposition cannot
    reverse the strict order of the two weights. -/
private theorem swap_order {X : Type} [Fintype X] [DecidableEq X]
    (w a : X → ℕ) {i j : X} (hw : w i < w j)
    (hx : (∑ k, w k * a (Equiv.swap i j k)) ≤ ∑ k, w k * a k) : a i ≤ a j := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hw
  let R : Finset X := {i,j}
  have same : (∑ k ∈ Rᶜ, w k * a (Equiv.swap i j k)) = ∑ k ∈ Rᶜ, w k * a k := by
    refine sum_congr rfl fun k hk => ?_
    have h : k ≠ i ∧ k ≠ j := by simpa [R] using hk
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  rw [← Finset.sum_add_sum_compl R, ← Finset.sum_add_sum_compl R (fun k => w k * a k),
    same, Nat.add_le_add_iff_right] at hx
  simp only [R,sum_insert (by simpa using ne : i ∉ ({j} : Finset X)),sum_singleton,
    Equiv.swap_apply_left,Equiv.swap_apply_right] at hx
  by_contra! h
  zify at hw h hx
  nlinarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr h)]

private theorem swap_preserves {m : ℕ} (H : List ℕ)
    (hs : ∀ i j : Fin m, (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val)
    {i j : Fin m} (eq : H.getD i.val 0 = H.getD j.val 0) :
    ∀ x y : Fin m, (H.getD x.val 0).testBit y.val =
      (H.getD (Equiv.swap i j x).val 0).testBit (Equiv.swap i j y).val := by
  have rows (k : Fin m) : H.getD k.val 0 = H.getD (Equiv.swap i j k).val 0 := by
    by_cases ki : k = i
    · subst k; rw [Equiv.swap_apply_left,eq]
    by_cases kj : k = j
    · subst k; rw [Equiv.swap_apply_right,eq]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  intro x y
  rw [←rows x, hs x y, hs x (Equiv.swap i j y), rows y]

/-- Optimizing one score orders the rows by key and orders the columns
whose right-hand neighbourhoods agree. For rows the positional factor
is descending, while the column factor is ascending. -/
theorem double_sort (d : ℕ) (H : List ℕ) (G : Fin d → Fin (10-d) → Prop)
    (hs : ∀ i j : Fin (10-d), (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val) :
    ∃ (p : Equiv.Perm (Fin d)) (q : Equiv.Perm (Fin (10-d))),
      (∀ i j : Fin (10-d), (H.getD i.val 0).testBit j.val =
        (H.getD (q i).val 0).testBit (q j).val) ∧
      (∀ i j : Fin d, i < j →
        (∑ k : Fin (10-d), if G (p j) (q k) then 64+2^k.val else 0) ≤
        (∑ k : Fin (10-d), if G (p i) (q k) then 64+2^k.val else (0:ℕ))) ∧
      (∀ i j : Fin (10-d), i < j → H.getD i.val 0 = H.getD j.val 0 →
        (∑ k : Fin d, if G (p k) (q i) then 2^(d-1-k.val) else 0) ≤
        (∑ k : Fin d, if G (p k) (q j) then 2^(d-1-k.val) else (0:ℕ))) := by
  let r (i : Fin d) : ℕ := 2^(d-1-i.val)
  let c (j : Fin (10-d)) : ℕ := 64+2^j.val
  let row (q : Equiv.Perm (Fin (10-d))) (i : Fin d) :=
    ∑ j : Fin (10-d), if G i (q j) then c j else 0
  let col (p : Equiv.Perm (Fin d)) (j : Fin (10-d)) :=
    ∑ i : Fin d, if G (p i) j then r i else 0
  let keep (q : Equiv.Perm (Fin (10-d))) := ∀ i j : Fin (10-d),
    (H.getD i.val 0).testBit j.val = (H.getD (q i).val 0).testBit (q j).val
  let X := Equiv.Perm (Fin d) × Equiv.Perm (Fin (10-d))
  let S : Finset X := univ.filter fun u => keep u.2
  have nonempty : S.Nonempty :=
    ⟨(Equiv.refl _,Equiv.refl _),mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  let score (u : X) := ∑ i : Fin d, r i * row u.2 (u.1 i)
  have bycol (p : Equiv.Perm (Fin d)) (q : Equiv.Perm (Fin (10-d))) :
      score (p,q) = ∑ j : Fin (10-d), c j * col p (q j) := by
    dsimp only [score,row,col]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases h : G (p i) (q j) <;> simp [h,mul_comm]
  obtain ⟨⟨p,q⟩,hpq,opt⟩ := exists_max_image S score nonempty
  have hq : keep q := (mem_filter.mp hpq).2
  refine ⟨p,q,hq,?_,?_⟩
  · intro i j ij
    have rji : r j < r i := Nat.pow_lt_pow_right (by decide)
      (by have := i.isLt; have := j.isLt; omega)
    apply swap_order r (fun k => row q (p k)) rji
    exact opt ((Equiv.swap j i).trans p,q) (mem_filter.mpr ⟨mem_univ _,hq⟩)
  · intro i j ij eq
    have cij : c i < c j := Nat.add_lt_add_left
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show i.val < j.val from ij)) _
    apply swap_order c (fun k => col p (q k)) cij
    let q' := (Equiv.swap i j).trans q
    have kq : keep q' := fun x y =>
      (swap_preserves H hs eq x y).trans (hq _ _)
    have h := opt (p,q') (mem_filter.mpr ⟨mem_univ _,kq⟩)
    rw [bycol,bycol] at h
    exact h

def tinyReps : ℕ → List (List ℕ)
  | 4 => [
    [0, 0, 0, 0, 0, 0],
    [2, 1, 0, 0, 0, 0],
    [6, 1, 1, 0, 0, 0],
    [14, 1, 1, 1, 0, 0],
    [30, 1, 1, 1, 1, 0],
    [62, 1, 1, 1, 1, 1],
    [8, 4, 2, 1, 0, 0],
    [10, 5, 2, 1, 0, 0],
    [24, 4, 2, 1, 1, 0],
    [26, 5, 2, 1, 1, 0],
    [56, 4, 2, 1, 1, 1],
    [58, 5, 2, 1, 1, 1],
    [12, 12, 3, 3, 0, 0],
    [20, 12, 3, 2, 1, 0],
    [28, 12, 3, 3, 1, 0],
    [48, 12, 2, 2, 1, 1],
    [50, 13, 2, 2, 1, 1],
    [52, 12, 3, 2, 1, 1],
    [60, 12, 3, 3, 1, 1],
    [28, 28, 3, 3, 3, 0],
    [44, 28, 3, 3, 2, 1],
    [60, 28, 3, 3, 3, 1],
    [60, 60, 3, 3, 3, 3]]
  | 5 => [
    [0, 0, 0, 0, 0],
    [2, 1, 0, 0, 0],
    [6, 1, 1, 0, 0],
    [14, 1, 1, 1, 0],
    [30, 1, 1, 1, 1]]
  | 6 => [
    [0, 0, 0, 0]]
  | _ => []

-- Each 24-bit certificate record gives a row-list index followed by
-- one three-bit image per vertex. Every entry used is checked below.
private def tinyTable : ℕ := 0xd10006888400d18302d083021a8204c883041982045882044461068883061182065082064441068882068421068c0108d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004688a50000000000000000000000000000000000000000000000000000000000000000000000000000000000003444ab08d1a4000000000000000000000000000000000000000000000000000000000000000000000000000000340cab00000018d0a400000000000000000000000000000000000000000000000000000000000000000000000010d590068ca91684a9111aa30000000000000000000000000000000000000000000000000000000000000000003214ab00000000000000000028c8a400000000000000000000000000000000000000000000000000000000000020cd900654a90000000000002644a92119a300000000000000000000000000000000000000000000000000000022c5900000001614a9000000260ca90000002318a3000000000000000000000000000000000000000000000000221d8b045d89141d89109d87221d89205d87221d872223a2000000000000000000000000000000000000000000221cab0000000000000000000000000000000000000000003888a4000000000000000000000000000000000000308d90045ca90000000000000000000000000000000000003444a93111a3000000000000000000000000000000328590000000141ca9000000000000000000000000000000340ca90000003310a300000000000000000000000032158b06558916158910d5870000000000000000000000003215893055873215873222a2000000000000000000344590000000000000000000221ca90000000000000000003214a90000000000000000003508a3000000000000340d8b068d89000000000000260d8920cd87000000000000340d89308d87000000000000340d873421a200000034458b00000016858900000026458900000022c5870000003445890000003285870000003445870000003460a25688850ad1841ad084115a832ac884215983235883222b823a8884315183335083322a82354883342982346882344581344596068cb51684b510d4b22644b520ccb222c4b22223ab3444b5308cb23284b23222ab3444b23421ab3460ab4688a4068d95068d9302d59402d4ae04cd9404ccae221cb10463a9068d94068cae3214b10662a9340cb106a1a93460aa40d1a316859510d59416859310d4ae14c594205cb114c4ae1423a91685943054b11684ae1622a93444b13421aa16a0a942d0a310d59202d58e10d58e11634c109d91029d8d109d8d11156710d59102d58d10d58d111d4710d58f06a1a816a0a8421aa226459520cd9422c594109cb126459320ccae22c4ae2223a9264594308cb13284b13222aa2644ae2621a92660a944c8a320cd9204cd8e205d91045d8d20cd8e21632c205d8d210d6720cd9104cd8d20cd8f0662a820cd8d211d272660a84419a222c592221d9114c58e141d8d22c58e221d8d23630c23056722c59122c58f14c58d1622a822c58d2621a8231d074458a2222b8b046b89142b89115467222b89214c67234467222c62222b8a046b88142b88112b46222b88212b26232b06444561344595308d9432859410d4b134459420ccb122c4b12223aa344593308cae3284ae3222a93444ae3421a93460a94688a3308d92068d8e30559106558d308d91068d8d308d8f0463a8308d8e31622c30558d310d47308d8d3115273460a84611a232859232159116858e16158d32859132858f16858d1423a832858e32158d33620c33054732858d3421a83315074650a2322a8b066a89162a89115c47322a8a066a88162a88116346322a89314c47334447322c42322a88312a26332a06464541344592340d9134459134458f26458e260d8d26458d2223a834458e340d8d34458d3222a835610c350527350d074688a234298b06a98934298a06a988262989215c27262988216326342989315427342988316226354427342c2235290646852134688b34688a16a88916a888266889266888235c07236306346889346888335407336206354c07356106346c02468d0156888450d18352d083521a8254c883541982545882544461568883561182565082564441568882568421568c0158d100

private def tinyRecord (d a b : ℕ) (e : Bool) : ℕ :=
  (tinyTable >>> (24 * ((if d = 4 then 0 else if d = 5 then 512 else 528) + a + 16*b +
    256*e.toNat))) % 16777216

private def tinyImage (c x : ℕ) : ℕ := (c >>> (5+3*x)) % 8

private def tinyAdj (a b : ℕ) (e : Bool) (x y : ℕ) : Bool :=
  if x < 4 then
    if y < 4 then false else if y = 4 then a.testBit x else b.testBit x
  else if y < 4 then
    if x = 4 then a.testBit y else b.testBit y
  else if x = y then false else e

private abbrev tinyOK (d a b : ℕ) (e : Bool) : Prop :=
  let c := tinyRecord d a b e
  let R := (tinyReps d).getD (c%32) []
  c%32 < (tinyReps d).length ∧
  ∀ x : Fin (10-d), tinyImage c x < 10-d ∧
    ∀ y : Fin (10-d), (tinyImage c x = tinyImage c y → x = y) ∧
      tinyAdj a b e (tinyImage c x) (tinyImage c y) = (R.getD x.val 0).testBit y.val

private theorem tiny6 : tinyOK 6 0 0 false := by decide +kernel
private theorem tiny5 : ∀ a : Fin 16, tinyOK 5 a 0 false := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem tiny4 : ∀ a b : Fin 16, ∀ e : Bool,
    (e = true → ∀ i : Fin 4, a.val.testBit i = true → b.val.testBit i ≠ true) →
    tinyOK 4 a b e := by decide +kernel

private theorem tinyNibble : ∀ a b c d : Bool, ∃ s : Fin 16,
    s.val.testBit 0 = a ∧ s.val.testBit 1 = b ∧ s.val.testBit 2 = c ∧ s.val.testBit 3 = d :=
  by decide +kernel

private theorem tinyVector (f : ℕ → Prop) :
    ∃ a : Fin 16, ∀ i : ℕ, i < 4 → (f i ↔ a.val.testBit i = true) := by
  obtain ⟨a, h0, h1, h2, h3⟩ :=
    tinyNibble (decide (f 0)) (decide (f 1)) (decide (f 2)) (decide (f 3))
  refine ⟨a, ?_⟩
  intro i hi
  interval_cases i <;> simp only [h0, h1, h2, h3, decide_eq_true_eq]

private theorem tinyNormal (d : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6) (E : ℕ → ℕ → Prop)
    (hs : ∀ i j, E i j ↔ E j i) (hl : ∀ i, ¬ E i i)
    (hf : ∀ i j k, E i j → E j k → ¬ E i k)
    (hI : ∀ i j, i < 4 → j < 4 → ¬ E i j) :
    ∃ a b : Fin 16, ∃ e : Bool, tinyOK d a b e ∧
      ∀ i j : ℕ, i < 10-d → j < 10-d → (E i j ↔ tinyAdj a b e i j = true) := by
  obtain ⟨u, hu⟩ := tinyVector (fun i => E i 4)
  obtain ⟨v, hv⟩ := tinyVector (fun i => E i 5)
  let a := if d ≤ 5 then u else 0
  let b := if d = 4 then v else 0
  let e := if d = 4 then decide (E 4 5) else false
  have ha (i : ℕ) (hi : i < 4) (h : d ≤ 5) : E i 4 ↔ a.val.testBit i = true := by
    simpa only [a, if_pos h] using hu i hi
  have hb (i : ℕ) (hi : i < 4) (h : d = 4) : E i 5 ↔ b.val.testBit i = true := by
    simpa only [b, if_pos h] using hv i hi
  have he (h : d = 4) : E 4 5 ↔ e = true := by
    simp only [e, if_pos h, decide_eq_true_eq]
  refine ⟨a, b, e, ?_, ?_⟩
  · rcases (show d = 4 ∨ d = 5 ∨ d = 6 by omega) with h|h|h
    · rw [h]
      apply tiny4 a b e
      intro het i hai hbi
      exact hf i 4 5 ((ha i i.isLt (by omega)).mpr hai)
        ((he h).mpr het) ((hb i i.isLt h).mpr hbi)
    · have hbn : b = 0 := if_neg (by omega)
      have hen : e = false := if_neg (by omega)
      rw [h, hbn, hen]
      exact tiny5 a
    · have han : a = 0 := if_neg (by omega)
      have hbn : b = 0 := if_neg (by omega)
      have hen : e = false := if_neg (by omega)
      rw [h, han, hbn, hen]
      exact tiny6
  · intro i j hi hj
    by_cases h : i < 4
    · by_cases k : j < 4
      · simp [tinyAdj, h, k, hI i j h k]
      rcases (show j = 4 ∨ j = 5 by omega) with rfl|rfl
      · exact (ha i h (by omega)).trans (by simp [tinyAdj, h])
      · exact (hb i h (by omega)).trans (by simp [tinyAdj, h])
    by_cases k : j < 4
    · rw [hs i j]
      rcases (show i = 4 ∨ i = 5 by omega) with rfl|rfl
      · exact (ha j k (by omega)).trans (by simp [tinyAdj, k])
      · exact (hb j k (by omega)).trans (by simp [tinyAdj, k])
    by_cases hij : i = j
    · subst j
      simp [tinyAdj, h, hl i]
    rcases (show (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (he (by omega)).trans (by simp [tinyAdj])
    · exact (hs 5 4).trans ((he (by omega)).trans (by simp [tinyAdj]))

private def tinyPoint (d x : ℕ) : Fin 11 := ⟨min (d+x) 10, by omega⟩

private theorem tinyVal {d x : ℕ} (h : x < 10-d) :
    (tinyPoint d x).val = d+x := min_eq_left (by omega)

private theorem tinyExtend {d : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i : Fin (10-d), f i.val < 10-d)
    (hi : ∀ i j : Fin (10-d), f i.val = f j.val → i = j) :
    ∃ π : Equiv.Perm (Fin 11), (∀ i : Fin 11, i.val < d ∨ i.val = 10 → π i = i) ∧
      ∀ i : Fin 11, d ≤ i.val → i.val < 10 → π i = tinyPoint d (f (i.val-d)) := by
  let g (i : Fin 11) := if d ≤ i.val ∧ i.val < 10 then tinyPoint d (f (i.val-d)) else i
  have hv (i : Fin 11) (h : d ≤ i.val ∧ i.val < 10) :
      (g i).val = d + f (i.val-d) ∧ (g i).val < 10 := by
    have hh : f (i.val-d) < 10-d := hf ⟨i.val-d, by omega⟩
    rw [show g i = tinyPoint d (f (i.val-d)) from if_pos h, tinyVal hh]
    exact ⟨rfl, by omega⟩
  have hg : Function.Injective g := by
    intro i j h
    have he := congrArg Fin.val h
    by_cases h₁ : d ≤ i.val ∧ i.val < 10
    · obtain ⟨hi₁, hi₂⟩ := hv i h₁
      by_cases h₂ : d ≤ j.val ∧ j.val < 10
      · obtain ⟨hj₁, hj₂⟩ := hv j h₂
        have h' := hi ⟨i.val-d, by omega⟩ ⟨j.val-d, by omega⟩
          (show f (i.val-d) = f (j.val-d) by omega)
        have hsub : i.val-d = j.val-d := congrArg Fin.val h'
        exact Fin.ext (by omega)
      · rw [show g j = j from if_neg h₂] at he
        omega
    · rw [show g i = i from if_neg h₁] at he
      by_cases h₂ : d ≤ j.val ∧ j.val < 10
      · obtain ⟨hj₁, hj₂⟩ := hv j h₂
        omega
      · rw [show g j = j from if_neg h₂] at he
        exact Fin.ext he
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_, ?_⟩
  · intro i hi'
    change g i = i
    exact if_neg (by omega)
  · intro i hi' hj'
    change g i = _
    exact if_pos ⟨hi', hj'⟩

theorem tiny_rep (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (d : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6)
    (hfree : ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj i k)
    (hI : ∀ i j : Fin 11, d ≤ i.val → i.val < d+4 →
      d ≤ j.val → j.val < d+4 → ¬ G.Adj i j) :
    ∃ π : Equiv.Perm (Fin 11), (∀ i : Fin 11, i.val < d ∨ i.val = 10 → π i = i) ∧
      ∃ R ∈ tinyReps d, ∀ i j : Fin 11, d ≤ i.val → i.val < 10 →
        d ≤ j.val → j.val < 10 →
        (G.Adj (π i) (π j) ↔ (R.getD (i.val-d) 0).testBit (j.val-d) = true) := by
  let E (i j : ℕ) := G.Adj (tinyPoint d i) (tinyPoint d j)
  have hI' : ∀ i j, i < 4 → j < 4 → ¬ E i j := by
    intro i j hi hj
    have h₁ := tinyVal (d:=d) (x:=i) (by omega)
    have h₂ := tinyVal (d:=d) (x:=j) (by omega)
    exact hI _ _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨a, b, e, hok, hadj⟩ := tinyNormal d hd hd' E
    (fun _ _ => G.adj_comm _ _) (fun _ => G.loopless.irrefl _)
    (fun i j k => hfree _ _ _) hI'
  let c := tinyRecord d a b e
  let f := tinyImage c
  let R := (tinyReps d).getD (c%32) []
  have hr : c%32 < (tinyReps d).length := hok.1
  have hR : R ∈ tinyReps d := List.mem_of_getElem (List.getD_eq_getElem _ [] hr).symm
  have hf (i : Fin (10-d)) : f i.val < 10-d := (hok.2 i).1
  obtain ⟨π, hfix, he⟩ := tinyExtend f hf (fun i j => ((hok.2 i).2 j).1)
  refine ⟨π, hfix, R, hR, ?_⟩
  intro i j hi hi' hj hj'
  let x : Fin (10-d) := ⟨i.val-d, by omega⟩
  let y : Fin (10-d) := ⟨j.val-d, by omega⟩
  rw [he i hi hi', he j hj hj']
  change E (f x.val) (f y.val) ↔ (R.getD x.val 0).testBit y.val = true
  rw [hadj _ _ (hf x) (hf y)]
  exact Iff.of_eq (congrArg (fun w : Bool => w = true) (((hok.2 x).2 y).2))

/-- The ordered sum of a symmetric weight with zero diagonal counts
each unordered pair twice. -/
private lemma even_ordered {V : Type} [Fintype V] (f : V → V → ℕ)
    (hs : ∀ x y, f x y = f y x) (hz : ∀ x, f x x = 0) :
    Even (∑ x : V, ∑ y : V, f x y) := by
  let e := Fintype.equivFin V
  let g (x y : V) := if e x < e y then f x y else 0
  have split (x y : V) : f x y = g x y + g y x := by
    rcases lt_trichotomy (e x) (e y) with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · have he := e.injective h
      subst y
      simp [g,hz]
    · simp [g,h,not_lt.mpr h.le,hs y x]
  refine ⟨∑ x : V, ∑ y : V, g x y, ?_⟩
  simp only [split, sum_add_distrib]
  exact congrArg (_ + ·) (sum_comm (f := fun x y => g y x))

/-- Each cut's internal edge loss is charged once per neighbourhood.
This turns a bound for one neighbourhood into an average cut bound. -/
private lemma cut_sum {A V : Type} [Fintype A] (hA : Fintype.card A = 11)
    (f : V → ℕ) (g : V → A → ℕ) (Ws : List V) :
    (∑ a : A, (Ws.map fun w => f w + 22*g w a).sum) =
      11 * (Ws.map fun w => f w + 2 * ∑ a : A, g w a).sum := by
  induction Ws with
  | nil => simp
  | cons w Ws ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih, sum_const,
      card_univ,hA,smul_eq_mul,← mul_sum]
    ring

private lemma cut_pigeonhole {A V : Type} [Fintype A]
    (hA : Fintype.card A = 11) (f : V → ℕ) (g : V → A → ℕ) (Ws : List V)
    (hall : ∀ a : A, (Ws.map fun w => f w + 22*g w a).sum < 40*Ws.length) :
    ∃ w : V, f w + 2 * ∑ a : A, g w a < 40 := by
  have hpos : 0 < Fintype.card A := by omega
  let : Nonempty A := Fintype.card_pos_iff.mp hpos
  have bound : (∑ a : A, (Ws.map fun w => f w + 22*g w a).sum) <
      ∑ _a : A, 40*Ws.length :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ => hall a
  rw [cut_sum hA f g, sum_const, card_univ, hA, smul_eq_mul] at bound
  by_contra! h
  have lower (L : List V) : 40 * L.length ≤ (L.map fun w => f w + 2 * ∑ a : A, g w a).sum := by
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      have := h w
      omega
  exact bound.not_ge (Nat.mul_le_mul_left _ (lower Ws))

theorem cuts_enough {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : A → Finset V)
    (hA : Fintype.card A = 11)
    (hI : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ G.Adj x y)
    (hs : ∀ a, 5 ≤ (T a).card ∧ (T a).card ≤ 7)
    (Ws : List (Finset V))
    (all : ∀ t : Finset V, 5 ≤ t.card → t.card ≤ 7 →
      (∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) →
      (Ws.map fun W => (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
        22 * min (W ∩ t).card (1+(t \ W).card)).sum < 40 * Ws.length) :
    ∃ W : Finset V, (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
      2 * ∑ a : A, min (W ∩ T a).card (1 + (T a \ W).card) ≤ (38 : ℕ) := by
  let c (W : Finset V) (x y : V) : ℕ :=
    if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0
  let f (W : Finset V) := ∑ x : V, ∑ y : V, c W x y
  let g (W : Finset V) (a : A) := min (W ∩ T a).card (1 + (T a \ W).card)
  obtain ⟨W,hW⟩ := cut_pigeonhole hA f g Ws
    (fun a => all (T a) (hs a).1 (hs a).2 (hI a))
  have symm (x y : V) : c W x y = c W y x := by
    unfold c
    by_cases h : G.Adj x y ∧ (x ∈ W ↔ y ∈ W)
    · rw [if_pos h,if_pos (show G.Adj y x ∧ (y ∈ W ↔ x ∈ W) from ⟨h.1.symm,h.2.symm⟩)]
    · rw [if_neg h,if_neg (show ¬(G.Adj y x ∧ (y ∈ W ↔ x ∈ W)) from
        fun h' => h ⟨h'.1.symm,h'.2.symm⟩)]
  have he : Even (f W) := even_ordered (c W) symm (fun x => by simp [c])
  obtain ⟨m,hm⟩ := he
  refine ⟨W,?_⟩
  change f W + 2 * ∑ a : A, g W a ≤ 38
  omega

private def bits211 {V : Type} [Fintype V] (e : Fin 11 ≃ V) (m : ℕ) : Finset V :=
  Finset.univ.filter fun x => m.testBit (e.symm x).val

private lemma in_bits211 {V : Type} [Fintype V] (e : Fin 11 ≃ V) (m : ℕ) (x : V) :
    x ∈ bits211 e m ↔ m.testBit (e.symm x).val = true := by
  simp [bits211]

private lemma cover_bits211 {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin 11 ≃ V) (t : Finset V) : ∃ m < 2^11, bits211 e m = t := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0,by decide,?_⟩
    ext x
    simp [in_bits211]
  | @insert x t h ih =>
    obtain ⟨m,hm,rfl⟩ := ih
    refine ⟨2^(e.symm x).val ||| m, Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (e.symm x).isLt) hm,?_⟩
    ext y
    simp only [in_bits211, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, mem_insert, Fin.val_inj, Equiv.apply_eq_iff_eq]
    rw [eq_comm (a := x)]

private lemma card_bits211 {V : Type} [Fintype V] (e : Fin 11 ≃ V) (m : ℕ) :
    (bits211 e m).card = pop 11 m := by
  unfold pop
  apply card_bij (fun x _ => (e.symm x).val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (e.symm x).isLt,(in_bits211 _ _ _).mp hx⟩
  · intro x hx y hy h
    exact e.symm.injective (Fin.ext h)
  · intro j hj
    obtain ⟨hl,ht⟩ := mem_filter.mp hj
    let i : Fin 11 := ⟨j,mem_range.mp hl⟩
    refine ⟨e i,(in_bits211 _ _ _).mpr ?_,?_⟩
    · rw [e.symm_apply_apply]
      exact ht
    · rw [e.symm_apply_apply]

private lemma inter_bits211 {V : Type} [Fintype V] [DecidableEq V] (e : Fin 11 ≃ V) (t w : ℕ) :
    bits211 e w ∩ bits211 e t = bits211 e (t &&& w) := by
  ext i
  simp only [mem_inter, in_bits211, Nat.testBit_and, Bool.and_eq_true]
  exact and_comm

private lemma mono_bits211 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (H L : List ℕ) (e : Fin 11 ≃ V)
    (hr : ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true) (w : ℕ) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ bits211 e w ↔ y ∈ bits211 e w)
      then 1 else 0) = mono d H L w := by
  unfold mono
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i hi
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro j hj
  simp only [hr, in_bits211, e.symm_apply_apply]
  cases w.testBit i.val <;> cases w.testBit j.val <;> simp

private lemma penalty_bits211 {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin 11 ≃ V) (t w : ℕ) :
    min (bits211 e w ∩ bits211 e t).card (1+(bits211 e t \ bits211 e w).card) =
      penalty t w := by
  rw [card_sdiff, inter_bits211, card_bits211, card_bits211]
  rfl

/-- Translate a list of winning masks into cuts of the actual graph. -/
theorem wins_transfer {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : A → Finset V)
    (hA : Fintype.card A = 11)
    (hI : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ G.Adj x y)
    (hs : ∀ a, 5 ≤ (T a).card ∧ (T a).card ≤ 7)
    (d : ℕ) (H L : List ℕ) (e : Fin 11 ≃ V)
    (hr : ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true)
    (hw : wins d H L) :
    ∃ W : Finset V, (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
      2 * ∑ a : A, min (W ∩ T a).card (1 + (T a \ W).card) ≤ (38 : ℕ) := by
  obtain ⟨Ws,hWs⟩ := hw
  refine cuts_enough G T hA hI hs (Ws.map (bits211 e)) ?_
  intro S h5 h7 hind
  obtain ⟨t,ht,rfl⟩ := cover_bits211 e S
  rw [card_bits211] at h5 h7
  have hi : independent d H L t := by
    intro i j hti htj
    have hni : ¬ G.Adj (e i) (e j) := hind (e i) (by simpa [in_bits211] using hti)
      (e j) (by simpa [in_bits211] using htj)
    simpa [hr] using hni
  rw [List.length_map,List.map_map]
  refine lt_of_eq_of_lt ?_ (hWs t ht h5 h7 hi)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply, mono_bits211 G d H L e hr, penalty_bits211]

private lemma rowCosts_eq (d w i : ℕ) (L : List ℕ) :
    rowCosts d w i L =
      ∑ j ∈ range L.length, rowCost d w (i+j) (L.getD j 0) := by
  induction L generalizing i with
  | nil => simp [rowCosts]
  | cons a L ih =>
    rw [rowCosts, ih, List.length_cons, sum_range_succ', add_comm]
    simp [List.getD,Nat.add_assoc,Nat.add_comm 1]

private lemma row_pop (d w i a : ℕ) :
    (∑ j ∈ range (10-d), if a.testBit j = true ∧ w.testBit i = w.testBit (d+j)
      then 1 else 0) =
    (if w.testBit i then pop (10-d) (a &&& (w >>> d))
      else pop (10-d) a - pop (10-d) (a &&& (w >>> d))) := by
  cases h : w.testBit i with
  | true =>
    simp only [pop,card_filter,Nat.testBit_and,Nat.testBit_shiftRight]
    apply sum_congr rfl
    intro j _
    cases a.testBit j <;> cases w.testBit (d+j) <;> simp
  | false =>
    rw [if_neg (by decide)]
    apply Nat.eq_sub_of_add_eq
    simp only [pop,card_filter,← sum_add_distrib,Nat.testBit_and,Nat.testBit_shiftRight]
    apply sum_congr rfl
    intro j _
    cases a.testBit j <;> cases w.testBit (d+j) <;> simp

private def monoAt (d : ℕ) (H L : List ℕ) (w i j : ℕ) : ℕ :=
  if rel d H L i j = true ∧ w.testBit i = w.testBit j then 1 else 0

private lemma mono_row (d : ℕ) (H L : List ℕ) (w i : ℕ) (hd : d ≤ 10) (hi : i < d) :
    (∑ j : Fin 11, monoAt d H L w i j.val) = rowCost d w i (L.getD i 0) := by
  rw [split_sum d hd (monoAt d H L w i)]
  have left : (∑ j ∈ range d, monoAt d H L w i j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [monoAt,rel,hi,mem_range.mp hj]
  have middle : (∑ j ∈ range (10-d), monoAt d H L w i (d+j)) =
      (∑ j ∈ range (10-d), if (L.getD i 0).testBit j = true ∧
        w.testBit i = w.testBit (d+j) then 1 else 0) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp [monoAt,rel,hi,show d+j ≠ 10 by omega]
  rw [left,zero_add,middle,row_pop,add_comm]
  unfold rowCost
  simp [monoAt,rel,hi,not_lt.mpr hd]

private lemma row_sum (d : ℕ) (H L : List ℕ) (w : ℕ) (hd : d ≤ 10) (hL : L.length = d) :
    (∑ i : Fin 11, ∑ j : Fin 11, if i.val < d then monoAt d H L w i.val j.val else 0) =
      rowCosts d w 0 L := by
  let f (i : ℕ) := ∑ j : Fin 11, if i < d then monoAt d H L w i j.val else 0
  rw [split_sum d hd f]
  have hz (i : ℕ) (hi : d ≤ i) : f i = 0 := by simp [f,not_lt.mpr hi]
  have hmid : (∑ i ∈ range (10-d), f (d+i)) = 0 :=
    sum_eq_zero (fun i _ => hz (d+i) (Nat.le_add_right _ _))
  rw [hmid,hz 10 hd,add_zero,add_zero,rowCosts_eq,hL]
  apply sum_congr rfl
  intro i hi
  simp only [f,if_pos (mem_range.mp hi),zero_add]
  exact mono_row d H L w i hd (mem_range.mp hi)

theorem mono_fast {d : ℕ} (H L : List ℕ) (w : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6)
    (hL : L.length = d) : mono d H L w = internal d H w + 2 * rowCosts d w 0 L := by
  let c (i j : Fin 11) := if i.val < d then monoAt d H L w i.val j.val else 0
  let b (i j : Fin 11) := if d ≤ i.val ∧ d ≤ j.val ∧ rel d H [] i.val j.val = true ∧
    w.testBit i.val = w.testBit j.val then 1 else 0
  have split (i j : Fin 11) :
      monoAt d H L w i.val j.val = b i j + c i j + c j i := by
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp [c,b,monoAt,rel,hi,hj,not_le.mpr hi]
    · simp [c,b,hi,hj,not_le.mpr hi]
    · simp [c,b,monoAt,rel,hi,hj,le_of_not_gt hi,not_le.mpr hj,eq_comm (a := w.testBit j.val)]
    · simp [c,b,monoAt,rel,hi,hj,le_of_not_gt hi,le_of_not_gt hj]
  have hc : (∑ i : Fin 11, ∑ j : Fin 11, c i j) = rowCosts d w 0 L :=
    row_sum d H L w (by omega) hL
  change (∑ i : Fin 11, ∑ j : Fin 11, monoAt d H L w i.val j.val) =
    (∑ i : Fin 11, ∑ j : Fin 11, b i j) + 2 * rowCosts d w 0 L
  simp only [split,sum_add_distrib]
  rw [sum_comm (f := fun i j => c j i), hc, two_mul, add_assoc]

/-- Four bits per entry, indexed by a six-bit mask. -/
def popTable (a : ℕ) : ℕ := (45832594422234749298105850410103375650784739062395034443511311641156132086032 >>> (4*a)) % 16

def fastPop (m a : ℕ) : ℕ :=
  let b := a % (2^m)
  if m ≤ 6 then popTable b else popTable (b%64) + popTable (b >>> 6)

def fastEqual (m row mask : ℕ) (b : Bool) : ℕ :=
  let v := fastPop m (row &&& mask)
  if b then v else fastPop m row - v

def fastRows (d w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: L =>
    let b := w.testBit i
    (if b = w.testBit 10 then 1 else 0) +
      fastEqual (10-d) a (w >>> d) b + fastRows d w (i+1) L

def fastInternalAux (d : ℕ) (H : List ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => fastInternalAux d H w i +
      fastEqual (10-d) (H.getD i 0) (w >>> d) (w.testBit (d+i))

def fastInternal (d : ℕ) (H : List ℕ) (w : ℕ) : ℕ :=
  fastInternalAux d H w (10-d)

def fastMono (d : ℕ) (H L : List ℕ) (w : ℕ) : ℕ :=
  fastInternal d H w + 2 * fastRows d w 0 L

private lemma popTable_eq (a : ℕ) (ha : a < 64) : popTable a = pop 6 a := by
  have check : ∀ i : Fin 64, popTable i.val = pop 6 i.val := by decide +kernel
  exact check ⟨a,ha⟩

private lemma pop_mod (a n m : ℕ) (hn : n ≤ m) : pop m (a % 2^n) = pop n a := by
  unfold pop
  congr 1
  ext i
  simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hn,h⟩⟩

private lemma pop_chunks (a : ℕ) : pop 6 (a%64) + pop 6 (a >>> 6) = pop 12 a := by
  rw [show pop 6 (a % 64) = pop 6 a from pop_mod a 6 6 le_rfl]
  simp only [pop,card_filter,Nat.testBit_shiftRight]
  exact (sum_range_add (fun i => if a.testBit i then (1:ℕ) else 0) 6 6).symm

theorem fastPop_eq {m : ℕ} (a : ℕ) (hm : m ≤ 11) : fastPop m a = pop m a := by
  have h := Nat.mod_lt a (by positivity : 0 < 2^m)
  unfold fastPop
  split_ifs with h6
  · rw [popTable_eq _ (h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h6))]
    exact pop_mod _ _ _ h6
  · have hb : (a % 2^m) >>> 6 < 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr
        (h.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (by decide)))
    change popTable ((a % 2^m) % 64) + popTable ((a % 2^m) >>> 6) = _
    rw [popTable_eq _ (Nat.mod_lt _ (by decide)), popTable_eq _ hb, pop_chunks]
    exact pop_mod _ _ _ (by omega)

private lemma fastEqual_eq (d a w i : ℕ) :
    fastEqual (10-d) a (w >>> d) (w.testBit i) =
      ∑ j ∈ range (10-d), if a.testBit j = true ∧ w.testBit i = w.testBit (d+j)
        then 1 else 0 := by
  rw [row_pop]
  simp only [fastEqual,fastPop_eq _ (by omega : 10-d ≤ 11)]

private lemma fastRows_eq (d w i : ℕ) (L : List ℕ) : fastRows d w i L = rowCosts d w i L := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih =>
    simp only [fastRows,rowCosts,ih,fastEqual,rowCost,fastPop_eq _ (by omega : 10-d ≤ 11)]

private lemma fastAux_eq (d : ℕ) (H : List ℕ) (w n : ℕ) :
    fastInternalAux d H w n =
      ∑ i ∈ range n, fastEqual (10-d) (H.getD i 0) (w >>> d) (w.testBit (d+i)) := by
  induction n with
  | zero => simp [fastInternalAux]
  | succ n ih => rw [fastInternalAux, ih, sum_range_succ]

private lemma middle_sum {d : ℕ} (hd : d ≤ 10) (f : ℕ → ℕ)
    (hl : ∀ i < d, f i = 0) (ht : f 10 = 0) :
    (∑ i : Fin 11, f i.val) = ∑ i ∈ range (10-d), f (d+i) := by
  have he : (∑ i ∈ range d, f i) = 0 := sum_eq_zero fun i hi => hl i (mem_range.mp hi)
  rw [split_sum d hd f,he,ht,add_zero,zero_add]

theorem fastInternal_eq {d : ℕ} (H : List ℕ) (w : ℕ) (hd : d ≤ 10) :
    fastInternal d H w = internal d H w := by
  let c (i j : ℕ) := if d ≤ i ∧ d ≤ j ∧ rel d H [] i j = true ∧
    w.testBit i = w.testBit j then 1 else 0
  have rows (i : ℕ) : (∑ j : Fin 11, c i j.val) =
      ∑ j ∈ range (10-d), c i (d+j) := by
    refine middle_sum hd (c i) (fun j hj => ?_) ?_
    · simp [c,not_le.mpr hj]
    · by_cases hi : i < d
      · simp [c,not_le.mpr hi]
      · simp [c,rel,hi,not_lt.mpr hd]
  symm
  calc
    _ = ∑ i ∈ range (10-d), ∑ j : Fin 11, c (d+i) j.val := by
      refine middle_sum hd (fun i => ∑ j : Fin 11, c i j.val) (fun i hi => ?_) ?_
      · simp [c,not_le.mpr hi]
      · apply sum_eq_zero
        intro j hj
        by_cases hl : j.val < d
        · simp [c,not_le.mpr hl]
        · simp [c,rel,hl,not_lt.mpr hd]
    _ = fastInternal d H w := by
      unfold fastInternal
      rw [fastAux_eq]
      apply sum_congr rfl
      intro i hi
      rw [rows,fastEqual_eq]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hi
      have := mem_range.mp hj
      simp [c,rel,show d+i ≠ 10 by omega,show d+j ≠ 10 by omega]

theorem fastMono_eq {d : ℕ} (H L : List ℕ) (w : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6)
    (hL : L.length = d) : fastMono d H L w = mono d H L w := by
  rw [mono_fast H L w hd hd' hL,fastMono,fastInternal_eq H w (by omega),fastRows_eq]

-- Bit t marks a subset of the eleven vertices.
private def tinyAll : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def tinyPop : ℕ := 0x101170117177f0117177f177f7ffe0117177f177f7ffe177f7ffe7ffefee80117177f177f7ffe177f7ffe7ffefee8177f7ffe7ffefee87ffefee8fee8e8800117177f177f7ffe177f7ffe7ffefee8177f7ffe7ffefee87ffefee8fee8e880177f7ffe7ffefee87ffefee8fee8e8807ffefee8fee8e880fee8e880e88080000117177f177f7ffe177f7ffe7ffefee8177f7ffe7ffefee87ffefee8fee8e880177f7ffe7ffefee87ffefee8fee8e8807ffefee8fee8e880fee8e880e8808000177f7ffe7ffefee87ffefee8fee8e8807ffefee8fee8e880fee8e880e88080007ffefee8fee8e880fee8e880e8808000fee8e880e8808000e880800080000000
private def tinyMissing : ℕ → ℕ
  | 0 => 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
  | 1 => 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0

private def tinyNoBits (d a : ℕ) : ℕ → ℕ
  | 0 => tinyAll
  | k+1 => if a.testBit k then tinyNoBits d a k &&& tinyMissing (d+k) else tinyNoBits d a k

private def tinyRows (d offset z : ℕ) (rows : List ℕ) : ℕ → ℕ
  | 0 => tinyPop
  | k+1 => tinyRows d offset z rows k &&&
      (tinyMissing (offset+k) ||| (z &&& tinyNoBits d (rows.getD k 0) (10-d)))

def tinyMask (d : ℕ) (H L : List ℕ) : ℕ :=
  tinyRows d d tinyAll H (10-d) &&& tinyRows d 0 (tinyMissing 10) L d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem tinyMissingTest : ∀ t : Fin 2048, ∀ i : Fin 11,
    (tinyMissing i).testBit t = !(t.val.testBit i) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem tinyPopTest : ∀ t : Fin 2048, 5 ≤ pop 11 t →
    pop 11 t ≤ 7 → tinyPop.testBit t = true := by decide +kernel

private theorem tinyAllTest {t : ℕ} (ht : t < 2048) : tinyAll.testBit t = true := by
  have he : tinyAll = 2^2048-1 := by decide +kernel
  rw [he, Nat.testBit_two_pow_sub_one]
  simpa

private theorem tinyNoBits_true {d a n t : ℕ} (ht : t < 2048) (hn : d+n ≤ 11)
    (h : ∀ j < n, t.testBit (d+j) = true → a.testBit j = false) :
    (tinyNoBits d a n).testBit t = true := by
  induction n with
  | zero => exact tinyAllTest ht
  | succ k ih =>
    have h' := ih (by omega) (fun j hj => h j (by omega))
    rw [tinyNoBits]
    split
    · rename_i hbit
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨h', ?_⟩
      have hh : (tinyMissing (d+k)).testBit t = !(t.testBit (d+k)) :=
        tinyMissingTest ⟨t,ht⟩ ⟨d+k,by omega⟩
      rw [hh]
      cases he : t.testBit (d+k) with
      | false => rfl
      | true =>
        have hc := h k (by omega) he
        simp [hc] at hbit
    · exact h'

private theorem tinyRows_true {d o z n t : ℕ} {rows : List ℕ}
    (ht : t < 2048) (hpop : tinyPop.testBit t = true) (hn : o+n ≤ 11) (hd : d ≤ 10)
    (hz : ∀ i < n, t.testBit (o+i) = true → z.testBit t = true)
    (h : ∀ i < n, ∀ j < 10-d, t.testBit (o+i) = true → t.testBit (d+j) = true →
      (rows.getD i 0).testBit j = false) :
    (tinyRows d o z rows n).testBit t = true := by
  induction n with
  | zero => exact hpop
  | succ k ih =>
    have h' := ih (by omega) (fun i hi => hz i (by omega)) (fun i hi => h i (by omega))
    rw [tinyRows, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true]
    refine ⟨h', ?_⟩
    cases he : t.testBit (o+k) with
    | false =>
      left
      have hh : (tinyMissing (o+k)).testBit t = !(t.testBit (o+k)) :=
        tinyMissingTest ⟨t,ht⟩ ⟨o+k,by omega⟩
      rw [hh, he]
      rfl
    | true =>
      right
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hz k (by omega) he,
        tinyNoBits_true ht (by omega) (fun j hj => h k (by omega) j hj he)⟩

theorem tinyMask_true {d : ℕ} {H L : List ℕ} {t : ℕ}
    (hd : 4 ≤ d) (hd' : d ≤ 6) (ht : t < 2048) (hs : 5 ≤ pop 11 t) (hs' : pop 11 t ≤ 7)
    (h : independent d H L t) : (tinyMask d H L).testBit t = true := by
  have ht' : tinyPop.testBit t = true := tinyPopTest ⟨t,ht⟩ hs hs'
  have hind (i j : ℕ) (hi : i < 11) (hj : j < 11)
      (hx : t.testBit i = true) (hy : t.testBit j = true) : rel d H L i j = false :=
    h ⟨i,hi⟩ ⟨j,hj⟩ hx hy
  rw [tinyMask, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · refine tinyRows_true ht ht' (by omega) (by omega) (fun _ _ _ => tinyAllTest ht) ?_
    intro i hi j hj hx hy
    have hh := hind (d+i) (d+j) (by omega) (by omega) hx hy
    simpa only [rel, if_neg (by omega : ¬d+i < d), if_neg (by omega : ¬d+j < d),
      if_neg (by omega : ¬ (d+i = 10 ∨ d+j = 10)), Nat.add_sub_cancel_left] using hh
  · refine tinyRows_true ht ht' (by omega) (by omega) ?_ ?_
    · intro i hi hx
      rw [zero_add] at hx
      have hh : (tinyMissing 10).testBit t = !(t.testBit 10) :=
        tinyMissingTest ⟨t,ht⟩ ⟨10,by decide⟩
      rw [hh]
      cases hy : t.testBit 10 with
      | false => rfl
      | true =>
        have hbad := hind i 10 (by omega) (by decide) hx hy
        simp [rel, hi, show ¬10 < d by omega] at hbad
    · intro i hi j hj hx hy
      rw [zero_add] at hx
      have hh := hind i (d+j) (by omega) (by omega) hx hy
      simpa only [rel, if_pos hi, if_neg (by omega : ¬d+j < d),
        if_neg (by omega : ¬d+j = 10), Nat.add_sub_cancel_left] using hh

def fastKey (d a : ℕ) : ℕ := fastPop (10-d) a * 64 + a

theorem fastKey_eq (d a : ℕ) : fastKey d a = key d a := by
  simp only [fastKey, key, fastPop_eq _ (by omega : 10 - d ≤ 11)]

private def rowOrder : List ℕ :=
  [63, 62, 61, 59, 55, 47, 31, 60, 58, 57, 54, 53, 51, 46, 45, 43,
   39, 30, 29, 27, 23, 15, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35,
   28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 48, 40, 36, 34, 33, 24,
   20, 18, 17, 12, 10, 9, 6, 5, 3, 32, 16, 8, 4, 2, 1, 0]

def rows (d : ℕ) (H : List ℕ) : List ℕ :=
  rowOrder.filter (fun a =>
    decide (a < 2^(10-d)) && decide (fastPop (10-d) a < d) &&
      (List.range (10-d)).all (fun i => !(a.testBit i) || ((a &&& H.getD i 0) == 0)))

theorem fits_rows {d : ℕ} {H L : List ℕ} (hd : 4 ≤ d) (hf : fits d H L) :
    ∀ a ∈ L, a ∈ rows d H := by
  have hh : ∀ a : Fin 64, a.val ∈ rowOrder := by decide +kernel
  have h6 : 10 - d ≤ 6 := by omega
  intro a ha
  obtain ⟨hb,hk,hm⟩ := hf.2.1 a ha
  simp only [rows, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, fastPop_eq _ (h6.trans (by decide : 6 ≤ 11)), List.all_eq_true]
  have ha64 : a < 64 := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h6)
  refine ⟨hh ⟨a,ha64⟩, ⟨hb, hk⟩, ?_⟩
  intro i hi
  cases hbit : a.testBit i with
  | false => rfl
  | true => simp only [hm i hi hbit]; rfl

def colsOk (d : ℕ) (H L : List ℕ) : Prop :=
  ∀ i j : Fin (10-d), i < j → H.getD i.val 0 = H.getD j.val 0 →
    (∑ k : Fin d, if (L.getD k.val 0).testBit i.val then 2^(d-1-k.val) else 0) ≤
    (∑ k : Fin d, if (L.getD k.val 0).testBit j.val then 2^(d-1-k.val) else (0:ℕ))

def lexBits (i j : ℕ) : List ℕ → Bool
  | [] => true
  | a :: L => if a.testBit i = a.testBit j then lexBits i j L else a.testBit j

private def colNumber (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => (if a.testBit i then 2^L.length else 0) + colNumber i L

private theorem colNumber_lt (i : ℕ) (L : List ℕ) : colNumber i L < 2 ^ L.length := by
  induction L with
  | nil => simp [colNumber]
  | cons a L ih =>
    rw [colNumber, List.length_cons, pow_succ]
    split <;> omega

private theorem colNumber_index (i : ℕ) (L : List ℕ) (d : ℕ) (hl : L.length = d) :
    colNumber i L =
    ∑ k : Fin d, if (L.getD k.val 0).testBit i then 2^(d-1-k.val) else 0 := by
  subst d
  induction L with
  | nil => simp [colNumber]
  | cons a L ih =>
    rw [colNumber, List.length_cons, Fin.sum_univ_succ, ih]
    simp [List.getD, Nat.sub_sub, Nat.add_comm]

private theorem lexBits_of_le (i j : ℕ) (L xs : List ℕ)
    (h : colNumber i (L++xs) ≤ colNumber j (L++xs)) : lexBits i j L = true := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.cons_append, colNumber, colNumber] at h
    rw [lexBits]
    split
    · rename_i he
      rw [he] at h
      exact ih (Nat.le_of_add_le_add_left h)
    · rename_i he
      have hh := colNumber_lt j (L++xs)
      rw [List.length_append] at hh
      cases ei : a.testBit i <;> cases ej : a.testBit j <;> simp [ei,ej] at he h ⊢
      omega

private def tieStart (H : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tieStart H i ||| (if H.getD i 0 = H.getD (i+1) 0 then 2^i else 0)

private def tieWalk : ℕ → List ℕ → Bool
  | _, [] => true
  | m, a :: L =>
    m == 0 || (((m &&& a) &&& (a >>> 1)) == (m &&& a) &&
      tieWalk (m ^^^ (m &&& (a ^^^ (a >>> 1)))) L)

def colTest (d : ℕ) (H L : List ℕ) : Bool := tieWalk (tieStart H (9-d)) L

private theorem tieStart_spec {H : List ℕ} {n i : ℕ}
    (h : (tieStart H n).testBit i = true) : i < n ∧ H.getD i 0 = H.getD (i+1) 0 := by
  induction n with
  | zero => simp [tieStart] at h
  | succ n ih =>
    rw [tieStart, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hh|hh
    · exact ⟨(ih hh).1.trans (Nat.lt_succ_self n), (ih hh).2⟩
    · split at hh
      · rename_i he
        have hni : n = i := by simpa [Nat.testBit_two_pow, eq_comm] using hh
        subst i
        exact ⟨Nat.lt_succ_self _, he⟩
      · simp at hh

private theorem tieWalk_true (m : ℕ) (L : List ℕ)
    (h : ∀ i, m.testBit i = true → lexBits i (i+1) L = true) : tieWalk m L = true := by
  induction L generalizing m with
  | nil => rfl
  | cons a L ih =>
    rw [tieWalk, Bool.or_eq_true]
    right
    rw [Bool.and_eq_true, beq_iff_eq]
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i]
      cases hm : m.testBit i with
      | false => rfl
      | true =>
        have hb := h i hm
        cases hi : a.testBit i <;> cases hj : a.testBit (i+1) <;>
          simp [lexBits,hi,hj] at hb ⊢
    · apply ih
      intro i hi
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
          Nat.add_comm 1 i] at hi
      cases hm : m.testBit i with
      | false => simp [hm] at hi
      | true =>
        have hb := h i hm
        cases hx : a.testBit i <;> cases hy : a.testBit (i+1) <;>
          simp [lexBits,hm,hx,hy] at hi hb ⊢ <;> exact hb

theorem colTest_ok {d : ℕ} {H L xs : List ℕ} (h : colsOk d H (L++xs))
    (hl : (L++xs).length = d) : colTest d H L = true := by
  apply tieWalk_true
  intro i hi
  obtain ⟨hi', he⟩ := tieStart_spec hi
  apply lexBits_of_le i (i+1) L xs
  rw [colNumber_index i _ d hl, colNumber_index (i+1) _ d hl]
  exact h ⟨i, by omega⟩ ⟨i+1,by omega⟩ (Nat.lt_succ_self _) he

def goodMask (Ws : List ℕ) (cap M : ℕ) : Prop :=
  ∀ t < 2048, 5 ≤ pop 11 t → pop 11 t ≤ 7 → M.testBit t = false →
    (Ws.map (penalty t)).sum ≤ cap

def safeRow (d : ℕ) (H L Ws : List ℕ) (cap M : ℕ) : Bool :=
  ((tinyMask d H L &&& M) == 0) &&
    decide ((Ws.map (fastMono d H L)).sum + 22*cap < 40*Ws.length)

private lemma score_sum {d : ℕ} (H L Ws : List ℕ) (t : ℕ)
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hL : L.length = d) :
    (Ws.map (fun w => mono d H L w + 22 * penalty t w)).sum =
      (Ws.map (fastMono d H L)).sum + 22*(Ws.map (penalty t)).sum := by
  induction Ws with
  | nil => simp
  | cons w Ws ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
      ih,fastMono_eq H L w hd hd' hL]
    ring

theorem wins_of_safeRow {d : ℕ} {H L Ws : List ℕ} {cap M : ℕ}
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hL : L.length = d)
    (hm : goodMask Ws cap M) (hr : safeRow d H L Ws cap M = true) : wins d H L := by
  simp only [safeRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  refine ⟨Ws,?_⟩
  intro t ht hs hs' hi
  have hh := congrArg (fun m : ℕ => m.testBit t) hr.1
  simp only [Nat.testBit_and,tinyMask_true hd hd' ht hs hs' hi,
    Bool.true_and,Nat.zero_testBit] at hh
  rw [score_sum H L Ws t hd hd' hL]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 22
    (hm t ht hs hs' hh)) _) hr.2

/-- Simultaneous threshold tests on all 2048 masks. A new selected bit
can either be ignored or used to satisfy one unit of the threshold. -/
private def maskCount (w : ℕ) (b : Bool) : ℕ → ℕ → ℕ
  | _, 0 => tinyAll
  | 0, _+1 => 0
  | i+1, j+1 =>
    if w.testBit i = b then
      maskCount w b i (j+1) ||| ((tinyAll ^^^ tinyMissing i) &&& maskCount w b i j)
    else maskCount w b i (j+1)

private def oneMask (w k : ℕ) : ℕ :=
  maskCount w true 11 k &&& maskCount w false 11 (k-1)

private def maskAny (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => maskAny f i ||| f (i+1)

def overMask : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then tinyAll else 0
  | [w], k => oneMask w k
  | w :: v :: Ws, k =>
    maskAny (fun i => oneMask w i &&& overMask (v :: Ws) (k-i)) k

def maskVerified (Ws : List ℕ) (cap M : ℕ) : Bool := overMask Ws (cap+1) == M

private def sideCount (t w : ℕ) (b : Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if t.testBit i = true ∧ w.testBit i = b then 1 else 0

private lemma side_selected (t w : ℕ) :
    sideCount t w true 11 = pop 11 (t &&& w) := by
  simp only [sideCount,pop,card_filter,Nat.testBit_and,Bool.and_eq_true]

private lemma side_total (t w : ℕ) :
    sideCount t w false 11 + sideCount t w true 11 = pop 11 t := by
  simp only [sideCount,pop,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases t.testBit i <;> cases w.testBit i <;> simp

private lemma maskCount_hit {t w n k : ℕ} {b : Bool} (ht : t < 2048) (hn : n ≤ 11)
    (hk : k ≤ sideCount t w b n) : (maskCount w b n k).testBit t = true := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa [sideCount] using hk
    subst k
    rw [maskCount]
    exact tinyAllTest ht
  | succ n ih =>
    cases k with
    | zero =>
      rw [maskCount]
      exact tinyAllTest ht
    | succ k =>
      have he : sideCount t w b (n+1) = sideCount t w b n +
          (if t.testBit n = true ∧ w.testBit n = b then 1 else 0) := by
        unfold sideCount; rw [sum_range_succ]
      rw [he] at hk
      rw [maskCount]
      by_cases hw : w.testBit n = b
      · rw [if_pos hw,Nat.testBit_or,Bool.or_eq_true]
        by_cases hy : k+1 ≤ sideCount t w b n
        · exact Or.inl (ih (by omega) hy)
        right
        have htn : t.testBit n = true := by
          by_contra hb
          rw [if_neg (fun h => hb h.1),add_zero] at hk
          exact hy hk
        have hmiss : (tinyMissing n).testBit t = !(t.testBit n) :=
          tinyMissingTest ⟨t,ht⟩ ⟨n,by omega⟩
        rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,tinyAllTest ht,hmiss,htn]
        exact ⟨rfl,ih (by omega) (by split_ifs at hk <;> omega)⟩
      · rw [if_neg hw]
        simp only [hw,and_false,if_false,add_zero] at hk
        exact ih (by omega) hk

private lemma oneMask_hit {t w k : ℕ} (ht : t < 2048) (hk : k ≤ penalty t w) :
    (oneMask w k).testBit t = true := by
  have ha := side_total t w
  have hb := side_selected t w
  unfold penalty at hk
  rw [oneMask,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨maskCount_hit ht le_rfl (by omega),maskCount_hit ht le_rfl (by omega)⟩

private lemma maskAny_hit {f : ℕ → ℕ} {i k t : ℕ} (hi : i ≤ k) (h : (f i).testBit t = true) :
    (maskAny f k).testBit t = true := by
  induction k, hi using Nat.le_induction with
  | base =>
    cases i with
    | zero => exact h
    | succ i =>
      rw [maskAny,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr h
  | succ k hk ih =>
    rw [maskAny,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inl ih

private lemma overMask_hit {Ws : List ℕ} {t k : ℕ} (ht : t < 2048)
    (hk : k ≤ (Ws.map (penalty t)).sum) : (overMask Ws k).testBit t = true := by
  induction Ws generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    rw [overMask,if_pos rfl]
    exact tinyAllTest ht
  | cons w Ws ih =>
    cases Ws with
    | nil =>
      rw [overMask]
      exact oneMask_hit ht (by simpa using hk)
    | cons v L =>
      rw [List.map_cons,List.sum_cons] at hk
      rw [overMask]
      apply maskAny_hit (min_le_left k (penalty t w))
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨oneMask_hit ht (min_le_right _ _),ih (by omega)⟩

theorem maskVerified_sound {Ws : List ℕ} {cap M : ℕ} (h : maskVerified Ws cap M = true) :
    goodMask Ws cap M := by
  intro t ht _ _ hm
  by_contra! hbad
  rw [maskVerified,beq_iff_eq] at h
  rw [← h,overMask_hit ht hbad] at hm
  contradiction

def maskSize : ℕ := 192

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def maskEntry : ℕ → List ℕ × ℕ × ℕ
  | 0 => ([2016], 1, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000)
  | 1 => ([31], 1, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000)
  | 2 => ([63], 1, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000)
  | 3 => ([1984], 1, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000)
  | 4 => ([1984, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee8000000000000000000000000000000000000000000000000)
  | 5 => ([32], 0, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000)
  | 6 => ([2032], 1, 0xfffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000fffefffefffefffefffefffefffe0000fffefffefffe0000fffe000000000000)
  | 7 => ([1952, 95], 3, 0xfffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffe00000000fffefee800000000fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffe00000000fffefee800000000fffffffefffffffefffefee8fffefee8fffffffe00000000fffefee800000000fffffffe00000000fffefee80000000000000000000000000000000000000000)
  | 8 => ([15], 1, 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee80000)
  | 9 => ([15, 31], 3, 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee800000000)
  | 10 => ([15, 1984], 3, 0xfffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fee8fee8fee8fee8e880e880e8800000e880e880e88000000000000000000000)
  | 11 => ([1952, 2016], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffe00000000fffffffefffffffefffffffefffffffefffffffe00000000fffffffe00000000fffffffe00000000fffffffe0000000000000000000000000000000000000000)
  | 12 => ([1920, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe00000000000000000000000000000000fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe00000000000000000000000000000000fffffffffffffffefffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  | 13 => ([1856, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe0000000000000000fffffffffffffffe0000000000000000fffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000)
  | 14 => ([95], 1, 0xfffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffe00000000fffefee800000000)
  | 15 => ([1984, 2016], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe0000000000000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe0000000000000000fffffffefffffffefffffffefffffffefffffffefffffffe0000000000000000fffffffefffffffe000000000000000000000000000000000000000000000000)
  | 16 => ([31, 63], 3, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee80000000000000000)
  | 17 => ([1728, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000)
  | 18 => ([15, 1952], 3, 0xfffefffefffefffefffefee8fffefee8fffefffefffefffefffefee8fffefee8fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fee8fee8e880e880fee8fee8e8800000e880e88000000000e880000000000000)
  | 19 => ([2016, 31], 3, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000fffefee8fffefee8fffefee800000000fffefee8000000000000000000000000)
  | 20 => ([47, 63], 3, 0xfffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee80000000000000000)
  | 21 => ([1888, 2016], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000fffffffe000000000000000000000000)
  | 22 => ([63, 31], 3, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee80000000000000000)
  | 23 => ([55], 1, 0xfffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8ff00fe00fe00e800)
  | 24 => ([1472, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffffffffffe000000000000000000000000000000000000000000000000)
  | 25 => ([95, 31], 3, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000fffefee800000000)
  | 26 => ([63, 47], 3, 0xfffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee80000000000000000)
  | 27 => ([1856, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffefee8fffffffefffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fee8e880fee8e8800000000000000000fee8e880000000000000000000000000)
  | 28 => ([39, 1984], 3, 0xfffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fefefefee8e8e8e8fffffffefefefee8fffffffefefefee8fffffffefefefee8fefefefee8e8e8e8fffffffefefefee8fefefefee8e8e8e8fefefefee8e8e8e8e8e8e80080808000fffffffefefefee8fffffffefefefee8fffffffefefefee8fefefefee8e8e8e8fffffffefefefee8fefefefee8e8e8e8fefefefee8e8e8e8e8e8e80080808000fffffffefefefee8fefefefee8e8e8e8fefefefee8e8e8e8e8e8e80080808000fefefefee8e8e8e8e8e8e80080808000e8e8e800808080000000000000000000)
  | 29 => ([1920, 31], 3, 0xfffffffefffffffefffffffefffefee8fffffffefffffffefffffffefffefee8fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fee8e880fee8e880fee8e8800000000000000000000000000000000000000000)
  | 30 => ([1760, 2016], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000)
  | 31 => ([59], 1, 0xffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88f0f0f0e0f0e0e080)
  | 32 => ([1824, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee800000000fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee800000000fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee800000000fee8e88000000000fee8e88000000000fee8e880000000000000000000000000)
  | 33 => ([55, 63], 3, 0xfffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e80000000000000000)
  | 34 => ([47, 31], 3, 0xfffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffefee8fee8fee8fffe000000000000)
  | 35 => ([79, 31], 3, 0xfffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffefee8fee8fee8fee8fee8fffefee8fffe0000fee8fee800000000)
  | 36 => ([1728, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffffffefffffffefffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e88000000000fffffffefffffffefffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e88000000000fffefee8fffefee8fee8e880fee8e880fee8e880fee8e8800000000000000000fffefee8fffefee8fee8e88000000000fee8e880000000000000000000000000)
  | 37 => ([31, 95], 3, 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000fffefee800000000)
  | 38 => ([1920, 47], 3, 0xfffffffffffefffefffffffefffefee8fffffffffffefffefffffffefffefee8fffffffffffefffefffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffffffefffefffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee80000e8800000fffffffffffefffefffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee80000e8800000fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee80000e8800000fee8fee8e880e880fee80000e880000000000000000000000000000000000000)
  | 39 => ([1888, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffefffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffefffffffefffffffffffffffeffffffff00000000fffffffefffffffe0000000000000000fffffffffffffffefffffffffffffffefffffffefffffffefffffffefffffffefffffffffffffffeffffffff00000000fffffffefffffffe0000000000000000fffffffffffffffeffffffff00000000fffffffefffffffe0000000000000000ffffffff00000000000000000000000000000000000000000000000000000000)
  | 40 => ([1952, 1984], 3, 0xfffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffeffffffff000000000000000000000000fffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffeffffffff000000000000000000000000fffffffffffffffefffffffefffffffeffffffff000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000)
  | 41 => ([8], 0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)
  | 42 => ([61], 1, 0xfffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0ccccccc8ccc8c880)
  | 43 => ([1472, 47], 3, 0xfffffffffffefffefffffffffffefffefffffffffffefffefffefffefee8fee8fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefffefee8fee8fee8fee8e880e880fee8fee8e880e8800000000000000000fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffefffefee8fee8fee80000e8800000fee80000e88000000000000000000000)
  | 44 => ([302], 1, 0xfffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffffffffffcfffcfffffffffffcfffcfffffffffffcfffcffffaaaafffcaaa8fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcaaa8fcc0a880)
  | 45 => ([87, 31], 3, 0xfffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8fffefee8fefee8e8fefee8e8fffefee8ff00fe00fefee8e800000000)
  | 46 => ([50], 1, 0xffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000fffaccc8ccc80000)
  | 47 => ([572], 1, 0xfffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0eeeeeeeeeeeeeee0fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000eeeeeee0eee0e000)
  | 48 => ([59, 63], 3, 0xffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee880000000000000000)
  | 49 => ([55, 31], 3, 0xfffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8fffefee8fefee8e8ff00fe0000000000)
  | 50 => ([1472, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e88000000000fffffffefffffffefffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fee8e880fee8e8800000000000000000fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e88000000000fffefee8fffefee8fee8e88000000000fee8e880000000000000000000000000)
  | 51 => ([1696, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffefee8fffffffefffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee800000000fffffffefffefee8fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee800000000fffefee8fee8e880fffefee8fee8e880fee8e88000000000fee8e88000000000fffefee8fee8e880fffefee800000000fee8e880000000000000000000000000)
  | 52 => ([1888, 159], 3, 0xfffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffe00000000fffefee8fffefee8fffefee800000000fffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffe00000000fffefee8fffefee8fffefee800000000fffffffefffffffefffffffe00000000fffefee8fffefee8fffefee800000000fffffffe000000000000000000000000fffefee8000000000000000000000000)
  | 53 => ([63, 55], 3, 0xfffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e80000000000000000)
  | 54 => ([1856, 47], 3, 0xfffffffffffefffefffffffffffefffefffffffefffefee8fffffffefffefee8fffffffffffefffefffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffffffefffefffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefffefee8fee8fee80000e8800000fffffffffffefffefffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefffefee8fee8fee80000e8800000fffefffefee8fee8fee8fee8e880e880fffefffefee8fee8fee80000e8800000fee8fee8e880e8800000000000000000fee80000e88000000000000000000000)
  | 55 => ([87], 1, 0xfffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffefeff00fe00fefee8e8fe00e800)
  | 56 => ([1984, 1952], 3, 0xfffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffeffffffff000000000000000000000000fffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffeffffffff000000000000000000000000fffffffffffffffefffffffefffffffeffffffff000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000)
  | 57 => ([1728, 47], 3, 0xfffffffffffefffefffffffffffefffefffffffffffefffefffefffefee8fee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e8800000000000000000fffefffefee8fee8fee80000e8800000fee80000e88000000000000000000000)
  | 58 => ([31, 1920], 3, 0xfffffffefffffffefffffffefffefee8fffffffefffffffefffffffefffefee8fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e88000000000fee8e880fee8e880fee8e8800000000000000000000000000000000000000000)
  | 59 => ([16], 0, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000)
  | 60 => ([48], 0, 0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000)
  | 61 => ([1072], 1, 0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000fffefffefffe0000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000fffe000000000000)
  | 62 => ([191, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee80000000000000000)
  | 63 => ([223, 95], 3, 0xfffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffe00000000fffefee800000000fffffffe00000000fffefee800000000)
  | 64 => ([1920, 55], 3, 0xfffffffffffffefefffffffefffefee8fffffffffffffefefffffffefffefee8fffffffffffffefefffffffefffefee8fffffefefefee8e8fffffefefefee8e8fffffffffffffefefffffffefffefee8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fe00e800e8008000fffffffffffffefefffffffefffefee8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fe00e800e8008000fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fe00e800e8008000fefee8e8e8e88080fe00e800e800800000000000000000000000000000000000)
  | 65 => ([1920, 127], 3, 0xfffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee800000000000000000000000000000000fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee800000000000000000000000000000000fffffffffffffffefffffffefffefee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  | 66 => ([91], 1, 0xffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffeef0f0f0e0ffeeee88f0e0e080)
  | 67 => ([3], 0, 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee)
  | 68 => ([79, 207], 3, 0xfffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffe0000fee8fee8fee80000fffefffefffe0000fee8fee8fee80000)
  | 69 => ([1], 0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
  | 70 => ([151], 1, 0xfffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefeff00fe00fefee8e8fefee8e8fefee8e8fe00e800)
  | 71 => ([52], 1, 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000ffeef0e0f0e00000)
  | 72 => ([1504, 2016], 3, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000fffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffffffefffffffefffffffe00000000fffffffe000000000000000000000000)
  | 73 => ([95, 63], 3, 0xfffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffe000000000000000000000000)
  | 74 => ([79, 1984], 3, 0xfffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffefffefffefffee880e880e8800000fee80000000000000000000000000000)
  | 75 => ([1888, 47], 3, 0xfffffffefffefffefffffffefffefffefffefffefffefee8fffefffefffefee8fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffefffee880e880fee8000000000000fffefffee88000000000000000000000)
  | 76 => ([199, 1984], 3, 0xfffffffffffffffefffffffefffefefefffffffefffefefefefefefefefefee8fffffffffffffffefffffffefffefefefffffffefffefefee8e8e8e8e8e8e8e8fffffffffffffffefffffffefffefefefffffffefffefefee8e8e8e8e8e8e8e8fffffffffffffffefefefefefefefefefefefefefefefefe8080808080808000fffffffffffffffefffffffefffefefefffffffefffefefee8e8e8e8e8e8e8e8fffffffffffffffefefefefefefefefefefefefefefefefe8080808080808000fffffffffffffffefefefefefefefefefefefefefefefefe8080808080808000ffffffffffffff00e8e8e800e8000000e8e8e800e80000000000000000000000)
  | 77 => ([223, 1984], 3, 0xfffffffffffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffffffffffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffffffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffffffffffefffffffefffffffefffffffefffffffefee8e88000000000fffffffffffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffffffffffffffefffffffefffffffefffffffefffffffefee8e88000000000fffffffffffffffefffffffefffffffefffffffefffffffefee8e88000000000ffffffff00000000000000000000000000000000000000000000000000000000)
  | 78 => ([4], 0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)
  | 79 => ([566], 1, 0xfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfcffaaffaaffaafca8fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0ffaafca8fca8c080)
  | 80 => ([15, 1888], 3, 0xfffefffefffefffefffefffefffefffefffefee8fffefee8fffefee8fffefee8fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fee8fee8e880e880e880e88000000000fee8fee8e8800000e880000000000000)
  | 81 => ([1760, 15], 3, 0xfffefffefffefffefffefffefffefffefffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8fee8fffefffefffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fffefee8fffefee8fee8fee8fffefee8fee8fee8fee8fee8e8800000fffefffefffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fffefee8fffefee8fee8fee8fffefee8fee8fee8fee8fee8e8800000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880e880e88000000000fffefee8fee8fee8fee8fee8e8800000fee8fee8e8800000e880000000000000)
  | 82 => ([15, 1760], 3, 0xfffefffefffefffefffefffefffefffefffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fee8fee8fffefffefffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fffefee8fffefee8fee8fee8fffefee8fee8fee8fee8fee8e8800000fffefffefffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fffefee8fffefee8fee8fee8fffefee8fee8fee8fee8fee8e8800000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880e880e88000000000fffefee8fee8fee8fee8fee8e8800000fee8fee8e8800000e880000000000000)
  | 83 => ([127, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee800000000000000000000000000000000)
  | 84 => ([1476, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffef0f0f0f0f0f0f0f0ffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffee0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffef0f0f0f0f0f0f0f0fffffffffffffffef0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffeeffffffffffffffeeffffffffffffffee0000000000000000ffffffffffffffee000000000000000000000000000000000000000000000000)
  | 85 => ([575, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000)
  | 86 => ([84], 1, 0xfffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffff0f0ffeef0e0f0f00000f0e00000)
  | 87 => ([35], 1, 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeee088888880)
  | 88 => ([9], 0, 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa)
  | 89 => ([57], 1, 0xffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00fcfcfca8fca8a800)
  | 90 => ([19], 1, 0xeeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eee08880)
  | 91 => ([17], 0, 0xffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaa)
  | 92 => ([1984, 1992], 3, 0xfffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefe0000000000000000fffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefe0000000000000000fffffffffffffefefffffffffffffefefffffffffffffefe0000000000000000fffffffffffffefe000000000000000000000000000000000000000000000000)
  | 93 => ([51, 1984], 3, 0xfffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8ffffeeeeeeee8888fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8ffffeeeeeeee8888fffffffefffeeee8ffffeeeeeeee8888ffffeeeeeeee8888eee0888088800000fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8ffffeeeeeeee8888fffffffefffeeee8ffffeeeeeeee8888ffffeeeeeeee8888eee0888088800000fffffffefffeeee8ffffeeeeeeee8888ffffeeeeeeee8888eee0888088800000ffffeeeeeeee8888eee0888088800000eee08880888000000000000000000000)
  | 94 => ([1888, 15], 3, 0xfffefffefffefffefffefffefffefffefffefee8fffefee8fffefee8fffefee8fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fffefffefffefffefffefffefee8fee8fffefee8fffefee8fffefee8fee8fee8fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fffefffefee8fee8fee8fee8e880e880fffefee8fee8fee8fee8fee8e8800000fee8fee8e880e880e880e88000000000fee8fee8e8800000e880000000000000)
  | 95 => ([1728, 15], 3, 0xfffffffefffefffefffefffefffefffefffefffefffefffefee8fee8fee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fee8fee8fee8fee8e880e880e880e880e880e880e880e8808000000000000000fee8fee8fee8fee8e880e880e8800000e880e880e88000000000000000000000)
  | 96 => ([39, 2016], 3, 0xfffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefee8e8e8e8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefee8e8e8e8fffefefefefefee8fffefefee8e8e8e8fffefefee8e8e8e8fefefefe80808000fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefefee8e8e8e8fffefefefefefee8fffefefee8e8e8e8fffefefee8e8e8e8fefefefe80808000fffefefefefefee8fffefefee8e8e8e8fffefefee8e8e8e8fefefefe80808000fffefefee8e8e8e8fefefefe80808000fefefefe80808000e800000000000000)
  | 97 => ([7, 1984], 3, 0xfffefefefefefee8fffefefefefefee8fffefefefefefee8fefefefefefefee8fffefefefefefee8fefefefefefefee8fefefefefefefee8e8e8e8e8e8e8e8e8fffefefefefefee8fefefefefefefee8fefefefefefefee8e8e8e8e8e8e8e8e8fefefefefefefee8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88080808080808000fffefefefefefee8fefefefefefefee8fefefefefefefee8e8e8e8e8e8e8e8e8fefefefefefefee8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88080808080808000fefefefefefefee8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88080808080808000e8e8e8e8e8e8e8e8808080808080800080808080808080000000000000000000)
  | 98 => ([71, 1984], 3, 0xfffffffefffefefefffefefefefefee8fffffffefffefefefefefefefefefee8fffffffefffefefefefefefefefefee8fffffffefffefefee8e8e8e8e8e8e8e8fffffffefffefefefefefefefefefee8fffffffefffefefee8e8e8e8e8e8e8e8fffffffefffefefee8e8e8e8e8e8e8e8fefefefefefefefe8080808080808000fffffffefffefefefefefefefefefee8fffffffefffefefee8e8e8e8e8e8e8e8fffffffefffefefee8e8e8e8e8e8e8e8fefefefefefefefe8080808080808000fffffffefffefefee8e8e8e8e8e8e8e8fefefefefefefefe8080808080808000fefefefefefefefe8080808080808000e8e8e800e80000000000000000000000)
  | 99 => ([1856, 95], 3, 0xfffffffffffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffffffffffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffffffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefee8e880fee8e880fffffffefffffffefee8e88000000000fffffffffffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefee8e880fee8e880fffffffefffffffefee8e88000000000fffffffefffffffefee8e880fee8e880fffffffefffffffefee8e88000000000fffefee800000000000000000000000000000000000000000000000000000000)
  | 100 => ([47, 1952], 3, 0xfffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffefffee880e880fffefffee8800000fee80000000000000000000000000000)
  | 101 => ([23, 1952], 3, 0xfffffefefffffefefffefee8fffefee8fffffefefffffefefffefee8fffefee8fffffefefffffefefffefee8fffefee8fffffefefefee8e8fffefee8fefee8e8fffffefefffffefefffefee8fffefee8fffffefefefee8e8fffefee8fefee8e8fffffefefefee8e8fffefee8fefee8e8fefee8e8e8e88080fefee8e8e8008000fffffefefffffefefffefee8fffefee8fffffefefefee8e8fffefee8fefee8e8fffffefefefee8e8fffefee8fefee8e8fefee8e8e8e88080fefee8e8e8008000fffffefefefee8e8fffefee8fefee8e8fefee8e8e8e88080fefee8e8e8008000fefee8e8e8e88080fefee8e8e8008000e8e8808000000000e800800000000000)
  | 102 => ([23, 1984], 3, 0xfffffefefffefee8fffffefefffefee8fffffefefffefee8fffffefefffefee8fffffefefffefee8fffffefefffefee8fffffefefffefee8fefee8e8fefee8e8fffffefefffefee8fffffefefffefee8fffffefefffefee8fefee8e8fefee8e8fffffefefffefee8fefee8e8fefee8e8fefee8e8fefee8e8e8e88080e8008000fffffefefffefee8fffffefefffefee8fffffefefffefee8fefee8e8fefee8e8fffffefefffefee8fefee8e8fefee8e8fefee8e8fefee8e8e8e88080e8008000fffffefefffefee8fefee8e8fefee8e8fefee8e8fefee8e8e8e88080e8008000fefee8e8fefee8e8e8e88080e8008000e8e88080e80080000000000000000000)
  | 103 => ([23, 31], 3, 0xfefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e800000000)
  | 104 => ([1824, 63], 3, 0xfffffffffffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffffffffffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefee8e880fffffffefee8e880fffffffefee8e880fffffffe00000000fffffffffffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefee8e880fffffffefee8e880fffffffefee8e880fffffffe00000000fffffffefee8e880fffffffefee8e880fffffffefee8e880fffffffe00000000fffefee800000000000000000000000000000000000000000000000000000000)
  | 105 => ([1440, 31], 3, 0xfffffffefffffffefffffffefffffffefffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee800000000fffffffefffefee8fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fee8e88000000000fee8e88000000000fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee800000000fffefee8fee8e880fffefee800000000fee8e880000000000000000000000000)
  | 106 => ([1728, 55], 3, 0xfffffffffffffefefffffffffffffefefffffffffffffefefffffefefefee8e8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffefefefee8e8fffffffffffffefefffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fffffffefffefee8fffffefefefee8e8fffffefefefee8e8fe00e800e8008000fffffffffffffefefffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fffffffefffefee8fffffefefefee8e8fffffefefefee8e8fe00e800e8008000fffffefefefee8e8fefee8e8e8e88080fefee8e8e8e880800000000000000000fffffefefefee8e8fe00e800e8008000fe00e800e80080000000000000000000)
  | 107 => ([1057], 1, 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaafffffffcaaaaaaa8aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaa800000000)
  | 108 => ([207, 1984], 3, 0xfffffffffffffffefffffffefffefffefffffffefffefffefffefffefffefee8fffffffffffffffefffffffefffefffefffffffefffefffefee8fee8fee8fee8fffffffffffffffefffffffefffefffefffffffefffefffefee8fee8fee8fee8fffffffffffffffefffefffefffefffefffefffefffefffee880e880e8800000fffffffffffffffefffffffefffefffefffffffefffefffefee8fee8fee8fee8fffffffffffffffefffefffefffefffefffefffefffefffee880e880e8800000fffffffffffffffefffefffefffefffefffefffefffefffee880e880e8800000ffffffffffff0000fee8000000000000fee80000000000000000000000000000)
  | 109 => ([319], 1, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000)
  | 110 => ([567, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8ff00ff00ff00fe00fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e80000000000000000)
  | 111 => ([1856, 55], 3, 0xfffffffffffffefefffffffffffffefefffffffefffefee8fffffffefffefee8fffffffffffffefefffffefefefee8e8fffffffefffefee8fffffefefefee8e8fffffffffffffefefffffefefefee8e8fffffffefffefee8fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fffffefefefee8e8fe00e800e8008000fffffffffffffefefffffefefefee8e8fffffffefffefee8fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fffffefefefee8e8fe00e800e8008000fffffefefefee8e8fefee8e8e8e88080fffffefefefee8e8fe00e800e8008000fefee8e8e8e880800000000000000000fe00e800e80080000000000000000000)
  | 112 => ([551, 1984], 3, 0xfffffffffffefefefffffffffffefefefffffffffffefefefffffffffffefefefffffffffffefefefffffffffffefefefffffffffffefefefffffffffefefefefffffffefefefee8fffffffefefefee8fffffffefefefee8fefefefee8e8e8e8fffffffefefefee8fefefefee8e8e8e8fefefefee8e8e8e8e8e8e80080808000fffffffffffefefefffffffffffefefefffffffffffefefefffffffffefefefefffffffffffefefefffffffffefefefefffffffffefefefefe000000e8000000fffffffefefefee8fefefefee8e8e8e8fefefefee8e8e8e8e8e8e80080808000fefefefee8e8e8e8e8e8e80080808000e8e8e800808080000000000000000000)
  | 113 => ([575], 1, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffe0000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000)
  | 114 => ([1059, 1984], 3, 0xfffffffffffefeeefffffffffffefeeefffffffffffefeeefffffffffffefeeefffffffffffefeeefffffffffffefeeefffffffffffefeeeffffffffeeeeeeeefffffffffffefeeefffffffffffefeeefffffffffffefeeeffffffffeeeeeeeefffffffffffefeeeffffffffeeeeeeeeffffffffeeeeeeeeeee0e00088808000fffffffefeeeeee8fffffffeeeeeeee8fffffffeeeeeeee8eeeeeeee88888888fffffffeeeeeeee8eeeeeeee88888888eeeeeeee888888888888888000000000fffffffeeeeeeee8eeeeeeee88888888eeeeeeee888888888888888000000000eeeeeeee88888888888888800000000088888880000000000000000000000000)
  | 115 => ([15, 1856], 3, 0xfffffffefffefffefffefffefffefffefffefffefffefee8fffefffefffefee8fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000e880e880e880e8808000000000000000e880e880e88000000000000000000000)
  | 116 => ([31, 1856], 3, 0xfffffffefffffffefffffffefffffffefffffffefffefee8fffffffefffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fee8e880fee8e8800000000000000000fee8e880000000000000000000000000)
  | 117 => ([543], 1, 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe00000000fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee800000000)
  | 118 => ([127], 1, 0xfffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee800000000000000000000000000000000)
  | 119 => ([2], 0, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc)
  | 120 => ([88], 1, 0xffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffff00fefefe00ff000000fe000000)
  | 121 => ([81], 1, 0xffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaafffcaaa8aaaa0000aaa80000)
  | 122 => ([542], 1, 0xfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcaaaaaaa8fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0aaa8a880)
  | 123 => ([15, 1840], 3, 0xfffefffefffefffefffefffefffefffefffefffefffefffefee8fee8fee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fee8fee8fee80000fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fee8fee8fee80000fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fee8fee8fee80000fee8e880e8800000fee8e880e8800000fee8e880e8800000fee8000000000000)
  | 124 => ([3, 1728], 2, 0xfffffffffffffffefffffffffffffffefffffffffffffffeeeeeeeeeeeeeeeeefffffffefffefeeefffffffefffefeeefffffffefffefeeeeeeeeeeeeeeeeeeefffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888fffffffefffefeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888fffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888fffffffefffefeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee888888888888888888888888888888880000000000000000eeeeeeeeeeeeeeee888888888888888888888888888888880000000000000000)
  | 125 => ([15, 307], 3, 0xfffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8feeeeee8eee8e888feeeeee8eee8e888feeeeee8eee8e888feeeeee8eee8e888fffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8fff8fee8fee8eee8feeeeee8eee8e888feeeeee8eee8e888feeeeee8eee8e888fee8eee8eee88888fffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8fff8fee8fee8eee8feeeeee8eee8e888feeeeee8eee8e888feeeeee8eee8e888fee8eee8eee88888fffefeeefeeeeee8fff8fee8fee8eee8fff8fee8fee8eee8fee0fee0fee0eee0feeeeee8eee8e888fee8eee8eee88888fee8eee8eee88888fee0eee0eee00000)
  | 126 => ([15, 451], 3, 0xfffefffefffefffefeeefeeefeeefeeefeeefeeefeeefeeeeee8eee8eee8eee8feeefeeefeeefeeeeee8eee8eee8eee8eee8eee8eee8eee8e888e888e888e888fffefffefffefff8feeefeeefeeefee8feeefeeefeeefee8eee8eee8eee8eee8feeefeeefeeefee8eee8eee8eee8eee8eee8eee8eee8eee8e888e888e8888888fffefffefffefff8feeefeeefeeefee8feeefeeefeeefee8eee8eee8eee8eee8feeefeeefeeefee8eee8eee8eee8eee8eee8eee8eee8eee8e888e888e8888888fffefff8fff8fee0feeefee8fee8fee0feeefee8fee8fee0eee8eee8eee8eee0feeefee8fee8fee0eee8eee8eee8eee0eee8eee8eee8eee0e888888888880000)
  | 127 => ([56], 1, 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000fefefe00fe000000)
  | 128 => ([51], 1, 0xffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888fff0eee0eee08880)
  | 129 => ([53], 1, 0xfffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0ffccfac8fac8a080)
  | 130 => ([40], 0, 0xffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00)
  | 131 => ([44], 1, 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0eee0f000e000)
  | 132 => ([36], 0, 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0)
  | 133 => ([38], 1, 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfca8c0c0c080)
  | 134 => ([295], 1, 0xfffffffffefefefefffffffffefefefefffffffffefefefefffffffffefefefefefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fffffffffefefefefffffffffefefefefffffffffefefefefffffffffefefefefefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fffffffffefefefefffffffffefefefefffffffffefefefefffffffffefefefefefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fffffffffefefefefffffffffefefefefffffffffefefefeffffff00fefefe00fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefe00e8e8e800)
  | 135 => ([67], 1, 0xeeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeee08888888888888880)
  | 136 => ([574], 1, 0xfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcaaaaaaaaaaaaaaa8fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0aaaaaaa8aaa8a880)
  | 137 => ([62], 1, 0xfffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0aaaaaaa8aaa8a880)
  | 138 => ([563], 1, 0xffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeeefff0fff0fff0eee0ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888fff0eee0eee08880)
  | 139 => ([279], 1, 0xfffffefefffffefefffffefefffffefefffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefffffefefffffefefffffefeff00fe00fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fe00e800)
  | 140 => ([555], 1, 0xffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffeefffff0f0ffeef0e0ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeef0e0ee88e080)
  | 141 => ([1856, 15], 3, 0xfffffffefffefffefffefffefffefffefffefffefffefee8fffefffefffefee8fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000fffefffefffefffefee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e8800000e880e880e880e8808000000000000000e880e880e88000000000000000000000)
  | 142 => ([1952, 15], 3, 0xfffefffefffefffefffefee8fffefee8fffefffefffefffefffefee8fffefee8fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fee8fee8e880e880fee8fee8e8800000e880e88000000000e880000000000000)
  | 143 => ([1952, 47], 3, 0xfffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffffffefffefffefffefffefffefee8fffffffefee8fee8fffefffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee8800000fffefffee880e880fffefffee8800000fee80000000000000000000000000000)
  | 144 => ([1600, 31], 3, 0xfffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffefffefee8fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e88000000000fee8e880fee8e880e880800000000000fee8e880fee8e8800000000000000000fee8e880fee8e8800000000000000000fee8e880000000000000000000000000)
  | 145 => ([1744, 31], 3, 0xfffffffefffefffefffffffefffefffefffffffefffefffefffffee8fffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefee8fffefee8fffffffefffefffefffffee8fffefee8fffffee8fffefee8fffee880fffee880fffefffefffefee8fffefee8fffefee8fffefee8fffefee8fffee880fffe0000fffffffefffefffefffffee8fffefee8fffffee8fffefee8fffee880fffee880fffefffefffefee8fffefee8fffefee8fffefee8fffefee8fffee880fffe0000fffffee8fffefee8fffee880fffee880fffee880fffee880fee8000000000000fffefee8fffefee8fffee880fffe0000fffee880fffe00000000000000000000)
  | 146 => ([1760, 47], 3, 0xfffffffefffefffefffffffefffefffefffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefffefee8fffefffefee8fee8fffefffefee8fee8fffefffee8800000fffffffefffefffefffffffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefffefee8fffefffefee8fee8fffefffefee8fee8fffefffee8800000fffffffefee8fee8fffefffee880e880fffefffee880e880fee8000000000000fffefffefee8fee8fffefffee8800000fffefffee88000000000000000000000)
  | 147 => ([1571, 31], 3, 0xfffffffefffefeeefffffffefffefeeefffffffefffefeeefffffff8fffefee8fffffffefffefeeefffffff8fffefee8fffffff8fffefee8fffefee0fffefee0fffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8fffefee8feeeeee8fffefeeefeeeeee8fffefee8feeeeee8fffefee8feeeeee8fffefee0eeeeeee0fffefeeefeeeeee8fffefeeefeeeeee8fffefeeefeeeeee8fffefee8feeeeee8fffefeeefeeeeee8fffefee8feeeeee8fffefee8feeeeee8fffefee0eeeeeee0feeeeee8eee8e888feeeeee8eee8e888feeeeee8eee8e888feeeeee888888888feeeeee8eee8e888feeeeee888888888feeeeee888888888eeeeeee000000000)
  | 148 => ([1476, 31], 3, 0xfffffffeffffffeefffffffeffffffeefffffffeffffffeefffefef8fffefee8fffffffeffffffeefffefef8fffefee8fffefef8fffefee8fef8f8e0fef8f8e0ffffffeefffefee8ffffffeefffefee8ffffffeefffefee8fffefee8fffefee8ffffffeefffefee8fffefee8fffefee8fffefee8fffefee8fef8f8e0f0f0f0e0fffffffeffffffeefffefef8fffefee8fffefef8fffefee8fef8f8e0fef8f8e0fffefef8fffefee8fef8f8e0fef8f8e0fef8f8e0fef8f8e0f0e0e08000000000ffffffeefffefee8fffefee8fffefee8fffefee8fffefee8fef8f8e0f0f0f0e0fffefee8fffefee8fef8f8e0f0f0f0e0fef8f8e0f0f0f0e00000000000000000)
  | 149 => ([7, 1952], 3, 0xfffefefefffefefefefefee8fefefee8fffefefefefefefefefefee8fefefee8fffefefefefefefefefefee8fefefee8fefefefee8e8e8e8fefefee8e8e8e8e8fffefefefefefefefefefee8fefefee8fefefefee8e8e8e8fefefee8e8e8e8e8fefefefee8e8e8e8fefefee8e8e8e8e8e8e8e8e880808080e8e8e8e880808000fffefefefefefefefefefee8fefefee8fefefefee8e8e8e8fefefee8e8e8e8e8fefefefee8e8e8e8fefefee8e8e8e8e8e8e8e8e880808080e8e8e8e880808000fefefefee8e8e8e8fefefee8e8e8e8e8e8e8e8e880808080e8e8e8e880808000e8e8e8e880808080e8e8e8e88080800080808080000000008080800000000000)
  | 150 => ([39, 1952], 3, 0xfffffffefffefefefffefefefefefee8fffffffefefefefefffefefefefefee8fffffffefefefefefffefefefefefee8fffffffee8e8e8e8fffefefee8e8e8e8fffffffefefefefefffefefefefefee8fffffffee8e8e8e8fffefefee8e8e8e8fffffffee8e8e8e8fffefefee8e8e8e8fefefefe80808080fefefefe80808000fffffffefefefefefffefefefefefee8fffffffee8e8e8e8fffefefee8e8e8e8fffffffee8e8e8e8fffefefee8e8e8e8fefefefe80808080fefefefe80808000fffffffee8e8e8e8fffefefee8e8e8e8fefefefe80808080fefefefe80808000fefefefe80808080fefefefe80808000e8e8e80000000000e800000000000000)
  | 151 => ([1602, 31], 3, 0xfffffffefffffffefffefeecfffefeecfffffffefffffffafffefeecfffefee8fffffffefffffffafffefeecfffefee8fffffffafffefee8fffefee8fffefee8fffefeecfffefeecfeececc8feececc8fffefeecfffefee8feececc8feececc8fffefeecfffefee8feececc8feececc8fffefee8fffefee8feececc8ccccccc8fffefeecfffefeecfeececc8feececc8fffefeecfffefee8feececc8feececc8fffefeecfffefee8feececc8feececc8fffefee8fffefee8feececc8ccccccc8feececc8feececc8ecc8c880ccc8c880feececc8feececc8ccc8c88000000000feececc8feececc8ccc8c88000000000feececc8ccccccc80000000000000000)
  | 152 => ([83, 2016], 3, 0xfffffeeefffffeeefffeeee8fffeeee8fffffeeefffffeeefffeeee8fffeeee8fffffeeefffffeeefffeeee8fffeeee8fffffeeefffffeeefffeeee8eeee8888fffffeeefffffeeefffeeee8fffeeee8fffffeeefffffeeefffeeee8eeee8888fffffeeefffffeeefffeeee8eeee8888fffffeeeffffeeeeeeee888888800000fffffeeefffffeeefffeeee8fffeeee8fffffeeefffffeeefffeeee8eeee8888fffffeeefffffeeefffeeee8eeee8888fffffeeeffffeeeeeeee888888800000fffffeeefffffeeefffeeee8eeee8888fffffeeeffffeeeeeeee888888800000fffffeeeffffeeeeeeee888888800000ffffeeeee00080008880000000000000)
  | 153 => ([1569, 31], 3, 0xfffffffefffefeeafffffffefffefeeafffffffefffefeeafffffffcfffefee8fffffffefffefeeafffffffcfffefee8fffffffcfffefee8fffefee8fffefee8fffefeeafeeaeaa8fffefeeafeeaeaa8fffefeeafeeaeaa8fffefee8feeaeaa8fffefeeafeeaeaa8fffefee8feeaeaa8fffefee8feeaeaa8fffefee8aaaaaaa8fffefeeafeeaeaa8fffefeeafeeaeaa8fffefeeafeeaeaa8fffefee8feeaeaa8fffefeeafeeaeaa8fffefee8feeaeaa8fffefee8feeaeaa8fffefee8aaaaaaa8feeaeaa8eaa8a880feeaeaa8aaa8a880feeaeaa8aaa8a880feeaeaa800000000feeaeaa8aaa8a880feeaeaa800000000feeaeaa800000000aaaaaaa800000000)
  | 154 => ([47, 1888], 3, 0xfffffffefffefffefffffffefffefffefffefffefffefee8fffefffefffefee8fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffffffefffefffefffffffefee8fee8fffefffefffefee8fffefffefee8fee8fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffffffefee8fee8fffefffee880e880fffefffefee8fee8fffefffee8800000fffefffee880e880fee8000000000000fffefffee88000000000000000000000)
  | 155 => ([1888, 79], 3, 0xfffffffefffffffefffefffefffefffefffefffefffefffefffefee8fffefee8fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffefffefee80000e880e88000000000fffefffe00000000e880000000000000)
  | 156 => ([79, 95], 3, 0xfffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffefffe00000000fee8fee800000000)
  | 157 => ([1696, 15], 3, 0xfffffffefffefffefffefffefffefffefffefffefee8fee8fffefffefee8fee8fffefffefffefffefffefee8fffefee8fffefffefee8fee8fffefee8fee8fee8fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880fffefffefee8fee8fffefee8fee8fee8fee8fee8e880e880fee8fee8e8800000fee8fee8e880e880fee8fee8e880e880e880e88080000000e880e88000000000fee8fee8e880e880fee8fee8e8800000e880e88000000000e880000000000000)
  | 158 => ([71, 2016], 3, 0xfffefefefffefefefefefee8fefefee8fffefefefffefefefefefee8fefefee8fffefefefffefefefefefee8fefefee8fffefefefffefefefefefee8e8e8e8e8fffefefefffefefefefefee8fefefee8fffefefefffefefefefefee8e8e8e8e8fffefefefffefefefefefee8e8e8e8e8fffefefefefefefee8e8e8e880808000fffefefefffefefefefefee8fefefee8fffefefefffefefefefefee8e8e8e8e8fffefefefffefefefefefee8e8e8e8e8fffefefefefefefee8e8e8e880808000fffefefefffefefefefefee8e8e8e8e8fffefefefefefefee8e8e8e880808000fffefefefefefefee8e8e8e880808000fefefefee80000008080800000000000)
  | 159 => ([1984, 15], 3, 0xfffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fffefffefffefee8fffefffefffefee8fffefffefffefee8fee8fee8fee8fee8fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e8800000fee8fee8fee8fee8e880e880e8800000e880e880e88000000000000000000000)
  | 160 => ([1984, 79], 3, 0xfffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffffffefffefffefffefffefffefee8fffffffefffefffefee8fee8fee8fee8fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffffffefffefffefee8fee8fee8fee8fffefffefffefffee880e880e8800000fffefffefffefffee880e880e8800000fee80000000000000000000000000000)
  | 161 => ([1603, 31], 3, 0xfffffffefffffffefffefeeefffefeeefffffffefffffff8fffefeeefffefee8fffffffefffffff8fffefeeefffefee8fffffff8fffefee0fffefee8fffefee0fffefeeefffefeeefeeeeee8feeeeee8fffefeeefffefee8feeeeee8feeeeee8fffefeeefffefee8feeeeee8feeeeee8fffefee8fffefee0feeeeee8eeeeeee0fffefeeefffefeeefeeeeee8feeeeee8fffefeeefffefee8feeeeee8feeeeee8fffefeeefffefee8feeeeee8feeeeee8fffefee8fffefee0feeeeee8eeeeeee0feeeeee8feeeeee8eee8e888eee8e888feeeeee8feeeeee8eee8e88888888888feeeeee8feeeeee8eee8e88888888888feeeeee8eeeeeee08888888800000000)
  | 162 => ([1760, 87], 3, 0xfffffffefffffffefffffefefffffefefffffffefffffffefffffefefefee8e8fffffefefffffefefffefee8fffefee8fffffefefffffefefffefee8fefee8e8fffffffefffffffefffffefefefee8e8fffffffefffffefefefee8e8e8e88080fffffefefffffefefffefee8fefee8e8fffffefefffffefefefee8e8e8008000fffffffefffffffefffffefefefee8e8fffffffefffffefefefee8e8e8e88080fffffefefffffefefffefee8fefee8e8fffffefefffffefefefee8e8e8008000fffffffefffffefefefee8e8e8e88080fffffefefe00e800e8e8808000000000fffffefefffffefefefee8e8e8008000fffffefe00000000e800800000000000)
  | 163 => ([1568, 31], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefee8fffefee8fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee800000000fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee800000000fee8e880e8808000fee8e88000000000fee8e88000000000fee8e88000000000fee8e88000000000fee8e88000000000fee8e880000000000000000000000000)
  | 164 => ([1444, 31], 3, 0xfffffffefffffffeffffffeeffffffeefffffffefffefef8ffffffeefffefee8fffffffefffefef8ffffffeefffefee8fffefef8fef8f8e0fffefee8fef8f8e0ffffffeeffffffeefffefee8fffefee8ffffffeefffefee8fffefee8fffefee8ffffffeefffefee8fffefee8fffefee8fffefee8fef8f8e0fffefee8f0f0f0e0fffffffefffefef8ffffffeefffefee8fffefef8fef8f8e0fffefee8fef8f8e0fffefef8fef8f8e0fffefee8fef8f8e0fef8f8e0f0e0e080fef8f8e000000000ffffffeefffefee8fffefee8fffefee8fffefee8fef8f8e0fffefee8f0f0f0e0fffefee8fef8f8e0fffefee8f0f0f0e0fef8f8e000000000f0f0f0e000000000)
  | 165 => ([1712, 31], 3, 0xfffffffefffffffefffefffefffefffefffffffefffffee8fffefffefffefee8fffefffefffefffefffefee8fffefee8fffefffefffefee8fffefee8fffefee8fffffffefffffee8fffefffefffefee8fffffee8fffee880fffefee8fffee880fffefffefffefee8fffefee8fffefee8fffefee8fffee880fffefee8fffe0000fffffffefffffee8fffefffefffefee8fffffee8fffee880fffefee8fffee880fffefffefffefee8fffefee8fffefee8fffefee8fffee880fffefee8fffe0000fffffee8fffee880fffefee8fffee880fffee880fee80000fffee88000000000fffefee8fffee880fffefee8fffe0000fffee88000000000fffe000000000000)
  | 166 => ([79, 1888], 3, 0xfffffffefffffffefffefffefffefffefffefffefffefffefffefee8fffefee8fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffffffefffffffefffefffefee8fee8fffefffefffefffefffefee8fee8fee8fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffffffefffefffefee8fee8e880e880fffefffefffefffefee8fee8e8800000fffefffefee80000e880e88000000000fffefffe00000000e880000000000000)
  | 167 => ([175, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fffffffefffefee8ffff0000fffe0000fffefffefee8fee80000000000000000)
  | 168 => ([175, 2016], 3, 0xfffffffefffefffefffffffefffefffefffefffefffefee8fffefffefffefee8fffffffefffefffefffffffefffefffefffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefffefffefffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefffefffefffefffefee8fee8fffefffee8800000fffffffefffefffefffffffefffefffefffefffefffefee8fffefffefee8fee8fffffffefffefffefffffffefffefffefffefffefee8fee8fffefffee8800000fffffffefffefffefffffffefffefffefffefffefee8fee8fffefffee8800000fffffffefffefffeffff000000000000fffefffee88000000000000000000000)
  | 169 => ([207, 2016], 3, 0xfffffffefffffffefffefffefffefffefffefffefffefffefffefee8fffefee8fffffffefffffffefffefffefffefffefffefffefffefffefffefee8fee8fee8fffffffefffffffefffefffefffefffefffefffefffefffefffefee8fee8fee8fffffffefffffffefffefffefffefffefffefffefffefffefee8fee8e8800000fffffffefffffffefffefffefffefffefffefffefffefffefffefee8fee8fee8fffffffefffffffefffefffefffefffefffefffefffefffefee8fee8e8800000fffffffefffffffefffefffefffefffefffefffefffefffefee8fee8e8800000fffffffeffff0000fffefffe00000000fffefffe00000000e880000000000000)
  | 170 => ([207, 95], 3, 0xfffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffefffffffefffefee8fffefee8fffefffefffefffefee8fee8fee8fee8fffffffeffff0000fffefee8fffe0000fffefffe00000000fee8fee800000000)
  | 171 => ([1888, 55], 3, 0xfffffffefffffefefffffffefffffefefffffefefffefee8fffffefefffefee8fffffffefffffefefffffffefefee8e8fffffefefffefee8fffffefefefee8e8fffffffefffffefefffffffefefee8e8fffffefefffefee8fffffefefefee8e8fffffffefefee8e8fffffefee8e88080fffffefefefee8e8fffffefee8008000fffffffefffffefefffffffefefee8e8fffffefefffefee8fffffefefefee8e8fffffffefefee8e8fffffefee8e88080fffffefefefee8e8fffffefee8008000fffffffefefee8e8fffffefee8e88080fffffefefefee8e8fffffefee8008000fffffefee8e88080fe00e80000000000fffffefee80080000000000000000000)
  | 172 => ([1216, 47], 3, 0xfffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880e880000080000000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e8800000000000000000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e8800000000000000000fffefffefee8fee8fee80000e8800000fee80000e88000000000000000000000)
  | 173 => ([1952, 55], 3, 0xfffffffefffffefefffffefefffefee8fffffffefffffefefffffefefffefee8fffffffefffffefefffffefefffefee8fffffffefefee8e8fffffefefefee8e8fffffffefffffefefffffefefffefee8fffffffefefee8e8fffffefefefee8e8fffffffefefee8e8fffffefefefee8e8fffffefee8e88080fffffefee8008000fffffffefffffefefffffefefffefee8fffffffefefee8e8fffffefefefee8e8fffffffefefee8e8fffffefefefee8e8fffffefee8e88080fffffefee8008000fffffffefefee8e8fffffefefefee8e8fffffefee8e88080fffffefee8008000fffffefee8e88080fffffefee8008000fe00e800000000000000000000000000)
  | 174 => ([829, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffefffefee8fffffffafffafaa0fffffffafffafaa0ccc8c880c8808000fffffffffffffffefffffffffffffffefffffffffffffffeccccccccccccccccfffffffffffffffafffffffffffffffafffffffffffffffa0000000000000000fffffffffffffffafffffffffffffffafffffffffffffffa0000000000000000fffffffafffafaa0ccc8c880c8808000ccc8c880c88080000000000000000000)
  | 175 => ([1732, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffeefffffffffffffffefffffffffffffffefffffffffffffffef0f0f0f0f0f0f0f0ffffffffffffffeeffffffffffffffeeffffffffffffffee0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffef0f0f0f0f0f0f0f0ffffffffffffffeeffffffffffffffeeffffffffffffffee0000000000000000fffffffffffffffef0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffee000000000000000000000000000000000000000000000000)
  | 176 => ([1848, 31], 3, 0xfffffffefffffffefffefefefffefefefffefefefffefefefefefee8fefefee8fffffffeffffffe8fffefefefffefee8fffefefefffefee8fefefee8fefefee8fffffffeffffffe8fffefefefffefee8fffefefefffefee8fefefee8fefefee8ffffffe8fffefe80fffefee8fffefe80fffefee8fffefe80fefefee8fefefe00fffffffeffffffe8fffefefefffefee8fffefefefffefee8fefefee8fefefee8ffffffe8fffefe80fffefee8fffefe80fffefee8fffefe80fefefee8fefefe00ffffffe8fffefe80fffefee8fffefe80fffefee8fffefe80fefefee8fefefe00fffefe80ffe8e800fffefe80ff000000fffefe80ff000000fefefe0000000000)
  | 177 => ([828, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffff8fffffffffffffff8fffffffffffffff8fffffffffffffff0fffffffffffffff8fffffffffffffff8fffffffffffffff8fffffffffffffff0fffffffefffefee0fffffff0fff0f000fffffff0fff0f000eee0e000e0000000fffffffffffffffefffffffffffffffefffffffffffffffeeeeeeeeeeeeeeeeefffffffffffffff8fffffffffffffff0fffffffffffffff08888888088808000fffffffffffffff8fffffffffffffff0fffffffffffffff08888888088808000fffffff0fff0f000eee0e000e0000000eee0e000e00000000000000000000000)
  | 178 => ([830, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffefffefee8fffffffcfffcfcc0fffffffcfffcfcc0aaa8a880a8808000fffffffffffffffefffffffffffffffefffffffffffffffeaaaaaaaaaaaaaaaafffffffffffffffcfffffffffffffffcfffffffffffffffc0000000000000000fffffffffffffffcfffffffffffffffcfffffffffffffffc0000000000000000fffffffcfffcfcc0aaa8a880a8808000aaa8a880a88080000000000000000000)
  | 179 => ([319, 63], 3, 0xfffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000fffffffefffefee8fffffffefffefee8fffffffefffefee80000000000000000)
  | 180 => ([47, 1728], 3, 0xfffffffffffefffefffffffffffefffefffffffffffefffefffefffefee8fee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffefffefee8fee8fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffefffefee8fffefffefee8fee8fffefffefee8fee8fee80000e8800000fffefffefee8fee8fee8fee8e880e880fee8fee8e880e8800000000000000000fffefffefee8fee8fee80000e8800000fee80000e88000000000000000000000)
  | 181 => ([1752, 31], 3, 0xfffffffefffefefefffffffefffefefefffffffefffefefeffffffe8fffefee8fffefefefefefee8fffefefefefefee8fffefefefefefee8fffefee8fefefee8fffffffefffefefeffffffe8fffefee8ffffffe8fffefee8fffefe80fffefe80fffefefefefefee8fffefee8fefefee8fffefee8fefefee8fffefe80fefefe00fffffffefffefefeffffffe8fffefee8ffffffe8fffefee8fffefe80fffefe80fffefefefefefee8fffefee8fefefee8fffefee8fefefee8fffefe80fefefe00ffffffe8fffefee8fffefe80fffefe80fffefe80fffefe80ffe8e800ff000000fffefee8fefefee8fffefe80fefefe00fffefe80fefefe00ff00000000000000)
  | 182 => ([1571, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffff0fffffff0fffffffffffefeeefffffffffffefeeefffffffffffefeeeffffffffeeeeeeeefffffffffffefeeeffffffffeeeeeeeeffffffffeeeeeeeeeee0e00088808000fffffffffffefeeefffffffffffefeeefffffffffffefeeeffffffffeeeeeeeefffffffffffefeeeffffffffeeeeeeeeffffffffeeeeeeeeeee0e00088808000fffffffeeeeeeee8eeeeeeee88888888eeeeeeee888888888888888000000000eeeeeeee88888888888888800000000088888880000000000000000000000000)
  | 183 => ([1920, 59], 3, 0xffffffffffffffeefffffffefffefee8ffffffffffffffeefffffffefffefee8ffffffffffffffeefffffffefffefee8ffffffeeffeeee88ffffffeeffeeee88ffffffffffffffeefffffffefffefee8ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffeeee88ee888800f0e0e080e0808000ffffffffffffffeefffffffefffefee8ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffeeee88ee888800f0e0e080e0808000ffffffeeffeeee88ffffffeeffeeee88ffeeee88ee888800f0e0e080e0808000ffeeee88ee888800f0e0e080e080800000000000000000000000000000000000)
  | 184 => ([1474, 1984], 3, 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffeccccccccccccccccfffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffa0000000000000000fffffffffffffffefffffffffffffffefffffffffffffffeccccccccccccccccfffffffffffffffecccccccccccccccccccccccccccccccc0000000000000000fffffffffffffffafffffffffffffffafffffffffffffffa0000000000000000fffffffffffffffa000000000000000000000000000000000000000000000000)
  | 185 => ([1496, 63], 3, 0xfffffffffffefefefffffffffffefefefffffffffffefefefffffffefffefee8fffffffffffefefefffffffefffefee8fffffffefffefee8ffffffe8fffefe80fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8fffffffefefefee8ffffff00fefefe00fffffffffffefefefffffffefffefee8fffffffefffefee8ffffffe8fffefe80fffffffefffefee8ffffffe8fffefe80ffffffe8fffefe80ff000000ff000000fffffffefefefee8fffffffefefefee8fffffffefefefee8ffffff00fefefe00fffffffefefefee8ffffff00fefefe00ffffff00fefefe000000000000000000)
  | 186 => ([1484, 63], 3, 0xfffffffffffffeeefffffffffffffeeefffffffffffffeeefffffffefffefee8fffffffffffffeeefffffffefffefee8fffffffefffefee8fffefff8fff8fee0fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fff0fff0fff0eee0fffffffffffffeeefffffffefffefee8fffffffefffefee8fffefff8fff8fee0fffffffefffefee8fffefff8fff8fee0fffefff8fff8fee0f000f000f000f000fffffffefffeeee8fffffffefffeeee8fffffffefffeeee8fff0fff0fff0eee0fffffffefffeeee8fff0fff0fff0eee0fff0fff0fff0eee00000000000000000)
  | 187 => ([1824, 47], 3, 0xfffffffffffefffefffffffefffefffefffffffefffefffefffefffefffefee8fffffffffee8fee8fffffffefee8fee8fffffffefee8fee8fffefffefee8fee8fffffffffee8fee8fffffffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee880e880fffefffee880e880fffefffee8800000fffffffffee8fee8fffffffefee8fee8fffffffefee8fee8fffefffefee8fee8fffefffee880e880fffefffee880e880fffefffee880e880fffefffee8800000fffefffee880e880fffefffee880e880fffefffee880e880fffefffee8800000fee8fee880000000fee8000000000000fee80000000000000000000000000000)
  | 188 => ([43, 1984], 3, 0xfffffffeffeefee8fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8ffeeffeeee88ee88fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8ffeeffeeee88ee88fffffffeffeefee8ffeeffeeee88ee88ffeeffeeee88ee88ee88e08088008000fffffffeffeefee8fffffffeffeefee8fffffffeffeefee8ffeeffeeee88ee88fffffffeffeefee8ffeeffeeee88ee88ffeeffeeee88ee88ee88e08088008000fffffffeffeefee8ffeeffeeee88ee88ffeeffeeee88ee88ee88e08088008000ffeeffeeee88ee88ee88e08088008000ee88e080880080000000000000000000)
  | 189 => ([103, 1984], 3, 0xfffffffffffefefefffffffefefefee8fffffffffffefefefffffffefefefee8fffffffffffefefefffffffefefefee8fffffffffffefefefefefefee8e8e8e8fffffffffffefefefffffffefefefee8fffffffffffefefefefefefee8e8e8e8fffffffffffefefefefefefee8e8e8e8fffffffffefefefee8e8e80080808000fffffffffffefefefffffffefefefee8fffffffffffefefefefefefee8e8e8e8fffffffffffefefefefefefee8e8e8e8fffffffffefefefee8e8e80080808000fffffffffffefefefefefefee8e8e8e8fffffffffefefefee8e8e80080808000fffffffffefefefee8e8e80080808000fe000000e80000000000000000000000)
  | 190 => ([15, 1920], 3, 0xfffffffefffefffefffefffefffefee8fffefffefffefffefffefffefffefee8fffefffefffefffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8fffefffefffefffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880e880e880e8800000fffefffefffefffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880e880e880e8800000fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880e880e880e8800000e880e880e880e880e880e880e880000080000000000000000000000000000000)
  | 191 => ([111, 63], 3, 0xfffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8fffffffefffefee8fffefffefee8fee8ffff0000fffe00000000000000000000)
  | _ => ([], 0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem maskEntry_ok (i : ℕ) (hi : i < maskSize) :
    goodMask (maskEntry i).1 (maskEntry i).2.1 (maskEntry i).2.2 := by
  have hc : ∀ j : Fin maskSize,
      maskVerified (maskEntry j).1 (maskEntry j).2.1 (maskEntry j).2.2 = true := by
    decide +kernel
  exact maskVerified_sound (hc ⟨i,hi⟩)

private def tinyList (d i : ℕ) : List ℕ → ℕ
  | [] => tinyPop
  | a :: L =>
    (tinyMissing i ||| (tinyMissing 10 &&& tinyNoBits d a (10-d))) &&& tinyList d (i+1) L

def tinyMask2 (d : ℕ) (H L : List ℕ) : ℕ :=
  tinyRows d d tinyAll H (10-d) &&& tinyList d 0 L

def quickMono (d : ℕ) (H L : List ℕ) (w : ℕ) : ℕ :=
  if w == 2^d-1 || w == 2048-2^d then fastInternal d H w else fastMono d H L w

def safeRow2 (d : ℕ) (H L Ws : List ℕ) (cap M : ℕ) : Bool :=
  ((tinyMask2 d H L &&& M) == 0) &&
    decide ((Ws.map (quickMono d H L)).sum + 22*cap < 40*Ws.length)

private lemma tinyRows_cons (d i a : ℕ) (L : List ℕ) (n : ℕ) :
    tinyRows d i (tinyMissing 10) (a::L) (n+1) =
      (tinyMissing i ||| (tinyMissing 10 &&& tinyNoBits d a (10-d))) &&&
        tinyRows d (i+1) (tinyMissing 10) L n := by
  induction n with
  | zero =>
    simp [tinyRows,List.getD,Nat.and_comm]
  | succ n ih =>
    rw [tinyRows, ih, Nat.and_assoc]
    conv_rhs => rw [tinyRows]
    simp [List.getD, Nat.add_assoc, Nat.add_comm 1]

private lemma tinyList_eq (d i : ℕ) (L : List ℕ) :
    tinyList d i L = tinyRows d i (tinyMissing 10) L L.length := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih => rw [tinyList, List.length_cons, tinyRows_cons, ih]

theorem tinyMask2_eq {d : ℕ} (H L : List ℕ) (hL : L.length = d) :
    tinyMask2 d H L = tinyMask d H L := by
  unfold tinyMask2 tinyMask
  rw [tinyList_eq, hL]

private lemma quickMono_eq {d : ℕ} (H L : List ℕ) (w : ℕ)
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hL : L.length = d) :
    quickMono d H L w = fastMono d H L w := by
  unfold quickMono
  split
  · rename_i h
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    have hc : ∀ i j : Fin 11, i.val < d → d ≤ j.val →
        w.testBit i.val ≠ w.testBit j.val := by
      interval_cases d <;> rcases h with rfl|rfl <;> decide +kernel
    rw [fastInternal_eq H w (by omega),fastMono_eq H L w hd hd' hL]
    unfold internal mono
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hi : i.val < d
    · by_cases hj : j.val < d
      · simp [rel,hi,hj,not_le.mpr hi]
      · simp [not_le.mpr hi,hc i j hi (le_of_not_gt hj)]
    · by_cases hj : j.val < d
      · simp [not_le.mpr hj,Ne.symm (hc j i hj (le_of_not_gt hi))]
      · simp [rel,hi,hj,le_of_not_gt hi,le_of_not_gt hj]
  · rfl

theorem wins_of_safeRow2 {d : ℕ} {H L Ws : List ℕ} {cap M : ℕ}
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hL : L.length = d)
    (hm : goodMask Ws cap M) (hr : safeRow2 d H L Ws cap M = true) : wins d H L := by
  have he : quickMono d H L = fastMono d H L :=
    funext fun w => quickMono_eq H L w hd hd' hL
  unfold safeRow2 at hr
  rw [he,tinyMask2_eq H L hL] at hr
  exact wins_of_safeRow hd hd' hL hm hr

def validColumns (d : ℕ) (H L : List ℕ) : Bool :=
  H.all (· == 0) || (List.range (10-d)).all fun i =>
    fastPop (10-d) (H.getD i 0) + (L.filter (fun a => a.testBit i)).length ≤ d

def probeLeaf (d : ℕ) (H L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    if validColumns d H L then
      let i := (c+1) % 256
      let wp := maskEntry i
      if i < maskSize ∧ safeRow2 d H L wp.1 wp.2.1 wp.2.2 then (c+1) >>> 8 else 0
    else c+1

def branch (d : ℕ) (H rows : List ℕ) (g : List ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, L, code => g L code
  | k+1, bound, goal, L, code =>
      (rows.filter (fun a => fastKey d a ≤ bound ∧ goal ≤ 2*(k+1)*fastPop (10-d) a)).foldl
        (fun c a => if colTest d H (L ++ [a]) then
           branch d H rows g k (fastKey d a) (goal - 2*fastPop (10-d) a) (L ++ [a]) c else c) code

private theorem fold_zero211 (f : ℕ → ℕ → ℕ) (hz : ∀ a, f 0 a = 0)
    (xs : List ℕ) : xs.foldl f 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,hz,ih]

private theorem fold_hit211 (f : ℕ → ℕ → ℕ) (hz : ∀ a, f 0 a = 0)
    (xs : List ℕ) (init : ℕ) (h : xs.foldl f init ≠ 0) (a : ℕ) (ha : a ∈ xs) :
    ∃ c, f c a ≠ 0 := by
  induction xs generalizing init with
  | nil => simp at ha
  | cons b ys ih =>
    rw [List.foldl_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨init,fun h0 => h (by rw [h0,fold_zero211 f hz])⟩
    · exact ih _ h ha

private theorem branch_zero211 (d : ℕ) (H rows : List ℕ) (g : List ℕ → ℕ → ℕ)
    (gz : ∀ L, g L 0 = 0) (k bound goal : ℕ) (L : List ℕ) :
    branch d H rows g k bound goal L 0 = 0 := by
  induction k generalizing bound goal L with
  | zero => rw [branch,gz]
  | succ k ih =>
    rw [branch]
    apply fold_zero211
    intro a
    split
    · exact ih _ _ _
    · rfl

private theorem pop_bound211 (p : ℕ → ℕ) (m : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, p a ≤ m) : (xs.map p).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))) (h a (by simp))

theorem branch_sound (d : ℕ) (H rows : List ℕ) (g : List ℕ → ℕ → ℕ)
    (gz : ∀ L, g L 0 = 0)
    (k bound goal : ℕ) (L : List ℕ) (code : ℕ)
    (ok : branch d H rows g k bound goal L code ≠ 0)
    (xs : List ℕ) (hx : xs.length = k)
    (hr : ∀ a ∈ xs, a ∈ rows ∧ a < 64 ∧ key d a ≤ bound)
    (hs : xs.Pairwise (fun a b => key d b ≤ key d a))
    (hgoal : goal ≤ 2*(xs.map (pop (10-d))).sum)
    (hcols : colsOk d H (L++xs)) (hlen : (L++xs).length = d) :
    ∃ c, g (L ++ xs) c ≠ 0 := by
  induction k generalizing bound goal L code xs with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp hx
    subst xs
    rw [List.append_nil]
    rw [branch] at ok
    exact ⟨code,ok⟩
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      obtain ⟨ha,ha64,hale⟩ := hr a (List.mem_cons_self ..)
      obtain ⟨hk,ht⟩ := List.pairwise_cons.mp hs
      have maxrow : ∀ b ∈ a :: xs, pop (10-d) b ≤ pop (10-d) a := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · have hm := hk b hb
          unfold key at hm
          omega
      have hcap : goal ≤ 2*(k+1)*pop (10-d) a := by
        have h := pop_bound211 (pop (10-d)) _ (a :: xs) maxrow
        rw [hx] at h
        rw [mul_assoc]
        exact le_trans hgoal (Nat.mul_le_mul_left 2 h)
      have hin : a ∈ rows.filter
          (fun b => key d b ≤ bound ∧ goal ≤ 2*(k+1)*pop (10-d) b) :=
        List.mem_filter.mpr ⟨ha,decide_eq_true ⟨hale,hcap⟩⟩
      rw [branch] at ok
      simp only [fastKey_eq,fastPop_eq _ (by omega : 10-d ≤ 11)] at ok
      have hcols' : colsOk d H ((L ++ [a]) ++ xs) := by simpa using hcols
      have hlen' : ((L ++ [a]) ++ xs).length = d := by simpa using hlen
      have test := colTest_ok hcols' hlen'
      obtain ⟨c,hc⟩ := fold_hit211 _ (by
        intro b
        split
        · exact branch_zero211 d H rows g gz k _ _ _
        · rfl) _ code ok a hin
      rw [if_pos test] at hc
      have hsize : xs.length = k := Nat.succ.inj hx
      have hrest (b : ℕ) (hb : b ∈ xs) :
          b ∈ rows ∧ b < 64 ∧ key d b ≤ key d a := by
        obtain ⟨h₁,h₂,_⟩ := hr b (List.mem_cons_of_mem _ hb)
        exact ⟨h₁,h₂,hk b hb⟩
      have hgoal' : goal - 2*pop (10-d) a ≤ 2*(xs.map (pop (10-d))).sum := by
        rw [List.map_cons,List.sum_cons] at hgoal
        omega
      obtain ⟨w,hw⟩ := ih _ _ _ c hc xs hsize hrest ht hgoal' hcols' hlen'
      exact ⟨w,by simpa using hw⟩

/-- The suffix recursion exhausts the allowed rows. The order and density constraints
    only remove impossible prefixes. At a terminal node the next byte selects a pair
    of cuts or a singleton. The high sentinel bit keeps zero reserved for failure. -/
def checkMatrix (d : ℕ) (H : List ℕ) (code : ℕ) : ℕ :=
  branch d H (rows d H) (probeLeaf d H) d 512
    (40 - (H.map (fastPop (10-d))).sum - 2*d) [] code

theorem check_sound {d : ℕ} {H L : List ℕ} {code : ℕ}
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hf : fits d H L)
    (hs : L.Pairwise (fun a b => key d b ≤ key d a)) (hcols : colsOk d H L)
    (h : checkMatrix d H code ≠ 0) : wins d H L := by
  have h6 : 10 - d ≤ 6 := by omega
  have hr (a : ℕ) (ha : a ∈ L) : a ∈ rows d H ∧ a < 64 ∧ key d a ≤ 512 := by
    obtain ⟨hb,hk,_⟩ := hf.2.1 a ha
    have ha64 : a < 64 := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h6)
    refine ⟨fits_rows hd hf a ha,ha64,?_⟩
    unfold key
    omega
  have hg : 40 - (H.map (fastPop (10-d))).sum - 2*d ≤ 2*(L.map (pop (10-d))).sum := by
    simp only [show fastPop (10-d) = pop (10-d) from funext (fun a => fastPop_eq a (by omega))]
    have hb := hf.2.2.1
    omega
  have hc : validColumns d H L = true := by
    simp only [validColumns, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
    right
    intro i hi
    rw [fastPop_eq _ (by omega)]
    exact hf.2.2.2 i (List.mem_range.mp hi)
  obtain ⟨c,hc'⟩ := branch_sound d H (rows d H) (probeLeaf d H) (fun _ => rfl)
    d 512 _ [] code h L hf.1 hr hs hg hcols hf.1
  change probeLeaf d H L c ≠ 0 at hc'
  cases c with
  | zero => exact (hc' rfl).elim
  | succ c =>
    rw [probeLeaf, if_pos hc] at hc'
    dsimp only at hc'
    split at hc'
    · rename_i hsafe
      exact wins_of_safeRow2 hd hd' hf.1 (maskEntry_ok _ hsafe.1) hsafe.2
    · exact (hc' rfl).elim

def prefixNeed (d : ℕ) (H : List ℕ) : ℕ :=
  40 - (H.map (fastPop (10-d))).sum - 2*d

def prefixRows (d : ℕ) (H : List ℕ) : List ℕ :=
  (rows d H).flatMap fun a =>
    if prefixNeed d H ≤ 2*d*fastPop (10-d) a ∧ colTest d H [a] = true then
      ((rows d H).filter fun b =>
        decide (fastKey d b ≤ fastKey d a ∧
          prefixNeed d H - 2*fastPop (10-d) a ≤ 2*(d-1)*fastPop (10-d) b) &&
          colTest d H [a,b]).map (fun b => 64*a + b)
    else []

def prefixOne (d : ℕ) (H : List ℕ) (code k : ℕ) : ℕ :=
  let a := k/64
  let b := k%64
  branch d H (rows d H) (probeLeaf d H) (d-2) (fastKey d b)
    (prefixNeed d H - 2*fastPop (10-d) a - 2*fastPop (10-d) b) [a,b] code

def prefixCheck (d : ℕ) (H ks : List ℕ) (code : ℕ) : ℕ :=
  ks.foldl (prefixOne d H) code

def PrefixCovered (d : ℕ) (H ks : List ℕ) : Prop :=
  ∀ k ∈ ks, ∃ block code, k ∈ block ∧ prefixCheck d H block code ≠ 0

theorem prefixNil {d : ℕ} {H : List ℕ} : PrefixCovered d H [] :=
  fun _ hk => (List.not_mem_nil hk).elim

theorem prefixJoin {d code : ℕ} {H ks rest : List ℕ}
    (h : prefixCheck d H ks code ≠ 0) (tail : PrefixCovered d H rest) :
    PrefixCovered d H (ks ++ rest) := by
  intro k hk
  rcases List.mem_append.mp hk with hl|hr
  · exact ⟨ks, code, hl, h⟩
  · exact tail k hr

private theorem prefixBound {d a : ℕ} {xs : List ℕ} (ha : a < 64)
    (hs : (a :: xs).Pairwise (fun a b => key d b ≤ key d a)) :
    ((a :: xs).map (pop (10-d))).sum ≤ (a :: xs).length * pop (10-d) a := by
  apply pop_bound211
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact le_rfl
  · have hh := (List.pairwise_cons.mp hs).1 b hb
    unfold key at hh
    omega

theorem prefix_sound {d : ℕ} {H L : List ℕ}
    (hd : 4 ≤ d) (hd' : d ≤ 6) (hf : fits d H L)
    (hs : L.Pairwise (fun a b => key d b ≤ key d a)) (hcols : colsOk d H L)
    (h : PrefixCovered d H (prefixRows d H)) : wins d H L := by
  have h6 : 10 - d ≤ 6 := by omega
  have hr (a : ℕ) (ha : a ∈ L) : a ∈ rows d H ∧ a < 64 := by
    obtain ⟨hb,_,_⟩ := hf.2.1 a ha
    exact ⟨fits_rows hd hf a ha,hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h6)⟩
  have hpop : fastPop (10-d) = pop (10-d) := funext (fun a => fastPop_eq a (by omega))
  have hg : prefixNeed d H ≤ 2*(L.map (pop (10-d))).sum := by
    rw [prefixNeed, hpop]
    have hb := hf.2.2.1
    omega
  have hc : validColumns d H L = true := by
    simp only [validColumns, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
    right
    intro i hi
    rw [hpop]
    exact hf.2.2.2 i (List.mem_range.mp hi)
  have hl := hf.1
  obtain _|⟨a,_|⟨b,xs⟩⟩ := L
  · simp at hl; omega
  · simp at hl; omega
  obtain ⟨ha, ha64⟩ := hr a (by simp)
  obtain ⟨hb, hb64⟩ := hr b (by simp)
  have hbs := (List.pairwise_cons.mp hs).2
  have hba := (List.pairwise_cons.mp hs).1 b (by simp)
  have h1 : prefixNeed d H ≤ 2*d*pop (10-d) a := by
    have ht := prefixBound ha64 hs
    rw [hl] at ht
    rw [mul_assoc]
    exact hg.trans (Nat.mul_le_mul_left _ ht)
  have hg' : prefixNeed d H - 2*pop (10-d) a ≤ 2*((b::xs).map (pop (10-d))).sum := by
    rw [List.map_cons, List.sum_cons] at hg
    omega
  have h2 : prefixNeed d H - 2*pop (10-d) a ≤ 2*(d-1)*pop (10-d) b := by
    have ht := prefixBound hb64 hbs
    rw [show (b::xs).length = d-1 by simp at hl ⊢; omega] at ht
    rw [mul_assoc]
    exact hg'.trans (Nat.mul_le_mul_left _ ht)
  have h3 : colTest d H [a] = true :=
    colTest_ok (xs := b::xs) hcols hl
  have h4 : colTest d H [a,b] = true :=
    colTest_ok (xs := xs) hcols hl
  have hk : 64*a + b ∈ prefixRows d H := by
    rw [prefixRows]
    refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
    rw [hpop, if_pos ⟨h1,h3⟩]
    refine List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,rfl⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, fastKey_eq, fastKey_eq]
    exact ⟨⟨hba, h2⟩,h4⟩
  obtain ⟨block, code, hmem, hok⟩ := h _ hk
  have hz (k : ℕ) : prefixOne d H 0 k = 0 :=
    branch_zero211 d H (rows d H) (probeLeaf d H) (fun _ => rfl) _ _ _ _
  obtain ⟨c, hchk⟩ := fold_hit211 _ hz block code hok _ hmem
  simp only [prefixOne, show (64*a+b)/64 = a by omega, show (64*a+b)%64 = b by omega,
    fastKey_eq, hpop] at hchk
  have hrest (x : ℕ) (hx : x ∈ xs) : x ∈ rows d H ∧ x < 64 ∧ key d x ≤ key d b := by
    obtain ⟨hx1, hx2⟩ := hr x (by simp [hx])
    exact ⟨hx1,hx2,(List.pairwise_cons.mp hbs).1 x hx⟩
  have hx : xs.length = d-2 := by simp at hl; omega
  have hg'' : prefixNeed d H - 2*pop (10-d) a - 2*pop (10-d) b ≤
      2*(xs.map (pop (10-d))).sum := by
    rw [List.map_cons, List.sum_cons] at hg'
    omega
  obtain ⟨c',hc'⟩ := branch_sound d H (rows d H) (probeLeaf d H) (fun _ => rfl)
    (d-2) _ _ [a,b] c hchk xs hx hrest (List.pairwise_cons.mp hbs).2 hg'' hcols hl
  change probeLeaf d H (a::b::xs) c' ≠ 0 at hc'
  cases c' with
  | zero => exact (hc' rfl).elim
  | succ c' =>
    rw [probeLeaf, if_pos hc] at hc'
    dsimp only at hc'
    split at hc'
    · rename_i hsafe
      exact wins_of_safeRow2 hd hd' hf.1 (maskEntry_ok _ hsafe.1) hsafe.2
    · exact (hc' rfl).elim

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem all_wins (d : ℕ) (H L : List ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6)
    (hH : H ∈ tinyReps d) (hf : fits d H L)
    (hs : L.Pairwise (fun a b => key d b ≤ key d a)) (hcols : colsOk d H L) :
    wins d H L := by
  have verified4_0 : checkMatrix 4 [0, 0, 0, 0, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_1 : checkMatrix 4 [2, 1, 0, 0, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_2 : checkMatrix 4 [6, 1, 1, 0, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_3 : checkMatrix 4 [14, 1, 1, 1, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_4 : checkMatrix 4 [30, 1, 1, 1, 1, 0] 0x175000000060606060606061e06060606060606060606060606060606060606060606060606060606060606060606060606060b ≠ 0 := by decide +kernel

  have verified4_5 : checkMatrix 4 [62, 1, 1, 1, 1, 1] 0x1 ≠ 0 := by decide +kernel

  have verified4_6 : checkMatrix 4 [8, 4, 2, 1, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_7 : checkMatrix 4 [10, 5, 2, 1, 0, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_8 : checkMatrix 4 [24, 4, 2, 1, 1, 0] 0x1 ≠ 0 := by decide +kernel

  have verified4_9 : checkMatrix 4 [26, 5, 2, 1, 1, 0] 0x1577a08080608060608080608060679060f0806080657080606080806080b06080606080606060808060806060806060606780606560606065606060f77080642080e370e06080e06370e08060e06080e0606060606080e063b06064206370e0e060e0676 ≠ 0 := by decide +kernel

  have verified4_10 : checkMatrix 4 [56, 4, 2, 1, 1, 1] 0x10e060e0e06020e0606020e0e060e06020e0606020602020e0606020602020e0e0e020e020202 ≠ 0 := by decide +kernel

  have verified4_11 : checkMatrix 4 [58, 5, 2, 1, 1, 1] 0x106060e060e0e0606060e060e0e060606060606060606060606060e06060f060606060606060e0606060e060e0e060606060606060606060606060e060606060606060606060606060606060606060606060606060606060606060e0606060606060606060606060f0606060606060606060f0e0e0e0e0e060e060e0e060e0e060e060e0e06060606060606060e0606060e0e0e06 ≠ 0 := by decide +kernel

  have verified4_12 : checkMatrix 4 [12, 12, 3, 3, 0, 0] 0x1457e4508297d297c4308085845294e084e4329060a294408584308450808084408440644084e432929081008062910067b060606291010 ≠ 0 := by decide +kernel

  have verified4_13 : checkMatrix 4 [20, 12, 3, 2, 1, 0] 0x12f2f59083b032f2f08080808082c082c080606080659080680080308080808080846030508060346037f081f2e0817080806060308080306061f2e030806170308080317031f3c061706060317030203 ≠ 0 := by decide +kernel

  have verified4_14 : checkMatrix 4 [28, 12, 3, 3, 1, 0] 0x1034f0308812a083b1f4f4f032f2f08472f08060806030808082e0808062c060308034706060647060506060803472a2a081f2e1f1f0808060308080608063c080806030806030308063c0606061703031f081f1f2e1f1f1f1f17030303021708030806030308031703030217061f3c1f033d060603061703030217 ≠ 0 := by decide +kernel

  have verified4_15 : checkMatrix 4 [48, 12, 2, 2, 1, 1] 0x15b08032c033d83055a0803823b030208033703 ≠ 0 := by decide +kernel

  have verified4_16 : checkMatrix 4 [50, 13, 2, 2, 1, 1] 0x1080806060606860303060606035b082c85080606060508062c03062c0608060803060606060606060306065a084284080806060308063b0806060606060606060606060808060806060606420603060306370303370606060603 ≠ 0 := by decide +kernel

  have verified4_17 : checkMatrix 4 [52, 12, 3, 2, 1, 1] 0x108080603060303082c060308060306060808030346033d461703030217030808030603030306061703030208080317031703023d06031703025c ≠ 0 := by decide +kernel

  have verified4_18 : checkMatrix 4 [60, 12, 3, 3, 1, 1] 0x1050605030302050603060603060606030305030103030606030103063d060606050605060606050306030303020606060306030306030301030306030606060306030303020302020202030103030302020603030205030202 ≠ 0 := by decide +kernel

  have verified4_19 : checkMatrix 4 [28, 28, 3, 3, 3, 0] 0x18a0389882e1703032a2a872a2a03032a2a17032e17031703021f1f1f1f1f1f02021703173c1703021f5d1f ≠ 0 := by decide +kernel

  have verified4_20 : checkMatrix 4 [44, 28, 3, 3, 2, 1] 0x18c170308170303028b17031708031703031703021703080317031703021703171703080303170302170302170202020217030202021703020202171706031703025c02020217 ≠ 0 := by decide +kernel

  have verified4_21 : checkMatrix 4 [60, 28, 3, 3, 3, 1] 0x10303023003030302030203300202030202030303020202020202030202 ≠ 0 := by decide +kernel

  have verified4_22 : checkMatrix 4 [60, 60, 3, 3, 3, 3] 0x10202020202020221 ≠ 0 := by decide +kernel

  have verified5_0_0 : prefixCheck 5 [0, 0, 0, 0, 0] [1950] 0x10109010a010115015001010001000001000a010015008d010101010101010101010101010101010101010101010101010101010101011313130100010001000001010001005e015e01011501150101011509010100000900000000000a0000000000041d01131313010100000100000101000101131313010100010000000101010001021616160000000000000000000000000002160a000000040000000409090109090101090101010109010a130a01010000010a0113130a0101000100000a010101010101010101010101010101010101010101010101010101010101010101130113131301010001000000010101000100130113130101000001010000010101010101010101010101010101010101010101010101010101010101010101010109133101000902160a000000000a130113130100010000010100011602161600000000000000001301131301010000010100000101160216000000000000 ≠ 0 := by decide +kernel

  have verified5_0_1 : prefixCheck 5 [0, 0, 0, 0, 0] [1949] 0x152010101090101010109010101091e010101521e0101011e52010101010101010101090101010101010101010101010101010101010101010101010101010101010101010101010101010101010101515101511e0101011e1e010101011e0901120101090100010b01001201010101010101090100010001000001120100010b010012010101010101010101010101010101010101010101010101010101010101010113011313130100010001000001000001010001010001010101010101010101010101010101010101010101120113120100010b01000b010100010b09010901010a01010101010109010100010f00010a01010001000001000a010100010f000a01010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010113131313010100010000010000000101010001010001010101010101010101010101010101010a130a010100010f000f01010100010f09010001001201010000010a01000000000b1d01010101010101010101010101010113011313010001000100000101000100011313130101000100000001010100010013131d0100000b0100000b09090101090901090101090109090101010909010101090101010101010901090101090101010101010109010109010901010101010101010901010109010101010101090101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101090901091201131201000100120109010901010101010913011312010001000100120101010101010101010101010101010113130113130100010001000001010001000101010101010101010101010101010101011313011301000100010001000101010101010101010101010101010101010101011313011301000100010001000100 ≠ 0 := by decide +kernel

  have verified5_0_2 : prefixCheck 5 [0, 0, 0, 0, 0] [1948, 1945] 0x14848010101480101010101010101010101010101010101010101010101010001000100000100000101000101010101010101010101010101010101010101010101010101010101010b010001000b010b0001010001010b0101010101010101010101010101010101010101010100010001000001010001010101010101010101010101010101010f0100010f00010100010f0101150115010100010b01000b01000b0101000101000101150115011501010101010b15150b15150b1515010101010101010101010101010101010101010101010100000100000101001e0101011e1e010101011e01010101010101010101010101010101010101010101010100010001000001000001010001010001010001000001000000010101000101000100010b01000b010100010b0101000100000001010100010000010000000101010001010100010000010000000101010001010000000000000000000000000000000000010100010000000101010001000000000400040000000000040101000f01000f0101000101000000000b0b0101000000000000000004040000000000000f0b04040f0b0404 ≠ 0 := by decide +kernel

  have verified5_0_3 : prefixCheck 5 [0, 0, 0, 0, 0] [1820, 1818, 1811] 0x10101150101010101010f0100010101151e1e4801010001010101010100010001011501010101010001010100010101010101010001010b010101010101000000000101010001010101000101000000000000040101000101000101000101000101010001010001000001150101000100000101010001010000000000000001000100000f150f041504010101010001011e0101010100010101000001000000000000000001010000000000000000040b0f0b0f0f0b040b040b0453 ≠ 0 := by decide +kernel

  have covered5_0 : PrefixCovered 5 [0, 0, 0, 0, 0] (prefixRows 5 [0, 0, 0, 0, 0]) := by
    rw [show prefixRows 5 [0, 0, 0, 0, 0] = ([1950] ++ ([1949] ++ ([1948, 1945] ++ ([1820, 1818, 1811] ++ [])))) from by decide +kernel]
    exact (prefixJoin verified5_0_0 (prefixJoin verified5_0_1 (prefixJoin verified5_0_2 (prefixJoin verified5_0_3 prefixNil))))

  have verified5_1_0 : prefixCheck 5 [2, 1, 0, 0, 0] [1950] 0x1010112010001940100006531319301002200000000000100009291249022003201000b0000640000000400001b00000000000000000000280400630901090109010a0a00010a1201010b1201010b010112010a00000a0100010000011b011600000001000100000100008f16002801000b000028010101010101010101010101010101010101160116000000010001000001000000010001008e1201010b01010b01010b01010b2216310022020a000022160000310100010000220200041b0000000002100000000000000000000000021b00040000000400041601160000000100010000010000000100011002000000000000000000000016011600000100010000000100010a0200040000000400002216003101000022020a000a000000002402100000000000000000160116000001000100000001000110021000000000000000000000000010021000000000000000092262220a00610909010109010101090a010a000a010000010a160116000001000100000001010101010101010101010101011601160000010001000000010001001601160001000001000001010101010101010101016022220a005f1422160031010000220a02000a00000010021000000000000000001601160000010001000000010001100200000000000000001002100000000000000016011600010000010000011002000000000000 ≠ 0 := by decide +kernel

  have verified5_1_1 : prefixCheck 5 [2, 1, 0, 0, 0] [1949] 0x100012001010109000100206765990101090100011b01000001010160671b66989712010a0001070100200100010400011b00000000000000000000070400381201120012010909010109120100071200010701002001090101090101010101010919010000000001000100000100120100070001070100071919010000000001000100000100000001000101010101010101010101010101010101010112120100070001070100070001070901090109010a0a00010a0901010109010101010109010a00040a0100010400011b01160000000100010000010000010a00040100010400040101010101010101010101010101010101011601160000000100010000010000000100010001010101010101010101010101010a010a0004010001040004010001041201001200010012010a000a010000010a19160000000000000000191901000000010001000000010016011600000100010000000100010049191600000000000000962d09122300951212010012000100120901090109010101010919190100000001000100001919010000000100010000000100010101010101010101010101010101191901000001000001001919010000010000010000 ≠ 0 := by decide +kernel

  have verified5_1_2 : prefixCheck 5 [2, 1, 0, 0, 0] [1948] 0x112010a0001070100200100010000011b00000000000000000000070000071901000000000100010000010000000100011600000001000100000100000001000100120100070001070100070001072200320100010000220000000400001b0000000000000000000000040004011600000001000100000100000001000102100000000000000000000000000000000001160000010001000000010001021b000400000004000400000004000000640000000024000000000000191600000000000000000000000210000000000000000000000000491000000000000000 ≠ 0 := by decide +kernel

  have verified5_1_3 : prefixCheck 5 [2, 1, 0, 0, 0] [1946] 0x11201240101090100011b01000100000b01010101120100010400011b0b000100000b00280100010400010400040101010101010101010101010101010116000000010001000001000000010012010b010b0b010101010b010b0101010b2200010022000000000000000100010000220000000000040000000004040000000400000400040116000000010001000001000000010200000000000000000000011600000001000100000100000001000102040004000000000400000009010a0101150001200100000400001b0100010000010000010015040063010101010101010101010101010101010101160000000100010000010000000100010050130115010115000115010115220001000004009a040404040000000400000400040404040404010a000404010001040001040004010001020004040000000000040000131b0004010000040004010000040404040404040404 ≠ 0 := by decide +kernel

  have verified5_1_4 : prefixCheck 5 [2, 1, 0, 0, 0] [1945] 0x13301090001200101010900010001000701070100120101010101010907010001000701070001070100070100071901000000000100010000010000000101010101010101010101010101010112010700070701000100070107000001070901240101120100011b010001000001010b01011201040100000124010401000001040401000b00000b000028010101010101010101010101010101011600000001000100000100000001000101010101010101010101010101010101010a04000401040100000104040001000104120109070b071507200101150001151b0001070100070100070b0715070712010007070001070100070100070001001201010b0b01010b01010b01010b01010101209b0707070b07150707070b07 ≠ 0 := by decide +kernel

  have verified5_1_5 : prefixCheck 5 [2, 1, 0, 0, 0] [1885] 0x10000010023000000a5330001a40101010a000100000100a32d662da2a16900230000070000200001000f00004a00000000000000000000073800680e120019232d0000230e000720000000192300002d00010001000023250e0000000000000000000000200e0007000007000007250e0000000000000000000019190100000000010001000001000000010001120e0007000000070012011200120109090101091201000012000100010020010a010f0a0101010f01010a1901000000000100010000010019a000380001000f00381919010000000001000100000100000001000101010101010101010101010101010101010119190100000001000100000001009f010a010f0101010f010f0101010f120e0012000000331923002d0001000023250e000000000000000025250e000000000000000000000019190100000001000100000001000125250e000000000000002d9e1223009d120e001200009c1923002d000100002325250e0000000000000000250e0000000000000019190100000001000100000001000125250e00000000000000250e0000000000 ≠ 0 := by decide +kernel

  have verified5_1_6 : prefixCheck 5 [2, 1, 0, 0, 0] [1884] 0x1690023000007000020000100010000230000000000000000000007000007250e000000000000000000000000000000190100000000010001000001000000010001200e000700000700000700000712010a0001000100200100010400011b0000000000000000000000040004190100000000010001000001000000010001160000000100010000010000000100010019010000000100010000000100010a00040100010400040100010400000033000000004a000000000000250e00000000000000000000001916000000000000000000000000254900000000000000 ≠ 0 := by decide +kernel

  have verified5_1_7 : prefixCheck 5 [2, 1, 0, 0, 0] [1882] 0x13301090001200101010a00010001000701000100330101010f01010a07010001000701070001000f00000f00381901000000000100010000010000000101010101010101010101010101010112010700070701000100070107000001070901240101090100011b01000100000101010101090104010400010a0104010000010404010001040001040004010101010101010101010101010101011600000001000100000100000001000101010101010101010101010101010101010a040004010401000001040400010001041201090001070000200101001501001b000100010000010000010715006819010000000001000100000100000001000101010101010101010101010101010101012013000700010700000700010709010a0101001501200f04150404151b01000104000104000f0415040404010a010f0f0101010f01010f010f010101010a00040401000104000104000401000100135001150101001501150101004b1b04040f04150404040f041504 ≠ 0 := by decide +kernel

  have verified5_1_8 : prefixCheck 5 [2, 1, 0, 0, 0] [1881, 1820] 0x1000000000000000000000000000000000000000000000000000000070000070000070000000000000000000000000000000000000000000000000000000000000000000000000004000400000004000000000000000000000000000000000000000000000000000023000001002300000000000000000001000100002307000000000700070000070000070000070e000000000000000000190100000000010001000001000000010e0700070000000007000033010a000120010101090001000100000107010020010f010101010a000f000100000f38000107010007010007190100000000010001000001000000010101010101010101010101010101011901000000000100010000010000000100010a0f010f010f010101010f0f010101010f0023070707000107000007a600000700000700000707070707070e000707000000000007001201000707000107010007010007000100010707070707070707 ≠ 0 := by decide +kernel

  have verified5_1_9 : prefixCheck 5 [2, 1, 0, 0, 0] [1818, 1817, 1690] 0x10101010f01010f010f0101000104000104000401000b01010f010b0f0b0f01010b01000104000104000401000000000004000100010400010400040100010000000004040000010100150100150115010101010000040000040004010001000000343400340000340f04150404150404040f040f0404040404040404a804343e043e150434a73e043e043e000000000000000000000001000100000100000001070000000007000700000007000100010000010000000100010000010000000100000100010000010000000100010401000001040400010001040000070000070000070000000001070100070100070001000107070707070707070700010001000001000000010001000001000000010007010001000701070000010701000100000100000001000000000000000000000001000100000100000001000100040000000004040000000004000100010000010000000100010001000001000000010001000001070000070001070100010400010400040100010000000400000400040000000001000004000401000004040404040404040404 ≠ 0 := by decide +kernel

  have verified5_1_10 : prefixCheck 5 [2, 1, 0, 0, 0] [1689, 1686, 1685, 1625] 0x10000000000070001070100070100070001000000000707000001070100070100070001010b01010b01010b0101000107010007010007000100010f0b01010b0f0f0b0101010f07070707070707070b07150707150707070b070baa3f073f0707010701070001000007010101010101010101010104010404010000000104070100010007010700000b010101010b010b010101071e070b07071e0707070b070b010b010b010101010b01000100000100000001000004000000000101010101010101010101000100000100000001001e000101011e001e0101011e01040100000104040001000000000400000004010000000404000100000404040404040404000100010000010000000101010101010101010101070100010007010700000107010101010101010101010100010000010000000100010101010101010101010101010401000001040400010001040001070000070000070001000101150001150001150101010107a93f34073f07153f ≠ 0 := by decide +kernel

  have verified5_1_11 : prefixCheck 5 [2, 1, 0, 0, 0] [1622, 1621] 0x100000700000000010001000001000000010f010f0f01010101010f00000000070007010001000701070000010707070707070707010701070001000007010101010101010101010104010404010000000104000100010000010000000101010101010101010101070000010007000700000107010f010101010f0f01010104010000010404000100001e010101001e1e010101001e040f04041e0404040f041e04 ≠ 0 := by decide +kernel

  have covered5_1 : PrefixCovered 5 [2, 1, 0, 0, 0] (prefixRows 5 [2, 1, 0, 0, 0]) := by
    rw [show prefixRows 5 [2, 1, 0, 0, 0] = ([1950] ++ ([1949] ++ ([1948] ++ ([1946] ++ ([1945] ++ ([1885] ++ ([1884] ++ ([1882] ++ ([1881, 1820] ++ ([1818, 1817, 1690] ++ ([1689, 1686, 1685, 1625] ++ ([1622, 1621] ++ [])))))))))))) from by decide +kernel]
    exact (prefixJoin verified5_1_0 (prefixJoin verified5_1_1 (prefixJoin verified5_1_2 (prefixJoin verified5_1_3 (prefixJoin verified5_1_4 (prefixJoin verified5_1_5 (prefixJoin verified5_1_6 (prefixJoin verified5_1_7 (prefixJoin verified5_1_8 (prefixJoin verified5_1_9 (prefixJoin verified5_1_10 (prefixJoin verified5_1_11 prefixNil))))))))))))

  have verified5_2_0 : prefixCheck 5 [6, 1, 1, 0, 0] [1950] 0x1ac110554003054050105050105050000003000010000050505050505050502110003050000210000050200000000000000020000000000050011006a00010000050203030003030000000003390300110000110302180018050027ab000500050200000000000000000000004b000d0027000d051a111a00141a0300393902000314050021000005020200000000001405000021000100050402030003000000030202000000000000000000020200000000000402000300000005050a1c0500274b0a010a0018050501050501050105020100000000000100000100004b050027000500270201000000000100010000000005050105010501050105051a2b1a181a000000140a021800140500000021000100000502020000000000000000000002020000000000000002020000000000000000020200000000000000000201000000000100000000010202000000000000000000000002020000000000000035051c1a18141a0000140a020014050000210001000502020000000000000002020000000000000202000000000002010000000100000001020200000000000000020200000000 ≠ 0 := by decide +kernel

  have verified5_2_1 : prefixCheck 5 [6, 1, 1, 0, 0] [1948] 0x15401050001000000000005050505051100050000000000000000010000050300000011110005000000000000000000050300000000030000280318000500000500000000000000000000000000002800000c021100030500002100000502000000000000000200000000000500000021000100000502030300030300000000030203000300000003020000000000000000000000000202000000000000000004020300030000000300010a0a0018050100050501050100050100000000000100000100050000000000000000000000050000280005000028020100000000000100000100000000000505010005010501000501050218180018050000002100010000050200000000000000000000020000000000000000000000020000000000000000020200000000000000000000000000000201000000000100000000010202000000000000000000000002180005000000ad0000000005020000000000000000000004000000000000000400000000000000000202000000000000000004050000000000000000000002020000000000000000000000040400000000000000 ≠ 0 := by decide +kernel

  have verified5_2_2 : prefixCheck 5 [6, 1, 1, 0, 0] [1945, 1942] 0x1af05050005030003180311010500010000050505050305030000000003010000050303030303030303110311000500000000000500050300000000030300270027000d0203030500210000050203030000030500002100010005020300030000000302000000000000000000040203000000000403030503210303050203000300000503006a030100050403030303030303020300030300000003000402000300000004040303030303ae6b05010501000505110105000100000000000105010005030100000103030000000503284c05050505000500000500006c05284d011100031105010505010501000000000001000005010505010501050103030003030100000103030500272700050005002702010000000001000100000004010300030301000103000003056b054c0505050505050100050501050100050100050505050505050505010505010501050105010105050505050505 ≠ 0 := by decide +kernel

  have verified5_2_3 : prefixCheck 5 [6, 1, 1, 0, 0] [1820, 1818] 0x111000500000000000000000100000503000000000303000000000303000000000000000002000000000000000000000000000203030003030000000003030000034c010500000500000000000000000000000000000500004d010000000000010000010000000000050000050105000005010518000000000500000000000000000000000000000000000002000000000000000000000000000005000000000000000000000400000000000000000000000005000000000000000000050300000000030000000300000000000000000200000000000000000203000300000003004a000500000500000000000000000000000000000500000705000000000000000000000000000005000005000500000500051800000000050000000000000000000000000000000000000200000000000000000000000000000500000000000000000000020000000000000000000000000000000500000000000000000000000000000004000000000000000005000000000000000000000400000000000000000000004900000000000000 ≠ 0 := by decide +kernel

  have verified5_2_4 : prefixCheck 5 [6, 1, 1, 0, 0] [1817, 1814, 1625, 1622, 1430, 1422] 0x103050303030103050003000303000300000004030303030303050003030100050303030303000000030002030300000003b50303030303b40303036d030303030303040303030303b3036d030303b2010503010303010501050301000001030300050005002701030300030103010000031103050301000003050105030303030303030305000503270103000303010001030000040303030303030303030303b105010501000505030501000503030505050505050501050501050105010501050305270305010503050103b0050505050505050505050505050505050500050300030003000100000503000000000300000003000000000000000002030300000300000003050300000000030100000503030303030303030303030000000003030002030003000000030004030303030303030311010500010000000000010501000503010000010303000000000303000500000500002801000000000001000001000000000103030003030100000103030000034c0505050105000005000005000005000005050505050501000505010501000501000501010505050505050505 ≠ 0 := by decide +kernel

  have covered5_2 : PrefixCovered 5 [6, 1, 1, 0, 0] (prefixRows 5 [6, 1, 1, 0, 0]) := by
    rw [show prefixRows 5 [6, 1, 1, 0, 0] = ([1950] ++ ([1948] ++ ([1945, 1942] ++ ([1820, 1818] ++ ([1817, 1814, 1625, 1622, 1430, 1422] ++ []))))) from by decide +kernel]
    exact (prefixJoin verified5_2_0 (prefixJoin verified5_2_1 (prefixJoin verified5_2_2 (prefixJoin verified5_2_3 (prefixJoin verified5_2_4 prefixNil)))))

  have verified5_3_0 : prefixCheck 5 [14, 1, 1, 1, 0] [1950] 0x1051a2b1c03181a0000140402030300032b2b030005001c055db61405000030000005050505051a00141c001c000d360202000000000202000000001c05001c1c000005020200000000000000000000361c000d000d0035052b1a03141a00140402030014050021000502020000000000040200003505141a14141a0000141a00001402020000000002020000140500002100000502020000000000000002020000000000000002020000000002020000000000000000020200000000143505141a00141a001402020000140500210005020200000000000202000002020000000002020000 ≠ 0 := by decide +kernel

  have verified5_3_1 : prefixCheck 5 [14, 1, 1, 1, 0] [1948, 1934] 0x104030303032b03030503033003030505050203030003020303000305001c1c00000502000000000000000000001c000d000d00052b031a0314040403036e050321030504020300030000040403030203030300032b18030003020303000326030005000000300000050000b70000050505050502000000000000020000000000051c001c0000051c11001100001111020000000000020000000004000000000500000c40000000050200000000000000000004000000000000000000002600000c000c0000051a2b1a03031a000014040203030003040203001405000021000005020200000000000000020200000000000000040203000000051a141a00141a00001a000000140202000000000002020000000002020000000014050000002100000005020200000000000000000002020000000000000000000002020000000000000002020000000000000002020000000000000000000000000002020000000000000000051a141c00001c000026020200000000040400001c0500004000000502020000000000000004040000000000000002020000000002020000000000000000040400000000 ≠ 0 := by decide +kernel

  have verified5_3_2 : prefixCheck 5 [14, 1, 1, 1, 0] [1944, 1937, 1932, 1820] 0x10303030000000005050000000000000500001111000000000000050000000000000000000000000c000002030300030403000500004000000502000000000000000400000000000000040203000000020000000000020000000004000000000500000040000000050200000000000000000004000000000000000000000400000000000000020200000000000000020200000000000000000000000000020200000000000000000400000000040000050000400000050400000000000000040000000000000004040000000004040000000000000000040400000000030303030303b80505180303030000000005050000000000000000000500000000000000000c000c00006c0c050000000c00000d4d0c ≠ 0 := by decide +kernel

  have verified5_3_3 : prefixCheck 5 [14, 1, 1, 1, 0] [1818, 1806, 910] 0x1710303ba03030303050303030000000370005571036e037003b9040303030303555503030303030303030305050303030300000500001111030303000000050000000000000000000000000c000004030303030403030503032103030502030300030300000203030003000000040403030303180303030303000000000000050505000000000000000000050000000d0d0000000000000000000500000000000000000c000c000000000000050000000000000000000000004d0000020303030003020303000302030300030500000021000000050200000000000000000002000000000000000000000200000000000000040203030003000000020000000000020000000000000200000000000000050000002100000005020000000000000000000200000000000000000000020000000000000000000000020200000000000000000000000002020000000000000000000000000002000000000004000000000200000000050000006f00000005040000000000000000000200000000000000000000040000000000000002020000000000000002020000000000000000000000000004040000000000000000 ≠ 0 := by decide +kernel

  have covered5_3 : PrefixCovered 5 [14, 1, 1, 1, 0] (prefixRows 5 [14, 1, 1, 1, 0]) := by
    rw [show prefixRows 5 [14, 1, 1, 1, 0] = ([1950] ++ ([1948, 1934] ++ ([1944, 1937, 1932, 1820] ++ ([1818, 1806, 910] ++ [])))) from by decide +kernel]
    exact (prefixJoin verified5_3_0 (prefixJoin verified5_3_1 (prefixJoin verified5_3_2 (prefixJoin verified5_3_3 prefixNil))))

  have verified5_4_0 : prefixCheck 5 [30, 1, 1, 1, 1] [1950, 1948, 1944, 1820] 0x1020000000000000400000000001c1100000004000000000400000000000004000000000000260000001a141c00261c0000000202000000000202000000000000040400000000000004040000000202000000000000000202000000bd14260000040400000000040400000004040000000404001c1800180200000000000200000000000004000000000000000200000000000026000c00000000bc000d002600000c000000bb0c0d1c391a0000141c1100020200000000000002020000000000391c110000001a141c00261c00000c02020000000002020000000000000404000000000000262600000035141a14141a0014141a00000002020000000002020000000000000202000000000000020200000002020000000000000002020000001c141a14261c000002020000000004040000000202000000040400720036726f1c141a00141c1c000d02020000000202000000000000361c00001435141a14141a0000020200000000020200000002020000000202001435141a00020200000202000202 ≠ 0 := by decide +kernel

  have verified5_4_1 : prefixCheck 5 [30, 1, 1, 1, 1] [1818, 1816, 1810] 0x100000d0000000c000000000d1118000000000000000000000000000000000000000000000000000000000c1c18180018020000000000040000000000000200000000000000360d00000000000200000000000200000000000004000000000000000200000000000026000c00000000020000000004000000000000040000000000001c0000001a141a00141a0000141a000000020200000000000202000000000000020200000000000000020200000000000002020000000000000202000000000000020200000000000000000000000202000000000000001c361a00141c0000000202000000000404000000000000020200000000000004040000000202000000000000000404000000 ≠ 0 := by decide +kernel

  have covered5_4 : PrefixCovered 5 [30, 1, 1, 1, 1] (prefixRows 5 [30, 1, 1, 1, 1]) := by
    rw [show prefixRows 5 [30, 1, 1, 1, 1] = ([1950, 1948, 1944, 1820] ++ ([1818, 1816, 1810] ++ [])) from by decide +kernel]
    exact (prefixJoin verified5_4_0 (prefixJoin verified5_4_1 prefixNil))

  have verified6_0_0 : prefixCheck 6 [0, 0, 0, 0] [975] 0x11832020d1b3218021810021d02031d020c0c1d0202020202020202020202020204020303030202030202020202020202021d020c030c020203020c021d0c0d731b020d021d02030c0c0202030203730c0d0d0c0d622402031d3926be0a24100202100a110224020202020202020202020202022411021102021110101d021d1d02030c1d0202020202020202020202020202040203030302020302031d02030c0202030c1010101002101002020210020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020a10101d02031d02020202020202040203030202030302020202020202020202040203020302031b021b5f36610a1002100a020d1b02020202020202020202020202021b020d02020d10101010020210020202020202020202020202020202020202020202020202020202020202020210100210020202020202020202020202020202020202 ≠ 0 := by decide +kernel

  have verified6_0_1 : prefixCheck 6 [0, 0, 0, 0] [974] 0x102020202020d020d03020d020202020202020c03020c0d02030d02031102110202110d110d1111181802180202020202030203030203020303030202030d02030d0203020d0203030302020303030202030303030303030203030302020302030c030c030303030c02030c0203030d0d0203030303030c0c03030303030d0c0c0c0d0c0c3218320202021032181802181b021003021b0d02031b0202020202020403020303020302020202020202021b0d02030d0203020d10021d02031d020c031d0202020202020202020202020204020303030202030202020202020202021d020c030c020203020c1b021d03030d0a0202020202040302030302030203040203030302020302030a03030d0203030d1010100210100202101002020210020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202021b1b1002101b0302031b020202020204030203030203020302020202020202020202040302030203020302020202020202020202020202040302030203020302032402031d11030a020202020202020402030302032411021102021110033a03030c3a0402030302040203030302020302040303030303030303031d03030c0303030c10101d021d1d0203031d02020202020202020202020202020402030303020203020304020303020203030202020202020202020202020202020202020202020202bf101d03033a0402030302030204030303030303030402030302020303020204030303030303 ≠ 0 := by decide +kernel

  have verified6_0_2 : prefixCheck 6 [0, 0, 0, 0] [972] 0x1181102020d02020203030c0302030202030303021103020203030303020303110c0c110c1802020303030302030303030303030c0d0c0d0c0d0c0d0c0d ≠ 0 := by decide +kernel

  have verified6_0_3 : prefixCheck 6 [0, 0, 0, 0] [910] 0x102020d0202030c020302030d1111180202030303030203030d030303030303030303030303030341030303030303030303030c0c4141181802180202020202030203030203020303030202030d02030d0203020d0203030302020303030202030303030303030203030302020302030c030c030303030c02030302030303030203030303030303030303030303030c0303030c10021d02031d0203031d020202020202020202020202020402030303020203020202020202020202040203030302020302030402030303020203020303020202020202020202020202020202020202020202020202021b021d0303030a0202020202040302030302030203040203030302020302030403030302030303020202020202020202020202020403020302030203020302030303020203030303031103110203110303030303030303030303030303030303030303030303410303034110033a0303033a040203030204020303030202030204030303030303030303040303030303030304020303030202030203030202040203030202030302024a03033a0403030303030353030303030303030403030303030303030353030303030303 ≠ 0 := by decide +kernel

  have verified6_0_4 : prefixCheck 6 [0, 0, 0, 0] [909] 0x1181102030d02020302020c030303020302110d0d0d1102020d02020203030c0302030202030303021103020203030303020303110c0c110c180203030203030303030d02020303030302030303030303030c020303030303030303030d0d0c0d111102031102020202020d020d03020d0202020202020202020202020c0c0302020c03030203030302030302030202020202020211030311030302110303020303020202020202020303030202030303020303020203031103110302030311020202020203020303020302030303020203030203030203020302030303020203020303030d0d02030303030d100210020210020202100202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202022403240202100303022404030302030302020202020202020202020202020204030302030302020304030302030302020303020202020202020202020202020202020202020202020204030302030302020303020203181802180302030302030303030303030203030203020d03030d0303030d0202020202030203030203020303030202030302030302030203020c030c020203020c03020302030303030303030303030303020303030303030d0303030d1b021003021b0302031b020202020202040302030302030202020202020202040302030302030203020202020202020202020403020303020302030203020202020202020202020202020202020202020202020202027403100303037404030203020403030303030303030403020303020302030204030303030303030403020303020302030203020204030303030303030303 ≠ 0 := by decide +kernel

  have covered6_0 : PrefixCovered 6 [0, 0, 0, 0] (prefixRows 6 [0, 0, 0, 0]) := by
    rw [show prefixRows 6 [0, 0, 0, 0] = ([975] ++ ([974] ++ ([972] ++ ([910] ++ ([909] ++ []))))) from by decide +kernel]
    exact (prefixJoin verified6_0_0 (prefixJoin verified6_0_1 (prefixJoin verified6_0_2 (prefixJoin verified6_0_3 (prefixJoin verified6_0_4 prefixNil)))))

  interval_cases d
  · simp only [tinyReps,List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_sound hd hd' hf hs hcols verified4_0
    · exact check_sound hd hd' hf hs hcols verified4_1
    · exact check_sound hd hd' hf hs hcols verified4_2
    · exact check_sound hd hd' hf hs hcols verified4_3
    · exact check_sound hd hd' hf hs hcols verified4_4
    · exact check_sound hd hd' hf hs hcols verified4_5
    · exact check_sound hd hd' hf hs hcols verified4_6
    · exact check_sound hd hd' hf hs hcols verified4_7
    · exact check_sound hd hd' hf hs hcols verified4_8
    · exact check_sound hd hd' hf hs hcols verified4_9
    · exact check_sound hd hd' hf hs hcols verified4_10
    · exact check_sound hd hd' hf hs hcols verified4_11
    · exact check_sound hd hd' hf hs hcols verified4_12
    · exact check_sound hd hd' hf hs hcols verified4_13
    · exact check_sound hd hd' hf hs hcols verified4_14
    · exact check_sound hd hd' hf hs hcols verified4_15
    · exact check_sound hd hd' hf hs hcols verified4_16
    · exact check_sound hd hd' hf hs hcols verified4_17
    · exact check_sound hd hd' hf hs hcols verified4_18
    · exact check_sound hd hd' hf hs hcols verified4_19
    · exact check_sound hd hd' hf hs hcols verified4_20
    · exact check_sound hd hd' hf hs hcols verified4_21
    · exact check_sound hd hd' hf hs hcols verified4_22
  · simp only [tinyReps,List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl
    · exact prefix_sound hd hd' hf hs hcols covered5_0
    · exact prefix_sound hd hd' hf hs hcols covered5_1
    · exact prefix_sound hd hd' hf hs hcols covered5_2
    · exact prefix_sound hd hd' hf hs hcols covered5_3
    · exact prefix_sound hd hd' hf hs hcols covered5_4
  · simp only [tinyReps,List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with rfl
    · exact prefix_sound hd hd' hf hs hcols covered6_0
private theorem encodeRow (n : ℕ) (P : ℕ → Prop) :
    ∃ a < 2 ^ n, ∀ i < n, a.testBit i = true ↔ P i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := ih
    have hpow : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    by_cases h : P n
    · refine ⟨2^n ||| a,Nat.or_lt_two_pow hpow (ha.trans hpow),?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
          hi.ne',false_or,hs i hi]
      · simp [Nat.testBit_or,h]
    · refine ⟨a,ha.trans hpow,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hs i hi
      · simp [h,Nat.testBit_lt_two_pow ha]

private theorem tinyBounds (d : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 6) :
    ∀ H ∈ tinyReps d, H.length = 10-d ∧ ∀ a ∈ H, a < 2^(10-d) := by
  interval_cases d <;> decide +kernel

private theorem rightInvariant {d : ℕ} (p : Equiv.Perm (Fin 11))
    (hf : ∀ i : Fin 11, i.val < d ∨ i.val = 10 → p i = i)
    {i : Fin 11} (hi : d ≤ i.val) : d ≤ (p i).val := by
  by_contra! h
  have he := p.injective (hf (p i) (.inl h))
  exact hi.not_gt (he ▸ h)

private theorem digits_sum211 (m a : ℕ) (ha : a < 2 ^ m) :
    (∑ i ∈ range m, if a.testBit i then 2 ^ i else (0 : ℕ)) = a := by
  induction m generalizing a with
  | zero => simp at ha; simp [ha]
  | succ m ih =>
    have hp : 0 < (2 : ℕ)^m := by positivity
    have hu : a / 2^m < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ,mul_comm] using ha)
    have hh := ih (a % 2^m) (Nat.mod_lt _ hp)
    have hsum : (∑ i ∈ range m, if a.testBit i then 2^i else (0:ℕ)) = a % 2^m := by
      refine Eq.trans ?_ hh
      apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow,mem_range.mp hi]
    rw [sum_range_succ,hsum,Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt hu]
    conv_rhs => rw [← Nat.mod_add_div a (2^m)]
    have h : a / 2^m = 0 ∨ a / 2^m = 1 := (show ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 by omega) _ hu
    rcases h with h | h <;> simp [h]

private theorem code_key211 (d a : ℕ) (ha : a < 2 ^ (10-d)) :
    key d a = ∑ i : Fin (10-d), if a.testBit i.val then 64+2^i.val else (0:ℕ) := by
  rw [key,pop,card_filter,sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if a.testBit i then 64+2^i else (0:ℕ))]
  conv_lhs => rhs; rw [← digits_sum211 _ a ha]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : a.testBit i <;> simp
private def leftPos211 (d : ℕ) (hd : d ≤ 6) (i : Fin d) : Fin 11 :=
  ⟨i.val,by omega⟩

private def rightPos211 (d : ℕ) (i : Fin (10-d)) : Fin 11 :=
  ⟨d+i.val,by omega⟩

private def rename211 {d : ℕ} (hd : d ≤ 6) (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin (10-d))) (i : Fin 11) : Fin 11 :=
  if hi : i.val < d then leftPos211 d hd (p ⟨i.val,hi⟩)
  else if hi' : i.val < 10 then rightPos211 d (q ⟨i.val-d,by omega⟩)
  else 10

private theorem rename_left211 {d : ℕ} (hd : d ≤ 6) (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin (10-d))) (i : Fin d) :
    rename211 hd p q (leftPos211 d hd i) = leftPos211 d hd (p i) := by
  simp [rename211,leftPos211,i.isLt]

private theorem rename_right211 {d : ℕ} (hd : d ≤ 6) (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin (10-d))) (i : Fin (10-d)) :
    rename211 hd p q (rightPos211 d i) = rightPos211 d (q i) := by
  have hh : d + i.val < 10 := by omega
  simp [rename211,rightPos211,hh]

private theorem rename_center211 {d : ℕ} (hd : d ≤ 6) (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin (10-d))) :
    rename211 hd p q 10 = 10 := by
  have h : ¬ (10:ℕ) < d := by omega
  simp [rename211,h]

private theorem rename_inverse211 {d : ℕ} (hd : d ≤ 6) (p : Equiv.Perm (Fin d))
    (q : Equiv.Perm (Fin (10-d))) (i : Fin 11) :
    rename211 hd p.symm q.symm (rename211 hd p q i) = i := by
  by_cases hi : i.val < d
  · obtain ⟨j,rfl⟩ : ∃ j, leftPos211 d hd j = i := ⟨⟨i.val,hi⟩,rfl⟩
    rw [rename_left211,rename_left211,Equiv.symm_apply_apply]
  by_cases hi' : i.val < 10
  · obtain ⟨j,rfl⟩ : ∃ j, rightPos211 d j = i :=
      ⟨⟨i.val-d,by omega⟩,Fin.ext (Nat.add_sub_of_le (by omega))⟩
    rw [rename_right211,rename_right211,Equiv.symm_apply_apply]
  have hi'' : i = 10 := Fin.ext (by change i.val = 10; omega)
  rw [hi'',rename_center211,rename_center211]
private theorem encode_cross211 (d : ℕ) (H : List ℕ) (G : Fin d → Fin (10-d) → Prop)
    (hs : ∀ i j : Fin (10-d), (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val) :
    ∃ (p : Equiv.Perm (Fin d)) (q : Equiv.Perm (Fin (10-d))),
      (∀ i j : Fin (10-d), (H.getD i.val 0).testBit j.val =
        (H.getD (q i).val 0).testBit (q j).val) ∧
      ∃ L : List ℕ, L.length = d ∧ (∀ a ∈ L, a < 2 ^ (10-d)) ∧
        L.Pairwise (fun a b => key d b ≤ key d a) ∧ colsOk d H L ∧
        ∀ i : Fin d, ∀ j : Fin (10-d),
          G (p i) (q j) ↔ (L.getD i.val 0).testBit j.val = true := by
  obtain ⟨p,q,hq,h₁,h₂⟩ := double_sort d H G hs
  choose row bound bits using fun i : Fin d =>
    encodeRow (10-d) (fun k => ∃ j : Fin (10-d), j.val = k ∧ G (p i) (q j))
  have hg (i : Fin d) (j : Fin (10-d)) :
      (row i).testBit j.val = true ↔ G (p i) (q j) := by
    rw [bits _ _ j.isLt]
    exact ⟨fun ⟨k,he,h⟩ => (show k = j from Fin.ext he) ▸ h, fun h => ⟨j,rfl,h⟩⟩
  let L := List.ofFn row
  have he (i : Fin d) : L.getD i.val 0 = row i := by
    dsimp only [L]
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  refine ⟨p,q,hq,L,List.length_ofFn,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact bound _
  · apply List.pairwise_ofFn.mpr
    intro i j ij
    simp only [code_key211 _ _ (bound i), code_key211 _ _ (bound j), hg]
    exact h₁ i j ij
  · intro i j ij eq
    simp only [he,hg]
    exact h₂ i j ij eq
  · intro i j
    rw [he,hg]
private theorem matchRel {V : Type} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (d : ℕ) (H L : List ℕ) (e : Fin 11 ≃ V) (hd' : d ≤ 6)
    (center : ∀ i : Fin 11, G.Adj (e i) (e 10) ↔ i.val < d)
    (right : ∀ i j : Fin 11, d ≤ i.val → i.val < 10 → d ≤ j.val → j.val < 10 →
        (G.Adj (e i) (e j) ↔ (H.getD (i.val-d) 0).testBit (j.val-d) = true))
    (cross : ∀ i j : Fin 11, i.val < d → d ≤ j.val → j.val < 10 →
        (G.Adj (e i) (e j) ↔ (L.getD i.val 0).testBit (j.val-d) = true)) :
    ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ rel d H L i.val j.val = true := by
  intro i j
  have n10 : ¬ (10 : ℕ) < d := by omega
  by_cases hi : i.val = 10
  · have eq : i = 10 := Fin.ext hi
    rw [eq,adj_comm,center]
    simp [rel,n10]
  by_cases hj : j.val = 10
  · have eq : j = 10 := Fin.ext hj
    rw [eq,center]
    simp [rel,n10]
  have hi' : i.val < 10 := by omega
  have hj' : j.val < 10 := by omega
  by_cases il : i.val < d
  · by_cases jl : j.val < d
    · have hno : ¬ G.Adj (e i) (e j) := by
        intro h
        exact ht _ (is3Clique_triple_iff.mpr ⟨(center i).mpr il,h,((center j).mpr jl).symm⟩)
      simp [rel,il,jl,hno]
    · simpa only [rel,if_pos il,if_neg jl,if_neg hj] using
        cross i j il (le_of_not_gt jl) hj'
  · by_cases jl : j.val < d
    · rw [adj_comm]
      simpa only [rel,if_neg il,if_pos jl,if_neg hi] using
        cross j i jl (le_of_not_gt il) hi'
    · simpa [rel,il,jl,hi,hj] using
        right i j (le_of_not_gt il) hi' (le_of_not_gt jl) hj'

/-- A relabeling preserving H, ordering both rows and twins in the right block. -/
private theorem embed211 {V : Type} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (d : ℕ) (H : List ℕ) (e : Fin 11 ≃ V) (hd : d ≤ 6)
    (hc : ∀ i : Fin 11, G.Adj (e i) (e 10) ↔ i.val < d)
    (hr : ∀ i j : Fin 11, d ≤ i.val → i.val < 10 → d ≤ j.val → j.val < 10 →
        (G.Adj (e i) (e j) ↔ (H.getD (i.val-d) 0).testBit (j.val-d) = true)) :
    ∃ (e' : Fin 11 ≃ V) (L : List ℕ), L.length = d ∧ (∀ a ∈ L, a < 2 ^ (10-d)) ∧
      L.Pairwise (fun a b => key d b ≤ key d a) ∧ colsOk d H L ∧
      ∀ i j : Fin 11, G.Adj (e' i) (e' j) ↔ rel d H L i.val j.val = true := by
  have hh (i j : Fin (10-d)) :
      G.Adj (e (rightPos211 d i)) (e (rightPos211 d j)) ↔
        (H.getD i.val 0).testBit j.val = true := by
    simpa [rightPos211] using hr (rightPos211 d i) (rightPos211 d j)
      (by simp [rightPos211]) (by simp only [rightPos211]; omega)
      (by simp [rightPos211]) (by simp only [rightPos211]; omega)
  have symm (i j : Fin (10-d)) :
      (H.getD i.val 0).testBit j.val = (H.getD j.val 0).testBit i.val := by
    apply Bool.eq_iff_iff.mpr
    rw [← hh,← hh,adj_comm]
  obtain ⟨p,q,hq,L,hL,hLb,horder,hcols,hcross⟩ :=
    encode_cross211 d H (fun i j => G.Adj (e (leftPos211 d hd i)) (e (rightPos211 d j))) symm
  let σ : Equiv.Perm (Fin 11) :=
    ⟨rename211 hd p q,rename211 hd p.symm q.symm,
     rename_inverse211 hd p q,rename_inverse211 hd p.symm q.symm⟩
  refine ⟨σ.trans e,L,hL,hLb,horder,hcols,matchRel G ht d H L (σ.trans e) hd ?_ ?_ ?_⟩
  · intro i
    change G.Adj (e (rename211 hd p q i)) (e (rename211 hd p q 10)) ↔ _
    rw [rename_center211,hc]
    by_cases hi : i.val < d
    · obtain ⟨j,rfl⟩ : ∃ j, leftPos211 d hd j = i := ⟨⟨i.val,hi⟩,rfl⟩
      rw [rename_left211]
      exact iff_of_true (p j).isLt hi
    · simp [rename211,hi]
      split
      · simp [rightPos211]
      · change d ≤ (10:ℕ)
        omega
  · intro i j hi hi' hj hj'
    obtain ⟨k,rfl⟩ : ∃ k, rightPos211 d k = i :=
      ⟨⟨i.val-d,by omega⟩,Fin.ext (Nat.add_sub_of_le hi)⟩
    obtain ⟨l,rfl⟩ : ∃ l, rightPos211 d l = j :=
      ⟨⟨j.val-d,by omega⟩,Fin.ext (Nat.add_sub_of_le hj)⟩
    change G.Adj (e (rename211 hd p q _)) (e (rename211 hd p q _)) ↔ _
    rw [rename_right211,rename_right211,hh,← hq]
    simp [rightPos211]
  · intro i j hi hj hj'
    obtain ⟨k,rfl⟩ : ∃ k, leftPos211 d hd k = i := ⟨⟨i.val,hi⟩,rfl⟩
    obtain ⟨l,rfl⟩ : ∃ l, rightPos211 d l = j :=
      ⟨⟨j.val-d,by omega⟩,Fin.ext (Nat.add_sub_of_le hj)⟩
    change G.Adj (e (rename211 hd p q _)) (e (rename211 hd p q _)) ↔ _
    rw [rename_left211,rename_right211]
    simpa [leftPos211,rightPos211] using hcross k l
theorem residual_cut {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : A → Finset V)
    (hA : Fintype.card A = 11) (hV : Fintype.card V = 11)
    (ht : G.CliqueFree 3)
    (he : 40 ≤ ∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0)
    (hI : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ G.Adj x y)
    (hs : ∀ a, 5 ≤ (T a).card ∧ (T a).card ≤ 7)
    (hcover : ∀ x, ∃ a, x ∈ T a) :
    ∃ W : Finset V, (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
      2 * ∑ a : A, min (W ∩ T a).card (1 + (T a \ W).card) ≤ (38 : ℕ) := by
  obtain ⟨d,hd,hd',e,_,hmax,hcenter,hI4⟩ := normal_form G T hV he hI hs hcover
  let G₀ := G.comap e
  have hfree : ∀ i j k, G₀.Adj i j → G₀.Adj j k → ¬ G₀.Adj i k := by
    intro i j k hij hjk hik
    exact ht _ (is3Clique_triple_iff.mpr ⟨show G.Adj (e i) (e j) from hij,
      show G.Adj (e i) (e k) from hik,show G.Adj (e j) (e k) from hjk⟩)
  obtain ⟨π,hπ,H,hH,hright⟩ := tiny_rep G₀ d hd hd' hfree hI4
  let e₁ := π.trans e
  have center (i : Fin 11) : G.Adj (e₁ i) (e₁ 10) ↔ i.val < d := by
    change G.Adj (e (π i)) (e (π 10)) ↔ _
    rw [hπ 10 (.inr rfl), hcenter]
    by_cases hi : i.val < d
    · rw [hπ _ (.inl hi)]
    · exact iff_of_false (not_lt.mpr (rightInvariant π hπ (le_of_not_gt hi))) hi
  obtain ⟨e₂,L,hL,hLb,horder,hcols,hr⟩ := embed211 G ht d H e₁ hd' center hright
  obtain ⟨hHl,hHb⟩ := tinyBounds d hd hd' H hH
  have hf := label_fits G d H L e₂ hd hd' hHl hHb hL hLb hr ht he hmax
  exact wins_transfer G T hA hI hs d H L e₂ hr (all_wins d H L hd hd' hH hf horder hcols)

end Split211
end

/- Split at a vertex of degree eleven and extend a cut over its independent
neighbourhood. The ordered row splitting follows the degree-twelve argument in
Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2 (open-math-agents). -/
open Finset SimpleGraph
open scoped Classical
namespace Transfer23

private lemma parts {G : SimpleGraph (Fin 23)} {v : Fin 23}
    {A B : Finset (Fin 23)} (hA : A = G.neighborFinset v) (hB : B = Aᶜ.erase v) :
    (v ∉ A) ∧ (v ∉ B) ∧ Aᶜ = insert v B ∧
      ∀ i ∈ B, ¬ G.Adj v i := by
  have hn : v ∉ A := by rw [hA]; exact G.notMem_neighborFinset_self _
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [hB]
    exact notMem_erase _ _
  · rw [hB, insert_erase (mem_compl.mpr hn)]
  · intro i hi
    rw [hB] at hi
    have h := mem_compl.mp (mem_of_mem_erase hi)
    rw [hA,G.mem_neighborFinset] at h
    exact h

private lemma separate {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    {v : Fin 23} {A : Finset (Fin 23)} (hA : A = G.neighborFinset v) :
    ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
  subst A
  intro a ha b hb hab
  exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v a).mp ha,
    (G.mem_neighborFinset v b).mp hb,hab⟩)

/-- The neighbourhood is independent and the centre has no neighbours in B.
Split a symmetric edge count into internal pairs and the two cross terms. -/
private theorem splitMatrix {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    {v : Fin 23} {A B : Finset (Fin 23)} (hA : A = G.neighborFinset v)
    (hB : B = Aᶜ.erase v) (w : Fin 23 → Fin 23 → ℕ)
    (sym : ∀ i j, w i j = w j i) (off : ∀ i j, ¬ G.Adj i j → w i j = 0) :
    (∑ i, ∑ j, w i j) =
      (∑ i : ↥B, ∑ j : ↥B, w i.val j.val) +
      2 * ∑ a : ↥A, (w a.val v + ∑ j : ↥B, w a.val j.val) := by
  obtain ⟨_,hvB,hout,hfree⟩ := parts hA hB
  have aa : (∑ i ∈ A, ∑ j ∈ A, w i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => off i j (separate tri hA i hi j hj)
  have ac : (∑ i ∈ A, ∑ j ∈ Aᶜ, w i j) =
      ∑ i : ↥A, (w i.val v + ∑ j : ↥B, w i.val j.val) := by
    rw [sum_subtype A (fun _ => Iff.rfl)]
    refine sum_congr rfl fun i _ => ?_
    rw [hout, sum_insert hvB, sum_subtype B (fun _ => Iff.rfl)]
  have ca : (∑ i ∈ Aᶜ, ∑ j ∈ A, w i j) = ∑ i ∈ A, ∑ j ∈ Aᶜ, w i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sym j i
  have cc : (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, w i j) = ∑ i : ↥B, ∑ j : ↥B, w i.val j.val := by
    have hz : (∑ j ∈ Aᶜ, w v j) = 0 := by
      refine sum_eq_zero fun j hj => off v j ?_
      have h := mem_compl.mp hj
      rw [hA, G.mem_neighborFinset] at h
      exact h
    have reduce (g : Fin 23 → ℕ) : (∑ x ∈ Aᶜ, g x) = g v + ∑ x ∈ B, g x :=
      by rw [hout,sum_insert hvB]
    rw [reduce,hz,zero_add,sum_subtype B (fun _ => Iff.rfl)]
    refine sum_congr rfl fun i _ => ?_
    rw [reduce, sym i.val v, off v _ (hfree _ i.property), zero_add,
      sum_subtype B (fun _ => Iff.rfl)]
  rw [← sum_add_sum_compl A]
  simp_rw [← sum_add_sum_compl A (w _)]
  rw [sum_add_distrib (s := A), sum_add_distrib (s := Aᶜ)]
  rw [aa,ca,ac,cc]
  omega

private theorem splitDegree {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    {v : Fin 23} {A B : Finset (Fin 23)} (hA : A = G.neighborFinset v)
    (hB : B = Aᶜ.erase v) (a : ↥A) :
    G.degree a.val = 1 + (univ.filter (fun x : ↥B => G.Adj a.val x.val)).card := by
  obtain ⟨_,hvB,hout,_⟩ := parts hA hB
  have hav : G.Adj a.val v := ((G.mem_neighborFinset v _).mp (hA ▸ a.property)).symm
  have no : (∑ j ∈ A, if G.Adj a.val j then (1:ℕ) else 0) = 0 :=
    sum_eq_zero fun j hj => if_neg (separate tri hA a.val a.property j hj)
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
    ← sum_add_sum_compl A, no, zero_add, hout, sum_insert hvB, if_pos hav]
  rw [sum_subtype B (fun _ => Iff.rfl),Finset.card_filter]

private theorem residualEdges {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    {v : Fin 23} {A B : Finset (Fin 23)} (hA : A = G.neighborFinset v)
    (hB : B = Aᶜ.erase v)
    (hbad : 20 + (∑ a ∈ A, G.degree a) ≤ G.edgeFinset.card) :
    40 ≤ ∑ x : ↥B, ∑ y : ↥B, if G.Adj x.val y.val then (1:ℕ) else 0 := by
  let w (a b : Fin 23) := if G.Adj a b then (1:ℕ) else 0
  have row (x : Fin 23) : (∑ y, w x y) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.card_filter]
  have total : (∑ x, ∑ y, w x y) = 2 * G.edgeFinset.card := by
    simp_rw [row]
    exact G.sum_degrees_eq_twice_card_edges
  have hw (a : ↥A) : (w a.val v + ∑ j : ↥B, w a.val j.val) = G.degree a.val := by
    have hav : G.Adj a.val v := ((G.mem_neighborFinset v _).mp (hA ▸ a.property)).symm
    rw [splitDegree tri hA hB a, Finset.card_filter]
    simp only [w,hav,if_true]
  have h := splitMatrix tri hA hB w
    (fun x y => by simp [w,adj_comm]) (fun x y h => if_neg h)
  simp_rw [hw] at h
  rw [total] at h
  rw [sum_subtype A (fun _ => Iff.rfl)] at hbad
  have hb : 20 + (∑ x : ↥A, G.degree x.val) ≤ G.edgeFinset.card := hbad
  change 40 ≤ ∑ x : ↥B, ∑ y : ↥B, w x.val y.val
  omega

/-- A neighbour can choose either side independently. The centre lies on
the side opposite W and contributes one exactly for a neighbour on that side. -/
private theorem extendCut {G : SimpleGraph (Fin 23)} (tri : G.CliqueFree 3)
    {v : Fin 23} {A B : Finset (Fin 23)} (hA : A = G.neighborFinset v)
    (hB : B = Aᶜ.erase v) (T : ↥A → Finset ↥B)
    (hT : ∀ a x, x ∈ T a ↔ G.Adj a.val x.val) (W : Finset ↥B)
    (hw : (∑ x : ↥B, ∑ y : ↥B, if G.Adj x.val y.val ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
      2 * ∑ a : ↥A, min (W ∩ T a).card (1 + (T a \ W).card) ≤ (38 : ℕ)) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ (38 : ℕ) := by
  obtain ⟨hvA,hvB,_,hfree⟩ := parts hA hB
  let chosen (a : ↥A) := decide ((W ∩ T a).card ≤ 1 + (T a \ W).card)
  let c (x : Fin 23) :=
    if h : x ∈ A then chosen ⟨x,h⟩ else if h : x ∈ B then decide (⟨x,h⟩ ∈ W) else false
  let w (a b : Fin 23) := if G.Adj a b ∧ c a = c b then (1:ℕ) else 0
  have hcA (a : ↥A) : c a.val = chosen a := by simp [c,a.property]
  have hcB (x : ↥B) : c x.val = decide (x ∈ W) := by
    have hn : x.val ∉ A := by rw [hA,G.mem_neighborFinset]; exact hfree _ x.property
    simp [c,hn,x.property]
  have hcv : c v = false := by simp [c,hvA,hvB]
  have sym (x y : Fin 23) : w x y = w y x := by
    unfold w
    exact if_congr ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩ rfl rfl
  have atB (x y : ↥B) : w x.val y.val =
      if G.Adj x.val y.val ∧ (x ∈ W ↔ y ∈ W) then 1 else 0 := by
    simp only [w,hcB,decide_eq_decide]
  have atA (a : ↥A) : w a.val v + (∑ x : ↥B, w a.val x.val) =
      min (W ∩ T a).card (1 + (T a \ W).card) := by
    have hav : G.Adj a.val v := ((G.mem_neighborFinset v _).mp (hA ▸ a.property)).symm
    by_cases h : (W ∩ T a).card ≤ 1 + (T a \ W).card
    · have hchoice : c a.val = true := (hcA a).trans (decide_eq_true h)
      have hz : w a.val v = 0 := by simp [w,hchoice,hcv]
      rw [hz,zero_add,min_eq_left h]
      simp only [w,hchoice,hcB]
      rw [← card_filter]
      congr 1
      ext x
      simp [hT,and_comm]
    · have hchoice : c a.val = false := (hcA a).trans (decide_eq_false h)
      have ho : w a.val v = 1 := by simp [w,hav,hchoice,hcv]
      rw [ho,min_eq_right (le_of_not_ge h)]
      congr 1
      simp only [w,hchoice,hcB]
      rw [← card_filter]
      congr 1
      ext x
      simp [hT]
  refine ⟨c, ?_⟩
  change (∑ x, ∑ y, w x y) ≤ 38
  rw [splitMatrix tri hA hB w sym (fun x y h => if_neg fun e => h e.1)]
  simp_rw [atA,atB]
  exact hw

theorem transfer (residual : ∀ {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : A → Finset V)
    (_hA : Fintype.card A = 11) (_hV : Fintype.card V = 11)
    (_ht : G.CliqueFree 3)
    (_he : 40 ≤ ∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0)
    (_hI : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ G.Adj x y)
    (_hs : ∀ a, 5 ≤ (T a).card ∧ (T a).card ≤ 7)
    (_hcover : ∀ x, ∃ a, x ∈ T a),
    ∃ W : Finset V, (∑ x : V, ∑ y : V, if G.Adj x y ∧ (x ∈ W ↔ y ∈ W) then 1 else 0) +
      2 * ∑ a : A, min (W ∩ T a).card (1 + (T a \ W).card) ≤ (38 : ℕ)) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro G tri sat mindeg _ _ _ hpivot _ _ _ localBound edgeBound _
  obtain ⟨v,hv⟩ := hpivot
  let A := G.neighborFinset v
  let B := Aᶜ.erase v
  let H := G.induce (↑B : Set (Fin 23))
  let T (a : ↥A) := univ.filter (fun x : ↥B => G.Adj a.val x.val)
  have hA : A = G.neighborFinset v := rfl
  have hB : B = Aᶜ.erase v := rfl
  obtain ⟨hvA,hvB,_,hfree⟩ := parts hA hB
  have cardA : A.card = 11 := (G.card_neighborFinset_eq_degree v).trans hv
  have cardB : B.card = 11 := by
    rw [hB,card_erase_of_mem (mem_compl.mpr hvA),card_compl,Fintype.card_fin,cardA]
  have hT (a : ↥A) (x : ↥B) : x ∈ T a ↔ G.Adj a.val x.val := by simp [T]
  have clean : H.CliqueFree 3 := tri.comap (Embedding.induce _).isContained
  have he : 40 ≤ ∑ x : ↥B, ∑ y : ↥B, if H.Adj x y then (1:ℕ) else 0 := by
    simpa only [H, SimpleGraph.induce_adj] using residualEdges tri hA hB (localBound v)
  have indep : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, ¬ H.Adj x y := by
    intro a x hx y hy hxy
    exact tri _ (is3Clique_triple_iff.mpr ⟨(hT _ _).mp hx,(hT _ _).mp hy,
      show G.Adj x.val y.val from hxy⟩)
  have bounds (a : ↥A) : 5 ≤ (T a).card ∧ (T a).card ≤ 7 := by
    have eq : G.degree a.val = 1 + (T a).card := splitDegree tri hA hB a
    have lo := mindeg a.val
    have hi := (edgeBound v a.val ((G.mem_neighborFinset v _).mp a.property)).1
    omega
  have cover (x : ↥B) : ∃ a, x ∈ T a := by
    have hne : v ≠ x.val := fun h => hvB (h.symm ▸ x.property)
    obtain ⟨z,hz,hxz⟩ := sat v x.val hne (hfree _ x.property)
    exact ⟨⟨z,(G.mem_neighborFinset v z).mpr hz⟩,(hT _ _).mpr hxz.symm⟩
  have ca : Fintype.card ↥A = 11 := by simpa using cardA
  have cb : Fintype.card ↥B = 11 := by simpa using cardB
  obtain ⟨W,hw⟩ := residual H T ca cb clean he indep bounds cover
  exact extendCut tri hA hB T hT W (by simpa only [H, SimpleGraph.induce_adj] using! hw)

end Transfer23

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1.H1 :=
  Transfer23.transfer Split211.residual_cut

