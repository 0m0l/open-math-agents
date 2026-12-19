import OMAStatements.S_mo_348510

namespace PercolationCorners

open Finset OMA.S_mo_348510 OMA.S_mo_348510.CornerEmbedding
  OMA.S_mo_348510.CornerModel OMA.S_mo_348510.BondTransfer
open scoped BigOperators Classical

private theorem finish_append (v : Vertex) (a b : List Bool) :
    finish v (a ++ b) = finish (finish v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons x a ih => exact ih (step v x)

private theorem trace_append (v : Vertex) (a b : List Bool) :
    trace v (a ++ b) = trace v a ++ trace (finish v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, trace, finish, ih]

private theorem open_append (g : Edge → Prop) (v : Vertex) (a b : List Bool) :
    Open g v (a ++ b) ↔ Open g v a ∧ Open g (finish v a) b := by
  simp only [Open, trace_append, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun ⟨h₁,h₂⟩ e he => he.elim (h₁ e) (h₂ e)⟩

private theorem mem_box {m : ℕ} {x y : ℕ} {b : Bool} :
    ((x,y),b) ∈ CornerModel.box m ↔
      (if b then x < m ∧ y ≤ m else x ≤ m ∧ y < m) := by
  simp only [CornerModel.box, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, Finset.mem_range]
  cases b <;> simp [step] <;> omega

private theorem trace_bounds (v : Vertex) (w : List Bool) :
    v.1 ≤ (finish v w).1 ∧ v.2 ≤ (finish v w).2 ∧
    ∀ e ∈ trace v w, e.1.1 ≤ (finish v w).1 ∧ e.1.2 ≤ (finish v w).2 ∧
      (step e.1 e.2).1 ≤ (finish v w).1 ∧ (step e.1 e.2).2 ≤ (finish v w).2 := by
  induction w generalizing v with
  | nil => simp [finish, trace]
  | cons b w ih =>
    obtain ⟨h₁,h₂,h⟩ := ih (step v b)
    have h₃ : v.1 ≤ (step v b).1 ∧ v.2 ≤ (step v b).2 := by
      cases b <;> simp [step]
    simp only [finish, trace, List.mem_cons]
    refine ⟨h₃.1.trans h₁, h₃.2.trans h₂, ?_⟩
    rintro e (rfl | he)
    · exact ⟨h₃.1.trans h₁, h₃.2.trans h₂, h₁, h₂⟩
    · exact h e he

private theorem trace_mem_box {m : ℕ} {v : Vertex} {w : List Bool}
    (hx : (finish v w).1 ≤ m) (hy : (finish v w).2 ≤ m)
    {e : Edge} (he : e ∈ trace v w) : e ∈ CornerModel.box m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (trace_bounds v w).2.2 _ he
  rcases e with ⟨⟨x,y⟩,b⟩
  rw [mem_box]
  cases b <;> simp [step] at h₁ h₂ h₃ h₄ ⊢ <;> omega

section Probability

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (D : Finset α) :
    0 ≤ weight p D := by
  classical
  unfold weight
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hp
  · linarith

private theorem mean_prod (p : ℝ) (a b : α → ℝ) :
    (∑ D : Finset α, (∏ i, if i ∈ D then a i else b i) * weight p D) =
      ∏ i, (p * a i + (1-p) * b i) := by
  classical
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro D _
  rw [weight, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i : α, if i ∈ D then p * a i else (1-p) * b i := by
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.prod_ite]
      congr 1 <;> congr 1 <;> ext i <;> simp

private theorem mass_one (p : ℝ) : (∑ D : Finset α, weight p D) = 1 := by
  simpa using mean_prod p (fun _ : α => 1) (fun _ => 1)

private theorem prob_partition (p : ℝ) (G : Finset α → Prop) :
    prob p G + prob p (fun D => ¬ G D) = 1 := by
  classical
  simp only [prob, ← Finset.sum_add_distrib]
  rw [← mass_one (α := α) p]
  apply Finset.sum_congr rfl
  intro D _
  by_cases h : G D <;> simp [h]

private theorem prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (G : Finset α → Prop) :
    0 ≤ prob p G := by
  classical
  exact Finset.sum_nonneg fun D _ => by
    split_ifs
    · exact weight_nonneg hp hp' D
    · exact le_rfl

private theorem prob_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G H : Finset α → Prop} (h : ∀ D, G D → H D) : prob p G ≤ prob p H := by
  classical
  apply Finset.sum_le_sum
  intro D _
  by_cases hG : G D
  · simp [hG, h D hG]
  · by_cases hH : H D <;> simp [hG, hH, weight_nonneg hp hp']

private theorem prob_union {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (G : ι → Finset α → Prop) :
    prob p (fun D => ∃ i ∈ s, G i D) ≤ ∑ i ∈ s, prob p (G i) := by
  classical
  simp only [prob]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro D _
  split_ifs with h
  · obtain ⟨i,hi,hG⟩ := h
    simpa [hG] using
      (Finset.single_le_sum (f := fun j => if G j D then weight p D else 0)
        (fun j _ => by split_ifs <;> simp [weight_nonneg hp hp']) hi)
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [weight_nonneg hp hp']

private theorem prob_closed (p : ℝ) (i : α) : prob p (fun D => i ∉ D) = 1-p := by
  classical
  let a : α → ℝ := fun j => if j = i then 0 else 1
  have ha (D : Finset α) : (∏ j, if j ∈ D then a j else 1) = if i ∉ D then 1 else 0 := by
    rw [Finset.prod_eq_single i]
    · by_cases h : i ∈ D <;> simp [a, h]
    · intro j _ hj
      by_cases h : j ∈ D <;> simp [a, h, hj]
    · simp
  unfold prob
  have h := mean_prod p a (fun _ => 1)
  simp_rw [ha, ite_mul, one_mul, zero_mul] at h
  calc
    _ = ∑ D : Finset α, if i ∉ D then weight p D else 0 := by
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : i ∈ D <;> simp [h]
    _ = _ := h
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [a]
      · intro j _ hj
        simp [a, hj]
      · simp

private theorem score_prod (A : ℝ) (S D : Finset α) :
    (∏ i : α, if i ∈ D then 1 else if i ∈ S then A else 1) = A ^ (S \ D).card := by
  classical
  calc
    _ = ∏ i : α, if i ∈ S \ D then A else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hD : i ∈ D <;> by_cases hS : i ∈ S <;> simp [hD, hS]
    _ = _ := by
      rw [Finset.prod_ite]
      have h : (univ : Finset α).filter (fun i => i ∈ S \ D) = S \ D := by
        ext i
        simp
      simp only [h, Finset.prod_const, one_pow, mul_one]

/- An exponential moment bounds the probability that a fixed set of at most
   B l bonds contains at least l/2 closed bonds. -/
private theorem prob_many_closed {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (B l : ℕ) (S : Finset α) (hS : S.card ≤ B*l)
    (hq : (1-p) * ((2 : ℝ) ^ (B+6)) ^ 2 ≤ 1) :
    prob p (fun D => l ≤ 2*(S \ D).card) ≤ (1/64 : ℝ)^l := by
  classical
  let C : ℝ := 2 ^ (B+6)
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  let a : α → ℝ := fun _ => 1
  let b : α → ℝ := fun i => if i ∈ S then C^2 else 1
  have hmean := mean_prod p a b
  simp only [a, b, mul_one, score_prod] at hmean
  have hprod :
      (∏ i : α, (p + (1-p) * (if i ∈ S then C^2 else 1))) ≤ (2 : ℝ)^(B*l) := by
    calc
      _ = (p+(1-p)*C^2)^S.card := by
        have h (i : α) : p + (1-p) * (if i ∈ S then C^2 else 1) =
            if i ∈ S then p+(1-p)*C^2 else 1 := by split_ifs <;> ring
        simp_rw [h]
        simp
      _ ≤ (2 : ℝ)^S.card := by
        apply pow_le_pow_left₀
        · positivity
        · change (1-p)*C^2 ≤ 1 at hq
          linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have hbound : C^l * prob p (fun D => l ≤ 2*(S \ D).card) ≤ (2 : ℝ)^(B*l) := by
    unfold prob
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun D _ => ?_) (hmean.le.trans hprod)
    split_ifs with h
    · rw [← pow_mul C 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC h) (weight_nonneg hp hp' D)
    · rw [mul_zero]
      exact mul_nonneg (pow_nonneg (pow_nonneg (zero_le_one.trans hC) 2) _)
        (weight_nonneg hp hp' D)
  apply le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans_le hC) l)
  have heq : C^l * (1/64 : ℝ)^l = (2 : ℝ)^(B*l) := by
    rw [← mul_pow, show C * (1/64 : ℝ) = 2^B by
      dsimp [C]
      rw [pow_add]
      ring_nf, pow_mul]
  rwa [heq]

end Probability


section Dual

/- Dual coordinates are shifted by one. A positive crossing moves east or
   south and crosses a primal bond from the reachable set to its complement. -/
private def dualFrom (e : Edge) (forward : Bool) : Vertex :=
  if e.2 then (e.1.1+1, e.1.2 + if forward then 1 else 0)
  else (e.1.1 + if forward then 0 else 1, e.1.2+1)

private def dualTo (e : Edge) (forward : Bool) : Vertex :=
  dualFrom e (!forward)

private def firstSide (m : ℕ) (u : Vertex) : Prop :=
  (∃ i < m, u = (0,i+1)) ∨ ∃ i < m, u = (i+1,m+1)

private def lastSide (m : ℕ) (u : Vertex) : Prop :=
  (∃ i < m, u = (i+1,0)) ∨ ∃ i < m, u = (m+1,i+1)

private def crosses (R : Vertex → Prop) (e : Edge) (forward : Bool) : Prop :=
  if forward then R e.1 ∧ ¬ R (step e.1 e.2) else ¬ R e.1 ∧ R (step e.1 e.2)

private def dualRel (m : ℕ) (R : Vertex → Prop) (u v : Vertex) : Prop :=
  ∃ e ∈ CornerModel.box m, ∃ f : Bool, crosses R e f ∧ u = dualFrom e f ∧ v = dualTo e f

private theorem sum_parts (A F : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ range (m+1), A j * (F (j+1) - F j)) =
      A m * F (m+1) - A 0 * F 0 +
        ∑ j ∈ range m, (A j - A (j+1)) * F (j+1) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (fun j => A j * F (j+1)),
    Finset.sum_range_succ' (fun j => A j * F j)]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/- Summation by parts cancels the interior terms. The two boundary arcs
   contribute the label at the southwest corner minus the label at the northeast corner. -/
private theorem dual_balance (m : ℕ) (r : Vertex → ℤ) (F : Vertex → ℤ)
    (hL : ∀ i < m, F (0,i+1) = 1) (hT : ∀ i < m, F (i+1,m+1) = 1)
    (hB : ∀ i < m, F (i+1,0) = 0) (hR : ∀ i < m, F (m+1,i+1) = 0) :
    (∑ x ∈ range m, ∑ y ∈ range (m+1),
        (r (x,y) - r (x+1,y)) * (F (x+1,y+1) - F (x+1,y))) +
      (∑ y ∈ range m, ∑ x ∈ range (m+1),
        (r (x,y) - r (x,y+1)) * (F (x,y+1) - F (x+1,y+1))) =
      r (0,0) - r (m,m) := by
  have hh (x : ℕ) (hx : x ∈ range m) :
      (∑ y ∈ range (m+1),
        (r (x,y) - r (x+1,y)) * (F (x+1,y+1) - F (x+1,y))) =
      r (x,m) - r (x+1,m) +
        ∑ y ∈ range m,
          ((r (x,y) - r (x+1,y)) - (r (x,y+1) - r (x+1,y+1))) * F (x+1,y+1) := by
    simpa [hT x (mem_range.mp hx), hB x (mem_range.mp hx)] using
      sum_parts (fun y => r (x,y) - r (x+1,y)) (fun y => F (x+1,y)) m
  have hv (y : ℕ) (hy : y ∈ range m) :
      (∑ x ∈ range (m+1),
        (r (x,y) - r (x,y+1)) * (F (x,y+1) - F (x+1,y+1))) =
      r (0,y) - r (0,y+1) -
        ∑ x ∈ range m,
          ((r (x,y) - r (x+1,y)) - (r (x,y+1) - r (x+1,y+1))) * F (x+1,y+1) := by
    have h := sum_parts (fun x => r (x,y) - r (x,y+1)) (fun x => F (x,y+1)) m
    simp only [hL y (mem_range.mp hy), hR y (mem_range.mp hy), mul_zero, mul_one,
      zero_sub] at h
    have hr (x : ℕ) :
        (r (x,y) - r (x,y+1)) - (r (x+1,y) - r (x+1,y+1)) =
        (r (x,y) - r (x+1,y)) - (r (x,y+1) - r (x+1,y+1)) := by ring
    calc
      _ = -(∑ x ∈ range (m+1),
        (r (x,y) - r (x,y+1)) * (F (x+1,y+1) - F (x,y+1))) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = _ := by simp only [h, hr]; ring
  rw [Finset.sum_congr rfl hh, Finset.sum_congr rfl hv,
    Finset.sum_sub_distrib (f := fun y => r (0,y) - r (0,y+1)),
    Finset.sum_add_distrib (f := fun x => r (x,m) - r (x+1,m)),
    Finset.sum_comm (s := range m) (t := range m)
      (f := fun y x => ((r (x,y) - r (x+1,y)) - (r (x,y+1) - r (x+1,y+1))) *
        F (x+1,y+1))]
  have hs (g : ℕ → ℤ) : (∑ i ∈ range m, (g i - g (i+1))) = g 0 - g m := by
    have h := Finset.sum_range_sub g m
    simp only [Finset.sum_sub_distrib] at h ⊢
    linarith
  rw [hs (fun x => r (x,m)), hs (fun y => r (0,y))]
  ring

private theorem exists_dual_walk (m : ℕ) (R : Vertex → Prop) (h0 : R (0,0))
    (h1 : ¬ R (m,m)) :
    ∃ u v, firstSide m u ∧ lastSide m v ∧ Relation.ReflTransGen (dualRel m R) u v := by
  classical
  by_contra hn
  let reached : Vertex → Prop := fun v =>
    ∃ u, firstSide m u ∧ Relation.ReflTransGen (dualRel m R) u v
  let F : Vertex → ℤ := fun v => if reached v then 1 else 0
  let r : Vertex → ℤ := fun v => if R v then 1 else 0
  have hin {v : Vertex} (h : firstSide m v) : F v = 1 :=
    if_pos ⟨v,h,.refl⟩
  have hout {v : Vertex} (h : lastSide m v) : F v = 0 :=
    if_neg fun ⟨u,hu,hw⟩ => hn ⟨u,v,hu,h,hw⟩
  have hmono {u v : Vertex} (h : dualRel m R u v) : F u ≤ F v := by
    by_cases h' : reached u
    · obtain ⟨a,ha,hw⟩ := h'
      have hv : reached v := ⟨a,ha,hw.tail h⟩
      simp [F, show reached u from ⟨a,ha,hw⟩, hv]
    · simp [F,h']
      split_ifs <;> omega
  have hterm (e : Edge) (he : e ∈ CornerModel.box m) :
      (r e.1 - r (step e.1 e.2)) *
        (F (dualFrom e true) - F (dualTo e true)) ≤ 0 := by
    by_cases ha : R e.1 <;> by_cases hb : R (step e.1 e.2)
    · simp [r,ha,hb]
    · have h := hmono (u := dualFrom e true) (v := dualTo e true)
          ⟨e,he,true,by simp [crosses,ha,hb],rfl,rfl⟩
      simp [r,ha,hb]
      omega
    · have h := hmono (u := dualTo e true) (v := dualFrom e true)
          ⟨e,he,false,by simp [crosses,ha,hb],rfl,rfl⟩
      simp [r,ha,hb]
      omega
    · simp [r,ha,hb]
  have h := dual_balance m r F
    (fun i hi => hin (Or.inl ⟨i,hi,rfl⟩))
    (fun i hi => hin (Or.inr ⟨i,hi,rfl⟩))
    (fun i hi => hout (Or.inl ⟨i,hi,rfl⟩))
    (fun i hi => hout (Or.inr ⟨i,hi,rfl⟩))
  have hA : (∑ x ∈ range m, ∑ y ∈ range (m+1),
        (r (x,y) - r (x+1,y)) * (F (x+1,y+1) - F (x+1,y))) ≤ 0 :=
    Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => by
      simpa [step,dualFrom,dualTo] using
        hterm ((x,y),true) (mem_box.mpr
          (show x < m ∧ y ≤ m from ⟨mem_range.mp hx, Nat.le_of_lt_succ (mem_range.mp hy)⟩))
  have hB : (∑ y ∈ range m, ∑ x ∈ range (m+1),
        (r (x,y) - r (x,y+1)) * (F (x,y+1) - F (x+1,y+1))) ≤ 0 :=
    Finset.sum_nonpos fun y hy => Finset.sum_nonpos fun x hx => by
      simpa [step,dualFrom,dualTo] using
        hterm ((x,y),false) (mem_box.mpr
          (show x ≤ m ∧ y < m from ⟨Nat.le_of_lt_succ (mem_range.mp hx), mem_range.mp hy⟩))
  rw [show r (0,0) = 1 from if_pos h0, show r (m,m) = 0 from if_neg h1] at h
  omega

private abbrev Dir := Bool × Bool

private def crossedEdge (u : Vertex) (d : Dir) : Edge :=
  if d.1 then ((u.1-1, u.2 - if d.2 then 1 else 0), true)
  else ((u.1 - if d.2 then 0 else 1, u.2-1), false)

private def advance (u : Vertex) (d : Dir) : Vertex :=
  dualTo (crossedEdge u d) d.2

private theorem crossed_decode (e : Edge) (f : Bool) :
    crossedEdge (dualFrom e f) (e.2,f) = e := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> cases f <;> simp [crossedEdge,dualFrom]

private def validStep (m : ℕ) (R : Vertex → Prop) (u : Vertex) (d : Dir) : Prop :=
  crossedEdge u d ∈ CornerModel.box m ∧ crosses R (crossedEdge u d) d.2 ∧
    u = dualFrom (crossedEdge u d) d.2

private def validWalk (m : ℕ) (R : Vertex → Prop) : Vertex → List Dir → Prop
  | _, [] => True
  | u, d::w => validStep m R u d ∧ validWalk m R (advance u d) w

private def dualFinish : Vertex → List Dir → Vertex
  | u, [] => u
  | u, d::w => dualFinish (advance u d) w

private def crossed : Vertex → List Dir → List Edge
  | _, [] => []
  | u, d::w => crossedEdge u d :: crossed (advance u d) w

private def forwards : Vertex → List Dir → List Edge
  | _, [] => []
  | u, d::w => if d.2 then crossedEdge u d :: forwards (advance u d) w
    else forwards (advance u d) w

private theorem dualFinish_append (u : Vertex) (a b : List Dir) :
    dualFinish u (a ++ b) = dualFinish (dualFinish u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons d a ih => exact ih (advance u d)

private theorem validWalk_append (m : ℕ) (R : Vertex → Prop) (u : Vertex) (a b : List Dir) :
    validWalk m R u (a ++ b) ↔ validWalk m R u a ∧ validWalk m R (dualFinish u a) b := by
  induction a generalizing u with
  | nil => simp [validWalk,dualFinish]
  | cons d a ih => simp only [List.cons_append, validWalk, dualFinish, ih, and_assoc]

private theorem walk_of_rel {m : ℕ} {R : Vertex → Prop} {u v : Vertex}
    (h : Relation.ReflTransGen (dualRel m R) u v) :
    ∃ w, validWalk m R u w ∧ dualFinish u w = v := by
  induction h with
  | refl => exact ⟨[], trivial, rfl⟩
  | @tail a v _ hstep ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    obtain ⟨e,he,f,hR,hsrc,rfl⟩ := hstep
    refine ⟨w ++ [(e.2,f)], (validWalk_append ..).2 ⟨hw, ?_⟩, ?_⟩
    · simp [validWalk, validStep, hsrc, crossed_decode, he, hR]
    · rw [dualFinish_append]
      simp [dualFinish, advance, hsrc, crossed_decode]

private theorem crossed_split {u : Vertex} {w : List Dir} {e : Edge}
    (he : e ∈ crossed u w) :
    ∃ a d b, w = a ++ d::b ∧ crossedEdge (dualFinish u a) d = e := by
  induction w generalizing u with
  | nil => simp [crossed] at he
  | cons d w ih =>
    simp only [crossed, List.mem_cons] at he
    rcases he with h | h
    · exact ⟨[],d,w,rfl,h.symm⟩
    · obtain ⟨a,c,b,rfl,hc⟩ := ih h
      exact ⟨d::a,c,b,rfl,hc⟩

private theorem crossed_length (u : Vertex) (w : List Dir) :
    (crossed u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons d w ih => simp [crossed,ih]

private theorem crossed_nodup {m : ℕ} {R : Vertex → Prop} {u : Vertex} {w : List Dir}
    (hw : validWalk m R u w)
    (hmin : ∀ w', validWalk m R u w' → dualFinish u w' = dualFinish u w →
      w.length ≤ w'.length) : (crossed u w).Nodup := by
  induction w generalizing u with
  | nil => exact List.nodup_nil
  | cons d w ih =>
    obtain ⟨⟨he,hc,hu⟩,hw⟩ := hw
    rw [crossed, List.nodup_cons]
    refine ⟨?_, ih hw ?_⟩
    · intro hd
      obtain ⟨a,c,b,rfl,heq⟩ := crossed_split hd
      have hh := (validWalk_append m R (advance u d) a (c::b)).mp hw
      have hcR := hh.2.1.2.1
      have hcU := hh.2.1.2.2
      rw [heq] at hcR hcU
      have hs : d.2 = c.2 := by
        cases hd : d.2 <;> cases hcc : c.2
        all_goals first | rfl | (exfalso; simp [crosses,hd,hcc] at hc hcR; tauto)
      have hU : dualFinish (advance u d) a = u :=
        hcU.trans ((congrArg (dualFrom (crossedEdge u d)) hs.symm).trans hu.symm)
      have hb : validWalk m R u (c::b) := hU ▸ hh.2
      have hlen := hmin (c::b) hb (by
        change dualFinish u (c::b) = dualFinish (advance u d) (a ++ c::b)
        rw [dualFinish_append,hU])
      simp at hlen
      omega
    · intro w' hw' hw''
      have h := hmin (d::w') ⟨⟨he,hc,hu⟩,hw'⟩ hw''
      simpa using h

private theorem crossed_in_box {m : ℕ} {R : Vertex → Prop} {u : Vertex} {w : List Dir}
    (hw : validWalk m R u w) {e : Edge} (he : e ∈ crossed u w) : e ∈ CornerModel.box m := by
  obtain ⟨a,d,b,rfl,rfl⟩ := crossed_split he
  exact ((validWalk_append ..).mp hw).2.1.1

private def dualPotential (u : Vertex) : ℤ := (u.1 : ℤ) - u.2

private theorem dualPotential_step (e : Edge) (f : Bool) :
    dualPotential (dualTo e f) - dualPotential (dualFrom e f) =
      if f then 1 else -1 := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> cases f <;> simp [dualTo,dualFrom,dualPotential]

private theorem forward_count {m : ℕ} {R : Vertex → Prop} {u : Vertex} {w : List Dir}
    (hw : validWalk m R u w) :
    (w.length : ℤ) + dualPotential (dualFinish u w) - dualPotential u =
      2 * ((forwards u w).length : ℤ) ∧
      dualPotential (dualFinish u w) - dualPotential u ≤ w.length := by
  induction w generalizing u with
  | nil => simp [dualFinish,forwards]
  | cons d w ih =>
    obtain ⟨⟨he,hR,hu⟩,hw⟩ := hw
    obtain ⟨h₁,h₂⟩ := ih hw
    have hs := dualPotential_step (crossedEdge u d) d.2
    rw [← hu] at hs
    change dualPotential (advance u d) - dualPotential u = _ at hs
    cases hd : d.2 <;> simp [forwards, dualFinish, hd] at hs ⊢ <;> omega

private theorem forward_sublist (u : Vertex) (w : List Dir) :
    (forwards u w).Sublist (crossed u w) := by
  induction w generalizing u with
  | nil => exact List.Sublist.slnil
  | cons d w ih =>
    cases h : d.2
    · simpa [forwards,crossed,h] using (ih (advance u d)).cons (crossedEdge u d)
    · simpa [forwards,crossed,h] using (ih (advance u d)).cons_cons (crossedEdge u d)

private def Reach (g : Edge → Prop) (v : Vertex) : Prop :=
  ∃ w : List Bool, finish (0,0) w = v ∧ Open g (0,0) w

private theorem reach_step {g : Edge → Prop} {e : Edge} (h : Reach g e.1) (hg : g e) :
    Reach g (step e.1 e.2) := by
  obtain ⟨w,hw,ho⟩ := h
  refine ⟨w ++ [e.2], by rw [finish_append,hw]; rfl, (open_append ..).2 ⟨ho,?_⟩⟩
  rw [hw]
  simpa [Open,trace] using hg

private theorem forward_closed {m : ℕ} {g : Edge → Prop} {u : Vertex} {w : List Dir}
    (hw : validWalk m (Reach g) u w) {e : Edge} (he : e ∈ forwards u w) : ¬ g e := by
  induction w generalizing u with
  | nil => simp [forwards] at he
  | cons d w ih =>
    obtain ⟨⟨_,hc,_⟩,hw⟩ := hw
    cases hd : d.2
    · exact ih hw (by simpa [forwards,hd] using he)
    · simp [forwards,hd] at he
      rcases he with rfl | he
      · simp [crosses,hd] at hc
        exact fun h => hc.2 (reach_step hc.1 h)
      · exact ih hw he

/- The potential x - y increases by one at every positive crossing and
   decreases by one at every negative crossing. A walk of length l joining
   the two arcs therefore starts among at most l vertices on either side. -/
private abbrev Code (l : ℕ) := Bool × Fin l × (Fin l → Dir)

private def codeStart (m : ℕ) {l : ℕ} (c : Code l) : Vertex :=
  if c.1 then (0,c.2.1.val+1) else (m-c.2.1.val,m+1)

private def codeWalk {l : ℕ} (c : Code l) : List Dir := List.ofFn c.2.2

private theorem contour {m : ℕ} {g : Edge → Prop} (hn : ¬ Reach g (m,m)) :
    ∃ l ∈ range ((CornerModel.box m).card+1), ∃ c : Code l,
      let u := codeStart m c
      let w := codeWalk c
      (crossed u w).Nodup ∧ (∀ e ∈ crossed u w, e ∈ CornerModel.box m) ∧
        l ≤ 2*(forwards u w).length ∧ (∀ e ∈ forwards u w, ¬ g e) := by
  classical
  obtain ⟨u,v,hu,hv,hr⟩ := exists_dual_walk m (Reach g) ⟨[],rfl,by simp [Open,trace]⟩ hn
  have hex := walk_of_rel hr
  let P (l : ℕ) := ∃ w : List Dir, validWalk m (Reach g) u w ∧ dualFinish u w = v ∧ w.length = l
  have hP : ∃ l, P l := by
    obtain ⟨w,hw,hv⟩ := hex
    exact ⟨w.length,w,hw,hv,rfl⟩
  obtain ⟨w,hw,hz,hwl⟩ := Nat.find_spec hP
  have hd := crossed_nodup hw (fun w' hw' he' => hwl.symm ▸
    Nat.find_min' hP ⟨w',hw',he'.trans hz,rfl⟩)
  have he : ∀ e ∈ crossed u w, e ∈ CornerModel.box m := fun e => crossed_in_box hw
  have hle : w.length ≤ (CornerModel.box m).card := by
    rw [← crossed_length u w, ← List.toFinset_card_of_nodup hd]
    exact Finset.card_le_card fun e he' => he e (List.mem_toFinset.mp he')
  obtain ⟨hc,hl⟩ := forward_count hw
  rw [hz] at hc hl
  have hv' : 0 < dualPotential v := by
    rcases hv with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · simp [dualPotential]
    · simp [dualPotential]
      omega
  have hu' : dualPotential u < 0 := by
    rcases hu with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> simp [dualPotential] <;> omega
  have hh : w.length ≤ 2*(forwards u w).length := by omega
  have hcode : ∃ c : Code w.length, codeStart m c = u ∧ codeWalk c = w := by
    rcases hu with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · have hj : i < w.length := by simp [dualPotential] at hl hv'; omega
      exact ⟨(true,⟨i,hj⟩,w.get),rfl,List.ofFn_get _⟩
    · have hj : m-(i+1) < w.length := by simp [dualPotential] at hl hv'; omega
      refine ⟨(false,⟨m-(i+1),hj⟩,w.get),?_,List.ofFn_get _⟩
      simp [codeStart,show m-(m-(i+1))=i+1 by omega]
  obtain ⟨c,hcu,hcw⟩ := hcode
  refine ⟨w.length,mem_range.mpr (by omega),c,?_⟩
  simp only [hcu,hcw]
  exact ⟨hd,he,hh,fun _ => forward_closed hw⟩

end Dual

section Blocks

/- Replace each coarse bond with a block of length 2k + 6. The two
   displacements are (k + 4, k + 2) and (k + 2, k + 4). Each block starts and
   ends with a turn and loses just one turn inside the block. -/
private def blockSize (k : ℕ) : ℕ := 2*k+6

private def place (k : ℕ) (v : Vertex) : Vertex :=
  ((k+4)*v.1+(k+2)*v.2, (k+2)*v.1+(k+4)*v.2)

private def block (b : Bool) : ℕ → List Bool
  | 0 => [b,!b,b,b,!b,b]
  | k+1 => b :: (!b) :: block b k

private theorem block_length (b : Bool) (k : ℕ) : (block b k).length = blockSize k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [block,blockSize] at ih ⊢; omega

private theorem block_finish (v : Vertex) (b : Bool) (k : ℕ) :
    finish v (block b k) =
      if b then (v.1+(k+4),v.2+(k+2)) else (v.1+(k+2),v.2+(k+4)) := by
  induction k generalizing v with
  | zero => cases b <;> simp [block,finish,step]
  | succ k ih => cases b <;> simp [block,finish,step,ih] <;> omega

private theorem place_step (v : Vertex) (b : Bool) (k : ℕ) :
    finish (place k v) (block b k) = place k (step v b) := by
  rw [block_finish]
  cases b <;> simp [place,step] <;> constructor <;> ring

private theorem place_diag (k m : ℕ) :
    place k (m,m) = (blockSize k*m, blockSize k*m) := by
  simp [place,blockSize]
  constructor <;> ring

private theorem trace_length (v : Vertex) (w : List Bool) : (trace v w).length = w.length := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih => simp [trace,ih]

private def time (v : Vertex) : ℕ := v.1 + v.2

private theorem time_step (v : Vertex) (b : Bool) : time (step v b) = time v + 1 := by
  cases b <;> simp [time,step] <;> omega

private theorem time_finish (v : Vertex) (w : List Bool) :
    time (finish v w) = time v + w.length := by
  induction w generalizing v with
  | nil => simp [finish]
  | cons b w ih => simp [finish,ih,time_step]; omega

private theorem trace_time {v : Vertex} {w : List Bool} {e : Edge} (he : e ∈ trace v w) :
    time v ≤ time e.1 ∧ time e.1 < time v + w.length := by
  induction w generalizing v with
  | nil => simp [trace] at he
  | cons b w ih =>
    simp only [trace,List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have h := ih he
      simp only [time_step] at h
      simp only [List.length_cons]
      omega

private def band (u : Vertex) (b : Bool) (v : Vertex) : Prop :=
  if b then dualPotential u ≤ dualPotential v ∧ dualPotential v ≤ dualPotential u+2
  else dualPotential u-2 ≤ dualPotential v ∧ dualPotential v ≤ dualPotential u

private theorem band_congr {u v : Vertex} (h : dualPotential u = dualPotential v)
    (b : Bool) (z : Vertex) : band u b z ↔ band v b z := by
  unfold band
  rw [h]

private theorem block_band (v : Vertex) (b : Bool) (k : ℕ) {e : Edge}
    (he : e ∈ trace v (block b k)) : band v b e.1 ∧ band v b (step e.1 e.2) := by
  induction k generalizing v with
  | zero =>
    simp only [block,trace,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> simp [band,step,dualPotential] <;> omega
  | succ k ih =>
    simp only [block,trace,List.mem_cons] at he
    rcases he with rfl | rfl | he
    · cases b <;> simp [band,step,dualPotential] <;> omega
    · cases b <;> simp [band,step,dualPotential] <;> omega
    · let u := step (step v b) (!b)
      have h : dualPotential u = dualPotential v := by
        cases b <;> simp [u,step,dualPotential]
      exact ⟨(band_congr h _ _).mp (ih u he).1, (band_congr h _ _).mp (ih u he).2⟩

private theorem place_time (k : ℕ) (v : Vertex) :
    time (place k v) = blockSize k * time v := by
  simp [time,place,blockSize]
  ring

private theorem place_potential (k : ℕ) (v : Vertex) :
    dualPotential (place k v) = 2 * dualPotential v := by
  simp [place,dualPotential]
  ring

private def replacement (k : ℕ) (e : Edge) : List Edge :=
  trace (place k e.1) (block e.2 k)

/- Coarse levels occupy disjoint time intervals. Within one level, the
   images of distinct origins differ in x - y by at least four. The bands
   for different bonds can meet at a single height, while each fine bond
   changes height by one. -/
private theorem replacements_disjoint (k : ℕ) {a b e : Edge}
    (ha : e ∈ replacement k a) (hb : e ∈ replacement k b) : a = b := by
  have ht := trace_time ha
  have ht' := trace_time hb
  rw [block_length,place_time] at ht ht'
  have hlevel : time a.1 = time b.1 := by
    rcases lt_trichotomy (time a.1) (time b.1) with hl | h | hl
    · have h := Nat.mul_le_mul_left (blockSize k) (show time a.1 + 1 ≤ time b.1 by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    · exact h
    · have h := Nat.mul_le_mul_left (blockSize k) (show time b.1 + 1 ≤ time a.1 by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
  have h₁ := block_band _ _ _ ha
  have h₂ := block_band _ _ _ hb
  have hs : dualPotential (step e.1 e.2) ≠ dualPotential e.1 := by
    cases he : e.2 <;> simp [step,dualPotential]
  have wide (u : Vertex) (b : Bool) (z : Vertex) (h : band (place k u) b z) :
      2*dualPotential u-2 ≤ dualPotential z ∧ dualPotential z ≤ 2*dualPotential u+2 := by
    cases b <;> simp [band,place_potential] at h <;> omega
  have ha₁ := wide _ _ _ h₁.1
  have ha₂ := wide _ _ _ h₁.2
  have hb₁ := wide _ _ _ h₂.1
  have hb₂ := wide _ _ _ h₂.2
  rcases a with ⟨⟨ax,ay⟩,ad⟩
  rcases b with ⟨⟨bx,byy⟩,bd⟩
  have hx : ax = bx := by
    simp [time] at hlevel
    simp [dualPotential] at ha₁ ha₂ hb₁ hb₂ hs
    omega
  subst bx
  have hy : ay = byy := by
    simpa [time] using hlevel
  subst byy
  have hd : ad = bd := by
    by_contra h
    cases ad <;> cases bd
    · exact h rfl
    · simp [band] at h₁ h₂
      exact hs (by omega)
    · simp [band] at h₁ h₂
      exact hs (by omega)
    · exact h rfl
  subst bd
  rfl

private theorem replacement_in_box {k n m : ℕ} (hm : blockSize k*m ≤ n)
    {a e : Edge} (ha : a ∈ CornerModel.box m) (he : e ∈ replacement k a) : e ∈ CornerModel.box n := by
  rcases a with ⟨⟨x,y⟩,b⟩
  have h : (step (x,y) b).1 ≤ m ∧ (step (x,y) b).2 ≤ m := by
    have h := mem_box.mp ha
    cases b <;> simp [step] at h ⊢ <;> omega
  have hx : (place k (step (x,y) b)).1 ≤ blockSize k*m := by
    calc
      _ ≤ (place k (m,m)).1 := Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
            (Nat.mul_le_mul_left _ h.2)
      _ = _ := by rw [place_diag]
  have hy : (place k (step (x,y) b)).2 ≤ blockSize k*m := by
    calc
      _ ≤ (place k (m,m)).2 := Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
            (Nat.mul_le_mul_left _ h.2)
      _ = _ := by rw [place_diag]
  apply trace_mem_box _ _ he
  · exact (congrArg Prod.fst (place_step (x,y) b k)).symm ▸ hx.trans hm
  · exact (congrArg Prod.snd (place_step (x,y) b k)).symm ▸ hy.trans hm

private def alternating : ℕ → List Bool
  | 0 => []
  | r+1 => true :: false :: alternating r

private theorem alternating_length (r : ℕ) : (alternating r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [alternating,ih]; omega

private theorem alternating_finish (v : Vertex) (r : ℕ) :
    finish v (alternating r) = (v.1+r,v.2+r) := by
  induction r generalizing v with
  | zero => simp [alternating,finish]
  | succ r ih =>
    simp [alternating,finish,step,ih]
    constructor <;> omega

private def startOK : List Bool → Prop
  | a::b::_ => a ≠ b
  | _ => True

private theorem alternating_short (r : ℕ) :
    shortRuns (alternating r) ∧ startOK (alternating r) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero => simp [alternating,shortRuns,startOK]
    | succ r => simpa [alternating,shortRuns,startOK] using ih

private theorem block_start (b : Bool) (k : ℕ) (w : List Bool) :
    startOK (block b k ++ w) := by
  cases k <;> cases b <;> simp [block,startOK]

private theorem block_short (b : Bool) (k : ℕ) (w : List Bool)
    (hw : shortRuns w) (hs : startOK w) : shortRuns (block b k ++ w) := by
  induction k with
  | zero =>
    rcases w with _ | ⟨a,_ | ⟨c,w⟩⟩
    · cases b <;> simp [block,shortRuns]
    · cases b <;> simp [block,shortRuns]
    · cases b <;> simp [block,shortRuns,startOK] at hs ⊢ <;> tauto
  | succ k ih =>
    cases k <;> cases b <;> simp [block,shortRuns] at ih ⊢ <;> exact ih

private theorem corners_cons (b : Bool) (w : List Bool) : corners w ≤ corners (b::w) := by
  cases w <;> simp [corners]

private theorem corners_append (a b : List Bool) :
    corners a + corners b ≤ corners (a ++ b) := by
  induction a with
  | nil => simp [corners]
  | cons x a ih =>
    cases a with
    | nil => simpa [corners] using corners_cons x b
    | cons y a => simpa only [List.cons_append,corners,add_assoc] using
        Nat.add_le_add_left ih (if x = y then 0 else 1)

private theorem block_corners (b : Bool) (k : ℕ) : corners (block b k) = 2*k+4 := by
  induction k with
  | zero => cases b <;> decide
  | succ k ih =>
    have h : corners (b :: (!b) :: block b k) = 2 + corners (block b k) := by
      cases k <;> cases b <;> simp [block,corners] <;> omega
    rw [block,h,ih]
    omega

private def expand (k : ℕ) (w : List Bool) (tail : List Bool) : List Bool :=
  w.foldr (fun b t => block b k ++ t) tail

private theorem expand_spec (k : ℕ) (g : Edge → Prop) (w tail : List Bool) (v : Vertex)
    (hw : Open (fun e => Open g (place k e.1) (block e.2 k)) v w)
    (ht : Open g (place k (finish v w)) tail) :
    finish (place k v) (expand k w tail) = finish (place k (finish v w)) tail ∧
      Open g (place k v) (expand k w tail) := by
  induction w generalizing v with
  | nil => exact ⟨rfl,ht⟩
  | cons b w ih =>
    have h := (open_append _ _ [b] w).mp hw
    have h' := ih (step v b) h.2 ht
    change finish (place k v) (block b k ++ expand k w tail) = _ ∧
      Open g (place k v) (block b k ++ expand k w tail)
    rw [finish_append,open_append,place_step]
    exact ⟨h'.1, h.1 ((v,b) : Edge) (by simp [trace]), h'.2⟩

private theorem expand_short (k : ℕ) (w tail : List Bool) (ht : shortRuns tail) (hs : startOK tail) :
    shortRuns (expand k w tail) ∧ startOK (expand k w tail) := by
  induction w with
  | nil => exact ⟨ht,hs⟩
  | cons b w ih =>
    exact ⟨block_short b k _ ih.1 ih.2, block_start b k _⟩

private theorem expand_corners (k : ℕ) (w tail : List Bool) :
    (2*k+4)*w.length ≤ corners (expand k w tail) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have h := corners_append (block b k) (expand k w tail)
    rw [block_corners] at h
    change (2*k+4)*(w.length+1) ≤ corners (block b k ++ expand k w tail)
    rw [Nat.mul_add,Nat.mul_one,add_comm]
    exact (Nat.add_le_add_left ih _).trans h

end Blocks


section Estimate

private theorem isOpen_iff_mem {n : ℕ} (D : Finset (E n)) (i : E n) :
    isOpen D (i : Edge) ↔ i ∈ D := by
  constructor
  · rintro ⟨j,hj,hji⟩
    rwa [Subtype.ext hji] at hj
  · exact fun h => ⟨i,h,rfl⟩

private noncomputable def edgeSet (n : ℕ) (l : List Edge) : Finset (E n) :=
  l.toFinset.subtype (fun e => e ∈ CornerModel.box n)

private theorem mem_edgeSet {n : ℕ} {l : List Edge} {i : E n} :
    i ∈ edgeSet n l ↔ (i : Edge) ∈ l := by
  simp [edgeSet,Finset.mem_subtype]

private theorem edgeSet_card {n : ℕ} (l : List Edge) : (edgeSet n l).card ≤ l.length := by
  rw [edgeSet,Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le l)

private noncomputable def contourSet (n k : ℕ) (l : List Edge) : Finset (E n) :=
  l.toFinset.biUnion fun e => edgeSet n (replacement k e)

private theorem contourSet_card (n k : ℕ) (l : List Edge) :
    (contourSet n k l).card ≤ blockSize k*l.length := by
  unfold contourSet
  calc
    _ ≤ ∑ e ∈ l.toFinset, (edgeSet n (replacement k e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ l.toFinset, blockSize k :=
      Finset.sum_le_sum fun e _ => by
        simpa [replacement,trace_length,block_length] using edgeSet_card (n := n) (replacement k e)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (List.toFinset_card_le l)

private def blockOpen {n : ℕ} (k : ℕ) (D : Finset (E n)) (e : Edge) : Prop :=
  Open (isOpen D) (place k e.1) (block e.2 k)

private theorem contourSet_closed {n k m : ℕ} (hm : blockSize k*m ≤ n)
    (D : Finset (E n)) {l f : List Edge} (hf : f.Sublist l) (hd : l.Nodup)
    (he : ∀ a ∈ l, a ∈ CornerModel.box m) (hc : ∀ a ∈ f, ¬ blockOpen k D a) :
    f.length ≤ (contourSet n k l \ D).card := by
  classical
  have hw (a : Edge) (ha : a ∈ f) :
      ∃ i : E n, (i : Edge) ∈ replacement k a ∧ i ∉ D := by
    have h := hc a ha
    unfold blockOpen Open at h
    push Not at h
    obtain ⟨e,he',ho⟩ := h
    let i : E n := ⟨e,replacement_in_box hm (he a (hf.subset ha)) he'⟩
    exact ⟨i,he',fun hi => ho ((isOpen_iff_mem D i).2 hi)⟩
  let pick (a : ↥f.toFinset) : E n :=
    (hw a.val (List.mem_toFinset.mp a.property)).choose
  have hpick (a : ↥f.toFinset) : (pick a : Edge) ∈ replacement k a.val ∧ pick a ∉ D :=
    (hw a.val (List.mem_toFinset.mp a.property)).choose_spec
  rw [← List.toFinset_card_of_nodup (hf.nodup hd), ← Finset.card_attach]
  apply Finset.card_le_card_of_injOn pick
  · intro a _
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a.val,
      List.mem_toFinset.mpr (hf.subset (List.mem_toFinset.mp a.property)),
      mem_edgeSet.mpr (hpick a).1⟩, (hpick a).2⟩
  · intro a _ b _ hab
    apply Subtype.ext
    apply replacements_disjoint k (hpick a).1
    rw [hab]
    exact (hpick b).1

private theorem prob_or {α : Type*} [Fintype α] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (G H : Finset α → Prop) :
    prob p (fun D => G D ∨ H D) ≤ prob p G + prob p H := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro D _
  have hn := weight_nonneg hp hp' D
  by_cases hg : G D <;> by_cases hh : H D <;> simp [hg,hh,hn]

private theorem code_card (l : ℕ) : Fintype.card (Code l) = 2*l*4^l := by
  simp [Code, Fintype.card_prod, Fintype.card_bool, mul_assoc]

private theorem sum_code_bound (L : ℕ) :
    (∑ l ∈ range (L+1), (Fintype.card (Code l) : ℝ)*(1/64 : ℝ)^l) ≤ 1/3 := by
  rw [Finset.sum_range_succ']
  simp only [code_card, Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
  have hterm (i : ℕ) :
      ((2*(i+1)*4^(i+1) : ℕ) : ℝ)*(1/64 : ℝ)^(i+1) ≤ 2*(1/8 : ℝ)^(i+1) := by
    have hi : (i : ℝ) + 1 ≤ (2 : ℝ)^(i+1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := i+1)).le
    push_cast
    calc
      _ ≤ 2 * (2 : ℝ)^(i+1) * 4^(i+1) * (1/64)^(i+1) := by gcongr
      _ = 2 * (((2 : ℝ)^(i+1) * 4^(i+1)) * (1/64)^(i+1)) := by ring
      _ = _ := by
        rw [← mul_pow, ← mul_pow]
        norm_num
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  have htop : (∑ i ∈ range L, (1/8 : ℝ)^i) ≤ 8/7 := by
    have h := geom_sum_mul_neg (1/8 : ℝ) L
    have hn : 0 ≤ (1/8 : ℝ)^L := by positivity
    norm_num at h
    linarith
  calc
    (∑ i ∈ range L, 2 * (1/8 : ℝ)^(i+1)) =
        (1/4 : ℝ) * ∑ i ∈ range L, (1/8 : ℝ)^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ ≤ _ := by linarith

private theorem coarse_failure {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {k n m : ℕ} (hm : blockSize k*m ≤ n)
    (hq : (1-p)*((2 : ℝ)^(blockSize k+6))^2 ≤ 1) :
    prob p (fun D : Finset (E n) => ¬ Reach (blockOpen k D) (m,m)) ≤ 1/3 := by
  classical
  let S (l : ℕ) (c : Code l) := contourSet n k (crossed (codeStart m c) (codeWalk c))
  let G (l : ℕ) (c : Code l) (D : Finset (E n)) := l ≤ 2*(S l c \ D).card
  let H (l : ℕ) (D : Finset (E n)) := ∃ c : Code l, G l c D
  let L := (CornerModel.box m).card
  calc
    _ ≤ prob p (fun D => ∃ l ∈ range (L+1), H l D) := by
      apply prob_mono hp hp'
      intro D hD
      obtain ⟨l,hl,c,hd,he,hf,hc⟩ := contour hD
      have hh := contourSet_closed hm D (forward_sublist (codeStart m c) (codeWalk c)) hd he hc
      exact ⟨l,hl,c,hf.trans (Nat.mul_le_mul_left 2 hh)⟩
    _ ≤ ∑ l ∈ range (L+1), prob p (H l) := prob_union _ hp hp' H
    _ ≤ ∑ l ∈ range (L+1), ∑ c : Code l, prob p (G l c) := by
      apply Finset.sum_le_sum
      intro l _
      simpa only [H,Finset.mem_univ,true_and] using
        prob_union (univ : Finset (Code l)) hp hp' (G l)
    _ ≤ ∑ l ∈ range (L+1), (Fintype.card (Code l) : ℝ)*(1/64 : ℝ)^l := by
      apply Finset.sum_le_sum
      intro l _
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro c _
      apply prob_many_closed hp hp' (blockSize k) l (S l c) _ hq
      have h := contourSet_card n k (crossed (codeStart m c) (codeWalk c))
      simpa [S,crossed_length,codeWalk] using h
    _ ≤ _ := sum_code_bound L

private theorem tail_failure {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {n : ℕ}
    (v : Vertex) (r : ℕ) (hv : finish v (alternating r) = (n,n)) :
    prob p (fun D : Finset (E n) => ¬ Open (isOpen D) v (alternating r)) ≤
      (2*(r : ℝ))*(1-p) := by
  classical
  let s := edgeSet n (trace v (alternating r))
  have hs : s.card ≤ 2*r := by
    simpa [s,trace_length,alternating_length] using edgeSet_card (n := n) (trace v (alternating r))
  calc
    _ ≤ prob p (fun D => ∃ i ∈ s, i ∉ D) := by
      apply prob_mono hp hp'
      intro D h
      unfold Open at h
      push Not at h
      obtain ⟨e,he,hn⟩ := h
      let i : E n := ⟨e,trace_mem_box (by rw [hv]) (by rw [hv]) he⟩
      exact ⟨i,mem_edgeSet.mpr he,fun hi => hn ((isOpen_iff_mem D i).2 hi)⟩
    _ ≤ ∑ i ∈ s, prob p (fun D => i ∉ D) := prob_union s hp hp' _
    _ ≤ _ := by
      simp only [prob_closed, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sub_nonneg.mpr hp')

end Estimate

private theorem percolation_main : type_of% @OMA.S_mo_348510.main := by
  intro ε hε hε'
  have hδ : 0 < 2-ε := by linarith
  obtain ⟨k,hk⟩ := exists_nat_ge ((5 : ℝ)/(2-ε))
  let B := blockSize k
  have hB : 0 < B := by dsimp [B,blockSize]; omega
  have hBk : (k : ℝ) ≤ B := by
    exact_mod_cast (show k ≤ B by dsimp [B,blockSize]; omega)
  have hgap : 5 ≤ (2-ε)*(B : ℝ) := by
    have h := (div_le_iff₀ hδ).mp (hk.trans hBk)
    linarith
  let A : ℝ := ((2 : ℝ) ^ (B+6))^2
  let M : ℝ := A+8*(B : ℝ)
  have hA : 1 ≤ A := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hM : 1 < M := by
    dsimp [M]
    have : (0 : ℝ) < B := by exact_mod_cast hB
    linarith
  have hM' : 0 < M := by linarith
  let p₀ : ℝ := 1-1/M
  have hp₀ : 0 < p₀ := by
    dsimp [p₀]
    have h : 1/M < (1 : ℝ) := (div_lt_iff₀ hM').mpr (by simpa using hM)
    linarith
  have hp₀' : p₀ < 1 := by
    dsimp [p₀]
    have : 0 < (1 : ℝ)/M := by positivity
    linarith
  refine ⟨p₀,hp₀,hp₀',B*(2*B),?_⟩
  intro p n hp hp' hn
  have hp'' : 0 ≤ p := hp₀.le.trans hp
  have hq : (1-p)*M ≤ 1 := (le_div_iff₀ hM').mp (by dsimp [p₀] at hp; linarith)
  have hq' : (1-p)*A ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp')).trans hq
    dsimp [M]
    exact le_add_of_nonneg_right (by positivity)
  have hq'' : (1-p)*(8*(B : ℝ)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp')).trans hq
    dsimp [M]
    linarith
  let m := n / B
  let r := n % B
  have hnr : B*m+r = n := by
    simpa [m,r,Nat.add_comm] using Nat.mod_add_div n B
  have hr : r < B := Nat.mod_lt _ hB
  have hm : B*m ≤ n := by omega
  have hml : 2*B ≤ m := (Nat.le_div_iff_mul_le hB).mpr (by simpa [mul_comm] using hn)
  have htail : finish (place k (m,m)) (alternating r) = (n,n) := by
    rw [alternating_finish,place_diag]
    exact Prod.ext hnr hnr
  have hturn : ε*(n : ℝ) ≤ ((2*k+4)*(m+m) : ℕ) := by
    have hnr' : (B : ℝ)*(m : ℝ)+(r : ℝ) = n := by exact_mod_cast hnr
    have hr' : (r : ℝ) ≤ B := by exact_mod_cast hr.le
    have hml' : 2*(B : ℝ) ≤ m := by exact_mod_cast hml
    have hrε : ε*(r : ℝ) ≤ 2*(B : ℝ) :=
      (mul_le_mul_of_nonneg_right hε'.le (Nat.cast_nonneg _)).trans (by gcongr)
    have hBm : ε*(B : ℝ)*(m : ℝ) + (m : ℝ) ≤
        2*(2*(k : ℝ)+4)*(m : ℝ) := by
      have hcoeff : ε*(B : ℝ) + 1 ≤ 2*(2*(k : ℝ)+4) := by
        have hBeq : (B : ℝ) = 2*(k : ℝ)+6 := by dsimp [B,blockSize]; push_cast; ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast
    rw [← hnr']
    nlinarith
  let G (D : Finset (E n)) := ¬ Reach (blockOpen k D) (m,m)
  let H (D : Finset (E n)) := ¬ Open (isOpen D) (place k (m,m)) (alternating r)
  have hG : prob p G ≤ 1/3 := coarse_failure hp'' hp' hm hq'
  have hH : prob p H ≤ 1/4 := by
    refine (tail_failure hp'' hp' _ _ htail).trans ?_
    have hr' : (r : ℝ) ≤ B := by exact_mod_cast hr.le
    have h := mul_le_mul_of_nonneg_right
      (show 2*(r : ℝ) ≤ 2*(B : ℝ) by linarith) (sub_nonneg.mpr hp')
    nlinarith
  have hImp (D : Finset (E n)) : ¬ Many n (ε*n) D → G D ∨ H D := by
    classical
    intro hn'
    by_contra hh
    have hg : Reach (blockOpen k D) (m,m) := by
      by_contra hc
      exact hh (Or.inl hc)
    have ho : Open (isOpen D) (place k (m,m)) (alternating r) := by
      by_contra hc
      exact hh (Or.inr hc)
    obtain ⟨w,hw,how⟩ := hg
    have hwl : w.length = m+m := by
      have h := time_finish (0,0) w
      rw [hw] at h
      simpa [time] using h.symm
    have hex := expand_spec k (isOpen D) w (alternating r) (0,0) how (hw.symm ▸ ho)
    rw [hw] at hex
    have hstart : place k (0,0) = (0,0) := by simp [place]
    rw [hstart,htail] at hex
    have hc := expand_corners k w (alternating r)
    rw [hwl] at hc
    exact hn' ⟨expand k w (alternating r),hex.1,hex.2,
      hturn.trans (by exact_mod_cast hc),
      (expand_short k w _ (alternating_short r).1 (alternating_short r).2).1⟩
  have hbad := (prob_mono hp'' hp' hImp).trans (prob_or hp'' hp' G H)
  have hpart := prob_partition p (Many n (ε*n))
  have hmany : 1/4 ≤ prob p (Many n (ε*n)) := by linarith
  have hsub : prob p (Many n (ε*n)) ≤ prob p (Connect n) := by
    apply prob_mono hp'' hp'
    rintro D ⟨w,hw,ho,_,_⟩
    exact ⟨w,hw,ho⟩
  have hconn : 0 < prob p (Connect n) := by linarith
  have hconn' : prob p (Connect n) ≤ 1 := by
    have h := prob_partition p (Connect n)
    have h' := prob_nonneg hp'' hp' (fun D => ¬ Connect n D)
    linarith
  exact ⟨hconn,hmany,(le_div_iff₀ hconn).mpr (by linarith)⟩

end PercolationCorners

theorem OMA.solution : type_of% @OMA.S_mo_348510.main :=
  PercolationCorners.percolation_main
