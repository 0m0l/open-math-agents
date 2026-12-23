import OMAReductions.R_arxiv_2606_30287_R2_H2_R10

open Finset

namespace BernoulliPairs

noncomputable def avg {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, if x i then p else 1-p) * f x

lemma mass_one {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, ∏ i, if x i then p else 1-p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => if b then p else 1-p)]
  simp

lemma restrict {I : Type*} [Fintype I] [DecidableEq I] (P : I → Prop) [DecidablePred P]
    (p : ℝ) (f : ({i // P i} → Bool) → ℝ) :
    avg p (fun x : I → Bool => f (fun i => x i)) = avg p f := by
  unfold avg
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have hprod (y : {i // ¬ P i} → Bool) :
      (∏ i, if e.symm (x,y) i then p else 1-p) =
        (∏ i, if x i then p else 1-p) * (∏ i, if y i then p else 1-p) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;>
      simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hprod]
  have hrest (y : {i // ¬ P i} → Bool) :
      (fun i : {i // P i} => e.symm (x,y) i) = x := by
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hrest]
  rw [← sum_mul, ← mul_sum, mass_one, mul_one]

lemma reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (p : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x : J → Bool => f (x ∘ e)) = avg p f := by
  unfold avg
  let a := e.arrowCongr (Equiv.refl Bool)
  rw [← Equiv.sum_comp a]
  apply sum_congr rfl
  intro x _
  have hx : a x ∘ e = x := by ext i; simp [a]
  dsimp only
  rw [hx]
  congr 1
  rw [← Equiv.prod_comp e]
  apply prod_congr rfl
  intro i _
  simp [a]

end BernoulliPairs

namespace BernoulliPairs

lemma embedding_law {n m : ℕ} (e : Fin n ↪ Fin m) (p : ℝ)
    (f : (Fin n → Bool) → ℝ) :
    avg p (fun x : Fin m → Bool => f (x ∘ e)) = avg p f := by
  classical
  let a := Equiv.ofInjective e e.injective
  change avg p (fun x : Fin m → Bool =>
    (fun y : Set.range e → Bool => f (y ∘ a)) (fun i => x i)) = _
  rw [restrict (fun i : Fin m => i ∈ Set.range e) p
    (fun y : Set.range e → Bool => f (y ∘ a))]
  convert! reindex a p f using 1
  congr 1
  exact Subsingleton.elim _ _

private lemma sum_fun_succ {A : Type*} [Fintype A] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ x, f (Fin.cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
  exact Fintype.sum_prod_type _

private lemma cons_2 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+2) → A) :
    Fin.cons (α := fun _ : Fin (n+3) => A) a x 2 = x 1 := rfl
private lemma cons_3 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+3) → A) :
    Fin.cons (α := fun _ : Fin (n+4) => A) a x 3 = x 2 := rfl
private lemma cons_4 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+4) → A) :
    Fin.cons (α := fun _ : Fin (n+5) => A) a x 4 = x 3 := rfl
private lemma cons_5 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+5) → A) :
    Fin.cons (α := fun _ : Fin (n+6) => A) a x 5 = x 4 := rfl
private lemma cons_6 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+6) → A) :
    Fin.cons (α := fun _ : Fin (n+7) => A) a x 6 = x 5 := rfl

def event5 (x : Fin 5 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) ||
    (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 3)

def event7 (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) ||
    (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 1 && x 2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma mass5 (p : ℝ) :
    avg p (fun x => if event5 x then 1 else 0) = 6*p^2-9*p^3+5*p^4-p^5 := by
  unfold avg
  simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
  norm_num [event5, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_one, cons_2, cons_3, cons_4, cons_5, cons_6]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma mass7 (p : ℝ) :
    avg p (fun x => if event7 x then 1 else 0) =
      p*(1-(1-p)^6)+(1-p)*p^2 := by
  unfold avg
  simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
  norm_num [event7, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_one, cons_2, cons_3, cons_4, cons_5, cons_6]
  ring

lemma bound5 (p : ℝ) (hp : 1/4 ≤ p) (hp1 : p ≤ 1) :
    p ≤ avg p (fun x => if event5 x then 1 else 0) := by
  rw [mass5]
  have h : 0 ≤ p*(1-p)*(1/64+(p-1/4)*((p-15/8)^2+35/64)) := by
    positivity [show 0 ≤ p by linarith, show 0 ≤ 1-p by linarith,
      show 0 ≤ p-1/4 by linarith]
  nlinarith only [h]

lemma bound7 (p : ℝ) (hp : 1/4 ≤ p) (hp1 : p ≤ 1) :
    p ≤ avg p (fun x => if event7 x then 1 else 0) := by
  rw [mass7]
  have hq : (1-p)^5 ≤ (3/4:ℝ)^5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h : 0 ≤ p*(1-p)*(p-(1-p)^5) := by
    apply mul_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · norm_num at hq
      linarith
  nlinarith only [h]

lemma selected_pair {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : Fin m) (hij : i ≠ j) (x : Fin m → Bool)
    (hi : x i = true) (hj : x j = true) :
    w i+w j ≤ ∑ k, w k*(if x k then 1 else 0) := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset (Fin m))) (t := univ)
    (f := fun k => w k*(if x k then 1 else 0))
    (subset_univ _) (fun k _ _ => mul_nonneg (hw k) (by split <;> norm_num))
  simpa [sum_pair hij, hi, hj] using h

lemma wins5 {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (e : Fin 5 ↪ Fin m)
    (star : ∀ i : Fin 4, p < w (e 0)+w (e i.succ))
    (ha : p < w (e 1)+w (e 2)) (hb : p < w (e 1)+w (e 3))
    (x : Fin m → Bool) (hx : event5 (x ∘ e) = true) :
    p < ∑ k, w k*(if x k then 1 else 0) := by
  simp only [event5, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hx
  rcases hx with h | h | h | h | h | h
  · exact (star 0).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 1).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 2).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 3).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact ha.trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact hb.trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)

lemma wins7 {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (e : Fin 7 ↪ Fin m)
    (star : ∀ i : Fin 6, p < w (e 0)+w (e i.succ))
    (ha : p < w (e 1)+w (e 2))
    (x : Fin m → Bool) (hx : event7 (x ∘ e) = true) :
    p < ∑ k, w k*(if x k then 1 else 0) := by
  simp only [event7, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h
  · exact (star 0).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 1).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 2).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 3).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 4).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact (star 5).trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)
  · exact ha.trans_le (selected_pair w hw _ _ (e.injective.ne (by decide)) x h.1 h.2)

lemma event_tail {n m : ℕ} (w : Fin m → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Fin n ↪ Fin m)
    (f : (Fin n → Bool) → Bool)
    (win : ∀ x : Fin m → Bool, f (x ∘ e) = true →
      p < ∑ k, w k*(if x k then 1 else 0)) :
    avg p (fun x => if f x then 1 else 0) ≤
      ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p)*
        (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0) := by
  classical
  rw [← embedding_law e p (fun x => if f x then 1 else 0)]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · by_cases hx : f (x ∘ e) = true
    · simp only [if_pos hx, if_pos (win x hx), le_refl]
    · simp only [if_neg hx]
      split <;> norm_num
  · apply prod_nonneg
    intro i _
    split <;> linarith

end BernoulliPairs

/-!
The selected-coordinate marginal is again a product Bernoulli law.
Exact enumeration of five and seven coordinates gives the two event
polynomials, followed by positive algebraic factorizations on the full
interval from one quarter to one. Every certified edge gives a strict
weighted win because all other selected weights are nonnegative.
-/


open Finset

namespace BernoulliStructure

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def neighbors (w : α → ℝ) (p : ℝ) (s : Finset α) (v : α) : Finset α :=
  s.filter (fun x => x ≠ v ∧ p < w v + w x)

noncomputable def edges (w : α → ℝ) (p : ℝ) (s : Finset α) : Finset (α × α) :=
  s.offDiag.filter (fun q => p < w q.1 + w q.2)

def pattern5 (w : α → ℝ) (p : ℝ) : Prop :=
  ∃ e : Fin 5 ↪ α, (∀ i : Fin 4, p < w (e 0) + w (e i.succ)) ∧
    p < w (e 1) + w (e 2) ∧ p < w (e 1) + w (e 3)

def pattern7 (w : α → ℝ) (p : ℝ) : Prop :=
  ∃ e : Fin 7 ↪ α, (∀ i : Fin 6, p < w (e 0) + w (e i.succ)) ∧
    p < w (e 1) + w (e 2)

private lemma support {w : α → ℝ} {p : ℝ} {s : Finset α} {v a b : α}
    (hv : ∀ x ∈ s, w x ≤ w v) (ha : a ∈ s) (hb : b ∈ s)
    (he : p < w a + w b) : a ∈ insert v (neighbors w p s v) := by
  classical
  by_cases h : a = v
  · simp [h]
  · simp only [mem_insert, neighbors, mem_filter]
    exact Or.inr ⟨ha, h, by linarith [hv b hb]⟩

private lemma edges_small {w : α → ℝ} {p : ℝ} {s : Finset α} {v : α}
    (hv : ∀ x ∈ s, w x ≤ w v) {k : ℕ}
    (hk : (neighbors w p s v).card ≤ k) :
    (edges w p s).card ≤ (k + 1) * k := by
  classical
  let t := insert v (neighbors w p s v)
  have hsub : edges w p s ⊆ t.offDiag := by
    intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hq
    exact mem_offDiag.mpr ⟨support hv ha hb he,
      support hv hb ha (by linarith), hab⟩
  have hvn : v ∉ neighbors w p s v := by simp [neighbors]
  have ht : t.card = (neighbors w p s v).card + 1 := card_insert_of_notMem hvn
  calc
    (edges w p s).card ≤ t.offDiag.card := card_le_card hsub
    _ = ((neighbors w p s v).card + 1) * (neighbors w p s v).card := by
      rw [offDiag_card, ht, Nat.mul_add]; simp
    _ ≤ (k+1)*k := Nat.mul_le_mul (by omega) hk

set_option maxHeartbeats 800000 in
private lemma pattern7_of_large {w : α → ℝ} {p : ℝ} {v a b : α}
    (ha : a ∈ neighbors w p univ v) (hb : b ∈ neighbors w p univ v)
    (hab : a ≠ b) (he : p < w a + w b)
    (hd : 6 ≤ (neighbors w p univ v).card) : pattern7 w p := by
  classical
  let N := neighbors w p univ v
  have hrem : 4 ≤ (N \ {a,b}).card := by
    have := card_le_card_sdiff_add_card (s := N) (t := {a,b})
    have hc : ({a,b} : Finset α).card ≤ 2 := card_le_two
    dsimp [N] at this ⊢
    omega
  obtain ⟨c,d,e,f,hc,hd',he',hf,hcd,hce,hcf,hde,hdf,hef⟩ :=
    three_lt_card_iff.mp (show 3 < (N \ {a,b}).card by omega)
  have hn (x : α) (hx : x ∈ N \ {a,b}) :
      x ≠ v ∧ x ≠ a ∧ x ≠ b ∧ p < w v + w x := by
    simpa [N, neighbors, and_assoc, and_left_comm, and_comm] using hx
  have hc' := hn c hc
  have hd'' := hn d hd'
  have he'' := hn e he'
  have hf' := hn f hf
  have ha' : a ≠ v ∧ p < w v + w a := by simpa [neighbors] using ha
  have hb' : b ≠ v ∧ p < w v + w b := by simpa [neighbors] using hb
  let emb : Fin 7 ↪ α := ⟨![v,a,b,c,d,e,f], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨emb, ?_, ?_⟩
  · change ∀ i : Fin 6, p < w v + w (![a,b,c,d,e,f] i)
    intro i; fin_cases i <;> simp_all
  · change p < w a + w b
    exact he

private lemma pattern5_of_two {w : α → ℝ} {p : ℝ} {v u : α}
    (hv : ∀ x, w x ≤ w v) (huv : u ≠ v)
    (hd : 4 ≤ (neighbors w p univ v).card)
    (hu : 2 ≤ (neighbors w p (univ.erase v) u).card) : pattern5 w p := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (neighbors w p (univ.erase v) u).card by omega)
  have ha' : a ≠ v ∧ a ≠ u ∧ p < w u + w a := by simpa [neighbors] using ha
  have hb' : b ≠ v ∧ b ≠ u ∧ p < w u + w b := by simpa [neighbors] using hb
  have huN : u ∈ neighbors w p univ v := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨huv, by linarith [hv a]⟩
  have haN : a ∈ neighbors w p univ v := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨ha'.1, by linarith [hv u]⟩
  have hbN : b ∈ neighbors w p univ v := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨hb'.1, by linarith [hv u]⟩
  have hrem : (neighbors w p univ v \ {u,a,b}).Nonempty := by
    apply card_pos.mp
    have := card_le_card_sdiff_add_card (s := neighbors w p univ v) (t := {u,a,b})
    have hc : ({u,a,b} : Finset α).card ≤ 3 := by
      calc _ ≤ ({a,b} : Finset α).card + 1 := card_insert_le _ _
           _ ≤ 3 := by have : ({a,b} : Finset α).card ≤ 2 := card_le_two; omega
    omega
  obtain ⟨c,hc⟩ := hrem
  have hc' : c ≠ v ∧ p < w v + w c ∧ c ≠ u ∧ c ≠ a ∧ c ≠ b := by
    simpa [neighbors, and_assoc] using hc
  let emb : Fin 5 ↪ α := ⟨![v,u,a,b,c], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨emb, ?_, ?_, ?_⟩
  · change ∀ i : Fin 4, p < w v + w (![u,a,b,c] i)
    intro i
    have hu' : p < w v + w u := (mem_filter.mp huN).2.2
    have ha'' : p < w v + w a := (mem_filter.mp haN).2.2
    have hb'' : p < w v + w b := (mem_filter.mp hbN).2.2
    fin_cases i <;> simp_all
  · change p < w u + w a
    exact ha'.2.2
  · change p < w u + w b
    exact hb'.2.2

end BernoulliStructure

namespace BernoulliStructure

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma split_edges (w : α → ℝ) (p : ℝ) (v : α) :
    (edges w p univ).card ≤ 2 * (neighbors w p univ v).card +
      (edges w p (univ.erase v)).card := by
  classical
  let N := neighbors w p univ v
  let L := N.image (fun x => (v,x))
  let R := N.image (fun x => (x,v))
  let E := edges w p (univ.erase v)
  have hsub : edges w p univ ⊆ (L ∪ R) ∪ E := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    obtain ⟨_,_,hne⟩ := mem_offDiag.mp hq
    by_cases h1 : q.1 = v
    · apply mem_union_left
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨q.2, ?_, ?_⟩
      · simp only [N, neighbors, mem_filter, mem_univ, true_and]
        exact ⟨by aesop, by simpa [h1] using he⟩
      · exact Prod.ext h1.symm rfl
    · by_cases h2 : q.2 = v
      · apply mem_union_left
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨q.1, ?_, ?_⟩
        · simp only [N, neighbors, mem_filter, mem_univ, true_and]
          exact ⟨h1, by simpa [h2, add_comm] using he⟩
        · exact Prod.ext rfl h2.symm
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨mem_erase.mpr ⟨h1,mem_univ _⟩,mem_erase.mpr ⟨h2,mem_univ _⟩,hne⟩,he⟩
  have h0 := card_le_card hsub
  have h1 := card_union_le (L ∪ R) E
  have h2 := card_union_le L R
  have hL : L.card ≤ N.card := card_image_le
  have hR : R.card ≤ N.card := card_image_le
  dsimp only [E,N] at *
  omega

theorem classify [Nonempty α] (w : α → ℝ) (p : ℝ) :
    (∃ v : α, ∀ a b : α, a ≠ b → p < w a + w b → a = v ∨ b = v) ∨
    (edges w p univ).card ≤ 12 ∨ pattern5 w p ∨ pattern7 w p := by
  classical
  obtain ⟨v,_,hv⟩ := univ.exists_max_image w univ_nonempty
  have hv' : ∀ x, w x ≤ w v := fun x => hv x (mem_univ x)
  by_cases hstar : ∀ a b : α, a ≠ b → p < w a + w b → a = v ∨ b = v
  · exact Or.inl ⟨v,hstar⟩
  push_neg at hstar
  obtain ⟨a,b,hab,he,ha,hb⟩ := hstar
  have haN : a ∈ neighbors w p univ v := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨ha, by linarith [hv' b]⟩
  have hbN : b ∈ neighbors w p univ v := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨hb, by linarith [hv' a]⟩
  by_cases h6 : 6 ≤ (neighbors w p univ v).card
  · exact Or.inr (Or.inr (Or.inr (pattern7_of_large haN hbN hab he h6)))
  by_cases h3 : (neighbors w p univ v).card ≤ 3
  · exact Or.inr (Or.inl (by simpa using edges_small hv h3))
  obtain ⟨u,hu,huMax⟩ := (univ.erase v).exists_max_image w ⟨a,by simp [ha]⟩
  have huv : u ≠ v := (mem_erase.mp hu).1
  by_cases h2 : 2 ≤ (neighbors w p (univ.erase v) u).card
  · exact Or.inr (Or.inr (Or.inl (pattern5_of_two hv' huv (by omega) h2)))
  · have hout : (edges w p (univ.erase v)).card ≤ 2 := by
      simpa using edges_small huMax (show (neighbors w p (univ.erase v) u).card ≤ 1 by omega)
    have hsplit := split_edges w p v
    exact Or.inr (Or.inl (by omega))

end BernoulliStructure

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R10.H1 := by
  intro m w hw p hp hp1 hstar hcount
  classical
  have hm : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    subst m
    simp at hcount
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases BernoulliStructure.classify w p with h | h | h | h
  · exact (hstar h).elim
  · have heq : BernoulliStructure.edges w p Finset.univ =
        Finset.univ.filter (fun q : Fin m × Fin m => q.1 ≠ q.2 ∧ p < w q.1+w q.2) := by
      ext q
      simp [BernoulliStructure.edges, Finset.mem_offDiag]
    rw [heq] at h
    omega
  · rcases h with ⟨e,hs,ha,hb⟩
    exact (BernoulliPairs.bound5 p hp hp1).trans
      (BernoulliPairs.event_tail w p (by linarith) hp1 e BernoulliPairs.event5
        (BernoulliPairs.wins5 w hw p e hs ha hb))
  · rcases h with ⟨e,hs,ha⟩
    exact (BernoulliPairs.bound7 p hp hp1).trans
      (BernoulliPairs.event_tail w p (by linarith) hp1 e BernoulliPairs.event7
        (BernoulliPairs.wins7 w hw p e hs ha))
