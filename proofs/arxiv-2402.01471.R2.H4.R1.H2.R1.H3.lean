import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1

/- Step H3, the first root family for eleven elements. Credit: @lxc83683625.
The primitive-scaling and nested-collision arguments follow the registered
parent reduction by @gityosnax. The explicit list check follows the companion
H4 proof in PR 208453. The cases below were generated separately for H3 using
the positive consecutive gaps of the increasing sequence. -/

namespace FirstRootCover

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

private abbrev Index := Fin 11
private abbrev Pair := Index × Index
private abbrev Crossing := Index × Index × Index × Index

private structure Assumptions (a : Index → ℕ) : Prop where
  increasing : StrictMono a
  zero : a 0 = 0
  primitive : (Finset.univ.image a).gcd id = 1
  diameter : 17 ≤ a 10
  few : (restrictedSumset (Finset.univ.image a)).card < 26
  left : ∀ i : Index, 3 ≤ i.val → ∃ p q : Index,
    0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q
  right : ∀ i : Index, i.val + 3 < 11 → ∃ p q : Index,
    i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q

/-- If all entries are multiples of one gap, primitivity fixes that gap. -/
private theorem short_diameter {a : Index → ℕ} (H : Assumptions a)
    (v : Index → ℕ) (d : ℕ) (shape : ∀ i, a i = v i * d) (short : v 10 < 17) : False := by
  have hd : d ∣ (Finset.univ.image a).gcd id := by
    apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change d ∣ a i
    rw [shape i]
    exact dvd_mul_left _ _
  rw [H.primitive] at hd
  have he := (shape 10).trans (by rw [Nat.eq_one_of_dvd_one hd, Nat.mul_one])
  exact (Nat.not_lt_of_ge H.diameter) (he.trans_lt short)

private theorem cases_of_witness {α : Type*} (p : α → Prop) (xs : List α)
    (h : ∃ x ∈ xs, p x) : xs.foldr (fun x tail => p x ∨ tail) False := by
  induction xs with
  | nil => obtain ⟨x, hx, _⟩ := h; cases hx
  | cons x xs ih =>
    rcases (List.exists_mem_cons_iff p x xs).mp h with hx | hxs
    · exact Or.inl hx
    · exact Or.inr (ih hxs)

private def allDifferent {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDifferent xs

private theorem allDifferent_sound {α : Type*} [BEq α] [LawfulBEq α] (xs : List α)
    (h : allDifferent xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨by simpa using hx, ih ht⟩

/- With fewer than 26 sums, two of any 26 different pairs give the same sum.
Strict increase forces the two index intervals to be nested. -/
set_option maxHeartbeats 2000000 in
private theorem collision_cases {a : Index → ℕ} (H : Assumptions a)
    (ps : List Pair) (cs : List Crossing)
    (hlen : ps.length = 26) (hn : allDifferent ps = true)
    (hv : ps.all (fun p => decide (p.1 < p.2)) = true)
    (hc : ps.all (fun p => ps.all (fun q =>
      !(decide (p.1 < q.1) && decide (q.2 < p.2)) || cs.contains (p.1,q.1,q.2,p.2))) = true) :
    cs.foldr (fun r tail => a r.1 + a r.2.2.2 = a r.2.1 + a r.2.2.1 ∨ tail) False := by
  have hcard : (restrictedSumset (Finset.univ.image a)).card < ps.toFinset.card := by
    rw [List.toFinset_card_of_nodup (allDifferent_sound ps hn), hlen]
    exact H.few
  obtain ⟨p,hp,q,hq,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun p : Pair => a p.1 + a p.2) (by
      intro p hp
      have hi := of_decide_eq_true (List.all_eq_true.mp hv p (List.mem_toFinset.mp hp))
      exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1,by simp,rfl⟩)
        (Finset.mem_image.mpr ⟨p.2,by simp,rfl⟩) (H.increasing hi).ne)
  have make (p q : Pair) (hp : p ∈ ps) (hq : q ∈ ps) (hl : p.1 < q.1)
      (he : a p.1 + a p.2 = a q.1 + a q.2) :
      ∃ r ∈ cs, a r.1 + a r.2.2.2 = a r.2.1 + a r.2.2.1 := by
    have hval := H.increasing hl
    have hr : q.2 < p.2 := H.increasing.lt_iff_lt.mp (by omega)
    have hmem := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
    exact ⟨(p.1,q.1,q.2,p.2),by simpa [hl,hr] using hmem,he⟩
  apply cases_of_witness (fun r : Crossing => a r.1 + a r.2.2.2 = a r.2.1 + a r.2.2.1) cs
  have hp := List.mem_toFinset.mp hp
  have hq := List.mem_toFinset.mp hq
  change a p.1 + a p.2 = a q.1 + a q.2 at he
  rcases lt_trichotomy p.1 q.1 with hl | heq | hr
  · exact make p q hp hq hl he
  · have h₂ : p.2 = q.2 := H.increasing.injective (by rw [heq] at he; omega)
    exact (hne (Prod.ext heq h₂)).elim
  · exact make q p hq hp hr he.symm

/- Each restricted-sum equality gives an integer row in the ten positive gaps.
A signed combination of rows that hold has value zero. A row with nonnegative
coefficients and at least one positive coefficient has strictly positive value.
The finite data below use these two observations to discard impossible equalities
and to identify the primitive shapes of the remaining one-dimensional cases. -/
private abbrev Gap := Fin 10
private abbrev Row := Gap → ℤ

private def eval (g r : Row) : ℤ := ∑ k, r k * g k
private def gaps (a : Index → ℕ) (k : Gap) : ℤ := (a k.succ : ℤ) - a k.castSucc
private def prefixRow (i : Index) (k : Gap) : ℤ := if k.val < i.val then 1 else 0
private def eqRow (e : Crossing) (k : Gap) : ℤ :=
  (prefixRow e.1 k + prefixRow e.2.2.2 k) - (prefixRow e.2.1 k + prefixRow e.2.2.1 k)
private def sameSum (a : Index → ℕ) (e : Crossing) : Prop :=
  a e.1 + a e.2.2.2 = a e.2.1 + a e.2.2.1
private def facts (a : Index → ℕ) (hs : List Crossing) : Prop :=
  ∀ e ∈ hs, sameSum a e

private theorem eval_add (g r s : Row) :
    eval g (fun k => r k + s k) = eval g r + eval g s := by
  simp [eval, add_mul, Finset.sum_add_distrib]
private theorem eval_sub (g r s : Row) :
    eval g (fun k => r k - s k) = eval g r - eval g s := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]
private theorem eval_scale (g r : Row) (w : ℤ) :
    eval g (fun k => w * r k) = w * eval g r := by
  simp [eval, Finset.mul_sum, mul_assoc]

private theorem eval_prefix (a : Index → ℕ) (i : Index) :
    eval (gaps a) (prefixRow i) = (a i : ℤ) - a 0 := by
  fin_cases i <;> simp [eval, gaps, prefixRow, Fin.sum_univ_succ]
  all_goals ring

private theorem eval_equation (a : Index → ℕ) (e : Crossing) :
    eval (gaps a) (eqRow e) = 0 ↔ sameSum a e := by
  unfold eqRow sameSum
  rw [eval_sub, eval_add, eval_add, eval_prefix, eval_prefix, eval_prefix, eval_prefix]
  omega

private def combination : List Crossing → List ℤ → Row
  | e :: es, w :: ws => fun k => w * eqRow e k + combination es ws k
  | _, _ => fun _ => 0

private theorem eval_combination (a : Index → ℕ) (hs : List Crossing) (ws : List ℤ)
    (hh : facts a hs) : eval (gaps a) (combination hs ws) = 0 := by
  induction hs generalizing ws with
  | nil => simp [combination, eval]
  | cons e es ih =>
    cases ws with
    | nil => simp [combination, eval]
    | cons w rest =>
      change eval _ (fun k => w * eqRow e k + combination es rest k) = 0
      rw [eval_add, eval_scale, (eval_equation a e).mpr (hh e (by simp)),
        ih rest (fun f hf => hh f (List.mem_cons_of_mem e hf))]
      simp

private abbrev Weights := ℤ × List ℤ
private def residual (hs : List Crossing) (target : Row) (w : Weights) : Row :=
  fun k => w.1 * target k - combination hs w.2 k

private theorem eval_residual (a : Index → ℕ) (hs : List Crossing) (hh : facts a hs)
    (target : Row) (w : Weights) :
    eval (gaps a) (residual hs target w) = w.1 * eval (gaps a) target := by
  unfold residual
  rw [eval_sub, eval_scale, eval_combination a hs w.2 hh, sub_zero]

private abbrev positive (r : Row) : Prop := (∀ k, 0 ≤ r k) ∧ ∃ k, 0 < r k
private theorem reject (a : Index → ℕ) (H : Assumptions a) (hs : List Crossing)
    (hh : facts a hs) (e : Crossing) (w : Weights)
    (hw : positive (residual hs (eqRow e) w)) : ¬ sameSum a e := by
  intro he
  have hp (k : Gap) : 0 < gaps a k := by
    have h : a k.castSucc < a k.succ := H.increasing Fin.castSucc_lt_succ
    unfold gaps
    omega
  obtain ⟨hn,k,hk⟩ := hw
  have ht : 0 < eval (gaps a) (residual hs (eqRow e) w) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hn i) (hp i).le)
      ⟨k, Finset.mem_univ k, mul_pos hk (hp k)⟩
  rw [eval_residual a hs hh, (eval_equation a e).mpr he, mul_zero] at ht
  exact (lt_irrefl _ ht)

private abbrev vanishes (hs : List Crossing) (r : Row) (w : Weights) : Prop :=
  w.1 ≠ 0 ∧ ∀ k, residual hs r w k = 0
private theorem infer_zero (a : Index → ℕ) (hs : List Crossing) (hh : facts a hs)
    (r : Row) (w : Weights) (hw : vanishes hs r w) : eval (gaps a) r = 0 := by
  have hz : eval (gaps a) (residual hs r w) = 0 := by simp [eval, hw.2]
  rw [eval_residual a hs hh r w] at hz
  exact (mul_eq_zero.mp hz).resolve_left hw.1

private theorem add_fact {a : Index → ℕ} {hs : List Crossing} {e : Crossing}
    (he : sameSum a e) (hh : facts a hs) : facts a (e :: hs) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact he
  · exact hh f hf

private abbrev Choice := Crossing × Weights
private def live : List Choice → List Crossing
  | [] => []
  | (e,w) :: rest => if w.1 = 0 then e :: live rest else live rest
private def validChoice (hs : List Crossing) (p : Choice) : Bool :=
  if p.2.1 = 0 then true else decide (positive (residual hs (eqRow p.1) p.2))

private theorem prune (a : Index → ℕ) (H : Assumptions a) (hs : List Crossing)
    (hh : facts a hs) (cs : List Choice) (hc : cs.all (validChoice hs) = true)
    (ha : ∃ e ∈ cs.map Prod.fst, sameSum a e) : ∃ e ∈ live cs, sameSum a e := by
  induction cs with
  | nil => simp at ha
  | cons p cs ih =>
    obtain ⟨e,w⟩ := p
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨f,hf,hm⟩ := ha
    rcases List.mem_cons.mp hf with rfl | hf
    · by_cases h : w.1 = 0
      · exact ⟨f, by simp [live,h], hm⟩
      · have hp : positive (residual hs (eqRow f) w) :=
          of_decide_eq_true (by simpa [validChoice,h] using hw)
        exact (reject a H hs hh f w hp hm).elim
    · obtain ⟨x,hx,hy⟩ := ih ht ⟨f,hf,hm⟩
      exact ⟨x, by by_cases h : w.1 = 0 <;> simp [live,h,hx], hy⟩

private def carries (hs : List Crossing) : List Crossing → List Weights → Bool
  | [], [] => true
  | [], _ :: _ => false
  | e :: es, ws => if hs.contains e then carries hs es ws else
      match ws with
      | [] => false
      | w :: rest => decide (vanishes hs (eqRow e) w) && carries hs es rest
private theorem transfer (a : Index → ℕ) (hs : List Crossing) (hh : facts a hs)
    (es : List Crossing) (ws : List Weights) (v : carries hs es ws = true) : facts a es := by
  induction es generalizing ws with
  | nil => simp [facts]
  | cons e es ih =>
    by_cases h : e ∈ hs
    · exact add_fact (hh e h) (ih ws (by simpa [carries,h] using v))
    · cases ws with
      | nil => simp [carries,h] at v
      | cons w ws =>
        have valid : (decide (vanishes hs (eqRow e) w) && carries hs es ws) = true := by
          simpa [carries,h] using v
        obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp valid
        exact add_fact ((eval_equation a e).mp (infer_zero a hs hh _ w (of_decide_eq_true hw))) (ih ws ht)

private theorem carry_new {a : Index → ℕ} {hs es : List Crossing} {e : Crossing}
    (hh : facts a hs) (he : sameSum a e) (ws : List Weights)
    (h : carries (e :: hs) es ws = true) : facts a es :=
  transfer a _ (add_fact he hh) es ws h

private def unitGap (j : Gap) (k : Gap) : ℤ := if k = j then 1 else 0
private def shapeRow (i : Index) (v : Index → ℕ) (j : Gap) : Row :=
  fun k => prefixRow i k - (v i : ℤ) * unitGap j k
private theorem eval_unit (a : Index → ℕ) (j : Gap) :
    eval (gaps a) (unitGap j) = gaps a j := by
  classical simp [eval, unitGap, ite_mul]
private theorem eval_shape (a : Index → ℕ) (i : Index) (v : Index → ℕ) (j : Gap) :
    eval (gaps a) (shapeRow i v j) = (a i : ℤ) - a 0 - (v i : ℤ) * gaps a j := by
  unfold shapeRow
  rw [eval_sub, eval_scale, eval_prefix, eval_unit]

private theorem from_cases {α : Type*} (p : α → Prop) (xs : List α)
    (h : xs.foldr (fun e tail => p e ∨ tail) False) : ∃ e ∈ xs, p e := by
  induction xs with
  | nil => exact h.elim
  | cons e es ih =>
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨f,hf,hm⟩ := ih h
      exact ⟨f,List.mem_cons_of_mem e hf,hm⟩

private theorem left_witness {a : Index → ℕ} (H : Assumptions a) (i : Index)
    (hi : 3 ≤ i.val) (cs : List Crossing)
    (v : ∀ p q : Index, 0 < p.val → p.val < q.val → q.val < i.val → (0,p,q,i) ∈ cs) :
    ∃ e ∈ cs, sameSum a e := by
  obtain ⟨p,q,hp,hq,hqi,he⟩ := H.left i hi
  exact ⟨(0,p,q,i), v p q hp hq hqi, he⟩

private theorem right_witness {a : Index → ℕ} (H : Assumptions a) (i : Index)
    (hi : i.val + 3 < 11) (cs : List Crossing)
    (v : ∀ p q : Index, i.val < p.val → p.val < q.val → q.val < 10 → (i,p,q,10) ∈ cs) :
    ∃ e ∈ cs, sameSum a e := by
  obtain ⟨p,q,hp,hq,hqi,he⟩ := H.right i hi
  exact ⟨(i,p,q,10), v p q hp hq hqi, he⟩

private theorem finish_shape {a : Index → ℕ} (H : Assumptions a) (hs : List Crossing)
    (hh : facts a hs) (v : Index → ℕ) (j : Gap) (ws : Index → Weights)
    (hw : ∀ i, vanishes hs (shapeRow i v j) (ws i)) (short : v 10 < 17) : False := by
  apply short_diameter H v (a j.succ - a j.castSucc) _ short
  intro i
  have he := infer_zero a hs hh _ _ (hw i)
  rw [eval_shape, H.zero] at he
  have hj : a j.castSucc ≤ a j.succ := (H.increasing Fin.castSucc_lt_succ).le
  have ht : (a i : ℤ) = (v i : ℤ) * ((a j.succ - a j.castSucc : ℕ) : ℤ) := by
    rw [Nat.cast_sub hj]
    simpa [gaps] using sub_eq_zero.mp he
  exact_mod_cast ht

private def alternatives (a : Index → ℕ) (cs : List Choice) : Prop :=
  (live cs).foldr (fun e tail => sameSum a e ∨ tail) False

private theorem from_witness {a : Index → ℕ} {hs : List Crossing}
    (H : Assumptions a) (hh : facts a hs) (cs : List Choice) (v : cs.all (validChoice hs) = true)
    (h : ∃ e ∈ cs.map Prod.fst, sameSum a e) : alternatives a cs :=
  cases_of_witness _ _ (prune a H hs hh cs v h)

private theorem split_left {a : Index → ℕ} {hs : List Crossing} (H : Assumptions a) (hh : facts a hs)
    (i : Index) (cs : List Choice) (v : (3 ≤ i.val) ∧
      (∀ p q : Index, 0 < p.val → p.val < q.val → q.val < i.val → (0,p,q,i) ∈ cs.map Prod.fst) ∧
      cs.all (validChoice hs) = true) : alternatives a cs :=
  from_witness H hh cs v.2.2 (left_witness H i v.1 _ v.2.1)
private theorem split_right {a : Index → ℕ} {hs : List Crossing} (H : Assumptions a) (hh : facts a hs)
    (i : Index) (cs : List Choice) (v : (i.val + 3 < 11) ∧
      (∀ p q : Index, i.val < p.val → p.val < q.val → q.val < 10 → (i,p,q,10) ∈ cs.map Prod.fst) ∧
      cs.all (validChoice hs) = true) : alternatives a cs :=
  from_witness H hh cs v.2.2 (right_witness H i v.1 _ v.2.1)
private theorem split_collision {a : Index → ℕ} {hs : List Crossing}
    (H : Assumptions a) (hh : facts a hs) (ps : List Pair) (cs : List Choice)
    (v : ps.length = 26 ∧ allDifferent ps = true ∧
      ps.all (fun p => decide (p.1 < p.2)) = true ∧
      ps.all (fun p => ps.all (fun q => !(decide (p.1 < q.1) && decide (q.2 < p.2)) ||
        (cs.map Prod.fst).contains (p.1,q.1,q.2,p.2))) = true ∧ cs.all (validChoice hs) = true) :
    alternatives a cs := by
  obtain ⟨hl,hn,hv,hc,hs⟩ := v
  exact from_witness H hh cs hs (from_cases (sameSum a) _
    (collision_cases H ps (cs.map Prod.fst) hl hn hv hc))

private def history0 : List Crossing := [(0,1,3,4)]
private def history1 : List Crossing := (0,1,2,3) :: history0
private def history2 : List Crossing := (7,8,9,10) :: history1
private def history3 : List Crossing := (6,7,8,10) :: history2
private def history4 : List Crossing := (5,6,7,10) :: history3
private def history5 : List Crossing := (0,1,4,5) :: history4
private def history6 : List Crossing := (4,5,6,10) :: history5
private def history7 : List Crossing := (4,5,7,10) :: history5
private def history8 : List Crossing := (4,5,8,10) :: history5
private def history9 : List Crossing := (4,5,9,10) :: history5
private def history10 : List Crossing := (4,5,8,9) :: history9
private def history11 : List Crossing := (1,2,4,5) :: history10
private def history12 : List Crossing := (0,2,3,5) :: history4
private def history13 : List Crossing := (4,5,6,10) :: history12
private def history14 : List Crossing := (4,5,7,10) :: history12
private def history15 : List Crossing := (4,5,8,10) :: history12
private def history16 : List Crossing := (0,1,4,5) :: history15
private def history17 : List Crossing := (4,5,9,10) :: history12
private def history18 : List Crossing := (0,1,4,5) :: history17
private def history19 : List Crossing := (4,5,8,9) :: history17
private def history20 : List Crossing := (0,2,4,5) :: history4
private def history21 : List Crossing := (1,2,3,4) :: history20
private def history22 : List Crossing := (2,3,5,6) :: history21
private def history23 : List Crossing := (3,4,6,7) :: history21
private def history24 : List Crossing := (4,5,9,10) :: history21
private def history25 : List Crossing := (3,4,5,6) :: history20
private def history26 : List Crossing := (4,5,6,10) :: history25
private def history27 : List Crossing := (4,5,9,10) :: history20
private def history28 : List Crossing := (0,4,5,6) :: history27
private def history29 : List Crossing := (0,3,4,5) :: history4
private def history30 : List Crossing := (1,2,3,4) :: history29
private def history31 : List Crossing := (3,4,5,6) :: history30
private def history32 : List Crossing := (4,5,9,10) :: history30
private def history33 : List Crossing := (4,5,9,10) :: history29
private def history34 : List Crossing := (5,6,8,10) :: history3
private def history35 : List Crossing := (0,1,4,5) :: history34
private def history36 : List Crossing := (4,5,6,10) :: history35
private def history37 : List Crossing := (4,5,7,10) :: history35
private def history38 : List Crossing := (4,5,8,10) :: history35
private def history39 : List Crossing := (1,2,7,8) :: history38
private def history40 : List Crossing := (4,5,9,10) :: history35
private def history41 : List Crossing := (2,4,5,6) :: history40
private def history42 : List Crossing := (0,2,3,6) :: history41
private def history43 : List Crossing := (0,2,4,6) :: history41
private def history44 : List Crossing := (0,2,5,6) :: history41
private def history45 : List Crossing := (0,2,3,5) :: history34
private def history46 : List Crossing := (4,5,6,10) :: history45
private def history47 : List Crossing := (4,5,7,10) :: history45
private def history48 : List Crossing := (4,5,8,10) :: history45
private def history49 : List Crossing := (0,1,5,6) :: history48
private def history50 : List Crossing := (2,3,7,8) :: history48
private def history51 : List Crossing := (0,3,4,6) :: history50
private def history52 : List Crossing := (3,4,8,9) :: history48
private def history53 : List Crossing := (4,5,9,10) :: history45
private def history54 : List Crossing := (0,1,4,5) :: history53
private def history55 : List Crossing := (4,5,8,9) :: history53
private def history56 : List Crossing := (0,2,4,5) :: history34
private def history57 : List Crossing := (1,2,3,4) :: history56
private def history58 : List Crossing := (0,1,5,6) :: history57
private def history59 : List Crossing := (3,4,8,9) :: history57
private def history60 : List Crossing := (2,4,5,6) :: history59
private def history61 : List Crossing := (4,5,9,10) :: history57
private def history62 : List Crossing := (3,5,8,10) :: history61
private def history63 : List Crossing := (2,3,5,6) :: history56
private def history64 : List Crossing := (4,5,9,10) :: history56
private def history65 : List Crossing := (3,5,8,10) :: history64
private def history66 : List Crossing := (0,3,4,5) :: history34
private def history67 : List Crossing := (1,2,3,4) :: history66
private def history68 : List Crossing := (2,3,5,6) :: history67
private def history69 : List Crossing := (4,5,9,10) :: history67
private def history70 : List Crossing := (0,4,5,6) :: history69
private def history71 : List Crossing := (3,4,5,6) :: history66
private def history72 : List Crossing := (4,5,6,10) :: history71
private def history73 : List Crossing := (4,5,9,10) :: history66
private def history74 : List Crossing := (0,4,5,6) :: history73
private def history75 : List Crossing := (5,6,9,10) :: history3
private def history76 : List Crossing := (0,1,4,5) :: history75
private def history77 : List Crossing := (4,5,6,10) :: history76
private def history78 : List Crossing := (4,5,7,10) :: history76
private def history79 : List Crossing := (4,5,8,10) :: history76
private def history80 : List Crossing := (5,6,8,9) :: history79
private def history81 : List Crossing := (0,2,6,8) :: history80
private def history82 : List Crossing := (4,5,9,10) :: history76
private def history83 : List Crossing := (1,2,5,6) :: history82
private def history84 : List Crossing := (0,2,6,7) :: history83
private def history85 : List Crossing := (0,3,6,7) :: history83
private def history86 : List Crossing := (0,4,6,7) :: history83
private def history87 : List Crossing := (0,5,6,7) :: history83
private def history88 : List Crossing := (2,4,6,7) :: history82
private def history89 : List Crossing := (0,2,3,7) :: history88
private def history90 : List Crossing := (0,2,4,7) :: history88
private def history91 : List Crossing := (0,2,5,7) :: history88
private def history92 : List Crossing := (2,5,6,7) :: history82
private def history93 : List Crossing := (1,2,3,5) :: history92
private def history94 : List Crossing := (1,2,3,6) :: history92
private def history95 : List Crossing := (4,6,8,10) :: history76
private def history96 : List Crossing := (1,2,4,5) :: history95
private def history97 : List Crossing := (3,5,7,10) :: history96
private def history98 : List Crossing := (3,5,9,10) :: history96
private def history99 : List Crossing := (0,2,3,5) :: history75
private def history100 : List Crossing := (4,5,6,10) :: history99
private def history101 : List Crossing := (4,5,7,10) :: history99
private def history102 : List Crossing := (0,1,4,5) :: history101
private def history103 : List Crossing := (5,6,8,9) :: history101
private def history104 : List Crossing := (0,1,4,5) :: history103
private def history105 : List Crossing := (3,4,7,8) :: history103
private def history106 : List Crossing := (4,5,8,10) :: history99
private def history107 : List Crossing := (0,1,4,5) :: history106
private def history108 : List Crossing := (3,4,7,8) :: history106
private def history109 : List Crossing := (2,4,6,7) :: history108
private def history110 : List Crossing := (5,6,8,9) :: history106
private def history111 : List Crossing := (4,5,9,10) :: history99
private def history112 : List Crossing := (0,1,4,6) :: history111
private def history113 : List Crossing := (3,5,6,8) :: history112
private def history114 : List Crossing := (0,3,4,6) :: history111
private def history115 : List Crossing := (4,6,8,10) :: history99
private def history116 : List Crossing := (3,4,5,6) :: history115
private def history117 : List Crossing := (4,5,7,8) :: history115
private def history118 : List Crossing := (0,3,4,6) :: history117
private def history119 : List Crossing := (0,2,4,5) :: history75
private def history120 : List Crossing := (0,1,5,6) :: history119
private def history121 : List Crossing := (1,2,3,4) :: history120
private def history122 : List Crossing := (4,5,8,10) :: history121
private def history123 : List Crossing := (4,6,8,10) :: history121
private def history124 : List Crossing := (2,4,6,7) :: history120
private def history125 : List Crossing := (0,2,5,7) :: history124
private def history126 : List Crossing := (0,2,5,6) :: history119
private def history127 : List Crossing := (0,3,5,6) :: history119
private def history128 : List Crossing := (4,6,8,10) :: history127
private def history129 : List Crossing := (0,4,5,6) :: history119
private def history130 : List Crossing := (4,6,8,10) :: history129
private def history131 : List Crossing := (0,3,4,5) :: history75
private def history132 : List Crossing := (0,1,5,6) :: history131
private def history133 : List Crossing := (1,2,3,4) :: history132
private def history134 : List Crossing := (2,4,6,7) :: history133
private def history135 : List Crossing := (5,6,8,9) :: history132
private def history136 : List Crossing := (0,2,5,6) :: history131
private def history137 : List Crossing := (0,3,5,6) :: history131
private def history138 : List Crossing := (0,4,5,6) :: history131
private def history139 : List Crossing := (4,6,8,10) :: history138
private def history140 : List Crossing := (6,7,9,10) :: history2
private def history141 : List Crossing := (0,1,4,5) :: history140
private def history142 : List Crossing := (5,6,7,10) :: history141
private def history143 : List Crossing := (4,5,6,10) :: history142
private def history144 : List Crossing := (4,5,7,10) :: history142
private def history145 : List Crossing := (4,5,8,10) :: history142
private def history146 : List Crossing := (4,5,9,10) :: history142
private def history147 : List Crossing := (1,2,4,5) :: history146
private def history148 : List Crossing := (0,3,5,6) :: history147
private def history149 : List Crossing := (0,4,5,6) :: history147
private def history150 : List Crossing := (4,5,8,9) :: history146
private def history151 : List Crossing := (0,2,3,6) :: history150
private def history152 : List Crossing := (0,2,4,6) :: history150
private def history153 : List Crossing := (0,2,5,6) :: history150
private def history154 : List Crossing := (5,6,8,10) :: history141
private def history155 : List Crossing := (4,5,6,10) :: history154
private def history156 : List Crossing := (4,5,7,10) :: history154
private def history157 : List Crossing := (4,5,8,10) :: history154
private def history158 : List Crossing := (4,5,6,8) :: history157
private def history159 : List Crossing := (1,2,6,7) :: history158
private def history160 : List Crossing := (1,2,6,8) :: history158
private def history161 : List Crossing := (4,5,9,10) :: history154
private def history162 : List Crossing := (0,2,3,6) :: history161
private def history163 : List Crossing := (2,4,5,6) :: history162
private def history164 : List Crossing := (0,2,4,6) :: history161
private def history165 : List Crossing := (1,2,3,5) :: history164
private def history166 : List Crossing := (0,2,5,6) :: history161
private def history167 : List Crossing := (0,2,3,5) :: history166
private def history168 : List Crossing := (1,2,3,5) :: history166
private def history169 : List Crossing := (0,3,5,6) :: history161
private def history170 : List Crossing := (1,2,4,5) :: history169
private def history171 : List Crossing := (0,4,5,6) :: history161
private def history172 : List Crossing := (5,6,9,10) :: history141
private def history173 : List Crossing := (0,1,5,6) :: history172
private def history174 : List Crossing := (1,2,5,6) :: history173
private def history175 : List Crossing := (0,1,8,9) :: history174
private def history176 : List Crossing := (0,2,8,9) :: history174
private def history177 : List Crossing := (0,3,8,9) :: history174
private def history178 : List Crossing := (0,4,8,9) :: history174
private def history179 : List Crossing := (0,5,8,9) :: history174
private def history180 : List Crossing := (0,6,8,9) :: history174
private def history181 : List Crossing := (0,7,8,9) :: history174
private def history182 : List Crossing := (1,2,5,7) :: history173
private def history183 : List Crossing := (1,2,8,10) :: history182
private def history184 : List Crossing := (1,3,8,10) :: history182
private def history185 : List Crossing := (1,4,8,10) :: history182
private def history186 : List Crossing := (1,5,8,10) :: history182
private def history187 : List Crossing := (1,6,8,10) :: history182
private def history188 : List Crossing := (1,7,8,10) :: history182
private def history189 : List Crossing := (1,2,5,8) :: history173
private def history190 : List Crossing := (2,3,8,9) :: history189
private def history191 : List Crossing := (2,4,8,9) :: history189
private def history192 : List Crossing := (2,5,8,9) :: history189
private def history193 : List Crossing := (2,6,8,9) :: history189
private def history194 : List Crossing := (2,7,8,9) :: history189
private def history195 : List Crossing := (2,3,8,9) :: history173
private def history196 : List Crossing := (1,2,3,10) :: history195
private def history197 : List Crossing := (1,2,4,10) :: history195
private def history198 : List Crossing := (1,2,5,10) :: history195
private def history199 : List Crossing := (1,2,6,10) :: history195
private def history200 : List Crossing := (2,4,8,9) :: history173
private def history201 : List Crossing := (0,2,3,9) :: history200
private def history202 : List Crossing := (0,2,4,9) :: history200
private def history203 : List Crossing := (0,2,5,9) :: history200
private def history204 : List Crossing := (2,5,8,9) :: history173
private def history205 : List Crossing := (1,2,3,7) :: history204
private def history206 : List Crossing := (1,2,3,8) :: history204
private def history207 : List Crossing := (2,6,8,9) :: history173
private def history208 : List Crossing := (1,2,4,8) :: history207
private def history209 : List Crossing := (0,2,3,6) :: history172
private def history210 : List Crossing := (4,5,6,10) :: history209
private def history211 : List Crossing := (4,5,7,10) :: history209
private def history212 : List Crossing := (4,5,8,10) :: history209
private def history213 : List Crossing := (0,1,5,7) :: history212
private def history214 : List Crossing := (4,6,8,10) :: history209
private def history215 : List Crossing := (3,5,6,10) :: history214
private def history216 : List Crossing := (3,5,7,10) :: history214
private def history217 : List Crossing := (3,5,9,10) :: history214
private def history218 : List Crossing := (4,7,8,10) :: history209
private def history219 : List Crossing := (0,2,4,6) :: history172
private def history220 : List Crossing := (0,1,5,7) :: history219
private def history221 : List Crossing := (5,6,8,9) :: history220
private def history222 : List Crossing := (5,7,8,9) :: history220
private def history223 : List Crossing := (0,3,5,7) :: history219
private def history224 : List Crossing := (4,6,8,10) :: history223
private def history225 : List Crossing := (4,7,8,10) :: history223
private def history226 : List Crossing := (0,4,5,7) :: history219
private def history227 : List Crossing := (0,2,5,6) :: history172
private def history228 : List Crossing := (4,6,8,10) :: history227
private def history229 : List Crossing := (3,5,9,10) :: history228
private def history230 : List Crossing := (4,7,8,10) :: history227
private def history231 : List Crossing := (3,5,9,10) :: history230
private def history232 : List Crossing := (0,3,5,6) :: history172
private def history233 : List Crossing := (0,4,5,6) :: history172
private def history234 : List Crossing := (5,7,8,10) :: history141
private def history235 : List Crossing := (0,1,5,6) :: history234
private def history236 : List Crossing := (4,6,7,10) :: history235
private def history237 : List Crossing := (1,2,6,7) :: history236
private def history238 : List Crossing := (4,6,9,10) :: history235
private def history239 : List Crossing := (0,2,3,7) :: history238
private def history240 : List Crossing := (0,2,4,7) :: history238
private def history241 : List Crossing := (0,2,5,7) :: history238
private def history242 : List Crossing := (0,2,6,7) :: history238
private def history243 : List Crossing := (0,2,3,6) :: history234
private def history244 : List Crossing := (4,5,6,10) :: history243
private def history245 : List Crossing := (4,5,7,10) :: history243
private def history246 : List Crossing := (4,5,8,10) :: history243
private def history247 : List Crossing := (4,5,9,10) :: history243
private def history248 : List Crossing := (2,4,5,6) :: history247
private def history249 : List Crossing := (4,6,7,10) :: history243
private def history250 : List Crossing := (4,6,9,10) :: history243
private def history251 : List Crossing := (0,2,4,6) :: history234
private def history252 : List Crossing := (4,5,6,10) :: history251
private def history253 : List Crossing := (4,5,7,10) :: history251
private def history254 : List Crossing := (4,5,8,10) :: history251
private def history255 : List Crossing := (4,5,9,10) :: history251
private def history256 : List Crossing := (1,2,3,5) :: history255
private def history257 : List Crossing := (4,6,7,10) :: history251
private def history258 : List Crossing := (4,6,9,10) :: history251
private def history259 : List Crossing := (3,5,8,10) :: history258
private def history260 : List Crossing := (0,2,5,6) :: history234
private def history261 : List Crossing := (4,5,9,10) :: history260
private def history262 : List Crossing := (1,2,3,4) :: history261
private def history263 : List Crossing := (1,2,3,5) :: history261
private def history264 : List Crossing := (4,6,7,10) :: history260
private def history265 : List Crossing := (4,6,9,10) :: history260
private def history266 : List Crossing := (0,3,5,6) :: history234
private def history267 : List Crossing := (1,2,4,5) :: history266
private def history268 : List Crossing := (3,4,6,7) :: history267
private def history269 : List Crossing := (4,5,6,7) :: history266
private def history270 : List Crossing := (5,6,9,10) :: history266
private def history271 : List Crossing := (0,4,5,6) :: history234
private def history272 : List Crossing := (1,2,4,5) :: history271
private def history273 : List Crossing := (5,6,9,10) :: history272
private def history274 : List Crossing := (0,2,3,5) :: history140
private def history275 : List Crossing := (5,6,7,10) :: history274
private def history276 : List Crossing := (4,5,6,10) :: history275
private def history277 : List Crossing := (4,5,7,10) :: history275
private def history278 : List Crossing := (0,1,4,5) :: history277
private def history279 : List Crossing := (4,5,8,10) :: history275
private def history280 : List Crossing := (0,1,4,5) :: history279
private def history281 : List Crossing := (6,7,8,9) :: history279
private def history282 : List Crossing := (0,1,4,5) :: history281
private def history283 : List Crossing := (3,4,6,7) :: history281
private def history284 : List Crossing := (4,5,9,10) :: history275
private def history285 : List Crossing := (4,5,8,9) :: history284
private def history286 : List Crossing := (3,4,7,9) :: history285
private def history287 : List Crossing := (5,6,8,10) :: history274
private def history288 : List Crossing := (4,5,6,10) :: history287
private def history289 : List Crossing := (4,5,7,10) :: history287
private def history290 : List Crossing := (0,1,4,5) :: history289
private def history291 : List Crossing := (6,7,8,9) :: history289
private def history292 : List Crossing := (0,1,6,7) :: history291
private def history293 : List Crossing := (4,5,8,10) :: history287
private def history294 : List Crossing := (0,1,4,6) :: history293
private def history295 : List Crossing := (0,1,5,6) :: history293
private def history296 : List Crossing := (0,3,4,6) :: history293
private def history297 : List Crossing := (0,1,6,7) :: history296
private def history298 : List Crossing := (4,5,9,10) :: history287
private def history299 : List Crossing := (0,1,4,5) :: history298
private def history300 : List Crossing := (0,4,5,6) :: history299
private def history301 : List Crossing := (4,5,8,9) :: history298
private def history302 : List Crossing := (0,1,4,6) :: history301
private def history303 : List Crossing := (0,1,5,6) :: history301
private def history304 : List Crossing := (0,3,5,6) :: history301
private def history305 : List Crossing := (0,4,5,6) :: history301
private def history306 : List Crossing := (5,6,9,10) :: history274
private def history307 : List Crossing := (0,1,4,6) :: history306
private def history308 : List Crossing := (0,1,5,7) :: history307
private def history309 : List Crossing := (3,4,8,10) :: history308
private def history310 : List Crossing := (3,5,8,10) :: history308
private def history311 : List Crossing := (3,6,8,10) :: history308
private def history312 : List Crossing := (3,7,8,10) :: history308
private def history313 : List Crossing := (0,2,5,7) :: history307
private def history314 : List Crossing := (0,1,5,6) :: history306
private def history315 : List Crossing := (4,5,6,10) :: history314
private def history316 : List Crossing := (0,1,8,9) :: history315
private def history317 : List Crossing := (4,5,7,10) :: history314
private def history318 : List Crossing := (1,2,5,8) :: history317
private def history319 : List Crossing := (4,5,8,10) :: history314
private def history320 : List Crossing := (1,2,5,7) :: history319
private def history321 : List Crossing := (1,2,5,8) :: history319
private def history322 : List Crossing := (4,6,8,10) :: history314
private def history323 : List Crossing := (1,2,5,7) :: history322
private def history324 : List Crossing := (4,7,8,10) :: history314
private def history325 : List Crossing := (1,2,5,7) :: history324
private def history326 : List Crossing := (0,2,5,6) :: history306
private def history327 : List Crossing := (4,6,8,10) :: history326
private def history328 : List Crossing := (4,7,8,10) :: history326
private def history329 : List Crossing := (0,3,4,6) :: history306
private def history330 : List Crossing := (0,1,4,5) :: history329
private def history331 : List Crossing := (3,4,8,9) :: history329
private def history332 : List Crossing := (0,3,5,6) :: history306
private def history333 : List Crossing := (0,4,5,6) :: history306
private def history334 : List Crossing := (5,7,8,10) :: history274
private def history335 : List Crossing := (0,1,4,6) :: history334
private def history336 : List Crossing := (1,2,5,6) :: history335
private def history337 : List Crossing := (4,6,7,10) :: history336
private def history338 : List Crossing := (4,6,9,10) :: history336
private def history339 : List Crossing := (4,5,6,7) :: history335
private def history340 : List Crossing := (5,6,7,8) :: history335
private def history341 : List Crossing := (0,2,5,7) :: history340
private def history342 : List Crossing := (0,1,5,6) :: history334
private def history343 : List Crossing := (4,5,6,10) :: history342
private def history344 : List Crossing := (4,5,7,10) :: history342
private def history345 : List Crossing := (4,5,8,10) :: history342
private def history346 : List Crossing := (4,5,9,10) :: history342
private def history347 : List Crossing := (0,1,6,8) :: history346
private def history348 : List Crossing := (0,3,6,8) :: history346
private def history349 : List Crossing := (0,4,6,8) :: history346
private def history350 : List Crossing := (4,6,7,10) :: history342
private def history351 : List Crossing := (4,6,9,10) :: history342
private def history352 : List Crossing := (0,2,5,6) :: history334
private def history353 : List Crossing := (4,5,9,10) :: history352
private def history354 : List Crossing := (4,6,7,10) :: history352
private def history355 : List Crossing := (3,4,9,10) :: history354
private def history356 : List Crossing := (4,6,9,10) :: history352
private def history357 : List Crossing := (0,3,4,6) :: history334
private def history358 : List Crossing := (0,1,4,5) :: history357
private def history359 : List Crossing := (4,6,7,10) :: history358
private def history360 : List Crossing := (4,6,9,10) :: history358
private def history361 : List Crossing := (0,1,6,7) :: history357
private def history362 : List Crossing := (4,5,8,9) :: history361
private def history363 : List Crossing := (4,5,9,10) :: history357
private def history364 : List Crossing := (4,6,9,10) :: history357
private def history365 : List Crossing := (5,6,9,10) :: history357
private def history366 : List Crossing := (0,1,4,5) :: history365
private def history367 : List Crossing := (0,3,5,6) :: history334
private def history368 : List Crossing := (5,6,9,10) :: history367
private def history369 : List Crossing := (0,4,5,6) :: history334
private def history370 : List Crossing := (0,2,4,5) :: history140
private def history371 : List Crossing := (5,6,7,10) :: history370
private def history372 : List Crossing := (4,5,6,10) :: history371
private def history373 : List Crossing := (4,5,7,10) :: history371
private def history374 : List Crossing := (4,5,8,10) :: history371
private def history375 : List Crossing := (1,2,3,4) :: history374
private def history376 : List Crossing := (0,3,5,6) :: history375
private def history377 : List Crossing := (4,5,9,10) :: history371
private def history378 : List Crossing := (0,4,5,6) :: history377
private def history379 : List Crossing := (5,6,8,10) :: history370
private def history380 : List Crossing := (0,1,5,6) :: history379
private def history381 : List Crossing := (0,2,5,7) :: history380
private def history382 : List Crossing := (0,1,6,8) :: history381
private def history383 : List Crossing := (0,2,5,6) :: history379
private def history384 : List Crossing := (1,2,3,4) :: history383
private def history385 : List Crossing := (0,1,6,7) :: history384
private def history386 : List Crossing := (3,4,6,7) :: history383
private def history387 : List Crossing := (6,7,8,9) :: history383
private def history388 : List Crossing := (0,3,5,6) :: history379
private def history389 : List Crossing := (4,5,9,10) :: history388
private def history390 : List Crossing := (2,4,9,10) :: history389
private def history391 : List Crossing := (0,4,5,6) :: history379
private def history392 : List Crossing := (5,6,9,10) :: history370
private def history393 : List Crossing := (0,1,5,6) :: history392
private def history394 : List Crossing := (4,5,6,10) :: history393
private def history395 : List Crossing := (4,5,7,10) :: history393
private def history396 : List Crossing := (1,2,6,8) :: history395
private def history397 : List Crossing := (4,5,8,10) :: history393
private def history398 : List Crossing := (1,2,3,4) :: history397
private def history399 : List Crossing := (1,2,6,8) :: history397
private def history400 : List Crossing := (4,6,8,10) :: history393
private def history401 : List Crossing := (1,2,3,4) :: history400
private def history402 : List Crossing := (4,7,8,10) :: history393
private def history403 : List Crossing := (1,2,3,4) :: history402
private def history404 : List Crossing := (0,2,5,6) :: history392
private def history405 : List Crossing := (1,2,3,4) :: history404
private def history406 : List Crossing := (2,3,8,9) :: history405
private def history407 : List Crossing := (2,4,8,9) :: history405
private def history408 : List Crossing := (0,3,5,6) :: history392
private def history409 : List Crossing := (0,4,5,6) :: history392
private def history410 : List Crossing := (5,7,8,10) :: history370
private def history411 : List Crossing := (0,1,5,6) :: history410
private def history412 : List Crossing := (1,2,3,4) :: history411
private def history413 : List Crossing := (4,5,6,10) :: history412
private def history414 : List Crossing := (4,5,7,10) :: history412
private def history415 : List Crossing := (4,5,9,10) :: history412
private def history416 : List Crossing := (4,6,9,10) :: history412
private def history417 : List Crossing := (2,3,6,7) :: history411
private def history418 : List Crossing := (4,5,6,10) :: history417
private def history419 : List Crossing := (0,2,5,6) :: history410
private def history420 : List Crossing := (4,5,9,10) :: history419
private def history421 : List Crossing := (4,6,7,10) :: history419
private def history422 : List Crossing := (3,4,9,10) :: history421
private def history423 : List Crossing := (4,6,9,10) :: history419
private def history424 : List Crossing := (0,3,5,6) :: history410
private def history425 : List Crossing := (1,2,3,4) :: history424
private def history426 : List Crossing := (1,2,6,7) :: history425
private def history427 : List Crossing := (5,6,9,10) :: history424
private def history428 : List Crossing := (0,4,5,6) :: history410
private def history429 : List Crossing := (0,3,4,5) :: history140
private def history430 : List Crossing := (5,6,7,10) :: history429
private def history431 : List Crossing := (1,2,3,4) :: history430
private def history432 : List Crossing := (3,4,5,6) :: history431
private def history433 : List Crossing := (4,5,9,10) :: history431
private def history434 : List Crossing := (6,7,8,9) :: history431
private def history435 : List Crossing := (2,3,5,6) :: history434
private def history436 : List Crossing := (3,4,6,7) :: history434
private def history437 : List Crossing := (4,5,9,10) :: history434
private def history438 : List Crossing := (4,5,9,10) :: history430
private def history439 : List Crossing := (6,7,8,9) :: history430
private def history440 : List Crossing := (3,4,5,6) :: history439
private def history441 : List Crossing := (4,5,9,10) :: history439
private def history442 : List Crossing := (5,6,8,10) :: history429
private def history443 : List Crossing := (0,1,5,6) :: history442
private def history444 : List Crossing := (4,5,6,10) :: history443
private def history445 : List Crossing := (0,2,5,6) :: history442
private def history446 : List Crossing := (1,2,3,4) :: history445
private def history447 : List Crossing := (2,3,8,9) :: history446
private def history448 : List Crossing := (0,3,5,6) :: history442
private def history449 : List Crossing := (0,4,5,6) :: history442
private def history450 : List Crossing := (5,6,9,10) :: history429
private def history451 : List Crossing := (0,1,5,6) :: history450
private def history452 : List Crossing := (1,2,3,4) :: history451
private def history453 : List Crossing := (4,5,7,10) :: history452
private def history454 : List Crossing := (4,5,8,10) :: history452
private def history455 : List Crossing := (4,6,8,10) :: history452
private def history456 : List Crossing := (4,7,8,10) :: history452
private def history457 : List Crossing := (6,7,8,9) :: history451
private def history458 : List Crossing := (4,5,6,10) :: history457
private def history459 : List Crossing := (0,2,5,6) :: history450
private def history460 : List Crossing := (0,3,5,6) :: history450
private def history461 : List Crossing := (0,4,5,6) :: history450
private def history462 : List Crossing := (5,7,8,10) :: history429
private def history463 : List Crossing := (0,1,5,6) :: history462
private def history464 : List Crossing := (1,2,3,4) :: history463
private def history465 : List Crossing := (1,3,6,7) :: history464
private def history466 : List Crossing := (0,2,5,6) :: history462
private def history467 : List Crossing := (1,2,3,4) :: history466
private def history468 : List Crossing := (3,4,6,7) :: history467
private def history469 : List Crossing := (5,6,9,10) :: history467
private def history470 : List Crossing := (5,6,9,10) :: history466
private def history471 : List Crossing := (0,3,5,6) :: history462
private def history472 : List Crossing := (1,2,3,4) :: history471
private def history473 : List Crossing := (5,6,9,10) :: history472
private def history474 : List Crossing := (0,4,5,6) :: history462

private def choices6 : List Choice :=
  [
    ((2,3,6,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,7,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,1,1])),
    ((2,4,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((2,4,7,9),(-2,[-1,-1,0,-1,2,2,2])),
    ((2,4,8,9),(-1,[-2,-2,3,-2,1,1,1])),
    ((2,5,7,9),(-1,[-1,0,1,-1,1,1,1])),
    ((2,5,8,9),(-2,[-1,1,0,-1,2,2,2])),
    ((2,6,8,9),(-1,[0,1,-1,0,1,1,1])),
    ((3,4,6,7),(-1,[-1,-1,1,0,0,0,1])),
    ((3,4,6,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,5,7,8),(-1,[-1,0,0,1])),
    ((3,4,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,7,9),(-1,[-1,0,1,-1,1])),
    ((3,5,8,9),(-1,[-2,-1,3,-2,1,0,1])),
    ((3,6,8,9),(-1,[0,1,-1,0,1,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1,0,0,1,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1,1,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_6 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history6) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(2,9),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices6 (by decide +kernel)

private def choices7 : List Choice :=
  [
    ((2,3,7,8),(-1,[-1,-1,0,1,0,1])),
    ((2,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((2,3,7,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,1,1])),
    ((2,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((2,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((2,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((2,6,8,9),(-1,[0,1,-1,0,1,1,1])),
    ((3,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,0,1])),
    ((3,6,8,9),(-1,[0,1,-1,0,1,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1,1,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_7 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history7) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices7 (by decide +kernel)

private def choices8 : List Choice :=
  [
    ((0,1,5,6),(1,[1,1,-1])),
    ((2,3,7,8),(-1,[-1,-1,0,0,1,1])),
    ((2,4,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((3,4,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((4,5,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_8 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history8) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_11 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history11) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,0,1]),(1,[-1,0,0,1,0,0,0,1]),(1,[-1,0,0,1,0,0,0,1,1]),(1,[-1,0,0,2,0,0,0,1,1]),(1,[-1,1,2,5,-1,0,-1,1,1]),(1,[-1,2,3,7,-1,-1,-1,1,1]),(1,[-1,2,4,8,-1,-1,-2,1,1]),(1,[-1,3,4,9,-1,-1,-2,1,1]),(1,[-1,3,5,10,-1,-1,-2,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices10 : List Choice :=
  [
    ((1,2,4,5),(0,[])),
    ((2,3,5,6),(1,[1,0,1,-1,0,1,-1])),
    ((2,4,5,6),(1,[1,1,2,-1,0,0,-1,-1])),
    ((3,4,5,6),(1,[1,0,1,-1,0,1,0,-1])),
    ((3,4,5,7),(1,[0,1,1,-1,1,-1,0,-1])),
    ((3,4,6,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((5,6,8,9),(-1,[0,0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,0,-1,1,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1,1,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_10 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history10) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices10 (by decide +kernel) with he | doneFalse
  · exact case_11 a H (add_fact he hh)
  · exact doneFalse

private def choices9 : List Choice :=
  [
    ((2,3,5,6),(1,[1,1,-1,0,0,-1])),
    ((2,4,5,6),(1,[2,2,-1,0,-1,-1,-1])),
    ((3,4,5,6),(1,[1,1,-1,0,0,0,-1])),
    ((4,5,6,7),(1,[1,0,0,-1])),
    ((4,5,6,8),(1,[1,0,0,0,-1])),
    ((4,5,6,9),(1,[1,0,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(-1,[2,0,-1,0,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_9 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history9) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices9 (by decide +kernel) with he | doneFalse
  · exact case_10 a H (add_fact he hh)
  · exact doneFalse

private def choices5 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(-1,[0,-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_5 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history5) : False := by
  rcases split_right H hh 4 choices5 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_6 a H (add_fact he hh)
  · exact case_7 a H (add_fact he hh)
  · exact case_8 a H (add_fact he hh)
  · exact case_9 a H (add_fact he hh)
  · exact doneFalse

private def choices13 : List Choice :=
  [
    ((0,2,6,7),(-1,[-1,-1,1])),
    ((0,3,6,7),(-1,[-1,-1,1,0,0,1,1])),
    ((1,2,6,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,3,6,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,2,6,8),(-1,[-1,-1,0,1,0,0,1])),
    ((1,3,6,8),(-1,[-1,-1,0,1,0,0,1])),
    ((1,5,7,8),(-1,[-1,0,0,1,0,1,1])),
    ((1,2,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,3,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,4,8,9),(-1,[-1,-1,0,0,1,1])),
    ((1,5,7,9),(-2,[-1,-2,0,-1,2,2])),
    ((1,5,8,9),(-1,[-2,-1,3,-2,1,1])),
    ((1,6,8,9),(-1,[0,1,-1,0,1,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1,0,0,1,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1,1,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_13 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history13) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,7),(1,8),(1,9),(2,6),(3,6),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices13 (by decide +kernel)

private def choices14 : List Choice :=
  [
    ((1,2,6,7),(-1,[-1,-1,0,1,0,0,1])),
    ((1,2,6,9),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,3,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,4,7,9),(-1,[-1,-1,0,0,0,1])),
    ((1,4,8,9),(-1,[-1,-1,0,0,1,1])),
    ((1,5,7,9),(-1,[-1,0,0,0,0,1,1])),
    ((1,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((1,6,8,9),(-1,[0,1,-1,0,1,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_14 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history14) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,9),(2,6),(2,7),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices14 (by decide +kernel)

private def choices16 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,1,0,-1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[1,1,1,-1,0,0,0,-1])),
    ((0,2,5,6),(-1,[-1,-2,-1,1,0,1,0,1])),
    ((0,3,4,6),(-1,[-2,-2,-1,1,0,1,1,1])),
    ((0,3,5,6),(-1,[-2,-2,0,1,0,1,1])),
    ((0,4,5,6),(-1,[-3,-2,1,1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_16 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history16) : False := by
  exact split_left H hh 6 choices16 (by decide +kernel)

private def choices15 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,1,-1,0,0,0,-1])),
    ((1,2,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,5,8),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((1,3,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((1,4,7,8),(-1,[-1,-1,0,0,1,1])),
    ((4,5,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_15 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history15) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,7),(3,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices15 (by decide +kernel) with he | doneFalse
  · exact case_16 a H (add_fact he hh)
  · exact doneFalse

private def choices18 : List Choice :=
  [
    ((1,2,5,6),(1,[0,1,1,-1,0,0,0,-1])),
    ((1,3,5,6),(1,[1,2,1,-1,0,-1,-1,-1])),
    ((1,4,5,6),(0,[])),
    ((2,3,5,6),(1,[1,1,0,-1,0,0,-1])),
    ((2,4,5,6),(1,[2,2,0,-1,0,-1,-1,-1])),
    ((3,4,5,6),(1,[1,1,0,-1,0,0,0,-1])),
    ((4,5,6,7),(1,[0,1,0,0,-1])),
    ((5,6,7,8),(-1,[0,0,0,-1,1])),
    ((5,6,7,9),(-1,[0,0,0,-1])),
    ((5,6,8,9),(-1,[0,0,0,-1,0,1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_18 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history18) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices18 (by decide +kernel) with he | doneFalse
  · exact case_11 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,0,-1]),(1,[1,-2,-2,-1,1,0,1,1,2])] (by decide +kernel))
  · exact doneFalse

private def choices19 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,0,1,-1,0,1,0,-1])),
    ((1,2,5,7),(1,[0,1,1,-1,1,-1,0,-1])),
    ((1,2,6,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((3,4,8,9),(0,[])),
    ((3,6,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1])),
    ((5,6,8,9),(-1,[0,0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,0,-1,1,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1,1,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_19 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history19) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices19 (by decide +kernel) with he | he | doneFalse
  · exact case_11 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,0,-1])] (by decide +kernel))
  · exact case_11 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,0,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices17 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,1,-1,0,0,0,-1])),
    ((1,2,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(-1,[2,0,-1,0,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_17 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history17) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices17 (by decide +kernel) with he | he | doneFalse
  · exact case_18 a H (add_fact he hh)
  · exact case_19 a H (add_fact he hh)
  · exact doneFalse

private def choices12 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(-1,[0,-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_12 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history12) : False := by
  rcases split_right H hh 4 choices12 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_13 a H (add_fact he hh)
  · exact case_14 a H (add_fact he hh)
  · exact case_15 a H (add_fact he hh)
  · exact case_17 a H (add_fact he hh)
  · exact doneFalse

private def choices22 : List Choice :=
  [
    ((4,5,6,10),(-1,[-2,-1,1,-2,1,0,-2,1])),
    ((4,5,7,10),(-1,[-1,0,1,-1,0,0,-1])),
    ((4,5,8,10),(-1,[-1,0,1,-1,0,0,-1])),
    ((4,5,9,10),(-1,[-1,0,1,-1,1,-1,-1])),
    ((4,6,7,10),(-1,[0,0,0,-1])),
    ((4,6,8,10),(-1,[0,0,0,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1,1,-1])),
    ((4,7,8,10),(-1,[1,-1,1,0,-1,0,1,1])),
    ((4,7,9,10),(-1,[0,0,0,-1,1,-1])),
    ((4,8,9,10),(-1,[1,-1,1,0,0,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_22 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history22) : False := by
  exact split_right H hh 4 choices22 (by decide +kernel)

private def choices23 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,1,0,0,0,1,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,0,-1,1,0,0,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(-1,[-2,-1,0,1,-2,1,0,-1])),
    ((0,3,4,6),(1,[1,0,1,-1,1,0,-1,1])),
    ((0,3,5,6),(-1,[-2,0,0,1,-2,1,1,-2])),
    ((0,4,5,6),(-1,[-2,-1,0,1,-2,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_23 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history23) : False := by
  exact split_left H hh 6 choices23 (by decide +kernel)

private def choices24 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,1,0,0,0,1,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,1,-1,1,-1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,1,-1])),
    ((0,3,4,6),(1,[1,0,2,-1,1,-1,-1])),
    ((0,3,5,6),(1,[2,0,2,-1,0,-1,-1])),
    ((0,4,5,6),(1,[2,-1,2,-1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_24 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history24) : False := by
  exact split_left H hh 6 choices24 (by decide +kernel)

private def choices21 : List Choice :=
  [
    ((0,1,4,5),(1,[0,1])),
    ((2,3,5,6),(0,[])),
    ((3,4,6,7),(0,[])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_21 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history21) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices21 (by decide +kernel) with he | he | he | doneFalse
  · exact case_22 a H (add_fact he hh)
  · exact case_23 a H (add_fact he hh)
  · exact case_24 a H (add_fact he hh)
  · exact doneFalse

private def choices26 : List Choice :=
  [
    ((0,1,2,9),(1,[2,-1,0,-2,1,-1,1])),
    ((0,1,3,9),(1,[1,0,0,-1,1,-1,0,1])),
    ((0,1,4,9),(1,[0,1,0,0,1,-1,0,1])),
    ((0,1,5,9),(1,[0,1,0,0,1,-1,0,1])),
    ((0,1,6,9),(1,[0,1,0,1,-1,0,0,1])),
    ((0,1,7,9),(-1,[0,-1,0,-1,0,0,0,-1])),
    ((0,1,8,9),(-1,[0,-1,0,-1,0,1,0,-1])),
    ((0,2,3,9),(1,[0,1,1,0,1,-1])),
    ((0,2,4,9),(1,[0,0,1,0,1,-1])),
    ((0,2,5,9),(1,[1,0,1,-1])),
    ((0,2,6,9),(-1,[-1,0,-1])),
    ((0,2,7,9),(-1,[-1,0,-1])),
    ((0,2,8,9),(-1,[-1,0,-1,0,0,1])),
    ((0,3,4,9),(1,[0,1,1,0,1,-1,-1,1])),
    ((0,3,5,9),(-1,[-1,-1,-1,0,0,0,1,-1])),
    ((0,3,6,9),(-1,[-1,0,-1])),
    ((0,3,7,9),(-1,[0,-1,-1,-1,0,0,1,-1])),
    ((0,3,8,9),(-1,[0,-1,-1,-1,0,1,1,-1])),
    ((0,4,5,9),(-1,[-1,-1,-1])),
    ((0,4,6,9),(-1,[-1,0,-1,0,0,0,1,1])),
    ((0,4,7,9),(-1,[-1,1,-1,1,-1,1,1,2])),
    ((0,4,8,9),(-1,[-1,1,-1,1,-1,0,1,2])),
    ((0,5,6,9),(-1,[-2,2,-1,2,-1,1,1,3])),
    ((0,5,7,9),(-1,[-1,1,0,1,-1,1,1,2])),
    ((0,5,8,9),(-1,[-2,3,-1,3,-2,1,1,4])),
    ((0,6,7,9),(-1,[-1,2,0,1,-1,1,1,3])),
    ((0,6,8,9),(-1,[-2,4,-1,3,-2,1,1,5])),
    ((0,7,8,9),(-1,[-1,3,0,2,-2,1,1,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_26 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history26) : False := by
  exact split_left H hh 9 choices26 (by decide +kernel)

private def choices25 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(-1,[-1,1,-1,0,0,0,-1])),
    ((4,5,8,10),(-1,[-1,1,-1,0,0,0,-1])),
    ((4,5,9,10),(-1,[-1,1,-1,0,0,0,-1])),
    ((4,6,7,10),(-1,[0,0,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_25 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history25) : False := by
  rcases split_right H hh 4 choices25 (by decide +kernel) with he | doneFalse
  · exact case_26 a H (add_fact he hh)
  · exact doneFalse

private def choices28 : List Choice :=
  [
    ((0,1,2,7),(1,[0,-1,0,1,-1,1,0,1])),
    ((0,1,3,7),(1,[0,-1,0,1,-1,1,0,1])),
    ((0,1,4,7),(1,[2,-1,0,1,-1,1,2,2])),
    ((0,1,5,7),(1,[0,1,1,-1,1,-1])),
    ((0,1,6,7),(1,[0,1,1,0,-1])),
    ((0,2,3,7),(1,[2,-1,0,1,-1,1,2,3])),
    ((0,2,4,7),(1,[0,0,1])),
    ((0,2,5,7),(1,[0,1,1,0,-1])),
    ((0,2,6,7),(1,[0,1,1,0,-1])),
    ((0,3,4,7),(1,[1,-1,0,1,-1,1])),
    ((0,3,5,7),(1,[2,-1,-1,1,-1,1,1,2])),
    ((0,3,6,7),(-1,[-1,1,1,-1,1,-1,0,-1])),
    ((0,4,5,7),(1,[1])),
    ((0,4,6,7),(-1,[-1,0,0,-1,1])),
    ((0,5,6,7),(-1,[-1,1,0,-1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_28 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history28) : False := by
  exact split_left H hh 7 choices28 (by decide +kernel)

private def choices27 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[1,1,-1])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(1,[1,1,-1])),
    ((0,3,4,6),(1,[1,2,-1,0,0,-1])),
    ((0,3,5,6),(1,[2,2,-1,0,-1,-1])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_27 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history27) : False := by
  rcases split_left H hh 6 choices27 (by decide +kernel) with he | doneFalse
  · exact case_28 a H (add_fact he hh)
  · exact doneFalse

private def choices20 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((2,3,4,5),(1,[1,0,0,0,-1])),
    ((3,4,5,6),(0,[])),
    ((4,6,8,9),(-1,[0,-1,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,6,8,9),(-1,[0,-1,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_20 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history20) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices20 (by decide +kernel) with he | he | he | doneFalse
  · exact case_21 a H (add_fact he hh)
  · exact case_25 a H (add_fact he hh)
  · exact case_27 a H (add_fact he hh)
  · exact doneFalse

private def choices31 : List Choice :=
  [
    ((4,5,6,10),(-1,[-2,0,1,-2,1,0,1,-2])),
    ((4,5,7,10),(-1,[-1,-1,1,-1,0,0,1])),
    ((4,5,8,10),(-1,[-1,-1,1,-1,0,0,1])),
    ((4,5,9,10),(-1,[-1,-1,1,-1,1,-1,1])),
    ((4,6,7,10),(-1,[0,0,0,-1])),
    ((4,6,8,10),(-1,[0,0,0,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1,1,-1])),
    ((4,7,8,10),(-1,[1,-1,1,0,-1,0,1,2])),
    ((4,7,9,10),(-1,[0,0,0,-1,1,-1])),
    ((4,8,9,10),(-1,[1,-1,1,0,0,-1,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_31 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history31) : False := by
  exact split_right H hh 4 choices31 (by decide +kernel)

private def choices32 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,1,0,0,0,2,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,-1,1,0,0,0,1,1])),
    ((0,1,5,6),(1,[2,-2,2,-1,0,-1,2,2])),
    ((0,2,3,6),(1,[0,0,1,0,0,0,1,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,1,-1,1,-1])),
    ((0,3,4,6),(1,[0,0,1])),
    ((0,3,5,6),(1,[1,0,1,-1])),
    ((0,4,5,6),(1,[2,-1,2,-1,0,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_32 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history32) : False := by
  exact split_left H hh 6 choices32 (by decide +kernel)

private def choices30 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,1])),
    ((1,2,4,5),(1,[0,1,0,0,0,1])),
    ((3,4,5,6),(0,[])),
    ((4,6,8,9),(-1,[0,0,-1,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_30 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history30) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices30 (by decide +kernel) with he | he | doneFalse
  · exact case_31 a H (add_fact he hh)
  · exact case_32 a H (add_fact he hh)
  · exact doneFalse

private def choices33 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[2,2,-1,0,-1,2])),
    ((0,2,3,6),(1,[0,1,0,0,0,1,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(1,[1,1,-1])),
    ((0,3,4,6),(1,[0,1])),
    ((0,3,5,6),(1,[1,1,-1])),
    ((0,4,5,6),(1,[2,2,-1,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_33 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history33) : False := by
  exact split_left H hh 6 choices33 (by decide +kernel)

private def choices29 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[1,0,0,0,1,1])),
    ((1,2,4,5),(1,[1,0,0,0,1])),
    ((1,3,4,5),(1,[1])),
    ((2,3,4,5),(1,[1])),
    ((4,6,8,9),(-1,[0,-1,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,6,8,9),(-1,[0,-1,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_29 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history29) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices29 (by decide +kernel) with he | he | doneFalse
  · exact case_30 a H (add_fact he hh)
  · exact case_33 a H (add_fact he hh)
  · exact doneFalse

private def choices4 : List Choice :=
  [
    ((0,1,2,5),(1,[0,0,0,0,1])),
    ((0,1,3,5),(1,[0,0,0,0,1])),
    ((0,1,4,5),(0,[])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(0,[])),
    ((0,3,4,5),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_4 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history4) : False := by
  rcases split_left H hh 5 choices4 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_5 a H (add_fact he hh)
  · exact case_12 a H (add_fact he hh)
  · exact case_20 a H (add_fact he hh)
  · exact case_29 a H (add_fact he hh)
  · exact doneFalse

private def choices36 : List Choice :=
  [
    ((2,3,6,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,7,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,1,1])),
    ((2,4,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((2,4,7,9),(-2,[-1,-1,0,-1,2,2,2])),
    ((2,4,8,9),(-2,[-1,-1,0,-1,2,2,2])),
    ((2,5,7,9),(-2,[-1,1,0,-1,2,2,2])),
    ((2,5,8,9),(-2,[-1,1,0,-1,2,2,2])),
    ((3,4,6,7),(-2,[-1,-1,0,1,0,0,2])),
    ((3,4,6,8),(-1,[-1,-1,1,0,0,0,1])),
    ((3,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,5,7,8),(-1,[-1,0,0,1])),
    ((3,4,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,7,9),(-2,[-1,1,0,-1,2,0,2])),
    ((3,5,8,9),(-2,[-1,1,0,-1,2,0,2])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1,0,0,1,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[-1,0,3,-2,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_36 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history36) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(2,9),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices36 (by decide +kernel)

private def choices37 : List Choice :=
  [
    ((0,1,5,6),(-1,[-1,-1,1])),
    ((0,1,5,7),(1,[1,1,-1,-1,1])),
    ((2,3,7,8),(-1,[-1,-1,1,0,0,1])),
    ((2,4,7,8),(-1,[-1,-1,1,0,0,0,1])),
    ((2,3,7,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,1,1])),
    ((2,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((2,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((2,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((3,4,7,8),(-1,[-1,-1,1,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[-1,0,2,-1,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_37 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history37) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices37 (by decide +kernel)

private def choices39 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(1,[1,-1,0,0,0,1,0,1])),
    ((0,2,4,5),(-1,[0,0,-1])),
    ((0,2,3,6),(1,[1,0,1,-1,0,1])),
    ((0,2,4,6),(1,[1,0,1,-1,0,1])),
    ((0,2,5,6),(-1,[0,-1,-1,1])),
    ((0,2,3,7),(1,[3,-1,0,-1,-1,3,0,1])),
    ((0,2,4,7),(1,[1,0,1,0,-1,1])),
    ((0,2,5,7),(1,[1,1,1,-1,-1,1])),
    ((0,2,6,7),(-1,[0,-1,-1,0,1])),
    ((1,2,3,7),(1,[1,1,2,-1,-1,1,0,1])),
    ((1,2,4,7),(1,[3,-1,0,-1,-1,3])),
    ((1,2,5,7),(1,[1,0,0,0,-1,1])),
    ((1,2,6,7),(1,[1,0,0,0,-1,1])),
    ((3,4,8,9),(-1,[0,-1,-1,0,0,0,0,1])),
    ((3,5,8,9),(-1,[0,-1])),
    ((4,5,8,9),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_39 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history39) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10)] choices39 (by decide +kernel)

private def choices38 : List Choice :=
  [
    ((0,1,7,8),(-1,[-1,-1,0,0,1])),
    ((0,2,7,8),(-1,[-1,-1,0,0,1])),
    ((1,2,7,8),(0,[])),
    ((2,3,8,9),(-1,[-1,-1,0,0,0,1])),
    ((2,4,8,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,0,0,1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[1,0,-1,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_38 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history38) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,7),(1,8),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices38 (by decide +kernel) with he | doneFalse
  · exact case_39 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_42 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history42) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,9,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,0,1,0,0,0,1,2]),(1,[-1,1,0,1,0,0,0,2,2]),(1,[-1,1,0,1,0,0,0,2,3]),(1,[-1,1,0,2,0,0,0,2,3]),(1,[-1,2,0,2,0,0,0,3,4]),(1,[-1,3,0,2,1,-1,0,4,5]),(1,[-1,3,1,3,1,-1,-1,4,5]),(1,[-1,4,0,2,2,-1,-1,5,6]),(1,[-1,4,1,3,2,-1,-1,5,6])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_43 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history43) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,1,0,1,0,0,0,1,1]),(1,[-1,1,0,1,0,0,0,2,1]),(1,[-1,1,0,1,0,0,0,2,2]),(1,[-1,1,0,2,0,0,0,2,2]),(1,[-1,2,0,2,0,0,0,3,3]),(1,[-1,3,0,2,1,-1,0,4,4]),(1,[-1,3,1,3,1,-1,-1,4,4]),(1,[-1,4,0,2,2,-1,-1,5,5]),(1,[-1,4,1,3,2,-1,-1,5,5])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_44 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history44) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[-1,1,0,0,0,0,0,1,1]),(1,[-1,1,0,0,0,0,0,2,1]),(1,[-1,1,0,0,0,0,0,2,2]),(1,[-1,1,0,1,0,0,0,2,2]),(1,[-1,2,0,1,0,0,0,3,3]),(1,[-1,3,0,1,1,-1,0,4,4]),(1,[-1,3,1,2,1,-1,-1,4,4]),(1,[-1,4,0,1,2,-1,-1,5,5]),(1,[-1,4,1,2,2,-1,-1,5,5])]
    (by decide +kernel) (by decide +kernel)

private def choices41 : List Choice :=
  [
    ((0,1,2,6),(1,[-1,0,1])),
    ((0,1,3,6),(1,[1,0,1,0,0,0,1,2])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,0,0,1])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[-1,0,0,0,0,0,0,-1])),
    ((0,4,5,6),(-1,[-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_41 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history41) : False := by
  rcases split_left H hh 6 choices41 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_42 a H (add_fact he hh)
  · exact case_43 a H (add_fact he hh)
  · exact case_44 a H (add_fact he hh)
  · exact case_44 a H (carry_new hh he [(1,[1,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices40 : List Choice :=
  [
    ((2,3,5,6),(1,[1,1,-1,0,0,-1])),
    ((2,4,5,6),(0,[])),
    ((3,4,5,6),(1,[1,1,-1,0,0,0,-1])),
    ((3,4,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,5,6,7),(0,[])),
    ((4,5,6,7),(1,[1,0,0,-1])),
    ((4,5,6,8),(1,[1,0,0,0,-1])),
    ((4,5,6,9),(1,[1,0,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_40 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history40) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices40 (by decide +kernel) with he | he | he | doneFalse
  · exact case_41 a H (add_fact he hh)
  · exact case_41 a H (carry_new hh he [(1,[1,0,1,-1,1,0,-1])] (by decide +kernel))
  · exact case_41 a H (carry_new hh he [(1,[1,1,2,-1,0,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices35 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_35 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history35) : False := by
  rcases split_right H hh 4 choices35 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_36 a H (add_fact he hh)
  · exact case_37 a H (add_fact he hh)
  · exact case_38 a H (add_fact he hh)
  · exact case_40 a H (add_fact he hh)
  · exact case_40 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices46 : List Choice :=
  [
    ((1,2,5,6),(-1,[-1,-1,1,0,0,0,1])),
    ((1,2,5,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,2,6,7),(-2,[-1,-1,0,1,0,0,1])),
    ((1,3,6,7),(-2,[-1,-1,0,1,0,0,1])),
    ((1,4,6,7),(-2,[-1,-2,0,1,0,2])),
    ((1,2,5,9),(1,[1,1,-1,0,0,0,-1])),
    ((1,2,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,3,6,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,4,6,9),(-1,[-1,-1,0,0,0,1])),
    ((1,4,7,9),(-1,[-1,-1,0,0,0,1])),
    ((1,4,8,9),(-1,[-1,-1,0,0,1,1])),
    ((1,5,7,9),(-2,[-1,-2,0,-1,2,2])),
    ((1,5,8,9),(-2,[-1,-2,0,-1,2,2])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1,0,0,1,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[-1,0,3,-2,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_46 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history46) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,9),(2,5),(2,6),(3,6),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10)] choices46 (by decide +kernel)

private def choices47 : List Choice :=
  [
    ((1,2,5,6),(-1,[-1,-1,1,0,0,0,1])),
    ((1,2,5,7),(1,[1,1,-1,-1,1,0,-1])),
    ((1,2,6,7),(-1,[-1,-1,0,1,0,0,1])),
    ((1,2,5,9),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,6,9),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,3,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,4,7,9),(-1,[-1,-1,0,0,0,1])),
    ((1,4,8,9),(-1,[-1,-1,0,0,1,1])),
    ((1,5,7,9),(-1,[-1,0,0,0,0,1,1])),
    ((1,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((4,5,7,8),(-1,[-1,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_47 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history47) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,9),(2,5),(2,6),(2,7),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices47 (by decide +kernel)

private def choices49 : List Choice :=
  [
    ((0,1,2,8),(1,[3,-1,0,2,-1,0,1,1])),
    ((0,1,3,8),(1,[0,2,0,-1,-1,0,0,1])),
    ((0,1,4,8),(1,[1,1,0,0,-1])),
    ((0,1,5,8),(1,[1])),
    ((0,1,6,8),(1,[1,0,0,1,-1])),
    ((0,1,7,8),(-1,[-1,0,0,-1,0,1])),
    ((0,2,3,8),(1,[0,0,1,1,-1])),
    ((0,2,4,8),(1,[1,0,1,0,0,0,0,-1])),
    ((0,2,5,8),(1,[1,1,1,0,-1,0,0,-1])),
    ((0,2,6,8),(-1,[-1,-1,-1,-1,1,1,0,1])),
    ((0,2,7,8),(-1,[-1,0,0,-1,0,1])),
    ((0,3,4,8),(1,[2,0,1,1,-1,0,-1,-1])),
    ((0,3,5,8),(-1,[-2,-1,-1,-1,1,1,1,1])),
    ((0,3,6,8),(-1,[-2,0,0,-2,1,1,1])),
    ((0,3,7,8),(-1,[0,-1,-1,0,0,1,1,1])),
    ((0,4,5,8),(-1,[-3,0,0,-2,1,1,1,1])),
    ((0,4,6,8),(-1,[-3,1,1,-3,1,1,1])),
    ((0,4,7,8),(-1,[0,-1,-1,0,0,1,1,2])),
    ((0,5,6,8),(-1,[0,-2,-1,0,1,1,1,2])),
    ((0,5,7,8),(-1,[1,-2,-1,1,0,1,1,2])),
    ((0,6,7,8),(-1,[2,-2,-1,1,0,1,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_49 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history49) : False := by
  exact split_left H hh 8 choices49 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_51 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history51) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,9,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[1,0,-1,-2,1,0,0,1,2]),(1,[1,0,-1,-2,1,0,0,2,2]),(1,[1,0,-1,-2,1,0,0,2,3]),(1,[2,0,-2,-3,2,0,0,3,4]),(1,[3,0,-2,-4,2,0,0,4,5]),(1,[4,0,-2,-5,3,-1,0,5,6]),(1,[4,1,-2,-5,3,-1,0,6,6]),(1,[5,0,-2,-6,4,-1,-1,6,7]),(1,[5,1,-2,-6,4,-1,0,7,7])]
    (by decide +kernel) (by decide +kernel)

private def choices50 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,3,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,6),(1,[1,0,0,-1,0,1,1])),
    ((0,1,5,6),(1,[1,0,0,-1,0,1,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[1,0,1,-1,0,1,1,-1])),
    ((0,2,5,6),(-1,[0,-1,-1,1])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[0,-1,-1,1,0,0,1,1])),
    ((0,4,5,6),(-1,[0,-1,-1,1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_50 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history50) : False := by
  rcases split_left H hh 6 choices50 (by decide +kernel) with he | doneFalse
  · exact case_51 a H (add_fact he hh)
  · exact doneFalse

private def choices52 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,3,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,6),(1,[1,0,1,-1])),
    ((0,1,5,6),(1,[1,0,0,-1,0,0,0,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[1,0,1,-1])),
    ((0,2,5,6),(-1,[0,-1,-1,1])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[0,-1,-1,1,0,0,1,1])),
    ((0,4,5,6),(-1,[0,-1,-1,1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_52 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history52) : False := by
  rcases split_left H hh 6 choices52 (by decide +kernel) with he | doneFalse
  · exact case_51 a H (carry_new hh he [(1,[1,-1,0,-1,1,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices48 : List Choice :=
  [
    ((0,1,5,6),(0,[])),
    ((1,2,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((1,3,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((2,3,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_48 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history48) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices48 (by decide +kernel) with he | he | he | doneFalse
  · exact case_49 a H (add_fact he hh)
  · exact case_50 a H (add_fact he hh)
  · exact case_52 a H (add_fact he hh)
  · exact doneFalse

private def choices54 : List Choice :=
  [
    ((2,3,5,6),(1,[1,1,0,-1,0,0,-1])),
    ((2,4,5,6),(0,[])),
    ((3,4,5,6),(1,[1,1,0,-1,0,0,0,-1])),
    ((3,4,5,7),(1,[1,1,0,0,-1,0,0,-1])),
    ((3,4,6,7),(1,[1,1,0,0,-1,0,0,-1])),
    ((3,5,6,7),(0,[])),
    ((4,5,6,7),(1,[0,1,0,0,-1])),
    ((4,5,6,8),(1,[0,1,0,0,0,-1])),
    ((4,5,6,9),(1,[0,1,0,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((5,6,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_54 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history54) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices54 (by decide +kernel) with he | he | he | doneFalse
  · exact case_44 a H (carry_new hh he [(1,[1,-1,0,1,0,0,0,1])] (by decide +kernel))
  · exact case_44 a H (carry_new hh he [(1,[1,0,0,1,-1,1]),(1,[1,1,0,0,-1,1,0,-1])] (by decide +kernel))
  · exact case_44 a H (carry_new hh he [(1,[1,1,1,1,-1,0,0,0,-1]),(1,[1,2,1,0,-1,0,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices55 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[0,1,1,-1,0,0,0,-1])),
    ((1,2,5,7),(1,[2,2,4,-1,-1,0,0,-4])),
    ((1,2,6,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((2,3,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((5,6,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[2,1,0,-1,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_55 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history55) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices55 (by decide +kernel) with he | he | he | doneFalse
  · exact case_44 a H (carry_new hh he [(1,[1,1,1,1,-1,0,0,0,-1]),(1,[2,1,1,0,-1,0,0,-1,-1])] (by decide +kernel))
  · exact case_44 a H (carry_new hh he [(1,[1,1,0,1,-1,0,1,1,-1]),(1,[2,1,-1,0,-1,0,2,1,-1]),(1,[1,0,-1,0,0,0,1,1])] (by decide +kernel))
  · exact case_44 a H (carry_new hh he [(1,[1,0,1,1,-1]),(1,[2,-1,1,0,-1,0,0,-1,1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices53 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,1,-1,0,0,0,-1])),
    ((1,2,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(0,[])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_53 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history53) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices53 (by decide +kernel) with he | he | he | doneFalse
  · exact case_54 a H (add_fact he hh)
  · exact case_54 a H (carry_new hh he [(1,[1,-1,0,0,0,1,0,1])] (by decide +kernel))
  · exact case_55 a H (add_fact he hh)
  · exact doneFalse

private def choices45 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_45 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history45) : False := by
  rcases split_right H hh 4 choices45 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_46 a H (add_fact he hh)
  · exact case_47 a H (add_fact he hh)
  · exact case_48 a H (add_fact he hh)
  · exact case_53 a H (add_fact he hh)
  · exact case_53 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices58 : List Choice :=
  [
    ((4,5,6,10),(1,[2,1,-1,2,-1,0,0,-1])),
    ((4,5,7,10),(-1,[-2,-1,1,-2,0,1,0,1])),
    ((4,5,8,10),(-1,[-1,0,1,-1])),
    ((4,5,9,10),(-1,[-1,0,1,-1])),
    ((4,6,7,10),(-1,[-1,0,1,-2,0,1])),
    ((4,6,8,10),(-1,[0,0,0,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1])),
    ((4,7,8,10),(-1,[1,-1,1,0,-1,0,0,1])),
    ((4,7,9,10),(-1,[1,-1,1,0,-1,0,0,1])),
    ((4,8,9,10),(-1,[2,-1,1,1,-1,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_58 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history58) : False := by
  exact split_right H hh 4 choices58 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_60 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history60) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[0,0,-1,0,0,0,0,0,1]),(1,[0,0,-1,0,0,0,0,1,1]),(1,[0,0,-1,0,0,0,0,1,2]),(1,[0,0,-2,1,0,0,0,1,3]),(1,[1,0,-2,1,0,0,0,2,4]),(1,[2,0,-2,1,1,-1,0,3,5]),(1,[3,-1,-2,1,2,-1,-1,4,5]),(1,[3,0,-2,1,2,-1,-1,4,6]),(1,[4,-1,-2,1,3,-1,-1,5,6])]
    (by decide +kernel) (by decide +kernel)

private def choices59 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((2,3,5,6),(1,[1,0,0,-1,0,0,-1,1])),
    ((2,4,5,6),(0,[])),
    ((3,4,5,6),(1,[1,0,0,-1])),
    ((3,4,5,7),(1,[1,0,0,0,-1])),
    ((3,4,6,7),(1,[1,0,0,0,-1])),
    ((4,5,8,9),(-1,[-1,-1,1])),
    ((5,6,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_59 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history59) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices59 (by decide +kernel) with he | doneFalse
  · exact case_60 a H (add_fact he hh)
  · exact doneFalse

private def choices62 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[1,0,0,0,-1,0,0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,-1,0,0,0,1])),
    ((0,2,5,6),(1,[1,0,0,1,-1])),
    ((0,1,4,7),(1,[2,0,-3,3,-1,-1,0,0,5])),
    ((0,1,5,7),(1,[2,0,-2,2,-1,-1,0,0,4])),
    ((0,1,6,7),(1,[1,0,0,0,0,-1,0,0,1])),
    ((0,2,5,7),(1,[2,0,1,0,-1,-1,0,0,1])),
    ((0,2,6,7),(1,[1,0,0,1,0,-1])),
    ((1,2,5,6),(1,[1,0,1,0,-1])),
    ((1,2,5,7),(1,[2,0,-1,2,-1,-1,0,0,3])),
    ((1,2,6,7),(1,[1,0,1,0,0,-1])),
    ((2,3,7,8),(1,[0,1,0,1,0,0,-1,-1])),
    ((3,5,8,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,1,-1,1])),
    ((5,6,9,10),(-1,[0,0,0,0,-1])),
    ((5,7,9,10),(-1,[2,-1,-1,1,-1,-1,0,0,3])),
    ((6,7,9,10),(-1,[0,0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_62 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history62) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10)] choices62 (by decide +kernel)

private def choices61 : List Choice :=
  [
    ((3,4,5,10),(1,[1,-1,1,2,-1,-1])),
    ((3,4,6,10),(1,[1,-1,1,0,1,-1])),
    ((3,4,7,10),(1,[1,-1,1,1,0,-1])),
    ((3,4,8,10),(1,[1,-1,1])),
    ((3,4,9,10),(1,[1,-1,1])),
    ((3,5,6,10),(1,[3,-2,2,0,-1,-1,0,1])),
    ((3,5,7,10),(1,[2,-1,1,0,0,-1])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,7,10),(-1,[-1,0,0,-1,0,1])),
    ((3,6,8,10),(-1,[0,-1,1,-1,0,0,0,2])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,-1,1,0,-1,0,0,2])),
    ((3,7,9,10),(-1,[-1,0,0,1,-1])),
    ((3,8,9,10),(-1,[0,-1,1,1,-1,-1,0,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_61 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history61) : False := by
  rcases split_right H hh 3 choices61 (by decide +kernel) with he | doneFalse
  · exact case_62 a H (add_fact he hh)
  · exact doneFalse

private def choices57 : List Choice :=
  [
    ((0,1,4,5),(1,[0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((1,2,6,7),(0,[])),
    ((3,4,8,9),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_57 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history57) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices57 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_58 a H (add_fact he hh)
  · exact case_58 a H (carry_new hh he [(1,[1,-1,0,-1,1,0,0,1])] (by decide +kernel))
  · exact case_59 a H (add_fact he hh)
  · exact case_61 a H (add_fact he hh)
  · exact doneFalse

private def choices63 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,2,3,5),(1,[0,1])),
    ((0,2,3,6),(1,[1,1,0,0,0,1,1])),
    ((0,2,3,7),(1,[2,1,1,-1,0,2,1])),
    ((0,1,7,8),(-1,[-1,0,-1,0,1,-1])),
    ((0,2,3,8),(1,[2,1,1,-1,0,2,1])),
    ((0,3,7,8),(-1,[-1,0,-1,0,1])),
    ((0,5,7,8),(-1,[-1,-1,-1,0,1])),
    ((1,2,3,7),(1,[2,1,1,-1,0,2,1])),
    ((2,3,7,8),(-1,[-1,0,-1,0,1])),
    ((2,5,7,8),(-1,[-1,0,-1,0,1])),
    ((3,5,7,8),(-1,[-1,0,-1,0,1,-1,1])),
    ((3,4,8,9),(-1,[-1,0,-1,0,0,-1,1])),
    ((3,5,7,9),(-1,[-1,0,-1,0,1,-1,1])),
    ((3,5,8,9),(-1,[-1,0,-1,0,0,-1,1])),
    ((4,5,7,8),(-1,[-1,1,-1,0,1,-1])),
    ((4,5,7,9),(-1,[-1,1,-1,0,1,-1])),
    ((4,5,8,9),(-1,[-1,1,-1,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_63 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history63) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,7),(2,3),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices63 (by decide +kernel)

private def choices65 : List Choice :=
  [
    ((2,3,4,10),(1,[3,1,0,-1,-1,-1,-1,3])),
    ((2,3,5,10),(1,[0,1,1,2,-1,-1,-1])),
    ((2,3,6,10),(1,[0,1,1,0,1,-1,-1])),
    ((2,3,7,10),(1,[1,1,0,0,0,-1,-1,1])),
    ((2,3,8,10),(1,[1,0,0,0,0,0,-1,1])),
    ((2,3,9,10),(1,[0,1,1,0,0,0,-1])),
    ((2,4,5,10),(1,[2,1,0,0,-1,-1,-1,1])),
    ((2,4,6,10),(1,[2,1,0,0,-1,-1,-1,1])),
    ((2,4,7,10),(1,[1,0,1,0,0,0,-1])),
    ((2,4,8,10),(1,[1,0,1,0,0,0,-1])),
    ((2,4,9,10),(0,[])),
    ((2,5,6,10),(1,[2,1,0,0,-1,-1,-1,1])),
    ((2,5,7,10),(1,[1,1,1,0,0,-1,-1])),
    ((2,5,8,10),(-1,[-1])),
    ((2,5,9,10),(-1,[0,-1,0,0,0,0,1,1])),
    ((2,6,7,10),(-1,[0,-1,0,-1,0,1,1,1])),
    ((2,6,8,10),(-1,[-1])),
    ((2,6,9,10),(-1,[0,-1,0,0,0,0,1,1])),
    ((2,7,8,10),(-1,[-1,0,0,1,-1])),
    ((2,7,9,10),(-1,[0,-1,0,1,-1,0,1,1])),
    ((2,8,9,10),(-1,[-1,0,0,2,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_65 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history65) : False := by
  rcases split_right H hh 2 choices65 (by decide +kernel) with he | doneFalse
  · exact case_62 a H (carry_new hh he [(1,[-1,0,1,1,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices64 : List Choice :=
  [
    ((3,4,5,10),(1,[1,1,2,-1,-1,0,-1])),
    ((3,4,6,10),(1,[1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,8,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,-1])),
    ((3,5,6,10),(1,[2,1,0,0,-1,0,-1])),
    ((3,5,7,10),(1,[2,1,0,0,-1,0,-1])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,7,10),(-1,[-1,0,-1,0,1])),
    ((3,6,8,10),(-1,[0,0,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,0,-1])),
    ((3,7,9,10),(-1,[-1,0,1,-1])),
    ((3,8,9,10),(-1,[0,0,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_64 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history64) : False := by
  rcases split_right H hh 3 choices64 (by decide +kernel) with he | doneFalse
  · exact case_65 a H (add_fact he hh)
  · exact doneFalse

private def choices56 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[1,0,0,0,0,1])),
    ((1,2,4,5),(1,[1])),
    ((2,3,5,6),(0,[])),
    ((3,4,6,7),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_56 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history56) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices56 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_57 a H (add_fact he hh)
  · exact case_63 a H (add_fact he hh)
  · exact case_63 a H (carry_new hh he [(1,[1,0,-1,1,0,-1,1])] (by decide +kernel))
  · exact case_64 a H (add_fact he hh)
  · exact doneFalse

private def choices68 : List Choice :=
  [
    ((4,5,6,10),(-1,[-3,-1,1,-3,1,1,-2,1])),
    ((4,5,7,10),(-1,[-2,0,1,-2,0,1,-1])),
    ((4,5,8,10),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((4,5,9,10),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((4,6,7,10),(-1,[-1,-1,1,-2,0,1,0,1])),
    ((4,6,8,10),(-1,[0,0,0,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1])),
    ((4,7,8,10),(-1,[1,-1,1,0,-1,0,2,1])),
    ((4,7,9,10),(-1,[1,-1,1,0,-1,0,2,1])),
    ((4,8,9,10),(-1,[2,-1,1,1,-1,-1,3,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_68 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history68) : False := by
  exact split_right H hh 4 choices68 (by decide +kernel)

private def choices70 : List Choice :=
  [
    ((2,3,4,10),(1,[3,1,-5,2,2,-1,-1,4,8])),
    ((2,3,5,10),(2,[-1,2,-1,2,4,-2,-2,-1])),
    ((2,3,6,10),(2,[-1,2,-1,2,4,-2,-2,-1])),
    ((2,3,7,10),(1,[1,1,0,-1,1,0,-1,-1,1])),
    ((2,3,8,10),(1,[1,0,-1,0,1,0,0,0,2])),
    ((2,3,9,10),(1,[0,1,-1,1,0,0,0,0,1])),
    ((2,4,5,10),(1,[3,1,-4,1,2,-1,-1,3,6])),
    ((2,4,6,10),(1,[2,1,0,-2,2,-1,-1,-1,1])),
    ((2,4,7,10),(1,[1,1,-2,1,1,0,-1,1,2])),
    ((2,4,8,10),(1,[1,0,-1,0,1,0,0,0,1])),
    ((2,4,9,10),(1,[0,1,-1,1])),
    ((2,5,6,10),(2,[1,2,-1,0,4,-2,-2,-1])),
    ((2,5,7,10),(1,[1,1,-1,0,1,0,-1,0,1])),
    ((2,5,8,10),(-1,[-1,0,0,1,-1])),
    ((2,5,9,10),(-1,[0,-1,0,0,0,0,0,1,1])),
    ((2,6,7,10),(-1,[0,-1,0,0,-1,0,1,1,1])),
    ((2,6,8,10),(-1,[0,0,-1,1,-1,0,0,2,2])),
    ((2,6,9,10),(-2,[-1,-2,1,0,0,0,0,1])),
    ((2,7,8,10),(-1,[1,0,1,-2,0,-1,0,0,1])),
    ((2,7,9,10),(-2,[-1,-2,1,0,2,-2,0,1])),
    ((2,8,9,10),(-1,[2,0,-3,1,1,-1,-1,4,6]))]
set_option maxHeartbeats 4000000 in
private theorem case_70 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history70) : False := by
  exact split_right H hh 2 choices70 (by decide +kernel)

private def choices69 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,1,0,0,0,2,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,-1,1,0,0,0,1,1])),
    ((0,1,5,6),(1,[1,-1,1,-1,0,0,1,1])),
    ((0,2,3,6),(1,[0,0,1,0,0,0,1,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,1,-1])),
    ((0,3,4,6),(1,[0,0,1])),
    ((0,3,5,6),(1,[1,0,1,-1])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_69 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history69) : False := by
  rcases split_left H hh 6 choices69 (by decide +kernel) with he | doneFalse
  · exact case_70 a H (add_fact he hh)
  · exact doneFalse

private def choices67 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,1])),
    ((1,2,4,5),(1,[0,1,0,0,0,1])),
    ((2,3,5,6),(0,[])),
    ((3,4,6,7),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_67 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history67) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices67 (by decide +kernel) with he | he | he | doneFalse
  · exact case_68 a H (add_fact he hh)
  · exact case_68 a H (carry_new hh he [(1,[1,0,0,-1,1,0,-1,1])] (by decide +kernel))
  · exact case_69 a H (add_fact he hh)
  · exact doneFalse

private def choices72 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,3,4),(1,[1,-3,1,-3,1,1,1,-2])),
    ((1,2,3,5),(1,[0,0,1,0,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,1,1,0,0,0,1,2])),
    ((1,2,4,6),(1,[0,1,1,0,0,0,1,1])),
    ((1,2,5,6),(1,[1,-2,1,-3,1,1,1,-2])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,1,3])),
    ((1,2,4,7),(1,[0,2,1,1,-1,0,1,2])),
    ((1,2,5,7),(1,[1,-1,1,-2,0,1,0,-1])),
    ((1,2,6,7),(1,[1,-2,1,-2,0,1,1,-2])),
    ((3,4,7,8),(-1,[0,-1,0,-1,0,1])),
    ((3,5,7,8),(-1,[-1,2,0,2,-1])),
    ((4,5,7,8),(-1,[-1,0,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1,0,0,0,1,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_72 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history72) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10)] choices72 (by decide +kernel)

private def choices71 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(-1,[-2,1,-2,0,1,1,-2])),
    ((4,5,8,10),(-1,[-1,1,-1,0,0,0,-1])),
    ((4,5,9,10),(-1,[-1,1,-1,0,0,0,-1])),
    ((4,6,7,10),(-1,[-1,1,-2,0,1,0,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_71 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history71) : False := by
  rcases split_right H hh 4 choices71 (by decide +kernel) with he | doneFalse
  · exact case_72 a H (add_fact he hh)
  · exact doneFalse

private def choices74 : List Choice :=
  [
    ((2,3,4,10),(1,[-1,1,2,2,-1,-1,0,-1])),
    ((2,3,5,10),(1,[1,1,-1,0,1,-1,-1,1])),
    ((2,3,6,10),(1,[1,1,-1,1,0,-1,-1,1])),
    ((2,3,7,10),(1,[1,1,-1,1,0,-1,-1,1])),
    ((2,3,8,10),(1,[1,0,0,1,0,0,0,1])),
    ((2,3,9,10),(1,[0,1,1])),
    ((2,4,5,10),(1,[0,1,1,2,-1,-1,0,-1])),
    ((2,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((2,4,7,10),(1,[0,1,1,1,0,-1,0,-1])),
    ((2,4,8,10),(1,[1,0,0,1])),
    ((2,4,9,10),(1,[0,1,1,0,0,0,0,-1])),
    ((2,5,6,10),(1,[2,1,0,2,-1,-1,1,1])),
    ((2,5,7,10),(1,[1,1,0,1,0,-1])),
    ((2,5,8,10),(-1,[-1,0,1,-1])),
    ((2,5,9,10),(-1,[0,-1,0,0,0,0,1,1])),
    ((2,6,7,10),(-1,[0,-1,0,-1,0,1,1,1])),
    ((2,6,8,10),(-1,[0,0,0,-1,0,0,1,1])),
    ((2,6,9,10),(-1,[0,-1,0,0,0,0,1,1])),
    ((2,7,8,10),(-1,[-1,0,1,0,-1])),
    ((2,7,9,10),(-1,[0,-1,0,1,-1,0,1,1])),
    ((2,8,9,10),(-1,[-1,0,1,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_74 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history74) : False := by
  exact split_right H hh 2 choices74 (by decide +kernel)

private def choices73 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[1,1,-1])),
    ((0,2,3,6),(1,[0,1,0,0,0,1,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(1,[1,1,-1])),
    ((0,3,4,6),(1,[0,1])),
    ((0,3,5,6),(1,[1,1,-1])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_73 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history73) : False := by
  rcases split_left H hh 6 choices73 (by decide +kernel) with he | doneFalse
  · exact case_74 a H (add_fact he hh)
  · exact doneFalse

private def choices66 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[1,0,0,0,1,1])),
    ((1,2,4,5),(1,[1,0,0,0,1])),
    ((1,3,4,5),(1,[1])),
    ((2,3,4,5),(1,[1])),
    ((3,4,5,6),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_66 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history66) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices66 (by decide +kernel) with he | he | he | doneFalse
  · exact case_67 a H (add_fact he hh)
  · exact case_71 a H (add_fact he hh)
  · exact case_73 a H (add_fact he hh)
  · exact doneFalse

private def choices34 : List Choice :=
  [
    ((0,1,2,5),(1,[0,0,0,0,1])),
    ((0,1,3,5),(1,[0,0,0,0,1])),
    ((0,1,4,5),(0,[])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(0,[])),
    ((0,3,4,5),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_34 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history34) : False := by
  rcases split_left H hh 5 choices34 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_35 a H (add_fact he hh)
  · exact case_45 a H (add_fact he hh)
  · exact case_56 a H (add_fact he hh)
  · exact case_66 a H (add_fact he hh)
  · exact doneFalse

private def choices77 : List Choice :=
  [
    ((0,3,5,6),(-1,[-1,-1,1,1,-1])),
    ((0,4,5,6),(-1,[-1,-1,1,1,-1,1,1])),
    ((0,3,5,7),(-1,[-1,-1,1,1,-1])),
    ((0,3,6,7),(-2,[-1,-1,0,1,0,2])),
    ((0,4,5,7),(-1,[-1,-1,1,1,-1,1,1])),
    ((0,4,6,7),(-2,[-1,-1,0,1,0,2,2])),
    ((3,4,5,6),(-1,[-1,-1,1,1,-1,0,1])),
    ((3,4,5,7),(-1,[-1,-1,1,0,0,0,1])),
    ((3,4,6,7),(-2,[-1,-1,0,1,0,0,2])),
    ((3,4,5,8),(-1,[-1,-1,1,0,0,0,1])),
    ((3,4,6,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1,0,1,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_77 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history77) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices77 (by decide +kernel)

private def choices78 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,-1,0,1])),
    ((2,3,7,8),(-1,[-1,-1,0,1,0,1])),
    ((2,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((2,3,7,9),(-1,[-1,-1,0,0,0,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,1,1])),
    ((2,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((2,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((2,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((2,6,8,9),(-1,[-1,0,2,0,-1,1,1])),
    ((3,4,7,8),(-1,[-1,-1,0,1,0,0,1])),
    ((3,4,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,0,1])),
    ((3,6,8,9),(-1,[-1,0,2,0,-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1,0,1,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_78 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history78) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices78 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_81 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history81) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,9,10,12,13,14,15] 5 ![(1,[]),(1,[0,1,-1,-1,1]),(1,[-1,1,0,0,2,-1,-1]),(1,[-1,2,-1,-1,3,-1,-1,1]),(1,[-1,3,-2,-2,4,-1,-1,1,1]),(1,[-1,4,-3,-2,5,-1,-1,1,1]),(1,[-1,4,-3,-2,5,-1,-1,1,1]),(1,[-1,5,-3,-2,6,-2,-1,1,1]),(1,[-1,5,-3,-2,7,-2,-2,1,1]),(1,[-1,6,-3,-2,7,-2,-2,1,1]),(1,[-1,6,-3,-2,8,-2,-2,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices80 : List Choice :=
  [
    ((0,1,5,6),(-1,[0,-1,-1,1])),
    ((0,3,5,6),(-2,[1,-1,-1,1,0,0,2])),
    ((0,1,5,8),(1,[-1,1,1,0,0,-1])),
    ((0,1,6,8),(1,[0,1,1,0,-1])),
    ((0,2,6,8),(0,[])),
    ((0,2,7,8),(-1,[0,-1,-1,0,0,1])),
    ((0,3,5,8),(-1,[1,-2,-2,0,1,1,1])),
    ((0,3,7,8),(-2,[1,-1,-1,-1,0,2,2])),
    ((1,3,5,6),(-1,[0,-1,-1,1,0,0,1])),
    ((2,3,5,6),(-1,[0,-1,-1,1,0,0,1])),
    ((2,3,5,7),(1,[0,1,1,0,-1,0,-1])),
    ((2,3,5,8),(1,[-1,1,1,0,0,-1,-1])),
    ((2,3,7,8),(-1,[0,-1,-1,0,0,1,1])),
    ((3,4,8,9),(-1,[0,-1,-1,0,0,0,0,1])),
    ((4,5,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,1,0,-1,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_80 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history80) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(1,5),(1,6),(2,6),(2,7),(2,8),(3,5),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices80 (by decide +kernel) with he | doneFalse
  · exact case_81 a H (add_fact he hh)
  · exact doneFalse

private def choices79 : List Choice :=
  [
    ((0,1,5,6),(-1,[-1,-1,1])),
    ((0,1,5,7),(1,[1,1,0,-1])),
    ((0,1,5,8),(1,[1,1,1,-1,-1])),
    ((0,1,7,8),(-1,[-1,-1,0,0,1])),
    ((0,2,7,8),(-1,[-1,-1,0,0,1])),
    ((0,3,7,8),(-1,[-1,-1,0,0,1])),
    ((2,3,7,8),(-1,[-1,-1,0,0,1,1])),
    ((3,4,8,9),(-1,[-1,-1,0,0,0,0,1])),
    ((3,5,8,9),(-1,[-1])),
    ((3,6,8,9),(-1,[-1,0,1])),
    ((4,5,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1,0,1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_79 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history79) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,5),(1,7),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices79 (by decide +kernel) with he | doneFalse
  · exact case_80 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_84 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history84) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,8,9,10,11] 0 ![(1,[]),(1,[]),(1,[0,-1,1,1,-1]),(1,[0,-1,1,1,-1,0,0,1]),(1,[0,-1,1,1,-1,0,0,1,1]),(1,[0,-1,1,2,-1,0,0,1,1]),(1,[0,-1,2,3,-2,0,0,1,1]),(1,[1,-2,3,4,-3,0,0,1,1]),(1,[1,-2,4,5,-3,0,-1,1,1]),(1,[2,-3,4,5,-4,1,-1,1,1]),(1,[2,-3,5,6,-4,1,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_85 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history85) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,1,1,-1]),(1,[0,-1,1,1,-1,0,0,1]),(1,[0,-1,1,1,-1,0,0,1,1]),(1,[0,-1,1,2,-1,0,0,1,1]),(1,[0,-1,2,3,-2,0,0,1,1]),(1,[1,-2,3,4,-3,0,0,2,1]),(1,[1,-2,4,5,-3,0,-1,2,1]),(1,[2,-3,4,5,-4,1,-1,3,1]),(1,[2,-3,5,6,-4,1,-1,3,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_86 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history86) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,10,11,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,1,1,-1]),(1,[0,-1,1,1,-1,0,0,1]),(1,[0,-1,1,1,-1,0,0,1,1]),(1,[0,-1,1,2,-1,0,0,1,1]),(1,[0,-1,2,3,-2,0,0,1,1]),(1,[1,-2,3,4,-3,0,0,2,2]),(1,[1,-2,4,5,-3,0,-1,2,2]),(1,[2,-3,4,5,-4,1,-1,3,3]),(1,[2,-3,5,6,-4,1,-1,3,3])]
    (by decide +kernel) (by decide +kernel)

private def choices87 : List Choice :=
  [
    ((0,1,6,7),(1,[0,0,1,1,0,-1])),
    ((0,2,6,7),(1,[1,0,0,1,0,0,0,1,1])),
    ((0,3,6,7),(1,[1,0,0,1,0,0,0,0,1])),
    ((0,4,6,7),(1,[1])),
    ((1,2,6,7),(1,[0,1,0,0,1,-1])),
    ((1,3,6,7),(1,[1,0,0,1,0,0,0,0,1])),
    ((1,4,6,7),(1,[1,0,0,1])),
    ((2,3,6,7),(1,[0,0,1,1,0,-1,0,-1])),
    ((2,4,6,7),(1,[1,-1,1,2,-1])),
    ((3,4,6,7),(1,[0,0,1,1,0,-1,0,0,-1])),
    ((3,4,6,8),(1,[0,0,1,1,0,0,-1,0,-1])),
    ((3,4,6,9),(1,[2,-2,2,4,-2,1,-1,2,1])),
    ((3,4,8,9),(1,[1,-1,0,1,-1,1,0,1])),
    ((3,5,8,9),(1,[1,-1,0,0,-1,1,0,1])),
    ((3,6,8,9),(1,[1,-1,-1,-1,0,1])),
    ((4,5,8,9),(1,[1,-1,0,0,-1,1,0,1,1])),
    ((4,6,8,9),(1,[1,-1,-1,-1,0,1,0,1,1])),
    ((5,6,8,9),(1,[1,-1,-1,0,0,1,0,1,1])),
    ((6,7,9,10),(-1,[0,0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_87 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history87) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(4,6),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10)] choices87 (by decide +kernel)

private def choices83 : List Choice :=
  [
    ((0,1,2,7),(1,[0,1,2,-1,0,0,1,1])),
    ((0,1,3,7),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[0,0,1])),
    ((0,1,5,7),(1,[0,1,1,-1])),
    ((0,1,6,7),(1,[0,1,1,0,-1])),
    ((0,2,3,7),(1,[1,0,1])),
    ((0,2,4,7),(1,[1,0,1])),
    ((0,2,5,7),(1,[1,1,1,0,-1])),
    ((0,2,6,7),(0,[])),
    ((0,3,4,7),(1,[1,1,2,0,-1,0,-1])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(0,[])),
    ((0,4,5,7),(0,[])),
    ((0,4,6,7),(0,[])),
    ((0,5,6,7),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_83 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history83) : False := by
  rcases split_left H hh 7 choices83 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_84 a H (add_fact he hh)
  · exact case_84 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,0,1])] (by decide +kernel))
  · exact case_85 a H (add_fact he hh)
  · exact case_85 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,0,0,1])] (by decide +kernel))
  · exact case_86 a H (add_fact he hh)
  · exact case_87 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_89 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history89) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,1,2,-1,0,0,1,2]),(1,[-1,1,1,2,-1,0,0,2,2]),(1,[-1,1,1,2,-1,0,0,2,3]),(1,[-1,1,1,3,-1,0,0,2,3]),(1,[-1,1,2,4,-2,0,0,2,3]),(1,[-1,2,2,4,-2,0,0,3,4]),(1,[-1,2,3,5,-2,0,-1,3,4]),(1,[-1,3,2,4,-2,1,-1,4,5]),(1,[-1,3,3,5,-2,1,-1,4,5])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_90 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history90) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,1,1,2,-1,0,0,1,1]),(1,[-1,1,1,2,-1,0,0,2,1]),(1,[-1,1,1,2,-1,0,0,2,2]),(1,[-1,1,1,3,-1,0,0,2,2]),(1,[-1,1,2,4,-2,0,0,2,2]),(1,[-1,2,2,4,-2,0,0,3,3]),(1,[-1,2,3,5,-2,0,-1,3,3]),(1,[-1,3,2,4,-2,1,-1,4,4]),(1,[-1,3,3,5,-2,1,-1,4,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_91 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history91) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[-1,1,1,1,-1,0,0,1,1]),(1,[-1,1,1,1,-1,0,0,2,1]),(1,[-1,1,1,1,-1,0,0,2,2]),(1,[-1,1,1,2,-1,0,0,2,2]),(1,[-1,1,2,3,-2,0,0,2,2]),(1,[-1,2,2,3,-2,0,0,3,3]),(1,[-1,2,3,4,-2,0,-1,3,3]),(1,[-1,3,2,3,-2,1,-1,4,4]),(1,[-1,3,3,4,-2,1,-1,4,4])]
    (by decide +kernel) (by decide +kernel)

private def choices88 : List Choice :=
  [
    ((0,1,2,7),(1,[1,1,2,-1,0,0,2,2])),
    ((0,1,3,7),(1,[-1,1,2,-1,0,0,-1])),
    ((0,1,4,7),(1,[1,1,2,-1,0,0,1,1])),
    ((0,1,5,7),(1,[0,1,1,-1])),
    ((0,1,6,7),(1,[1,0,0,0,0,0,0,1])),
    ((0,2,3,7),(0,[])),
    ((0,2,4,7),(0,[])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(0,[])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(-1,[-1,0,0,0,0,0,0,-1])),
    ((0,4,5,7),(-1,[-1,-1,-1,1])),
    ((0,4,6,7),(-1,[-1])),
    ((0,5,6,7),(-1,[-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_88 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history88) : False := by
  rcases split_left H hh 7 choices88 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_89 a H (add_fact he hh)
  · exact case_90 a H (add_fact he hh)
  · exact case_91 a H (add_fact he hh)
  · exact case_84 a H (carry_new hh he [(1,[1,-1,1,1,-1,0,0,-1,-1])] (by decide +kernel))
  · exact case_91 a H (carry_new hh he [(1,[1,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,0,1]),(1,[1,-1,0,0,0,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_93 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history93) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,0,1,0,0,0,0,1]),(1,[-1,0,0,1,0,0,0,1,1]),(1,[-1,0,0,1,0,0,0,1,2]),(1,[-1,0,0,2,0,0,0,1,2]),(1,[-1,0,1,3,-1,0,0,1,2]),(1,[-1,1,1,4,-1,0,0,2,3]),(1,[-1,1,2,5,-1,0,-1,2,3]),(1,[-1,2,1,5,-1,1,-1,3,4]),(1,[-1,2,2,6,-1,1,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_94 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history94) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,11,12,14,15] 0 ![(1,[]),(1,[]),(1,[-1,0,1,2,-1,0,0,0,1]),(1,[-1,0,1,2,-1,0,0,1,1]),(1,[-1,0,1,2,-1,0,0,1,2]),(1,[-1,0,1,3,-1,0,0,1,2]),(1,[-1,0,2,4,-2,0,0,1,2]),(1,[-1,1,2,5,-2,0,0,2,3]),(1,[-1,1,3,6,-2,0,-1,2,3]),(1,[-1,2,2,6,-2,1,-1,3,4]),(1,[-1,2,3,7,-2,1,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

private def choices92 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(0,[])),
    ((1,2,4,5),(0,[])),
    ((1,2,3,6),(0,[])),
    ((1,2,4,6),(0,[])),
    ((1,2,5,6),(0,[])),
    ((2,3,6,7),(1,[1,0,1,0,0,0,0,1])),
    ((2,4,6,7),(1,[1])),
    ((3,4,6,7),(1,[1,0,1,0,0,0,1])),
    ((4,5,8,9),(1,[1,-1,-1,0,1,0,0,1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_92 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history92) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices92 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_85 a H (carry_new hh he [(1,[1,1,0,1]),(1,[1,0,1,1,-1,0,0,0,-1])] (by decide +kernel))
  · exact case_93 a H (add_fact he hh)
  · exact case_85 a H (carry_new hh he [(1,[1,1,0,0,0,0,0,0,1]),(1,[1,0,1,0,-1])] (by decide +kernel))
  · exact case_94 a H (add_fact he hh)
  · exact case_93 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,0,0,1])] (by decide +kernel))
  · exact case_85 a H (carry_new hh he [(1,[1,1,-1,0,1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices82 : List Choice :=
  [
    ((1,2,5,6),(0,[])),
    ((2,3,6,7),(1,[1,1,0,-1,0,-1])),
    ((2,4,6,7),(0,[])),
    ((2,5,6,7),(0,[])),
    ((3,4,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,5,6,7),(0,[])),
    ((4,5,6,7),(1,[1,0,0,-1])),
    ((4,5,6,8),(1,[1,0,0,0,-1])),
    ((4,5,6,9),(1,[1,0,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(0,[])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_82 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history82) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices82 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_83 a H (add_fact he hh)
  · exact case_88 a H (add_fact he hh)
  · exact case_92 a H (add_fact he hh)
  · exact case_88 a H (carry_new hh he [(1,[1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_88 a H (carry_new hh he [(1,[1,1,2,0,-1,0,-1,-1])] (by decide +kernel))
  · exact case_92 a H (carry_new hh he [(1,[1,2,2,-1,-1,0,-1,-1])] (by decide +kernel))
  · exact case_88 a H (carry_new hh he [(1,[1,2,2,-1,-1,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices97 : List Choice :=
  [
    ((0,1,2,6),(2,[1,0,-1,2,-1,0,1,2,3])),
    ((0,1,3,6),(1,[0,0,-1,0,0,1,0,0,1])),
    ((0,1,4,6),(1,[0,0,0,1])),
    ((0,1,5,6),(-1,[-1,0,1,0,0,0,0,0,-1])),
    ((0,2,3,6),(1,[0,1,0,0,0,0,0,0,1])),
    ((0,2,4,6),(-1,[-1,-1,1,0,0,0,0,0,-1])),
    ((0,2,5,6),(-1,[-1,-1,0,0,1,1,-1,0,-1])),
    ((0,3,4,6),(-2,[-1,-2,1,0,1,0,-1,2,-1])),
    ((0,3,5,6),(-2,[-1,-2,1,2,1,0,-1,2,-1])),
    ((0,4,5,6),(-2,[-1,-2,1,2,1,0,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_97 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history97) : False := by
  exact split_left H hh 6 choices97 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_98 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history98) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[0,-1,0,1]),(1,[0,-1,0,1,0,0,0,1]),(1,[0,-1,0,1,0,0,0,1,1]),(1,[0,-1,0,2,0,0,0,1,1]),(1,[1,-1,0,3,-1,0,0,1,2]),(1,[2,-1,1,5,-2,-1,0,1,3]),(1,[3,-1,1,6,-2,-1,-1,1,4]),(1,[3,-1,2,7,-3,-1,-1,1,4]),(1,[4,-1,2,8,-3,-1,-1,1,5])]
    (by decide +kernel) (by decide +kernel)

private def choices96 : List Choice :=
  [
    ((3,4,5,10),(1,[0,1,1,1,0,-1,0,-1])),
    ((3,4,6,10),(1,[0,1,1,1,0,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,1,0,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[0,2,1,1,-1,-1,0,-1])),
    ((3,5,7,10),(0,[])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(0,[])),
    ((3,6,7,10),(0,[])),
    ((3,6,8,10),(-1,[0,-1])),
    ((3,6,9,10),(-1,[0,0,1,-1,0,0,0,1])),
    ((3,7,8,10),(-1,[0,-1])),
    ((3,7,9,10),(-1,[0,0,1,-1,0,0,0,1])),
    ((3,8,9,10),(-1,[0,-1,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_96 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history96) : False := by
  rcases split_right H hh 3 choices96 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_84 a H (carry_new hh he [(1,[1,1,1,0,-1,-1,0,0,1]),(1,[1,1,0,-1,-1,0,0,0,1]),(1,[1,0,0,-1,0,0,0,0,1])] (by decide +kernel))
  · exact case_97 a H (add_fact he hh)
  · exact case_84 a H (carry_new hh he [(1,[1,1,0,0,0,-1,0,0,1]),(1,[1,1,-1,-1,0,0,0,0,1]),(1,[1,0,-1,-1,1,0,0,0,1])] (by decide +kernel))
  · exact case_98 a H (add_fact he hh)
  · exact case_84 a H (carry_new hh he [(1,[1,1,0,0,-1,-1,1,0,1]),(1,[1,1,-1,-1,-1,0,1,0,1]),(1,[1,0,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices95 : List Choice :=
  [
    ((1,2,4,5),(0,[])),
    ((3,4,5,6),(0,[])),
    ((3,4,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,5,6,7),(0,[])),
    ((4,5,6,7),(1,[1,0,0,-1])),
    ((4,5,6,8),(1,[1,0,1,-1,-1])),
    ((4,5,7,8),(0,[])),
    ((5,6,8,9),(0,[])),
    ((5,6,8,10),(1,[1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_95 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history95) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,10),(7,9),(7,10),(8,10),(9,10)] choices95 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_96 a H (add_fact he hh)
  · exact case_88 a H (carry_new hh he [(1,[1,1,1,0,-1,0,-1]),(1,[1,0,-1,1,0,0,0,1])] (by decide +kernel))
  · exact case_88 a H (carry_new hh he [(1,[1,0,1,0,0,0,-1]),(1,[1,-1,-1,1,1,0,0,1])] (by decide +kernel))
  · exact case_88 a H (carry_new hh he [(1,[1,1,2,-1,-1,1,-1,-1]),(1,[1,0,0,0,0,1])] (by decide +kernel))
  · exact case_88 a H (carry_new hh he [(1,[-1,2,2,-1,-1,0,-1,-1]),(1,[-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices76 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_76 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history76) : False := by
  rcases split_right H hh 4 choices76 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_77 a H (add_fact he hh)
  · exact case_78 a H (add_fact he hh)
  · exact case_79 a H (add_fact he hh)
  · exact case_82 a H (add_fact he hh)
  · exact case_79 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_95 a H (add_fact he hh)
  · exact doneFalse

private def choices100 : List Choice :=
  [
    ((1,2,5,6),(-1,[-1,-1,1,1,-1,0,1])),
    ((1,3,5,6),(-1,[-1,-1,1,1,-1,0,1])),
    ((1,4,5,6),(-1,[-1,-1,1,1,-1,1])),
    ((1,2,5,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,3,5,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,4,5,7),(-1,[-1,-1,1,0,0,1])),
    ((1,4,6,7),(-2,[-1,-2,0,1,0,2])),
    ((1,2,5,8),(-1,[-1,-1,1,0,0,0,1])),
    ((1,3,5,8),(-1,[-1,-1,1,0,0,0,1])),
    ((1,4,5,8),(-1,[-1,-1,1,0,0,1])),
    ((1,4,6,8),(-1,[-1,-1,0,1,0,1])),
    ((1,4,7,8),(-1,[-1,-1,0,1,0,1])),
    ((1,5,7,8),(-1,[-1,0,0,1,0,1,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1,0,1,0,-1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_100 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history100) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(3,5),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices100 (by decide +kernel)

private def choices102 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(-1,[-1,-1,0,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(-1,[-1,-1,-1,1,0,0,0,1])),
    ((0,2,5,6),(-1,[-1,-1,0,1,1,-1])),
    ((0,3,4,6),(-1,[-2,-1,0,1,1,-1,1])),
    ((0,3,5,6),(-1,[0,-1,-1,1,1,-1,1,1])),
    ((0,4,5,6),(-1,[0,-1,-1,1,1,-1,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_102 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history102) : False := by
  exact split_left H hh 6 choices102 (by decide +kernel)

private def choices104 : List Choice :=
  [
    ((0,1,2,6),(3,[4,-1,1,0,-2,0,1,3,3])),
    ((0,1,3,6),(3,[0,-1,1,0,-2,0,1,0,3])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(-1,[-1,1,-1,0,0,0,1])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(-1,[-1,1,-1,-1,0,0,1,0,1])),
    ((0,2,5,6),(-3,[2,1,-1,-3,2,0,-1,0,3])),
    ((0,3,4,6),(-3,[-1,1,-1,-3,2,0,-1,3,3])),
    ((0,3,5,6),(-3,[2,1,-1,-3,2,0,-1,3,3])),
    ((0,4,5,6),(-3,[2,1,-1,-3,2,0,-1,3,6]))]
set_option maxHeartbeats 4000000 in
private theorem case_104 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history104) : False := by
  exact split_left H hh 6 choices104 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_105 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history105) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,9,10,12,13,14,15] 0 ![(1,[]),(1,[]),(1,[3,1,-1,-1,-1,0,2,0,4]),(1,[3,1,-1,-1,-1,0,2,1,4]),(1,[3,1,-1,-1,-1,0,2,1,5]),(1,[6,2,-2,-1,-2,0,4,1,8]),(1,[7,2,-2,-1,-3,0,5,1,9]),(1,[9,3,-2,-1,-4,-1,7,1,11]),(1,[10,3,-2,-1,-4,-1,7,1,12]),(1,[11,4,-2,-1,-5,-1,8,1,13]),(1,[12,4,-2,-1,-5,-1,9,1,14])]
    (by decide +kernel) (by decide +kernel)

private def choices103 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,6,7),(-1,[0,-1,-1,0,1,0,0,1])),
    ((1,2,6,9),(1,[0,1,1,0,-1,0,0,-1])),
    ((1,2,7,9),(-1,[0,-1,-1,0,0,0,0,1])),
    ((1,3,7,9),(-1,[0,-1,-1,0,0,0,0,1])),
    ((1,3,8,9),(-1,[0,-1,-1,0,0,1,0,1])),
    ((1,4,7,9),(-1,[0,-1,-1,0,0,0,1])),
    ((1,4,8,9),(-1,[0,-1,-1,0,0,1,1])),
    ((1,5,8,9),(-3,[-2,-1,-3,2,0,-1,3])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(-1,[0,-1,0,0,0,1])),
    ((4,5,8,10),(-1,[0,-1])),
    ((4,5,9,10),(-1,[0,-1,0,0,1,-1])),
    ((4,7,9,10),(-3,[1,2,0,-4,-3,2])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_103 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history103) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,9),(2,6),(2,7),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices103 (by decide +kernel) with he | he | doneFalse
  · exact case_104 a H (add_fact he hh)
  · exact case_105 a H (add_fact he hh)
  · exact doneFalse

private def choices101 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,6,7),(-1,[-1,-1,0,1,0,0,1])),
    ((1,2,6,9),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,3,7,9),(-1,[-1,-1,0,0,0,0,1])),
    ((1,4,7,9),(-1,[-1,-1,0,0,0,1])),
    ((1,4,8,9),(-1,[-1,-1,0,0,1,1])),
    ((1,5,7,9),(-1,[-1,0,0,0,0,1,1])),
    ((1,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((1,6,8,9),(-1,[-1,0,2,0,-1,1,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,-1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_101 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history101) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,9),(2,6),(2,7),(3,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices101 (by decide +kernel) with he | he | doneFalse
  · exact case_102 a H (add_fact he hh)
  · exact case_103 a H (add_fact he hh)
  · exact doneFalse

private def choices107 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(-1,[-1,-1,0,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(-1,[-1,-1,-1,1,0,0,0,1])),
    ((0,2,5,6),(-1,[-1,-1,0,1])),
    ((0,3,4,6),(-1,[-2,-1,0,1,0,0,1])),
    ((0,3,5,6),(-1,[0,-1,-1,1,0,0,1,1])),
    ((0,4,5,6),(-1,[0,-1,-1,1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_107 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history107) : False := by
  exact split_left H hh 6 choices107 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_109 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history109) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[1,0,-1,-1,0,1,0,1,2]),(1,[1,0,-1,-1,0,1,0,2,2]),(1,[1,0,-1,-1,0,1,0,2,3]),(1,[2,0,-2,-1,0,2,0,3,4]),(1,[2,1,-2,-1,-1,2,1,3,5]),(1,[3,1,-2,-1,-1,2,1,4,6]),(1,[3,2,-2,-1,-1,2,1,4,7]),(1,[4,1,-2,-1,-1,3,0,5,7]),(1,[4,2,-2,-1,-1,3,1,5,8])]
    (by decide +kernel) (by decide +kernel)

private def choices108 : List Choice :=
  [
    ((0,1,4,5),(1,[1,-1,0,0,0,1,0,1])),
    ((0,1,4,6),(1,[1,0,1,-1,0,1])),
    ((0,1,4,7),(1,[1,1,0,-1,-1,1,0,1])),
    ((0,1,6,7),(1,[1,0,0,0,-1,1,0,1])),
    ((0,4,6,7),(-1,[0,-1,-1,0,1,0,1,2])),
    ((1,4,6,7),(-1,[0,-1,-1,0,1,0,1])),
    ((1,2,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((1,4,6,8),(-1,[-1,-1,-1,0,1,0,0,1])),
    ((2,4,6,7),(0,[])),
    ((2,4,6,8),(1,[2,0,0,0,-1,1,-1,1])),
    ((3,4,6,8),(1,[1])),
    ((3,4,6,9),(1,[1])),
    ((3,4,8,9),(0,[])),
    ((3,6,8,9),(-1,[2,-1,0,-1,0,2])),
    ((4,6,8,9),(-1,[0,-1,0,1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,1,0,-1,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_108 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history108) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(1,8),(2,7),(2,8),(3,8),(3,9),(4,6),(4,8),(4,9),(4,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices108 (by decide +kernel) with he | he | doneFalse
  · exact case_109 a H (add_fact he hh)
  · exact case_109 a H (carry_new hh he [(1,[1,1,0,0,0,-1,1,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices110 : List Choice :=
  [
    ((0,1,5,6),(0,[])),
    ((0,2,5,6),(-1,[0,-1,-1,1])),
    ((1,2,5,6),(-1,[0,-1,-1,1,0,0,0,1])),
    ((1,2,5,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((1,2,5,8),(1,[-1,1,1,0,0,-1,0,-1])),
    ((1,2,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((1,3,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((2,3,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((4,5,9,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,1,0,-1,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_110 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history110) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,5),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices110 (by decide +kernel) with he | he | he | doneFalse
  · exact case_109 a H (carry_new hh he [(1,[2,1,0,0,1,-1,0,-1,-1]),(1,[1,0,0,0,1,0,-1,0,-1])] (by decide +kernel))
  · exact case_109 a H (carry_new hh he [(1,[2,1,0,0,-1,-1,2,1,-1]),(1,[1,0,0,0,0,0,0,1,-1])] (by decide +kernel))
  · exact case_109 a H (carry_new hh he [(1,[2,-1,0,0,1,-1,0,-1,1]),(1,[1,-1,0,0,1,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices106 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(-1,[-1,-1,1,0,0,0,1])),
    ((1,2,5,7),(1,[1,1,0,-1,0,0,-1])),
    ((1,2,5,8),(1,[1,1,1,-1,-1,0,-1])),
    ((1,2,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((1,3,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((1,4,7,8),(-1,[-1,-1,0,0,1,1])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1,0,1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_106 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history106) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,7),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices106 (by decide +kernel) with he | he | he | doneFalse
  · exact case_107 a H (add_fact he hh)
  · exact case_108 a H (add_fact he hh)
  · exact case_110 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_113 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history113) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,11,12,13,14] 4 ![(1,[]),(1,[0,-1,1,0,-1]),(1,[0,-1,1,-1,-1,0,0,0,1]),(1,[0,-2,2,-1,-2,0,0,1,1]),(1,[0,-3,3,-1,-3,0,0,1,2]),(1,[0,-3,3,-1,-3,0,0,1,2]),(1,[0,-3,4,-1,-4,0,0,1,2]),(1,[1,-4,4,-1,-5,0,1,1,3]),(1,[1,-4,5,-1,-5,0,0,1,3]),(1,[2,-5,4,-1,-6,1,1,1,4]),(1,[2,-5,5,-1,-6,1,1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices112 : List Choice :=
  [
    ((0,1,4,5),(-1,[-1])),
    ((2,3,5,6),(-1,[-1,0,0,0,0,0,1])),
    ((2,4,5,6),(-2,[-1,-1,0,1,0,0,2,2])),
    ((3,4,5,6),(-1,[-1,0,1])),
    ((3,4,5,8),(1,[1,1,0,0,0,-1,0,-1])),
    ((3,4,6,8),(1,[1,1,0,1,-1,-1,0,-1])),
    ((3,4,7,8),(-1,[-1,0,1,-1,0,1])),
    ((3,5,6,8),(0,[])),
    ((4,5,6,7),(1,[0,1,0,0,-1])),
    ((4,5,6,8),(1,[0,1,0,0,0,-1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_112 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history112) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(2,6),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices112 (by decide +kernel) with he | he | doneFalse
  · exact case_113 a H (add_fact he hh)
  · exact case_113 a H (carry_new hh he [(1,[1,1,2,0,0,-1,-1,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices114 : List Choice :=
  [
    ((0,1,4,5),(2,[1,-1,0,1,0,0,1])),
    ((0,1,4,6),(1,[2,-1,-2,1,0,0,2,2])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,0,1])),
    ((0,3,5,6),(-1,[-1])),
    ((1,3,5,6),(-2,[-1,-1,0,1,0,0,1])),
    ((2,3,5,6),(1,[1,0,-1])),
    ((2,3,5,7),(1,[1,0,-1])),
    ((2,3,6,7),(1,[1,0,-1,1,-1])),
    ((2,4,6,7),(1,[1,0,-1,1,-1])),
    ((3,4,6,7),(1,[1,0,-1,1,-1])),
    ((3,4,6,8),(1,[1,0,-1,1,0,-1])),
    ((3,4,7,8),(1,[1,0,-1,1,0,-1])),
    ((3,4,6,10),(1,[1,0,-1,1,1,-1])),
    ((3,4,7,10),(1,[1,0,-1,1,1,-1])),
    ((3,4,8,10),(1,[1,0,-1,1])),
    ((3,4,9,10),(1,[1,0,-1,1])),
    ((3,7,9,10),(-1,[1,-1,-1,0,0,0,1,2])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_114 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history114) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,6),(2,7),(3,5),(3,6),(3,7),(3,8),(3,10),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10)] choices114 (by decide +kernel)

private def choices111 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,3,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(-1,[-1,-1,1])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[-1,-1,1,0,0,1,1])),
    ((0,4,5,6),(-1,[-1,-1,1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_111 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history111) : False := by
  rcases split_left H hh 6 choices111 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_112 a H (add_fact he hh)
  · exact case_83 a H (carry_new hh he [(1,[0,1,1,-1,0,0,0,-1]),(1,[1,-1,0,1])] (by decide +kernel))
  · exact case_83 a H (carry_new hh he [(1,[0,1,1,-1,0,0,0,-1]),(1,[1,-1,-1,1,0,0,0,1])] (by decide +kernel))
  · exact case_114 a H (add_fact he hh)
  · exact doneFalse

private def choices116 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[1,0,1])),
    ((0,2,5,6),(-1,[-1,0,0,0,0,0,0,-1])),
    ((0,1,4,7),(1,[1,0,1])),
    ((0,1,6,7),(1,[1,1,1,0,-1])),
    ((0,2,5,7),(1,[2,1,1,0,-1])),
    ((1,2,5,6),(0,[])),
    ((1,2,5,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((1,2,5,8),(1,[0,1,1,1,-1,-1,0,-1])),
    ((1,2,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((5,7,9,10),(-1,[0,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_116 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history116) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(1,8),(2,5),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices116 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_84 a H (carry_new hh he [(1,[0,1,1,1,0,-1]),(1,[-1,1,0,1]),(1,[-1,1,0,0,1,0,0,0,1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[0,1,1,1,0,-1]),(1,[1,0,0,-1,1,0,0,0,1]),(1,[-1,1,0,1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[0,1,1,1,0,-1]),(1,[1,0,0,0,-1,0,1]),(1,[1,0,0,-1,0,0,1,0,1]),(1,[-1,1,0,1,1,0,-1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[0,1,1,1,0,-1]),(1,[-1,1,1,1,-1,0,0,0,-1]),(1,[-1,1,1]),(1,[1,0,-1,0,1,0,0,0,1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[0,1,1,1,0,-1]),(1,[1,0,0,1,-1,0,0,0,-1]),(1,[-1,1,0,0,1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices118 : List Choice :=
  [
    ((3,4,5,10),(1,[6,-2,2,-6,3,-1,-3,6,5])),
    ((3,4,6,10),(1,[5,-2,2,-5,3,-1,-3,5,4])),
    ((3,4,7,10),(1,[3,-1,1,-3,2,0,-2,3,2])),
    ((3,4,8,10),(1,[2,-1,1,-2,1,0,-1,2,1])),
    ((3,4,9,10),(1,[1,0,0,-1,1])),
    ((3,5,6,10),(1,[4,-1,2,-4,2,-1,-2,4,3])),
    ((3,5,7,10),(1,[2,0,1,-2,1,0,-1,2,1])),
    ((3,5,8,10),(1,[1,0,1,-1])),
    ((3,5,9,10),(-1,[0,-1,0,0,0,0,-1])),
    ((3,6,7,10),(1,[1,0,1,-1,1,0,-1])),
    ((3,6,8,10),(-1,[0,0,-1])),
    ((3,6,9,10),(-1,[1,-1,0,-1,0,0,-1,1,2])),
    ((3,7,8,10),(-1,[2,-1,0,-2,1,-1,-1,2,3])),
    ((3,7,9,10),(-1,[3,-2,1,-3,1,-1,-2,3,4])),
    ((3,8,9,10),(-1,[4,-2,1,-4,2,-1,-3,4,5]))]
set_option maxHeartbeats 4000000 in
private theorem case_118 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history118) : False := by
  exact split_right H hh 3 choices118 (by decide +kernel)

private def choices117 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,0,0,1,0,0,1])),
    ((0,1,3,6),(1,[0,-1,0,0,1,0,0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(-1,[-1,0,-1,1,0,-1])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[-1,0,-1,1,0,-1,1,1])),
    ((0,4,5,6),(-1,[-1,0,-1,1,0,-1,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_117 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history117) : False := by
  rcases split_left H hh 6 choices117 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_113 a H (carry_new hh he [(1,[1,1,1,0,0,-1,0,0,-1]),(1,[0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[1,0,1,1,0,-1,0,0,-1]),(1,[0,1,0,1,-1,0,1,0,-1]),(1,[0,1,0,0,0,0,1]),(1,[1,-1,0,0,1,0,-1])] (by decide +kernel))
  · exact case_84 a H (carry_new hh he [(1,[1,0,1,0,0,-1]),(1,[0,1,0,1,-1,0,1,0,-1]),(1,[0,1,0,0,0,0,1]),(1,[1,-1,0,-1,1,0,-1,0,1])] (by decide +kernel))
  · exact case_118 a H (add_fact he hh)
  · exact doneFalse

private def choices115 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,3,4,5),(-1,[0,-1,0,0,0,1,1])),
    ((1,3,4,5),(-1,[0,-1,0,0,0,0,1])),
    ((2,3,4,5),(0,[])),
    ((3,4,5,6),(0,[])),
    ((4,5,6,7),(1,[1,0,0,-1])),
    ((4,5,6,8),(1,[1,0,1,-1,-1])),
    ((4,5,7,8),(0,[])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_115 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history115) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices115 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_96 a H (carry_new hh he [(1,[0,0,1,0,0,0,0,-1])] (by decide +kernel))
  · exact case_96 a H (carry_new hh he [(1,[0,0,1,0,0,0,0,-1]),(1,[1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_116 a H (add_fact he hh)
  · exact case_117 a H (add_fact he hh)
  · exact case_117 a H (carry_new hh he [(1,[-1,1,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices99 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_99 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history99) : False := by
  rcases split_right H hh 4 choices99 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_100 a H (add_fact he hh)
  · exact case_101 a H (add_fact he hh)
  · exact case_106 a H (add_fact he hh)
  · exact case_111 a H (add_fact he hh)
  · exact case_106 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_115 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_122 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history122) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,1,0,0,0,1,3]),(1,[0,-2,1,1,0,0,0,1,3]),(1,[1,-3,1,2,0,-1,0,1,4]),(1,[1,-3,2,2,1,-1,-1,1,4]),(1,[2,-4,1,3,0,-1,-1,1,5]),(1,[2,-4,2,3,1,-1,-1,1,5])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_123 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history123) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,1,0,0,0,1,3]),(1,[0,-2,1,1,0,0,0,1,3]),(1,[1,-3,2,2,0,-1,0,1,4]),(1,[1,-3,3,2,1,-1,-1,1,4]),(1,[2,-4,3,3,0,-1,-1,1,5]),(1,[2,-4,4,3,1,-1,-1,1,5])]
    (by decide +kernel) (by decide +kernel)

private def choices121 : List Choice :=
  [
    ((4,5,6,10),(1,[1,2,-1,2,0,-1,0,-1])),
    ((4,5,7,10),(1,[1,2,-1,2,0,-1,0,-1])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(-1,[0,-1,1,-1])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,0,-1])),
    ((4,7,8,10),(-1,[-1,1,1,0,-1,0,0,1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[-1,1,1,0,0,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_121 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history121) : False := by
  rcases split_right H hh 4 choices121 (by decide +kernel) with he | he | he | doneFalse
  · exact case_122 a H (add_fact he hh)
  · exact case_122 a H (carry_new hh he [(1,[1,0,0,0,-1,0,1])] (by decide +kernel))
  · exact case_123 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_125 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history125) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,8,9,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,1,0,0,0,0,1,1]),(1,[-1,1,1,0,0,0,0,2,1]),(1,[-1,1,1,0,0,0,0,2,2]),(1,[-2,2,2,1,0,0,0,3,3]),(1,[-2,2,3,1,0,0,0,3,3]),(1,[-2,3,3,1,0,0,0,4,4]),(1,[-2,3,4,1,1,0,-1,4,4]),(1,[-2,4,3,1,0,1,-1,5,5]),(1,[-2,4,4,1,1,1,-1,5,5])]
    (by decide +kernel) (by decide +kernel)

private def choices124 : List Choice :=
  [
    ((0,1,2,7),(1,[-1,1])),
    ((0,1,3,7),(1,[1,1,0,0,0,0,1,2])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(1,[1,0,0,0,0,0,0,1])),
    ((0,2,3,7),(1,[-1,1,1,0,0,0,-1])),
    ((0,2,4,7),(1,[1,1,1,0,0,0,1,1])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(0,[])),
    ((0,3,4,7),(1,[0,1,1,0,0,0,-1])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(-1,[-1,0,0,0,0,0,0,-1])),
    ((0,4,5,7),(-1,[-1,-1])),
    ((0,4,6,7),(-1,[-1])),
    ((0,5,6,7),(-1,[-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_124 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history124) : False := by
  rcases split_left H hh 7 choices124 (by decide +kernel) with he | he | he | doneFalse
  · exact case_125 a H (add_fact he hh)
  · exact case_122 a H (carry_new hh he [(1,[1,0,0,-1,0,1]),(1,[1,-1,0,0,0,0,0,-1])] (by decide +kernel))
  · exact case_122 a H (carry_new hh he [(1,[1,0,-1,-1,0,1,0,1]),(1,[1,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices120 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,1])),
    ((0,2,3,5),(1,[0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,1,0,0,0,0,1])),
    ((1,2,3,6),(1,[1,1,0,0,0,0,1])),
    ((2,3,6,7),(1,[1,0,1,-1,0,-1])),
    ((2,4,6,7),(0,[])),
    ((3,4,6,7),(1,[1,0,1,-1,0,0,-1])),
    ((4,5,7,8),(-1,[-1,1,-1,0,1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_120 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history120) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices120 (by decide +kernel) with he | he | he | doneFalse
  · exact case_121 a H (add_fact he hh)
  · exact case_124 a H (add_fact he hh)
  · exact case_124 a H (carry_new hh he [(1,[1,2,0,1,-1,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices126 : List Choice :=
  [
    ((0,1,4,5),(1,[0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1])),
    ((1,2,6,7),(1,[1,0,1,-1])),
    ((1,3,6,7),(1,[1,0,1,-1,0,-1])),
    ((2,3,6,7),(1,[1,0,1,-1,0,-1])),
    ((3,4,7,8),(1,[1,0,1,0,-1,0,-1])),
    ((3,4,7,9),(1,[1,0,1,0,-1,0,-1])),
    ((3,4,7,10),(1,[1,0,1,0,0,0,-1])),
    ((3,4,9,10),(1,[1,0,1,0,0,0,-1])),
    ((3,7,9,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_126 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history126) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(3,10),(4,7),(4,9),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices126 (by decide +kernel)

private def choices128 : List Choice :=
  [
    ((0,1,2,7),(1,[-1,0,0,0,1,0,0,1])),
    ((0,1,3,7),(1,[-1,0,0,0,1,0,0,1])),
    ((0,1,4,7),(1,[0,1,-1,0,0,0,1])),
    ((0,1,5,7),(1,[1,0,1,0,-1])),
    ((0,1,6,7),(1,[1,0,1,0,-1])),
    ((0,2,3,7),(1,[1,-1,2,0,-1,0,-1,1])),
    ((0,2,4,7),(1,[0,0,1])),
    ((0,2,5,7),(1,[0,1])),
    ((0,2,6,7),(1,[1,0,1,0,-1])),
    ((0,3,4,7),(1,[0,1])),
    ((0,3,5,7),(1,[0,1])),
    ((0,3,6,7),(1,[1,1,0,0,-1])),
    ((0,4,5,7),(1,[1,2,-1,0,-1,0,1,-1])),
    ((0,4,6,7),(1,[1,1,1,0,-1,0,0,-1])),
    ((0,5,6,7),(-1,[-1,-1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_128 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history128) : False := by
  exact split_left H hh 7 choices128 (by decide +kernel)

private def choices127 : List Choice :=
  [
    ((4,5,6,10),(1,[1,-1,1,1,-1])),
    ((4,5,7,10),(1,[1,-1,1])),
    ((4,5,8,10),(1,[1,-1,1])),
    ((4,5,9,10),(1,[1,-1,1])),
    ((4,6,7,10),(1,[1,-1,2,0,-1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_127 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history127) : False := by
  rcases split_right H hh 4 choices127 (by decide +kernel) with he | doneFalse
  · exact case_128 a H (add_fact he hh)
  · exact doneFalse

private def choices130 : List Choice :=
  [
    ((3,4,5,10),(1,[-1,1,-1,1,2,-1])),
    ((3,4,6,10),(2,[-1,1,-1,2,3,-2,1,-1])),
    ((3,4,7,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,8,10),(1,[1,0,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[0,1,0,1,0,0,1])),
    ((3,5,6,10),(1,[0,1,-1,1,1,-1])),
    ((3,5,7,10),(1,[0,1,-1,1,1,-1])),
    ((3,5,8,10),(1,[1,1,0,0,0,0,1])),
    ((3,5,9,10),(1,[0,1,-1,1])),
    ((3,6,7,10),(1,[0,1,-1,2,0,-1])),
    ((3,6,8,10),(-1,[-1])),
    ((3,6,9,10),(-1,[0,0,0,-1])),
    ((3,7,8,10),(-1,[-1])),
    ((3,7,9,10),(-2,[-1,-1,1,-2,1,0,-1,1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_130 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history130) : False := by
  exact split_right H hh 3 choices130 (by decide +kernel)

private def choices129 : List Choice :=
  [
    ((4,5,6,10),(1,[1,-1,1,1,-1,1,1])),
    ((4,5,7,10),(1,[1,-1,1,0,0,1,1])),
    ((4,5,8,10),(1,[1,-1,1,0,0,1,1])),
    ((4,5,9,10),(1,[1,-1,1,0,0,1,1])),
    ((4,6,7,10),(1,[1,-1,2,0,-1,1,1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_129 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history129) : False := by
  rcases split_right H hh 4 choices129 (by decide +kernel) with he | doneFalse
  · exact case_130 a H (add_fact he hh)
  · exact doneFalse

private def choices119 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[1])),
    ((0,2,4,6),(1,[1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_119 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history119) : False := by
  rcases split_left H hh 6 choices119 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_120 a H (add_fact he hh)
  · exact case_126 a H (add_fact he hh)
  · exact case_120 a H (carry_new hh he [(1,[1,-1,0,0,0,1])] (by decide +kernel))
  · exact case_127 a H (add_fact he hh)
  · exact case_129 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_134 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history134) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,1,0,0,0,2,3]),(1,[0,-2,1,1,0,0,0,2,3]),(1,[1,-2,1,1,0,0,0,3,4]),(1,[1,-2,2,1,1,0,-1,3,4]),(1,[2,-2,1,1,0,1,-1,4,5]),(1,[2,-2,2,1,1,1,-1,4,5])]
    (by decide +kernel) (by decide +kernel)

private def choices133 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,0,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,0,1])),
    ((2,3,6,7),(1,[0,1,0,1,-1,0,-1])),
    ((2,4,6,7),(0,[])),
    ((3,4,6,7),(1,[0,1,0,1,-1,0,0,-1])),
    ((4,5,7,8),(-1,[-1,-1,1,-1,0,1,1,1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_133 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history133) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices133 (by decide +kernel) with he | he | doneFalse
  · exact case_134 a H (add_fact he hh)
  · exact case_134 a H (carry_new hh he [(1,[1,0,2,0,1,-1,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices135 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,3,6),(1,[0,1,1,0,0,0,1,1])),
    ((0,2,4,6),(1,[0,1,1,0,0,0,1])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,6,7),(1,[0,1,0,1,-1])),
    ((0,2,3,7),(1,[1,3,1,1,-1,0,1,1])),
    ((0,2,4,7),(1,[1,3,1,1,-1,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,6),(1,[0,1,1,0,0,0,1,1])),
    ((1,2,4,6),(1,[0,1,1,0,0,0,1])),
    ((1,2,3,7),(1,[1,3,1,1,-1,0,1,1])),
    ((1,2,4,7),(1,[1,3,1,1,-1,0,1])),
    ((3,5,7,8),(-1,[0,-1,0,-1,0,1,0,1])),
    ((4,5,7,8),(-1,[0,-1,1,-1,0,1])),
    ((4,5,7,9),(-1,[-1,-2,1,-1,0,1,1])),
    ((4,5,8,9),(-1,[-1,-1,1])),
    ((6,7,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_135 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history135) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,3),(2,4),(2,7),(3,7),(3,8),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices135 (by decide +kernel) with he | doneFalse
  · exact case_134 a H (carry_new hh he [(1,[0,1,2,0,1,-1,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices132 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,1])),
    ((0,2,3,5),(1,[0,1,0,0,0,1,1])),
    ((0,2,4,5),(1,[0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,1,0,0,0,1,1])),
    ((1,2,4,5),(1,[0,1,0,0,0,1])),
    ((1,2,3,6),(1,[1,1,0,0,0,1,1])),
    ((1,2,4,6),(1,[1,1,0,0,0,1])),
    ((3,4,6,7),(1,[1,0,1,-1,0,0,-1])),
    ((4,5,7,8),(-1,[-1,1,-1,0,1])),
    ((5,6,8,9),(0,[])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_132 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history132) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,4),(2,6),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices132 (by decide +kernel) with he | he | doneFalse
  · exact case_133 a H (add_fact he hh)
  · exact case_135 a H (add_fact he hh)
  · exact doneFalse

private def choices136 : List Choice :=
  [
    ((0,1,4,5),(1,[0,1])),
    ((0,2,4,5),(1,[0,1])),
    ((1,2,4,5),(1,[0,1,0,0,0,1])),
    ((1,2,4,6),(1,[1])),
    ((1,2,5,6),(1,[1])),
    ((1,2,4,7),(1,[1])),
    ((1,2,5,7),(1,[1])),
    ((1,2,6,7),(1,[1,0,1,-1])),
    ((1,3,6,7),(1,[1,0,1,-1,0,-1])),
    ((2,3,6,7),(1,[1,0,1,-1,0,-1])),
    ((2,3,6,8),(1,[1,0,1,0,-1,-1])),
    ((2,3,7,8),(1,[1,0,1,0,-1,-1])),
    ((3,5,9,10),(-1,[-1,1,-1,0,0,1,1])),
    ((3,7,9,10),(-1,[0,0,-1])),
    ((4,5,9,10),(-1,[-1,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((5,7,9,10),(-1,[0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_136 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history136) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(3,10),(4,10),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)] choices136 (by decide +kernel)

private def choices137 : List Choice :=
  [
    ((0,1,4,5),(1,[0,1])),
    ((0,2,4,5),(1,[0,1])),
    ((0,1,4,6),(1,[1,1,0,0,0,2])),
    ((0,1,5,6),(1,[1])),
    ((0,2,4,6),(1,[1])),
    ((0,2,5,6),(1,[1])),
    ((1,2,4,5),(1,[0,1,0,0,0,1])),
    ((1,2,4,6),(1,[1,0,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,2,4,7),(1,[1,0,0,0,0,1])),
    ((1,2,5,7),(1,[1,0,0,0,0,1])),
    ((1,2,6,7),(1,[1,0,1,-1,0,1])),
    ((1,3,6,7),(1,[1,0,1,-1])),
    ((1,4,6,7),(1,[1,0,1,-1,0,0,-1])),
    ((2,3,6,7),(1,[1,0,1,-1])),
    ((2,4,6,7),(1,[1,0,1,-1,0,0,-1])),
    ((2,3,6,8),(1,[1,0,1,0,-1])),
    ((2,3,7,8),(1,[1,0,1,0,-1])),
    ((2,4,6,8),(1,[1,0,1,0,-1,0,-1])),
    ((2,4,7,8),(1,[1,0,1,0,-1,0,-1])),
    ((3,4,6,7),(1,[1,0,1,-1,0,0,-1])),
    ((6,7,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_137 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history137) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(4,6),(4,7),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)] choices137 (by decide +kernel)

private def choices139 : List Choice :=
  [
    ((2,3,4,10),(1,[2,4,3,1,-1,-1,6,4])),
    ((2,3,5,10),(1,[-1,1,-1,1,2,-1,-1,1])),
    ((2,3,6,10),(1,[2,-1,2,1,-1,-1,0,-1])),
    ((2,3,7,10),(1,[1,1,-1,0,0,0,-1,1])),
    ((2,3,8,10),(1,[1,1,-1,0,0,0,-1,1])),
    ((2,3,9,10),(1,[0,1,0,1,0,0,0,1])),
    ((2,4,5,10),(1,[0,2,-2,1,1,-1,-1,1])),
    ((2,4,6,10),(1,[2,2,-2,0,-1,0,-1,1])),
    ((2,4,7,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((2,4,8,10),(1,[1,0,1,0,0,0,0,-1])),
    ((2,4,9,10),(1,[0,1,0,1])),
    ((2,5,6,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((2,5,7,10),(1,[1,2,0,1,0,-1,1,1])),
    ((2,5,8,10),(1,[1,1])),
    ((2,5,9,10),(-1,[0,-1,1,-1])),
    ((2,6,7,10),(1,[1,1,0,1,0,-1])),
    ((2,6,8,10),(-1,[-1,0,0,0,0,0,1,1])),
    ((2,6,9,10),(-1,[0,0,0,-1,0,0,1,1])),
    ((2,7,8,10),(-1,[-1,0,0,0,0,0,1,1])),
    ((2,7,9,10),(-1,[1,-2,2,-1,-1,0,1,-1])),
    ((2,8,9,10),(-1,[-1,0,0,0,1,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_139 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history139) : False := by
  exact split_right H hh 2 choices139 (by decide +kernel)

private def choices138 : List Choice :=
  [
    ((4,5,6,10),(1,[1,-1,1,1,-1])),
    ((4,5,7,10),(1,[1,-1,1])),
    ((4,5,8,10),(1,[1,-1,1])),
    ((4,5,9,10),(1,[1,-1,1])),
    ((4,6,7,10),(1,[1,-1,2,0,-1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_138 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history138) : False := by
  rcases split_right H hh 4 choices138 (by decide +kernel) with he | doneFalse
  · exact case_139 a H (add_fact he hh)
  · exact doneFalse

private def choices131 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[1,0,0,0,1,1])),
    ((0,2,4,6),(1,[1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(1,[1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_131 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history131) : False := by
  rcases split_left H hh 6 choices131 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_132 a H (add_fact he hh)
  · exact case_136 a H (add_fact he hh)
  · exact case_137 a H (add_fact he hh)
  · exact case_138 a H (add_fact he hh)
  · exact doneFalse

private def choices75 : List Choice :=
  [
    ((0,1,2,5),(1,[0,0,0,0,1])),
    ((0,1,3,5),(1,[0,0,0,0,1])),
    ((0,1,4,5),(0,[])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(0,[])),
    ((0,3,4,5),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_75 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history75) : False := by
  rcases split_left H hh 5 choices75 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_76 a H (add_fact he hh)
  · exact case_99 a H (add_fact he hh)
  · exact case_119 a H (add_fact he hh)
  · exact case_131 a H (add_fact he hh)
  · exact doneFalse

private def choices3 : List Choice :=
  [
    ((5,6,7,10),(0,[])),
    ((5,6,8,10),(0,[])),
    ((5,6,9,10),(0,[])),
    ((5,7,8,10),(-1,[-1])),
    ((5,7,9,10),(-1,[-1])),
    ((5,8,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_3 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history3) : False := by
  rcases split_right H hh 5 choices3 (by decide +kernel) with he | he | he | doneFalse
  · exact case_4 a H (add_fact he hh)
  · exact case_34 a H (add_fact he hh)
  · exact case_75 a H (add_fact he hh)
  · exact doneFalse

private def choices143 : List Choice :=
  [
    ((2,3,6,9),(-1,[-1,0,-1,0,0,1])),
    ((2,3,7,9),(-1,[-1,0,-1,1,0,1])),
    ((2,3,8,9),(-1,[-1,0,-1,2,-1,1])),
    ((2,4,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((2,4,7,9),(-1,[-1,0,-1,1,0,0,1])),
    ((2,4,8,9),(-1,[-1,0,-1,2,-1,0,1])),
    ((2,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((2,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((2,6,8,9),(-1,[0,-1,1,0,1,1,1])),
    ((2,7,8,9),(-1,[0,-1,1,2,-1,1,1])),
    ((3,4,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((3,4,6,8),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,7,8),(-1,[-1,0,-1,1,0,0,1])),
    ((3,5,7,8),(-1,[-1,1,0,-1,1])),
    ((3,4,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,0,-1,1,0,0,1])),
    ((3,4,8,9),(-1,[-1,0,-1,2,-1,0,1])),
    ((3,5,7,9),(-1,[-1,0,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,2,-1])),
    ((3,6,8,9),(-1,[0,-1,1,0,1,0,1])),
    ((3,7,8,9),(-1,[0,-1,1,2,-1,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,2,-1])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((4,7,8,9),(-1,[0,-1,0,2,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,1,-1])),
    ((4,5,9,10),(-1,[-1,1,0,-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,-1,0,1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_143 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history143) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(2,9),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,10),(7,8),(7,10),(8,10),(9,10)] choices143 (by decide +kernel)

private def choices144 : List Choice :=
  [
    ((0,3,6,7),(-2,[-1,0,-1,2,-1,2])),
    ((0,3,6,8),(-1,[-1,0,-1,1])),
    ((0,3,7,8),(-2,[-1,0,-1,0,1,2])),
    ((0,4,7,8),(-2,[-1,0,-1,0,1,2,2])),
    ((2,3,6,8),(-1,[-1,0,-1,1,0,1])),
    ((2,3,7,8),(-1,[-1,0,-1,0,0,1])),
    ((2,4,7,8),(-2,[-1,0,-1,0,1,2,2])),
    ((3,4,7,8),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,0,-1,0,1,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,0,1])),
    ((3,6,8,9),(-1,[0,-1,1,0,1,0,1])),
    ((3,7,8,9),(-1,[0,-1,1,2,-1,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((4,7,8,9),(-1,[0,-1,0,2,-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,-1,0,1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_144 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history144) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(2,8),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(6,10),(7,8),(7,10),(8,10),(9,10)] choices144 (by decide +kernel)

private def choices145 : List Choice :=
  [
    ((0,1,5,6),(1,[1,-1,1])),
    ((0,1,5,7),(1,[1,-1,1,1,-1])),
    ((0,1,6,7),(-1,[-1,0,-1,1])),
    ((0,2,6,7),(-1,[-1,0,-1,1])),
    ((2,3,7,8),(-1,[-1,0,-1,0,1,1])),
    ((3,4,8,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,6,8,9),(-1,[-2,1,-1,0,1,0,1])),
    ((3,7,8,9),(-1,[0,-1,1,2,-1,0,1])),
    ((4,6,8,9),(-1,[-1])),
    ((4,7,8,9),(-1,[-1,0,0,1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_145 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history145) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,10),(7,8),(7,10),(8,10),(9,10)] choices145 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_148 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history148) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,1]),(1,[0,-1,0,0,1,0,0,1]),(1,[0,-1,0,0,1,0,0,1,1]),(1,[0,-1,0,0,2,0,0,1,1]),(1,[1,-2,0,0,3,0,0,2,1]),(1,[1,-2,1,0,4,-1,0,2,1]),(1,[1,-2,2,0,5,-1,-1,2,1]),(1,[2,-3,0,1,4,-1,0,3,1]),(1,[2,-3,1,1,5,-1,0,3,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_149 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history149) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,1]),(1,[0,-1,0,0,1,0,0,1]),(1,[0,-1,0,0,1,0,0,1,1]),(1,[0,-1,0,0,2,0,0,1,1]),(1,[1,-2,0,0,3,0,0,2,2]),(1,[1,-2,1,0,4,-1,0,2,2]),(1,[1,-2,2,0,5,-1,-1,2,2]),(1,[2,-3,0,1,4,-1,0,3,3]),(1,[2,-3,1,1,5,-1,0,3,3])]
    (by decide +kernel) (by decide +kernel)

private def choices147 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,1,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,0,0,1])),
    ((0,1,5,6),(1,[0,1,-1,1])),
    ((0,2,3,6),(1,[1,0,0,0,0,0,0,1])),
    ((0,2,4,6),(1,[1,1,-1,1])),
    ((0,2,5,6),(1,[1,2,-1,1,0,-1])),
    ((0,3,4,6),(1,[1,2,-1,2,0,-1,-1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_147 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history147) : False := by
  rcases split_left H hh 6 choices147 (by decide +kernel) with he | he | doneFalse
  · exact case_148 a H (add_fact he hh)
  · exact case_149 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_151 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history151) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,11,12,13,14,15] 0 ![(1,[]),(1,[]),(1,[-1,1,2,-1,4,0,-1,0,1]),(1,[-1,1,2,-1,4,0,-1,1,1]),(1,[-1,1,2,-1,4,0,-1,1,2]),(1,[-1,1,2,-1,5,0,-1,1,2]),(1,[-1,2,4,-2,8,0,-2,1,2]),(1,[-1,2,5,-2,9,-1,-2,1,2]),(1,[-1,2,6,-2,10,-1,-3,1,2]),(1,[-1,3,6,-2,11,-1,-3,1,2]),(1,[-1,3,7,-2,12,-1,-3,1,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_152 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history152) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,2,-1,4,0,-1]),(1,[-1,1,2,-1,4,0,-1,1]),(1,[-1,1,2,-1,4,0,-1,1,1]),(1,[-1,1,2,-1,5,0,-1,1,1]),(1,[-1,2,4,-2,8,0,-2,1,1]),(1,[-1,2,5,-2,9,-1,-2,1,1]),(1,[-1,2,6,-2,10,-1,-3,1,1]),(1,[-1,3,6,-2,11,-1,-3,1,1]),(1,[-1,3,7,-2,12,-1,-3,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_153 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history153) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,1,2,-1,3,0,-1]),(1,[-1,1,2,-1,3,0,-1,1]),(1,[-1,1,2,-1,3,0,-1,1,1]),(1,[-1,1,2,-1,4,0,-1,1,1]),(1,[-1,2,4,-2,7,0,-2,1,1]),(1,[-1,2,5,-2,8,-1,-2,1,1]),(1,[-1,2,6,-2,9,-1,-3,1,1]),(1,[-1,3,6,-2,10,-1,-3,1,1]),(1,[-1,3,7,-2,11,-1,-3,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices150 : List Choice :=
  [
    ((0,1,2,6),(1,[1,2,-1,4,0,-1,1,1])),
    ((0,1,3,6),(1,[1,2,-1,0,0,-1,0,1])),
    ((0,1,4,6),(1,[0,0,0,1])),
    ((0,1,5,6),(1,[1,0,-1,1,0,1])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(-1,[-1,-2,1,-3,0,1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_150 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history150) : False := by
  rcases split_left H hh 6 choices150 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_151 a H (add_fact he hh)
  · exact case_152 a H (add_fact he hh)
  · exact case_153 a H (add_fact he hh)
  · exact case_153 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_148 a H (carry_new hh he [(1,[1,-1,-2,1,-2,0,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices146 : List Choice :=
  [
    ((1,2,4,5),(0,[])),
    ((2,3,5,6),(1,[1,-1,1,0,0,-1])),
    ((2,4,5,6),(1,[2,-1,2,0,-1,-1,-1])),
    ((3,4,5,6),(1,[1,-1,1,0,0,0,-1])),
    ((3,4,5,7),(1,[1,0,1,-1,0,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(-1,[2,-1,0,0,-1])),
    ((4,7,8,9),(-1,[3,-1,0,-1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_146 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history146) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices146 (by decide +kernel) with he | he | he | doneFalse
  · exact case_147 a H (add_fact he hh)
  · exact case_150 a H (add_fact he hh)
  · exact case_150 a H (carry_new hh he [(1,[1,1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices142 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1,0,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_142 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history142) : False := by
  rcases split_right H hh 4 choices142 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_143 a H (add_fact he hh)
  · exact case_144 a H (add_fact he hh)
  · exact case_145 a H (add_fact he hh)
  · exact case_146 a H (add_fact he hh)
  · exact doneFalse

private def choices155 : List Choice :=
  [
    ((0,3,6,7),(-3,[-1,0,-1,2,-1,3])),
    ((0,4,6,7),(-3,[-1,0,-1,2,-1,3,3])),
    ((2,3,6,9),(-1,[-1,0,-1,0,0,1])),
    ((2,3,7,9),(-1,[-1,0,-1,1,0,1])),
    ((2,3,8,9),(-1,[-1,0,-1,2,-1,1])),
    ((2,4,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((2,4,7,9),(-1,[-1,0,-1,1,0,0,1])),
    ((2,4,8,9),(-1,[-1,0,-1,2,-1,0,1])),
    ((2,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((2,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((2,7,8,9),(-1,[0,-1,1,1,0,1,1])),
    ((3,4,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((3,4,6,8),(-1,[-1,1,-1,0,0,0,1])),
    ((3,4,7,8),(-1,[-1,1,-1,0,0,0,1])),
    ((3,5,7,8),(-3,[-1,0,2,-1,2,0,3])),
    ((3,4,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,0,-1,1,0,0,1])),
    ((3,4,8,9),(-1,[-1,0,-1,2,-1,0,1])),
    ((3,5,7,9),(-1,[-1,0,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,2,-1])),
    ((3,7,8,9),(-1,[0,-1,1,1,0,0,1])),
    ((4,5,7,8),(-1,[-1,1])),
    ((4,5,7,9),(-1,[-1,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,2,-1])),
    ((4,7,8,9),(-1,[0,-1,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,1,-1])),
    ((4,5,9,10),(-3,[-1,0,0,-1,-1])),
    ((4,7,8,10),(-1,[0,-1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((5,7,8,10),(-1,[0,-1])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_155 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history155) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(2,9),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,10),(7,8),(7,10),(8,10),(9,10)] choices155 (by decide +kernel)

private def choices156 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,0,-1,1])),
    ((0,3,6,7),(-2,[-1,0,-1,2,-1,2])),
    ((0,1,6,8),(-1,[-1,0,-1,1])),
    ((0,3,6,8),(-1,[-1,0,-1,1])),
    ((0,3,7,8),(-1,[-1,1,-1])),
    ((0,4,7,8),(-1,[-1,1,-1,0,0,1,1])),
    ((2,3,6,8),(-1,[-1,0,-1,1,0,1])),
    ((2,3,7,8),(-1,[-1,1,-1,0,0,1])),
    ((2,4,7,8),(-1,[-1,1,-1,0,0,0,1])),
    ((3,4,7,8),(-1,[-1,1,-1,0,0,0,1])),
    ((3,4,7,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,4,8,9),(-1,[-1,0,-1,0,1,0,1])),
    ((3,5,8,9),(-1,[-1,0,0,0,1])),
    ((3,7,8,9),(-1,[0,-1,1,1,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,7,8,9),(-1,[0,-1,0,1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,-1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((5,7,8,10),(-1,[0,-1])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_156 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history156) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,6),(2,8),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,8),(7,10),(8,10),(9,10)] choices156 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_159 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history159) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,9,11,12,13,14,15] 8 ![(1,[]),(1,[0,1,-2,0,-1,1,1]),(1,[-1,2,-3,0,-1,1,2]),(1,[-1,3,-5,0,-2,2,3,1]),(1,[-1,4,-7,0,-3,3,4,1,1]),(1,[-1,5,-9,0,-3,4,5,1,1]),(1,[-1,6,-10,-1,-3,5,6,1,1]),(1,[-1,7,-11,-1,-3,5,7,1,1]),(1,[-1,8,-12,-1,-3,6,7,1,1]),(1,[-1,8,-12,-1,-3,6,7,1,1]),(1,[-1,9,-13,-1,-3,7,8,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_160 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history160) : False := by
  exact finish_shape H _ hh
    ![0,2,4,6,8,10,12,13,14,15,16] 8 ![(1,[]),(1,[0,1,-2,0,-1,1,1]),(1,[-1,3,-4,0,-1,2,2]),(1,[-1,4,-6,0,-2,3,3,1]),(1,[-1,5,-8,0,-3,4,4,1,1]),(1,[-1,6,-10,0,-3,5,5,1,1]),(1,[-1,7,-11,-1,-3,6,6,1,1]),(1,[-1,8,-12,-1,-3,6,7,1,1]),(1,[-1,9,-13,-1,-3,7,7,1,1]),(1,[-1,9,-13,-1,-3,7,7,1,1]),(1,[-1,10,-14,-1,-3,8,8,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices158 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,0,0,-1])),
    ((0,2,6,7),(-1,[-1,0,0,-1])),
    ((1,2,6,7),(0,[])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((2,3,8,9),(-1,[0,-1,0,-1,0,0,1])),
    ((2,4,8,9),(-2,[1,-2,0,-1,1,1,2,2])),
    ((3,4,8,9),(-1,[0,-1,0,-1,0,0,0,1])),
    ((4,5,9,10),(-1,[0,-1])),
    ((4,6,9,10),(-2,[-1,2,-2,0,-1,-1])),
    ((5,6,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_158 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history158) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices158 (by decide +kernel) with he | he | he | doneFalse
  · exact case_159 a H (add_fact he hh)
  · exact case_160 a H (add_fact he hh)
  · exact case_159 a H (carry_new hh he [(1,[1,0,0,0,0,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices157 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,0,-1,1])),
    ((0,5,6,7),(-1,[-1,0,0,1,0,1,1])),
    ((1,5,6,7),(-1,[-1,0,0,1,0,1,1])),
    ((2,5,6,7),(-1,[-1,0,0,1,0,1,1])),
    ((2,3,7,8),(-1,[-1,0,-1,0,1,1])),
    ((2,5,6,8),(-1,[-2,0,-1,1,1,0,1])),
    ((3,5,6,7),(-1,[-1,0,0,1])),
    ((3,5,6,8),(-1,[-2,0,-1,1,1,0,1])),
    ((3,4,8,9),(-1,[-1,0,-1,0,0,0,1])),
    ((3,5,6,9),(-1,[-2,0,-1,1,1,0,1])),
    ((3,5,8,9),(-1,[-1])),
    ((3,7,8,9),(-1,[0,-1,1,1,0,0,1])),
    ((4,5,6,8),(0,[])),
    ((4,5,6,9),(1,[1,0,0,0,-1])),
    ((4,5,8,9),(-1,[-1])),
    ((4,7,8,9),(-1,[0,-1,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_157 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history157) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,6),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices157 (by decide +kernel) with he | he | doneFalse
  · exact case_158 a H (add_fact he hh)
  · exact case_158 a H (carry_new hh he [(1,[-1,1,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_163 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history163) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[1,-1,0,0,1,0,0,1,2]),(1,[1,-1,0,0,1,0,0,2,2]),(1,[1,-1,0,0,1,0,0,2,3]),(1,[1,-1,0,0,2,0,0,2,3]),(1,[2,-1,0,0,2,0,0,3,4]),(1,[2,-1,1,0,3,-1,0,3,4]),(1,[2,-1,2,0,4,-1,-1,3,4]),(1,[3,-1,1,1,3,-1,-1,4,5]),(1,[3,-1,2,1,4,-1,-1,4,5])]
    (by decide +kernel) (by decide +kernel)

private def choices162 : List Choice :=
  [
    ((0,1,5,6),(1,[0,1,-1,1])),
    ((0,4,5,6),(-1,[-1,0,0,1,0,0,1,2])),
    ((1,4,5,6),(-1,[-1,0,0,1,0,0,1,2])),
    ((1,2,6,7),(-1,[-1,-1,0,0,1,0,0,1])),
    ((1,4,5,7),(-1,[-1,-1,0,0,1,0,1])),
    ((1,2,6,8),(-1,[-1,-1,-1,0,1,1,0,1])),
    ((1,2,7,8),(-1,[-1,-1,0,0,0,1,0,1])),
    ((1,4,5,8),(-1,[-1,-2,0,-1,1,1,0,2])),
    ((2,4,5,6),(0,[])),
    ((2,4,5,7),(1,[0,2,-1,2,-1,0,-1,-1])),
    ((2,4,5,8),(1,[0,2,0,2,-1,-1,-1,-1])),
    ((3,4,5,8),(1,[0,1,0,1,0,-1,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,7,8,9),(-1,[0,2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,8,10),(-1,[0,0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_162 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history162) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(3,8),(4,5),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices162 (by decide +kernel) with he | he | he | doneFalse
  · exact case_163 a H (add_fact he hh)
  · exact case_163 a H (carry_new hh he [(1,[1,0,1,-1,2,0,0,-1,-1])] (by decide +kernel))
  · exact case_163 a H (carry_new hh he [(1,[1,0,2,-1,2,-1,0,-1,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_165 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history165) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-1,0,0,0,2,0,0,1,2]),(1,[-2,1,0,0,2,0,0,1,3]),(1,[-2,1,1,0,3,-1,0,1,3]),(1,[-2,1,2,0,4,-1,-1,1,3]),(1,[-3,2,1,1,3,-1,-1,1,4]),(1,[-3,2,2,1,4,-1,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices164 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(-1,[-1,1,-1,1,0,0,0,-1])),
    ((0,1,5,6),(1,[0,1,-1,1])),
    ((0,2,3,6),(1,[1])),
    ((1,2,3,5),(0,[])),
    ((1,2,3,6),(1,[1,0,0,0,0,0,0,1])),
    ((1,2,3,7),(1,[1,1,0,1,-1,0,0,1])),
    ((1,2,6,7),(-1,[-1,0,-1,1,1])),
    ((1,2,3,8),(1,[1,2,0,2,-1,-1,0,1])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(-1,[-1,0,-1,1,0,1])),
    ((4,5,8,9),(0,[])),
    ((4,7,8,9),(-1,[0,2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,8,10),(-1,[0,0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_164 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history164) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,8),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices164 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_165 a H (add_fact he hh)
  · exact case_165 a H (carry_new hh he [(1,[1,0,-2,0,-1,1,1,0,1])] (by decide +kernel))
  · exact case_165 a H (carry_new hh he [(1,[-1,1,-1,1,-2,0,0,0,1])] (by decide +kernel))
  · exact case_165 a H (carry_new hh he [(1,[-1,1,-2,1,-2,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_167 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history167) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,8,9,10,11] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-1,0,0,0,2,0,0,1,2]),(1,[-2,1,0,0,3,0,0,1,3]),(1,[-2,1,1,0,4,-1,0,1,3]),(1,[-2,1,2,0,5,-1,-1,1,3]),(1,[-3,2,1,1,5,-1,-1,1,4]),(1,[-3,2,2,1,6,-1,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_168 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history168) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-1,0,0,0,2,0,0,1,2]),(1,[-2,1,0,0,3,0,0,1,3]),(1,[-2,1,1,0,4,-1,0,1,3]),(1,[-2,1,2,0,5,-1,-1,1,3]),(1,[-3,2,1,1,5,-1,-1,1,4]),(1,[-3,2,2,1,6,-1,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices166 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(-1,[0,0,0,-1])),
    ((1,2,3,5),(0,[])),
    ((1,2,4,5),(0,[])),
    ((1,2,3,6),(1,[1,0,0,1,0,0,0,1])),
    ((1,2,4,6),(1,[1,0,0,1])),
    ((1,2,5,6),(1,[1])),
    ((1,2,3,7),(1,[1,1,0,2,-1,0,0,1])),
    ((1,2,4,7),(1,[1,1,0,2,-1])),
    ((1,2,5,7),(1,[1,1,0,1,-1])),
    ((1,2,6,7),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,7,8,9),(-1,[0,2,-1,3,-1,0,0,1])),
    ((4,7,8,9),(-1,[0,2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,8,10),(-1,[0,0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_166 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history166) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices166 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_167 a H (add_fact he hh)
  · exact case_168 a H (add_fact he hh)
  · exact case_167 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(1,[1,0,-1,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(1,[-1,1,-1,1])] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(1,[-1,1,-2,1,-1,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_170 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history170) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,2,0,0,1,1]),(1,[-2,1,0,0,3,0,0,2,1]),(1,[-2,1,1,0,4,-1,0,2,1]),(1,[-2,1,2,0,5,-1,-1,2,1]),(1,[-3,2,1,1,5,-1,-1,3,1]),(1,[-3,2,2,1,6,-1,-1,3,1])]
    (by decide +kernel) (by decide +kernel)

private def choices169 : List Choice :=
  [
    ((0,2,4,5),(-1,[0,0,0,-1])),
    ((0,1,5,6),(1,[1])),
    ((0,2,4,6),(1,[1,0,0,1,0,0,1])),
    ((0,2,5,6),(1,[1])),
    ((0,1,5,7),(1,[0,1,0,1,-1])),
    ((0,2,4,7),(1,[1,1,0,2,-1,0,1])),
    ((0,2,5,7),(1,[1,1,0,1,-1,0,1])),
    ((1,2,4,5),(0,[])),
    ((1,2,4,7),(1,[1,1,0,2,-1,0,1])),
    ((1,2,5,7),(1,[1,1,0,1,-1,0,1])),
    ((1,2,4,8),(1,[1,2,0,3,-1,-1,1])),
    ((1,2,5,8),(1,[1,2,0,2,-1,-1,1])),
    ((1,2,7,8),(0,[])),
    ((4,5,8,9),(1,[1,-1,1,-2,0,0,1])),
    ((4,7,8,9),(-1,[0,2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,8,10),(-1,[0,0,-1])),
    ((6,7,8,9),(1,[1,-2,1,-2,1,0,1])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_169 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history169) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,7),(1,8),(2,4),(2,5),(2,7),(2,8),(3,8),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices169 (by decide +kernel) with he | he | doneFalse
  · exact case_170 a H (add_fact he hh)
  · exact case_170 a H (carry_new hh he [(1,[1,0,-1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices171 : List Choice :=
  [
    ((0,1,5,6),(1,[0,1,-1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((0,1,5,7),(1,[0,1,0,1,-1])),
    ((0,2,5,7),(1,[1,1,0,1,-1,0,1,1])),
    ((0,3,5,7),(1,[1,1,0,1,-1,0,0,1])),
    ((1,2,5,7),(1,[1,1,0,1,-1,0,1,1])),
    ((1,3,5,7),(1,[1,1,0,1,-1,0,0,1])),
    ((1,2,5,8),(1,[1,2,0,2,-1,-1,1,1])),
    ((1,3,5,8),(1,[1,2,0,2,-1,-1,0,1])),
    ((2,3,5,8),(1,[0,1,0,1,0,-1,-1])),
    ((3,4,8,9),(1,[1,-1,1,-1])),
    ((3,5,8,9),(1,[1,-1,1,-2,0,0,1])),
    ((3,7,8,9),(-1,[0,2,-1,3,-1,0,0,1])),
    ((4,5,8,9),(1,[1,-1,1,-2,0,0,0,1])),
    ((4,7,8,9),(-1,[0,2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,0,-1,0,1])),
    ((5,6,9,10),(-1,[0,0,-1])),
    ((5,7,8,10),(-1,[0,0,-1])),
    ((6,7,8,9),(1,[1,-2,1,-2,1,0,0,1])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_171 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history171) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,7),(1,8),(2,5),(2,8),(3,5),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices171 (by decide +kernel)

private def choices161 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,1,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,-1,1])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_161 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history161) : False := by
  rcases split_left H hh 6 choices161 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_162 a H (add_fact he hh)
  · exact case_164 a H (add_fact he hh)
  · exact case_166 a H (add_fact he hh)
  · exact case_166 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_169 a H (add_fact he hh)
  · exact case_171 a H (add_fact he hh)
  · exact doneFalse

private def choices154 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_154 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history154) : False := by
  rcases split_right H hh 4 choices154 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_155 a H (add_fact he hh)
  · exact case_156 a H (add_fact he hh)
  · exact case_157 a H (add_fact he hh)
  · exact case_161 a H (add_fact he hh)
  · exact case_161 a H (carry_new hh he [(1,[1,-1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_175 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history175) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,9,10] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-1,4,2,1,-1,-1,1,1]),(1,[1,-1,5,3,1,-1,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_176 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history176) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,10,11] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,5,2,1,-1,-1,1,1]),(1,[1,-2,6,3,1,-1,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_177 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history177) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,5,2,1,-1,-1,2,1]),(1,[1,-2,6,3,1,-1,-1,2,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_178 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history178) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,5,2,1,-1,-1,2,2]),(1,[1,-2,6,3,1,-1,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_179 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history179) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,5,2,2,-1,-1,2,2]),(1,[1,-2,6,3,2,-1,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_180 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history180) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,6,2,2,-1,-1,2,2]),(1,[1,-2,7,3,2,-1,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_181 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history181) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,7,8,15,16] 0 ![(1,[]),(1,[]),(1,[0,-1,1]),(1,[0,-1,1,0,0,0,0,1]),(1,[0,-1,1,0,0,0,0,1,1]),(1,[0,-1,1,0,1,0,0,1,1]),(1,[0,-1,2,0,1,0,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[1,-2,7,3,2,-2,-1,2,2]),(1,[1,-2,8,4,2,-2,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

private def choices174 : List Choice :=
  [
    ((0,1,2,9),(1,[0,3,2,1,-1,-1,1,1])),
    ((0,1,3,9),(1,[0,3,2,1,-1,-1,0,1])),
    ((0,1,4,9),(1,[0,0,2,1,-1,-1])),
    ((0,1,5,9),(1,[0,1,0,0,1,-1])),
    ((0,1,6,9),(1,[0,1,1,0,0,-1])),
    ((0,1,7,9),(1,[0,1,1,0,0,-1])),
    ((0,1,8,9),(0,[])),
    ((0,2,3,9),(1,[1,2,2,1,-1,-1,0,1])),
    ((0,2,4,9),(1,[1,0,0,1,1,-1])),
    ((0,2,5,9),(1,[1,1,1,0,0,-1])),
    ((0,2,6,9),(1,[1,1,2,0,-1,-1])),
    ((0,2,7,9),(0,[])),
    ((0,2,8,9),(0,[])),
    ((0,3,4,9),(1,[1,2,2,0,-1,-1,-1])),
    ((0,3,5,9),(1,[1,2,2,0,-1,-1,-1])),
    ((0,3,6,9),(0,[])),
    ((0,3,7,9),(0,[])),
    ((0,3,8,9),(0,[])),
    ((0,4,5,9),(0,[])),
    ((0,4,6,9),(0,[])),
    ((0,4,7,9),(0,[])),
    ((0,4,8,9),(0,[])),
    ((0,5,6,9),(0,[])),
    ((0,5,7,9),(0,[])),
    ((0,5,8,9),(0,[])),
    ((0,6,7,9),(0,[])),
    ((0,6,8,9),(0,[])),
    ((0,7,8,9),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_174 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history174) : False := by
  rcases split_left H hh 9 choices174 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_175 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[1,-1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_176 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[1,-1,-1,-2,0,1,1,1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,1])] (by decide +kernel))
  · exact case_177 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[1,-1,-2,-2,0,1,1,1,1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[1,0,-2,-2,0,1,1,1,1])] (by decide +kernel))
  · exact case_177 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_178 a H (add_fact he hh)
  · exact case_177 a H (carry_new hh he [(1,[1,0,-2,-2,1,1,1,0,1])] (by decide +kernel))
  · exact case_178 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,1])] (by decide +kernel))
  · exact case_179 a H (add_fact he hh)
  · exact case_179 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_180 a H (add_fact he hh)
  · exact case_181 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_183 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history183) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,10,11] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,6,3,1,-3,-1,1,1]),(1,[1,-2,7,4,1,-3,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_184 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history184) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,6,3,1,-3,-1,2,1]),(1,[1,-2,7,4,1,-3,-1,2,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_185 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history185) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,6,3,1,-3,-1,2,2]),(1,[1,-2,7,4,1,-3,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_186 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history186) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,6,3,2,-3,-1,2,2]),(1,[1,-2,7,4,2,-3,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_187 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history187) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,7,3,2,-3,-1,2,2]),(1,[1,-2,8,4,2,-3,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_188 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history188) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,8,9,15,16] 0 ![(1,[]),(1,[]),(1,[0,-1,2,1,0,-1]),(1,[0,-1,2,1,0,-1,0,1]),(1,[0,-1,2,1,0,-1,0,1,1]),(1,[0,-1,2,1,1,-1,0,1,1]),(1,[0,-1,3,1,1,-1,0,1,1]),(1,[0,-1,4,2,1,-2,0,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[1,-2,8,4,2,-4,-1,2,2]),(1,[1,-2,9,5,2,-4,-1,2,2])]
    (by decide +kernel) (by decide +kernel)

private def choices182 : List Choice :=
  [
    ((1,2,3,10),(1,[1,2,2,1,0,-1,0,1])),
    ((1,2,4,10),(1,[1,2,2,1,0,-1])),
    ((1,2,5,10),(1,[1,0,0,0,0,1])),
    ((1,2,6,10),(1,[1,0,1])),
    ((1,2,7,10),(1,[1,0,1,0,1,-1])),
    ((1,2,8,10),(0,[])),
    ((1,2,9,10),(-1,[-1,0,0,0,-1])),
    ((1,3,4,10),(1,[1,0,0,1,0,1,-1])),
    ((1,3,5,10),(1,[1,1,1,0,0,0,-1])),
    ((1,3,6,10),(1,[1,1,2,0,0,-1,-1])),
    ((1,3,7,10),(0,[])),
    ((1,3,8,10),(0,[])),
    ((1,3,9,10),(-1,[0,-1,-1,0,0,0,1])),
    ((1,4,5,10),(1,[1,2,2,0,0,-1,-1,-1])),
    ((1,4,6,10),(0,[])),
    ((1,4,7,10),(0,[])),
    ((1,4,8,10),(0,[])),
    ((1,4,9,10),(-1,[-1,1,0,0,-1,0,1,1])),
    ((1,5,6,10),(0,[])),
    ((1,5,7,10),(0,[])),
    ((1,5,8,10),(0,[])),
    ((1,5,9,10),(-1,[-1,1,0,1,-1,0,1,1])),
    ((1,6,7,10),(0,[])),
    ((1,6,8,10),(0,[])),
    ((1,6,9,10),(-1,[-1,2,0,1,-1,0,1,1])),
    ((1,7,8,10),(0,[])),
    ((1,7,9,10),(-1,[-1,3,1,1,-2,0,1,1])),
    ((1,8,9,10),(-1,[-1,4,2,1,-2,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_182 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history182) : False := by
  rcases split_right H hh 1 choices182 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_183 a H (add_fact he hh)
  · exact case_183 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,1])] (by decide +kernel))
  · exact case_184 a H (add_fact he hh)
  · exact case_183 a H (carry_new hh he [(1,[1,0,-2,-2,0,1,1,1,1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_185 a H (add_fact he hh)
  · exact case_184 a H (carry_new hh he [(1,[1,0,-2,-2,1,1,1,0,1])] (by decide +kernel))
  · exact case_185 a H (carry_new hh he [(1,[1,0,-1,-1,1,0,1])] (by decide +kernel))
  · exact case_186 a H (add_fact he hh)
  · exact case_186 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_187 a H (add_fact he hh)
  · exact case_188 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_190 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history190) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,3,2,0,-1,-1]),(1,[0,-1,3,2,0,-1,-1,1]),(1,[0,-1,3,2,0,-1,-1,1,1]),(1,[0,-1,3,2,1,-1,-1,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[0,-1,6,4,1,-2,-2,1,1]),(1,[1,-1,6,4,1,-2,-2,2,1]),(1,[1,-1,7,5,1,-2,-2,2,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_191 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history191) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,3,2,0,-1,-1]),(1,[0,-1,3,2,0,-1,-1,1]),(1,[0,-1,3,2,0,-1,-1,1,1]),(1,[0,-1,3,2,1,-1,-1,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[0,-1,6,4,1,-2,-2,1,1]),(1,[1,-1,6,4,1,-2,-2,2,2]),(1,[1,-1,7,5,1,-2,-2,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_192 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history192) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,9,10,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,3,2,0,-1,-1]),(1,[0,-1,3,2,0,-1,-1,1]),(1,[0,-1,3,2,0,-1,-1,1,1]),(1,[0,-1,3,2,1,-1,-1,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[0,-1,6,4,1,-2,-2,1,1]),(1,[1,-1,6,4,2,-2,-2,2,2]),(1,[1,-1,7,5,2,-2,-2,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_193 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history193) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,9,10,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,3,2,0,-1,-1]),(1,[0,-1,3,2,0,-1,-1,1]),(1,[0,-1,3,2,0,-1,-1,1,1]),(1,[0,-1,3,2,1,-1,-1,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[0,-1,6,4,1,-2,-2,1,1]),(1,[1,-1,7,4,2,-2,-2,2,2]),(1,[1,-1,8,5,2,-2,-2,2,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_194 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history194) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,9,10,15,16] 0 ![(1,[]),(1,[]),(1,[0,-1,3,2,0,-1,-1]),(1,[0,-1,3,2,0,-1,-1,1]),(1,[0,-1,3,2,0,-1,-1,1,1]),(1,[0,-1,3,2,1,-1,-1,1,1]),(1,[0,-1,4,2,1,-1,-1,1,1]),(1,[0,-1,5,3,1,-2,-1,1,1]),(1,[0,-1,6,4,1,-2,-2,1,1]),(1,[1,-1,8,5,2,-3,-2,2,2]),(1,[1,-1,9,6,2,-3,-2,2,2])]
    (by decide +kernel) (by decide +kernel)

private def choices189 : List Choice :=
  [
    ((1,2,6,7),(-1,[-1,0,1,0,0,-1])),
    ((1,2,6,8),(-1,[-1])),
    ((1,2,7,8),(-1,[-1,0,1,0,-1])),
    ((2,3,8,9),(0,[])),
    ((2,4,8,9),(0,[])),
    ((2,5,8,9),(0,[])),
    ((2,6,8,9),(0,[])),
    ((2,7,8,9),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(0,[])),
    ((3,6,8,9),(0,[])),
    ((3,7,8,9),(0,[])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(0,[])),
    ((4,7,8,9),(0,[])),
    ((4,5,8,10),(1,[0,1,1,-1])),
    ((4,6,8,10),(0,[])),
    ((4,7,8,10),(0,[])),
    ((5,6,8,10),(1,[0,0,1])),
    ((5,7,8,10),(0,[])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_189 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history189) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,10),(6,8),(6,10),(7,8),(7,10),(8,10),(9,10)] choices189 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_190 a H (add_fact he hh)
  · exact case_191 a H (add_fact he hh)
  · exact case_192 a H (add_fact he hh)
  · exact case_193 a H (add_fact he hh)
  · exact case_194 a H (add_fact he hh)
  · exact case_190 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,-1,1])] (by decide +kernel))
  · exact case_191 a H (carry_new hh he [(1,[1,0,0,0,1,0,0,-1])] (by decide +kernel))
  · exact case_192 a H (carry_new hh he [(1,[1,0,1,0,0,0,0,-1])] (by decide +kernel))
  · exact case_193 a H (carry_new hh he [(1,[1,0,1,1,0,-1,0,-1])] (by decide +kernel))
  · exact case_190 a H (carry_new hh he [(1,[1,0,0,0,1,0,0,-1])] (by decide +kernel))
  · exact case_191 a H (carry_new hh he [(1,[1,0,1,0,1,0,0,-1,-1])] (by decide +kernel))
  · exact case_192 a H (carry_new hh he [(1,[1,0,2,1,0,-1,0,-1,-1])] (by decide +kernel))
  · exact case_190 a H (carry_new hh he [(1,[1,0,0,-1,1,0,0,-1])] (by decide +kernel))
  · exact case_191 a H (carry_new hh he [(1,[1,0,1,0,1,-1,0,-1,-1])] (by decide +kernel))
  · exact case_190 a H (carry_new hh he [(1,[1,0,1,0,0,-1,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_196 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history196) : False := by
  exact finish_shape H _ hh
    ![0,1,8,9,10,11,12,13,14,15,16] 0 ![(1,[]),(1,[]),(1,[-1,1,4,3,1,-1,-1,1,1]),(1,[-1,1,4,3,1,-1,-1,2,1]),(1,[-1,1,4,3,1,-1,-1,2,2]),(1,[-1,1,4,3,2,-1,-1,2,2]),(1,[-1,1,5,3,2,-1,-1,2,2]),(1,[-1,1,6,4,2,-2,-1,2,2]),(1,[-1,1,7,5,2,-2,-2,2,2]),(1,[-1,2,7,5,2,-2,-2,3,2]),(1,[-1,2,8,6,2,-2,-2,3,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_197 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history197) : False := by
  exact finish_shape H _ hh
    ![0,1,7,8,9,10,11,12,13,14,15] 0 ![(1,[]),(1,[]),(1,[-1,1,4,3,1,-1,-1,1]),(1,[-1,1,4,3,1,-1,-1,2]),(1,[-1,1,4,3,1,-1,-1,2,1]),(1,[-1,1,4,3,2,-1,-1,2,1]),(1,[-1,1,5,3,2,-1,-1,2,1]),(1,[-1,1,6,4,2,-2,-1,2,1]),(1,[-1,1,7,5,2,-2,-2,2,1]),(1,[-1,2,7,5,2,-2,-2,3,1]),(1,[-1,2,8,6,2,-2,-2,3,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_198 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history198) : False := by
  exact finish_shape H _ hh
    ![0,1,6,7,8,9,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,4,3,0,-1,-1,1]),(1,[-1,1,4,3,0,-1,-1,2]),(1,[-1,1,4,3,0,-1,-1,2,1]),(1,[-1,1,4,3,1,-1,-1,2,1]),(1,[-1,1,5,3,1,-1,-1,2,1]),(1,[-1,1,6,4,1,-2,-1,2,1]),(1,[-1,1,7,5,1,-2,-2,2,1]),(1,[-1,2,7,5,1,-2,-2,3,1]),(1,[-1,2,8,6,1,-2,-2,3,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_199 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history199) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,1,3,3,0,-1,-1,1]),(1,[-1,1,3,3,0,-1,-1,2]),(1,[-1,1,3,3,0,-1,-1,2,1]),(1,[-1,1,3,3,1,-1,-1,2,1]),(1,[-1,1,4,3,1,-1,-1,2,1]),(1,[-1,1,5,4,1,-2,-1,2,1]),(1,[-1,1,6,5,1,-2,-2,2,1]),(1,[-1,2,6,5,1,-2,-2,3,1]),(1,[-1,2,7,6,1,-2,-2,3,1])]
    (by decide +kernel) (by decide +kernel)

private def choices195 : List Choice :=
  [
    ((1,2,3,10),(0,[])),
    ((1,2,4,10),(0,[])),
    ((1,2,5,10),(0,[])),
    ((1,2,6,10),(0,[])),
    ((1,2,7,10),(0,[])),
    ((1,2,8,10),(0,[])),
    ((1,2,9,10),(0,[])),
    ((1,3,4,10),(0,[])),
    ((1,3,5,10),(0,[])),
    ((1,3,6,10),(0,[])),
    ((1,3,7,10),(0,[])),
    ((1,3,8,10),(0,[])),
    ((1,3,9,10),(-1,[0,-1,-1,0,0,0,1])),
    ((1,4,5,10),(0,[])),
    ((1,4,6,10),(0,[])),
    ((1,4,7,10),(0,[])),
    ((1,4,8,10),(-1,[-1,-1,-1,0,0,0,0,1])),
    ((1,4,9,10),(-1,[0,-1,-1,0,0,0,0,1])),
    ((1,5,6,10),(0,[])),
    ((1,5,7,10),(-1,[-1,-2,-2,1,0,1,0,1])),
    ((1,5,8,10),(-1,[-1,-1,-1,1])),
    ((1,5,9,10),(-1,[0,-1,-1,1,0,0,1,1])),
    ((1,6,7,10),(-1,[-1,-1,-2,1,0,1])),
    ((1,6,8,10),(-1,[-1,0,-1,1,0,0,0,1])),
    ((1,6,9,10),(-1,[0,0,-1,1,0,0,1,1])),
    ((1,7,8,10),(-1,[-1,1,0,1,-1,0,0,1])),
    ((1,7,9,10),(-1,[0,1,0,1,-1,0,1,1])),
    ((1,8,9,10),(-1,[0,2,1,1,-1,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_195 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history195) : False := by
  rcases split_right H hh 1 choices195 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_196 a H (add_fact he hh)
  · exact case_197 a H (add_fact he hh)
  · exact case_198 a H (add_fact he hh)
  · exact case_199 a H (add_fact he hh)
  · exact case_190 a H (carry_new hh he [(1,[1,-1,1,0,0,-1,0,-1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[1,-1,1,0,0,-1,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,1]),(1,[1,0,0,-1])] (by decide +kernel))
  · exact case_198 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_199 a H (carry_new hh he [(1,[1,0,-1,0,0,0,0,1])] (by decide +kernel))
  · exact case_190 a H (carry_new hh he [(1,[1,-1,0,-1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,1]),(1,[1,-1,0,-1,0,-1,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,1]),(1,[1,-1,0,-1])] (by decide +kernel))
  · exact case_190 a H (carry_new hh he [(1,[1,-1,-1,-1,0,0,0,0,1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[1,0,-2,-2,0,1,1,1,1]),(1,[1,-1,-1,-2,0,0,1,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,1]),(1,[1,-1,-1,-2,0,0,1,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,1]),(1,[1,-1,-2,-3,1,1,1,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_201 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history201) : False := by
  exact finish_shape H _ hh
    ![0,1,7,8,9,10,11,12,13,15,16] 0 ![(1,[]),(1,[]),(1,[-1,1,3,2,1,-1,-1,1,2]),(1,[-1,1,3,2,1,-1,-1,2,2]),(1,[-1,1,3,2,1,-1,-1,2,3]),(1,[-1,1,3,2,2,-1,-1,2,3]),(1,[-1,1,4,2,2,-1,-1,2,3]),(1,[-1,1,5,3,2,-2,-1,2,3]),(1,[-1,1,6,4,2,-2,-2,2,3]),(1,[-1,2,6,4,2,-2,-2,3,4]),(1,[-1,2,7,5,2,-2,-2,3,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_202 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history202) : False := by
  exact finish_shape H _ hh
    ![0,1,6,7,8,9,10,11,12,14,15] 0 ![(1,[]),(1,[]),(1,[-1,1,3,2,1,-1,-1,1,1]),(1,[-1,1,3,2,1,-1,-1,2,1]),(1,[-1,1,3,2,1,-1,-1,2,2]),(1,[-1,1,3,2,2,-1,-1,2,2]),(1,[-1,1,4,2,2,-1,-1,2,2]),(1,[-1,1,5,3,2,-2,-1,2,2]),(1,[-1,1,6,4,2,-2,-2,2,2]),(1,[-1,2,6,4,2,-2,-2,3,3]),(1,[-1,2,7,5,2,-2,-2,3,3])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_203 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history203) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,3,2,0,-1,-1,1,1]),(1,[-1,1,3,2,0,-1,-1,2,1]),(1,[-1,1,3,2,0,-1,-1,2,2]),(1,[-1,1,3,2,1,-1,-1,2,2]),(1,[-1,1,4,2,1,-1,-1,2,2]),(1,[-1,1,5,3,1,-2,-1,2,2]),(1,[-1,1,6,4,1,-2,-2,2,2]),(1,[-1,2,6,4,1,-2,-2,3,3]),(1,[-1,2,7,5,1,-2,-2,3,3])]
    (by decide +kernel) (by decide +kernel)

private def choices200 : List Choice :=
  [
    ((0,1,2,9),(1,[1,3,2,1,-1,-1,2,2])),
    ((0,1,3,9),(1,[1,3,2,1,-1,-1,1,2])),
    ((0,1,4,9),(1,[1,3,2,1,-1,-1,1,1])),
    ((0,1,5,9),(1,[1,3,2,0,-1,-1,1,1])),
    ((0,1,6,9),(1,[1,2,2,0,-1,-1,1,1])),
    ((0,1,7,9),(1,[0,1,1,0,0,-1])),
    ((0,1,8,9),(1,[1,0,0,0,0,0,0,1])),
    ((0,2,3,9),(0,[])),
    ((0,2,4,9),(0,[])),
    ((0,2,5,9),(0,[])),
    ((0,2,6,9),(0,[])),
    ((0,2,7,9),(0,[])),
    ((0,2,8,9),(0,[])),
    ((0,3,4,9),(0,[])),
    ((0,3,5,9),(0,[])),
    ((0,3,6,9),(0,[])),
    ((0,3,7,9),(0,[])),
    ((0,3,8,9),(-1,[-1,0,0,0,0,0,0,-1])),
    ((0,4,5,9),(0,[])),
    ((0,4,6,9),(0,[])),
    ((0,4,7,9),(-1,[-1,-1,-1,0,0,1])),
    ((0,4,8,9),(-1,[-1])),
    ((0,5,6,9),(-1,[-1,-2,-2,1,1,1])),
    ((0,5,7,9),(-1,[-1,-1,-1,0,0,1])),
    ((0,5,8,9),(-1,[-1,0,0,1])),
    ((0,6,7,9),(-1,[-1,0,-1,1,0,1])),
    ((0,6,8,9),(-1,[-1,1,0,1])),
    ((0,7,8,9),(-1,[-1,2,1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_200 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history200) : False := by
  rcases split_left H hh 9 choices200 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_201 a H (add_fact he hh)
  · exact case_202 a H (add_fact he hh)
  · exact case_203 a H (add_fact he hh)
  · exact case_191 a H (carry_new hh he [(1,[1,-1,1,0,0,0,0,-1,-1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,0,0,0,0,0,1,-1]),(1,[1,-1,1,0,0,-1,1,-1,-1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[1,-1,1,0,0,0,0,-1,-1])] (by decide +kernel))
  · exact case_203 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_191 a H (carry_new hh he [(1,[1,-1,0,0,0,0,0,0,-1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,0,-1,-1,0,1,1]),(1,[1,-1,0,-1,0,0,1,0,-1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,1]),(1,[1,-1,0,-1,0,0,1,0,-1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,0,-2,-1,0,1,1,0,1]),(1,[1,-1,-1,-1,0,0,1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[1,0,-2,-2,0,1,1,1,1]),(1,[1,-1,-1,-2,0,1,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_205 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history205) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,10,11,14,15] 0 ![(1,[]),(1,[]),(1,[-1,0,2,1,1,-1,0,0,1]),(1,[-1,0,2,1,1,-1,0,1,1]),(1,[-1,0,2,1,1,-1,0,1,2]),(1,[-1,0,2,1,2,-1,0,1,2]),(1,[-1,0,3,1,2,-1,0,1,2]),(1,[-1,0,4,2,2,-2,0,1,2]),(1,[-1,0,5,3,2,-2,-1,1,2]),(1,[-1,1,5,3,3,-2,-1,2,3]),(1,[-1,1,6,4,3,-2,-1,2,3])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_206 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history206) : False := by
  exact finish_shape H _ hh
    ![0,1,6,7,8,9,10,11,12,15,16] 0 ![(1,[]),(1,[]),(1,[-1,0,3,2,1,-1,-1,0,1]),(1,[-1,0,3,2,1,-1,-1,1,1]),(1,[-1,0,3,2,1,-1,-1,1,2]),(1,[-1,0,3,2,2,-1,-1,1,2]),(1,[-1,0,4,2,2,-1,-1,1,2]),(1,[-1,0,5,3,2,-2,-1,1,2]),(1,[-1,0,6,4,2,-2,-2,1,2]),(1,[-1,1,6,4,3,-2,-2,2,3]),(1,[-1,1,7,5,3,-2,-2,2,3])]
    (by decide +kernel) (by decide +kernel)

private def choices204 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(-1,[0,0,0,-1])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(-1,[0,-1])),
    ((1,2,3,6),(0,[])),
    ((1,2,4,6),(0,[])),
    ((1,2,5,6),(0,[])),
    ((1,2,3,7),(0,[])),
    ((1,2,4,7),(0,[])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(0,[])),
    ((1,2,3,8),(0,[])),
    ((1,2,4,8),(0,[])),
    ((1,2,5,8),(0,[])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((2,3,8,9),(1,[1,0,0,1,0,0,0,1])),
    ((2,4,8,9),(1,[1])),
    ((3,4,8,9),(1,[1,0,0,1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_204 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history204) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices204 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_177 a H (carry_new hh he [(1,[1,1]),(1,[1,0,1,0,-1,0,0,0,-1])] (by decide +kernel))
  · exact case_185 a H (carry_new hh he [(1,[1,1,0,1,0,0,0,0,-1]),(1,[1,0,1,1,-1,-1,0,0,-1])] (by decide +kernel))
  · exact case_177 a H (carry_new hh he [(1,[1,1,-1,0,0,0,0,0,1]),(1,[1,0,0,0,-1])] (by decide +kernel))
  · exact case_192 a H (carry_new hh he [(1,[1,0,2,2,-1,-1,-1,0,-1])] (by decide +kernel))
  · exact case_185 a H (carry_new hh he [(1,[1,1,0,1]),(1,[1,0,1,1,-1,-1])] (by decide +kernel))
  · exact case_177 a H (carry_new hh he [(1,[1,1,-1,0,1,0,0,0,1])] (by decide +kernel))
  · exact case_205 a H (add_fact he hh)
  · exact case_192 a H (carry_new hh he [(1,[1,0,1,1,-1,0,-1])] (by decide +kernel))
  · exact case_185 a H (carry_new hh he [(1,[1,1,-1,0,1,1])] (by decide +kernel))
  · exact case_177 a H (carry_new hh he [(1,[1,1,-1,-1,1,1,0,0,1]),(1,[1,0,0,-1,0,1])] (by decide +kernel))
  · exact case_206 a H (add_fact he hh)
  · exact case_205 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_192 a H (carry_new hh he [] (by decide +kernel))
  · exact case_185 a H (carry_new hh he [(1,[1,1,-1,-1,1,1,1]),(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_177 a H (carry_new hh he [(1,[1,1,-1,-1,1,0,1,0,1]),(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_208 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history208) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,10,11,15,16] 0 ![(1,[]),(1,[]),(1,[-1,0,3,2,1,-1,-1]),(1,[-1,0,3,2,1,-1,-1,1]),(1,[-1,0,3,2,1,-1,-1,1,1]),(1,[-1,0,3,2,2,-1,-1,1,1]),(1,[-1,0,4,2,2,-1,-1,1,1]),(1,[-1,0,5,3,2,-2,-1,1,1]),(1,[-1,0,6,4,2,-2,-2,1,1]),(1,[-1,1,7,4,3,-2,-2,2,2]),(1,[-1,1,8,5,3,-2,-2,2,2])]
    (by decide +kernel) (by decide +kernel)

private def choices207 : List Choice :=
  [
    ((0,2,4,5),(-1,[0,0,0,-1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(-1,[0,-1])),
    ((1,2,4,6),(0,[])),
    ((1,2,5,6),(0,[])),
    ((1,2,4,7),(0,[])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(0,[])),
    ((1,2,4,8),(0,[])),
    ((1,2,5,8),(0,[])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((2,3,8,9),(1,[1,1,0,1,0,0,0,1])),
    ((2,4,8,9),(1,[1,1,0,1])),
    ((2,5,8,9),(1,[1])),
    ((3,4,8,9),(1,[1,1,0,1,0,0,1])),
    ((3,5,8,9),(1,[1,1,0,0,0,0,1])),
    ((4,5,8,9),(1,[1,1,0,0,0,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_207 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history207) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices207 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_178 a H (carry_new hh he [(1,[1,1]),(1,[1,0,0,0,-1])] (by decide +kernel))
  · exact case_186 a H (carry_new hh he [(1,[1,1,1,1,-1]),(1,[1,0,1,1,-1,-1])] (by decide +kernel))
  · exact case_178 a H (carry_new hh he [(1,[1,1,0,0,1])] (by decide +kernel))
  · exact case_193 a H (carry_new hh he [(1,[1,0,1,1,-1,0,-1])] (by decide +kernel))
  · exact case_186 a H (carry_new hh he [(1,[1,1,0,0,0,1])] (by decide +kernel))
  · exact case_178 a H (carry_new hh he [(1,[1,1,0,-1,1,1]),(1,[1,0,0,-1,0,1])] (by decide +kernel))
  · exact case_208 a H (add_fact he hh)
  · exact case_193 a H (carry_new hh he [] (by decide +kernel))
  · exact case_186 a H (carry_new hh he [(1,[1,1,0,-1,0,1,1]),(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_178 a H (carry_new hh he [(1,[1,1,0,-1,1,0,1]),(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices173 : List Choice :=
  [
    ((0,2,5,6),(-1,[-1])),
    ((1,2,5,6),(0,[])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(0,[])),
    ((1,2,5,8),(0,[])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((2,3,8,9),(0,[])),
    ((2,4,8,9),(0,[])),
    ((2,5,8,9),(0,[])),
    ((2,6,8,9),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(0,[])),
    ((3,6,8,9),(0,[])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(0,[])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,6,8,10),(0,[])),
    ((5,6,8,10),(1,[0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_173 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history173) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices173 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_174 a H (add_fact he hh)
  · exact case_182 a H (add_fact he hh)
  · exact case_174 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_189 a H (add_fact he hh)
  · exact case_182 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_174 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_195 a H (add_fact he hh)
  · exact case_200 a H (add_fact he hh)
  · exact case_204 a H (add_fact he hh)
  · exact case_207 a H (add_fact he hh)
  · exact case_195 a H (carry_new hh he [(1,[1,0,0,0,0,0,-1,1])] (by decide +kernel))
  · exact case_200 a H (carry_new hh he [(1,[1,0,0,1,0,0,-1])] (by decide +kernel))
  · exact case_204 a H (carry_new hh he [(1,[1,1,0,0,0,0,-1])] (by decide +kernel))
  · exact case_195 a H (carry_new hh he [(1,[1,0,0,1,0,0,-1])] (by decide +kernel))
  · exact case_200 a H (carry_new hh he [(1,[1,1,0,1,0,0,-1,-1])] (by decide +kernel))
  · exact case_195 a H (carry_new hh he [(1,[1,0,-1,1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices210 : List Choice :=
  [
    ((0,1,2,7),(1,[0,2,1,-1,-1,0,1,-1])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,1,1,-1])),
    ((0,1,5,7),(-1,[-1,0,1,-1])),
    ((0,1,6,7),(-1,[-1,0,0,-1,0,1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-1,[-1,-1,0,-1,0,1,0,1])),
    ((0,2,5,7),(-3,[-1,-3,0,2,2,-1,0,3])),
    ((0,2,6,7),(-1,[0,-1,-1,1,1,0,0,1])),
    ((0,3,4,7),(-3,[-1,-3,0,-1,2,-1,3,3])),
    ((0,3,5,7),(-3,[-1,-3,0,2,2,-1,3,3])),
    ((0,3,6,7),(-1,[0,-1,-1,1,1,0,1,1])),
    ((0,4,5,7),(-3,[-1,-3,0,2,2,-1,3,6])),
    ((0,4,6,7),(-1,[0,-1,-1,1,1,0,1,2])),
    ((0,5,6,7),(-1,[0,-1,-1,2,1,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_210 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history210) : False := by
  exact split_left H hh 7 choices210 (by decide +kernel)

private def choices211 : List Choice :=
  [
    ((0,1,2,7),(1,[0,2,1,-1,-1,0,1,-1])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,1,1,-1])),
    ((0,1,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,1,6,7),(-1,[-1,0,0,-1,1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,2,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,2,6,7),(-1,[0,-1,-1,1,1,0,0,1])),
    ((0,3,4,7),(-1,[-1,0,1,-2,1,-1,1])),
    ((0,3,5,7),(-2,[-1,-2,0,1,2,-1,2,2])),
    ((0,3,6,7),(-1,[0,-1,-1,1,1,0,1,1])),
    ((0,4,5,7),(-2,[-1,-2,0,1,2,-1,2,4])),
    ((0,4,6,7),(-1,[0,-1,-1,1,1,0,1,2])),
    ((0,5,6,7),(-1,[0,-1,-1,2,1,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_211 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history211) : False := by
  exact split_left H hh 7 choices211 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_213 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history213) : False := by
  exact finish_shape H _ hh
    ![0,2,5,7,9,11,12,13,14,15,16] 5 ![(1,[]),(1,[-1,0,0,1,0,-1]),(1,[-2,0,-1,2,1,-2,0,0,1]),(1,[-3,0,-1,3,1,-3,0,1,1]),(1,[-4,0,-1,4,1,-4,0,1,2]),(1,[-5,0,-1,5,2,-5,0,1,2]),(1,[-5,0,-1,5,2,-5,0,1,2]),(1,[-5,0,-1,6,2,-6,0,1,2]),(1,[-5,0,-1,7,2,-6,-1,1,2]),(1,[-6,1,-1,7,3,-7,-1,1,2]),(1,[-6,1,-1,8,3,-7,-1,1,2])]
    (by decide +kernel) (by decide +kernel)

private def choices212 : List Choice :=
  [
    ((0,1,2,7),(1,[0,2,1,-1,-1,0,1,-1])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,1,1,-1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(-1,[-1,0,0,-1,1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,2,5,7),(-1,[-1,-1,0,0,1])),
    ((0,2,6,7),(-1,[-1,0,0,-1,1])),
    ((0,3,4,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,3,5,7),(-1,[-1,-1,0,0,1,0,1,1])),
    ((0,3,6,7),(-1,[0,-1,-1,1,1,0,1,1])),
    ((0,4,5,7),(-1,[-1,-1,0,0,1,0,1,2])),
    ((0,4,6,7),(-1,[0,-1,-1,1,1,0,1,2])),
    ((0,5,6,7),(-1,[0,-1,-1,2,1,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_212 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history212) : False := by
  rcases split_left H hh 7 choices212 (by decide +kernel) with he | doneFalse
  · exact case_213 a H (add_fact he hh)
  · exact doneFalse

private def choices215 : List Choice :=
  [
    ((0,1,2,7),(1,[0,0,2,1,-1,-1,0,1,-1])),
    ((0,1,3,7),(3,[2,-2,0,-1,3,-1,2])),
    ((0,1,4,7),(1,[0,0,0,1,1,-1])),
    ((0,1,5,7),(-1,[-1,1,0,0,0,0,0,0,-1])),
    ((0,1,6,7),(-1,[-1,1,0,1,0,0,-1,0,-1])),
    ((0,2,3,7),(1,[0,0,1])),
    ((0,2,4,7),(-1,[-1,1,-1,1,0,0,-1])),
    ((0,2,5,7),(-3,[-1,1,-3,-1,3,2,-1,0,2])),
    ((0,2,6,7),(-1,[0,0,-1,-1,1,1,0,0,1])),
    ((0,3,4,7),(-3,[-1,1,-3,-1,0,2,-1,3,2])),
    ((0,3,5,7),(-1,[-1,1,1,1,-1,0,-1,1,-2])),
    ((0,3,6,7),(-1,[0,0,-1,-1,1,1,0,1,1])),
    ((0,4,5,7),(-3,[-1,1,-3,-1,3,2,-1,3,5])),
    ((0,4,6,7),(-1,[0,0,-1,-1,1,1,0,1,2])),
    ((0,5,6,7),(-1,[0,0,-1,-1,2,1,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_215 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history215) : False := by
  exact split_left H hh 7 choices215 (by decide +kernel)

private def choices216 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,1,0,0,0,1,-1,0,-1])),
    ((0,2,6,7),(-1,[0,0,-1,-1,1,1,0,0,1])),
    ((1,2,6,7),(-1,[0,0,-1,-1,1,1])),
    ((1,2,6,8),(-1,[-1,1,-1,-1,1,1])),
    ((1,2,7,8),(-1,[0,0,-1,-1,1,0,1])),
    ((1,3,7,8),(-1,[0,0,-1,-1,1,0,1,1,1])),
    ((2,3,7,8),(-1,[-1,1,0,0,0,0,0,1,-1])),
    ((2,3,7,9),(1,[0,1,0,0,1,0,-1,-1])),
    ((2,3,7,10),(1,[1,0,0,0,1,0,0,-1])),
    ((2,3,9,10),(-1,[-1,1,0,0,0,0,-1,1,-1])),
    ((2,4,9,10),(-2,[-1,1,0,-1,0,0,-1,2,1])),
    ((2,5,9,10),(-2,[-1,1,0,-1,2,0,-1,2,1])),
    ((3,4,9,10),(-1,[-1,1,0,0,0,0,-1])),
    ((3,5,9,10),(-1,[-1,1,1,0,0,0,-1,0,-1])),
    ((4,5,9,10),(-2,[-1,0,0,0,1,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_216 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history216) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,9),(2,10),(3,7),(3,9),(3,10),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices216 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_217 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history217) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,9,11,13,14,16] 0 ![(1,[]),(1,[]),(1,[1,0,-1,-1,2,0,0,0,2]),(1,[1,0,-1,-1,2,0,0,1,2]),(1,[1,0,-1,-1,2,0,0,1,3]),(1,[1,0,-1,-1,3,0,0,1,3]),(1,[2,0,-1,-2,4,0,0,1,4]),(1,[3,0,-1,-2,5,-1,0,1,5]),(1,[4,0,-1,-2,6,-1,-1,1,6]),(1,[4,1,-1,-3,7,-1,-1,1,6]),(1,[5,1,-1,-3,8,-1,-1,1,7])]
    (by decide +kernel) (by decide +kernel)

private def choices214 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((3,4,6,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((3,4,7,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,8,10),(1,[1,0,0,1,0,0,0,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(0,[])),
    ((3,5,7,10),(0,[])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(0,[])),
    ((3,6,7,10),(0,[])),
    ((3,6,8,10),(-1,[-1])),
    ((3,6,9,10),(-1,[0,0,-1,1,0,0,0,1])),
    ((3,7,8,10),(-1,[-1])),
    ((3,7,9,10),(-1,[0,1,0,0,-1])),
    ((3,8,9,10),(-1,[0,2,1,-1,-1,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_214 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history214) : False := by
  rcases split_right H hh 3 choices214 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,0,0,0,0,0,-1]),(1,[1,0,1,0,-1,-1]),(1,[1,0,0,-1,0,0,0,0,1])] (by decide +kernel))
  · exact case_215 a H (add_fact he hh)
  · exact case_216 a H (add_fact he hh)
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,0,0,0,0,0,-1]),(1,[1,-1,1,1,-1,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_217 a H (add_fact he hh)
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,0,0,0,0,0,-1]),(1,[1,-1,1,0,-1,-1,1]),(1,[1,-1,0,-1,0,0,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices218 : List Choice :=
  [
    ((0,1,5,6),(0,[])),
    ((0,2,5,6),(-1,[0,-1,0,1,0,0,0,1])),
    ((1,2,5,6),(-1,[0,-1,0,1])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(-1,[0,-1,-1,1,1])),
    ((1,3,6,7),(-1,[0,-1,-1,1,1,0,1,1])),
    ((2,3,6,7),(0,[])),
    ((3,4,8,9),(1,[1,0,0,1,-1,0,0,-1])),
    ((3,5,8,9),(0,[])),
    ((4,5,8,9),(1,[1,0,0,0,-1])),
    ((4,5,8,10),(1,[1,0,1,0,-1])),
    ((4,5,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_218 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history218) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices218 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_184 a H (carry_new hh he [(1,[1,1,1,1,0,-1,0,-1,-1]),(1,[1,0,1,1,-1,-1,0,0,-1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,1,0,0,1,0,0,-1]),(1,[1,0,-1,-1,1,1,0,0,1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,1,1,0,0,0,0,0,-1]),(1,[1,0,1,0,-1,0,0,1,-1]),(1,[1,0,0,-1,0,1,0,1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,0,1,1,0,0,0,-1]),(1,[1,-1,1,1,-1]),(1,[1,-1,0,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_184 a H (carry_new hh he [(1,[1,1,1,0,1,-1,0,-1,-1]),(1,[1,0,1,0,0,-1,0,0,-1]),(1,[1,0,0,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices209 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[1,0,0,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_209 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history209) : False := by
  rcases split_right H hh 4 choices209 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_210 a H (add_fact he hh)
  · exact case_211 a H (add_fact he hh)
  · exact case_212 a H (add_fact he hh)
  · exact case_182 a H (carry_new hh he [(1,[1,1,0,0,-1,0,0,-1]),(1,[1,0,-1,1])] (by decide +kernel))
  · exact case_212 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_214 a H (add_fact he hh)
  · exact case_218 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_221 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history221) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,9,10,11,12,13,14] 5 ![(1,[]),(1,[0,-1,0,1,0,-1]),(1,[0,-1,-1,1,1,-1]),(1,[0,-2,-1,2,1,-2,0,1]),(1,[0,-3,-1,3,1,-3,0,1,1]),(1,[0,-4,-1,4,2,-4,0,1,1]),(1,[0,-4,-1,4,2,-4,0,1,1]),(1,[0,-4,-1,5,2,-5,0,1,1]),(1,[0,-4,-1,6,2,-5,-1,1,1]),(1,[1,-4,-1,6,2,-5,-1,1,1]),(1,[1,-4,-1,7,2,-5,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_222 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history222) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,9,10,11,12,14,15] 5 ![(1,[]),(1,[0,-1,0,1,0,-1]),(1,[0,-1,-1,1,1,-1]),(1,[0,-2,-1,2,1,-2,0,1]),(1,[0,-3,-1,3,1,-3,0,1,1]),(1,[0,-4,-1,4,2,-4,0,1,1]),(1,[0,-4,-1,4,2,-4,0,1,1]),(1,[0,-4,-1,5,2,-5,0,1,1]),(1,[0,-4,-1,6,2,-5,-1,1,1]),(1,[1,-4,-1,7,2,-6,-1,1,1]),(1,[1,-4,-1,8,2,-6,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices220 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(1,[-1,1,0,0,0,0,0,1])),
    ((0,2,3,6),(1,[0,1])),
    ((0,1,6,7),(-1,[-1])),
    ((0,2,3,7),(2,[1,2,1,0,-1,0,0,2])),
    ((1,2,3,6),(1,[0,1,0,0,0,0,0,1])),
    ((1,2,3,7),(2,[1,2,1,0,-1,0,0,2])),
    ((2,3,7,8),(-1,[-1,0,0,0,-1,1,1])),
    ((2,4,7,8),(-2,[-1,0,-1,0,-1,2,2,2])),
    ((2,5,7,8),(-2,[-1,0,-1,2,-1,2,2,2])),
    ((3,4,7,8),(-1,[-1,0,0,0,-1,1,0,1])),
    ((3,5,7,8),(-2,[-1,0,-1,2,-1,2,0,2])),
    ((4,5,7,8),(-1,[-1,1,0,0,-1,1])),
    ((5,6,8,9),(0,[])),
    ((5,7,8,9),(0,[])),
    ((6,7,8,9),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_220 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history220) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(2,3),(2,7),(2,8),(3,7),(3,8),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)] choices220 (by decide +kernel) with he | he | he | doneFalse
  · exact case_221 a H (add_fact he hh)
  · exact case_222 a H (add_fact he hh)
  · exact case_221 a H (carry_new hh he [(1,[1,0,0,1,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_224 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history224) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,8,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[0,1,-2,-1,2,1,0,1]),(1,[0,1,-2,-1,2,1,0,2]),(1,[0,1,-2,-1,2,1,0,2,1]),(1,[0,1,-2,-1,3,1,0,2,1]),(1,[0,2,-3,-2,4,2,0,3,1]),(1,[0,3,-4,-2,5,2,0,4,1]),(1,[0,4,-5,-2,6,3,-1,5,1]),(1,[1,4,-5,-3,7,3,-1,5,1]),(1,[1,5,-6,-3,8,4,-1,6,1])]
    (by decide +kernel) (by decide +kernel)

private def choices225 : List Choice :=
  [
    ((0,1,5,6),(2,[0,1,0,-1,0,1,0,1])),
    ((0,1,5,7),(1,[-1,1,-1,0,0,1,0,1])),
    ((0,1,6,7),(1,[0,1,-1,0,1])),
    ((0,1,5,8),(1,[0,3,-3,-1,3,2,-1,3])),
    ((0,1,6,8),(1,[0,2,-2,0,2,1,-1,2])),
    ((0,1,7,8),(2,[0,1,0,1,0,1,-2,1])),
    ((0,3,7,8),(-1,[0,-1,0,0,0,-1,1])),
    ((1,3,7,8),(-1,[0,0,-1,-1,1,0,1])),
    ((2,3,7,8),(1,[0,1,-1,0,0,1,-1])),
    ((2,3,7,9),(1,[1,0,0,1,1,-1,-1,-1])),
    ((2,3,8,9),(1,[1,0,1,0,0,-1,0,-1])),
    ((2,4,8,9),(1,[1,1,-1,-1,2,0,0,0,-1])),
    ((3,4,8,9),(1,[1,0,1,0,0,-1,0,0,-1])),
    ((4,5,9,10),(1,[0,1,-1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_225 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history225) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,5),(1,6),(1,7),(1,8),(2,8),(2,9),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices225 (by decide +kernel)

private def choices223 : List Choice :=
  [
    ((4,5,6,10),(1,[3,-3,0,2,2,-1,3])),
    ((4,5,7,10),(1,[2,-2,0,1,2,-1,2])),
    ((4,5,8,10),(1,[1,-1,0,0,1])),
    ((4,5,9,10),(1,[1,-1,0,0,1])),
    ((4,6,7,10),(1,[1,-1,1,0,1,-1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[1,-1,-1,2,0,0,1])),
    ((4,8,9,10),(-1,[2,-2,-1,3,1,-1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_223 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history223) : False := by
  rcases split_right H hh 4 choices223 (by decide +kernel) with he | he | doneFalse
  · exact case_224 a H (add_fact he hh)
  · exact case_225 a H (add_fact he hh)
  · exact doneFalse

private def choices226 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(-1,[1,-2,-1,1,1,0,1])),
    ((0,1,5,6),(1,[1,-1,-1,1,1,0,1,1])),
    ((0,2,3,6),(1,[0,1])),
    ((0,3,5,6),(-1,[0,-1,0,1,0,0,1])),
    ((0,1,5,7),(1,[2,-2,-1,2,1,0,2,2])),
    ((0,1,6,7),(1,[1,-1,0,1,0,0,1,1])),
    ((0,2,3,7),(1,[1,0,0,1,0,0,1,2])),
    ((0,2,6,7),(-1,[0,-1,-1,0,1])),
    ((0,3,5,7),(1,[1])),
    ((0,3,6,7),(-1,[0,-1,-1,1,1,0,1])),
    ((0,4,6,7),(-1,[-1])),
    ((1,2,3,5),(-1,[1,-2,-1,1,1])),
    ((1,2,3,6),(1,[0,1,0,0,0,0,0,1])),
    ((1,3,5,6),(-1,[0,-1,0,1])),
    ((2,3,5,6),(1,[1,-1,-1,1,1,0,0,1])),
    ((2,3,5,7),(1,[2,-2,-1,2,1,0,1,2])),
    ((2,3,6,7),(1,[1,-1,0,1,0,0,0,1])),
    ((2,4,6,7),(1,[1,-1])),
    ((3,4,6,7),(1,[1,-1,0,1,0,0,1])),
    ((3,4,6,10),(1,[3,-3,0,3,2,-1,3,2])),
    ((3,4,7,10),(1,[2,-2,0,2,2,-1,2,1])),
    ((3,5,7,10),(1,[2,-2,0,1,2,-1,2,1])),
    ((3,5,9,10),(1,[1,-1,0,0,1])),
    ((4,5,7,10),(1,[2,-2,0,1,2,-1,2,2])),
    ((4,5,9,10),(1,[1,-1,0,0,1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_226 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history226) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,6),(2,3),(2,6),(2,7),(3,5),(3,6),(3,7),(3,10),(4,6),(4,7),(4,10),(5,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices226 (by decide +kernel)

private def choices219 : List Choice :=
  [
    ((0,1,2,7),(1,[0,1,1,-1,0,1,1])),
    ((0,1,3,7),(1,[0,1,1,-1])),
    ((0,1,4,7),(1,[0,1,1,-1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[1])),
    ((0,2,4,7),(1,[1])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[-1,-1,0,1])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(-1,[-1,-1,1,1,0,1])),
    ((0,4,5,7),(0,[])),
    ((0,4,6,7),(-1,[-1,-1,1,1,0,1,1])),
    ((0,5,6,7),(-1,[-1,-1,2,1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_219 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history219) : False := by
  rcases split_left H hh 7 choices219 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_220 a H (add_fact he hh)
  · exact case_174 a H (carry_new hh he [(1,[0,1,0,-1]),(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_174 a H (carry_new hh he [(1,[0,1,0,-1]),(1,[1,-1,-1,1,1])] (by decide +kernel))
  · exact case_174 a H (carry_new hh he [(1,[0,1,0,-1]),(1,[1,-1,-1,0,1,0,1])] (by decide +kernel))
  · exact case_223 a H (add_fact he hh)
  · exact case_226 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_229 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history229) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,9,11,12,14] 0 ![(1,[]),(1,[]),(1,[1,0,-1,-1,1,0,0,0,1]),(1,[1,0,-1,-1,1,0,0,1,1]),(1,[1,0,-1,-1,1,0,0,1,2]),(1,[1,0,-1,-1,2,0,0,1,2]),(1,[2,0,-1,-2,3,0,0,1,3]),(1,[3,0,-1,-2,4,-1,0,1,4]),(1,[4,0,-1,-2,5,-1,-1,1,5]),(1,[4,1,-1,-3,6,-1,-1,1,5]),(1,[5,1,-1,-3,7,-1,-1,1,6])]
    (by decide +kernel) (by decide +kernel)

private def choices228 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((3,4,6,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((3,4,7,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,8,10),(1,[1,0,0,1,0,0,0,-1])),
    ((3,4,9,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,5,6,10),(1,[1,1,0,0,1,-1,0,-1])),
    ((3,5,7,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,8,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,9,10),(0,[])),
    ((3,6,7,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((3,6,8,10),(-1,[-1])),
    ((3,6,9,10),(-1,[0,0,-1,1,0,0,0,1])),
    ((3,7,8,10),(-1,[-1])),
    ((3,7,9,10),(-1,[0,0,0,1,-1,0,0,1])),
    ((3,8,9,10),(-1,[0,0,1,1,-1,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_228 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history228) : False := by
  rcases split_right H hh 3 choices228 (by decide +kernel) with he | doneFalse
  · exact case_229 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_231 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history231) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,9,11,14,16] 0 ![(1,[]),(1,[]),(1,[1,0,-1,-1,1,0,0,0,1]),(1,[1,0,-1,-1,1,0,0,1,1]),(1,[1,0,-1,-1,1,0,0,1,2]),(1,[1,0,-1,-1,2,0,0,1,2]),(1,[2,0,-1,-2,3,0,0,1,3]),(1,[3,0,-1,-2,4,-1,0,1,4]),(1,[4,0,-1,-2,5,-1,-1,1,5]),(1,[5,1,-1,-3,7,-2,-1,1,6]),(1,[6,1,-1,-3,8,-2,-1,1,7])]
    (by decide +kernel) (by decide +kernel)

private def choices230 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,3,1,-2,-1,0,-1])),
    ((3,4,6,10),(1,[1,0,3,1,-2,-1,0,-1])),
    ((3,4,7,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,5,6,10),(1,[1,1,0,0,1,-1,0,-1])),
    ((3,5,7,10),(1,[1,1,0,0,1,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,9,10),(0,[])),
    ((3,6,7,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((3,6,8,10),(1,[1,1,1,0,-1,0,0,-1])),
    ((3,6,9,10),(-1,[0,0,-1,1,0,0,0,1])),
    ((3,7,8,10),(-1,[-1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[0,0,1,1,-1,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_230 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history230) : False := by
  rcases split_right H hh 3 choices230 (by decide +kernel) with he | doneFalse
  · exact case_231 a H (add_fact he hh)
  · exact doneFalse

private def choices227 : List Choice :=
  [
    ((4,5,6,10),(1,[3,3,-1,-1,-1])),
    ((4,5,7,10),(1,[1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(1,[1,1,-1])),
    ((4,6,7,10),(1,[1,2,-1,0,-1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_227 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history227) : False := by
  rcases split_right H hh 4 choices227 (by decide +kernel) with he | he | doneFalse
  · exact case_228 a H (add_fact he hh)
  · exact case_230 a H (add_fact he hh)
  · exact doneFalse

private def choices232 : List Choice :=
  [
    ((0,1,5,6),(1,[1])),
    ((0,2,5,6),(1,[1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,5,6,7),(1,[1,1,-1,-1,0,1,-1])),
    ((3,4,6,8),(1,[2,2,0,-1,-1,2,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,5,6,8),(1,[2,2,-1,-1,-1,0,-1])),
    ((3,5,7,8),(1,[1,1,-1,0,-1,1,-1])),
    ((3,4,6,10),(1,[3,3,0,-1,-1,3,-1])),
    ((3,4,7,10),(1,[2,2,0,0,-1,2,-1])),
    ((3,4,8,10),(1,[1,1,0,0,0,0,-1])),
    ((3,5,6,10),(1,[3,3,-1,-1,-1,3,-1])),
    ((3,5,7,10),(1,[2,2,-1,0,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,-1,0,0,1,-1])),
    ((3,5,9,10),(1,[1,1,-1,0,0,1,-1])),
    ((4,5,6,7),(1,[1,1,-1,-1])),
    ((4,5,6,8),(1,[2,2,-1,-1,-1,2])),
    ((4,5,7,8),(1,[1,1,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_232 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history232) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(3,6),(3,7),(3,8),(3,10),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices232 (by decide +kernel)

private def choices233 : List Choice :=
  [
    ((0,2,4,5),(-1,[0,0,-1])),
    ((0,2,4,6),(1,[1,0,1,0,0,1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,4,6),(1,[1,0,1,0,0,1,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,7),(1,[2,1,0,-1,0,1,2])),
    ((2,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((2,4,6,7),(1,[1,1,0,-1])),
    ((2,5,6,7),(1,[1,1,-1,-1])),
    ((2,3,5,8),(1,[3,2,0,-1,-1,2,3])),
    ((2,3,6,8),(1,[2,2,0,-1,-1,1,2])),
    ((2,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((2,4,6,8),(1,[2,2,0,-1,-1,1,1])),
    ((2,4,7,8),(1,[1,1,0,0,-1])),
    ((2,5,6,8),(1,[1,1,-1,0,-1])),
    ((2,5,7,8),(1,[1,1,-1,0,-1])),
    ((2,3,5,10),(1,[4,3,0,-1,-1,3,4])),
    ((2,3,6,10),(1,[3,3,0,-1,-1,2,3])),
    ((2,3,7,10),(1,[2,2,0,0,-1,1,2])),
    ((2,4,6,10),(1,[3,3,0,-1,-1,2,2])),
    ((2,4,7,10),(1,[2,2,0,0,-1,1,1])),
    ((2,5,6,10),(1,[1,3,-1,-1,-1])),
    ((2,5,7,10),(1,[1,1,-1])),
    ((2,5,9,10),(1,[1,1,-1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,1])),
    ((3,5,6,7),(1,[1,1,-1,-1])),
    ((4,5,6,7),(1,[1,1,-1,-1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_233 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history233) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices233 (by decide +kernel)

private def choices172 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1,0,0,1,1])),
    ((0,1,3,6),(1,[0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_172 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history172) : False := by
  rcases split_left H hh 6 choices172 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_173 a H (add_fact he hh)
  · exact case_209 a H (add_fact he hh)
  · exact case_219 a H (add_fact he hh)
  · exact case_227 a H (add_fact he hh)
  · exact case_227 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_232 a H (add_fact he hh)
  · exact case_233 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_237 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history237) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,9,11,12,13,15,16] 1 ![(1,[]),(1,[2,-1,0,1,-1,1,-1]),(1,[2,-1,0,1,-1,1,-1]),(1,[4,-2,0,2,-2,2,-2,1]),(1,[6,-3,0,3,-3,3,-3,1,1]),(1,[8,-4,0,4,-3,4,-4,1,1]),(1,[10,-5,1,5,-4,5,-5,1,1]),(1,[11,-5,1,5,-4,5,-5,1,1]),(1,[12,-5,1,5,-4,6,-6,1,1]),(1,[14,-6,2,7,-5,6,-7,1,1]),(1,[15,-6,2,7,-5,7,-7,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices236 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,6,7),(-1,[-1,0,1,-1])),
    ((1,2,6,7),(0,[])),
    ((2,3,7,8),(-1,[-1,0,1,-1,0,0,1])),
    ((2,4,7,8),(-2,[-1,0,1,-1,-1,1,2,2])),
    ((3,4,7,8),(-1,[-1,0,1,-1,0,0,0,1])),
    ((3,4,7,9),(1,[0,1,1,0,0,-1,0,-1])),
    ((3,4,7,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,4,9,10),(-1,[-1,0,1,-1,0,-1,0,1])),
    ((3,5,9,10),(-2,[-1,0,1,1,-1,-1,0,2])),
    ((3,6,9,10),(-2,[-1,2,1,1,-1,-1,0,2])),
    ((4,5,9,10),(-1,[-1,0,1,0,0,-1])),
    ((4,6,9,10),(-2,[-1,2,1,1,-1,-1])),
    ((5,6,9,10),(-2,[-1,1,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_236 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history236) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(3,10),(4,7),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices236 (by decide +kernel) with he | doneFalse
  · exact case_237 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_239 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history239) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,8,9,11,13,14,16] 0 ![(1,[]),(1,[]),(1,[-1,1,2,0,2,-1,0,0,1]),(1,[-1,1,2,0,2,-1,0,1,1]),(1,[-1,1,2,0,2,-1,0,1,2]),(1,[-1,1,2,0,3,-1,0,1,2]),(1,[-1,1,3,0,3,-1,0,1,2]),(1,[-1,2,4,0,4,-2,0,1,2]),(1,[-1,3,5,0,5,-2,-1,1,2]),(1,[-1,3,6,1,5,-3,-1,1,2]),(1,[-1,4,7,1,6,-3,-1,1,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_240 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history240) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,8,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[-1,1,2,0,2,-1]),(1,[-1,1,2,0,2,-1,0,1]),(1,[-1,1,2,0,2,-1,0,1,1]),(1,[-1,1,2,0,3,-1,0,1,1]),(1,[-1,1,3,0,3,-1,0,1,1]),(1,[-1,2,4,0,4,-2,0,1,1]),(1,[-1,3,5,0,5,-2,-1,1,1]),(1,[-1,3,6,1,5,-3,-1,1,1]),(1,[-1,4,7,1,6,-3,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_241 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history241) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,7,9,11,12,14] 0 ![(1,[]),(1,[]),(1,[-1,1,2,0,1,-1]),(1,[-1,1,2,0,1,-1,0,1]),(1,[-1,1,2,0,1,-1,0,1,1]),(1,[-1,1,2,0,2,-1,0,1,1]),(1,[-1,1,3,0,2,-1,0,1,1]),(1,[-1,2,4,0,3,-2,0,1,1]),(1,[-1,3,5,0,4,-2,-1,1,1]),(1,[-1,3,6,1,4,-3,-1,1,1]),(1,[-1,4,7,1,5,-3,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_242 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history242) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,6,8,10,11,13] 0 ![(1,[]),(1,[]),(1,[-1,1,1,0,1,-1]),(1,[-1,1,1,0,1,-1,0,1]),(1,[-1,1,1,0,1,-1,0,1,1]),(1,[-1,1,1,0,2,-1,0,1,1]),(1,[-1,1,2,0,2,-1,0,1,1]),(1,[-1,2,3,0,3,-2,0,1,1]),(1,[-1,3,4,0,4,-2,-1,1,1]),(1,[-1,3,5,1,4,-3,-1,1,1]),(1,[-1,4,6,1,5,-3,-1,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices238 : List Choice :=
  [
    ((0,1,2,7),(1,[1,2,0,2,-1,0,1,1])),
    ((0,1,3,7),(1,[-1,0,0,0,1,0,0,1])),
    ((0,1,4,7),(1,[1,2,0,2,-1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(1,[1,1,0,0,-1])),
    ((0,2,3,7),(0,[])),
    ((0,2,4,7),(0,[])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(0,[])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(-1,[-1,-1,0,-1,1,0,1])),
    ((0,4,5,7),(-1,[-1,-2,0,-1,1,0,1,1])),
    ((0,4,6,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,5,6,7),(-1,[-1,-1,0,0,1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_238 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history238) : False := by
  rcases split_left H hh 7 choices238 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_239 a H (add_fact he hh)
  · exact case_240 a H (add_fact he hh)
  · exact case_241 a H (add_fact he hh)
  · exact case_242 a H (add_fact he hh)
  · exact case_241 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_242 a H (carry_new hh he [(1,[1,0,-1,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices235 : List Choice :=
  [
    ((4,5,6,10),(1,[1,1,-1,1,-1])),
    ((4,5,7,10),(1,[1,1,-1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[1,0,1,-1])),
    ((4,8,9,10),(-1,[1,0,1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_235 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history235) : False := by
  rcases split_right H hh 4 choices235 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_195 a H (carry_new hh he [(1,[0,1,1,0,-1,0,-1]),(1,[1,-1,0,1])] (by decide +kernel))
  · exact case_236 a H (add_fact he hh)
  · exact case_195 a H (carry_new hh he [(1,[0,1,1,0,-1,0,-1]),(1,[1,-1,-1,1,1])] (by decide +kernel))
  · exact case_238 a H (add_fact he hh)
  · exact doneFalse

private def choices244 : List Choice :=
  [
    ((0,1,2,7),(3,[1,0,-1,4,-1,1,3,3])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,0,1])),
    ((0,1,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,1,6,7),(-1,[-1,0,0,-1,0,1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-2,[-1,-1,1,-2,0,0,0,1])),
    ((0,2,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,2,6,7),(-2,[-1,1,1,-2,0,0,0,-1])),
    ((0,3,4,7),(-1,[-1,0,1,-2,1,-1,1])),
    ((0,3,5,7),(-3,[-1,-3,0,2,2,-1,3,3])),
    ((0,3,6,7),(-3,[-1,1,1,-2,1,-1,3,-1])),
    ((0,4,5,7),(-3,[-1,-3,0,2,2,-1,3,6])),
    ((0,4,6,7),(-3,[-1,1,1,-2,1,-1,3,2])),
    ((0,5,6,7),(-3,[-1,1,1,1,1,-1,3,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_244 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history244) : False := by
  exact split_left H hh 7 choices244 (by decide +kernel)

private def choices245 : List Choice :=
  [
    ((0,1,2,7),(2,[1,0,-2,3,0,1,2,2])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,0,1])),
    ((0,1,5,7),(-1,[-1,0,1,-1])),
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((0,2,5,7),(-1,[-1,0,1,-1])),
    ((0,2,6,7),(-2,[-1,1,1,-2,1,-1,0,-1])),
    ((0,3,4,7),(-1,[-1,0,1,-2,0,0,1])),
    ((0,3,5,7),(-2,[-1,-1,1,0,1,-1,2,1])),
    ((0,3,6,7),(-1,[-1,1,1,-2,0,0,1,-1])),
    ((0,4,5,7),(-2,[-1,-1,1,0,1,-1,2,3])),
    ((0,4,6,7),(-2,[-1,1,1,-2,1,-1,2,1])),
    ((0,5,6,7),(-2,[-1,1,1,0,1,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_245 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history245) : False := by
  exact split_left H hh 7 choices245 (by decide +kernel)

private def choices246 : List Choice :=
  [
    ((0,1,5,6),(-1,[-1,0,1,-1])),
    ((0,2,5,6),(-1,[0,-1,0,1,0,0,0,1])),
    ((0,1,5,8),(1,[1,0,-1,1])),
    ((0,1,6,8),(0,[])),
    ((0,1,7,8),(-1,[-1,0,0,-1,0,1])),
    ((0,2,5,8),(-1,[-2,-1,0,-1,1,1,0,1])),
    ((0,2,6,8),(-1,[-2,-1,2,-1,-1,1,0,1])),
    ((0,2,7,8),(-1,[-1,0,0,-1,0,1])),
    ((0,3,6,8),(-1,[-2,0,0,-2,1,1,1])),
    ((0,3,7,8),(-1,[-1,1,1,-2,-1,1,1,-1])),
    ((0,4,6,8),(-1,[-2,1,1,-3,0,1,1])),
    ((0,4,7,8),(-1,[-1,1,1,-2,-1,1])),
    ((0,5,6,8),(-1,[-2,2,2,-3,-1,1,1,-1])),
    ((0,5,7,8),(-1,[-1,1,1,-1,-1,1,1])),
    ((0,6,7,8),(-1,[-1,2,1,-2,-1,1,0,-1])),
    ((1,2,5,6),(-1,[0,-1,0,1])),
    ((1,2,5,7),(-1,[-1,-1,1,0,0,0,0,1])),
    ((1,2,6,7),(-1,[-1,-1,1,0,0,0,0,1])),
    ((1,3,6,7),(-1,[-1,0,1,-1,0,0,1])),
    ((1,4,6,7),(-1,[-1,1,1,-2,0,0,1])),
    ((1,5,6,7),(-1,[-1,1,1,-1])),
    ((2,3,6,7),(-1,[-1,0,1,-1,0,0,1])),
    ((2,4,6,7),(-1,[-1,1,1,-2,0,0,1])),
    ((2,5,6,7),(-1,[-1,0,1,0,0,0,1,1])),
    ((3,4,6,7),(-1,[-1,0,1,-1,0,0,0,1])),
    ((3,5,6,7),(-1,[-1,0,1])),
    ((4,5,6,7),(-1,[-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_246 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history246) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices246 (by decide +kernel) with he | doneFalse
  · exact case_213 a H (carry_new hh he [(1,[0,1,0,-1,1]),(1,[1,-1,0,1,-1,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_248 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history248) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,7,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[1,0,-1,0,1,0,0,1,2]),(1,[1,0,-1,0,1,0,0,2,2]),(1,[1,0,-1,0,1,0,0,2,3]),(1,[1,0,-1,0,2,0,0,2,3]),(1,[2,0,-1,0,2,0,0,3,4]),(1,[2,1,-1,0,3,-1,0,3,4]),(1,[2,2,-1,0,4,-1,-1,3,4]),(1,[3,2,-1,1,4,-2,-1,4,5]),(1,[3,3,-1,1,5,-2,-1,4,5])]
    (by decide +kernel) (by decide +kernel)

private def choices247 : List Choice :=
  [
    ((0,1,5,6),(0,[])),
    ((0,4,5,6),(-1,[0,-1,0,1,0,0,1,2])),
    ((1,4,5,6),(-1,[0,-1,0,1,0,0,1,2])),
    ((1,2,6,7),(-1,[-1,-1,0,0,1,0,0,1])),
    ((1,4,5,7),(-1,[-1,-1,0,0,1,0,1])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(-1,[-1,-1,0,0,0,1,0,1])),
    ((1,4,5,8),(-1,[-2,-1,0,-1,1,1,0,2])),
    ((2,4,5,6),(0,[])),
    ((2,4,5,7),(0,[])),
    ((2,4,5,8),(1,[2,0,0,2,-1,-1,-1,-1])),
    ((3,4,5,8),(1,[1,0,0,1,0,-1,0,-1])),
    ((3,4,5,9),(1,[1,0,-1,1,0,0,0,-1])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(0,[])),
    ((4,5,8,9),(0,[])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_247 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history247) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(3,8),(3,9),(4,5),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices247 (by decide +kernel) with he | he | he | he | he | he | he | he | doneFalse
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[-1,1,0,0,1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[-1,2,1,0,1,-1,-1,0,-1]),(1,[1,-1,-1,0,0,1,1,0,1])] (by decide +kernel))
  · exact case_248 a H (add_fact he hh)
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[1,-1,0,0,-1,1,0,1,1]),(1,[-1,2,0,0,2,-1,0,-1,-1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[1,0,0,-1,0,1,0,0,1]),(1,[-1,1,0,1,1,-1,0,0,-1])] (by decide +kernel))
  · exact case_248 a H (carry_new hh he [(1,[1,0,0,-1,1,1,0,-1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[1,0,0,-1,1,1]),(1,[-1,1,0,1,0,-1])] (by decide +kernel))
  · exact case_183 a H (carry_new hh he [(1,[0,1,1,1,0,-1,0,0,-1]),(1,[0,1,1,0,0,-1,0,0,-1]),(1,[-1,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices249 : List Choice :=
  [
    ((0,1,2,7),(2,[1,2,-1,1,-1,1,2])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,0,0,1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((0,2,5,7),(-2,[-1,-2,1,1,1,-1,0,2])),
    ((0,2,6,7),(-1,[-1,0,1,-1])),
    ((0,3,4,7),(-2,[-1,-2,1,-1,1,-1,2,2])),
    ((0,3,5,7),(-2,[-1,-2,1,1,1,-1,2,2])),
    ((0,3,6,7),(-2,[-1,0,1,-1,1,-1,2])),
    ((0,4,5,7),(-2,[-1,-2,1,1,1,-1,2,4])),
    ((0,4,6,7),(-2,[-1,0,1,-1,1,-1,2,2])),
    ((0,5,6,7),(-2,[-1,0,1,1,1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_249 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history249) : False := by
  rcases split_left H hh 7 choices249 (by decide +kernel) with he | doneFalse
  · exact case_213 a H (carry_new hh he [(1,[1,0,0,1,-1]),(1,[-1,1,0,-1,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices250 : List Choice :=
  [
    ((0,1,5,6),(0,[])),
    ((0,2,5,6),(-1,[0,-1,0,1,0,0,0,1])),
    ((0,1,5,7),(1,[1,0,0,1,-1])),
    ((0,1,6,7),(1,[1,0,0,1,-1])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[-1,-1,0,0,1])),
    ((0,3,6,7),(-1,[-1,-1,0,0,1,0,1,1])),
    ((1,2,5,6),(-1,[0,-1,0,1])),
    ((2,3,6,7),(1,[1,0,0,1,-1,0,-1])),
    ((2,3,6,8),(1,[1,0,0,1,0,-1,-1])),
    ((2,3,7,8),(1,[1,0,0,1,0,-1,-1])),
    ((3,4,9,10),(1,[1,0,0,1,0,0,0,-1])),
    ((3,5,9,10),(0,[])),
    ((4,5,9,10),(1,[1]))]
set_option maxHeartbeats 4000000 in
private theorem case_250 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history250) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,6),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(3,9),(3,10),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices250 (by decide +kernel) with he | he | he | doneFalse
  · exact case_241 a H (carry_new hh he [(1,[1,1,1,0,0,-1,0,0,-1])] (by decide +kernel))
  · exact case_241 a H (carry_new hh he [(1,[1,-1,-1,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_241 a H (carry_new hh he [(1,[1,0,1,0,0,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices243 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_243 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history243) : False := by
  rcases split_right H hh 4 choices243 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_244 a H (add_fact he hh)
  · exact case_245 a H (add_fact he hh)
  · exact case_246 a H (add_fact he hh)
  · exact case_247 a H (add_fact he hh)
  · exact case_249 a H (add_fact he hh)
  · exact case_247 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_250 a H (add_fact he hh)
  · exact doneFalse

private def choices252 : List Choice :=
  [
    ((0,1,2,7),(3,[1,0,-1,4,-1,1,3,3])),
    ((0,1,3,7),(3,[1,0,-1,0,-1,1,0,3])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,1,6,7),(-1,[-1,0,0,-1,0,1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(1,[0,1])),
    ((0,2,5,7),(-1,[-1,-1,0,0,0,1])),
    ((0,2,6,7),(-3,[-1,-3,1,0,1,-1])),
    ((0,3,4,7),(-1,[-1,-1,0,-1,0,1,1])),
    ((0,3,5,7),(-3,[-1,-3,0,2,2,-1,3])),
    ((0,3,6,7),(-1,[-2,-1,-1,-1,0,3,1])),
    ((0,4,5,7),(-3,[-1,-3,0,2,2,-1,3,3])),
    ((0,4,6,7),(-3,[-1,1,1,-2,1,-1,3,3])),
    ((0,5,6,7),(-3,[-1,1,1,1,1,-1,3,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_252 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history252) : False := by
  exact split_left H hh 7 choices252 (by decide +kernel)

private def choices253 : List Choice :=
  [
    ((0,1,2,7),(2,[1,0,-2,3,0,1,2,2])),
    ((0,1,3,7),(2,[1,0,-2,0,0,1,0,2])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(-1,[-1,0,1,-1])),
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,3,7),(1,[0,1])),
    ((0,2,4,7),(1,[0,1])),
    ((0,2,5,7),(-1,[-1,0,1,-1])),
    ((0,2,6,7),(-1,[-1,-1,1])),
    ((0,3,4,7),(-1,[-1,0,1,-2,0,0,1])),
    ((0,3,5,7),(-2,[-1,-1,1,0,1,-1,2])),
    ((0,3,6,7),(-2,[-1,1,1,-2,1,-1,2])),
    ((0,4,5,7),(-2,[-1,-1,1,0,1,-1,2,2])),
    ((0,4,6,7),(-2,[-1,1,1,-2,1,-1,2,2])),
    ((0,5,6,7),(-2,[-1,1,1,0,1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_253 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history253) : False := by
  exact split_left H hh 7 choices253 (by decide +kernel)

private def choices254 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(1,[-1,1,1,-1,0,0,0,1])),
    ((0,1,5,6),(-1,[-1,0,1,-1])),
    ((0,2,3,6),(1,[0,1])),
    ((1,2,3,5),(1,[-1,1,1,-1])),
    ((1,2,3,6),(1,[0,1,0,0,0,0,0,1])),
    ((1,2,3,7),(1,[0,1,0,0,0,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((1,3,6,7),(-1,[-1,-1,1,0,0,0,1])),
    ((1,4,6,7),(-1,[-1,-1,1,0,0,0,0,1])),
    ((1,5,6,7),(-1,[-1,1,1,-1,0,0,1,1])),
    ((2,3,6,7),(-1,[-1,0,1,-1,0,0,1])),
    ((2,4,6,7),(-1,[-1,0,1,-1,0,0,0,1])),
    ((2,5,6,7),(-1,[-1,0,1,0,0,0,1,1])),
    ((2,3,6,8),(0,[])),
    ((2,3,7,8),(-1,[-1,0,0,-1,0,1,1])),
    ((2,4,6,8),(-1,[-2,0,0,-2,1,1,1,1])),
    ((2,4,7,8),(-1,[-1,0,0,-1,0,1,0,1])),
    ((2,5,6,8),(-1,[-2,0,0,-1,1,1,0,1])),
    ((2,5,7,8),(-1,[-1,0,0,0,0,1,1,1])),
    ((2,6,7,8),(-1,[-1,0,1,0,-1,1,1,1])),
    ((3,4,6,7),(-1,[-1,0,1,-1,0,0,0,1])),
    ((3,5,6,7),(-1,[-1,0,1])),
    ((4,5,6,7),(-1,[-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_254 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history254) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(2,3),(2,6),(2,7),(2,8),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices254 (by decide +kernel) with he | he | doneFalse
  · exact case_221 a H (carry_new hh he [(1,[0,0,0,1,0,-1]),(1,[0,1,0,-1,1]),(1,[1,0,-1,0,1,1])] (by decide +kernel))
  · exact case_221 a H (carry_new hh he [(1,[0,0,0,1,0,-1]),(1,[0,1,0,-1,1]),(1,[1,-1,0,1,-1,0,1,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_256 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history256) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-1,0,0,0,2,0,0,1,2]),(1,[-2,0,1,0,2,0,0,1,3]),(1,[-2,1,1,0,3,-1,0,1,3]),(1,[-2,2,1,0,4,-1,-1,1,3]),(1,[-3,2,2,1,4,-2,-1,1,4]),(1,[-3,3,2,1,5,-2,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices255 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((1,2,3,5),(0,[])),
    ((1,2,3,6),(1,[0,1,0,0,0,0,0,1])),
    ((1,2,3,7),(1,[1,1,0,1,-1,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((1,2,3,8),(1,[2,1,0,2,-1,-1,0,1])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(0,[])),
    ((4,5,8,9),(0,[])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_255 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history255) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices255 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_175 a H (carry_new hh he [(1,[-1,0,1,1,0,-1,0,0,1]),(1,[0,0,1,0,-1]),(1,[-1,0,1,0,0,0,0,0,1]),(1,[1,1,-1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,0,1,0,-1]),(1,[0,0,1,0,-1]),(1,[-1,1,0,0,1])] (by decide +kernel))
  · exact case_256 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[-1,1,1,1,0,-2]),(1,[0,0,1,0,-1]),(1,[-1,1,1,0,0,-1]),(1,[1,0,-1,0,1,1])] (by decide +kernel))
  · exact case_256 a H (carry_new hh he [(1,[1,-2,0,0,-1,1,1,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[-1,1,1,1,0,-1,-1]),(1,[0,0,1,0,-1]),(1,[-1,1,1,0,0,0,-1]),(1,[1,0,-1,0,1,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,0,1]),(1,[0,0,1,0,-1]),(1,[1,0,0,-1,0,1,0,0,1]),(1,[-1,1,0,1,1,-1,0,0,-1])] (by decide +kernel))
  · exact case_256 a H (carry_new hh he [(1,[-1,0,1,1,-1,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,0,0,1]),(1,[0,0,1,0,-1]),(1,[1,0,0,-1,1,1]),(1,[-1,1,0,1,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[-1,1,0,1,1,-1]),(1,[0,0,1,0,-1]),(1,[-1,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices257 : List Choice :=
  [
    ((0,1,2,7),(2,[1,0,-1,3,-1,1,2,2])),
    ((0,1,3,7),(1,[-1,0,0,0,2,-1,0,1])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,3,7),(2,[1,2,-1,1,-1,1,0,2])),
    ((0,2,4,7),(1,[0,1])),
    ((0,2,5,7),(-1,[-1,-1,1])),
    ((0,2,6,7),(-1,[-1,0,1,-1])),
    ((0,3,4,7),(-1,[-1,-1,1,-1,0,0,1])),
    ((0,3,5,7),(-2,[-1,-2,1,1,1,-1,2])),
    ((0,3,6,7),(-2,[-1,0,1,-1,1,-1,2])),
    ((0,4,5,7),(-2,[-1,-2,1,1,1,-1,2,2])),
    ((0,4,6,7),(-2,[-1,0,1,-1,1,-1,2,2])),
    ((0,5,6,7),(-2,[-1,0,1,1,1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_257 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history257) : False := by
  rcases split_left H hh 7 choices257 (by decide +kernel) with he | doneFalse
  · exact case_221 a H (carry_new hh he [(1,[0,0,0,1,0,-1]),(1,[-1,1,0,-1,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices259 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,0,-1])),
    ((0,2,3,5),(1,[-1,1,1])),
    ((0,1,5,6),(-1,[-1,1,0,0,0,0,0,0,-1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,3,5,6),(-1,[0,0,-1,0,1,0,0,1])),
    ((0,1,5,7),(1,[1,0,0,-1,1])),
    ((0,1,6,7),(1,[0,1,1,0,0,-1])),
    ((0,2,3,7),(2,[1,1,2,-1,2,-1,0,0,3])),
    ((0,3,5,7),(-1,[-1,0,0,1,-1,0,0,1,-1])),
    ((0,1,5,9),(1,[2,0,0,-1,2,0,-1,0,2])),
    ((0,1,6,9),(2,[3,1,0,-1,4,-1,-2,0,3])),
    ((0,1,7,9),(1,[1,0,0,0,1,0,-1])),
    ((0,1,8,9),(-1,[-1,1,0,0,0,0,0,0,-1])),
    ((0,2,3,9),(1,[0,-1,1,1,-1,1,-1,0,1])),
    ((0,2,7,9),(1,[0,1,1,0,0,0,-1])),
    ((0,2,8,9),(-1,[0,0,-1,-1,0,1])),
    ((0,3,5,9),(1,[1,0,1,0,0,0,-1,-1,1])),
    ((0,3,8,9),(-1,[0,0,-1,-1,1,1,0,1])),
    ((0,4,8,9),(-1,[-1,-1,-1,0,-1,0,0,1])),
    ((1,2,3,5),(1,[-1,0,1,1,-1])),
    ((1,2,3,6),(1,[0,0,1,0,0,0,0,0,1])),
    ((1,3,5,6),(-1,[0,0,-1,0,1])),
    ((1,2,3,7),(2,[1,1,2,-1,2,-1,0,0,3])),
    ((1,3,5,7),(1,[0,1,1,0,0,-1,0,-1])),
    ((1,2,3,8),(1,[1,1,1,-1,2,0,-1,0,2])),
    ((1,2,7,8),(1,[0,1,1,0,0,0,-1])),
    ((1,3,5,8),(1,[1,1,1,-1,1,0,-1,-1,1])),
    ((2,3,5,7),(1,[1,0,0,-1,1,0,0,-1])),
    ((2,3,5,8),(2,[3,1,0,-3,4,1,-2,-2,3])),
    ((2,3,5,9),(1,[2,0,0,-1,2,0,-1,-1,2])),
    ((2,3,8,9),(-1,[-1,1,0,0,0,0,0,1,-1])),
    ((2,4,8,9),(-1,[-1,0,0,0,-1,0,0,1])),
    ((3,4,8,9),(-1,[-1,1])),
    ((3,4,8,10),(1,[1])),
    ((3,4,9,10),(1,[0,1,1,0,0,0,0,0,-1])),
    ((3,5,9,10),(-1,[-1])),
    ((4,5,9,10),(1,[0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_259 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history259) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,5),(1,6),(1,7),(1,8),(2,3),(2,7),(2,8),(2,9),(3,5),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10)] choices259 (by decide +kernel)

private def choices258 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,6,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,7,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,8,10),(1,[1,0,1,1,-1,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,6,10),(1,[2,0,1,1,-2,0,0,-1])),
    ((3,5,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(0,[])),
    ((3,6,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,6,8,10),(0,[])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1,1,0,0,0,1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_258 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history258) : False := by
  rcases split_right H hh 3 choices258 (by decide +kernel) with he | he | he | doneFalse
  · exact case_259 a H (add_fact he hh)
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,0,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,0,-1]),(1,[1,-1,0,-1,0,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices251 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_251 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history251) : False := by
  rcases split_right H hh 4 choices251 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_252 a H (add_fact he hh)
  · exact case_253 a H (add_fact he hh)
  · exact case_254 a H (add_fact he hh)
  · exact case_255 a H (add_fact he hh)
  · exact case_257 a H (add_fact he hh)
  · exact case_255 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_258 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_262 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history262) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,8,9,11,12] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,0,0,0,0,1]),(1,[-1,0,0,0,0,0,0,1,1]),(1,[-1,0,0,0,0,0,0,1,2]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-2,0,1,0,1,0,0,1,3]),(1,[-2,1,1,0,2,-1,0,1,3]),(1,[-2,2,1,0,3,-1,-1,1,3]),(1,[-3,2,2,1,3,-2,-1,1,4]),(1,[-3,3,2,1,4,-2,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_263 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history263) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,6,9,10,11,14,15] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,1,0,0,0,1]),(1,[-1,0,0,0,1,0,0,1,1]),(1,[-1,0,0,0,1,0,0,1,2]),(1,[-1,0,0,0,2,0,0,1,2]),(1,[-2,0,1,0,3,0,0,1,3]),(1,[-2,1,1,0,4,-1,0,1,3]),(1,[-2,2,1,0,5,-1,-1,1,3]),(1,[-3,2,2,1,6,-2,-1,1,4]),(1,[-3,3,2,1,7,-2,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices261 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(0,[])),
    ((1,2,4,5),(0,[])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,4,6),(1,[0,1,0,1])),
    ((1,2,5,6),(1,[0,1])),
    ((1,2,3,7),(1,[1,1,0,2,-1,0,0,1])),
    ((1,2,4,7),(1,[1,1,0,2,-1])),
    ((1,2,5,7),(1,[1,1,0,1,-1])),
    ((1,2,6,7),(0,[])),
    ((2,3,8,9),(1,[0,1,1,0,-1,0,-1])),
    ((2,4,8,9),(0,[])),
    ((3,4,8,9),(1,[0,1,1,0,-1,0,0,-1])),
    ((5,6,9,10),(-1,[-1,1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_261 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history261) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices261 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_262 a H (add_fact he hh)
  · exact case_263 a H (add_fact he hh)
  · exact case_262 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[1,-1,0,0,-1,1,0,0,1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[-1,0,1,1,0,-1,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices264 : List Choice :=
  [
    ((0,1,2,7),(2,[1,0,-1,3,-1,1,2,2])),
    ((0,1,3,7),(1,[-1,0,0,0,2,-1,0,1])),
    ((0,1,4,7),(1,[0,0,0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(-1,[-1,0,1,-1])),
    ((0,2,3,7),(2,[1,2,-1,3,-1,1,0,2])),
    ((0,2,4,7),(2,[1,2,-1,0,-1,1])),
    ((0,2,5,7),(1,[0,1])),
    ((0,2,6,7),(-1,[-1,0,1,-1])),
    ((0,3,4,7),(1,[0,1,0,1,0,0,-1])),
    ((0,3,5,7),(-1,[-1,-1,1,-1,0,0,1])),
    ((0,3,6,7),(-1,[-1,-1,1,-1,0,0,1])),
    ((0,4,5,7),(-2,[-1,-2,1,-1,1,-1,2,2])),
    ((0,4,6,7),(-2,[-1,0,1,-1,1,-1,2,2])),
    ((0,5,6,7),(-2,[-1,0,1,1,1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_264 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history264) : False := by
  exact split_left H hh 7 choices264 (by decide +kernel)

private def choices265 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,1,1,0,-1,0,-1])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,0,0,1,0,0,0,-1])),
    ((3,5,6,10),(1,[2,0,1,1,-2,0,0,-1])),
    ((3,5,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,6,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,6,8,10),(1,[1,1,1,0,-1,0,0,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1,1,0,0,0,1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_265 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history265) : False := by
  exact split_right H hh 3 choices265 (by decide +kernel)

private def choices260 : List Choice :=
  [
    ((4,5,6,10),(1,[1,1,-1,1,-1])),
    ((4,5,7,10),(1,[1,1,-1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_260 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history260) : False := by
  rcases split_right H hh 4 choices260 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_261 a H (add_fact he hh)
  · exact case_264 a H (add_fact he hh)
  · exact case_261 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_265 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_268 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history268) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,8,9,10,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,1]),(1,[0,-1,0,0,1,0,0,1]),(1,[0,-1,0,0,1,0,0,1,1]),(1,[0,-1,0,0,2,0,0,1,1]),(1,[0,-2,1,0,3,0,0,2,1]),(1,[1,-2,1,0,3,0,0,2,2]),(1,[2,-2,1,0,3,1,-1,2,3]),(1,[2,-3,2,1,4,0,-1,3,3]),(1,[3,-3,2,1,4,1,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

private def choices267 : List Choice :=
  [
    ((0,1,5,6),(1,[-1,1,0,1,0,0,1])),
    ((0,2,5,6),(1,[0,1])),
    ((1,2,5,6),(1,[0,1,0,0,0,0,1])),
    ((3,4,6,7),(0,[])),
    ((3,4,6,9),(1,[-1,1,1,1,0,-1,1,-1])),
    ((3,4,7,9),(1,[-1,1,1,1,0,-1,1,-1])),
    ((3,4,8,9),(1,[-1,1,1,1,-1,0,1,-1])),
    ((3,5,7,9),(1,[-1,1,1,0,0,-1,0,-1])),
    ((3,5,8,9),(1,[-1,1,1,0,-1,0,0,-1])),
    ((4,5,7,8),(0,[])),
    ((4,5,7,9),(1,[-1,1,1,0,0,-1,1])),
    ((4,5,8,9),(1,[-1,1,1,0,-1,0,1])),
    ((4,5,7,10),(1,[-1,1,1,0,1,-1,1])),
    ((4,5,8,10),(1,[-1,1,1,0,0,0,1])),
    ((4,5,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_267 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history267) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(3,6),(3,7),(3,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices267 (by decide +kernel) with he | he | he | doneFalse
  · exact case_268 a H (add_fact he hh)
  · exact case_268 a H (carry_new hh he [(1,[1,0,0,0,1,-1,1,0,-1])] (by decide +kernel))
  · exact case_268 a H (carry_new hh he [(1,[1,0,0,0,1,-1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices269 : List Choice :=
  [
    ((0,2,4,5),(-1,[0,0,0,-1])),
    ((0,1,5,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1,0,1,0,0,1])),
    ((0,2,5,6),(1,[0,1])),
    ((0,1,5,7),(1,[1,0,0,1])),
    ((0,2,4,7),(1,[1,1,0,2,0,0,1])),
    ((0,2,5,7),(1,[1,1,0,1,0,0,1])),
    ((1,2,4,5),(0,[])),
    ((1,2,4,7),(1,[1,1,0,2,0,0,1])),
    ((1,2,5,7),(1,[1,1,0,1,0,0,1])),
    ((1,2,4,8),(1,[2,1,0,3,1,-1,1])),
    ((1,2,5,8),(1,[2,1,0,2,1,-1,1])),
    ((1,2,7,8),(0,[])),
    ((3,4,8,9),(1,[0,1,1,0,-1,0,0,-1])),
    ((3,5,8,9),(1,[0,1,1,-1,-1,0,1,-1])),
    ((4,5,8,9),(1,[0,1,1,-1,-1])),
    ((5,6,9,10),(-1,[-1,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_269 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history269) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,7),(1,8),(2,4),(2,5),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices269 (by decide +kernel) with he | he | doneFalse
  · exact case_268 a H (carry_new hh he [(1,[0,1,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_268 a H (carry_new hh he [(1,[0,1,0,0,1,0,0,0,-1]),(1,[1,-1,0,0,0,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices270 : List Choice :=
  [
    ((4,5,6,10),(1,[3,4,1,-1,-2,-1,4])),
    ((4,5,7,10),(1,[2,3,1,-1,-1,-1,3])),
    ((4,5,8,10),(1,[1,2,1,-1,-1,0,2])),
    ((4,5,9,10),(1,[1,1,0,-1])),
    ((4,6,7,10),(1,[2,2,1,-1,-1,-1,2])),
    ((4,6,8,10),(1,[1,1,1,-1,-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[1,0,0,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_270 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history270) : False := by
  exact split_right H hh 4 choices270 (by decide +kernel)

private def choices266 : List Choice :=
  [
    ((1,2,4,5),(0,[])),
    ((1,2,4,6),(1,[1,0,1,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,3,5,6),(1,[1])),
    ((2,3,5,6),(1,[1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,5,6,9),(1,[1,1,-1,0,-1,1,-1])),
    ((3,5,7,9),(1,[1,1,-1,0,-1,1,-1])),
    ((3,5,8,9),(1,[1,1,-1,-1,0,1,-1])),
    ((4,5,6,7),(0,[])),
    ((4,5,6,9),(1,[1,1,-1,0,-1])),
    ((4,5,7,9),(1,[1,1,-1,0,-1])),
    ((4,5,8,9),(1,[1,1,-1,-1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_266 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history266) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,5),(3,6),(3,9),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices266 (by decide +kernel) with he | he | he | doneFalse
  · exact case_267 a H (add_fact he hh)
  · exact case_269 a H (add_fact he hh)
  · exact case_270 a H (add_fact he hh)
  · exact doneFalse

private def choices273 : List Choice :=
  [
    ((4,5,6,10),(1,[3,-4,4,1,3,-2,-1,4,4])),
    ((4,5,7,10),(1,[2,-3,3,1,2,-1,-1,3,3])),
    ((4,5,8,10),(1,[1,-2,2,1,1,-1,0,2,2])),
    ((4,5,9,10),(1,[1,-1,1,0,0,0,0,1,1])),
    ((4,6,7,10),(1,[2,-2,2,1,1,-1,-1,2,2])),
    ((4,6,8,10),(1,[1,-1,1,1,0,-1,0,1,1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,-1,1,0,2,-1,0,1,1])),
    ((4,8,9,10),(-1,[1,-2,2,0,3,-1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_273 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history273) : False := by
  exact split_right H hh 4 choices273 (by decide +kernel)

private def choices272 : List Choice :=
  [
    ((0,1,5,6),(1,[-1,1,0,1,0,0,1,1])),
    ((0,2,5,6),(1,[0,1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[0,1])),
    ((1,2,5,6),(1,[0,1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[0,1,0,0,0,0,0,1])),
    ((2,3,5,6),(1,[-1,1,0,1,0,0,0,1])),
    ((2,3,5,9),(1,[-2,2,1,2,0,-1,1,2])),
    ((2,3,6,9),(1,[-1,1,1,1,0,-1,0,1])),
    ((2,4,6,9),(1,[-1,1,1,1,0,-1])),
    ((2,5,6,9),(1,[-1,1,1,0,0,-1])),
    ((2,5,7,9),(1,[-1,1,1,0,0,-1])),
    ((2,5,8,9),(1,[-1,1,1,0,-1])),
    ((3,4,6,9),(1,[-1,1,1,1,0,-1,1])),
    ((3,5,6,9),(1,[-1,1,1,0,0,-1,1])),
    ((3,5,7,9),(1,[-1,1,1,0,0,-1,1])),
    ((3,5,8,9),(1,[-1,1,1,0,-1,0,1])),
    ((4,5,6,9),(1,[-1,1,1,0,0,-1,1,1])),
    ((4,5,7,9),(1,[-1,1,1,0,0,-1,1,1])),
    ((4,5,8,9),(1,[-1,1,1,0,-1,0,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_272 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history272) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices272 (by decide +kernel) with he | doneFalse
  · exact case_273 a H (add_fact he hh)
  · exact doneFalse

private def choices271 : List Choice :=
  [
    ((0,2,4,5),(-1,[0,0,-1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,2,4,6),(1,[1,0,1,0,0,1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,4,5),(0,[])),
    ((1,2,4,6),(1,[1,0,1,0,0,1,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1,2])),
    ((2,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((2,4,6,9),(1,[1,1,0,0,-1])),
    ((2,5,6,9),(1,[1,1,-1,0,-1])),
    ((2,5,7,9),(1,[1,1,-1,0,-1])),
    ((2,5,8,9),(1,[1,1,-1,-1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,1])),
    ((3,5,6,9),(1,[1,1,-1,0,-1])),
    ((3,5,7,9),(1,[1,1,-1,0,-1])),
    ((3,5,8,9),(1,[1,1,-1,-1])),
    ((4,5,6,9),(1,[1,1,-1,0,-1,1,1])),
    ((4,5,7,9),(1,[1,1,-1,0,-1,1,1])),
    ((4,5,8,9),(1,[1,1,-1,-1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_271 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history271) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices271 (by decide +kernel) with he | doneFalse
  · exact case_272 a H (add_fact he hh)
  · exact doneFalse

private def choices234 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1,0,0,1,1])),
    ((0,1,3,6),(1,[0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(0,[])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_234 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history234) : False := by
  rcases split_left H hh 6 choices234 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_235 a H (add_fact he hh)
  · exact case_243 a H (add_fact he hh)
  · exact case_251 a H (add_fact he hh)
  · exact case_260 a H (add_fact he hh)
  · exact case_260 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_266 a H (add_fact he hh)
  · exact case_271 a H (add_fact he hh)
  · exact doneFalse

private def choices141 : List Choice :=
  [
    ((5,6,7,10),(0,[])),
    ((5,6,8,10),(0,[])),
    ((5,6,9,10),(0,[])),
    ((5,7,8,10),(0,[])),
    ((5,7,9,10),(-1,[0,-1])),
    ((5,8,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_141 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history141) : False := by
  rcases split_right H hh 5 choices141 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_142 a H (add_fact he hh)
  · exact case_154 a H (add_fact he hh)
  · exact case_172 a H (add_fact he hh)
  · exact case_234 a H (add_fact he hh)
  · exact doneFalse

private def choices276 : List Choice :=
  [
    ((1,2,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((1,3,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((1,4,6,7),(-1,[-1,1,-1,0,0,1])),
    ((1,2,6,8),(-1,[-1,0,-1,0,0,0,1])),
    ((1,3,6,8),(-1,[-1,0,-1,0,0,0,1])),
    ((1,4,6,8),(-1,[-1,0,-1,0,0,1])),
    ((1,4,7,8),(-1,[-1,0,-1,1,0,1])),
    ((1,5,7,8),(-3,[-1,0,-3,-1,2,3])),
    ((1,2,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((1,3,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((1,4,6,9),(-1,[-1,0,-1,0,0,1])),
    ((1,4,7,9),(-1,[-1,0,-1,1,0,1])),
    ((1,4,8,9),(-1,[-1,0,-1,2,-1,1])),
    ((1,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((1,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((1,6,8,9),(-1,[0,-1,1,0,1,1])),
    ((4,5,7,8),(-1,[-1,0,0,1])),
    ((4,5,7,9),(-1,[-1,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,2,-1])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,1,-1])),
    ((4,5,9,10),(-1,[-1,1,0,-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_276 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history276) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,6),(3,6),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices276 (by decide +kernel)

private def choices278 : List Choice :=
  [
    ((0,1,2,7),(1,[2,1,-1,0,0,0,1,1])),
    ((0,1,3,7),(1,[0,1,-1,0,0,0,0,1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(1,[1,1,-1])),
    ((0,1,6,7),(-1,[-1,-1,0,0,1])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[1,1,-1,1,0,0,0,-1])),
    ((0,2,5,7),(-1,[-1,-2,1,-1,1,0,0,1])),
    ((0,2,6,7),(-2,[1,-1,0,-2,2,-1,0,2])),
    ((0,3,4,7),(-1,[-2,-2,1,-1,1,0,1,1])),
    ((0,3,5,7),(-2,[-1,-3,2,-2,2,-1,2,2])),
    ((0,3,6,7),(-2,[1,-1,0,-2,2,-1,2,2])),
    ((0,4,5,7),(-2,[-1,-3,2,-2,2,-1,2,4])),
    ((0,4,6,7),(-2,[1,-1,0,-2,2,-1,2,4])),
    ((0,5,6,7),(-2,[3,-1,0,-2,2,-1,2,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_278 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history278) : False := by
  exact split_left H hh 7 choices278 (by decide +kernel)

private def choices277 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,6,7),(-1,[-1,0,-1,1,0,0,1])),
    ((1,3,6,7),(-1,[-1,0,-1,1,0,0,1])),
    ((1,4,6,7),(-1,[-1,0,-1,1,0,1])),
    ((1,2,6,8),(-1,[-1,0,-1,1,0,0,1])),
    ((1,3,6,8),(-1,[-1,0,-1,1,0,0,1])),
    ((1,4,6,8),(-1,[-1,0,-1,1,0,1])),
    ((1,4,7,8),(-1,[-1,0,-1,0,0,1])),
    ((1,5,7,8),(-2,[-1,0,-2,0,1,2])),
    ((4,5,7,8),(-1,[-1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_277 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history277) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(3,6),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices277 (by decide +kernel) with he | doneFalse
  · exact case_278 a H (add_fact he hh)
  · exact doneFalse

private def choices280 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,1,-1])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(1,[1,1,-1,1,0,0,0,-1])),
    ((0,2,5,6),(-1,[-1,-2,1,-1,0,1,0,1])),
    ((0,3,4,6),(-1,[-2,-2,1,-1,0,1,1,1])),
    ((0,3,5,6),(-1,[-2,-2,1,0,0,1,1])),
    ((0,4,5,6),(-1,[-3,-2,1,1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_280 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history280) : False := by
  exact split_left H hh 6 choices280 (by decide +kernel)

private def choices282 : List Choice :=
  [
    ((0,1,2,6),(2,[5,-1,3,-2,0,1,-2,2,2])),
    ((0,1,3,6),(2,[0,-1,3,-2,0,1,-2,0,2])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,0,1,-1])),
    ((0,2,3,6),(1,[0,0,0,0,1])),
    ((0,2,4,6),(1,[1,0,1,-1,1,0,0,0,-1])),
    ((0,2,5,6),(-1,[-1,0,-2,1,-1,0,1,0,1])),
    ((0,3,4,6),(-1,[-2,0,-2,1,-1,0,1,1,1])),
    ((0,3,5,6),(-2,[-1,1,-3,2,-2,-1,2,2,2])),
    ((0,4,5,6),(-2,[-1,1,-3,2,-2,-1,2,2,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_282 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history282) : False := by
  exact split_left H hh 6 choices282 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_283 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history283) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[2,1,-1,0,-1,1,0,0,3]),(1,[2,1,-1,0,-1,1,0,1,3]),(1,[2,1,-1,0,-1,1,0,1,4]),(1,[4,2,-2,0,-1,2,0,1,6]),(1,[7,3,-2,-1,-1,4,-1,1,9]),(1,[8,3,-2,-1,-1,4,-1,1,10]),(1,[9,3,-2,-1,-1,5,-2,1,11]),(1,[10,4,-2,-1,-1,5,-2,1,12]),(1,[11,4,-2,-1,-1,6,-2,1,13])]
    (by decide +kernel) (by decide +kernel)

private def choices281 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[0,1,-1,1,0,0,0,-1])),
    ((1,2,5,7),(1,[-1,2,-1,2,0,-1,0,-2])),
    ((1,2,6,7),(-1,[0,-1,0,-1,1,0,0,1])),
    ((1,3,6,7),(-1,[0,-1,0,-1,1,0,0,1])),
    ((1,4,6,7),(-1,[0,-1,0,-1,1,0,1])),
    ((3,4,6,7),(0,[])),
    ((4,5,7,8),(-1,[0,-1,0,0,0,1])),
    ((5,6,8,9),(-1,[0,0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,1,-1,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_281 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history281) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices281 (by decide +kernel) with he | he | doneFalse
  · exact case_282 a H (add_fact he hh)
  · exact case_283 a H (add_fact he hh)
  · exact doneFalse

private def choices279 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,-1,1,0,0,0,-1])),
    ((1,2,5,7),(1,[1,-1,1,1,-1,0,-1])),
    ((1,2,6,7),(-1,[-1,0,-1,1,0,0,1])),
    ((3,5,7,8),(-1,[-1,0,0,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,0,1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_279 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history279) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,7),(3,8),(4,8),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices279 (by decide +kernel) with he | he | doneFalse
  · exact case_280 a H (add_fact he hh)
  · exact case_281 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_286 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history286) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,11,12,13,14,15] 4 ![(1,[]),(1,[-1,1,1,0,0,0,-1,0,-1]),(1,[-1,1,1,0,-1,0,-1]),(1,[-2,2,2,0,-1,0,-2,1,-1]),(1,[-3,3,3,0,-1,0,-3,1,-1]),(1,[-3,3,3,0,-1,0,-3,1,-1]),(1,[-3,4,5,-1,-1,0,-4,1,-1]),(1,[-3,4,6,-1,-1,-1,-4,1,-1]),(1,[-3,4,7,-1,-1,-1,-5,1,-1]),(1,[-3,5,7,-1,-1,-1,-5,1,-1]),(1,[-3,5,8,-1,-1,-1,-5,1,-1])]
    (by decide +kernel) (by decide +kernel)

private def choices285 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,0,-1,1,0,1,0,-1])),
    ((2,3,6,7),(0,[])),
    ((3,4,7,8),(0,[])),
    ((3,4,7,9),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,6,8,9),(-1,[-1])),
    ((4,6,8,9),(-1,[-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[1,1,-1,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_285 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history285) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices285 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_148 a H (carry_new hh he [(1,[2,1,2,-1,1,0,-1,-1,-1]),(1,[0,0,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_148 a H (carry_new hh he [(1,[2,1,0,-1,1,2,-1,1,-1]),(1,[0,0,0,0,1,0,0,0,-1]),(1,[1,0,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_148 a H (carry_new hh he [(1,[2,1,0,-1,1,0,1,-1,1]),(1,[0,0,0,0,1,0,0,0,-1]),(1,[1,0,-1,0,0,0,1,0,1])] (by decide +kernel))
  · exact case_286 a H (add_fact he hh)
  · exact case_148 a H (carry_new hh he [(1,[2,-1,2,-1,1,0,-1,-1,1]),(1,[0,0,0,0,1,0,0,0,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices284 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,-1,1,0,0,0,-1])),
    ((3,4,6,7),(0,[])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(-1,[2,-1,0,0,-1])),
    ((4,7,8,9),(-1,[3,-1,0,-1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_284 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history284) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices284 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_147 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_147 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,-1]),(1,[1,-1,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_285 a H (add_fact he hh)
  · exact case_285 a H (carry_new hh he [(1,[1,1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices275 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1,0,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_275 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history275) : False := by
  rcases split_right H hh 4 choices275 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_276 a H (add_fact he hh)
  · exact case_277 a H (add_fact he hh)
  · exact case_279 a H (add_fact he hh)
  · exact case_284 a H (add_fact he hh)
  · exact doneFalse

private def choices288 : List Choice :=
  [
    ((1,2,5,6),(-1,[-1,1,-1,1,-1,0,1])),
    ((1,2,5,7),(-1,[-1,1,-1,0,0,0,1])),
    ((1,2,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((1,3,6,7),(-1,[-1,1,-1,0,0,0,1])),
    ((1,4,6,7),(-1,[-1,1,-1,0,0,1])),
    ((1,2,5,9),(1,[1,-1,1,0,0,0,-1])),
    ((1,2,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((1,3,6,9),(-1,[-1,0,-1,0,0,0,1])),
    ((1,4,6,9),(-1,[-1,0,-1,0,0,1])),
    ((1,4,7,9),(-1,[-1,0,-1,1,0,1])),
    ((1,4,8,9),(-1,[-1,0,-1,2,-1,1])),
    ((1,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((1,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((4,5,7,8),(-1,[-1,1])),
    ((4,5,7,9),(-1,[-1,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,2,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,1,-1])),
    ((4,5,9,10),(-3,[-1,0,0,-1,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_288 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history288) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,9),(2,5),(2,6),(3,6),(4,6),(4,7),(4,8),(4,9),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices288 (by decide +kernel)

private def choices290 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(-1,[-1,-1,1])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((0,2,5,6),(-1,[-1,-1,1])),
    ((0,3,4,6),(-1,[-2,-1,1,0,0,0,1])),
    ((0,3,5,6),(-1,[0,-1,1,-1,0,0,1,1])),
    ((0,4,5,6),(-1,[0,-1,1,-1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_290 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history290) : False := by
  exact split_left H hh 6 choices290 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_292 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history292) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,9,11,12,13,14,15] 0 ![(1,[]),(1,[]),(1,[3,1,-1,0,-1,2,-1,0,1]),(1,[3,1,-1,0,-1,2,-1,1,1]),(1,[3,1,-1,0,-1,2,-1,1,2]),(1,[6,2,-2,0,-1,4,-2,1,2]),(1,[8,3,-2,-1,-1,5,-2,1,2]),(1,[9,3,-2,-1,-1,5,-2,1,2]),(1,[10,3,-2,-1,-1,6,-3,1,2]),(1,[11,4,-2,-1,-1,6,-3,1,2]),(1,[12,4,-2,-1,-1,7,-3,1,2])]
    (by decide +kernel) (by decide +kernel)

private def choices291 : List Choice :=
  [
    ((0,1,6,7),(0,[])),
    ((0,2,6,7),(-1,[1,-1,0,-1,0,1])),
    ((1,2,6,7),(-1,[1,-1,0,-1,0,1,0,1])),
    ((1,2,6,8),(-1,[0,-1,0,-1,1,0,0,1])),
    ((1,2,7,8),(-1,[0,-1,1,-1,0,0,0,1])),
    ((1,3,7,8),(-1,[0,-1,1,-1,0,0,0,1])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(-1,[0,-1,0,0,0,1])),
    ((4,5,8,9),(-1,[0,-1,0,0,0,1])),
    ((4,5,8,10),(-1,[0,-1])),
    ((4,5,9,10),(-1,[0,-1,1,0,0,-1])),
    ((4,6,9,10),(-1,[0,-1,1,0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_291 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history291) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,6),(1,7),(1,8),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices291 (by decide +kernel) with he | he | doneFalse
  · exact case_292 a H (add_fact he hh)
  · exact case_292 a H (carry_new hh he [(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices289 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(-1,[-1,1,-1,0,0,0,1])),
    ((1,2,5,8),(1,[1,-1,1,0,0,0,-1])),
    ((1,2,6,8),(-1,[-1,0,-1,1,0,0,1])),
    ((1,3,6,8),(-1,[-1,0,-1,1,0,0,1])),
    ((1,4,6,8),(-1,[-1,0,-1,1,0,1])),
    ((1,4,7,8),(-1,[-1,1,-1,0,0,1])),
    ((1,5,7,8),(-1,[-1,1,0,0,0,1,1])),
    ((4,5,7,8),(-1,[-1,1])),
    ((4,5,7,9),(-1,[-1])),
    ((4,5,8,9),(-1,[-1,0,0,0,1])),
    ((4,7,8,9),(-1,[0,-1,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_289 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history289) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,8),(2,5),(2,6),(3,6),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices289 (by decide +kernel) with he | he | doneFalse
  · exact case_290 a H (add_fact he hh)
  · exact case_291 a H (add_fact he hh)
  · exact doneFalse

private def choices294 : List Choice :=
  [
    ((0,1,2,7),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,7),(1,[1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(-1,[-1,-1,0,0,1])),
    ((0,1,6,7),(-1,[-1,0,-1,0,1])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,2,5,7),(-1,[-1,-1,0,0,1])),
    ((0,2,6,7),(-1,[0,-1,0,-1,1])),
    ((0,3,4,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,3,5,7),(-1,[-2,0,-1,2,1,0,1,-2])),
    ((0,3,6,7),(-1,[0,-1,0,-1,1,0,1,1])),
    ((0,4,5,7),(-2,[-1,-3,1,-2,2,0,2,4])),
    ((0,4,6,7),(-1,[0,-1,0,-1,1,0,1,2])),
    ((0,5,6,7),(-2,[1,-3,1,-2,2,0,2,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_294 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history294) : False := by
  exact split_left H hh 7 choices294 (by decide +kernel)

private def choices295 : List Choice :=
  [
    ((0,1,2,7),(1,[2,-1,1,0,0,0,1,1])),
    ((0,1,3,7),(1,[0,1,-1,0,0,0,0,1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(1,[1])),
    ((0,1,6,7),(-1,[-1,0,-1,0,1])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[1,0,0,1,0,0,0,-1])),
    ((0,2,5,7),(-1,[-1,-1,0,-1,1,0,0,1])),
    ((0,2,6,7),(-1,[-1,0,-1,0,1])),
    ((0,3,4,7),(-1,[-2,0,-1,-1,1,0,1,1])),
    ((0,3,5,7),(-1,[-2,0,-1,0,1,0,1])),
    ((0,3,6,7),(-1,[0,-1,0,-1,1,0,1,1])),
    ((0,4,5,7),(-1,[-1,-1,0,-1,1,0,1])),
    ((0,4,6,7),(-1,[0,-1,0,-1,1,0,1,2])),
    ((0,5,6,7),(-1,[1,-2,1,-1,1,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_295 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history295) : False := by
  exact split_left H hh 7 choices295 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_297 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history297) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[0,1,-1,1,-2,0,0,1,2]),(1,[0,1,-1,1,-2,0,0,2,2]),(1,[0,1,-1,1,-2,0,0,2,3]),(1,[0,2,-2,2,-3,0,0,3,4]),(1,[0,3,-2,2,-4,0,0,4,5]),(1,[1,3,-2,2,-4,0,0,4,5]),(1,[2,3,-2,2,-4,1,-1,4,5]),(1,[1,4,-2,3,-5,0,-1,5,6]),(1,[2,4,-2,3,-5,1,-1,5,6])]
    (by decide +kernel) (by decide +kernel)

private def choices296 : List Choice :=
  [
    ((0,1,2,7),(1,[2,-1,1,-2,0,0,3,3])),
    ((0,1,3,7),(1,[0,1,-1,0,0,0,0,1])),
    ((0,1,4,7),(1,[2,-1,1,-2,0,0,2,2])),
    ((0,1,5,7),(1,[1,0,0,-1,0,0,0,1])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[1])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[0,-1,0,-1,1])),
    ((0,3,4,7),(1,[1])),
    ((0,3,5,7),(-1,[-1,-1,0,0,1])),
    ((0,3,6,7),(-1,[-1,0,-1,0,1])),
    ((0,4,5,7),(-1,[-1,-1,0,0,1])),
    ((0,4,6,7),(-1,[0,-1,0,-1,1,0,1,2])),
    ((0,5,6,7),(-1,[1,-2,1,-2,1,0,2,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_296 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history296) : False := by
  rcases split_left H hh 7 choices296 (by decide +kernel) with he | he | doneFalse
  · exact case_297 a H (add_fact he hh)
  · exact case_297 a H (carry_new hh he [(1,[1,0,-1,1,-1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices293 : List Choice :=
  [
    ((0,1,2,6),(1,[1,-1,0,0,0,0,1])),
    ((0,1,3,6),(1,[1,-1,0,0,0,0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(-1,[-1,1,-1])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(-1,[-1,1,-1,0,0,1,1])),
    ((0,4,5,6),(-1,[-1,1,-1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_293 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history293) : False := by
  rcases split_left H hh 6 choices293 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_294 a H (add_fact he hh)
  · exact case_295 a H (add_fact he hh)
  · exact case_295 a H (carry_new hh he [(1,[1,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_296 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_300 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history300) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,9,10,11,14,15] 0 ![(1,[]),(1,[]),(1,[0,1,0,0,-1,0,0,0,1]),(1,[0,1,0,0,-1,0,0,1,1]),(1,[0,1,0,0,-1,0,0,1,2]),(1,[0,2,0,0,-1,0,0,1,2]),(1,[1,3,0,0,-2,0,0,2,4]),(1,[1,4,1,0,-2,-1,0,2,4]),(1,[1,5,2,0,-2,-1,-1,2,4]),(1,[2,5,1,1,-3,-1,-1,3,6]),(1,[2,6,2,1,-3,-1,-1,3,6])]
    (by decide +kernel) (by decide +kernel)

private def choices299 : List Choice :=
  [
    ((0,1,2,6),(1,[1,0,0,0,0,0,1,1])),
    ((0,1,3,6),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,1,-1])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(1,[1,1,-1,1,0,0,0,-1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_299 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history299) : False := by
  rcases split_left H hh 6 choices299 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_167 a H (carry_new hh he [] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(1,[1,-1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_170 a H (carry_new hh he [(1,[0,0,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_300 a H (add_fact he hh)
  · exact doneFalse

private def choices302 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,0,-1,0,0,1])),
    ((0,1,6,8),(-1,[-1,0,-1,-1,0,1,1])),
    ((0,1,7,8),(-1,[-1,0,-1,0,0,0,1])),
    ((0,3,7,8),(-1,[0,0,-1,0,-1,0,1,1,1])),
    ((1,3,7,8),(-1,[0,0,-1,0,-1,0,1,0,1])),
    ((2,3,7,8),(-1,[-1,0,-1,0,0,0,1,1])),
    ((2,3,7,9),(-1,[-1,0,0,-1,0,0,1,1])),
    ((2,3,8,9),(-1,[-1,-1,0,0,0,0,0,1])),
    ((2,4,8,9),(-3,[-1,-2,1,-1,0,0,0,3,3])),
    ((3,4,8,9),(-1,[-1,-1,0,0,0,0,0,0,1])),
    ((3,4,8,10),(-1,[-1,0,0,-1,1])),
    ((3,4,9,10),(-1,[-1,0,-1,0,0,0,0,0,1])),
    ((3,6,9,10),(-3,[2,1,-2,-1,0,0,0,0,3])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_302 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history302) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,6),(1,7),(1,8),(2,8),(2,9),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices302 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_303 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history303) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,10,11,12,13,14] 4 ![(1,[]),(1,[-1,1,1,-1]),(1,[-1,1,1,-1,-1,0,0,0,1]),(1,[-2,2,2,-2,-1,0,0,1,1]),(1,[-3,3,3,-3,-1,0,0,1,2]),(1,[-3,3,3,-3,-1,0,0,1,2]),(1,[-3,4,4,-4,-1,0,0,1,2]),(1,[-3,4,5,-4,-1,-1,0,1,2]),(1,[-3,4,6,-4,-1,-1,-1,1,2]),(1,[-3,5,6,-4,-1,-1,-1,1,2]),(1,[-3,5,7,-4,-1,-1,-1,1,2])]
    (by decide +kernel) (by decide +kernel)

private def choices304 : List Choice :=
  [
    ((0,1,2,7),(1,[4,-3,-2,3,-4,-1,0,5,5])),
    ((0,1,3,7),(1,[0,-1,0,1,0,-1,0,0,1])),
    ((0,1,4,7),(1,[4,-3,-2,3,-4,-1,0,4,4])),
    ((0,1,5,7),(1,[3,-2,-1,2,-3,-1,0,3,3])),
    ((0,1,6,7),(2,[1,-1,1,1,0,-2,0,1])),
    ((0,2,3,7),(1,[0,1,2,-1,1,-1])),
    ((0,2,4,7),(1,[3,-2,-1,2,-2,-1,0,3,2])),
    ((0,2,5,7),(1,[2,-1,0,1,-1,-1,0,2,1])),
    ((0,2,6,7),(-1,[0,0,-1,0,-1,1])),
    ((0,3,4,7),(1,[1,0,1,0,0,-1])),
    ((0,3,5,7),(1,[1])),
    ((0,3,6,7),(-1,[-1,0,0,-1,0,1])),
    ((0,4,5,7),(1,[2,-1,0,1,-1,-1])),
    ((0,4,6,7),(-1,[0,0,-1,0,-1,1,0,1,2])),
    ((0,5,6,7),(-1,[1,-1,-2,1,-2,1,0,2,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_304 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history304) : False := by
  exact split_left H hh 7 choices304 (by decide +kernel)

private def choices305 : List Choice :=
  [
    ((0,1,2,7),(1,[4,-3,-2,3,-4,-1,0,5,9])),
    ((0,1,3,7),(1,[0,-1,0,1,0,-1,0,0,1])),
    ((0,1,4,7),(1,[4,-3,-2,3,-4,-1,0,4,8])),
    ((0,1,5,7),(1,[3,-2,-1,2,-3,-1,0,3,6])),
    ((0,1,6,7),(1,[1,-1,0,1,-1,-1,0,1])),
    ((0,2,3,7),(1,[0,1,2,-1,1,-1])),
    ((0,2,4,7),(1,[3,-2,-1,2,-2,-1,0,3,5])),
    ((0,2,5,7),(1,[2,-1,0,1,-1,-1,0,2,3])),
    ((0,2,6,7),(-1,[0,0,-1,0,-1,1])),
    ((0,3,4,7),(1,[3,-2,-1,2,-2,-1,0,2,5])),
    ((0,3,5,7),(1,[2,-1,0,1,-1,-1,0,1,3])),
    ((0,3,6,7),(-1,[0,0,-1,0,-1,1,0,1,1])),
    ((0,4,5,7),(1,[1])),
    ((0,4,6,7),(-1,[-1,0,0,-1,0,1])),
    ((0,5,6,7),(-1,[-1,0,-1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_305 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history305) : False := by
  exact split_left H hh 7 choices305 (by decide +kernel)

private def choices301 : List Choice :=
  [
    ((0,1,2,6),(1,[1,1,-1,0,0,0,0,1])),
    ((0,1,3,6),(1,[1,1,-1,0,0,0,0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_301 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history301) : False := by
  rcases split_left H hh 6 choices301 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_302 a H (add_fact he hh)
  · exact case_303 a H (add_fact he hh)
  · exact case_303 a H (carry_new hh he [(1,[1,0,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(1,[1,-1,-1,1,-1,0,0,0,1])] (by decide +kernel))
  · exact case_167 a H (carry_new hh he [(2,[1,1,1,-1,1,0,0,1,-1]),(2,[1,-1,-1,1,-1,0,0,1,1])] (by decide +kernel))
  · exact case_304 a H (add_fact he hh)
  · exact case_305 a H (add_fact he hh)
  · exact doneFalse

private def choices298 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(1,[1,-1,1,0,0,0,-1])),
    ((2,3,6,7),(0,[])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(0,[])),
    ((4,7,8,9),(-1,[2,-1,0,-1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_298 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history298) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices298 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_299 a H (add_fact he hh)
  · exact case_299 a H (carry_new hh he [(1,[1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_299 a H (carry_new hh he [(1,[1,-1,0,0,0,1,0,1])] (by decide +kernel))
  · exact case_301 a H (add_fact he hh)
  · exact case_301 a H (carry_new hh he [(1,[1,1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices287 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_287 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history287) : False := by
  rcases split_right H hh 4 choices287 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_288 a H (add_fact he hh)
  · exact case_289 a H (add_fact he hh)
  · exact case_293 a H (add_fact he hh)
  · exact case_298 a H (add_fact he hh)
  · exact case_298 a H (carry_new hh he [(1,[1,-1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_309 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history309) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,10,11,12,13] 5 ![(1,[]),(1,[0,-1,0,1,0,-1]),(1,[0,-2,1,2,-1,-2,0,0,1]),(1,[0,-3,1,3,-1,-3,0,1,1]),(1,[0,-4,1,4,-1,-4,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,6,-1,-6,0,1,2]),(1,[0,-5,2,7,-1,-6,-1,1,2]),(1,[1,-6,2,7,-1,-7,-1,1,3]),(1,[1,-6,2,8,-1,-7,-1,1,3])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_310 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history310) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,10,11,13,14] 5 ![(1,[]),(1,[0,-1,0,1,0,-1]),(1,[0,-2,1,2,-1,-2,0,0,1]),(1,[0,-3,1,3,-1,-3,0,1,1]),(1,[0,-4,1,4,-1,-4,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,6,-1,-6,0,1,2]),(1,[0,-5,2,7,-1,-6,-1,1,2]),(1,[1,-7,3,8,-1,-8,-1,1,3]),(1,[1,-7,3,9,-1,-8,-1,1,3])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_311 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history311) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,10,11,14,15] 5 ![(1,[]),(1,[0,-1,0,1,0,-1]),(1,[0,-2,1,2,-1,-2,0,0,1]),(1,[0,-3,1,3,-1,-3,0,1,1]),(1,[0,-4,1,4,-1,-4,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,5,-1,-5,0,1,2]),(1,[0,-5,2,6,-1,-6,0,1,2]),(1,[0,-5,2,7,-1,-6,-1,1,2]),(1,[1,-7,3,8,-1,-8,-1,1,3]),(1,[1,-7,3,9,-1,-8,-1,1,3])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_312 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history312) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,10,11,15,16] 6 ![(1,[]),(1,[0,-1,0,-1,0,1]),(1,[0,-2,1,-1,-1,1,0,0,1]),(1,[0,-3,1,-2,-1,2,0,1,1]),(1,[0,-4,1,-3,-1,3,0,1,2]),(1,[0,-5,2,-3,-1,3,0,1,2]),(1,[0,-5,2,-4,-1,4,0,1,2]),(1,[0,-5,2,-4,-1,4,0,1,2]),(1,[0,-5,2,-4,-1,5,-1,1,2]),(1,[1,-7,3,-6,-1,6,-1,1,3]),(1,[1,-7,3,-6,-1,7,-1,1,3])]
    (by decide +kernel) (by decide +kernel)

private def choices308 : List Choice :=
  [
    ((3,4,5,10),(1,[1,0,0,0,0,1,0,-1])),
    ((3,4,6,10),(1,[1,0,1,0,0,0,0,-1])),
    ((3,4,7,10),(1,[1,0,1,0,1,-1,0,-1])),
    ((3,4,8,10),(0,[])),
    ((3,4,9,10),(-1,[0,-1,-1,1])),
    ((3,5,6,10),(1,[2,-1,1,0,1,-1,0,-1])),
    ((3,5,7,10),(0,[])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(-1,[-1,1,0,0,-1])),
    ((3,6,7,10),(0,[])),
    ((3,6,8,10),(0,[])),
    ((3,6,9,10),(-2,[-1,2,-1,0,-1,0,0,2])),
    ((3,7,8,10),(0,[])),
    ((3,7,9,10),(-1,[0,1,0,0,-1,0,0,1])),
    ((3,8,9,10),(-2,[1,2,1,0,-1,-2,0,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_308 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history308) : False := by
  rcases split_right H hh 3 choices308 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_309 a H (add_fact he hh)
  · exact case_309 a H (carry_new hh he [(1,[1,-1,1,0,0,-1,1])] (by decide +kernel))
  · exact case_310 a H (add_fact he hh)
  · exact case_310 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_311 a H (add_fact he hh)
  · exact case_312 a H (add_fact he hh)
  · exact doneFalse

private def choices313 : List Choice :=
  [
    ((0,1,5,6),(-1,[0,-1])),
    ((0,2,5,6),(-1,[-1])),
    ((1,2,5,6),(1,[1,-1,-1,0,1])),
    ((1,2,5,7),(1,[1])),
    ((1,2,6,7),(1,[1,-1])),
    ((1,3,6,7),(-1,[-1,0,0,0,0,0,1])),
    ((1,4,6,7),(-3,[-2,1,-1,-1,1,0,3,4])),
    ((2,3,6,7),(-1,[0,-1,-1,0,1,0,1])),
    ((2,4,6,7),(-1,[-1,-1,0,1,0,0,1])),
    ((2,3,6,8),(1,[1,0,1,0,0,-1,-1])),
    ((2,3,7,8),(-1,[0,-1,-1,0,0,1,1])),
    ((2,4,6,8),(-1,[0,-2,-2,0,1,1,1,1])),
    ((2,4,7,8),(-1,[-1,-1,0,1,-1,1,1])),
    ((2,5,7,8),(-3,[-2,1,-1,2,-2,3,3,1])),
    ((3,4,6,7),(-1,[0,-1,-1,1,1])),
    ((3,4,6,8),(1,[1,0,1,0,0,-1,0,-1])),
    ((3,4,7,8),(-1,[0,-1,-1,1,0,1])),
    ((3,5,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((4,5,7,8),(1,[1,-1,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_313 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history313) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(7,8),(7,9),(7,10),(8,10)] choices313 (by decide +kernel)

private def choices307 : List Choice :=
  [
    ((0,1,2,7),(1,[1,0,0,0,0,1,1])),
    ((0,1,3,7),(1,[1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(-1,[-1,-1,0,1])),
    ((0,2,3,7),(1,[0,1,1,-1])),
    ((0,2,4,7),(0,[])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[-1,-1,1,1,0,0,-1])),
    ((0,3,4,7),(-1,[-2,-1,1,1,0,1,-1])),
    ((0,3,5,7),(-1,[-2,-1,2,1,0,1,-2])),
    ((0,3,6,7),(-1,[-1,-1,1,1,0,0,-1])),
    ((0,4,5,7),(-1,[-2,-1,2,1,0,0,-1])),
    ((0,4,6,7),(-1,[-1,-1,1,1,0,1])),
    ((0,5,6,7),(-1,[-1,-1,-1,1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_307 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history307) : False := by
  rcases split_left H hh 7 choices307 (by decide +kernel) with he | he | he | doneFalse
  · exact case_308 a H (add_fact he hh)
  · exact case_308 a H (carry_new hh he [(1,[1,0,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_313 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_316 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history316) : False := by
  exact finish_shape H _ hh
    ![0,1,5,6,7,11,12,13,14,15,16] 0 ![(1,[]),(1,[]),(1,[1,-1,3,3,-1,-1,-1,0,1]),(1,[1,-1,3,3,-1,-1,-1,1,1]),(1,[1,-1,3,3,-1,-1,-1,1,2]),(1,[2,-2,6,6,-1,-2,-2,1,2]),(1,[2,-2,7,6,-1,-2,-2,1,2]),(1,[2,-2,8,7,-1,-3,-2,1,2]),(1,[2,-2,9,8,-1,-3,-3,1,2]),(1,[3,-2,9,8,-1,-3,-3,1,2]),(1,[3,-2,10,9,-1,-3,-3,1,2])]
    (by decide +kernel) (by decide +kernel)

private def choices315 : List Choice :=
  [
    ((0,1,2,9),(1,[1,0,-1,0,0,0,0,1])),
    ((0,1,3,9),(1,[1,0,-1,0,0,0,0,1])),
    ((0,1,4,9),(3,[2,3,0,0,-1,-1])),
    ((0,1,5,9),(1,[0,1,0,0,1,-1])),
    ((0,1,6,9),(1,[0,1,1,0,0,-1])),
    ((0,1,7,9),(1,[0,1,1,0,0,-1])),
    ((0,1,8,9),(0,[])),
    ((0,2,3,9),(1,[1,0,-1,1])),
    ((0,2,4,9),(1,[0,1,0,1,1,-1,0,-1])),
    ((0,2,5,9),(-1,[-1,0,1,-1])),
    ((0,2,6,9),(-1,[-1,1,1,-1,0,0,0,1])),
    ((0,2,7,9),(-1,[-1,2,2,-1,-1,0,0,1])),
    ((0,2,8,9),(-1,[-1,3,3,-1,-1,-1,0,1])),
    ((0,3,4,9),(1,[0,2,1,1,0,-1,-1,-1])),
    ((0,3,5,9),(-1,[-1,0,1,-1,0,0,1,1])),
    ((0,3,6,9),(-1,[-1,1,1,-1,0,0,1,1])),
    ((0,3,7,9),(-1,[-1,2,2,-1,-1,0,1,1])),
    ((0,3,8,9),(-1,[-1,3,3,-1,-1,-1,1,1])),
    ((0,4,5,9),(-1,[-1,0,1,-1,0,0,1,2])),
    ((0,4,6,9),(-1,[-1,1,1,-1,0,0,1,2])),
    ((0,4,7,9),(-1,[-1,2,2,-1,-1,0,1,2])),
    ((0,4,8,9),(-1,[-1,3,3,-1,-1,-1,1,2])),
    ((0,5,6,9),(-1,[-1,1,1,0,0,0,1,1])),
    ((0,5,7,9),(-1,[-1,2,2,0,-1,0,1,1])),
    ((0,5,8,9),(-1,[-1,3,3,0,-1,-1,1,1])),
    ((0,6,7,9),(-1,[-1,3,2,0,-1,0,1,1])),
    ((0,6,8,9),(-1,[-1,4,3,0,-1,-1,1,1])),
    ((0,7,8,9),(-1,[-1,5,4,0,-2,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_315 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history315) : False := by
  rcases split_left H hh 9 choices315 (by decide +kernel) with he | doneFalse
  · exact case_316 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_318 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history318) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,9,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,3,2,0,-1,-1]),(1,[-1,0,3,2,0,-1,-1,1]),(1,[-1,0,3,2,0,-1,-1,1,1]),(1,[-2,0,6,4,1,-2,-2,1]),(1,[-2,0,7,4,1,-2,-2,1]),(1,[-2,0,8,5,1,-3,-2,1]),(1,[-2,0,9,6,1,-3,-3,1]),(1,[-3,1,10,6,2,-4,-3,1,-1]),(1,[-3,1,11,7,2,-4,-3,1,-1])]
    (by decide +kernel) (by decide +kernel)

private def choices317 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,1,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,5,6),(-1,[0,-1])),
    ((0,1,4,7),(1,[0,1])),
    ((0,2,5,7),(-1,[-1,0,1,-1,1,-1])),
    ((0,2,6,7),(-1,[0,-1,-1,0,1])),
    ((1,2,5,7),(-1,[-1,0,1,-1,1,-1,0,1])),
    ((1,2,6,7),(-1,[-1,0,0,-1,1,0,0,1])),
    ((1,2,5,8),(0,[])),
    ((1,2,6,8),(-1,[-1,0,0,-1,1,0,0,1])),
    ((1,2,7,8),(-1,[-1,0,0,-1,0,0,0,1])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(-1,[-1,2,2,0,0,-1,0,1])),
    ((3,6,8,9),(-1,[-1,3,2,0,0,-1,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,0,-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1,0,1,0,0,-1])),
    ((5,6,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_317 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history317) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices317 (by decide +kernel) with he | he | doneFalse
  · exact case_318 a H (add_fact he hh)
  · exact case_318 a H (carry_new hh he [(1,[-1,1,1,0,1,-1,0,0,-2])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_320 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history320) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[-1,0,2,1,0,-1]),(1,[-1,0,2,1,0,-1,0,1]),(1,[-1,0,2,1,0,-1,0,1,1]),(1,[-2,0,4,2,1,-2,0,1]),(1,[-2,0,5,2,1,-2,0,1]),(1,[-2,0,6,3,1,-3,0,1]),(1,[-2,0,7,4,1,-3,-1,1]),(1,[-3,1,8,4,2,-4,-1,1,-1]),(1,[-3,1,9,5,2,-4,-1,1,-1])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_321 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history321) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,9,10,11,12,14,15] 0 ![(1,[]),(1,[]),(1,[-1,0,3,2,0,-1,-1]),(1,[-1,0,3,2,0,-1,-1,1]),(1,[-1,0,3,2,0,-1,-1,1,1]),(1,[-2,0,6,4,1,-2,-2,1]),(1,[-2,0,7,4,1,-2,-2,1]),(1,[-2,0,8,5,1,-3,-2,1]),(1,[-2,0,9,6,1,-3,-3,1]),(1,[-3,1,11,7,2,-4,-4,1,-1]),(1,[-3,1,12,8,2,-4,-4,1,-1])]
    (by decide +kernel) (by decide +kernel)

private def choices319 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,1,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,5,6),(-1,[0,-1])),
    ((1,2,5,6),(-1,[-1,0,1,-1,0,0,0,1])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(-1,[-1,0,0,-1,1,0,0,1])),
    ((1,2,5,8),(0,[])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(-1,[-1,0,0,-1,0,1,0,1])),
    ((3,4,8,9),(0,[])),
    ((3,6,8,9),(-1,[-1,2,1,0,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((5,6,8,9),(0,[])),
    ((5,6,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_319 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history319) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices319 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_320 a H (add_fact he hh)
  · exact case_321 a H (add_fact he hh)
  · exact case_320 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_320 a H (carry_new hh he [(1,[-1,1,1,0,1,-1,0,0,-2])] (by decide +kernel))
  · exact case_320 a H (carry_new hh he [(1,[-1,1,0,0,1,-1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_323 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history323) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,2,1,0,-1]),(1,[-1,0,2,1,0,-1,0,1]),(1,[-1,0,2,1,0,-1,0,1,1]),(1,[-2,0,4,2,1,-2,0,1]),(1,[-2,0,5,2,1,-2,0,1]),(1,[-2,0,6,3,1,-3,0,1]),(1,[-2,0,7,4,1,-3,-1,1]),(1,[-3,1,9,4,2,-4,-1,1,-1]),(1,[-3,1,10,5,2,-4,-1,1,-1])]
    (by decide +kernel) (by decide +kernel)

private def choices322 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(0,[])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(0,[])),
    ((2,3,8,9),(0,[])),
    ((2,4,8,9),(0,[])),
    ((2,7,8,9),(-1,[-1,2,2,0,-1,0,1,1])),
    ((3,4,8,9),(0,[])),
    ((3,7,8,9),(-1,[-1,2,2,0,-1,0,0,1])),
    ((4,7,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,7,8,10),(-1,[-1])),
    ((5,7,8,9),(0,[])),
    ((5,7,8,10),(0,[])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_322 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history322) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,8),(7,10),(8,10),(9,10)] choices322 (by decide +kernel) with he | he | he | he | he | he | he | he | he | he | doneFalse
  · exact case_175 a H (carry_new hh he [(1,[1,1,0,-1]),(1,[-1,0,1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[-1,1,1,-1,1,0,0,0,-1]),(1,[-1,0,1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_323 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[-1,1,1,0,1,-1,0,0,-1]),(1,[1,0,0,-1,0,1]),(1,[-1,0,1,1,1,-1,0,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,1]),(1,[-1,1,1,-1,1,0,0,-1,-1]),(1,[1,-1,0,1,0,0,0,1])] (by decide +kernel))
  · exact case_323 a H (carry_new hh he [(1,[-1,1,2,0,1,-1,0,-1,-2])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,0,1]),(1,[-1,1,1,-1,1,0,0,0,-2]),(1,[1,-1,0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[-1,1,1]),(1,[1,0,0,-1,1,0,0,0,-1]),(1,[-1,0,1,1])] (by decide +kernel))
  · exact case_323 a H (carry_new hh he [(1,[-1,1,0,-1,1,0,0,0,-1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[1,0,1,0,0,-1]),(1,[-1,1,0,-1,1,1,0,0,-1]),(1,[1,-1,1,1,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_325 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history325) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,8,9,10,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,2,1,0,-1]),(1,[-1,0,2,1,0,-1,0,1]),(1,[-1,0,2,1,0,-1,0,1,1]),(1,[-2,0,4,2,1,-2,0,1]),(1,[-2,0,5,2,1,-2,0,1]),(1,[-2,0,6,3,1,-3,0,1]),(1,[-2,0,7,4,1,-3,-1,1]),(1,[-3,1,10,5,2,-5,-1,1,-1]),(1,[-3,1,11,6,2,-5,-1,1,-1])]
    (by decide +kernel) (by decide +kernel)

private def choices324 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(0,[])),
    ((1,2,5,7),(0,[])),
    ((1,2,6,7),(0,[])),
    ((1,5,6,7),(-1,[0,-1,-1,1,1])),
    ((2,5,6,7),(-1,[0,-1,-1,1,1])),
    ((2,5,6,8),(-1,[0,-2,-2,1,1,1,1])),
    ((2,3,8,9),(1,[1,1,0,0,-1,0,-1])),
    ((2,4,8,9),(0,[])),
    ((2,5,6,9),(1,[1,2,1,0,-2,0,-1,-1])),
    ((3,5,6,8),(0,[])),
    ((3,4,8,9),(1,[1,1,0,0,-1,0,0,-1])),
    ((3,5,6,9),(1,[1,1,0,0,0,-1,0,-1])),
    ((4,5,6,8),(0,[])),
    ((4,5,6,9),(1,[1,0,2,0,-2,-1])),
    ((4,5,6,10),(1,[1,0,3,0,-2,-1])),
    ((4,5,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_324 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history324) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,6),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices324 (by decide +kernel) with he | he | he | he | he | he | he | he | doneFalse
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[-1,0,1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[-1,0,1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_325 a H (add_fact he hh)
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[1,0,0,-1,0,1]),(1,[-1,0,1,1,1,-1,0,0,-1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[-1,1,2,0,1,-1,0,-1,-2]),(1,[1,-1,-1,0,0,1,0,1,1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[1,0,-1,-2,1,1,1]),(1,[-1,0,2,2,0,-1,-1,0,-1])] (by decide +kernel))
  · exact case_325 a H (carry_new hh he [(1,[1,0,0,-1,1,0,1,0,-1])] (by decide +kernel))
  · exact case_176 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[1,0,0,-1,1,0,0,0,-1]),(1,[-1,0,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices314 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_314 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history314) : False := by
  rcases split_right H hh 4 choices314 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_315 a H (add_fact he hh)
  · exact case_317 a H (add_fact he hh)
  · exact case_319 a H (add_fact he hh)
  · exact case_174 a H (carry_new hh he [(1,[1,0,-1,1,0,0,0,-1]),(1,[-1,1,1])] (by decide +kernel))
  · exact case_319 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_322 a H (add_fact he hh)
  · exact case_324 a H (add_fact he hh)
  · exact doneFalse

private def choices327 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,3,4,5),(-1,[0,0,0,-1,0,0,1,1])),
    ((1,3,4,5),(-1,[0,0,0,-1,0,0,0,1])),
    ((2,3,4,5),(0,[])),
    ((3,4,5,6),(1,[0,1,0,0,0,0,0,-1])),
    ((3,4,5,7),(1,[0,1,0,0,0,0,0,-1])),
    ((3,4,6,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((3,4,5,8),(1,[0,1,0,0,1,-1,0,-1])),
    ((3,4,6,8),(1,[0,1,1,0,0,-1,0,-1])),
    ((3,4,7,8),(1,[0,1,1,0,0,-1,0,-1])),
    ((4,7,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,9,10),(1,[0,1,1,-1])),
    ((4,7,8,10),(-1,[-1])),
    ((5,7,8,9),(-1,[-1,1,1,-1])),
    ((5,7,8,10),(-1,[-1,1,1,-1,-1])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_327 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history327) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,8),(7,10),(8,10),(9,10)] choices327 (by decide +kernel) with he | he | doneFalse
  · exact case_229 a H (carry_new hh he [(1,[0,0,1,1,-1])] (by decide +kernel))
  · exact case_229 a H (carry_new hh he [(1,[0,0,1,1,-1]),(1,[1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices328 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,3,4,5),(-1,[0,0,0,-1,0,0,1,1])),
    ((1,3,4,5),(-1,[0,0,0,-1,0,0,0,1])),
    ((3,4,5,6),(1,[0,1,0,0,0,0,0,-1])),
    ((3,4,5,7),(1,[0,1,0,0,0,0,0,-1])),
    ((3,4,6,7),(1,[0,1,1,0,-1,0,0,-1])),
    ((3,4,5,8),(1,[0,1,0,0,1,-1,0,-1])),
    ((3,4,6,8),(1,[-1,1,2,-1,0,-1])),
    ((3,4,7,8),(1,[0,1,1,0,0,-1,0,-1])),
    ((3,4,5,9),(1,[-1,1,1,-1])),
    ((3,4,6,9),(1,[-1,1,2,-1,0,-1])),
    ((3,4,7,9),(1,[0,1,1,0,0,-1,0,-1])),
    ((3,4,8,9),(1,[1,1,0,-1,-1])),
    ((3,5,8,9),(1,[1,1,0,0,-1,0,0,-1])),
    ((4,5,8,9),(1,[1,0,0,0,-1])),
    ((4,5,8,10),(1,[1,0,1,0,-1])),
    ((4,5,9,10),(1,[0,1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_328 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history328) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices328 (by decide +kernel) with he | doneFalse
  · exact case_231 a H (carry_new hh he [(1,[0,0,1,1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices326 : List Choice :=
  [
    ((4,5,6,10),(1,[3,3,-3,-1,-1])),
    ((4,5,7,10),(1,[1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(1,[1,1,-1])),
    ((4,6,7,10),(1,[1,2,-1,0,-1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_326 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history326) : False := by
  rcases split_right H hh 4 choices326 (by decide +kernel) with he | he | doneFalse
  · exact case_327 a H (add_fact he hh)
  · exact case_328 a H (add_fact he hh)
  · exact doneFalse

private def choices330 : List Choice :=
  [
    ((4,5,6,10),(1,[-1,3,3,-3,-1,-1,3,3])),
    ((4,5,7,10),(1,[-1,2,2,-2,0,-1,2,2])),
    ((4,5,8,10),(1,[-2,1,1,0,0,0,1])),
    ((4,5,9,10),(1,[-2,1,1,0,0,0,1])),
    ((4,6,7,10),(1,[-2,1,2,0,0,-1,1])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[1,1,0,-1,-1,0,1,1])),
    ((4,8,9,10),(-1,[1,2,1,-2,-1,-1,2,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_330 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history330) : False := by
  rcases split_right H hh 4 choices330 (by decide +kernel) with he | he | doneFalse
  · exact case_229 a H (carry_new hh he [(1,[0,-1,1,1,-1,0,0,1]),(1,[0,-1,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_231 a H (carry_new hh he [(1,[0,-1,1,1,-1,0,0,1]),(1,[0,-1,1,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices331 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[0,2,1,-1,-1,0,2,1])),
    ((0,1,5,7),(1,[0,2,1,-2,-1,0,2,2])),
    ((0,1,6,7),(1,[0,1,1,-1,-1,0,0,1])),
    ((2,3,7,8),(1,[0,1,1,-1,0,-1])),
    ((4,5,8,9),(0,[])),
    ((4,6,8,9),(-1,[-1,1,0,0,0,0,0,-1])),
    ((4,7,8,9),(-1,[-1,2,1,-1,-1,0,2])),
    ((5,6,8,9),(-1,[-1,1,0,-1])),
    ((5,7,8,9),(-1,[-1,2,1,-2,-1,0,2,1])),
    ((6,7,8,9),(-1,[-1,1,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_331 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history331) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)] choices331 (by decide +kernel) with he | he | doneFalse
  · exact case_229 a H (carry_new hh he [(1,[-1,0,1,1,-1,0,0,1]),(1,[-1,1,0,1,0,0,0,0,1]),(1,[-1,0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_229 a H (carry_new hh he [(1,[1,-1,1,1,-1,0,0,1,-1]),(1,[1,0,0,1]),(1,[1,-1,1,0,0,0,0,1,-1]),(1,[-1,1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices329 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[2,1,-1,-1,0,2,1])),
    ((0,1,5,7),(1,[2,1,-2,-1,0,2,2])),
    ((0,1,6,7),(1,[1,1,-1,-1,0,0,1])),
    ((0,1,4,8),(1,[3,2,-2,-1,-1,3,2])),
    ((0,1,5,8),(1,[3,2,-3,-1,-1,3,3])),
    ((0,1,6,8),(1,[2,2,-2,-1,-1,2,2])),
    ((0,1,7,8),(1,[1,1,-1,0,-1,0,1])),
    ((0,3,7,8),(-1,[-1,-1,0,0,1])),
    ((1,3,7,8),(0,[])),
    ((2,3,7,8),(1,[1,1,-1,0,-1])),
    ((3,4,8,9),(0,[])),
    ((3,4,8,10),(1,[1,1,-1])),
    ((3,4,9,10),(1,[1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_329 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history329) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,4),(1,5),(1,6),(1,7),(1,8),(2,8),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices329 (by decide +kernel) with he | he | he | doneFalse
  · exact case_330 a H (add_fact he hh)
  · exact case_330 a H (carry_new hh he [(1,[-1,1,1,0,0,-1])] (by decide +kernel))
  · exact case_331 a H (add_fact he hh)
  · exact doneFalse

private def choices332 : List Choice :=
  [
    ((0,1,4,6),(1,[1,0,1,0,0,0,-1])),
    ((0,1,5,6),(1,[1])),
    ((0,3,4,6),(1,[1])),
    ((1,3,4,5),(-1,[0,0,-1,0,0,0,1])),
    ((1,3,4,6),(1,[1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1])),
    ((1,3,4,7),(1,[2,1,1,-1,0,1,-1])),
    ((1,3,6,7),(1,[1,1,0,-1])),
    ((2,3,4,6),(1,[1,0,-1])),
    ((2,3,4,7),(1,[2,1,1,-1,0,1,-1])),
    ((2,3,6,7),(1,[1,1,0,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,5,7,8),(1,[1,1,-1,0,-1])),
    ((3,4,7,10),(1,[2,2,0,0,-1,2,-1])),
    ((3,4,8,10),(1,[1,1,0,0,0,0,-1])),
    ((3,5,7,10),(1,[1,1,-1])),
    ((3,5,8,10),(1,[1,1,-1])),
    ((3,5,9,10),(1,[1,1,-1])),
    ((4,5,7,8),(1,[1,1,-1,0,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_332 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history332) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,6),(1,4),(1,5),(1,6),(1,7),(2,6),(2,7),(3,4),(3,6),(3,7),(3,8),(3,10),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices332 (by decide +kernel)

private def choices333 : List Choice :=
  [
    ((0,1,4,6),(1,[1,0,1,0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,4,6),(1,[1])),
    ((0,3,5,6),(1,[1])),
    ((0,1,4,7),(1,[2,1,1,-1,0,2,1])),
    ((0,1,5,7),(1,[2,1,0,-1,0,2,2])),
    ((0,1,6,7),(1,[1,1,0,-1,0,1,1])),
    ((0,2,6,7),(1,[1,1,0,-1,0,1,1])),
    ((0,3,4,7),(1,[2,1,1,-1,0,1,1])),
    ((0,3,5,7),(1,[1])),
    ((0,3,6,7),(1,[1,1,0,-1])),
    ((1,3,4,5),(-1,[0,0,-1,0,0,0,1])),
    ((1,3,4,6),(1,[1,0,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1,1])),
    ((1,3,4,7),(1,[2,1,1,-1,0,1,1])),
    ((1,3,5,7),(1,[1,0,0,0,0,0,1])),
    ((1,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((1,2,6,8),(1,[1,1,0,0,-1,1,1])),
    ((1,2,7,8),(1,[1,1,0,0,-1,1,1])),
    ((1,3,4,8),(1,[3,2,1,-1,-1,2,2])),
    ((1,3,5,8),(1,[1,0,0,1,-1,0,1])),
    ((1,3,6,8),(1,[1,1,0,0,-1,0,1])),
    ((1,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((1,4,7,8),(1,[1,1,0,0,-1])),
    ((2,3,4,6),(1,[1,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,4,7),(1,[2,1,1,-1,0,1,1])),
    ((2,3,5,7),(1,[2,1,0,-1,0,1,2])),
    ((2,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((2,3,4,8),(1,[3,2,1,-1,-1,2,2])),
    ((2,3,5,8),(1,[3,2,0,-1,-1,2,3])),
    ((2,3,6,8),(1,[2,2,0,-1,-1,1,2])),
    ((2,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((2,4,7,8),(1,[1,1,0,0,-1])),
    ((2,3,4,10),(1,[4,3,1,-1,-1,3,3])),
    ((2,3,5,10),(1,[4,3,0,-1,-1,3,4])),
    ((2,3,6,10),(1,[3,3,0,-1,-1,2,3])),
    ((2,3,7,10),(1,[2,2,0,0,-1,1,2])),
    ((2,4,7,10),(1,[2,2,0,0,-1,1,1])),
    ((3,4,7,10),(1,[2,2,0,0,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_333 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history333) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,10),(3,4),(3,5),(3,6),(3,7),(3,10),(4,7),(5,10),(6,10),(7,10),(8,10),(9,10)] choices333 (by decide +kernel)

private def choices306 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1])),
    ((0,1,3,6),(1,[0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_306 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history306) : False := by
  rcases split_left H hh 6 choices306 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_307 a H (add_fact he hh)
  · exact case_314 a H (add_fact he hh)
  · exact case_314 a H (carry_new hh he [(1,[1,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_326 a H (add_fact he hh)
  · exact case_329 a H (add_fact he hh)
  · exact case_332 a H (add_fact he hh)
  · exact case_333 a H (add_fact he hh)
  · exact doneFalse

private def choices337 : List Choice :=
  [
    ((0,1,2,7),(4,[2,-1,5,-2,1,-2,2,4,3])),
    ((0,1,3,7),(2,[1,2,0,-1,3,-1,1,0,-1])),
    ((0,1,4,7),(1,[0,0,1])),
    ((0,1,5,7),(-1,[-1,0,-1,1])),
    ((0,1,6,7),(-4,[-2,1,-1,2,-1,2,-2,0,1])),
    ((0,2,3,7),(2,[1,2,0,-1,0,-1,1,0,2])),
    ((0,2,4,7),(-1,[-1,0,-1,1,-1,0,0,0,1])),
    ((0,2,5,7),(-2,[-1,0,-2,1,1,1,-1,0,-1])),
    ((0,2,6,7),(-4,[-2,-1,1,2,-3,2,-2,0,3])),
    ((0,3,4,7),(-4,[-2,-1,-3,2,-3,2,-2,4,3])),
    ((0,3,5,7),(-4,[-2,-3,-1,2,-1,2,-2,4,1])),
    ((0,3,6,7),(-4,[-2,-1,1,2,-3,2,-2,4,3])),
    ((0,4,5,7),(-4,[-2,-3,-1,2,-1,2,-2,4,5])),
    ((0,4,6,7),(-4,[-2,-1,1,2,-3,2,-2,4,7])),
    ((0,5,6,7),(-4,[-2,-3,3,2,-1,2,-2,4,5]))]
set_option maxHeartbeats 4000000 in
private theorem case_337 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history337) : False := by
  exact split_left H hh 7 choices337 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_338 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history338) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,9,11,13,14,16] 1 ![(1,[]),(1,[0,1,-1,0,1,0,0,0,-1]),(1,[0,1,-1,0,1,0,0,0,-1]),(1,[0,2,-2,0,2,0,0,1,-2]),(1,[0,3,-3,0,3,0,0,1,-2]),(1,[0,3,-3,0,4,0,0,1,-3]),(1,[0,4,-3,0,4,0,0,1,-3]),(1,[1,5,-3,0,5,-1,0,1,-4]),(1,[2,6,-3,0,6,-1,-1,1,-5]),(1,[2,7,-3,1,6,-2,-1,1,-5]),(1,[3,8,-3,1,7,-2,-1,1,-6])]
    (by decide +kernel) (by decide +kernel)

private def choices336 : List Choice :=
  [
    ((4,5,6,10),(1,[1,0,1,-1,1,-1,0,1])),
    ((4,5,7,10),(1,[1,0,1,-1,1,-1,0,1])),
    ((4,5,8,10),(1,[1,0,1,-1,0,0,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,1,0,0,-1])),
    ((4,8,9,10),(-1,[0,1,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_336 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history336) : False := by
  rcases split_right H hh 4 choices336 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_309 a H (carry_new hh he [(1,[1,0,1,1,0,-1,0,0,-1]),(1,[1,0,1,0,0,-1]),(1,[1,-1,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_337 a H (add_fact he hh)
  · exact case_309 a H (carry_new hh he [(1,[1,0,1,0,0,0,0,0,-1]),(1,[1,0,1,-1]),(1,[1,-1,0,-1,1,1,0,0,-1])] (by decide +kernel))
  · exact case_338 a H (add_fact he hh)
  · exact doneFalse

private def choices339 : List Choice :=
  [
    ((0,1,6,7),(-1,[-1,-1])),
    ((0,4,6,7),(-1,[-1,0,0,-1,0,0,1,2])),
    ((0,1,6,8),(0,[])),
    ((0,1,7,8),(-1,[-1,-1,0,0,-1,1])),
    ((0,4,6,8),(-1,[-2,-3,0,1,-1,1,1])),
    ((1,4,6,7),(-1,[-1,0,0,-1,0,0,1])),
    ((1,4,6,8),(-1,[-2,-2,0,0,-1,1,1,1])),
    ((1,2,8,9),(0,[])),
    ((1,3,8,9),(-1,[0,-1,-1,1,1,0,1,-1])),
    ((1,4,6,9),(-1,[-2,-1,-1,-1,0,1,0,2])),
    ((1,4,8,9),(-1,[0,-1,-1,1,1])),
    ((1,5,8,9),(-1,[0,-1,-1,2,1,0,0,-1])),
    ((2,4,6,8),(-1,[-2,-2,0,0,-1,1,1,1])),
    ((2,3,8,9),(-1,[0,-1,-1,0,1,0,1])),
    ((2,4,6,9),(-1,[-2,-2,-1,0,0,1,1,1])),
    ((2,4,8,9),(-1,[0,-1,-1,1,1])),
    ((2,5,8,9),(-1,[0,-1,-1,0,1,0,0,1])),
    ((3,4,6,8),(0,[])),
    ((3,4,6,9),(1,[2,1,1,0,0,-1,0,-1])),
    ((3,4,8,9),(-1,[0,-1,-1,1,1])),
    ((3,5,8,9),(-1,[0,-1,-1,0,1,0,0,1])),
    ((4,5,8,9),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_339 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history339) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,6),(1,7),(1,8),(1,9),(2,8),(2,9),(3,8),(3,9),(4,6),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,10),(8,10),(9,10)] choices339 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_309 a H (carry_new hh he [(1,[0,1,1,1,0,0,0,0,-1]),(1,[0,1,1]),(1,[1,-1,-1,0,0,0,1])] (by decide +kernel))
  · exact case_309 a H (carry_new hh he [(1,[0,1,1,1,0,0,0,0,-1]),(1,[0,1,1]),(1,[-1,1,0,1,1,0,0,0,-1])] (by decide +kernel))
  · exact case_309 a H (carry_new hh he [(1,[0,1,1,1,0,0,0,0,-1]),(1,[0,1,1]),(1,[1,-1,-1,0,0,0,1,0,1])] (by decide +kernel))
  · exact case_309 a H (carry_new hh he [(1,[0,1,1,1,0,0,0,0,-1]),(1,[0,1,1]),(1,[-1,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices341 : List Choice :=
  [
    ((4,5,6,10),(3,[5,4,2,3,-5,-1,1,0,5])),
    ((4,5,7,10),(3,[4,2,1,3,-4,1,-1,0,4])),
    ((4,5,8,10),(1,[1,0,0,1,-1])),
    ((4,5,9,10),(1,[1,0,-1,0,0,1])),
    ((4,6,7,10),(1,[1,1,0,1,-1])),
    ((4,6,8,10),(1,[1,0,-1,1])),
    ((4,6,9,10),(-1,[0,-1,0,0,0,0,-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,0,1,0,0,-1])),
    ((4,8,9,10),(-3,[1,2,4,0,-1,-2,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_341 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history341) : False := by
  exact split_right H hh 4 choices341 (by decide +kernel)

private def choices340 : List Choice :=
  [
    ((0,1,2,7),(1,[0,1,0,0,0,0,1,1])),
    ((0,1,3,7),(1,[0,1])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(0,[])),
    ((0,1,6,7),(-1,[-1,-1,0,0,1,-1])),
    ((0,2,3,7),(1,[1,0,0,1,-1,1])),
    ((0,2,4,7),(0,[])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[-1,-1,0,1,1,-1,0,-1])),
    ((0,3,4,7),(-1,[-1,-2,0,1,1,-1,1,-1])),
    ((0,3,5,7),(-1,[-1,-2,0,2,1,-1,1,-2])),
    ((0,3,6,7),(-1,[-1,-1,0,1,1,-1,0,-1])),
    ((0,4,5,7),(-1,[-1,-2,0,2,1,-1,0,-1])),
    ((0,4,6,7),(-1,[-1,-1,0,1,1,-1,1])),
    ((0,5,6,7),(-1,[-1,-1,0,-1,1,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_340 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history340) : False := by
  rcases split_left H hh 7 choices340 (by decide +kernel) with he | he | he | doneFalse
  · exact case_309 a H (carry_new hh he [(1,[1,0,0,1,0,0,0,0,-1]),(1,[0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_309 a H (carry_new hh he [(1,[1,0,0,1,-1]),(1,[1,0,0,0,-1,0,0,0,1]),(1,[0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_341 a H (add_fact he hh)
  · exact doneFalse

private def choices335 : List Choice :=
  [
    ((0,1,4,5),(-1,[-1])),
    ((1,2,5,6),(0,[])),
    ((1,3,5,6),(-1,[-1,0,1,0,0,1,-1])),
    ((1,4,5,6),(-1,[-1,0,1])),
    ((2,3,5,6),(-1,[-1,0,0,0,0,1])),
    ((2,4,5,6),(-1,[-1,0,1])),
    ((3,4,5,6),(-1,[-1,0,1])),
    ((4,5,6,7),(0,[])),
    ((5,6,7,8),(0,[])),
    ((5,6,7,9),(1,[0,1,0,0,-1])),
    ((5,6,7,10),(1,[0,1,0,1,-1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_335 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history335) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,9),(6,10),(7,10),(8,10),(9,10)] choices335 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_336 a H (add_fact he hh)
  · exact case_339 a H (add_fact he hh)
  · exact case_340 a H (add_fact he hh)
  · exact case_340 a H (carry_new hh he [(1,[1,0,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices343 : List Choice :=
  [
    ((3,4,5,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(-1,[-1])),
    ((3,5,7,10),(-1,[-1])),
    ((3,5,8,10),(-1,[-1,0,0,0,1,-1])),
    ((3,5,9,10),(-1,[-1,1,1,0,0,-1,0,1])),
    ((3,6,7,10),(-1,[-1,1,0,0,0,0,0,1])),
    ((3,6,8,10),(-1,[-1,1,0,0,1,-1,0,1])),
    ((3,6,9,10),(-1,[-1,2,1,0,0,-1,0,1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,1,0,1,-1])),
    ((3,8,9,10),(-1,[-1,-1,-2,0,0,2,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_343 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history343) : False := by
  rcases split_right H hh 3 choices343 (by decide +kernel) with he | doneFalse
  · exact case_316 a H (carry_new hh he [(1,[0,0,1,1,0,-1]),(1,[1,0,-1,0,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices344 : List Choice :=
  [
    ((0,1,2,7),(2,[1,1,-1,0,-1,1,2,2])),
    ((0,1,3,7),(2,[1,0,-2,0,0,1,0,2])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[0,1,0,1,0,0,0,-1])),
    ((0,2,5,7),(-1,[-1,0,1,-1])),
    ((0,2,6,7),(-1,[-1,1,1,-1,0,0,0,1])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(-1,[-1,0,1,-1,0,0,1,1])),
    ((0,3,6,7),(-1,[-1,1,1,-1,0,0,1,1])),
    ((0,4,5,7),(-1,[-1,0,1,-1,0,0,1,2])),
    ((0,4,6,7),(-1,[-1,1,1,-1,0,0,1,2])),
    ((0,5,6,7),(-2,[-1,1,1,1,1,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_344 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history344) : False := by
  rcases split_left H hh 7 choices344 (by decide +kernel) with he | he | doneFalse
  · exact case_318 a H (carry_new hh he [(1,[0,1,0,-1,1,0,0,0,-1]),(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_318 a H (carry_new hh he [(1,[0,1,0,-1,1,0,0,0,-1]),(1,[1,0,-2,0,-1,1,0,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices345 : List Choice :=
  [
    ((0,1,2,7),(1,[1,0,-1,0,0,0,0,1])),
    ((0,1,3,7),(1,[1,0,-1,0,0,0,0,1])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[0,1,0,1,0,0,0,-1])),
    ((0,2,5,7),(-1,[-1,0,1,-1])),
    ((0,2,6,7),(-1,[-1,1,1,-1,0,0,0,1])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(-1,[-1,0,1,-1,0,0,1,1])),
    ((0,3,6,7),(-1,[-1,1,1,-1,0,0,1,1])),
    ((0,4,5,7),(-1,[-1,0,1,-1,0,0,1,2])),
    ((0,4,6,7),(-1,[-1,1,1,-1,0,0,1,2])),
    ((0,5,6,7),(-1,[-1,1,1,0,0,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_345 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history345) : False := by
  rcases split_left H hh 7 choices345 (by decide +kernel) with he | he | doneFalse
  · exact case_320 a H (carry_new hh he [(1,[0,1,0,-1,1,0,0,0,-1]),(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_320 a H (carry_new hh he [(1,[0,1,0,-1,1,0,0,0,-1]),(1,[1,0,-2,0,-1,1,0,1,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_347 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history347) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,8,10,11,12,14,15] 6 ![(1,[]),(1,[-1,0,0,0,0,1,-1]),(1,[-1,-1,0,0,-1,2,-1,0,1]),(1,[-2,-1,0,0,-1,3,-2,1,1]),(1,[-3,-1,0,0,-1,4,-3,1,2]),(1,[-3,-2,0,0,-1,5,-3,1,2]),(1,[-4,-2,1,0,-1,6,-4,1,2]),(1,[-4,-2,1,0,-1,6,-4,1,2]),(1,[-4,-2,1,0,-1,7,-5,1,2]),(1,[-5,-2,2,1,-1,7,-6,1,2]),(1,[-5,-2,2,1,-1,8,-6,1,2])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_348 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history348) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,8,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[1,-2,0,0,-2,1,1,1,2]),(1,[1,-2,0,0,-2,1,1,2,2]),(1,[1,-2,0,0,-2,1,1,2,3]),(1,[2,-4,0,0,-3,2,2,3,4]),(1,[2,-4,1,0,-3,2,2,3,4]),(1,[3,-5,1,0,-4,2,3,4,5]),(1,[4,-6,1,0,-5,3,3,5,6]),(1,[4,-6,2,1,-5,2,3,5,6]),(1,[5,-7,2,1,-6,3,4,6,7])]
    (by decide +kernel) (by decide +kernel)

private def choices349 : List Choice :=
  [
    ((2,3,4,10),(1,[4,-5,2,1,-4,2,3,3,8])),
    ((2,3,5,10),(1,[3,-3,2,1,-3,1,2,2,6])),
    ((2,3,6,10),(1,[0,0,1,1,0,1,-1,-1])),
    ((2,3,7,10),(1,[0,0,1,1,0,1,-1,-1])),
    ((2,3,8,10),(1,[0,0,1,1,0,0,0,-1])),
    ((2,3,9,10),(1,[1,-1,0,0,-1,1,1])),
    ((2,4,5,10),(1,[0,0,2,1,0,1,-1,-1,-1])),
    ((2,4,6,10),(1,[3,-3,1,1,-3,1,2,2,5])),
    ((2,4,7,10),(1,[2,-2,1,1,-2,1,1,1,3])),
    ((2,4,8,10),(1,[1,-1,1,1,-1,0,1,0,1])),
    ((2,4,9,10),(1,[1,-1,0,0,-1,1,1])),
    ((2,5,6,10),(1,[2,-1,1,1,-2,0,1,1,3])),
    ((2,5,7,10),(1,[1,0,1,1,-1,0,0,0,1])),
    ((2,5,8,10),(-1,[0,-1,-1,-1,0,1,0,0,1])),
    ((2,5,9,10),(-1,[0,-1,0,0,0,0,0,1,1])),
    ((2,6,7,10),(1,[1,0,0,1,-1])),
    ((2,6,8,10),(-1,[0,-1,0,-1,0,1,0,1,1])),
    ((2,6,9,10),(-1,[0,-1,1,0,0,0,0,1,1])),
    ((2,7,8,10),(-1,[1,-2,0,-1,-1,1,1,2,3])),
    ((2,7,9,10),(-1,[-1,0,1,0,1,0,-1,0,-1])),
    ((2,8,9,10),(-1,[-1,0,1,0,1,1,-2,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_349 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history349) : False := by
  exact split_right H hh 2 choices349 (by decide +kernel)

private def choices346 : List Choice :=
  [
    ((0,1,2,8),(1,[2,1,0,0,-1,-1,1,1])),
    ((0,1,3,8),(1,[2,1,0,0,-1,-1])),
    ((0,1,4,8),(1,[2,1,0,0,-1,-1])),
    ((0,1,5,8),(1,[0,1,0,0,1,-1])),
    ((0,1,6,8),(0,[])),
    ((0,1,7,8),(0,[])),
    ((0,2,3,8),(1,[0,0,0,1,1,-1])),
    ((0,2,4,8),(1,[0,1,0,1,1,-1,0,-1])),
    ((0,2,5,8),(1,[1,1,0,1,0,-1,0,-1])),
    ((0,2,6,8),(0,[])),
    ((0,2,7,8),(-1,[-1,0,0,-1,0,1])),
    ((0,3,4,8),(0,[])),
    ((0,3,5,8),(0,[])),
    ((0,3,6,8),(0,[])),
    ((0,3,7,8),(-1,[-1,0,0,-1,0,1,1,1])),
    ((0,4,5,8),(0,[])),
    ((0,4,6,8),(0,[])),
    ((0,4,7,8),(-1,[-1,0,0,-1,0,1,1,2])),
    ((0,5,6,8),(-1,[-2,0,0,-1,1,1,1,2])),
    ((0,5,7,8),(-1,[-1,0,0,0,0,1,1,1])),
    ((0,6,7,8),(-1,[-1,1,0,0,0,1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_346 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history346) : False := by
  rcases split_left H hh 8 choices346 (by decide +kernel) with he | he | he | he | he | he | he | he | doneFalse
  · exact case_347 a H (add_fact he hh)
  · exact case_175 a H (carry_new hh he [(1,[0,0,1,1,0,-1]),(1,[-1,1,1,0,1,0,-1,0,-1]),(1,[1,0,-1,0,0,0,1]),(1,[1,-1,0,0,0,0,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,0,1,1,0,-1]),(1,[-1,2,1,0,2,-1,-1,0,-2]),(1,[1,-1,-1,0,-1,1,1,0,1]),(1,[1,-2,0,0,-1,1,1,0,1])] (by decide +kernel))
  · exact case_347 a H (carry_new hh he [(1,[1,0,-1,0,-1,0,0,1,1])] (by decide +kernel))
  · exact case_175 a H (carry_new hh he [(1,[0,0,1,1,0,-1]),(1,[-1,2,2,0,2,-1,-1,-1,-2]),(1,[1,-1,-2,0,-1,1,1,1,1]),(1,[1,-2,-1,0,-1,1,1,1,1])] (by decide +kernel))
  · exact case_348 a H (add_fact he hh)
  · exact case_348 a H (carry_new hh he [(1,[1,0,-1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_349 a H (add_fact he hh)
  · exact doneFalse

private def choices350 : List Choice :=
  [
    ((0,1,2,7),(1,[-1,-1,-1,0,0,2,1,1])),
    ((0,1,3,7),(1,[-1,0,0,0,2,-1,0,1])),
    ((0,1,4,7),(2,[1,2,-1,0,-1,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[0,0,0,1])),
    ((0,2,4,7),(1,[0,1,0,1,0,0,0,-1])),
    ((0,2,5,7),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((0,2,6,7),(-1,[-1,0,1,-1])),
    ((0,3,4,7),(0,[])),
    ((0,3,5,7),(-1,[-1,-1,1,-1,0,0,0,1])),
    ((0,3,6,7),(-1,[-1,0,1,-1,0,0,1,1])),
    ((0,4,5,7),(-1,[-1,-1,1,-1,0,0,1])),
    ((0,4,6,7),(-1,[-1,0,1,-1,0,0,1,2])),
    ((0,5,6,7),(-2,[-1,0,1,1,1,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_350 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history350) : False := by
  rcases split_left H hh 7 choices350 (by decide +kernel) with he | he | doneFalse
  · exact case_320 a H (carry_new hh he [(1,[-1,1,1,-1,1,-1,1,0,-1]),(1,[-1,1,1,0,0,-1,1]),(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_320 a H (carry_new hh he [(1,[-1,1,2,-1,2,-1,1,-1,-2]),(1,[-1,1,2,0,1,-1,1,-1,-1]),(1,[1,0,-2,0,-1,1,0,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices351 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((1,2,5,6),(0,[])),
    ((1,2,5,7),(1,[1,0,0,1,-1,0,0,-1])),
    ((1,2,6,7),(1,[1,0,0,1,-1,0,0,-1])),
    ((1,4,6,7),(-1,[-1,-1,0,-1,1,0,0,2])),
    ((1,2,5,8),(1,[1,0,0,1,0,-1,0,-1])),
    ((1,2,6,8),(1,[1,0,0,1,0,-1,0,-1])),
    ((1,2,7,8),(1,[1,0,0,1,0,-1,0,-1])),
    ((1,4,6,8),(1,[2,2,0,2,-1,-1,-1,-3])),
    ((1,4,7,8),(-1,[-1,-1,0,-1,0,1,0,2])),
    ((2,4,6,7),(0,[])),
    ((2,4,6,8),(1,[2,2,0,0,-1,-1,-1,-1])),
    ((2,4,7,8),(0,[])),
    ((2,4,6,9),(1,[1,2,1,0,-2,0,-1,-1])),
    ((2,4,7,9),(1,[1,2,1,0,-1,-1,-1,-1])),
    ((2,4,8,9),(-1,[0,-1,-1,0,1,0,0,1])),
    ((4,5,9,10),(1,[1]))]
set_option maxHeartbeats 4000000 in
private theorem case_351 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history351) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(2,9),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices351 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1])] (by decide +kernel))
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[-1,0,1,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[1,-1,-1,0,0,1,0,1,1])] (by decide +kernel))
  · exact case_242 a H (carry_new hh he [(1,[0,1,1,0,1,-1,0,0,-1]),(1,[1,-1,-1,0,0,0,1,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices342 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_342 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history342) : False := by
  rcases split_right H hh 4 choices342 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_343 a H (add_fact he hh)
  · exact case_344 a H (add_fact he hh)
  · exact case_345 a H (add_fact he hh)
  · exact case_346 a H (add_fact he hh)
  · exact case_350 a H (add_fact he hh)
  · exact case_346 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_351 a H (add_fact he hh)
  · exact doneFalse

private def choices353 : List Choice :=
  [
    ((3,4,5,10),(1,[3,1,0,-1,-1,-1])),
    ((3,4,6,10),(1,[3,1,1,-1,-2,-1])),
    ((3,4,7,10),(1,[2,1,1,-1,-1,-1])),
    ((3,4,8,10),(1,[1,1,1,-1,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[0,1,1,-1,1,-1])),
    ((3,5,7,10),(1,[0,1,1,-1,1,-1])),
    ((3,5,8,10),(1,[0,1,1,-1])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,7,10),(0,[])),
    ((3,6,8,10),(-1,[-1,0,-1,0,1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,-1,0,1,-1])),
    ((3,8,9,10),(-1,[0,-1,0,1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_353 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history353) : False := by
  rcases split_right H hh 3 choices353 (by decide +kernel) with he | he | doneFalse
  · exact case_262 a H (carry_new hh he [(1,[-1,1,0,0,1,0,0,0,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[-1,2,0,1,1,-1,-1,0,-1]),(1,[1,-2,0,-1,0,1,1,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_355 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history355) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,10,11,12,15,16] 0 ![(1,[]),(1,[]),(1,[2,-1,0,1,-1,-1,-1,0,3]),(1,[2,-1,0,1,-1,-1,-1,1,3]),(1,[2,-1,0,1,-1,-1,-1,1,4]),(1,[4,-2,0,2,-1,-2,-2,1,6]),(1,[6,-3,1,3,-2,-3,-3,1,9]),(1,[7,-3,1,3,-2,-4,-3,1,10]),(1,[8,-3,1,3,-2,-4,-4,1,11]),(1,[10,-4,2,5,-3,-6,-5,1,14]),(1,[11,-4,2,5,-3,-6,-5,1,15])]
    (by decide +kernel) (by decide +kernel)

private def choices354 : List Choice :=
  [
    ((3,4,5,10),(2,[3,4,-1,-4,-1,1])),
    ((3,4,6,10),(2,[3,2,-1,-2,-1,1])),
    ((3,4,7,10),(1,[1,1,0,-1])),
    ((3,4,8,10),(2,[1,2,1,-2,-1,1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[0,1,1,-1,1,-1])),
    ((3,5,7,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,8,10),(1,[0,1,1,-1])),
    ((3,5,9,10),(-1,[-1,0,1,0,0,-1])),
    ((3,6,7,10),(-1,[-1])),
    ((3,6,8,10),(-1,[-1])),
    ((3,6,9,10),(-2,[-1,2,1,-2,-1,-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,-1,0,1,-1])),
    ((3,8,9,10),(-1,[0,-1,0,1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_354 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history354) : False := by
  rcases split_right H hh 3 choices354 (by decide +kernel) with he | doneFalse
  · exact case_355 a H (add_fact he hh)
  · exact doneFalse

private def choices356 : List Choice :=
  [
    ((3,4,5,10),(1,[-1,1,1,-1,2,-1])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,-1])),
    ((3,5,6,10),(1,[0,1,1,-1,1,-1])),
    ((3,5,7,10),(1,[0,1,1,-1,1,-1])),
    ((3,5,8,10),(1,[0,1,1,-1])),
    ((3,5,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,6,7,10),(1,[2,1,0,-1,0,-1])),
    ((3,6,8,10),(1,[1,1,1,0,-1,0,0,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_356 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history356) : False := by
  exact split_right H hh 3 choices356 (by decide +kernel)

private def choices352 : List Choice :=
  [
    ((4,5,6,10),(1,[1,1,-1,1,-1])),
    ((4,5,7,10),(1,[1,1,-1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_352 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history352) : False := by
  rcases split_right H hh 4 choices352 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_353 a H (add_fact he hh)
  · exact case_354 a H (add_fact he hh)
  · exact case_353 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_356 a H (add_fact he hh)
  · exact doneFalse

private def choices359 : List Choice :=
  [
    ((0,1,2,7),(2,[1,3,2,-1,-2,-1,1,4,4])),
    ((0,1,3,7),(2,[1,3,2,-1,-2,-1,1,2,4])),
    ((0,1,4,7),(2,[1,3,2,-1,-2,-1,1,2,2])),
    ((0,1,5,7),(2,[1,1,2,-1,-2,-1,1,2,2])),
    ((0,1,6,7),(-1,[-1,-1,0,1])),
    ((0,2,3,7),(2,[1,1,2,-1,0,-1,1,2,2])),
    ((0,2,4,7),(2,[1,1,2,-1,0,-1,1,2])),
    ((0,2,5,7),(1,[0,-1,1,0,0,0,0,1])),
    ((0,2,6,7),(-2,[-1,1,0,1,-2,1,-1,0,2])),
    ((0,3,4,7),(1,[0,0,1])),
    ((0,3,5,7),(-1,[-1,0,-1,1])),
    ((0,3,6,7),(-2,[-1,1,0,1,-2,1,-1,2,2])),
    ((0,4,5,7),(-2,[-1,1,-2,1,0,1,-1,0,2])),
    ((0,4,6,7),(-2,[-1,1,0,1,-2,1,-1,2,4])),
    ((0,5,6,7),(-2,[-1,3,0,1,-2,1,-1,2,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_359 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history359) : False := by
  exact split_left H hh 7 choices359 (by decide +kernel)

private def choices360 : List Choice :=
  [
    ((3,4,5,10),(1,[-1,-1,1,1,-1,2,-1,1])),
    ((3,4,6,10),(1,[3,3,4,1,-4,-2,-1,4,3])),
    ((3,4,7,10),(1,[2,2,3,1,-3,-1,-1,3,2])),
    ((3,4,8,10),(1,[1,1,0,1,0,-1,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,0,0,-1])),
    ((3,5,6,10),(1,[0,-1,1,1,-1,1,-1,1])),
    ((3,5,7,10),(1,[2,1,0,1,0,-1,-1,0,-1])),
    ((3,5,8,10),(1,[0,-1,1,1,-1,0,0,1])),
    ((3,5,9,10),(1,[1,0,1,0,-1])),
    ((3,6,7,10),(1,[2,1,0,1,0,-1,-1,0,-1])),
    ((3,6,8,10),(1,[1,0,1,1,-1,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,1,0,-1,0,0,0,0,1])),
    ((3,7,9,10),(-1,[0,1,-1,0,1,-1,0,-1])),
    ((3,8,9,10),(-1,[1,2,2,0,-2,-1,-1,2,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_360 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history360) : False := by
  exact split_right H hh 3 choices360 (by decide +kernel)

private def choices358 : List Choice :=
  [
    ((4,5,6,10),(1,[-2,1,1,0,1,-1,1])),
    ((4,5,7,10),(1,[-2,1,1,0,1,-1,1])),
    ((4,5,8,10),(1,[-2,1,1,0,0,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[1,1,0,-1,-1,0,1,1])),
    ((4,8,9,10),(-1,[1,1,0,-1,0,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_358 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history358) : False := by
  rcases split_right H hh 4 choices358 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_262 a H (carry_new hh he [(1,[0,-1,0,0,1]),(1,[0,-1,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_359 a H (add_fact he hh)
  · exact case_262 a H (carry_new hh he [(1,[0,-1,0,0,1]),(1,[1,0,0,-1,0,1]),(1,[0,-1,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_360 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_362 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history362) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,7,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,1,1,-2,-1,0,1,2]),(1,[-1,0,1,1,-2,-1,0,2,2]),(1,[-1,0,1,1,-2,-1,0,2,3]),(1,[-2,0,2,2,-3,-2,0,3,4]),(1,[-2,0,3,2,-4,-2,0,4,5]),(1,[-2,1,3,2,-4,-2,0,4,5]),(1,[-2,2,3,2,-4,-1,-1,4,5]),(1,[-2,2,4,3,-5,-2,-1,5,6]),(1,[-2,3,4,3,-5,-1,-1,5,6])]
    (by decide +kernel) (by decide +kernel)

private def choices361 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[0,1,0,-1,0,0,0,1])),
    ((1,2,7,8),(0,[])),
    ((1,6,7,8),(-1,[-1,1,0,0,-1,1,2,1])),
    ((2,6,7,8),(-1,[-1,1,0,0,-1,1,2,1])),
    ((3,6,7,8),(-1,[-1,0,0,1,-1,1])),
    ((3,4,8,9),(1,[0,1,1,-1,-1])),
    ((3,5,8,9),(0,[])),
    ((3,6,7,9),(-1,[-1,0,-1,1,0,1])),
    ((4,6,7,8),(-1,[-1,1,0,0,-1,1])),
    ((4,5,8,9),(0,[])),
    ((4,6,7,9),(0,[])),
    ((5,6,7,8),(-1,[-1,1,0,-1,-1,1,0,1])),
    ((5,6,7,9),(1,[0,0,1,0,0,-1])),
    ((5,6,7,10),(1,[0,0,1,0,1,-1])),
    ((5,6,9,10),(-1,[-1,1,0,-1,-1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_361 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history361) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(1,8),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,7),(6,9),(6,10),(7,10),(8,10),(9,10)] choices361 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_262 a H (carry_new hh he [(1,[-1,0,0,0,1]),(1,[-1,1,0,0,0,1]),(1,[-1,0,1,0,0,0,0,1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[1,-1,0,0,0,-1,1,0,1]),(1,[1,0,0,0,-1,0,1,0,1]),(1,[1,-1,1,0,-1,-1,1,1,1]),(1,[-1,1,0,0,1,1,-1,0,-1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[1,0,-1,-1,2,1,0,-1]),(1,[1,1,-1,-1,1,2,0,-1]),(1,[1,0,0,-1,1,1]),(1,[-1,0,1,1,-1,-1,0,1])] (by decide +kernel))
  · exact case_362 a H (add_fact he hh)
  · exact case_262 a H (carry_new hh he [(1,[1,-1,0,-1,1,0,1]),(1,[1,0,0,-1,0,1,1]),(1,[1,-1,1,-1,0,0,1,1]),(1,[-1,1,0,1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices363 : List Choice :=
  [
    ((3,4,5,10),(1,[0,2,1,-2,1,-1,2,1])),
    ((3,4,6,10),(1,[0,1,1,-1,1,-1])),
    ((3,4,7,10),(1,[0,1,1,-1,1,-1])),
    ((3,4,8,10),(1,[0,1,1,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[1,1,1,-1,0,-1])),
    ((3,5,7,10),(1,[1,1,1,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,1,-1,-1])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,7,10),(0,[])),
    ((3,6,8,10),(-1,[-1,0,-1,0,1])),
    ((3,6,9,10),(-1,[-1,1,0,-1,0,0,1,2])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,1,0,0,-1,0,1,1])),
    ((3,8,9,10),(-1,[1,1,0,1,-1,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_363 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history363) : False := by
  rcases split_right H hh 3 choices363 (by decide +kernel) with he | he | doneFalse
  · exact case_262 a H (carry_new hh he [(1,[-1,1,0,0,1,0,0,0,-1]),(1,[-1,1,1,0,0,0,0,1,-1]),(1,[1,-1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_262 a H (carry_new hh he [(1,[-1,2,0,1,1,-1,-1,0,-1]),(1,[-1,2,1,1,0,-1,-1,1,-1]),(1,[1,-2,0,-1,0,1,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices364 : List Choice :=
  [
    ((3,4,5,10),(1,[0,2,1,-2,1,-1,2,1])),
    ((3,4,6,10),(1,[0,1,1,-1,1,-1])),
    ((3,4,7,10),(1,[0,1,1,-1,1,-1])),
    ((3,4,8,10),(1,[0,1,1,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,6,10),(1,[1,2,1,-2,0,-1,2,1])),
    ((3,5,7,10),(1,[1,2,1,-2,0,-1,2,1])),
    ((3,5,8,10),(1,[1,2,1,-2,-1,0,2,1])),
    ((3,5,9,10),(1,[1,1,0,-1])),
    ((3,6,7,10),(1,[1,1,1,-1,0,-1])),
    ((3,6,8,10),(1,[1,1,1,-1,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_364 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history364) : False := by
  exact split_right H hh 3 choices364 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_366 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history366) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,5,7,9,11,13,15] 0 ![(1,[]),(1,[]),(1,[1,0,0,0,-1,0,0,0,1]),(1,[1,0,0,0,-1,0,0,1,1]),(1,[1,0,0,0,-1,0,0,1,2]),(1,[2,0,0,0,-1,0,0,1,2]),(1,[2,0,1,0,-2,0,0,2,3]),(1,[2,1,2,0,-3,-1,0,3,4]),(1,[2,2,3,0,-4,-1,-1,4,5]),(1,[2,2,4,1,-5,-2,-1,5,6]),(1,[2,3,5,1,-6,-2,-1,6,7])]
    (by decide +kernel) (by decide +kernel)

private def choices365 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[1,2,0,-1,-1,0,2,1])),
    ((0,1,5,7),(1,[1,2,0,-2,-1,0,2,2])),
    ((0,1,6,7),(1,[1,1,0,-1,-1,0,0,1])),
    ((0,1,4,8),(1,[2,3,0,-2,-1,-1,3,2])),
    ((0,1,5,8),(1,[2,3,0,-3,-1,-1,3,3])),
    ((0,1,6,8),(1,[2,2,0,-2,-1,-1,2,2])),
    ((0,1,7,8),(1,[1,1,0,-1,0,-1,0,1])),
    ((0,2,7,8),(0,[])),
    ((0,3,7,8),(-1,[-1,-1,0,0,0,1])),
    ((2,3,7,8),(1,[1,1,0,-1,0,-1])),
    ((2,3,7,9),(1,[1,2,1,-2,-1,-1,1,2])),
    ((2,3,8,9),(1,[0,1,1,-1,-1])),
    ((3,4,9,10),(1,[1,1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_365 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history365) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,4),(1,5),(1,6),(1,7),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(3,10),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices365 (by decide +kernel) with he | he | doneFalse
  · exact case_366 a H (add_fact he hh)
  · exact case_366 a H (carry_new hh he [(1,[-1,1,1,0,0,0,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices357 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,1,4,6),(1,[1])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(1,[1,0,-1,0,0,0,1])),
    ((0,1,6,7),(0,[])),
    ((3,4,7,8),(0,[])),
    ((3,4,7,9),(1,[1,1,-1,0,-1])),
    ((3,4,8,9),(1,[1,1,-1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_357 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history357) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,7),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices357 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_358 a H (add_fact he hh)
  · exact case_361 a H (add_fact he hh)
  · exact case_361 a H (carry_new hh he [(1,[1,0,0,0,-1,1,0,1])] (by decide +kernel))
  · exact case_363 a H (add_fact he hh)
  · exact case_364 a H (add_fact he hh)
  · exact case_365 a H (add_fact he hh)
  · exact doneFalse

private def choices368 : List Choice :=
  [
    ((4,5,6,10),(1,[0,1,1,-1,1,-1,1,1])),
    ((4,5,7,10),(1,[0,1,1,-1,1,-1,1,1])),
    ((4,5,8,10),(1,[0,1,1,-1,0,0,1,1])),
    ((4,5,9,10),(1,[1,1,0,-1,0,0,1,1])),
    ((4,6,7,10),(1,[2,1,0,-1,0,-1,1,1])),
    ((4,6,8,10),(1,[1,1,1,-1,-1,0,1,1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[1,0,0,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_368 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history368) : False := by
  exact split_right H hh 4 choices368 (by decide +kernel)

private def choices367 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,3,4,5),(-1,[0,0,-1,0,0,1,1])),
    ((1,3,4,5),(-1,[0,0,-1,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,3,4,6),(1,[1])),
    ((1,3,5,6),(1,[1])),
    ((2,3,4,5),(0,[])),
    ((2,3,4,6),(1,[1,0,-1])),
    ((2,3,5,6),(1,[1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,5,6,9),(1,[1,1,-1,0,-1])),
    ((3,5,7,9),(1,[1,1,-1,0,-1])),
    ((3,5,8,9),(1,[1,1,-1,-1])),
    ((4,5,6,9),(1,[1,1,-1,0,-1,1,1])),
    ((4,5,7,9),(1,[1,1,-1,0,-1,1,1])),
    ((4,5,8,9),(1,[1,1,-1,-1,0,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_367 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history367) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(3,9),(4,6),(4,9),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices367 (by decide +kernel) with he | he | he | doneFalse
  · exact case_267 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact case_267 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,-1]),(1,[1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_368 a H (add_fact he hh)
  · exact doneFalse

private def choices369 : List Choice :=
  [
    ((0,1,4,5),(0,[])),
    ((0,3,4,5),(-1,[0,0,-1,0,0,1,1])),
    ((0,1,4,6),(1,[1,0,1,0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,4,6),(1,[1])),
    ((0,3,5,6),(1,[1])),
    ((1,3,4,5),(-1,[0,0,-1,0,0,0,1])),
    ((1,3,4,6),(1,[1,0,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,4,6),(1,[1,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,4,7),(1,[1,0,1])),
    ((2,3,5,7),(1,[1,0,0,0,0,0,1])),
    ((2,3,4,9),(1,[2,1,1,0,-1,1,1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1,2])),
    ((2,3,7,9),(1,[1,1,0,0,-1,0,1])),
    ((2,4,7,9),(1,[1,1,0,0,-1])),
    ((2,4,8,9),(1,[1,1,0,-1])),
    ((2,5,8,9),(1,[1,1,-1,-1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,1])),
    ((3,4,8,9),(1,[1,1,0,-1,0,1])),
    ((3,5,8,9),(1,[1,1,-1,-1,0,1,1])),
    ((3,4,7,10),(1,[1,1,0,1,-1,1])),
    ((3,4,8,10),(1,[1,1,0,0,0,1])),
    ((3,5,8,10),(1,[1,1,-1,0,0,1,1])),
    ((4,5,8,10),(1,[1,1,-1,0,0,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_369 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history369) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,6),(2,7),(2,9),(3,4),(3,5),(3,7),(3,9),(3,10),(4,7),(4,8),(4,10),(5,8),(5,10),(6,10),(7,10),(8,10),(9,10)] choices369 (by decide +kernel) with he | doneFalse
  · exact case_272 a H (carry_new hh he [(1,[0,0,0,1,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices334 : List Choice :=
  [
    ((0,1,2,6),(1,[0,1])),
    ((0,1,3,6),(1,[0,1])),
    ((0,1,4,6),(0,[])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(0,[])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_334 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history334) : False := by
  rcases split_left H hh 6 choices334 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_335 a H (add_fact he hh)
  · exact case_342 a H (add_fact he hh)
  · exact case_342 a H (carry_new hh he [(1,[1,0,-1,0,0,0,1])] (by decide +kernel))
  · exact case_352 a H (add_fact he hh)
  · exact case_357 a H (add_fact he hh)
  · exact case_367 a H (add_fact he hh)
  · exact case_369 a H (add_fact he hh)
  · exact doneFalse

private def choices274 : List Choice :=
  [
    ((5,6,7,10),(0,[])),
    ((5,6,8,10),(0,[])),
    ((5,6,9,10),(0,[])),
    ((5,7,8,10),(0,[])),
    ((5,7,9,10),(-1,[0,-1])),
    ((5,8,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_274 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history274) : False := by
  rcases split_right H hh 5 choices274 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_275 a H (add_fact he hh)
  · exact case_287 a H (add_fact he hh)
  · exact case_306 a H (add_fact he hh)
  · exact case_334 a H (add_fact he hh)
  · exact doneFalse

private def choices372 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,8),(1,[1,-1,2])),
    ((0,1,5,8),(1,[1,-1,1])),
    ((0,2,5,8),(1,[1,-1,1])),
    ((0,2,6,8),(-1,[-1,0,-1])),
    ((0,2,7,8),(-1,[-1,0,-1,1])),
    ((0,5,7,8),(-1,[-1,1,0,-1,1,1,1])),
    ((0,1,4,9),(1,[0,1,1,-1])),
    ((0,1,5,9),(1,[1,-1,1])),
    ((0,2,5,9),(1,[1,-1,1])),
    ((0,2,6,9),(-1,[-1,0,-1])),
    ((0,2,7,9),(-1,[-1,0,-1,1])),
    ((0,2,8,9),(-1,[-1,0,-1,2,-1])),
    ((0,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((0,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((0,6,8,9),(-1,[0,-1,1,0,1,1,1])),
    ((2,5,7,8),(-1,[-1,0,0,1,0,1,1])),
    ((2,5,7,9),(-1,[-1,0,0,1,0,1,1])),
    ((2,5,8,9),(-1,[-1,0,0,2,-1,1,1])),
    ((2,6,8,9),(-1,[0,-1,0,0,1,1,1])),
    ((2,5,7,10),(-1,[-1,0,0,0,0,1,1])),
    ((2,5,8,10),(-1,[-1,0,0,1,-1,1,1])),
    ((2,5,9,10),(-1,[-1,1,0,-1,0,1,1])),
    ((2,6,8,10),(-1,[0,-1,0,0,0,1,1])),
    ((3,5,7,10),(-1,[-1])),
    ((3,5,8,10),(-1,[-1,0,0,1,-1])),
    ((3,5,9,10),(-1,[-1,1,0,-1])),
    ((3,6,8,10),(-1,[0,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,1,-1])),
    ((4,5,9,10),(-1,[-1,1,0,-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_372 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history372) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(0,9),(1,4),(1,5),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,10),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices372 (by decide +kernel)

private def choices373 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,-1,1])),
    ((0,1,4,7),(1,[0,0,1])),
    ((0,1,5,7),(1,[1,-1,1])),
    ((0,2,6,7),(-1,[-1,0,-1,1])),
    ((0,1,4,8),(1,[0,0,1,1,-1])),
    ((0,1,5,8),(1,[1,-1,1,1,-1])),
    ((0,2,6,8),(-1,[-1,0,-1,1])),
    ((0,2,7,8),(-1,[-1,0,-1])),
    ((2,5,8,9),(-1,[-1,0,0,0,1,1,1])),
    ((2,6,8,9),(-1,[0,-1,0,0,1,1,1])),
    ((2,5,8,10),(-1,[-1,0,0,0,0,1,1])),
    ((2,5,9,10),(-1,[-1,0,0,0,0,1,1])),
    ((2,6,8,10),(-1,[0,-1,0,0,0,1,1])),
    ((2,6,9,10),(-2,[1,-2,0,0,-1,2,2])),
    ((3,5,8,10),(-1,[-1])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,8,10),(-1,[0,-1])),
    ((3,6,9,10),(-2,[1,-2,0,0,-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-2,[1,-2,0,0,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_373 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history373) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,4),(1,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,10),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices373 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_376 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history376) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[1,-3,0,0,1,0,0,2,4]),(1,[2,-3,-1,1,0,-1,1,3,4]),(1,[3,-3,-2,2,-1,-1,1,4,4]),(1,[2,-4,0,1,1,-1,0,3,5]),(1,[3,-4,-1,2,0,-1,1,4,5])]
    (by decide +kernel) (by decide +kernel)

private def choices375 : List Choice :=
  [
    ((0,1,2,6),(1,[-1,0,0,1,0,0,1,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,0,1])),
    ((0,1,5,6),(1,[0,1,-1,1])),
    ((0,2,3,6),(1,[0,0,0,1])),
    ((0,2,4,6),(1,[0,0,0,1])),
    ((0,2,5,6),(1,[0,1,-1,1])),
    ((0,3,4,6),(1,[0,1,-1,2,0,0,-1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(-1,[1,-2,1,-2,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_375 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history375) : False := by
  rcases split_left H hh 6 choices375 (by decide +kernel) with he | doneFalse
  · exact case_376 a H (add_fact he hh)
  · exact doneFalse

private def choices374 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,0,1,0,0,0,1])),
    ((1,2,5,6),(1,[1,-1,1])),
    ((1,3,5,6),(1,[1,-1,1,0,0,-1])),
    ((1,2,3,7),(1,[0,0,1,0,0,0,1])),
    ((1,2,5,7),(1,[1,-1,1,1,-1])),
    ((1,3,5,7),(1,[1,-1,1,1,-1,-1])),
    ((1,3,6,7),(-1,[-1,0,-1,1,0,1])),
    ((1,4,6,7),(-1,[-1,0,-1,1,0,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,0,1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_374 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history374) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),(3,5),(3,6),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices374 (by decide +kernel) with he | doneFalse
  · exact case_375 a H (add_fact he hh)
  · exact doneFalse

private def choices378 : List Choice :=
  [
    ((3,4,5,10),(1,[0,1,1,1,-1,0,0,-1])),
    ((3,4,6,10),(1,[0,1,1,1,-1,0,0,-1])),
    ((3,4,7,10),(1,[1,0,1,0,0,0,1])),
    ((3,4,8,10),(1,[0,1,0,1,0,0,0,-1])),
    ((3,4,9,10),(1,[0,1,0,1,0,0,0,-1])),
    ((3,5,6,10),(1,[1,0,1,-1])),
    ((3,5,7,10),(1,[1,0,1,-1])),
    ((3,5,8,10),(-1,[-1,1,-1,2,0,-1,-1])),
    ((3,5,9,10),(-1,[0,-1])),
    ((3,6,7,10),(-1,[0,0,-1])),
    ((3,6,8,10),(-1,[0,1,-1,0,0,-1])),
    ((3,6,9,10),(-1,[0,-1])),
    ((3,7,8,10),(-1,[0,2,-1,0,-1,-1])),
    ((3,7,9,10),(-1,[1,0,0,1,-1,0,1,2])),
    ((3,8,9,10),(-1,[-1,1,0,2,-1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_378 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history378) : False := by
  exact split_right H hh 3 choices378 (by decide +kernel)

private def choices377 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,-1,1])),
    ((0,2,3,6),(1,[0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,-1,1])),
    ((0,3,4,6),(1,[1,-1,2,0,0,-1])),
    ((0,3,5,6),(1,[2,-1,2,0,-1,-1])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_377 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history377) : False := by
  rcases split_left H hh 6 choices377 (by decide +kernel) with he | doneFalse
  · exact case_378 a H (add_fact he hh)
  · exact doneFalse

private def choices371 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1,0,1,-1])),
    ((4,7,9,10),(-1,[0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_371 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history371) : False := by
  rcases split_right H hh 4 choices371 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_372 a H (add_fact he hh)
  · exact case_373 a H (add_fact he hh)
  · exact case_374 a H (add_fact he hh)
  · exact case_377 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_382 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history382) : False := by
  exact finish_shape H _ hh
    ![0,2,3,5,7,10,12,13,14,15,16] 6 ![(1,[]),(1,[-1,0,0,0,0,1,-1]),(1,[-1,-1,1,0,0,1,-1]),(1,[-2,-1,1,0,0,2,-2,1]),(1,[-3,-1,1,0,0,3,-3,1,1]),(1,[-4,-2,2,0,1,4,-4,1,1]),(1,[-5,-2,3,0,1,5,-5,1,1]),(1,[-5,-2,3,0,1,5,-5,1,1]),(1,[-5,-2,3,0,1,6,-6,1,1]),(1,[-6,-2,4,1,1,6,-7,1,1]),(1,[-6,-2,4,1,1,7,-7,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices381 : List Choice :=
  [
    ((0,1,2,8),(1,[2,-1,0,-2,1,-1,1,1])),
    ((0,1,3,8),(1,[1,0,0,-1,0,0,0,1])),
    ((0,1,4,8),(1,[0,1,0,0,1,-1])),
    ((0,1,5,8),(1,[0,1,0,0,1,-1])),
    ((0,1,6,8),(0,[])),
    ((0,1,7,8),(-1,[0,-1,-1,0,0,1])),
    ((0,2,3,8),(1,[2,-1,0,-1,1,-1,0,1])),
    ((0,2,4,8),(1,[1])),
    ((0,2,5,8),(1,[1])),
    ((0,2,6,8),(-1,[-1,0,-1,0,0,1])),
    ((0,2,7,8),(-1,[-1,0,0,0,-1,1])),
    ((0,3,4,8),(1,[0,1,0,1,1,-1,-1])),
    ((0,3,5,8),(-1,[-1,-1,-1,0,0,1,1])),
    ((0,3,6,8),(-1,[-1,0,-1,0,0,1])),
    ((0,3,7,8),(-1,[-1,1,0,0,-1,1,1])),
    ((0,4,5,8),(-1,[-1,-1,-1,0,0,1,0,1])),
    ((0,4,6,8),(-1,[-1,0,-1,0,0,1,1,1])),
    ((0,4,7,8),(-1,[-1,1,0,0,-1,1,1,1])),
    ((0,5,6,8),(-1,[-2,2,0,1,-1,1,1,1])),
    ((0,5,7,8),(-1,[-1,1,0,0,-1,1,1,1])),
    ((0,6,7,8),(-1,[-1,2,0,0,-1,1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_381 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history381) : False := by
  rcases split_left H hh 8 choices381 (by decide +kernel) with he | doneFalse
  · exact case_382 a H (add_fact he hh)
  · exact doneFalse

private def choices380 : List Choice :=
  [
    ((0,1,2,7),(1,[1,0,0,0,0,1,1])),
    ((0,1,3,7),(1,[1])),
    ((0,1,4,7),(1,[1])),
    ((0,1,5,7),(1,[1])),
    ((0,1,6,7),(-1,[-1,-1,0,1])),
    ((0,2,3,7),(1,[1,0,1,0,0,0,1])),
    ((0,2,4,7),(1,[0,0,1])),
    ((0,2,5,7),(0,[])),
    ((0,2,6,7),(-1,[-1,-1,0,1])),
    ((0,3,4,7),(1,[1,0,1,0,0,-1])),
    ((0,3,5,7),(-1,[-2,-1,0,1,0,1])),
    ((0,3,6,7),(-1,[-1,-1,0,1])),
    ((0,4,5,7),(-1,[-2,-1,0,1,0,0,1])),
    ((0,4,6,7),(-1,[-1,-1,0,1,0,1,1])),
    ((0,5,6,7),(-1,[-1,-1,-1,1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_380 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history380) : False := by
  rcases split_left H hh 7 choices380 (by decide +kernel) with he | doneFalse
  · exact case_381 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_385 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history385) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[0,-3,1,0,1,0,0,1,4]),(1,[1,-3,1,0,1,0,0,1,4]),(1,[2,-3,1,0,1,1,-1,1,4]),(1,[1,-4,2,1,1,0,-1,1,5]),(1,[2,-4,2,1,1,1,-1,1,5])]
    (by decide +kernel) (by decide +kernel)

private def choices384 : List Choice :=
  [
    ((0,1,2,7),(1,[-2,1,0,1,0,0,1,3])),
    ((0,1,3,7),(1,[0,1,0,-1,0,0,0,1])),
    ((0,1,4,7),(1,[-2,1,0,1,0,0,0,2])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(0,[])),
    ((0,2,3,7),(1,[-1,1,0,1,0,0,0,2])),
    ((0,2,4,7),(1,[0,1])),
    ((0,2,5,7),(1,[0,1])),
    ((0,2,6,7),(-1,[0,-1,-1,0,1])),
    ((0,3,4,7),(1,[0,1,0,1,0,0,-1])),
    ((0,3,5,7),(0,[])),
    ((0,3,6,7),(-1,[0,-1,-1,0,1])),
    ((0,4,5,7),(-1,[1,-2,-1,0,1,0,1])),
    ((0,4,6,7),(-1,[0,-1,-1,0,1,0,1,1])),
    ((0,5,6,7),(-1,[1,-1,-1,-1,1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_384 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history384) : False := by
  rcases split_left H hh 7 choices384 (by decide +kernel) with he | he | doneFalse
  · exact case_385 a H (add_fact he hh)
  · exact case_385 a H (carry_new hh he [(1,[1,0,-1,0,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices386 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(1,[0,1])),
    ((0,2,3,6),(1,[0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,1,0,0,0,0,0,1])),
    ((1,2,3,7),(1,[1,1,0,0,0,0,0,2])),
    ((1,2,3,8),(1,[2,1,0,0,1,-1,0,3])),
    ((1,2,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((4,5,9,10),(-1,[0,-1,-1,1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_386 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history386) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices386 (by decide +kernel) with he | he | he | doneFalse
  · exact case_385 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_385 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,0,1]),(1,[1,-1,0,0,0,-1,1])] (by decide +kernel))
  · exact case_385 a H (carry_new hh he [(1,[0,1,0,0,0,0,0,0,1]),(1,[-1,-1,1,1,0,-1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices387 : List Choice :=
  [
    ((3,4,5,10),(1,[-1,3,2,0,0,-1,0,-1])),
    ((3,4,6,10),(1,[-1,2,2,0,0,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[-1,2,2,-1,0,-1,0,-1])),
    ((3,5,7,10),(0,[])),
    ((3,5,8,10),(-1,[0,-1,-1,1])),
    ((3,5,9,10),(-1,[0,-1,-1,1])),
    ((3,6,7,10),(-1,[0,-1,-2,1,0,1])),
    ((3,6,8,10),(-1,[0,0,-1])),
    ((3,6,9,10),(-2,[1,1,-1,-1,-1])),
    ((3,7,8,10),(-2,[-1,1,-1,-1,-1])),
    ((3,7,9,10),(-1,[0,1,0,-1,-1])),
    ((3,8,9,10),(-2,[-1,3,1,-3,-1,-2]))]
set_option maxHeartbeats 4000000 in
private theorem case_387 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history387) : False := by
  rcases split_right H hh 3 choices387 (by decide +kernel) with he | he | doneFalse
  · exact case_385 a H (carry_new hh he [(1,[1,0,0,0,0,-1,0,0,1]),(1,[-2,-1,1,1,0,1,0,0,-1])] (by decide +kernel))
  · exact case_385 a H (carry_new hh he [(1,[1,0,-1,-1,1,-1,1,0,1]),(1,[-2,-1,3,3,-2,1,-2,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices383 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((1,2,3,4),(0,[])),
    ((2,3,4,5),(1,[0,0,1,0,0,-1])),
    ((3,4,5,6),(1,[1,0,0,0,0,0,-1])),
    ((3,4,5,7),(1,[1,0,0,0,0,0,-1])),
    ((3,4,6,7),(0,[])),
    ((4,5,7,8),(-1,[-1,-1,1,0,1])),
    ((5,6,8,9),(-1,[0,-1])),
    ((5,7,8,9),(-1,[0,-1,0,1])),
    ((6,7,8,9),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_383 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history383) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)] choices383 (by decide +kernel) with he | he | he | doneFalse
  · exact case_384 a H (add_fact he hh)
  · exact case_386 a H (add_fact he hh)
  · exact case_387 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_390 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history390) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,9,11,13,14,16] 0 ![(1,[]),(1,[]),(1,[1,-1,0,0,-1,0,0,1,1]),(1,[1,-1,0,0,-1,0,0,2,1]),(1,[1,-1,0,0,-1,0,0,2,2]),(1,[2,-2,0,0,-1,0,0,3,3]),(1,[3,-3,1,0,-2,0,0,5,4]),(1,[4,-3,1,0,-2,-1,0,6,5]),(1,[5,-3,1,0,-2,-1,-1,7,6]),(1,[5,-4,2,1,-3,-1,-1,8,6]),(1,[6,-4,2,1,-3,-1,-1,9,7])]
    (by decide +kernel) (by decide +kernel)

private def choices389 : List Choice :=
  [
    ((2,3,4,10),(1,[3,1,0,-1,-1,-1])),
    ((2,3,5,10),(1,[3,1,0,-1,-1,-1])),
    ((2,3,6,10),(1,[2,1,1,-1,-1,-1])),
    ((2,3,7,10),(1,[1,1,1,-1,0,-1])),
    ((2,3,8,10),(1,[0,1,1])),
    ((2,3,9,10),(1,[1,0,0,1,0,0,-1])),
    ((2,4,5,10),(1,[2,2,1,-2,-1,-1,1,-1])),
    ((2,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((2,4,7,10),(1,[0,1,1,0,0,0,0,-1])),
    ((2,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((2,4,9,10),(0,[])),
    ((2,5,6,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((2,5,7,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((2,5,8,10),(-1,[0,-1,-1,1])),
    ((2,5,9,10),(-1,[-1,0,0,0,0,0,1,1])),
    ((2,6,7,10),(-1,[-1,0,-1,0,0,1,1,1])),
    ((2,6,8,10),(-1,[0,0,-1,0,0,0,1,1])),
    ((2,6,9,10),(-1,[-1,0,0,0,0,0,1,1])),
    ((2,7,8,10),(-1,[1,0,-1,0,-1,0,1,1])),
    ((2,7,9,10),(-1,[0,-1,0,1,-1])),
    ((2,8,9,10),(-1,[1,-2,0,2,-1,-1,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_389 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history389) : False := by
  rcases split_right H hh 2 choices389 (by decide +kernel) with he | doneFalse
  · exact case_390 a H (add_fact he hh)
  · exact doneFalse

private def choices388 : List Choice :=
  [
    ((4,5,6,10),(1,[1,1,-1,1,-1])),
    ((4,5,7,10),(1,[1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_388 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history388) : False := by
  rcases split_right H hh 4 choices388 (by decide +kernel) with he | he | doneFalse
  · exact case_389 a H (add_fact he hh)
  · exact case_389 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices391 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,5,9),(1,[2,1,0,0,-1,2,2])),
    ((1,2,6,9),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,9),(1,[1,1,0,0,-1,0,1])),
    ((1,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((1,4,6,9),(1,[1,1,0,0,-1])),
    ((1,4,7,9),(1,[1,1,0,0,-1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1,2])),
    ((2,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((2,4,6,9),(1,[1,1,0,0,-1])),
    ((2,4,7,9),(1,[1,1,0,0,-1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_391 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history391) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,9),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,7),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices391 (by decide +kernel)

private def choices379 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_379 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history379) : False := by
  rcases split_left H hh 6 choices379 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_380 a H (add_fact he hh)
  · exact case_383 a H (add_fact he hh)
  · exact case_380 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_388 a H (add_fact he hh)
  · exact case_391 a H (add_fact he hh)
  · exact doneFalse

private def choices394 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,4),(-1,[-1,2,2,-1,0,-1,0,-1])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,0,1])),
    ((1,2,6,7),(-1,[-1,1,1,-1])),
    ((1,2,3,8),(1,[0,3,2,1,-1,-1,0,1])),
    ((1,2,6,8),(-1,[-1,1,1,-1])),
    ((1,2,7,8),(-1,[-1,1,1,-1])),
    ((1,5,7,8),(-1,[0,-1,-1,-1,0,1,1,1])),
    ((2,5,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((3,5,7,8),(-1,[0,-1,-1,0,0,1,0,1])),
    ((4,5,7,8),(-1,[-1,0,0,0,1])),
    ((4,5,7,9),(-1,[-1,0,0,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,2,-1])),
    ((4,6,8,9),(-1,[-1,0,3,0,-1,-1])),
    ((4,5,7,10),(-1,[-1])),
    ((4,5,8,10),(-1,[-1,0,0,0,1,-1])),
    ((4,6,8,10),(-1,[-1,0,2,0,-1,-1])),
    ((5,6,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_394 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history394) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,8),(4,8),(4,9),(4,10),(5,7),(5,8),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices394 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_396 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history396) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,8,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,2,2,0,-1,-1]),(1,[-1,0,2,2,0,-1,-1,1]),(1,[-1,0,2,2,0,-1,-1,1,1]),(1,[-2,0,4,4,1,-2,-2,1,1]),(1,[-2,0,5,4,1,-2,-2,1,1]),(1,[-2,0,6,5,1,-3,-2,1,1]),(1,[-2,0,7,6,1,-3,-3,1,1]),(1,[-3,1,7,6,2,-4,-3,1,1]),(1,[-3,1,8,7,2,-4,-3,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices395 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,4),(-1,[-1,2,2,-1,0,-1,0,-1])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,0,1])),
    ((1,2,6,7),(-1,[-1,1,1,-1,1,-1])),
    ((1,2,3,8),(1,[0,3,2,1,-1,-1,0,1])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(-1,[-1,1,1,-1])),
    ((3,4,8,9),(0,[])),
    ((3,5,8,9),(-1,[-1,2,2,0,0,-1,0,1])),
    ((3,6,8,9),(-1,[-1,3,2,0,0,-1,0,1])),
    ((4,5,8,9),(-1,[-1,0,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,2,0,0,-1])),
    ((4,5,8,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1,0,1,0,0,-1])),
    ((5,6,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_395 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history395) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices395 (by decide +kernel) with he | he | doneFalse
  · exact case_396 a H (add_fact he hh)
  · exact case_396 a H (carry_new hh he [(1,[-1,1,0,0,1,-1,0,0,-1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_398 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history398) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,8,9,10,11] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,0,0,0,0,1]),(1,[-1,0,0,0,0,0,0,1,1]),(1,[-1,0,0,0,0,0,0,1,2]),(1,[-2,0,0,0,1,0,0,1,3]),(1,[-2,0,1,0,1,0,0,1,3]),(1,[-2,0,2,1,1,-1,0,1,3]),(1,[-2,0,3,2,1,-1,-1,1,3]),(1,[-3,1,2,1,2,-1,-1,1,4]),(1,[-3,1,3,2,2,-1,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_399 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history399) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,8,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[-1,0,2,2,0,-1,-1]),(1,[-1,0,2,2,0,-1,-1,1]),(1,[-1,0,2,2,0,-1,-1,1,1]),(1,[-2,0,4,4,1,-2,-2,1,1]),(1,[-2,0,5,4,1,-2,-2,1,1]),(1,[-2,0,6,5,1,-3,-2,1,1]),(1,[-2,0,7,6,1,-3,-3,1,1]),(1,[-3,1,8,7,2,-4,-4,1,1]),(1,[-3,1,9,8,2,-4,-4,1,1])]
    (by decide +kernel) (by decide +kernel)

private def choices397 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((1,2,3,8),(1,[0,3,2,1,-1,-1,0,1])),
    ((1,2,6,8),(0,[])),
    ((1,2,7,8),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,6,8,9),(-1,[-1,2,1,0,0,0,0,1])),
    ((4,6,8,9),(-1,[-1,0,1])),
    ((4,5,9,10),(-1,[-1])),
    ((4,6,8,10),(-1,[-1])),
    ((5,6,8,9),(0,[])),
    ((5,6,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_397 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history397) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,10),(7,10),(8,10),(9,10)] choices397 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_398 a H (add_fact he hh)
  · exact case_398 a H (carry_new hh he [(1,[1,0,-1,-1,0,1,0,0,1])] (by decide +kernel))
  · exact case_399 a H (add_fact he hh)
  · exact case_398 a H (carry_new hh he [(1,[1,0,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_398 a H (carry_new hh he [(1,[-1,1,-1,-1,1])] (by decide +kernel))
  · exact case_398 a H (carry_new hh he [(1,[-1,1,-2,-1,1,0,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_401 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history401) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,8,9,11,12] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,0,0,0,0,1]),(1,[-1,0,0,0,0,0,0,1,1]),(1,[-1,0,0,0,0,0,0,1,2]),(1,[-2,0,0,0,1,0,0,1,3]),(1,[-2,0,1,0,1,0,0,1,3]),(1,[-2,0,2,1,1,-1,0,1,3]),(1,[-2,0,3,2,1,-1,-1,1,3]),(1,[-3,1,3,1,2,-1,-1,1,4]),(1,[-3,1,4,2,2,-1,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices400 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((2,3,8,9),(1,[1,0,-1,1,0,0,-1])),
    ((2,4,8,9),(0,[])),
    ((2,7,8,9),(-1,[-1,2,2,0,-1,0,1,1])),
    ((3,4,8,9),(1,[1,0,-1,1,0,0,0,-1])),
    ((3,7,8,9),(-1,[-1,2,2,0,-1,0,0,1])),
    ((4,7,8,9),(-1,[-1,0,0,0,1])),
    ((4,5,9,10),(-1,[0,-1,-1,1])),
    ((4,7,8,10),(-1,[-1])),
    ((5,7,8,9),(0,[])),
    ((5,7,8,10),(1,[1,-1,-1,1,1])),
    ((6,7,8,10),(1,[0,0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_400 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history400) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,3),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,8),(7,10),(8,10),(9,10)] choices400 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_401 a H (add_fact he hh)
  · exact case_401 a H (carry_new hh he [(1,[1,0,-1,-1,0,1,0,0,1])] (by decide +kernel))
  · exact case_401 a H (carry_new hh he [(1,[-1,1,0,-1,1,0,0,-1])] (by decide +kernel))
  · exact case_401 a H (carry_new hh he [(1,[-1,1,-2,-2,1,1,0,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_403 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history403) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,8,9,12,13] 0 ![(1,[]),(1,[]),(1,[-1,0,0,0,0,0,0,0,1]),(1,[-1,0,0,0,0,0,0,1,1]),(1,[-1,0,0,0,0,0,0,1,2]),(1,[-2,0,0,0,1,0,0,1,3]),(1,[-2,0,1,0,1,0,0,1,3]),(1,[-2,0,2,1,1,-1,0,1,3]),(1,[-2,0,3,2,1,-1,-1,1,3]),(1,[-3,1,4,2,2,-2,-1,1,4]),(1,[-3,1,5,3,2,-2,-1,1,4])]
    (by decide +kernel) (by decide +kernel)

private def choices402 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,2,3,5),(1,[0,0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,1,0,1,0,0,0,1])),
    ((1,2,3,7),(1,[0,2,1,1,-1,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((1,5,6,7),(-1,[0,-1,-1,-1,1,0,1,1])),
    ((2,5,6,7),(-1,[0,-1,-1,0,1,0,0,1])),
    ((2,5,6,8),(-1,[0,-2,-2,0,1,1,1,1])),
    ((2,3,8,9),(1,[1,1,0,0,-1,0,-1])),
    ((2,4,8,9),(1,[1,1,0,1,-1,0,-1,-1])),
    ((2,5,6,9),(1,[1,2,1,0,-2,0,-1,-1])),
    ((3,5,6,8),(-1,[0,-2,-2,1,1,1,0,1])),
    ((3,4,8,9),(1,[1,1,0,0,-1,0,0,-1])),
    ((3,5,6,9),(1,[1,1,0,0,0,-1,0,-1])),
    ((4,5,6,8),(0,[])),
    ((4,5,6,9),(1,[1,0,2,0,-2,-1])),
    ((4,5,6,10),(1,[1,0,3,0,-2,-1])),
    ((4,5,9,10),(-1,[0,-1,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_402 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history402) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,3),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(4,10),(5,6),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices402 (by decide +kernel) with he | he | he | doneFalse
  · exact case_403 a H (add_fact he hh)
  · exact case_403 a H (carry_new hh he [(1,[1,0,-1,-1,0,1,0,0,1])] (by decide +kernel))
  · exact case_403 a H (carry_new hh he [(1,[1,0,-2,-2,1,1,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices393 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(-1,[-1,-1,1])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_393 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history393) : False := by
  rcases split_right H hh 4 choices393 (by decide +kernel) with he | he | he | he | he | he | doneFalse
  · exact case_394 a H (add_fact he hh)
  · exact case_395 a H (add_fact he hh)
  · exact case_397 a H (add_fact he hh)
  · exact case_397 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_400 a H (add_fact he hh)
  · exact case_402 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_406 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history406) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,8,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[0,-3,1,0,1,0,0,1,4]),(1,[0,-4,2,1,1,-1,0,1,5]),(1,[0,-5,3,2,1,-1,-1,1,6]),(1,[1,-5,3,2,1,-1,-1,2,6]),(1,[1,-6,4,3,1,-1,-1,2,7])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_407 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history407) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,8,10,12,14,16] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[0,-3,1,0,1,0,0,1,4]),(1,[0,-4,2,1,1,-1,0,1,5]),(1,[0,-5,3,2,1,-1,-1,1,6]),(1,[1,-5,3,2,1,-1,-1,2,7]),(1,[1,-6,4,3,1,-1,-1,2,8])]
    (by decide +kernel) (by decide +kernel)

private def choices405 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[-2,1,0,1,0,0,0,2])),
    ((0,1,5,6),(1,[0,1])),
    ((1,2,6,7),(1,[0,1,1,0,-1])),
    ((1,2,6,8),(1,[-1,2,2,0,-1,-1,0,1])),
    ((1,2,7,8),(1,[0,1,1,0,0,-1])),
    ((2,3,8,9),(0,[])),
    ((2,4,8,9),(0,[])),
    ((3,4,8,9),(0,[])),
    ((3,4,8,10),(1,[-1,1,1])),
    ((3,4,9,10),(1,[-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_405 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history405) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices405 (by decide +kernel) with he | he | he | doneFalse
  · exact case_406 a H (add_fact he hh)
  · exact case_407 a H (add_fact he hh)
  · exact case_406 a H (carry_new hh he [(1,[1,0,0,0,0,0,0,-1,1])] (by decide +kernel))
  · exact doneFalse

private def choices404 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,-1])),
    ((2,4,5,6),(0,[])),
    ((3,4,5,6),(1,[1,0,0,0,0,0,-1])),
    ((3,4,5,7),(1,[1,0,0,0,0,0,-1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,0,-1])),
    ((3,4,5,8),(1,[1,0,0,1,-1,0,-1])),
    ((3,4,6,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,5,10),(1,[1,0,0,2,-1,0,-1])),
    ((3,4,6,10),(1,[3,3,0,-1,-1,0,-1])),
    ((3,4,7,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,8,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_404 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history404) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,3),(2,5),(2,6),(3,5),(3,6),(3,7),(3,8),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices404 (by decide +kernel) with he | he | doneFalse
  · exact case_405 a H (add_fact he hh)
  · exact case_405 a H (carry_new hh he [(1,[-1,1,0,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices408 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1])),
    ((0,2,5,6),(1,[1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,2,5,7),(1,[1,0,0,0,0,1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1])),
    ((1,3,6,7),(1,[1,1,0,-1])),
    ((2,3,6,7),(1,[1,1,0,-1])),
    ((2,3,6,8),(1,[1,1,-1,0,-1])),
    ((2,3,7,8),(1,[1,1,0,0,-1])),
    ((2,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((4,5,9,10),(1,[1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_408 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history408) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,7),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices408 (by decide +kernel)

private def choices409 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,5,7),(1,[1,0,0,0,0,1,1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1,1])),
    ((1,3,5,7),(1,[1,0,0,0,0,0,1])),
    ((1,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((1,4,6,7),(1,[1,1,0,-1])),
    ((1,2,5,8),(1,[1,0,0,1,-1,1,1])),
    ((1,2,6,8),(1,[1,1,0,0,-1,1,1])),
    ((1,2,7,8),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,8),(1,[1,0,0,1,-1,0,1])),
    ((1,3,6,8),(1,[1,1,0,0,-1,0,1])),
    ((1,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((1,4,6,8),(1,[1,1,0,0,-1])),
    ((1,4,7,8),(1,[1,1,0,0,-1])),
    ((1,5,7,8),(-1,[-1,-1,1,0,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,7),(1,[2,1,0,-1,0,1,2])),
    ((2,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((2,4,6,7),(1,[1,1,0,-1])),
    ((3,4,6,7),(1,[1,1,0,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_409 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history409) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices409 (by decide +kernel)

private def choices392 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_392 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history392) : False := by
  rcases split_left H hh 6 choices392 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_393 a H (add_fact he hh)
  · exact case_404 a H (add_fact he hh)
  · exact case_393 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_408 a H (add_fact he hh)
  · exact case_409 a H (add_fact he hh)
  · exact doneFalse

private def choices413 : List Choice :=
  [
    ((0,1,2,7),(3,[1,-4,2,-1,4,-1,1,3,7])),
    ((0,1,3,7),(3,[1,-4,2,-1,4,-1,1,0,7])),
    ((0,1,4,7),(3,[1,-4,2,-1,4,-1,1,0,4])),
    ((0,1,5,7),(1,[0,0,1])),
    ((0,1,6,7),(-3,[-1,1,1,1,-1,1,-1,0,-1])),
    ((0,2,3,7),(3,[1,-1,2,-1,4,-1,1,0,4])),
    ((0,2,4,7),(1,[-1,1,2,1,0,1,-1,0,-1])),
    ((0,2,5,7),(-1,[-1,0,0,1,-1,1,-1])),
    ((0,2,6,7),(-3,[-1,-2,1,1,-1,1,-1,0,2])),
    ((0,3,4,7),(1,[0,0,1,0,1,0,0,-1])),
    ((0,3,5,7),(-3,[-1,-2,-2,1,-1,1,-1,3,2])),
    ((0,3,6,7),(-3,[-1,-2,1,1,-1,1,-1,3,2])),
    ((0,4,5,7),(-3,[-1,-2,-2,1,-1,1,-1,3,5])),
    ((0,4,6,7),(-3,[-1,-2,1,1,-1,1,-1,3,5])),
    ((0,5,6,7),(-3,[-1,-5,1,1,2,1,-1,3,8]))]
set_option maxHeartbeats 4000000 in
private theorem case_413 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history413) : False := by
  exact split_left H hh 7 choices413 (by decide +kernel)

private def choices414 : List Choice :=
  [
    ((0,1,2,7),(2,[1,-3,1,-1,3,-1,1,2,5])),
    ((0,1,3,7),(2,[1,-3,1,-1,3,-1,1,0,5])),
    ((0,1,4,7),(2,[1,-3,1,-1,3,-1,1,0,3])),
    ((0,1,5,7),(1,[0,0,1])),
    ((0,1,6,7),(-1,[-1,1,1,1,-1,0,0,0,-1])),
    ((0,2,3,7),(2,[1,-1,1,-1,3,-1,1,0,3])),
    ((0,2,4,7),(1,[-1,1,2,1,0,1,-1,0,-1])),
    ((0,2,5,7),(-1,[-1,0,0,1,-1])),
    ((0,2,6,7),(-2,[-1,-1,1,1,-1,1,-1,0,1])),
    ((0,3,4,7),(1,[0,0,1,0,1,0,0,-1])),
    ((0,3,5,7),(-2,[-1,-1,-1,1,-1,1,-1,2,1])),
    ((0,3,6,7),(-2,[-1,-1,1,1,-1,1,-1,2,1])),
    ((0,4,5,7),(-2,[-1,-1,-1,1,-1,1,-1,2,3])),
    ((0,4,6,7),(-2,[-1,-1,1,1,-1,1,-1,2,3])),
    ((0,5,6,7),(-2,[-1,-3,1,1,1,1,-1,2,5]))]
set_option maxHeartbeats 4000000 in
private theorem case_414 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history414) : False := by
  exact split_left H hh 7 choices414 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_415 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history415) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,7,9,11,12,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[0,-2,1,0,1,0,0,1,3]),(1,[1,-3,1,0,2,-1,0,1,4]),(1,[2,-4,1,0,3,-1,-1,1,5]),(1,[2,-4,2,1,3,-2,-1,1,5]),(1,[3,-5,2,1,4,-2,-1,1,6])]
    (by decide +kernel) (by decide +kernel)

private def choices416 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,4,7),(1,[1,-2,2,0,2,-1,0,0,2])),
    ((0,1,6,7),(1,[1,0,1,0,0,-1])),
    ((0,2,6,7),(1,[1,0,0,0,1,-1])),
    ((1,2,6,7),(1,[1,0,1,0,1,-1])),
    ((1,2,6,8),(1,[2,-1,2,0,2,-1,-1,0,1])),
    ((1,2,7,8),(1,[1,0,1,0,1,0,-1])),
    ((1,3,7,8),(1,[1,0,0,0,1,0,-1,-1])),
    ((2,3,7,8),(1,[1,0,1,0,0,0,-1,-1])),
    ((2,3,7,9),(1,[0,0,1,1,0,0,-1,-1])),
    ((2,3,7,10),(1,[0,0,1,1,0,1,-1,-1])),
    ((2,3,9,10),(1,[1,0,1,0,0,0,0,-1])),
    ((2,4,9,10),(1,[1,-1,0,0,1,0,0,-1])),
    ((3,4,9,10),(1,[1,0,1,0,0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_416 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history416) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(2,9),(2,10),(3,7),(3,9),(3,10),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices416 (by decide +kernel)

private def choices412 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[-1,1,0,1,-1,0,0,1])),
    ((4,8,9,10),(-1,[-1,1,0,1,0,-1,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_412 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history412) : False := by
  rcases split_right H hh 4 choices412 (by decide +kernel) with he | he | he | he | he | he | he | doneFalse
  · exact case_413 a H (add_fact he hh)
  · exact case_414 a H (add_fact he hh)
  · exact case_398 a H (carry_new hh he [(1,[1,-1,-2,-1,1,1,0,0,1])] (by decide +kernel))
  · exact case_415 a H (add_fact he hh)
  · exact case_398 a H (carry_new hh he [(2,[1,1,2,1,-1,-1,1,0,-1]),(2,[1,-1,-2,-1,1,1,1,0,1])] (by decide +kernel))
  · exact case_415 a H (carry_new hh he [(1,[1,0,0,-1,0,1])] (by decide +kernel))
  · exact case_416 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_418 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history418) : False := by
  exact finish_shape H _ hh
    ![0,1,4,5,6,10,11,12,13,14,15] 0 ![(1,[]),(1,[]),(1,[-1,3,1,1,-1,1,-1,3]),(1,[-1,3,1,1,-1,1,-1,4]),(1,[-1,3,1,1,-1,1,-1,4,1]),(1,[-2,6,2,2,-1,2,-2,7,1]),(1,[-2,6,3,2,-1,2,-2,7,1]),(1,[-2,7,3,2,-1,2,-2,8,1]),(1,[-2,8,3,2,-1,3,-3,9,1]),(1,[-2,8,4,3,-1,2,-3,9,1]),(1,[-2,9,4,3,-1,3,-3,10,1])]
    (by decide +kernel) (by decide +kernel)

private def choices417 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(-1,[-1,0,0,1,-1,0,-1])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(-1,[-1,0,-1,1,0,0,-1])),
    ((4,6,9,10),(-1,[-1,1,0,0,-1,0,-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[1,1,0,0,0,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_417 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history417) : False := by
  rcases split_right H hh 4 choices417 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_418 a H (add_fact he hh)
  · exact case_396 a H (carry_new hh he [(1,[1,0,-1,-1,1]),(1,[0,1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_398 a H (carry_new hh he [(1,[1,-1,-1,-1,1,0,0,-1,1]),(1,[0,1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_398 a H (carry_new hh he [(1,[1,-2,0,-1,1,-1,1,-2,1]),(1,[1,-1,1,0,0,-1,1,-1]),(1,[0,1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact doneFalse

private def choices411 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[1,0,1,0,0,0,1])),
    ((1,2,5,6),(0,[])),
    ((2,3,6,7),(0,[])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(-1,[-1,-1,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_411 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history411) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices411 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_412 a H (add_fact he hh)
  · exact case_412 a H (carry_new hh he [(1,[1,-1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_417 a H (add_fact he hh)
  · exact case_417 a H (carry_new hh he [(1,[1,0,0,0,-1,1,-1,1])] (by decide +kernel))
  · exact case_417 a H (carry_new hh he [(1,[1,1,0,0,-1,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices420 : List Choice :=
  [
    ((3,4,5,10),(1,[3,2,1,3,-2,-1,0,-1])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,0,0,1,0,0,0,-1])),
    ((3,5,6,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((3,5,7,10),(1,[2,0,0,1,0,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,1,0,-1,0,0,-1])),
    ((3,5,9,10),(-1,[-1])),
    ((3,6,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,6,8,10),(-1,[-1,0,-1,0,1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,1,0,-1,-1])),
    ((3,8,9,10),(-1,[1,1,0,-1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_420 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history420) : False := by
  exact split_right H hh 3 choices420 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_422 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history422) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[2,-1,0,1,-1,-1,-1,0,2]),(1,[2,-1,0,1,-1,-1,-1,1,2]),(1,[2,-1,0,1,-1,-1,-1,1,3]),(1,[4,-2,0,2,-1,-2,-2,1,5]),(1,[6,-3,1,3,-2,-3,-3,1,7]),(1,[7,-3,1,3,-2,-4,-3,1,8]),(1,[8,-3,1,3,-2,-4,-4,1,9]),(1,[10,-4,2,5,-3,-6,-5,1,11]),(1,[11,-4,2,5,-3,-6,-5,1,12])]
    (by decide +kernel) (by decide +kernel)

private def choices421 : List Choice :=
  [
    ((3,4,5,10),(2,[3,4,-1,3,-1,1,0,-2])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(0,[])),
    ((3,5,6,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,7,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,8,10),(0,[])),
    ((3,5,9,10),(-1,[-1,0,1,0,0,-1])),
    ((3,6,7,10),(-1,[-1])),
    ((3,6,8,10),(-1,[-1])),
    ((3,6,9,10),(-2,[-1,2,1,-2,-1,-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[0,1,0,-1,-1])),
    ((3,8,9,10),(-2,[1,2,-1,-2,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_421 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history421) : False := by
  rcases split_right H hh 3 choices421 (by decide +kernel) with he | he | doneFalse
  · exact case_422 a H (add_fact he hh)
  · exact case_422 a H (carry_new hh he [(1,[1,0,-1,-1,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices423 : List Choice :=
  [
    ((3,4,5,10),(1,[3,5,1,3,-2,-1,0,-1])),
    ((3,4,6,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,7,10),(1,[0,1,1,0,1,-1,0,-1])),
    ((3,4,8,10),(1,[0,1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,6,10),(1,[3,4,1,2,-2,-1,0,-1])),
    ((3,5,7,10),(1,[2,0,1,1,-1,-1,0,-1])),
    ((3,5,8,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,5,9,10),(1,[1,1,0,0,0,0,0,-1])),
    ((3,6,7,10),(1,[1,1,1,0,0,-1,0,-1])),
    ((3,6,8,10),(1,[1,1,1,0,-1,0,0,-1])),
    ((3,6,9,10),(-1,[-1])),
    ((3,7,8,10),(-1,[0,0,-1])),
    ((3,7,9,10),(-1,[-1])),
    ((3,8,9,10),(-1,[-1,0,0,0,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_423 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history423) : False := by
  exact split_right H hh 3 choices423 (by decide +kernel)

private def choices419 : List Choice :=
  [
    ((4,5,6,10),(1,[1,1,-1,1,-1])),
    ((4,5,7,10),(1,[1,1,-1,1,-1])),
    ((4,5,8,10),(1,[1,1,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(0,[])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[1,0,-1,-1])),
    ((4,8,9,10),(-1,[1,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_419 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history419) : False := by
  rcases split_right H hh 4 choices419 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_420 a H (add_fact he hh)
  · exact case_421 a H (add_fact he hh)
  · exact case_420 a H (carry_new hh he [(1,[1,0,-1,0,1])] (by decide +kernel))
  · exact case_423 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_426 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history426) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,6,9,10,11,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,1,3]),(1,[0,-3,1,0,1,0,0,2,4]),(1,[1,-4,1,0,1,0,0,2,5]),(1,[2,-5,1,0,1,1,-1,2,6]),(1,[2,-6,2,1,1,0,-1,3,7]),(1,[3,-7,2,1,1,1,-1,3,8])]
    (by decide +kernel) (by decide +kernel)

private def choices425 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,1,0,-1,0,0,1])),
    ((0,1,5,6),(1,[0,1,0,-1,0,0,1])),
    ((0,2,5,6),(1,[0,1])),
    ((1,2,5,6),(1,[0,1,0,0,0,0,1])),
    ((1,2,5,7),(1,[0,1,0,0,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((2,3,7,9),(1,[0,1,1,-1,0,-1])),
    ((2,3,8,9),(1,[0,1,1,-1,-1])),
    ((2,4,8,9),(1,[-1,1,1,0,-1])),
    ((3,4,8,9),(1,[-1,1,1,0,-1,0,1])),
    ((3,4,8,10),(1,[-1,1,1,0,0,0,1])),
    ((3,4,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_425 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history425) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(2,9),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices425 (by decide +kernel) with he | he | doneFalse
  · exact case_426 a H (add_fact he hh)
  · exact case_426 a H (carry_new hh he [(1,[1,1,0,0,0,-1])] (by decide +kernel))
  · exact doneFalse

private def choices427 : List Choice :=
  [
    ((4,5,6,10),(1,[0,1,1,-1,1,-1])),
    ((4,5,7,10),(1,[0,1,1,-1,1,-1])),
    ((4,5,8,10),(1,[0,1,1,-1])),
    ((4,5,9,10),(1,[1,1,0,-1])),
    ((4,6,7,10),(1,[2,1,0,-1,0,-1])),
    ((4,6,8,10),(1,[1,1,1,-1,-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[1,0,0,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_427 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history427) : False := by
  exact split_right H hh 4 choices427 (by decide +kernel)

private def choices424 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,0,1])),
    ((1,2,3,6),(1,[0,0,1,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,3,5,6),(1,[1])),
    ((2,3,5,6),(1,[1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1])),
    ((2,3,6,9),(1,[1,1,0,0,-1])),
    ((2,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((2,4,7,9),(1,[1,1,0,0,-1,0,-1])),
    ((2,4,8,9),(1,[1,1,0,-1,0,0,-1])),
    ((2,5,8,9),(-1,[-1,-1,1,1])),
    ((4,5,8,9),(1,[1,1,-1,-1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_424 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history424) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,5),(2,6),(2,9),(3,5),(3,6),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices424 (by decide +kernel) with he | he | doneFalse
  · exact case_425 a H (add_fact he hh)
  · exact case_427 a H (add_fact he hh)
  · exact doneFalse

private def choices428 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,5,9),(1,[2,1,0,0,-1,2,2])),
    ((1,2,6,9),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,9),(1,[1,1,0,0,-1,0,1])),
    ((1,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((1,4,6,9),(1,[1,1,0,0,-1])),
    ((1,4,7,9),(1,[1,1,0,0,-1])),
    ((1,4,8,9),(1,[1,1,0,-1])),
    ((1,5,8,9),(-1,[-1,-1,1,1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,1])),
    ((3,4,8,9),(1,[1,1,0,-1,0,1])),
    ((3,5,8,9),(1,[1,1,-1,-1])),
    ((4,5,8,9),(1,[1,1,-1,-1,0,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_428 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history428) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,9),(2,5),(2,6),(3,5),(3,6),(3,9),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,10),(8,10),(9,10)] choices428 (by decide +kernel)

private def choices410 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(0,[])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_410 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history410) : False := by
  rcases split_left H hh 6 choices410 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_411 a H (add_fact he hh)
  · exact case_419 a H (add_fact he hh)
  · exact case_411 a H (carry_new hh he [(1,[1,0,-1,0,0,1])] (by decide +kernel))
  · exact case_424 a H (add_fact he hh)
  · exact case_428 a H (add_fact he hh)
  · exact doneFalse

private def choices370 : List Choice :=
  [
    ((5,6,7,10),(0,[])),
    ((5,6,8,10),(0,[])),
    ((5,6,9,10),(0,[])),
    ((5,7,8,10),(0,[])),
    ((5,7,9,10),(-1,[0,-1])),
    ((5,8,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_370 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history370) : False := by
  rcases split_right H hh 5 choices370 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_371 a H (add_fact he hh)
  · exact case_379 a H (add_fact he hh)
  · exact case_392 a H (add_fact he hh)
  · exact case_410 a H (add_fact he hh)
  · exact doneFalse

private def choices432 : List Choice :=
  [
    ((4,5,6,10),(-2,[-3,-2,-3,2,2,-1,2,-1])),
    ((4,5,7,10),(-1,[-1,-1,-1,1,0,0,1])),
    ((4,5,8,10),(-1,[-1,-1,-1,1,0,0,1])),
    ((4,5,9,10),(-2,[-1,-2,-1,2,0,-1,2,1])),
    ((4,6,7,10),(-1,[0,0,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-2,[1,-2,-1,2,0,-1,2,3])),
    ((4,7,8,10),(-1,[0,0,-1,0,1,-1])),
    ((4,7,9,10),(-1,[1,-1,0,1,-1,0,1,2])),
    ((4,8,9,10),(-1,[1,-1,0,1,0,-1,1,2]))]
set_option maxHeartbeats 4000000 in
private theorem case_432 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history432) : False := by
  exact split_right H hh 4 choices432 (by decide +kernel)

private def choices433 : List Choice :=
  [
    ((0,1,2,6),(1,[0,-1,0,1,0,0,2,2])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,-1,0,1,0,0,1,1])),
    ((0,1,5,6),(1,[2,-2,-1,2,0,-1,2,2])),
    ((0,2,3,6),(1,[0,0,0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,0,0,1])),
    ((0,2,5,6),(1,[2,-1,-1,2,0,-1,2,1])),
    ((0,3,4,6),(1,[0,0,0,1])),
    ((0,3,5,6),(1,[1,0,-1,1])),
    ((0,4,5,6),(1,[2,-1,-1,2,0,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_433 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history433) : False := by
  exact split_left H hh 6 choices433 (by decide +kernel)

private def choices435 : List Choice :=
  [
    ((4,5,6,10),(-3,[-4,1,-3,-4,3,2,-1,-1,3])),
    ((4,5,7,10),(-1,[-1,0,-1,-1,1,0,0,0,1])),
    ((4,5,8,10),(-3,[-2,-1,-3,-2,3,1,-2,1,3])),
    ((4,5,9,10),(-3,[-1,1,-3,-1,3,-1,-1,2,3])),
    ((4,6,7,10),(-1,[0,0,0,-1])),
    ((4,6,8,10),(-3,[1,-1,-3,-2,3,1,-2,4,3])),
    ((4,6,9,10),(-3,[2,1,-3,-1,3,-1,-1,5,3])),
    ((4,7,8,10),(-3,[2,-2,-3,-1,3,-1,-1,5,3])),
    ((4,7,9,10),(-1,[1,0,-1,0,1,-1,0,2,1])),
    ((4,8,9,10),(-3,[4,-1,-3,1,3,-2,-2,7,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_435 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history435) : False := by
  exact split_right H hh 4 choices435 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_436 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history436) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[0,0,-1,0,0,0,0,0,1]),(1,[0,0,-1,0,0,0,0,1,1]),(1,[0,0,-1,0,0,0,0,1,2]),(1,[0,0,-2,0,1,0,0,2,3]),(1,[3,1,-2,-1,1,2,-1,2,6]),(1,[4,1,-2,-1,1,2,-1,2,7]),(1,[5,1,-2,-1,1,3,-2,2,8]),(1,[6,2,-2,-1,1,3,-2,2,9]),(1,[7,2,-2,-1,1,4,-2,2,10])]
    (by decide +kernel) (by decide +kernel)

private def choices437 : List Choice :=
  [
    ((0,1,2,6),(1,[3,1,-4,-1,4,-1,-1,5,5])),
    ((0,1,3,6),(1,[3,1,0,-1,0,-1,-1,0,1])),
    ((0,1,4,6),(1,[3,1,-4,-1,4,-1,-1,4,4])),
    ((0,1,5,6),(1,[3,1,-3,-1,3,-1,-1,3,3])),
    ((0,2,3,6),(1,[3,1,-3,-1,4,-1,-1,4,4])),
    ((0,2,4,6),(1,[3,1,-3,-1,4,-1,-1,4,3])),
    ((0,2,5,6),(1,[3,1,-2,-1,3,-1,-1,3,2])),
    ((0,3,4,6),(1,[0,0,0,0,1])),
    ((0,3,5,6),(1,[3,1,0,-1,1,-1,-1])),
    ((0,4,5,6),(1,[3,1,-2,-1,3,-1,-1,2,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_437 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history437) : False := by
  exact split_left H hh 6 choices437 (by decide +kernel)

private def choices434 : List Choice :=
  [
    ((0,1,4,5),(1,[0,-1,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,0,1])),
    ((1,2,4,5),(1,[0,0,0,1,0,0,1])),
    ((2,3,5,6),(0,[])),
    ((3,4,6,7),(0,[])),
    ((4,6,8,9),(-1,[0,0,-1,0,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-3,[1,0,-1,0,-1,-1])),
    ((5,6,8,9),(-1,[0,0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-3,[1,0,-1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_434 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history434) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices434 (by decide +kernel) with he | he | he | doneFalse
  · exact case_435 a H (add_fact he hh)
  · exact case_436 a H (add_fact he hh)
  · exact case_437 a H (add_fact he hh)
  · exact doneFalse

private def choices431 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((3,4,5,6),(0,[])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((4,7,8,9),(-1,[0,-1,0,2,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,-1,0,1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,7,8,9),(-1,[0,-1,0,2,-1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1])),
    ((5,7,8,10),(-1,[0,-1,0,1,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_431 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history431) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices431 (by decide +kernel) with he | he | he | doneFalse
  · exact case_432 a H (add_fact he hh)
  · exact case_433 a H (add_fact he hh)
  · exact case_434 a H (add_fact he hh)
  · exact doneFalse

private def choices438 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,0,1])),
    ((0,1,5,6),(1,[2,-1,2,0,-1,2])),
    ((0,2,3,6),(1,[0,0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,-1,1])),
    ((0,3,4,6),(1,[0,0,1])),
    ((0,3,5,6),(1,[1,-1,1])),
    ((0,4,5,6),(1,[2,-1,2,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_438 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history438) : False := by
  exact split_left H hh 6 choices438 (by decide +kernel)

private def choices440 : List Choice :=
  [
    ((4,5,6,10),(-1,[-2,1,-2,1,0,1,1,-2])),
    ((4,5,7,10),(-1,[-1,0,-1,1,0,0,0,-1])),
    ((4,5,8,10),(-3,[-2,-1,-2,3,1,-2,3,-2])),
    ((4,5,9,10),(-3,[-1,1,-1,3,-1,-1,3,-1])),
    ((4,6,7,10),(-1,[0,0,-1])),
    ((4,6,8,10),(-1,[0,0,-1])),
    ((4,6,9,10),(-3,[0,1,-1,0,-1,-1])),
    ((4,7,8,10),(-1,[0,0,-1,0,1,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-3,[0,-1,1,0,-2,-2]))]
set_option maxHeartbeats 4000000 in
private theorem case_440 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history440) : False := by
  exact split_right H hh 4 choices440 (by decide +kernel)

private def choices441 : List Choice :=
  [
    ((0,1,2,6),(1,[3,1,-1,0,-1,-1,0,1])),
    ((0,1,3,6),(1,[3,1,-1,0,-1,-1,0,1])),
    ((0,1,4,6),(1,[3,1,-1,4,-1,-1,4])),
    ((0,1,5,6),(1,[3,1,-1,3,-1,-1,3])),
    ((0,2,3,6),(1,[0,0,0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,0,0,1])),
    ((0,2,5,6),(1,[3,1,-1,1,-1,-1])),
    ((0,3,4,6),(1,[0,0,0,1])),
    ((0,3,5,6),(1,[3,1,-1,1,-1,-1])),
    ((0,4,5,6),(1,[3,1,-1,3,-1,-1,2,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_441 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history441) : False := by
  exact split_left H hh 6 choices441 (by decide +kernel)

private def choices439 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,3,4,5),(1,[0,0,1])),
    ((2,3,4,5),(1,[0,0,1])),
    ((3,4,5,6),(0,[])),
    ((4,6,8,9),(-1,[0,-1,0,0,1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-3,[1,-1,0,-1,-1])),
    ((5,6,8,9),(-1,[0,-1,0,0,1])),
    ((5,6,8,10),(-1,[0,-1])),
    ((5,6,9,10),(-3,[1,-1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_439 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history439) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)] choices439 (by decide +kernel) with he | he | he | doneFalse
  · exact case_434 a H (carry_new hh he [] (by decide +kernel))
  · exact case_440 a H (add_fact he hh)
  · exact case_441 a H (add_fact he hh)
  · exact doneFalse

private def choices430 : List Choice :=
  [
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,1,0,0,1])),
    ((1,3,4,5),(1,[0,1])),
    ((2,3,4,5),(1,[0,1])),
    ((4,6,8,9),(-1,[-1,0,0,1])),
    ((4,7,8,9),(-1,[-1,0,2,-1])),
    ((4,5,9,10),(0,[])),
    ((4,6,8,10),(-1,[-1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[-1,0,1,-1])),
    ((5,6,8,9),(-1,[-1,0,0,1])),
    ((5,7,8,9),(-1,[-1,0,2,-1])),
    ((5,6,8,10),(-1,[-1])),
    ((5,6,9,10),(-1,[-1])),
    ((5,7,8,10),(-1,[-1,0,1,-1])),
    ((6,7,8,9),(0,[])),
    ((6,7,8,10),(1,[0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_430 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history430) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)] choices430 (by decide +kernel) with he | he | he | doneFalse
  · exact case_431 a H (add_fact he hh)
  · exact case_438 a H (add_fact he hh)
  · exact case_439 a H (add_fact he hh)
  · exact doneFalse

private def choices444 : List Choice :=
  [
    ((0,1,2,7),(1,[1,-1,-2,0,0,1,1,1])),
    ((0,1,3,7),(2,[1,0,-1,0,-1,1,0,2])),
    ((0,1,4,7),(1,[0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,1,6,7),(-1,[0,-1,-1,0,1])),
    ((0,2,3,7),(1,[0,1,0,1,0,0,1,1])),
    ((0,2,4,7),(1,[0,1,0,1,0,0,1])),
    ((0,2,5,7),(1,[1,-1,-2,1,0,1,1])),
    ((0,2,6,7),(-1,[0,-1,-1,0,1])),
    ((0,3,4,7),(1,[0,0,0,1])),
    ((0,3,5,7),(-1,[-1,0,1,-1])),
    ((0,3,6,7),(-1,[-1,0,1,-1])),
    ((0,4,5,7),(-1,[-1,0,1,-1])),
    ((0,4,6,7),(-1,[-1,1,1,-1,0,0,0,1])),
    ((0,5,6,7),(-1,[0,-1,-1,-1,1,0,0,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_444 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history444) : False := by
  exact split_left H hh 7 choices444 (by decide +kernel)

private def choices443 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(-1,[-2,-2,1,0,1,1])),
    ((4,5,8,10),(-1,[-1,-1,1])),
    ((4,5,9,10),(-1,[-1,-1,1])),
    ((4,6,7,10),(-1,[-1,-2,1,0,1])),
    ((4,6,8,10),(-1,[0,-1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((4,7,8,10),(-1,[0,-1])),
    ((4,7,9,10),(-1,[0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_443 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history443) : False := by
  rcases split_right H hh 4 choices443 (by decide +kernel) with he | doneFalse
  · exact case_444 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_447 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history447) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,9,10,11,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-3,1,0,1,0,0,2,4]),(1,[-1,-4,2,1,1,-1,0,1,5]),(1,[-2,-5,3,2,1,-1,-1,0,6]),(1,[-1,-5,3,2,1,-1,-1,1,6]),(1,[-2,-6,4,3,1,-1,-1,0,7])]
    (by decide +kernel) (by decide +kernel)

private def choices446 : List Choice :=
  [
    ((0,1,4,5),(1,[0,-1,0,1,0,0,1])),
    ((0,2,4,5),(1,[0,0,0,1])),
    ((0,1,4,6),(1,[0,-1,0,1,0,0,1])),
    ((0,1,5,6),(1,[0,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,1,4,7),(1,[0,-1,0,1,0,0,1])),
    ((0,1,5,7),(1,[0,1])),
    ((0,2,4,7),(1,[0,1])),
    ((0,1,4,8),(1,[0,-1,0,1,1,-1,1])),
    ((0,1,5,8),(1,[0,1,0,0,1,-1])),
    ((0,2,4,8),(1,[0,1,0,0,1,-1])),
    ((1,2,4,5),(1,[0,0,0,1,0,0,1])),
    ((1,2,4,8),(1,[-1,1,0,1,1,-1,1,1])),
    ((2,3,8,9),(0,[])),
    ((2,4,8,9),(-1,[1,-1,-1,0,0,0,1])),
    ((2,5,8,9),(-1,[1,-1,-1,0,0,0,1])),
    ((3,4,8,10),(1,[-1,1,1])),
    ((3,5,8,10),(-1,[0,-1,-1,1,0,0,1,1])),
    ((3,5,9,10),(-1,[0,-1,-1,1,0,0,1,1])),
    ((3,6,9,10),(-1,[-1,0,-1,1,0,0,1,2])),
    ((4,5,8,10),(-1,[0,-1,-1,1])),
    ((4,5,9,10),(-1,[0,-1,-1,1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((5,6,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_446 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history446) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,4),(1,5),(1,8),(2,4),(2,8),(2,9),(3,8),(3,10),(4,8),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices446 (by decide +kernel) with he | doneFalse
  · exact case_447 a H (add_fact he hh)
  · exact doneFalse

private def choices445 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,3,4,5),(1,[0,0,1])),
    ((2,3,4,5),(1,[0,0,1])),
    ((3,4,5,6),(1,[1,0,0,0,0,0,-1])),
    ((4,5,7,8),(-1,[-1,-1,1,0,1])),
    ((4,5,7,9),(-1,[-1,-1,1,0,1])),
    ((4,5,8,9),(-1,[-1,-1,1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_445 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history445) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices445 (by decide +kernel) with he | doneFalse
  · exact case_446 a H (add_fact he hh)
  · exact doneFalse

private def choices448 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,4,6),(1,[1,0,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,3,5,6),(1,[1])),
    ((2,3,5,6),(1,[1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1])),
    ((2,3,6,9),(1,[1,1,0,0,-1])),
    ((2,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((2,4,7,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,0,-1])),
    ((4,5,9,10),(-1,[-1,-1,1])),
    ((4,6,9,10),(-1,[0,-1])),
    ((5,6,9,10),(-1,[0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_448 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history448) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,7),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices448 (by decide +kernel)

private def choices449 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,4,6),(1,[0,0,1,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,4,9),(1,[0,1,1,0,-1,1])),
    ((1,2,5,9),(1,[2,1,0,0,-1,2,2])),
    ((1,2,6,9),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,9),(1,[1,1,0,0,-1,0,1])),
    ((1,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((1,4,6,9),(1,[1,1,0,0,-1])),
    ((1,4,7,9),(1,[1,1,0,0,-1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1,2])),
    ((2,3,6,9),(1,[1,1,0,0,-1,0,1])),
    ((2,4,6,9),(1,[1,1,0,0,-1])),
    ((2,4,7,9),(1,[1,1,0,0,-1])),
    ((3,4,6,9),(1,[1,1,-1,0,-1])),
    ((3,4,7,9),(1,[1,1,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_449 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history449) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,9),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,7),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices449 (by decide +kernel)

private def choices442 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(1,[0,1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_442 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history442) : False := by
  rcases split_left H hh 6 choices442 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_443 a H (add_fact he hh)
  · exact case_445 a H (add_fact he hh)
  · exact case_448 a H (add_fact he hh)
  · exact case_449 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_453 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history453) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,9,10,11,12] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-2,1,0,1,0,0,2,3]),(1,[0,-2,2,1,1,-1,0,2,3]),(1,[0,-2,3,2,1,-1,-1,2,3]),(1,[1,-3,1,0,2,-1,0,3,4]),(1,[1,-3,2,1,2,-1,0,3,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_454 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history454) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,9,10,12,13] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-2,1,0,1,0,0,2,3]),(1,[0,-2,2,1,1,-1,0,2,3]),(1,[0,-2,3,2,1,-1,-1,2,3]),(1,[1,-3,2,1,2,-1,-1,3,4]),(1,[1,-3,3,2,2,-1,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_455 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history455) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,9,10,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-2,1,0,1,0,0,2,3]),(1,[0,-2,2,1,1,-1,0,2,3]),(1,[0,-2,3,2,1,-1,-1,2,3]),(1,[1,-3,3,1,2,-1,-1,3,4]),(1,[1,-3,4,2,2,-1,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem case_456 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history456) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,9,10,14,15] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-2,1,0,1,0,0,2,3]),(1,[0,-2,2,1,1,-1,0,2,3]),(1,[0,-2,3,2,1,-1,-1,2,3]),(1,[1,-3,4,2,2,-2,-1,3,4]),(1,[1,-3,5,3,2,-2,-1,3,4])]
    (by decide +kernel) (by decide +kernel)

private def choices452 : List Choice :=
  [
    ((4,5,6,10),(1,[1,3,3,-1,-1,-1,-1,-1])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(0,[])),
    ((4,5,9,10),(-1,[-1,-1,-1,1,0,0,1,1])),
    ((4,6,7,10),(0,[])),
    ((4,6,8,10),(0,[])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(0,[])),
    ((4,7,9,10),(-1,[-1,1,0,1,-1,0,1,1])),
    ((4,8,9,10),(-1,[-1,2,1,1,-1,-1,1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_452 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history452) : False := by
  rcases split_right H hh 4 choices452 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_453 a H (add_fact he hh)
  · exact case_454 a H (add_fact he hh)
  · exact case_454 a H (carry_new hh he [(1,[1,0,0,-1,0,0,1])] (by decide +kernel))
  · exact case_455 a H (add_fact he hh)
  · exact case_456 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_458 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history458) : False := by
  exact finish_shape H _ hh
    ![0,1,3,4,5,9,10,11,12,13,14] 0 ![(1,[]),(1,[]),(1,[-1,1,4,4,-1,-2,-1,-1]),(1,[-1,1,4,4,-1,-2,-1]),(1,[-1,1,4,4,-1,-2,-1,0,1]),(1,[-2,2,8,8,-1,-4,-2,0,1]),(1,[-2,2,9,8,-1,-4,-2,0,1]),(1,[-2,2,10,9,-1,-5,-2,0,1]),(1,[-2,2,11,10,-1,-5,-3,0,1]),(1,[-2,3,12,11,-1,-6,-3,0,1]),(1,[-2,3,13,12,-1,-6,-3,0,1])]
    (by decide +kernel) (by decide +kernel)

private def choices457 : List Choice :=
  [
    ((4,5,6,10),(0,[])),
    ((4,5,7,10),(0,[])),
    ((4,5,8,10),(-1,[-1,-2,-2,1,1,0,1])),
    ((4,5,9,10),(-1,[0,-1,-1,1])),
    ((4,6,7,10),(-1,[-1,-2,-3,1,1,1,1])),
    ((4,6,8,10),(-1,[-1,-1,-2,1,1])),
    ((4,6,9,10),(-1,[0,0,-1])),
    ((4,7,8,10),(-1,[-1,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[0,0,1,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_457 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history457) : False := by
  rcases split_right H hh 4 choices457 (by decide +kernel) with he | he | doneFalse
  · exact case_458 a H (add_fact he hh)
  · exact case_453 a H (carry_new hh he [(1,[1,-1,-3,-3,1,1,1,1,1])] (by decide +kernel))
  · exact doneFalse

private def choices451 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,3,6),(1,[1,0,1,0,0,1,1])),
    ((1,2,4,6),(1,[1,0,1,0,0,1])),
    ((1,2,3,7),(1,[2,1,1,-1,0,1,1])),
    ((1,2,4,7),(1,[2,1,1,-1,0,1])),
    ((1,5,6,7),(-1,[-1,-1,1,1,0,2,1])),
    ((1,2,3,8),(1,[3,2,1,-1,-1,1,1])),
    ((1,2,4,8),(1,[3,2,1,-1,-1,1])),
    ((1,2,7,8),(0,[])),
    ((1,5,6,8),(-1,[-2,-2,1,1,1,0,1])),
    ((1,5,7,8),(-1,[-1,-1,1,0,1,2,1])),
    ((2,5,6,7),(-1,[-1,-1,0,1,0,0,1])),
    ((2,5,6,8),(-1,[-2,-2,0,1,1,1,1])),
    ((2,5,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((3,5,6,8),(-1,[-2,-2,1,1,1,0,1])),
    ((3,5,7,8),(-1,[-1,-1,0,0,1,0,1])),
    ((4,5,6,8),(-1,[-2,-2,1,1,1,1])),
    ((4,5,7,8),(-1,[-1,-1,1,0,1])),
    ((6,7,8,9),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_451 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history451) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,7),(2,8),(3,8),(4,8),(5,6),(5,7),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)] choices451 (by decide +kernel) with he | he | he | doneFalse
  · exact case_452 a H (add_fact he hh)
  · exact case_452 a H (carry_new hh he [(1,[1,-1,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_457 a H (add_fact he hh)
  · exact doneFalse

private def choices459 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((2,3,5,7),(1,[1,0,0,0,0,-1])),
    ((2,3,6,7),(1,[1,1,0,-1,0,-1])),
    ((2,4,5,7),(1,[2,1,0,-1,0,-1,-1])),
    ((3,4,5,6),(1,[1,0,0,0,0,0,-1])),
    ((3,4,5,7),(1,[1,0,0,0,0,0,-1])),
    ((3,4,5,8),(1,[1,0,0,1,-1,0,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,5,10),(1,[1,0,0,2,-1,0,-1])),
    ((3,4,7,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,8,10),(1,[1,1,0,0,0,0,-1])),
    ((3,4,9,10),(1,[1,1,0,0,0,0,-1])),
    ((3,5,9,10),(-1,[-1,-1,1,0,0,1,1])),
    ((4,5,9,10),(-1,[-1,-1,1]))]
set_option maxHeartbeats 4000000 in
private theorem case_459 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history459) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(2,7),(3,5),(3,6),(3,7),(3,8),(3,10),(4,5),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)] choices459 (by decide +kernel)

private def choices460 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[1,0,1,0,0,2])),
    ((0,1,5,6),(1,[1])),
    ((0,2,4,6),(1,[1])),
    ((0,2,5,6),(1,[1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,4,6),(1,[1,0,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,2,4,7),(1,[0,1,1,-1,0,1])),
    ((1,2,5,7),(1,[1,0,0,0,0,1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1])),
    ((1,3,6,7),(1,[1,1,0,-1])),
    ((2,3,6,7),(1,[1,1,0,-1])),
    ((2,3,6,8),(1,[2,2,0,-1,-1,1])),
    ((2,3,7,8),(1,[1,1,0,0,-1])),
    ((2,4,7,8),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,8),(1,[1,1,0,0,-1,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_460 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history460) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,7),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices460 (by decide +kernel)

private def choices461 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,4,6),(1,[0,0,1,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,4,7),(1,[0,1,1,-1,0,1])),
    ((1,2,5,7),(1,[1,0,0,0,0,1,1])),
    ((1,2,6,7),(1,[1,1,0,-1,0,1,1])),
    ((1,3,5,7),(1,[1,0,0,0,0,0,1])),
    ((1,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((1,4,6,7),(1,[1,1,0,-1])),
    ((1,2,4,8),(1,[0,2,1,-1,-1,1])),
    ((1,2,5,8),(1,[1,0,0,1,-1,1,1])),
    ((1,2,6,8),(1,[1,1,0,0,-1,1,1])),
    ((1,2,7,8),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,8),(1,[1,0,0,1,-1,0,1])),
    ((1,3,6,8),(1,[1,1,0,0,-1,0,1])),
    ((1,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((1,4,6,8),(1,[1,1,0,0,-1])),
    ((1,4,7,8),(1,[1,1,0,0,-1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,7),(1,[1,0,-1,0,0,-1,1])),
    ((2,3,6,7),(1,[1,1,0,-1,0,0,1])),
    ((2,4,6,7),(1,[1,1,0,-1])),
    ((2,3,5,8),(1,[3,2,0,-1,-1,2,3])),
    ((2,3,6,8),(1,[2,2,0,-1,-1,1,2])),
    ((2,3,7,8),(1,[1,1,0,0,-1,0,1])),
    ((2,4,6,8),(1,[2,2,0,-1,-1,1,1])),
    ((2,4,7,8),(1,[1,1,0,0,-1])),
    ((3,4,6,7),(1,[1,1,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_461 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history461) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,6),(4,7),(5,10),(6,10),(7,10),(8,10),(9,10)] choices461 (by decide +kernel)

private def choices450 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(1,[0,1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_450 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history450) : False := by
  rcases split_left H hh 6 choices450 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_451 a H (add_fact he hh)
  · exact case_459 a H (add_fact he hh)
  · exact case_460 a H (add_fact he hh)
  · exact case_461 a H (add_fact he hh)
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_465 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history465) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,8,10,12,13,15] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-2,1,0,1,0,0,2,3]),(1,[1,-3,1,0,1,0,0,3,4]),(1,[2,-4,1,0,1,1,-1,4,5]),(1,[2,-4,2,1,1,0,-1,4,5]),(1,[3,-5,2,1,1,1,-1,5,6])]
    (by decide +kernel) (by decide +kernel)

private def choices464 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,0,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,0,1])),
    ((1,2,4,5),(1,[0,0,0,1,0,0,1])),
    ((1,2,4,6),(1,[0,1,0,1,0,0,1])),
    ((1,2,4,7),(1,[0,1,0,1,0,0,1])),
    ((1,2,6,7),(0,[])),
    ((1,3,6,7),(0,[])),
    ((2,3,6,7),(0,[])),
    ((3,4,7,8),(0,[])),
    ((4,5,8,9),(-1,[-1,-1,-1,1,1,0,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_464 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history464) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,4),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices464 (by decide +kernel) with he | he | he | he | he | doneFalse
  · exact case_453 a H (carry_new hh he [(1,[2,-1,1,1,-1,1,-1,-1,1]),(1,[1,-1,-1,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_465 a H (add_fact he hh)
  · exact case_453 a H (carry_new hh he [(1,[2,1,1,1,-1,1,-1,1,-1]),(1,[1,0,-1,0,0,1,0,1])] (by decide +kernel))
  · exact case_453 a H (carry_new hh he [(1,[2,1,1,1,-1,-1,1,-1,1]),(1,[1,0,-1,0,0,0,1,0,1])] (by decide +kernel))
  · exact case_453 a H (carry_new hh he [(1,[2,1,3,1,-1,-1,-1,-1,-1])] (by decide +kernel))
  · exact doneFalse

private def choices463 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,3,6),(1,[1,0,1,0,0,1,1])),
    ((1,2,4,6),(1,[1,0,1,0,0,1])),
    ((1,2,5,6),(0,[])),
    ((3,4,6,7),(0,[])),
    ((4,5,8,9),(-1,[-1,-1,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_463 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history463) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices463 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_464 a H (add_fact he hh)
  · exact case_464 a H (carry_new hh he [(1,[1,-1,0,0,0,0,0,1])] (by decide +kernel))
  · exact case_457 a H (carry_new hh he [(1,[-1,1,1,0,-1,0,0,-1]),(1,[1,-1,0,0,1,0,0,1])] (by decide +kernel))
  · exact case_457 a H (carry_new hh he [(1,[-1,0,1])] (by decide +kernel))
  · exact doneFalse

set_option maxHeartbeats 4000000 in
private theorem case_468 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history468) : False := by
  exact finish_shape H _ hh
    ![0,1,2,3,4,7,9,10,11,13,14] 0 ![(1,[]),(1,[]),(1,[0,-1,0,0,0,0,0,0,1]),(1,[0,-1,0,0,0,0,0,1,1]),(1,[0,-1,0,0,0,0,0,1,2]),(1,[0,-2,0,0,1,0,0,2,3]),(1,[0,-3,1,0,1,0,0,2,4]),(1,[1,-3,1,0,1,0,0,2,5]),(1,[2,-3,1,0,1,1,-1,2,6]),(1,[2,-4,2,1,1,0,-1,2,7]),(1,[3,-4,2,1,1,1,-1,2,8])]
    (by decide +kernel) (by decide +kernel)

private def choices469 : List Choice :=
  [
    ((4,5,6,10),(1,[3,-3,4,1,-1,-2,-1,-1,3])),
    ((4,5,7,10),(1,[2,-2,3,1,-1,-1,-1,-1,2])),
    ((4,5,8,10),(1,[1,0,2,1,-1,-1,0,-1])),
    ((4,5,9,10),(-1,[-1,0,-1,0,1])),
    ((4,6,7,10),(1,[2,0,2,1,-1,-1,-1,-1])),
    ((4,6,8,10),(-1,[-1,0,-1,-1,1,1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,0,-1])),
    ((4,7,9,10),(-1,[0,-2,1,0,1,-1,0,1,2])),
    ((4,8,9,10),(-1,[1,-3,2,0,1,-1,-1,1,3]))]
set_option maxHeartbeats 4000000 in
private theorem case_469 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history469) : False := by
  exact split_right H hh 4 choices469 (by decide +kernel)

private def choices467 : List Choice :=
  [
    ((0,1,4,5),(1,[0,-1,0,1,0,0,1])),
    ((0,2,4,5),(1,[0,0,0,1])),
    ((1,2,4,5),(1,[0,0,0,1,0,0,1])),
    ((2,3,5,6),(1,[0,1,0,0,0,0,-1])),
    ((3,4,6,7),(0,[])),
    ((3,4,6,9),(1,[-1,1,1,0,0,-1])),
    ((3,4,7,9),(1,[-1,1,1,0,0,-1])),
    ((3,4,8,9),(1,[-1,1,1,0,-1])),
    ((3,5,8,9),(-1,[0,-1,-1,1,1,0,1,1])),
    ((4,5,8,9),(-1,[0,-1,-1,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_467 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history467) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(3,9),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices467 (by decide +kernel) with he | he | doneFalse
  · exact case_468 a H (add_fact he hh)
  · exact case_469 a H (add_fact he hh)
  · exact doneFalse

private def choices470 : List Choice :=
  [
    ((4,5,6,10),(1,[1,2,1,-1,0,-1,-1])),
    ((4,5,7,10),(1,[2,2,0,-1,0,-1,-1])),
    ((4,5,8,10),(1,[1,2,1,-1,-1,0,-1])),
    ((4,5,9,10),(-1,[-1,-1,0,1])),
    ((4,6,7,10),(1,[2,2,1,-1,-1,-1,-1])),
    ((4,6,8,10),(-1,[-1,-1,-1,1,1])),
    ((4,6,9,10),(-1,[-1])),
    ((4,7,8,10),(-1,[0,0,-1])),
    ((4,7,9,10),(-1,[0,0,0,0,-1])),
    ((4,8,9,10),(-1,[1,0,0,0,-1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_470 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history470) : False := by
  exact split_right H hh 4 choices470 (by decide +kernel)

private def choices466 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,3,4,5),(1,[0,0,1])),
    ((2,3,4,5),(1,[0,0,1])),
    ((3,4,5,6),(1,[1,0,0,0,0,0,-1])),
    ((3,4,5,9),(1,[2,1,0,0,-1,0,-1])),
    ((3,4,6,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,7,9),(1,[1,1,0,0,-1,0,-1])),
    ((3,4,8,9),(1,[1,1,0,-1,0,0,-1])),
    ((3,5,8,9),(-1,[-1,-1,1,1,0,1,1])),
    ((4,5,8,9),(-1,[-1,-1,1,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_466 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history466) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices466 (by decide +kernel) with he | he | doneFalse
  · exact case_467 a H (add_fact he hh)
  · exact case_470 a H (add_fact he hh)
  · exact doneFalse

private def choices473 : List Choice :=
  [
    ((3,4,5,10),(1,[3,-5,5,1,0,-2,-1,5,4])),
    ((3,4,6,10),(1,[3,-4,4,1,0,-2,-1,4,3])),
    ((3,4,7,10),(1,[2,-3,3,1,0,-1,-1,3,2])),
    ((3,4,8,10),(1,[1,-2,2,1,0,-1,0,2,1])),
    ((3,4,9,10),(1,[1,-1,1,0,0,0,0,1])),
    ((3,5,6,10),(1,[3,-3,4,1,-1,-2,-1,3,2])),
    ((3,5,7,10),(1,[2,-2,3,1,-1,-1,-1,2,1])),
    ((3,5,8,10),(1,[1,-1,2,1,-1,-1,0,1])),
    ((3,5,9,10),(-1,[-1,0,-1,0,1])),
    ((3,6,7,10),(1,[2,-1,2,1,-1,-1,-1,1])),
    ((3,6,8,10),(-1,[-1,0,-1,-1,1,1])),
    ((3,6,9,10),(-1,[-1,-1,0,0,1,0,0,1,2])),
    ((3,7,8,10),(-1,[0,-1,0,-1,1,0,0,1,2])),
    ((3,7,9,10),(-1,[0,-2,1,0,1,-1,0,2,3])),
    ((3,8,9,10),(-1,[1,-3,2,0,1,-1,-1,3,4]))]
set_option maxHeartbeats 4000000 in
private theorem case_473 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history473) : False := by
  exact split_right H hh 3 choices473 (by decide +kernel)

private def choices472 : List Choice :=
  [
    ((0,1,4,5),(1,[-1,0,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,0,1])),
    ((1,2,4,5),(1,[0,0,0,1,0,0,1])),
    ((1,2,4,6),(1,[-1,1,0,1,0,0,2,1])),
    ((1,2,5,6),(1,[0,1,0,0,0,0,1])),
    ((1,3,5,6),(1,[0,1])),
    ((2,3,5,6),(1,[-1,1,0,0,0,0,0,1])),
    ((2,3,5,9),(1,[-2,2,1,0,0,-1,1,2])),
    ((2,3,6,9),(1,[-1,1,1,0,0,-1,0,1])),
    ((2,4,6,9),(1,[-1,1,1,0,0,-1])),
    ((2,4,7,9),(1,[-1,1,1,0,0,-1])),
    ((2,4,8,9),(1,[-1,1,1,0,-1])),
    ((3,4,6,9),(1,[-1,1,1,0,0,-1,1])),
    ((3,4,7,9),(1,[-1,1,1,0,0,-1,1])),
    ((3,4,8,9),(1,[-1,1,1,0,-1,0,1])),
    ((5,6,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_472 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history472) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,7),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)] choices472 (by decide +kernel) with he | doneFalse
  · exact case_473 a H (add_fact he hh)
  · exact doneFalse

private def choices471 : List Choice :=
  [
    ((0,2,3,4),(-1,[0,0,0,0,0,0,-1])),
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((1,2,3,4),(0,[])),
    ((1,2,3,5),(1,[0,0,1,0,0,1,1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,3,6),(1,[1,0,0,0,0,1,1])),
    ((1,2,4,6),(1,[1,0,0,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1])),
    ((1,3,5,6),(1,[1])),
    ((2,3,5,6),(1,[1])),
    ((2,3,5,7),(1,[1])),
    ((2,3,5,9),(1,[2,1,0,0,-1,1])),
    ((2,3,7,9),(1,[1,1,0,0,-1])),
    ((2,3,8,9),(1,[1,1,0,-1])),
    ((2,4,8,9),(1,[1,1,0,-1,0,0,-1])),
    ((3,4,8,9),(1,[1,1,0,-1,0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_471 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history471) : False := by
  rcases split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(2,9),(3,5),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices471 (by decide +kernel) with he | doneFalse
  · exact case_472 a H (add_fact he hh)
  · exact doneFalse

private def choices474 : List Choice :=
  [
    ((0,1,4,5),(1,[0,0,1])),
    ((0,2,4,5),(1,[0,0,1])),
    ((0,1,4,6),(1,[1,0,-1,0,0,0,1])),
    ((0,1,5,6),(1,[1,0,-1,0,0,0,1])),
    ((0,2,4,6),(1,[0,0,1])),
    ((0,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((0,3,5,6),(1,[1])),
    ((1,2,4,5),(1,[0,0,1,0,0,1])),
    ((1,2,4,6),(1,[0,0,1,0,0,1])),
    ((1,2,5,6),(1,[1,0,0,0,0,1,1])),
    ((1,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((1,2,4,9),(1,[0,1,1,0,-1,1])),
    ((1,2,5,9),(1,[2,1,0,0,-1,2,2])),
    ((1,2,6,9),(1,[1,1,0,0,-1,1,1])),
    ((1,2,7,9),(1,[1,1,0,0,-1,1,1])),
    ((1,3,5,9),(1,[1,1,0,0,-1,0,1])),
    ((1,3,7,9),(1,[1,1,0,0,-1,0,1])),
    ((1,4,7,9),(1,[1,1,0,0,-1])),
    ((1,4,8,9),(1,[1,1,0,-1])),
    ((2,3,5,6),(1,[1,0,0,0,0,0,1])),
    ((2,3,5,7),(1,[1,0,0,0,0,0,1])),
    ((3,4,7,9),(1,[1,1,-1,0,-1])),
    ((3,4,8,9),(1,[1,1,-1,-1])),
    ((3,4,7,10),(1,[1,1,-1,1,-1])),
    ((3,4,8,10),(1,[1,1,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_474 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history474) : False := by
  exact split_collision H hh [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(1,9),(2,4),(2,5),(2,6),(2,7),(3,5),(3,7),(3,9),(3,10),(4,7),(4,8),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)] choices474 (by decide +kernel)

private def choices462 : List Choice :=
  [
    ((0,1,2,6),(1,[0,0,0,0,0,1])),
    ((0,1,3,6),(1,[0,0,0,0,0,1])),
    ((0,1,4,6),(1,[0,1])),
    ((0,1,5,6),(0,[])),
    ((0,2,3,6),(1,[0,1,0,0,1,1])),
    ((0,2,4,6),(1,[0,1])),
    ((0,2,5,6),(0,[])),
    ((0,3,4,6),(1,[0,1])),
    ((0,3,5,6),(0,[])),
    ((0,4,5,6),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_462 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history462) : False := by
  rcases split_left H hh 6 choices462 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_463 a H (add_fact he hh)
  · exact case_466 a H (add_fact he hh)
  · exact case_471 a H (add_fact he hh)
  · exact case_474 a H (add_fact he hh)
  · exact doneFalse

private def choices429 : List Choice :=
  [
    ((5,6,7,10),(0,[])),
    ((5,6,8,10),(0,[])),
    ((5,6,9,10),(0,[])),
    ((5,7,8,10),(0,[])),
    ((5,7,9,10),(-1,[0,-1])),
    ((5,8,9,10),(-1,[0,0,-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_429 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history429) : False := by
  rcases split_right H hh 5 choices429 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_430 a H (add_fact he hh)
  · exact case_442 a H (add_fact he hh)
  · exact case_450 a H (add_fact he hh)
  · exact case_462 a H (add_fact he hh)
  · exact doneFalse

private def choices140 : List Choice :=
  [
    ((0,1,2,5),(1,[0,0,0,1])),
    ((0,1,3,5),(1,[0,0,0,1])),
    ((0,1,4,5),(0,[])),
    ((0,2,3,5),(0,[])),
    ((0,2,4,5),(0,[])),
    ((0,3,4,5),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_140 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history140) : False := by
  rcases split_left H hh 5 choices140 (by decide +kernel) with he | he | he | he | doneFalse
  · exact case_141 a H (add_fact he hh)
  · exact case_274 a H (add_fact he hh)
  · exact case_370 a H (add_fact he hh)
  · exact case_429 a H (add_fact he hh)
  · exact doneFalse

private def choices2 : List Choice :=
  [
    ((6,7,8,10),(0,[])),
    ((6,7,9,10),(0,[])),
    ((6,8,9,10),(-1,[-1]))]
set_option maxHeartbeats 4000000 in
private theorem case_2 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history2) : False := by
  rcases split_right H hh 6 choices2 (by decide +kernel) with he | he | doneFalse
  · exact case_3 a H (add_fact he hh)
  · exact case_140 a H (add_fact he hh)
  · exact doneFalse

private def choices1 : List Choice :=
  [
    ((7,8,9,10),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_1 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history1) : False := by
  rcases split_right H hh 7 choices1 (by decide +kernel) with he | doneFalse
  · exact case_2 a H (add_fact he hh)
  · exact doneFalse

private def choices0 : List Choice :=
  [
    ((0,1,2,3),(0,[]))]
set_option maxHeartbeats 4000000 in
private theorem case_0 (a : Index → ℕ) (H : Assumptions a) (hh : facts a history0) : False := by
  rcases split_left H hh 3 choices0 (by decide +kernel) with he | doneFalse
  · exact case_1 a H (add_fact he hh)
  · exact doneFalse

theorem result : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1.H3 := by
  intro a hs hz hg hd hl hr root
  by_contra hn
  apply case_0 a ⟨hs,hz,hg,hd,Nat.lt_of_not_ge hn,hl,hr⟩
  exact add_fact root (by simp [facts])

end FirstRootCover

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1.H3 :=
  FirstRootCover.result
