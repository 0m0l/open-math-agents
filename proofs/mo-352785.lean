import OMAStatements.S_mo_352785
import Mathlib

/-!
# Exact counts of strict distance orders

The integer projection is equivalent to existence of a real first coordinate.
Strict inequalities make the last, zero-dimensional test particularly simple.
The signs are internal witnesses only. Counting permutations after the sign
test prevents configurations with the same ranking from being counted twice.
-/

open OMA.S_mo_352785
namespace DistanceOrders

variable {n : ℕ}

private noncomputable def dot (u : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (u i : ℝ) * x i

private def feasible (S : Finset (Row n)) : Prop :=
  ∃ x : Fin n → ℝ, ∀ u ∈ S, 0 < dot u x

private noncomputable def rest (u : Row (n+1)) (x : Fin n → ℝ) : ℝ :=
  dot (fun i => u i.succ) x

private theorem split_dot (u : Row (n+1)) (x : Fin (n+1) → ℝ) :
    dot u x = (u 0 : ℝ) * x 0 + rest u (fun i => x i.succ) :=
  Fin.sum_univ_succ _

private theorem dot_combine (u v : Row (n+1)) (x : Fin n → ℝ) :
    dot (combine u v) x = (u 0 : ℝ) * rest v x - (v 0 : ℝ) * rest u x := by
  simp only [dot, combine, rest, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- A finite family of strict lower and upper bounds can also be one-sided. -/
private theorem fit_between {α : Type} (P N : Finset α) (f : α → ℝ)
    (h : ∀ u ∈ P, ∀ v ∈ N, f u < f v) :
    ∃ t : ℝ, (∀ u ∈ P, f u < t) ∧ (∀ v ∈ N, t < f v) := by
  by_cases hp : P.Nonempty
  · obtain ⟨u,hu,hmax⟩ := P.exists_max_image f hp
    by_cases hn : N.Nonempty
    · obtain ⟨v,hv,hmin⟩ := N.exists_min_image f hn
      obtain ⟨t,ht,ht'⟩ := exists_between (h u hu v hv)
      exact ⟨t, fun a ha => lt_of_le_of_lt (hmax a ha) ht,
        fun a ha => ht'.trans_le (hmin a ha)⟩
    · exact ⟨f u + 1, fun a ha => lt_of_le_of_lt (hmax a ha) (lt_add_one _),
        fun a ha => (hn ⟨a,ha⟩).elim⟩
  · by_cases hn : N.Nonempty
    · obtain ⟨v,hv,hmin⟩ := N.exists_min_image f hn
      exact ⟨f v - 1, fun a ha => (hp ⟨a,ha⟩).elim,
        fun a ha => (sub_one_lt _).trans_le (hmin a ha)⟩
    · exact ⟨0, fun a ha => (hp ⟨a,ha⟩).elim, fun a ha => (hn ⟨a,ha⟩).elim⟩

private theorem eliminate (S : Finset (Row (n+1))) : feasible S ↔ feasible (project S) := by
  constructor
  · rintro ⟨x,hx⟩
    let y : Fin n → ℝ := fun i => x i.succ
    have base (u : Row (n+1)) (hu : u ∈ S) : 0 < (u 0 : ℝ) * x 0 + rest u y := by
      rw [← split_dot]
      exact hx u hu
    refine ⟨y, ?_⟩
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
      change 0 < rest u y
      simpa [he] using base u hu
    · obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_product, Finset.mem_filter] at huv
      obtain ⟨⟨hu,up⟩,hv,vn⟩ := huv
      have up' : (0 : ℝ) < u 0 := by exact_mod_cast up
      have vn' : (v 0 : ℝ) < 0 := by exact_mod_cast vn
      rw [dot_combine]
      nlinarith only [mul_pos up' (base v hv), mul_neg_of_neg_of_pos vn' (base u hu)]
  · rintro ⟨y,hy⟩
    let P := S.filter fun u => 0 < u 0
    let N := S.filter fun u => u 0 < 0
    let f : Row (n+1) → ℝ := fun u => -rest u y / (u 0 : ℝ)
    have good : ∀ u ∈ P, ∀ v ∈ N, f u < f v := by
      intro u hu v hv
      have up : (0 : ℝ) < u 0 := by exact_mod_cast (Finset.mem_filter.mp hu).2
      have vn : (v 0 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp hv).2
      have hh : combine u v ∈ project S :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩))
      have hy' := hy _ hh
      rw [dot_combine] at hy'
      change -rest u y / (u 0 : ℝ) < -rest v y / (v 0 : ℝ)
      rw [show -rest v y / (v 0 : ℝ) = rest v y / -(v 0 : ℝ) by rw [div_neg, neg_div],
        div_lt_div_iff₀ up (neg_pos.mpr vn)]
      linarith only [hy']
    obtain ⟨t,lower,upper⟩ := fit_between P N f good
    refine ⟨Fin.cons t y, ?_⟩
    intro u hu
    rw [split_dot]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (u 0) 0 with neg | zero | pos
    · have vn : (u 0 : ℝ) < 0 := by exact_mod_cast neg
      have h := (lt_div_iff_of_neg vn).mp (upper u (Finset.mem_filter.mpr ⟨hu,neg⟩))
      linarith only [h]
    · have h : (fun i : Fin n => u i.succ) ∈ project S :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨u,Finset.mem_filter.mpr ⟨hu,zero⟩,rfl⟩))
      simpa [zero,rest] using hy _ h
    · have up : (0 : ℝ) < u 0 := by exact_mod_cast pos
      have h := (div_lt_iff₀ up).mp (lower u (Finset.mem_filter.mpr ⟨hu,pos⟩))
      linarith only [h]

private theorem decide_rows (S : Finset (Row n)) : feasible S ↔ passes n S = true := by
  induction n with
  | zero =>
    simp only [passes, decide_eq_true_eq]
    constructor
    · rintro ⟨x,hx⟩
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨u,hu⟩
      simpa [dot] using hx u hu
    · rintro rfl
      exact ⟨0,by simp⟩
  | succ n ih => exact (eliminate S).trans (ih _)

private theorem dot_diff (o : Edge n → Bool) (e : Edge n) (x : Fin n → ℝ) :
    dot (diffRow o e) x =
    if o e then x e.val.2 - x e.val.1 else -(x e.val.2 - x e.val.1) := by
  let d : Row n := fun i => (if i = e.val.2 then 1 else 0) - (if i = e.val.1 then 1 else 0)
  have calcD : dot d x = x e.val.2 - x e.val.1 := by
    unfold dot d
    simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have negD : dot (-d) x = -(dot d x) := by
    simp only [dot,Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  change dot (if o e then d else -d) x = _
  split
  · exact calcD
  · exact negD.trans (congrArg Neg.neg calcD)

private theorem dot_sub (u v : Row n) (x : Fin n → ℝ) :
    dot (u - v) x = dot u x - dot v x := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private theorem row_spec (σ : Ranking n) (o : Edge n → Bool) (x : Fin n → ℝ) :
    (∀ u ∈ rows σ o, 0 < dot u x) ↔
    (∀ e, 0 < dot (diffRow o e) x) ∧
    (∀ e f, σ e < σ f → dot (diffRow o e) x < dot (diffRow o f) x) := by
  constructor
  · intro h
    refine ⟨fun e => h _ (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))), ?_⟩
    intro e f hef
    have hmem : diffRow o f - diffRow o e ∈ rows σ o :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(e,f), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hef⟩,rfl⟩))
    exact sub_pos.mp (by rw [← dot_sub]; exact h _ hmem)
  · rintro ⟨hp,hle⟩ u hu
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
      exact hp e
    · obtain ⟨⟨e,f⟩,h,rfl⟩ := Finset.mem_image.mp hu
      rw [dot_sub, sub_pos]
      exact hle e f (Finset.mem_filter.mp h).2

private theorem orientation (sorted : Bool) (σ : Ranking n) :
    realizable sorted σ ↔
      ∃ o : Edge n → Bool, (sorted = true → o = fun _ => true) ∧ feasible (rows σ o) := by
  constructor
  · rintro ⟨x,inj,ord,ranks⟩
    let o := fun e : Edge n => decide (x e.val.1 < x e.val.2)
    have pos (e : Edge n) : 0 < gap x e :=
      abs_pos.mpr (sub_ne_zero.mpr (inj.ne e.property.ne'))
    have eq (e : Edge n) : dot (diffRow o e) x = gap x e := by
      rw [dot_diff]
      unfold gap
      by_cases h : x e.val.1 < x e.val.2
      · simp [o,h,abs_of_pos (sub_pos.mpr h)]
      · simp [o,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    refine ⟨o, ?_, x, (row_spec σ o x).mpr ⟨?_,?_⟩⟩
    · intro hs
      funext e
      exact decide_eq_true (ord hs e.property)
    · intro e
      rw [eq]
      exact pos e
    · intro e f h
      rw [eq, eq]
      exact ranks e f h
  · rintro ⟨o,hos,x,hx⟩
    obtain ⟨hp,hr⟩ := (row_spec σ o x).mp hx
    have eq (e : Edge n) : gap x e = dot (diffRow o e) x := by
      rw [← abs_of_pos (hp e),dot_diff]
      cases h : o e <;> simp only [gap, Bool.false_eq_true, if_false, if_true, abs_neg]
    have ne (i j : Fin n) (h : i < j) : x i ≠ x j := by
      let e : Edge n := ⟨(i,j),h⟩
      have p : 0 < gap x e := by rw [eq]; exact hp e
      intro hij
      change 0 < |x j - x i| at p
      simp [hij] at p
    refine ⟨x,?_,?_,?_⟩
    · intro i j h
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact (ne i j lt h).elim
      · rfl
      · exact (ne j i gt h.symm).elim
    · intro hs i j hij
      have h := hp ⟨(i,j),hij⟩
      rw [dot_diff,hos hs,if_pos rfl] at h
      exact sub_pos.mp h
    · intro e f h
      rw [eq,eq]
      exact hr e f h

private theorem criterion (sorted : Bool) (σ : Ranking n) :
    realizable sorted σ ↔ test sorted σ = true := by
  rw [orientation]
  cases sorted with
  | false =>
    simp only [test, Bool.false_eq_true, if_false, decide_eq_true_eq,
      false_implies, true_and, decide_rows]
  | true =>
    simp only [test, if_true, true_implies, decide_rows, exists_eq_left]

end DistanceOrders

theorem OMA.solution : type_of% @OMA.S_mo_352785.main := by
  intro n sorted
  refine ⟨DistanceOrders.criterion sorted, ?_⟩
  unfold countOrders
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext σ
  simp [DistanceOrders.criterion]
