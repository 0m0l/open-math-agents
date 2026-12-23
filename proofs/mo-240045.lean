import OMAStatements.S_mo_240045
import Mathlib.Tactic.Abel

open OMA.S_mo_240045

section Helpers

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

private lemma my_mul_sum {α R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset α) (f : α → R) (a : R) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mul_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

private lemma my_sum_mul {α R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset α) (f : α → R) (a : R) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_mul]
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]


private lemma my_sum_comm {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α → β → M) :
    ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.sum_const_zero]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [ih, Finset.sum_add_distrib]

private lemma comm_add_right (x y z : E) :
    comm x (y + z) = comm x y + comm x z := by
  simp only [OMA.S_mo_240045.comm, mul_add, add_mul]
  abel

private lemma comm_add_left (x y z : E) :
    comm (x + y) z = comm x z + comm y z := by
  simp only [OMA.S_mo_240045.comm, mul_add, add_mul]
  abel

private lemma comm_sub_left (x y z : E) :
    comm (x - y) z = comm x z - comm y z := by
  simp only [OMA.S_mo_240045.comm, sub_mul, mul_sub]
  abel

private lemma comm_sub_right (x y z : E) :
    comm x (y - z) = comm x y - comm x z := by
  simp only [OMA.S_mo_240045.comm, sub_mul, mul_sub]
  abel

private lemma comm_neg_left (x y : E) :
    comm (-x) y = -comm x y := by
  simp only [OMA.S_mo_240045.comm, neg_mul, mul_neg]
  abel

private lemma comm_smul_right (x : E) (c : k) (y : E) :
    comm x (c • y) = c • comm x y := by
  simp only [OMA.S_mo_240045.comm, Algebra.mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma comm_algebraMap_right (x : E) (c : k) :
    comm x (algebraMap k E c) = 0 := by
  simp only [OMA.S_mo_240045.comm, Algebra.commutes, sub_self]

private lemma comm_one_left (x : E) : comm (1 : E) x = 0 := by
  simp only [OMA.S_mo_240045.comm, one_mul, mul_one, sub_self]

private lemma comm_one_right (x : E) : comm x (1 : E) = 0 := by
  simp only [OMA.S_mo_240045.comm, one_mul, mul_one, sub_self]

private lemma comm_mul_right (x y z : E) :
    comm x (y * z) = comm x y * z + y * comm x z := by
  simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]
  abel

private lemma comm_jacobi_symm (e x y : E) (hxy : x * y = y * x) :
    comm x (comm e y) = comm y (comm e x) := by
  simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]
  have h1 : x * (y * e) = y * (x * e) := by rw [← mul_assoc, hxy, mul_assoc]
  have h2 : e * (y * x) = e * (x * y) := by rw [hxy]
  rw [h1, h2]
  abel

private lemma ideal_sub {I : E → Prop} (hI : IsTwoSidedIdeal I) {x y : E}
    (hx : I x) (hy : I y) : I (x - y) := by
  rw [sub_eq_add_neg]
  exact hI.1 x (-y) hx (hI.2.1 y hy)

private lemma ideal_zero_of_exists {I : E → Prop} (hI : IsTwoSidedIdeal I)
    {x : E} (hx : I x) : I 0 := by
  have h := hI.2.2.1 x 0 hx
  rwa [mul_zero] at h

private lemma comm_splitting_mem {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {e : Fin n → E} (he : IsSplitting Ep Em e)
    (i : Fin n) (x : E) :
    Ep i (comm (e i) x) ∧ Em i (comm (e i) x) := by
  constructor
  · exact ideal_sub (hC i).1 ((hC i).1.2.2.1 _ _ (he i).1) ((hC i).1.2.2.2 _ _ (he i).1)
  · have hEq : comm (e i) x = -comm (1 - e i) x := by
      rw [comm_sub_left, comm_one_left, zero_sub, neg_neg]
    rw [hEq]
    exact (hC i).2.2.1 _
      (ideal_sub (hC i).2 ((hC i).2.2.2.1 _ _ (he i).2) ((hC i).2.2.2.2 _ _ (he i).2))

private lemma etr_add {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {x y : E} (hx : ETr Ep Em x) (hy : ETr Ep Em y) : ETr Ep Em (x + y) :=
  fun i => ⟨(hC i).1.1 _ _ (hx i).1 (hy i).1, (hC i).2.1 _ _ (hx i).2 (hy i).2⟩

private lemma etr_neg {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {x : E} (hx : ETr Ep Em x) : ETr Ep Em (-x) :=
  fun i => ⟨(hC i).1.2.1 _ (hx i).1, (hC i).2.2.1 _ (hx i).2⟩

private lemma etr_sub {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {x y : E} (hx : ETr Ep Em x) (hy : ETr Ep Em y) : ETr Ep Em (x - y) :=
  fun i => ⟨ideal_sub (hC i).1 (hx i).1 (hy i).1, ideal_sub (hC i).2 (hx i).2 (hy i).2⟩

private lemma etr_mul_right {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {x : E} (hx : ETr Ep Em x) (y : E) : ETr Ep Em (x * y) :=
  fun i => ⟨(hC i).1.2.2.1 _ _ (hx i).1, (hC i).2.2.2.1 _ _ (hx i).2⟩

private lemma etr_mul_left {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    (y : E) {x : E} (hx : ETr Ep Em x) : ETr Ep Em (y * x) :=
  fun i => ⟨(hC i).1.2.2.2 _ _ (hx i).1, (hC i).2.2.2.2 _ _ (hx i).2⟩


private lemma etr_comm_left {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {x : E} (hx : ETr Ep Em x) (y : E) : ETr Ep Em (comm x y) :=
  etr_sub hC (etr_mul_right hC hx y) (etr_mul_left hC y hx)

private lemma etr_zero_of_split {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {e : Fin n → E} (he : IsSplitting Ep Em e) :
    ETr Ep Em 0 :=
  fun i => ⟨ideal_zero_of_exists (hC i).1 (he i).1, ideal_zero_of_exists (hC i).2 (he i).2⟩

private lemma tr_zero_of_etr {n : ℕ} {Ep Em : Fin n → E → Prop} {tr : E → k}
    (hTr : IsTraceMap Ep Em tr) (h0 : ETr Ep Em 0) : tr 0 = 0 := by
  have h := hTr.2.1 (0 : k) 0 h0
  simpa only [zero_smul, zero_mul] using h

private lemma tr_neg {n : ℕ} {Ep Em : Fin n → E → Prop} {tr : E → k}
    (hTr : IsTraceMap Ep Em tr) {x : E} (hx : ETr Ep Em x) : tr (-x) = -tr x := by
  have h := hTr.2.1 (-1 : k) x hx
  simpa only [neg_smul, one_smul, neg_mul, one_mul] using h

private lemma tr_sub {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {x y : E} (hx : ETr Ep Em x) (hy : ETr Ep Em y) :
    tr (x - y) = tr x - tr y := by
  rw [sub_eq_add_neg, hTr.1 _ _ hx (etr_neg hC hy), tr_neg hTr hy, sub_eq_add_neg]

private lemma tr_comm_eq_zero_of_left {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {x : E} (hx : ETr Ep Em x) (y : E) :
    tr (comm x y) = 0 :=
  hTr.2.2 x y (etr_mul_right hC hx y) (etr_mul_left hC y hx)

private lemma tr_mul_comm_of_prod {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {x y : E} (hxy : ETr Ep Em (x * y)) (hyx : ETr Ep Em (y * x)) :
    tr (x * y) = tr (y * x) := by
  have h0 : tr (x * y - y * x) = 0 := hTr.2.2 x y hxy hyx
  rw [tr_sub hC hTr hxy hyx] at h0
  exact sub_eq_zero.mp h0

private lemma tr_mul_comm {n : ℕ} {Ep Em : Fin n → E → Prop} (hC : IsCubicDecomp Ep Em)
    {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {x : E} (hx : ETr Ep Em x) (y : E) :
    tr (x * y) = tr (y * x) :=
  tr_mul_comm_of_prod hC hTr (etr_mul_right hC hx y) (etr_mul_left hC y hx)

private lemma tr_comm_left_of_comm {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {a b z : E} (hab : a * b = b * a) (hz : ETr Ep Em z) :
    tr (a * comm b z) = 0 := by
  have h1 : a * comm b z = (b * a) * z - (a * z) * b := by
    simp only [OMA.S_mo_240045.comm, mul_sub, mul_assoc]
    rw [← mul_assoc a b z, hab, mul_assoc]
  rw [h1, tr_sub hC hTr (etr_mul_left hC (b * a) hz) (etr_mul_right hC (etr_mul_left hC a hz) b)]
  rw [tr_mul_comm hC hTr (etr_mul_left hC a hz) b, ← mul_assoc, sub_self]

private lemma tr_sum {α : Type*} {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    (h0 : ETr Ep Em 0) (s : Finset α) (F : α → E) (hF : ∀ a ∈ s, ETr Ep Em (F a)) :
    tr (∑ a ∈ s, F a) = ∑ a ∈ s, tr (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tr_zero_of_etr hTr h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hFa : ETr Ep Em (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ b ∈ s, ETr Ep Em (F b) := fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have hSumETr : ETr Ep Em (∑ b ∈ s, F b) := by
      clear hF ih hFa ha
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using h0
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact etr_add hC (hFs b (Finset.mem_insert_self b t))
          (iht (fun c hc => hFs c (Finset.mem_insert_of_mem hc)))
    rw [hTr.1 _ _ hFa hSumETr, ih hFs]

/-- Ordered product of `F` over a list, starting at `1`. -/
private def listProd {α : Type*} (l : List α) (F : α → E) : E :=
  l.foldl (fun acc x => acc * F x) 1

private lemma foldl_mul_left {α : Type*} (l : List α) (F : α → E) (a b : E) :
    l.foldl (fun acc x => acc * F x) (a * b) = a * l.foldl (fun acc x => acc * F x) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, mul_assoc]
    exact ih (b * F x)

private lemma foldl_eq_mul_listProd {α : Type*} (l : List α) (F : α → E) (a : E) :
    l.foldl (fun acc x => acc * F x) a = a * listProd l F := by
  simpa only [listProd, mul_one] using foldl_mul_left l F a 1

private lemma listProd_nil {α : Type*} (F : α → E) : listProd ([] : List α) F = 1 := rfl

private lemma listProd_cons {α : Type*} (x : α) (xs : List α) (F : α → E) :
    listProd (x :: xs) F = F x * listProd xs F := by
  unfold listProd
  simp only [List.foldl_cons, one_mul]
  exact foldl_eq_mul_listProd xs F (F x)

private lemma listProd_append {α : Type*} (l₁ l₂ : List α) (F : α → E) :
    listProd (l₁ ++ l₂) F = listProd l₁ F * listProd l₂ F := by
  unfold listProd
  rw [List.foldl_append]
  exact foldl_eq_mul_listProd l₂ F (l₁.foldl (fun acc x => acc * F x) 1)

private lemma listProd_congr {α : Type*} {l : List α} {F G : α → E}
    (h : ∀ x ∈ l, F x = G x) : listProd l F = listProd l G := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listProd_cons, listProd_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma listProd_mem_ideal {α : Type*} {I : E → Prop} (hI : IsTwoSidedIdeal I)
    (l : List α) (F : α → E) {x : α} (hx : x ∈ l) (hFx : I (F x)) :
    I (listProd l F) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [listProd_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hI.2.2.1 _ _ hFx
    · exact hI.2.2.2 _ _ (ih hmem)

private lemma listProd_finRange_mem_ETr {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) (F : Fin n → E)
    (hF : ∀ i : Fin n, Ep i (F i) ∧ Em i (F i)) :
    ETr Ep Em (listProd (List.finRange n) F) := by
  intro i
  exact ⟨listProd_mem_ideal (hC i).1 _ _ (List.mem_finRange i) (hF i).1,
         listProd_mem_ideal (hC i).2 _ _ (List.mem_finRange i) (hF i).2⟩

private lemma finRange_split (n : ℕ) (r : Fin n) :
    List.finRange n = (List.finRange n).take r.1 ++ r :: (List.finRange n).drop (r.1 + 1) := by
  have hlt : r.1 < (List.finRange n).length := by simpa only [List.length_finRange] using r.2
  have hget : (List.finRange n)[r.1] = r := List.getElem_finRange hlt
  conv_lhs => rw [← List.take_append_drop r.1 (List.finRange n)]
  congr 1
  rw [List.drop_eq_getElem_cons hlt, hget]

private lemma listProd_finRange_split {n : ℕ} (F : Fin n → E) (r : Fin n) :
    listProd (List.finRange n) F =
      listProd ((List.finRange n).take r.1) F * F r *
      listProd ((List.finRange n).drop (r.1 + 1)) F := by
  conv_lhs => rw [finRange_split n r]
  rw [listProd_append, listProd_cons, mul_assoc]

private lemma mem_take_finRange_lt {n : ℕ} {r i : Fin n}
    (hi : i ∈ (List.finRange n).take r.1) : i.1 < r.1 := by
  rw [List.mem_iff_getElem] at hi
  rcases hi with ⟨j, hj, rfl⟩
  have hlen : j < r.1 := by
    rw [List.length_take, List.length_finRange] at hj
    exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hlt : j < (List.finRange n).length := by
    rw [List.length_finRange]
    exact lt_trans hlen r.2
  rw [List.getElem_take]
  simpa only [List.getElem_finRange hlt, Fin.val_cast] using hlen

private lemma mem_drop_finRange_gt {n : ℕ} {r i : Fin n}
    (hi : i ∈ (List.finRange n).drop (r.1 + 1)) : r.1 < i.1 := by
  rw [List.mem_iff_getElem] at hi
  rcases hi with ⟨j, hj, rfl⟩
  rw [List.length_drop, List.length_finRange] at hj
  have hlt : r.1 + 1 + j < n := by omega
  rw [List.getElem_drop]
  have hlt' : r.1 + 1 + j < (List.finRange n).length := by
    simpa only [List.length_finRange] using hlt
  rw [List.getElem_finRange hlt']
  simp only [Fin.val_cast]
  omega

private lemma listProd_finRange_update {n : ℕ} (F : Fin n → E) (r : Fin n) (x : E) :
    listProd (List.finRange n) (Function.update F r x) =
      listProd ((List.finRange n).take r.1) F * x *
      listProd ((List.finRange n).drop (r.1 + 1)) F := by
  rw [listProd_finRange_split (Function.update F r x) r, Function.update_self]
  congr 1
  · congr 1
    refine listProd_congr (fun i hi => ?_)
    have hne : i ≠ r := fun h => by have hlt := mem_take_finRange_lt hi; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
    exact Function.update_of_ne hne x F
  · refine listProd_congr (fun i hi => ?_)
    have hne : i ≠ r := fun h => by have hgt := mem_drop_finRange_gt hi; rw [h] at hgt; exact Nat.lt_irrefl _ hgt
    exact Function.update_of_ne hne x F

private lemma my_fin_sum_univ_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin (m + 1) → M) :
    ∑ j : Fin (m + 1), g j = g 0 + ∑ j : Fin m, g j.succ := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (0 : Fin (m + 1)) (Finset.univ.image Fin.succ) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) x
  have hnotmem : (0 : Fin (m + 1)) ∉ Finset.univ.image Fin.succ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j => Fin.succ_ne_zero j
  rw [huniv, Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => Fin.succ_injective m h)]

private lemma comm_listProd_eq_sum {α : Type*} (c : E) (l : List α) (F : α → E) :
    comm c (listProd l F) =
      ∑ j : Fin l.length,
        listProd (l.take j.1) F * comm c (F (l.get j)) * listProd (l.drop (j.1 + 1)) F := by
  induction l with
  | nil =>
    simp only [listProd_nil, comm_one_right, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | cons x xs ih =>
    rw [listProd_cons, comm_mul_right, ih, my_mul_sum]
    symm
    refine (my_fin_sum_univ_succ (m := xs.length) (fun j : Fin (x :: xs).length =>
      listProd ((x :: xs).take j.1) F * comm c (F ((x :: xs).get j)) *
        listProd ((x :: xs).drop (j.1 + 1)) F)).trans ?_
    congr 1
    · simp only [Fin.val_zero, List.take_zero, listProd_nil, one_mul, List.get_eq_getElem,
        List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_succ, List.take_succ_cons, listProd_cons, List.get_eq_getElem,
        List.getElem_cons_succ, List.drop_succ_cons, mul_assoc]

private lemma comm_listProd_finRange {n : ℕ} (c : E) (F : Fin n → E) :
    comm c (listProd (List.finRange n) F) =
      ∑ j : Fin n, listProd (List.finRange n) (Function.update F j (comm c (F j))) := by
  rw [comm_listProd_eq_sum]
  let e : Fin (List.finRange n).length ≃ Fin n := finCongr (List.length_finRange)
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  have hjval : (e j).1 = j.1 := rfl
  have hget : (List.finRange n).get j = e j := by
    simp only [List.get_eq_getElem, List.getElem_finRange]
    exact Fin.ext rfl
  rw [hget, listProd_finRange_update, hjval]

private lemma comm_take_finRange {n : ℕ} (c : E) (F : Fin n → E) (p : Fin n) :
    comm c (listProd ((List.finRange n).take p.1) F) =
      ∑ j : Fin n, if j.1 < p.1 then
        listProd ((List.finRange n).take j.1) F * comm c (F j) *
        listProd (((List.finRange n).take p.1).drop (j.1 + 1)) F
      else 0 := by
  rw [comm_listProd_eq_sum]
  have hlen : ((List.finRange n).take p.1).length = p.1 := by
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt p.2)]
  rw [← Finset.sum_filter]
  let φ : Fin ((List.finRange n).take p.1).length → Fin n :=
    fun j => ⟨j.1, by have := j.2; omega⟩
  refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
  · intro j _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := j.2; dsimp only [φ]; omega
  · intro j₁ _ j₂ _ hEq
    have hval : (φ j₁).1 = (φ j₂).1 := congrArg Fin.val hEq
    exact Fin.ext hval
  · intro j hj
    have hjp : j.1 < p.1 := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    have hjp : j.1 < p.1 := by have := j.2; omega
    have htake : ((List.finRange n).take p.1).take j.1 = (List.finRange n).take j.1 := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjp)]
    have hget : ((List.finRange n).take p.1).get j = φ j := by
      simp only [List.get_eq_getElem, List.getElem_take, List.getElem_finRange]
      exact Fin.ext rfl
    rw [htake, hget]

private lemma comm_drop_finRange {n : ℕ} (c : E) (F : Fin n → E) (p : Fin n) :
    comm c (listProd ((List.finRange n).drop (p.1 + 1)) F) =
      ∑ j : Fin n, if p.1 < j.1 then
        listProd (((List.finRange n).drop (p.1 + 1)).take (j.1 - (p.1 + 1))) F *
        comm c (F j) *
        listProd ((List.finRange n).drop (j.1 + 1)) F
      else 0 := by
  rw [comm_listProd_eq_sum]
  have hlen : ((List.finRange n).drop (p.1 + 1)).length = n - (p.1 + 1) := by
    rw [List.length_drop, List.length_finRange]
  rw [← Finset.sum_filter]
  let φ : Fin ((List.finRange n).drop (p.1 + 1)).length → Fin n :=
    fun j => ⟨p.1 + 1 + j.1, by have := j.2; omega⟩
  refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
  · intro j _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [φ]
    omega
  · intro j₁ _ j₂ _ hEq
    have hval : p.1 + 1 + j₁.1 = p.1 + 1 + j₂.1 := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  · intro j hj
    have hpj : p.1 < j.1 := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.1 - (p.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [φ]; omega)⟩
  · intro j _
    have hsub : (φ j).1 - (p.1 + 1) = j.1 := by dsimp only [φ]; omega
    have hdrop : ((List.finRange n).drop (p.1 + 1)).drop (j.1 + 1) =
        (List.finRange n).drop ((φ j).1 + 1) := by
      have hidx : p.1 + 1 + (j.1 + 1) = (φ j).1 + 1 := by dsimp only [φ]; omega
      rw [List.drop_drop, hidx]
    have hget : ((List.finRange n).drop (p.1 + 1)).get j = φ j := by
      simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_finRange]
      exact Fin.ext rfl
    rw [hsub, hdrop, hget]

private lemma take_drop_split_lt {n : ℕ} (F : Fin n → E) {j p : Fin n} (hjp : j.1 < p.1)
    (x y : E) :
    listProd ((List.finRange n).take j.1) F * x *
    listProd (((List.finRange n).take p.1).drop (j.1 + 1)) F * y *
    listProd ((List.finRange n).drop (p.1 + 1)) F =
    listProd (List.finRange n) (Function.update (Function.update F p y) j x) := by
  have hne : j ≠ p := fun h => Nat.lt_irrefl j.1 (h ▸ hjp)
  have h1 : (List.finRange n).take p.1 =
      (List.finRange n).take j.1 ++ j :: ((List.finRange n).take p.1).drop (j.1 + 1) := by
    have hlen : j.1 < ((List.finRange n).take p.1).length := by
      rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt p.2)]
      exact hjp
    conv_lhs => rw [← List.take_append_drop j.1 ((List.finRange n).take p.1)]
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjp), List.drop_eq_getElem_cons hlen]
    congr 1
    congr 1
    rw [List.getElem_take]
    exact List.getElem_finRange (by simpa only [List.length_finRange] using j.2)
  rw [listProd_finRange_update (Function.update F p y) j x]
  have hpref : listProd ((List.finRange n).take j.1) (Function.update F p y) =
      listProd ((List.finRange n).take j.1) F := by
    refine listProd_congr (fun i hi => ?_)
    have hip : i ≠ p := fun h => by
      have := mem_take_finRange_lt hi
      rw [h] at this
      omega
    exact Function.update_of_ne hip y F
  have hsuff : listProd ((List.finRange n).drop (j.1 + 1)) (Function.update F p y) =
      listProd (((List.finRange n).take p.1).drop (j.1 + 1)) F * y *
      listProd ((List.finRange n).drop (p.1 + 1)) F := by
    have hdrop_split : (List.finRange n).drop (j.1 + 1) =
        ((List.finRange n).take p.1).drop (j.1 + 1) ++
        p :: (List.finRange n).drop (p.1 + 1) := by
      have hfull := finRange_split n p
      rw [h1, List.append_assoc, List.cons_append] at hfull
      have hdrop := congrArg (List.drop (j.1 + 1)) hfull
      have hlen_take : ((List.finRange n).take j.1).length = j.1 := by
        rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt j.2)]
      have hnil : ((List.finRange n).take j.1).drop (j.1 + 1) = [] :=
        List.drop_eq_nil_of_le (by rw [hlen_take]; omega)
      rw [List.drop_append, hnil, List.nil_append] at hdrop
      have hsub : j.1 + 1 - ((List.finRange n).take j.1).length = 1 := by rw [hlen_take]; omega
      rw [hsub, List.drop_succ_cons, List.drop_zero] at hdrop
      exact hdrop
    rw [hdrop_split, listProd_append, listProd_cons, Function.update_self, ← mul_assoc]
    congr 1
    · congr 1
      refine listProd_congr (fun i hi => ?_)
      have hi_take : i ∈ (List.finRange n).take p.1 := List.mem_of_mem_drop hi
      have hip : i ≠ p := fun h => by have hlt := mem_take_finRange_lt hi_take; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      exact Function.update_of_ne hip y F
    · refine listProd_congr (fun i hi => ?_)
      have hip : i ≠ p := fun h => by have hgt := mem_drop_finRange_gt hi; rw [h] at hgt; exact Nat.lt_irrefl _ hgt
      exact Function.update_of_ne hip y F
  rw [hpref, hsuff]
  simp only [mul_assoc]

private lemma drop_take_split_gt {n : ℕ} (F : Fin n → E) {p j : Fin n} (hpj : p.1 < j.1)
    (x y : E) :
    listProd ((List.finRange n).take p.1) F * x *
    listProd (((List.finRange n).drop (p.1 + 1)).take (j.1 - (p.1 + 1))) F * y *
    listProd ((List.finRange n).drop (j.1 + 1)) F =
    listProd (List.finRange n) (Function.update (Function.update F p x) j y) := by
  have h1 : ((List.finRange n).take j.1).drop (p.1 + 1) =
      ((List.finRange n).drop (p.1 + 1)).take (j.1 - (p.1 + 1)) := by
    rw [List.drop_take]
  rw [← h1]
  have hswap : Function.update (Function.update F p x) j y =
      Function.update (Function.update F j y) p x :=
    Function.update_comm (fun h => by rw [h] at hpj; exact Nat.lt_irrefl _ hpj) x y F
  rw [hswap]
  exact take_drop_split_lt F hpj x y

/-- Signed permutation sum vanishes when the summand is invariant under `σ ↦ σ * swap a b`. -/
private lemma sum_perm_swap_right_cancel {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (G : Equiv.Perm (Fin n) → k)
    (hG : ∀ σ : Equiv.Perm (Fin n), G (σ * Equiv.swap a b) = G σ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k) * G σ = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap a b) ?_ ?_ ?_ ?_
  · intro σ _
    rw [hG σ, map_mul, Equiv.Perm.sign_swap hab]
    simp only [Units.val_neg, mul_neg, mul_one, Int.cast_neg, neg_mul, add_neg_cancel]
  · intro σ _ _ hEq
    have h1 : Equiv.swap a b = 1 := mul_left_cancel (by simpa only [mul_one] using hEq)
    have h2 : (Equiv.swap a b) a = (1 : Equiv.Perm (Fin n)) a := congrArg (fun τ => τ a) h1
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hab h2.symm
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Signed permutation sum vanishes when the summand is invariant under `σ ↦ swap a b * σ`. -/
private lemma sum_perm_swap_left_cancel {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (G : Equiv.Perm (Fin n) → k)
    (hG : ∀ σ : Equiv.Perm (Fin n), G (Equiv.swap a b * σ) = G σ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k) * G σ = 0 := by
  refine Finset.sum_involution (fun σ _ => Equiv.swap a b * σ) ?_ ?_ ?_ ?_
  · intro σ _
    rw [hG σ, map_mul, Equiv.Perm.sign_swap hab]
    simp only [Units.val_neg, neg_mul, one_mul, Int.cast_neg, add_neg_cancel]
  · intro σ _ _ hEq
    have h1 : Equiv.swap a b = 1 := mul_right_cancel (by simpa only [one_mul] using hEq)
    have h2 : (Equiv.swap a b) a = (1 : Equiv.Perm (Fin n)) a := congrArg (fun τ => τ a) h1
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hab h2.symm
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Signed permutation sum restricted to `{σ | σ a = r}` vanishes when invariant under
    `σ ↦ σ * swap b i` for `a ∉ {b, i}`, `b ≠ i`. -/
private lemma sum_perm_filter_swap_cancel {n : ℕ} {a b i r : Fin n}
    (hbi : b ≠ i) (hab : a ≠ b) (hai : a ≠ i)
    (G : Equiv.Perm (Fin n) → k)
    (hG : ∀ σ : Equiv.Perm (Fin n), σ a = r → G (σ * Equiv.swap b i) = G σ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
      ((Equiv.Perm.sign σ : ℤ) : k) * G σ = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap b i) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσa : σ a = r := (Finset.mem_filter.mp hσ).2
    rw [hG σ hσa, map_mul, Equiv.Perm.sign_swap hbi]
    simp only [Units.val_neg, mul_neg, mul_one, Int.cast_neg, neg_mul, add_neg_cancel]
  · intro σ _ _ hEq
    have h1 : Equiv.swap b i = 1 := mul_left_cancel (by simpa only [mul_one] using hEq)
    have h2 : (Equiv.swap b i) b = (1 : Equiv.Perm (Fin n)) b := congrArg (fun τ => τ b) h1
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hbi h2.symm
  · intro σ hσ
    have hσa : σ a = r := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hai, hσa]
  · intro σ _
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Part 1: every ordered commutator product lies in `E_tr`. -/
private lemma orderedCommProd_mem_ETr {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {e : Fin n → E} (he : IsSplitting Ep Em e)
    (f₀ : E) (f : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    ETr Ep Em (orderedCommProd e f σ f₀) := by
  unfold orderedCommProd
  rw [foldl_eq_mul_listProd]
  exact etr_mul_left hC f₀
    (listProd_finRange_mem_ETr hC _ (fun i => comm_splitting_mem hC he i (f (σ i))))

/-- Helper: cyclic membership of `x * listProd suff F * f₀ * listProd pref F` in `E_tr`
    when `x ∈ E_r⁰` and `F i ∈ E_i⁰` for `i ≠ r`. -/
private lemma cyclic_split_mem_ETr {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {r : Fin n} (F : Fin n → E)
    (hF : ∀ i, i ≠ r → Ep i (F i) ∧ Em i (F i))
    (f₀ x : E) (hx : Ep r x ∧ Em r x) :
    ETr Ep Em (x * listProd ((List.finRange n).drop (r.1 + 1)) F * f₀ *
               listProd ((List.finRange n).take r.1) F) := by
  intro i
  by_cases hir : i = r
  · subst hir
    exact ⟨(hC i).1.2.2.1 _ _ ((hC i).1.2.2.1 _ _ ((hC i).1.2.2.1 _ _ hx.1)),
           (hC i).2.2.2.1 _ _ ((hC i).2.2.2.1 _ _ ((hC i).2.2.2.1 _ _ hx.2))⟩
  · rcases lt_or_gt_of_ne (fun h => hir (Fin.ext h)) with hlt | hgt
    · have hi_mem : i ∈ (List.finRange n).take r.1 := by
        rw [List.mem_iff_getElem]
        exact ⟨i.1, by rw [List.length_take, List.length_finRange]; exact lt_min hlt i.2,
          by rw [List.getElem_take]; exact List.getElem_finRange (by simpa only [List.length_finRange] using i.2)⟩
      have hFi := hF i hir
      exact ⟨(hC i).1.2.2.2 _ _ (listProd_mem_ideal (hC i).1 _ _ hi_mem hFi.1),
             (hC i).2.2.2.2 _ _ (listProd_mem_ideal (hC i).2 _ _ hi_mem hFi.2)⟩
    · have hi_mem : i ∈ (List.finRange n).drop (r.1 + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨i.1 - (r.1 + 1), by rw [List.length_drop, List.length_finRange]; omega, ?_⟩
        rw [List.getElem_drop]
        have hidx : r.1 + 1 + (i.1 - (r.1 + 1)) = i.1 := by omega
        simp only [hidx]
        exact List.getElem_finRange (by simpa only [List.length_finRange] using i.2)
      have hFi := hF i hir
      exact ⟨(hC i).1.2.2.1 _ _ ((hC i).1.2.2.1 _ _ ((hC i).1.2.2.2 _ _ (listProd_mem_ideal (hC i).1 _ _ hi_mem hFi.1))),
             (hC i).2.2.2.1 _ _ ((hC i).2.2.2.1 _ _ ((hC i).2.2.2.2 _ _ (listProd_mem_ideal (hC i).2 _ _ hi_mem hFi.2)))⟩

/-- Single-coordinate perturbation of splitting `e` by `δ ∈ E_r⁰` preserves `tateBeilinsonRes`. -/
private lemma tateBeilinsonRes_update_split {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {K : E → Prop} (hK : ∀ x y, K x → K y → x * y = y * x)
    {e : Fin n → E} (he : IsSplitting Ep Em e)
    (r : Fin n) (δ : E) (hδ : Ep r δ ∧ Em r δ)
    (f₀ : E) (f : Fin n → E) (hf₀ : K f₀) (hf : ∀ j, K (f j)) :
    tateBeilinsonRes (Function.update e r (e r + δ)) tr f₀ f =
      tateBeilinsonRes e tr f₀ f := by
  have he' : IsSplitting Ep Em (Function.update e r (e r + δ)) := by
    intro i
    by_cases hir : i = r
    · subst hir
      simp only [Function.update_self]
      refine ⟨(hC i).1.1 _ _ (he i).1 hδ.1, ?_⟩
      have hsub : 1 - (e i + δ) = (1 - e i) - δ := by abel
      rw [hsub]
      exact ideal_sub (hC i).2 (he i).2 hδ.2
    · simp only [Function.update_of_ne hir]
      exact he i
  have h0 : ETr Ep Em 0 := etr_zero_of_split hC he
  rw [← sub_eq_zero]
  unfold tateBeilinsonRes
  rw [← Finset.sum_sub_distrib]
  let pref := (List.finRange n).take r.1
  let suff := (List.finRange n).drop (r.1 + 1)
  -- Express each summand as a sum over j ≠ r
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : k) *
        tr (orderedCommProd (Function.update e r (e r + δ)) f σ f₀) -
      ((Equiv.Perm.sign σ : ℤ) : k) *
        tr (orderedCommProd e f σ f₀) =
      ∑ j : Fin n,
        ((Equiv.Perm.sign σ : ℤ) : k) *
        (if j.1 < r.1 then
           tr (δ * listProd suff (fun i => comm (e i) (f (σ i))) * f₀ *
               listProd (pref.take j.1) (fun i => comm (e i) (f (σ i))) *
               comm (f (σ r)) (comm (e j) (f (σ j))) *
               listProd (pref.drop (j.1 + 1)) (fun i => comm (e i) (f (σ i))))
         else if r.1 < j.1 then
           tr (δ * listProd (suff.take (j.1 - (r.1 + 1))) (fun i => comm (e i) (f (σ i))) *
               comm (f (σ r)) (comm (e j) (f (σ j))) *
               listProd ((List.finRange n).drop (j.1 + 1)) (fun i => comm (e i) (f (σ i))) *
               f₀ * listProd pref (fun i => comm (e i) (f (σ i))))
         else 0) := by
    intro σ
    rw [← mul_sub, ← my_mul_sum]
    congr 1
    rw [← tr_sub hC hTr (orderedCommProd_mem_ETr hC he' f₀ f σ)
                         (orderedCommProd_mem_ETr hC he f₀ f σ)]
    let F : Fin n → E := fun i => comm (e i) (f (σ i))
    have hF_mem : ∀ i, i ≠ r → Ep i (F i) ∧ Em i (F i) :=
      fun i _ => comm_splitting_mem hC he i (f (σ i))
    have hDiff : orderedCommProd (Function.update e r (e r + δ)) f σ f₀ -
                 orderedCommProd e f σ f₀ =
        f₀ * listProd pref F * comm δ (f (σ r)) * listProd suff F := by
      unfold orderedCommProd
      rw [foldl_eq_mul_listProd, foldl_eq_mul_listProd,
        listProd_finRange_split (fun i => comm (Function.update e r (e r + δ) i) (f (σ i))) r,
        listProd_finRange_split F r]
      have hP : listProd pref (fun i => comm (Function.update e r (e r + δ) i) (f (σ i))) =
          listProd pref F :=
        listProd_congr (fun i hi => by
          have hne : i ≠ r := fun h => by have hlt := mem_take_finRange_lt hi; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
          simp only [F, Function.update_of_ne hne])
      have hS : listProd suff (fun i => comm (Function.update e r (e r + δ) i) (f (σ i))) =
          listProd suff F :=
        listProd_congr (fun i hi => by
          have hne : i ≠ r := fun h => by have hgt := mem_drop_finRange_gt hi; rw [h] at hgt; exact Nat.lt_irrefl _ hgt
          simp only [F, Function.update_of_ne hne])
      rw [hP, hS]
      simp only [F, Function.update_self, comm_add_left, mul_add, add_mul, mul_assoc]
      abel
    rw [hDiff]
    have hδf : Ep r (δ * f (σ r)) ∧ Em r (δ * f (σ r)) :=
      ⟨(hC r).1.2.2.1 _ _ hδ.1, (hC r).2.2.2.1 _ _ hδ.2⟩
    have hfδ : Ep r (f (σ r) * δ) ∧ Em r (f (σ r) * δ) :=
      ⟨(hC r).1.2.2.2 _ _ hδ.1, (hC r).2.2.2.2 _ _ hδ.2⟩
    have hE1 : ETr Ep Em ((f₀ * listProd pref F) * (δ * f (σ r) * listProd suff F)) := by
      have h := listProd_finRange_mem_ETr hC (Function.update F r (δ * f (σ r))) (fun i => by
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; exact hδf
        · simp only [Function.update_of_ne hir]; exact hF_mem i hir)
      rw [listProd_finRange_update] at h
      simpa only [mul_assoc] using etr_mul_left hC f₀ h
    have hE1' : ETr Ep Em ((δ * f (σ r) * listProd suff F) * (f₀ * listProd pref F)) := by
      simpa only [mul_assoc] using cyclic_split_mem_ETr hC F hF_mem f₀ (δ * f (σ r)) hδf
    have hE2 : ETr Ep Em ((f₀ * listProd pref F * f (σ r)) * (δ * listProd suff F)) := by
      have h := listProd_finRange_mem_ETr hC (Function.update F r (f (σ r) * δ)) (fun i => by
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; exact hfδ
        · simp only [Function.update_of_ne hir]; exact hF_mem i hir)
      rw [listProd_finRange_update] at h
      simpa only [mul_assoc] using etr_mul_left hC f₀ h
    have hE2' : ETr Ep Em ((δ * listProd suff F) * (f₀ * listProd pref F * f (σ r))) := by
      have h := cyclic_split_mem_ETr hC F hF_mem f₀ δ hδ
      simpa only [mul_assoc] using etr_mul_right hC h (f (σ r))
    have hSub : f₀ * listProd pref F * comm δ (f (σ r)) * listProd suff F =
        (f₀ * listProd pref F) * (δ * f (σ r) * listProd suff F) -
        (f₀ * listProd pref F * f (σ r)) * (δ * listProd suff F) := by
      simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]
    rw [hSub, tr_sub hC hTr hE1 hE2,
        tr_mul_comm_of_prod hC hTr hE1 hE1',
        tr_mul_comm_of_prod hC hTr hE2 hE2',
        ← tr_sub hC hTr hE1' hE2']
    have hCommEq : (δ * f (σ r) * listProd suff F) * (f₀ * listProd pref F) -
        (δ * listProd suff F) * (f₀ * listProd pref F * f (σ r)) =
        δ * comm (f (σ r)) (listProd suff F * f₀ * listProd pref F) := by
      simp only [OMA.S_mo_240045.comm, mul_sub, mul_assoc]
    rw [hCommEq]
    have hDeriv : comm (f (σ r)) (listProd suff F * f₀ * listProd pref F) =
        comm (f (σ r)) (listProd suff F) * f₀ * listProd pref F +
        listProd suff F * f₀ * comm (f (σ r)) (listProd pref F) := by
      rw [comm_mul_right, comm_mul_right]
      have hcf₀ : comm (f (σ r)) f₀ = 0 := by
        simp only [OMA.S_mo_240045.comm, hK _ _ (hf (σ r)) hf₀, sub_self]
      rw [hcf₀, mul_zero, add_zero, mul_assoc]
    rw [hDeriv, mul_add]
    -- Expand comm on suff and pref
    rw [comm_drop_finRange (f (σ r)) F r, comm_take_finRange (f (σ r)) F r]
    simp only [my_sum_mul, my_mul_sum]
    have hMerge :
        (∑ j : Fin n, δ * ((if r.1 < j.1 then
            listProd (suff.take (j.1 - (r.1 + 1))) F * comm (f (σ r)) (F j) *
            listProd ((List.finRange n).drop (j.1 + 1)) F else 0) * f₀ * listProd pref F)) +
        (∑ j : Fin n, δ * (listProd suff F * f₀ * (if j.1 < r.1 then
            listProd ((List.finRange n).take j.1) F * comm (f (σ r)) (F j) *
            listProd (pref.drop (j.1 + 1)) F else 0))) =
        ∑ j : Fin n,
          (if j.1 < r.1 then
             δ * listProd suff F * f₀ * listProd (pref.take j.1) F *
             comm (f (σ r)) (F j) * listProd (pref.drop (j.1 + 1)) F
           else if r.1 < j.1 then
             δ * listProd (suff.take (j.1 - (r.1 + 1))) F *
             comm (f (σ r)) (F j) * listProd ((List.finRange n).drop (j.1 + 1)) F *
             f₀ * listProd pref F
           else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hlt : j.1 < r.1
      · have hngt : ¬ r.1 < j.1 := by omega
        have htake : pref.take j.1 = (List.finRange n).take j.1 := by
          simp only [pref, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        simp only [hlt, hngt, ↓reduceIte, zero_mul, mul_zero, zero_add, htake, mul_assoc]
      · by_cases hgt : r.1 < j.1
        · simp only [hlt, hgt, ↓reduceIte, mul_zero, add_zero, mul_assoc]
        · simp only [hlt, hgt, ↓reduceIte, zero_mul, mul_zero, add_zero]
    rw [hMerge]
    -- Apply tr_sum
    refine (tr_sum hC hTr h0 Finset.univ _ (fun j _ => ?_)).trans (Finset.sum_congr rfl (fun j _ => ?_))
    · by_cases hlt : j.1 < r.1
      · simp only [hlt, ↓reduceIte]
        have hEq : δ * listProd suff F * f₀ * listProd (pref.take j.1) F *
            comm (f (σ r)) (F j) * listProd (pref.drop (j.1 + 1)) F =
            δ * listProd suff F * f₀ *
            listProd pref (Function.update F j (comm (f (σ r)) (F j))) := by
          have hps : pref = pref.take j.1 ++ j :: pref.drop (j.1 + 1) := by
            have hlen : j.1 < pref.length := by
              simp only [pref, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt r.2)]
              exact hlt
            conv_lhs => rw [← List.take_append_drop j.1 pref]
            rw [List.drop_eq_getElem_cons hlen]
            congr 1; congr 1
            simp only [pref, List.getElem_take]
            exact List.getElem_finRange (by simpa only [List.length_finRange] using j.2)
          conv_rhs => rw [hps, listProd_append, listProd_cons, Function.update_self]
          have hA : listProd (pref.take j.1) (Function.update F j (comm (f (σ r)) (F j))) =
              listProd (pref.take j.1) F := by
            refine listProd_congr (fun i hi => ?_)
            have hi' : i ∈ (List.finRange n).take j.1 := by
              simpa only [pref, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)] using hi
            have hij : i ≠ j := fun h => by have h1 := mem_take_finRange_lt hi'; rw [h] at h1; exact Nat.lt_irrefl _ h1
            exact Function.update_of_ne hij _ F
          have hB : listProd (pref.drop (j.1 + 1)) (Function.update F j (comm (f (σ r)) (F j))) =
              listProd (pref.drop (j.1 + 1)) F := by
            refine listProd_congr (fun i hi => ?_)
            have hij : j.1 < i.1 := by
              rw [List.mem_iff_getElem] at hi
              rcases hi with ⟨t, ht, rfl⟩
              simp only [pref, List.length_drop, List.length_take, List.length_finRange,
                Nat.min_eq_left (Nat.le_of_lt r.2)] at ht
              simp only [pref, List.getElem_drop, List.getElem_take]
              have hlt' : j.1 + 1 + t < (List.finRange n).length := by
                rw [List.length_finRange]; omega
              rw [List.getElem_finRange hlt']
              simp only [Fin.val_cast]
              omega
            exact Function.update_of_ne (fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij) _ F
          rw [hA, hB]
          simp only [mul_assoc]
        rw [hEq]
        have hF' : ∀ i, i ≠ r → Ep i (Function.update F j (comm (f (σ r)) (F j)) i) ∧
                               Em i (Function.update F j (comm (f (σ r)) (F j)) i) := by
          intro i hir
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_self, OMA.S_mo_240045.comm]
            have hFj := hF_mem i hir
            exact ⟨ideal_sub (hC i).1 ((hC i).1.2.2.2 _ _ hFj.1) ((hC i).1.2.2.1 _ _ hFj.1),
                   ideal_sub (hC i).2 ((hC i).2.2.2.2 _ _ hFj.2) ((hC i).2.2.2.1 _ _ hFj.2)⟩
          · simp only [Function.update_of_ne hij]
            exact hF_mem i hir
        have hS' : listProd suff (Function.update F j (comm (f (σ r)) (F j))) = listProd suff F :=
          listProd_congr (fun i hi => by
            have hij : i ≠ j := fun h => by
              have := mem_drop_finRange_gt hi; rw [h] at this; omega
            exact Function.update_of_ne hij _ F)
        rw [← hS']
        exact cyclic_split_mem_ETr hC _ hF' f₀ δ hδ
      · by_cases hgt : r.1 < j.1
        · simp only [hlt, hgt, ↓reduceIte]
          have hEq : δ * listProd (suff.take (j.1 - (r.1 + 1))) F *
              comm (f (σ r)) (F j) * listProd ((List.finRange n).drop (j.1 + 1)) F *
              f₀ * listProd pref F =
              δ * listProd suff (Function.update F j (comm (f (σ r)) (F j))) *
              f₀ * listProd pref F := by
            have hss : suff = suff.take (j.1 - (r.1 + 1)) ++ j :: (List.finRange n).drop (j.1 + 1) := by
              have hlen : j.1 - (r.1 + 1) < suff.length := by
                simp only [suff, List.length_drop, List.length_finRange]; omega
              conv_lhs => rw [← List.take_append_drop (j.1 - (r.1 + 1)) suff]
              rw [List.drop_eq_getElem_cons hlen]
              congr 1
              · simp only [suff, List.getElem_drop, List.drop_drop]
                have hidx1 : r.1 + 1 + (j.1 - (r.1 + 1)) = j.1 := by omega
                have hidx2 : r.1 + 1 + (j.1 - (r.1 + 1) + 1) = j.1 + 1 := by omega
                simp only [hidx1, hidx2]
                congr 1
                exact List.getElem_finRange (by simpa only [List.length_finRange] using j.2)
            conv_rhs => rw [hss, listProd_append, listProd_cons, Function.update_self]
            have hA : listProd (suff.take (j.1 - (r.1 + 1))) (Function.update F j (comm (f (σ r)) (F j))) =
                listProd (suff.take (j.1 - (r.1 + 1))) F := by
              refine listProd_congr (fun i hi => ?_)
              have hij : i.1 < j.1 := by
                rw [List.mem_iff_getElem] at hi
                rcases hi with ⟨t, ht, rfl⟩
                simp only [suff, List.length_take, List.length_drop, List.length_finRange] at ht
                have ht' : t < j.1 - (r.1 + 1) := lt_of_lt_of_le ht (Nat.min_le_left _ _)
                simp only [suff, List.getElem_take, List.getElem_drop]
                have hlt' : r.1 + 1 + t < (List.finRange n).length := by
                  rw [List.length_finRange]; omega
                rw [List.getElem_finRange hlt']
                simp only [Fin.val_cast]
                omega
              exact Function.update_of_ne (fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij) _ F
            have hB : listProd ((List.finRange n).drop (j.1 + 1)) (Function.update F j (comm (f (σ r)) (F j))) =
                listProd ((List.finRange n).drop (j.1 + 1)) F :=
              listProd_congr (fun i hi => Function.update_of_ne
                (fun h => by have hgt := mem_drop_finRange_gt hi; rw [h] at hgt; exact Nat.lt_irrefl _ hgt) _ F)
            rw [hA, hB]
            simp only [mul_assoc]
          rw [hEq]
          have hF' : ∀ i, i ≠ r → Ep i (Function.update F j (comm (f (σ r)) (F j)) i) ∧
                                 Em i (Function.update F j (comm (f (σ r)) (F j)) i) := by
            intro i hir
            by_cases hij : i = j
            · subst hij
              simp only [Function.update_self, OMA.S_mo_240045.comm]
              have hFj := hF_mem i hir
              exact ⟨ideal_sub (hC i).1 ((hC i).1.2.2.2 _ _ hFj.1) ((hC i).1.2.2.1 _ _ hFj.1),
                     ideal_sub (hC i).2 ((hC i).2.2.2.2 _ _ hFj.2) ((hC i).2.2.2.1 _ _ hFj.2)⟩
            · simp only [Function.update_of_ne hij]
              exact hF_mem i hir
          have hP' : listProd pref (Function.update F j (comm (f (σ r)) (F j))) = listProd pref F :=
            listProd_congr (fun i hi => by
              have hij : i ≠ j := fun h => by
                have := mem_take_finRange_lt hi; rw [h] at this; omega
              exact Function.update_of_ne hij _ F)
          rw [← hP']
          exact cyclic_split_mem_ETr hC _ hF' f₀ δ hδ
        · simp only [hlt, hgt, ↓reduceIte]
          exact h0
    · by_cases hlt : j.1 < r.1
      · simp only [hlt, ↓reduceIte]; rfl
      · by_cases hgt : r.1 < j.1
        · simp only [hlt, hgt, ↓reduceIte]; rfl
        · simp only [hlt, hgt, ↓reduceIte]
          exact tr_zero_of_etr hTr h0
  simp_rw [hterm]
  rw [my_sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hlt : j.1 < r.1
  · have hne : r ≠ j := fun h => Nat.lt_irrefl r.1 (h ▸ hlt)
    have hngt : ¬ r.1 < j.1 := by omega
    simp only [hlt, ↓reduceIte]
    refine sum_perm_swap_right_cancel hne _ (fun σ => ?_)
    congr 1
    have hS : listProd suff (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
        listProd suff (fun i => comm (e i) (f (σ i))) :=
      listProd_congr (fun i hi => by
        have hir : i ≠ r := fun h => by have h1 := mem_drop_finRange_gt hi; rw [h] at h1; exact Nat.lt_irrefl _ h1
        have hij : i ≠ j := fun h => by have := mem_drop_finRange_gt hi; rw [h] at this; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
    have hP1 : listProd (pref.take j.1) (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
        listProd (pref.take j.1) (fun i => comm (e i) (f (σ i))) :=
      listProd_congr (fun i hi => by
        have hi' : i ∈ (List.finRange n).take j.1 := by
          simpa only [pref, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)] using hi
        have hij : i ≠ j := fun h => by have h1 := mem_take_finRange_lt hi'; rw [h] at h1; exact Nat.lt_irrefl _ h1
        have hir : i ≠ r := fun h => by have := mem_take_finRange_lt hi'; rw [h] at this; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
    have hP2 : listProd (pref.drop (j.1 + 1)) (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
        listProd (pref.drop (j.1 + 1)) (fun i => comm (e i) (f (σ i))) :=
      listProd_congr (fun i hi => by
        have hir : i ≠ r := fun h => by have h1 := mem_take_finRange_lt (List.mem_of_mem_drop hi); rw [h] at h1; exact Nat.lt_irrefl _ h1
        have hij : i ≠ j := fun h => by
          rw [List.mem_iff_getElem] at hi
          rcases hi with ⟨t, ht, hiEq⟩
          simp only [pref, List.length_drop, List.length_take, List.length_finRange,
            Nat.min_eq_left (Nat.le_of_lt r.2)] at ht
          simp only [pref, List.getElem_drop, List.getElem_take] at hiEq
          have hlt' : j.1 + 1 + t < (List.finRange n).length := by
            rw [List.length_finRange]; omega
          rw [List.getElem_finRange hlt'] at hiEq
          have hval : j.1 + 1 + t = j.1 := by
            have := congrArg Fin.val hiEq; rw [h] at this; exact this
          omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
    have hJ : comm (f ((σ * Equiv.swap r j) r)) (comm (e j) (f ((σ * Equiv.swap r j) j))) =
        comm (f (σ r)) (comm (e j) (f (σ j))) := by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact comm_jacobi_symm (e j) (f (σ j)) (f (σ r)) (hK _ _ (hf (σ j)) (hf (σ r)))
    rw [hS, hP1, hP2, hJ]
  · by_cases hgt : r.1 < j.1
    · have hne : r ≠ j := fun h => Nat.lt_irrefl r.1 (h ▸ hgt)
      simp only [hlt, hgt, ↓reduceIte]
      refine sum_perm_swap_right_cancel hne _ (fun σ => ?_)
      congr 1
      have hP : listProd pref (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
          listProd pref (fun i => comm (e i) (f (σ i))) :=
        listProd_congr (fun i hi => by
          have hir : i ≠ r := fun h => by have h1 := mem_take_finRange_lt hi; rw [h] at h1; exact Nat.lt_irrefl _ h1
          have hij : i ≠ j := fun h => by have := mem_take_finRange_lt hi; rw [h] at this; omega
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
      have hS1 : listProd (suff.take (j.1 - (r.1 + 1))) (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
          listProd (suff.take (j.1 - (r.1 + 1))) (fun i => comm (e i) (f (σ i))) :=
        listProd_congr (fun i hi => by
          have hir : i ≠ r := fun h => by have h1 := mem_drop_finRange_gt (List.mem_of_mem_take hi); rw [h] at h1; exact Nat.lt_irrefl _ h1
          have hij : i ≠ j := fun h => by
            rw [List.mem_iff_getElem] at hi
            rcases hi with ⟨t, ht, hiEq⟩
            simp only [suff, List.length_take, List.length_drop, List.length_finRange] at ht
            have ht' : t < j.1 - (r.1 + 1) := lt_of_lt_of_le ht (Nat.min_le_left _ _)
            simp only [suff, List.getElem_take, List.getElem_drop] at hiEq
            have hlt' : r.1 + 1 + t < (List.finRange n).length := by
              rw [List.length_finRange]; omega
            rw [List.getElem_finRange hlt'] at hiEq
            have hval : r.1 + 1 + t = j.1 := by
              have := congrArg Fin.val hiEq; rw [h] at this; exact this
            omega
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
      have hS2 : listProd ((List.finRange n).drop (j.1 + 1)) (fun i => comm (e i) (f ((σ * Equiv.swap r j) i))) =
          listProd ((List.finRange n).drop (j.1 + 1)) (fun i => comm (e i) (f (σ i))) :=
        listProd_congr (fun i hi => by
          have hij : i ≠ j := fun h => by have h1 := mem_drop_finRange_gt hi; rw [h] at h1; exact Nat.lt_irrefl _ h1
          have hir : i ≠ r := fun h => by have := mem_drop_finRange_gt hi; rw [h] at this; omega
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hir hij])
      have hJ : comm (f ((σ * Equiv.swap r j) r)) (comm (e j) (f ((σ * Equiv.swap r j) j))) =
          comm (f (σ r)) (comm (e j) (f (σ j))) := by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact comm_jacobi_symm (e j) (f (σ j)) (f (σ r)) (hK _ _ (hf (σ j)) (hf (σ r)))
      rw [hP, hS1, hS2, hJ]
    · simp only [hlt, hgt, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Part 2: `tateBeilinsonRes` is independent of the choice of splitting `e`. -/
private lemma tateBeilinsonRes_indep_split {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {K : E → Prop} (hK : ∀ x y, K x → K y → x * y = y * x)
    {e₁ e₂ : Fin n → E} (he₁ : IsSplitting Ep Em e₁) (he₂ : IsSplitting Ep Em e₂)
    (f₀ : E) (f : Fin n → E) (hf₀ : K f₀) (hf : ∀ j, K (f j)) :
    tateBeilinsonRes e₁ tr f₀ f = tateBeilinsonRes e₂ tr f₀ f := by
  let blend : ℕ → Fin n → E := fun t i => if i.1 < t then e₂ i else e₁ i
  have hblend : ∀ t, IsSplitting Ep Em (blend t) := by
    intro t i
    by_cases hi : i.1 < t
    · simp only [blend, hi, ↓reduceIte]; exact he₂ i
    · simp only [blend, hi, ↓reduceIte]; exact he₁ i
  have hstep : ∀ t, t ≤ n → tateBeilinsonRes (blend t) tr f₀ f = tateBeilinsonRes e₁ tr f₀ f := by
    intro t ht
    induction t with
    | zero =>
      have hEq : blend 0 = e₁ := funext (fun i => by simp only [blend, Nat.not_lt_zero, ↓reduceIte])
      rw [hEq]
    | succ t ih =>
      let r : Fin n := ⟨t, ht⟩
      let δ : E := e₂ r - e₁ r
      have hδ : Ep r δ ∧ Em r δ := by
        refine ⟨ideal_sub (hC r).1 (he₂ r).1 (he₁ r).1, ?_⟩
        have hEq : δ = (1 - e₁ r) - (1 - e₂ r) := by dsimp only [δ]; abel
        rw [hEq]
        exact ideal_sub (hC r).2 (he₁ r).2 (he₂ r).2
      have hUpd : blend (t + 1) = Function.update (blend t) r (blend t r + δ) := by
        funext i
        by_cases hir : i = r
        · subst hir
          simp only [blend, r, Function.update_self, Nat.lt_succ_self, Nat.lt_irrefl,
            ↓reduceIte, δ, add_sub_cancel]
        · have hne : i.1 ≠ t := fun h => hir (Fin.ext h)
          have hiff : (i.1 < t + 1) ↔ (i.1 < t) := by omega
          simp only [blend, Function.update_of_ne hir, hiff]
      rw [hUpd, tateBeilinsonRes_update_split hC hTr hK (hblend t) r δ hδ f₀ f hf₀ hf]
      exact ih (Nat.le_of_lt ht)
  have hEnd : blend n = e₂ := funext (fun i => by simp only [blend, i.2, ↓reduceIte])
  rw [← hEnd, hstep n (le_refl n)]

/-- Part 3.7: Full Leibniz rule for `tateBeilinsonRes` in any differential slot `r`. -/
private lemma tateBeilinsonRes_leibniz {n : ℕ} {Ep Em : Fin n → E → Prop}
    (hC : IsCubicDecomp Ep Em) {tr : E → k} (hTr : IsTraceMap Ep Em tr)
    {K : E → Prop} (hK : ∀ x y, K x → K y → x * y = y * x)
    {e : Fin n → E} (he : IsSplitting Ep Em e)
    (f₀ : E) (f : Fin n → E) (hf₀ : K f₀) (hf : ∀ j, K (f j))
    (r : Fin n) (g h : E) (hg : K g) (hh : K h) :
    tateBeilinsonRes e tr f₀ (Function.update f r (g * h)) =
      tateBeilinsonRes e tr (f₀ * g) (Function.update f r h) +
      tateBeilinsonRes e tr (f₀ * h) (Function.update f r g) := by
  have h0 : ETr Ep Em 0 := etr_zero_of_split hC he
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  unfold tateBeilinsonRes
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  -- Define the base family with g at a and h at b
  let X (a b : Fin n) (σ : Equiv.Perm (Fin n)) : Fin n → E :=
    Function.update (Function.update (fun i => comm (e i) (f (σ i))) a (comm (e a) g))
      b (comm (e b) h)
  have hX_mem : ∀ a b σ i, Ep i (X a b σ i) ∧ Em i (X a b σ i) := by
    intro a b σ i
    by_cases hib : i = b
    · subst hib; simp only [X, Function.update_self]; exact comm_splitting_mem hC he i h
    · by_cases hia : i = a
      · subst hia
        simp only [X, Function.update_of_ne hib, Function.update_self]
        exact comm_splitting_mem hC he i g
      · simp only [X, Function.update_of_ne hib, Function.update_of_ne hia]
        exact comm_splitting_mem hC he i (f (σ i))
  -- Step 1: Rewrite each σ-summand using comm_drop_finRange and comm_take_finRange
  have hσ_term : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : k) * tr (orderedCommProd e (Function.update f r (g * h)) σ f₀) -
      ((Equiv.Perm.sign σ : ℤ) : k) * tr (orderedCommProd e (Function.update f r h) σ (f₀ * g)) -
      ((Equiv.Perm.sign σ : ℤ) : k) * tr (orderedCommProd e (Function.update f r g) σ (f₀ * h)) =
      (∑ j : Fin n, if (σ.symm r).1 < j.1 then
        ((Equiv.Perm.sign σ : ℤ) : k) *
        tr (f₀ * listProd (List.finRange n)
          (Function.update (X (σ.symm r) j σ) j (comm (f (σ j)) (comm (e j) h))))
       else 0) -
      (∑ j : Fin n, if j.1 < (σ.symm r).1 then
        ((Equiv.Perm.sign σ : ℤ) : k) *
        tr (f₀ * listProd (List.finRange n)
          (Function.update (X j (σ.symm r) σ) j (comm (f (σ j)) (comm (e j) g))))
       else 0) := by
    intro σ
    rw [← mul_sub, ← mul_sub]
    have hRHS :
        (∑ j : Fin n, if (σ.symm r).1 < j.1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X (σ.symm r) j σ) j (comm (f (σ j)) (comm (e j) h))))
         else 0) -
        (∑ j : Fin n, if j.1 < (σ.symm r).1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X j (σ.symm r) σ) j (comm (f (σ j)) (comm (e j) g))))
         else 0) =
        ((Equiv.Perm.sign σ : ℤ) : k) *
        ((∑ j : Fin n, if (σ.symm r).1 < j.1 then
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X (σ.symm r) j σ) j (comm (f (σ j)) (comm (e j) h))))
          else 0) -
         (∑ j : Fin n, if j.1 < (σ.symm r).1 then
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X j (σ.symm r) σ) j (comm (f (σ j)) (comm (e j) g))))
          else 0)) := by
      rw [mul_sub, my_mul_sum, my_mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_) <;> split_ifs <;> simp only [mul_zero]
    rw [hRHS]
    congr 1
    let p : Fin n := σ.symm r
    let F : Fin n → E := fun i => comm (e i) (f (σ i))
    let A : E := listProd ((List.finRange n).take p.1) F
    let B : E := listProd ((List.finRange n).drop (p.1 + 1)) F
    have hUpdProd : ∀ (y : E) (a₀ : E),
        orderedCommProd e (Function.update f r y) σ a₀ = a₀ * (A * comm (e p) y * B) := by
      intro y a₀
      unfold orderedCommProd
      rw [foldl_eq_mul_listProd]
      have hFun : (fun i => comm (e i) (Function.update f r y (σ i))) =
          Function.update F p (comm (e p) y) := by
        funext i
        by_cases hip : i = p
        · subst hip
          simp only [p, Equiv.apply_symm_apply, Function.update_self]
        · have hne : σ i ≠ r := fun hEq => hip (by dsimp only [p]; rw [← hEq, Equiv.symm_apply_apply])
          simp only [F, Function.update_of_ne hne, Function.update_of_ne hip]
      rw [hFun, listProd_finRange_update]
    have hE_gh := orderedCommProd_mem_ETr hC he f₀ (Function.update f r (g * h)) σ
    have hE_h := orderedCommProd_mem_ETr hC he (f₀ * g) (Function.update f r h) σ
    have hE_g := orderedCommProd_mem_ETr hC he (f₀ * h) (Function.update f r g) σ
    rw [hUpdProd (g * h) f₀] at hE_gh ⊢
    rw [hUpdProd h (f₀ * g)] at hE_h ⊢
    rw [hUpdProd g (f₀ * h)] at hE_g ⊢
    -- Cyclic shift h past f₀ * A * comm (e p) g * B
    have hE_g0 : ETr Ep Em (f₀ * (A * comm (e p) g * B)) := by
      simpa only [hUpdProd g f₀] using orderedCommProd_mem_ETr hC he f₀ (Function.update f r g) σ
    have hCyc_h : tr (f₀ * h * (A * comm (e p) g * B)) =
        tr (f₀ * (A * comm (e p) g * B) * h) := by
      have h1 : f₀ * h * (A * comm (e p) g * B) = h * (f₀ * (A * comm (e p) g * B)) := by
        rw [hK f₀ h hf₀ hh, mul_assoc]
      rw [h1, ← tr_mul_comm hC hTr hE_g0 h]
    rw [hCyc_h]
    have hE_g0h : ETr Ep Em (f₀ * (A * comm (e p) g * B) * h) := etr_mul_right hC hE_g0 h
    rw [← tr_sub hC hTr hE_gh hE_h, ← tr_sub hC hTr (etr_sub hC hE_gh hE_h) hE_g0h]
    -- Algebraic split into comm h B and - comm g A
    have hAlg : f₀ * (A * comm (e p) (g * h) * B) - f₀ * g * (A * comm (e p) h * B) -
        f₀ * (A * comm (e p) g * B) * h =
        f₀ * A * comm (e p) g * comm h B - f₀ * comm g A * comm (e p) h * B := by
      rw [comm_mul_right]
      have hL : f₀ * (A * (comm (e p) g * h + g * comm (e p) h) * B) =
          f₀ * A * comm (e p) g * h * B + f₀ * A * g * comm (e p) h * B := by
        simp only [mul_add, add_mul, mul_assoc]
      have hR1 : f₀ * A * comm (e p) g * comm h B =
          f₀ * A * comm (e p) g * h * B - f₀ * (A * comm (e p) g * B) * h := by
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]
      have hR2 : f₀ * comm g A * comm (e p) h * B =
          f₀ * g * (A * comm (e p) h * B) - f₀ * A * g * comm (e p) h * B := by
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]; abel
      rw [hL, hR1, hR2]
      generalize f₀ * A * comm (e p) g * h * B = t1
      generalize f₀ * A * g * comm (e p) h * B = t2
      generalize f₀ * g * (A * comm (e p) h * B) = t3
      generalize f₀ * (A * comm (e p) g * B) * h = t4
      abel
    rw [hAlg]
    -- Expand comm h B and comm g A
    have hDropExp : f₀ * A * comm (e p) g * comm h B =
        ∑ j : Fin n, if p.1 < j.1 then
          f₀ * listProd (List.finRange n)
            (Function.update (X p j σ) j (comm (f (σ j)) (comm (e j) h)))
        else 0 := by
      dsimp only [B]
      rw [comm_drop_finRange h F p, my_mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hpj : p.1 < j.1
      · simp only [hpj, ↓reduceIte]
        have hJac : comm h (F j) = comm (f (σ j)) (comm (e j) h) :=
          comm_jacobi_symm (e j) h (f (σ j)) (hK _ _ hh (hf (σ j)))
        rw [hJac]
        have hUpdEq : Function.update (X p j σ) j (comm (f (σ j)) (comm (e j) h)) =
            Function.update (Function.update F p (comm (e p) g)) j (comm (f (σ j)) (comm (e j) h)) := by
          simp only [X, Function.update_idem]; rfl
        rw [hUpdEq, ← drop_take_split_gt F hpj (comm (e p) g) (comm (f (σ j)) (comm (e j) h))]
        simp only [A, mul_assoc]
      · simp only [hpj, ↓reduceIte, mul_zero]
    have hTakeExp : f₀ * comm g A * comm (e p) h * B =
        ∑ j : Fin n, if j.1 < p.1 then
          f₀ * listProd (List.finRange n)
            (Function.update (X j p σ) j (comm (f (σ j)) (comm (e j) g)))
        else 0 := by
      dsimp only [A]
      rw [comm_take_finRange g F p, my_mul_sum, my_sum_mul, my_sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hjp : j.1 < p.1
      · simp only [hjp, ↓reduceIte]
        have hJac : comm g (F j) = comm (f (σ j)) (comm (e j) g) :=
          comm_jacobi_symm (e j) g (f (σ j)) (hK _ _ hg (hf (σ j)))
        rw [hJac]
        have hne : j ≠ p := fun hEq => Nat.lt_irrefl j.1 (hEq ▸ hjp)
        have hUpdEq : Function.update (X j p σ) j (comm (f (σ j)) (comm (e j) g)) =
            Function.update (Function.update F p (comm (e p) h)) j (comm (f (σ j)) (comm (e j) g)) := by
          dsimp only [X]
          rw [Function.update_comm hne, Function.update_idem]
        rw [hUpdEq, ← take_drop_split_lt F hjp (comm (f (σ j)) (comm (e j) g)) (comm (e p) h)]
        simp only [B, mul_assoc]
      · simp only [hjp, ↓reduceIte, mul_zero, zero_mul]
    have hMemDrop : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ETr Ep Em (if p.1 < j.1 then
          f₀ * listProd (List.finRange n)
            (Function.update (X p j σ) j (comm (f (σ j)) (comm (e j) h)))
        else 0) := by
      intro j _
      by_cases hpj : p.1 < j.1
      · simp only [hpj, ↓reduceIte]
        refine etr_mul_left hC f₀ (listProd_finRange_mem_ETr hC _ (fun i => ?_))
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, OMA.S_mo_240045.comm]
          have hci := comm_splitting_mem hC he i h
          exact ⟨ideal_sub (hC i).1 ((hC i).1.2.2.2 _ _ hci.1) ((hC i).1.2.2.1 _ _ hci.1),
                 ideal_sub (hC i).2 ((hC i).2.2.2.2 _ _ hci.2) ((hC i).2.2.2.1 _ _ hci.2)⟩
        · simp only [Function.update_of_ne hij]
          exact hX_mem p j σ i
      · simp only [hpj, ↓reduceIte]; exact h0
    have hMemTake : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ETr Ep Em (if j.1 < p.1 then
          f₀ * listProd (List.finRange n)
            (Function.update (X j p σ) j (comm (f (σ j)) (comm (e j) g)))
        else 0) := by
      intro j _
      by_cases hjp : j.1 < p.1
      · simp only [hjp, ↓reduceIte]
        refine etr_mul_left hC f₀ (listProd_finRange_mem_ETr hC _ (fun i => ?_))
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, OMA.S_mo_240045.comm]
          have hci := comm_splitting_mem hC he i g
          exact ⟨ideal_sub (hC i).1 ((hC i).1.2.2.2 _ _ hci.1) ((hC i).1.2.2.1 _ _ hci.1),
                 ideal_sub (hC i).2 ((hC i).2.2.2.2 _ _ hci.2) ((hC i).2.2.2.1 _ _ hci.2)⟩
        · simp only [Function.update_of_ne hij]
          exact hX_mem j p σ i
      · simp only [hjp, ↓reduceIte]; exact h0
    have hSumETr : ∀ (G : Fin n → E), (∀ j ∈ Finset.univ, ETr Ep Em (G j)) →
        ETr Ep Em (∑ j : Fin n, G j) := by
      intro G hG
      have : ∀ s : Finset (Fin n), (∀ j ∈ s, ETr Ep Em (G j)) → ETr Ep Em (∑ j ∈ s, G j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simpa only [Finset.sum_empty] using h0
        | @insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          exact etr_add hC (hs a (Finset.mem_insert_self a s))
            (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))
      exact this Finset.univ hG
    rw [hDropExp, hTakeExp,
        tr_sub hC hTr (hSumETr _ hMemDrop) (hSumETr _ hMemTake),
        tr_sum hC hTr h0 Finset.univ _ hMemDrop,
        tr_sum hC hTr h0 Finset.univ _ hMemTake]
    congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_) <;>
      (split_ifs <;> first | rfl | exact tr_zero_of_etr hTr h0)
  simp_rw [hσ_term]
  rw [Finset.sum_sub_distrib]
  -- Partition both sums by a = σ.symm r (equivalently σ a = r)
  have hPart1 :
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        if (σ.symm r).1 < j.1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X (σ.symm r) j σ) j (comm (f (σ j)) (comm (e j) h))))
        else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a.1 < b.1 then
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X a b σ) b (comm (f (σ b)) (comm (e b) h))))
      else 0 := by
    have hIns : ∀ σ : Equiv.Perm (Fin n),
        (∑ j : Fin n, if (σ.symm r).1 < j.1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X (σ.symm r) j σ) j (comm (f (σ j)) (comm (e j) h))))
         else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          if a.1 < b.1 then
            if σ a = r then
              ((Equiv.Perm.sign σ : ℤ) : k) *
              tr (f₀ * listProd (List.finRange n)
                (Function.update (X a b σ) b (comm (f (σ b)) (comm (e b) h))))
            else 0
          else 0 := by
      intro σ
      rw [my_sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_eq_single (σ.symm r)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · intro a _ ha
        have hne : σ a ≠ r := fun hEq => ha (by rw [← hEq, Equiv.symm_apply_apply])
        simp only [hne, ↓reduceIte, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hIns]
    rw [my_sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [my_sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a.1 < b.1
    · simp only [hab, ↓reduceIte, Finset.sum_filter]
    · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
  have hPart2 :
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        if j.1 < (σ.symm r).1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X j (σ.symm r) σ) j (comm (f (σ j)) (comm (e j) g))))
        else 0) =
      - (∑ a : Fin n, ∑ b : Fin n, if a.1 < b.1 then
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
            ((Equiv.Perm.sign σ : ℤ) : k) *
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) a (comm (f (σ b)) (comm (e a) g))))
        else 0) := by
    have hIns : ∀ σ : Equiv.Perm (Fin n),
        (∑ j : Fin n, if j.1 < (σ.symm r).1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
          tr (f₀ * listProd (List.finRange n)
            (Function.update (X j (σ.symm r) σ) j (comm (f (σ j)) (comm (e j) g))))
         else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          if a.1 < b.1 then
            if σ b = r then
              ((Equiv.Perm.sign σ : ℤ) : k) *
              tr (f₀ * listProd (List.finRange n)
                (Function.update (X a b σ) a (comm (f (σ a)) (comm (e a) g))))
            else 0
          else 0 := by
      intro σ
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single (σ.symm r)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · intro b _ hb
        have hne : σ b ≠ r := fun hEq => hb (by rw [← hEq, Equiv.symm_apply_apply])
        simp only [hne, ↓reduceIte, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hIns]
    rw [my_sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [my_sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a.1 < b.1
    · simp only [hab, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
      have hne : a ≠ b := fun hEq => Nat.lt_irrefl a.1 (hEq ▸ hab)
      refine Finset.sum_nbij (fun σ => σ * Equiv.swap a b) ?_ ?_ ?_ ?_
      · intro σ hσ
        have hσb : σ b = r := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσb]
      · intro σ₁ _ σ₂ _ hEq
        exact mul_right_cancel hEq
      · intro σ hσ
        have hσa : σ a = r := (Finset.mem_filter.mp hσ).2
        refine ⟨σ * Equiv.swap a b, ?_, by dsimp only; rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσa]
      · intro σ _
        rw [map_mul, Equiv.Perm.sign_swap hne]
        simp only [Units.val_neg, mul_neg, mul_one, Int.cast_neg, neg_mul, neg_neg]
        congr 1; congr 1; congr 1; congr 1
        funext i
        by_cases hia : i = a
        · subst hia
          simp only [Function.update_self, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        · by_cases hib : i = b
          · subst hib
            simp only [Function.update_of_ne hia, X, Function.update_self]
          · simp only [Function.update_of_ne hia, X, Function.update_of_ne hib,
              Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
    · simp only [hab, ↓reduceIte, Finset.sum_const_zero, neg_zero]
  rw [hPart1, hPart2, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  by_cases hab : a.1 < b.1
  · simp only [hab, ↓reduceIte]
    have hne : a ≠ b := fun hEq => Nat.lt_irrefl a.1 (hEq ▸ hab)
    rw [← Finset.sum_add_distrib]
    -- Show that for each σ with σ a = r, the sum over ALL i of tr(f₀ * prod_with_comm_at i) is 0
    have hFullZero :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
          ((Equiv.Perm.sign σ : ℤ) : k) *
          (∑ i : Fin n,
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i))))) = 0 := by
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      have hInner :
          ∑ i : Fin n,
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) = 0 := by
        have hMem : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            ETr Ep Em (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) := by
          intro i _
          refine etr_mul_left hC f₀ (listProd_finRange_mem_ETr hC _ (fun j => ?_))
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, OMA.S_mo_240045.comm]
            have hXj := hX_mem a b σ j
            exact ⟨ideal_sub (hC j).1 ((hC j).1.2.2.2 _ _ hXj.1) ((hC j).1.2.2.1 _ _ hXj.1),
                   ideal_sub (hC j).2 ((hC j).2.2.2.2 _ _ hXj.2) ((hC j).2.2.2.1 _ _ hXj.2)⟩
          · simp only [Function.update_of_ne hji]
            exact hX_mem a b σ j
        rw [← tr_sum hC hTr h0 Finset.univ _ hMem, ← my_mul_sum, ← comm_listProd_finRange]
        exact tr_comm_left_of_comm hC hTr (hK _ _ hf₀ (hf (σ b)))
          (listProd_finRange_mem_ETr hC _ (hX_mem a b σ))
      rw [hInner, mul_zero]
    -- Split ∑ i into i = a, i = b, and i ∉ {a, b}
    have hSplit :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
          ((Equiv.Perm.sign σ : ℤ) : k) *
          (∑ i : Fin n,
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))))) =
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
          (((Equiv.Perm.sign σ : ℤ) : k) *
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) b (comm (f (σ b)) (comm (e b) h)))) +
           ((Equiv.Perm.sign σ : ℤ) : k) *
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) a (comm (f (σ b)) (comm (e a) g)))))) +
        ∑ i ∈ (Finset.univ.erase a).erase b,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
            ((Equiv.Perm.sign σ : ℤ) : k) *
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) := by
      have hRest : ∀ σ : Equiv.Perm (Fin n),
          ∑ i : Fin n,
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) =
          (tr (f₀ * listProd (List.finRange n)
            (Function.update (X a b σ) b (comm (f (σ b)) (comm (e b) h)))) +
           tr (f₀ * listProd (List.finRange n)
            (Function.update (X a b σ) a (comm (f (σ b)) (comm (e a) g))))) +
          ∑ i ∈ (Finset.univ.erase a).erase b,
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) := by
        intro σ
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ hb_mem]
        have hXa : X a b σ a = comm (e a) g := by
          simp only [X, Function.update_of_ne hne, Function.update_self]
        have hXb : X a b σ b = comm (e b) h := by
          simp only [X, Function.update_self]
        rw [hXa, hXb]
        abel
      simp_rw [hRest, mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [my_mul_sum]
      exact my_sum_comm _ _ _
    -- Each i ∉ {a, b} cancels by σ ↦ σ * swap b i
    have hRestZero :
        ∑ i ∈ (Finset.univ.erase a).erase b,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = r),
            ((Equiv.Perm.sign σ : ℤ) : k) *
            tr (f₀ * listProd (List.finRange n)
              (Function.update (X a b σ) i (comm (f (σ b)) (X a b σ i)))) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      refine sum_perm_filter_swap_cancel hib.symm hne hia.symm _ (fun σ _ => ?_)
      congr 1; congr 1; congr 1
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, X, Function.update_of_ne hib, Function.update_of_ne hia,
          Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact comm_jacobi_symm (e j) (f (σ j)) (f (σ b)) (hK _ _ (hf (σ j)) (hf (σ b)))
      · by_cases hjb : j = b
        · subst hjb
          simp only [Function.update_of_ne hji, X, Function.update_self]
        · by_cases hja : j = a
          · subst hja
            simp only [Function.update_of_ne hji, X, Function.update_of_ne hjb, Function.update_self]
          · simp only [Function.update_of_ne hji, X, Function.update_of_ne hjb,
              Function.update_of_ne hja, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hjb hji]
    rw [hSplit, hRestZero, add_zero] at hFullZero
    exact hFullZero
  · simp only [hab, ↓reduceIte, add_zero]

/-- Part 4: Exact agreement with Tate's `n = 1` formula. -/
private lemma tateBeilinsonRes_one_eq_tate
    {Ep₁ Em₁ : Fin 1 → E → Prop} (hC : IsCubicDecomp Ep₁ Em₁)
    {tr₁ : E → k} (hTr : IsTraceMap Ep₁ Em₁ tr₁)
    {K : E → Prop} (hK : ∀ x y, K x → K y → x * y = y * x)
    {e₁ : Fin 1 → E} (he₁ : IsSplitting Ep₁ Em₁ e₁)
    (f g f₁ f₂ g₁ g₂ : E)
    (hf : K f) (hg : K g)
    (hf₁ : Ep₁ 0 f₁) (hf₂ : Em₁ 0 f₂) (hf_eq : f = f₁ + f₂)
    (hg₁ : Ep₁ 0 g₁) (hg₂ : Em₁ 0 g₂) (hg_eq : g = g₁ + g₂) :
    ETr Ep₁ Em₁ (comm f₁ g₁) ∧
    2 * tr₁ (comm f₁ g₁) = 2 * tateBeilinsonRes e₁ tr₁ f (fun _ => g) ∧
    (e₁ 0 * e₁ 0 = e₁ 0 →
      tr₁ (comm f₁ g₁) = tateBeilinsonRes e₁ tr₁ f (fun _ => g)) := by
  have hETr_of_0 : ∀ x, Ep₁ 0 x → Em₁ 0 x → ETr Ep₁ Em₁ x := by
    intro x hx1 hx2 i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨hx1, hx2⟩
  -- Step 1: comm f₁ g₁ ∈ ETr Ep₁ Em₁
  have hCommETr : ETr Ep₁ Em₁ (comm f₁ g₁) := by
    refine hETr_of_0 _ ?_ ?_
    · exact ideal_sub (hC 0).1 ((hC 0).1.2.2.1 _ _ hf₁) ((hC 0).1.2.2.2 _ _ hf₁)
    · have h0 : comm f g = 0 := by simp only [OMA.S_mo_240045.comm, hK f g hf hg, sub_self]
      have hEq : comm f₁ g₁ = -(comm f₁ g₂ + comm f₂ g₁ + comm f₂ g₂) := by
        have hExp : comm f g = comm f₁ g₁ + comm f₁ g₂ + comm f₂ g₁ + comm f₂ g₂ := by
          rw [hf_eq, hg_eq]
          simp only [OMA.S_mo_240045.comm, mul_add, add_mul]
          abel
        rw [h0] at hExp
        have hSum : comm f₁ g₁ + (comm f₁ g₂ + comm f₂ g₁ + comm f₂ g₂) = 0 := by
          rw [← add_assoc, ← add_assoc, ← hExp]
        exact eq_neg_of_add_eq_zero_left hSum
      rw [hEq]
      have h12 : Em₁ 0 (comm f₁ g₂) :=
        ideal_sub (hC 0).2 ((hC 0).2.2.2.2 _ _ hg₂) ((hC 0).2.2.2.1 _ _ hg₂)
      have h21 : Em₁ 0 (comm f₂ g₁) :=
        ideal_sub (hC 0).2 ((hC 0).2.2.2.1 _ _ hf₂) ((hC 0).2.2.2.2 _ _ hf₂)
      have h22 : Em₁ 0 (comm f₂ g₂) :=
        ideal_sub (hC 0).2 ((hC 0).2.2.2.1 _ _ hf₂) ((hC 0).2.2.2.2 _ _ hf₂)
      exact (hC 0).2.2.1 _ ((hC 0).2.1 _ _ ((hC 0).2.1 _ _ h12 h21) h22)
  -- Step 2: Simplify tateBeilinsonRes e₁ tr₁ f (fun _ => g) = tr₁ (f * comm (e₁ 0) g)
  have hRes1 : tateBeilinsonRes e₁ tr₁ f (fun _ => g) = tr₁ (f * comm (e₁ 0) g) := by
    unfold tateBeilinsonRes
    have hUniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim σ 1
    rw [hUniv, Finset.sum_singleton, map_one]
    simp only [Units.val_one, Int.cast_one, one_mul, orderedCommProd,
      List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil]
  -- Step 3: Independence of decomposition: tr₁ (comm f₁ g₁) = tr₁ (comm (f * e₁ 0) (g * e₁ 0))
  let ep : E := e₁ 0
  let em : E := 1 - e₁ 0
  have hep : Ep₁ 0 ep := (he₁ 0).1
  have hem : Em₁ 0 em := (he₁ 0).2
  have hδf : ETr Ep₁ Em₁ (f₁ - f * ep) := by
    refine hETr_of_0 _ (ideal_sub (hC 0).1 hf₁ ((hC 0).1.2.2.2 _ _ hep)) ?_
    have hEq : f₁ - f * ep = f * em - f₂ := by
      dsimp only [ep, em]
      rw [hf_eq]
      simp only [mul_sub, mul_one]
      abel
    rw [hEq]
    exact ideal_sub (hC 0).2 ((hC 0).2.2.2.2 _ _ hem) hf₂
  have hδg : ETr Ep₁ Em₁ (g₁ - g * ep) := by
    refine hETr_of_0 _ (ideal_sub (hC 0).1 hg₁ ((hC 0).1.2.2.2 _ _ hep)) ?_
    have hEq : g₁ - g * ep = g * em - g₂ := by
      dsimp only [ep, em]
      rw [hg_eq]
      simp only [mul_sub, mul_one]
      abel
    rw [hEq]
    exact ideal_sub (hC 0).2 ((hC 0).2.2.2.2 _ _ hem) hg₂
  have hIndep : tr₁ (comm f₁ g₁) = tr₁ (comm (f * ep) (g * ep)) := by
    have hEq : comm f₁ g₁ - comm (f * ep) (g * ep) =
        comm (f₁ - f * ep) g₁ - comm (g₁ - g * ep) (f * ep) := by
      simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul]
      abel
    have hC1 : ETr Ep₁ Em₁ (comm (f₁ - f * ep) g₁) :=
      etr_sub hC (etr_mul_right hC hδf g₁) (etr_mul_left hC g₁ hδf)
    have hC2 : ETr Ep₁ Em₁ (comm (g₁ - g * ep) (f * ep)) :=
      etr_sub hC (etr_mul_right hC hδg (f * ep)) (etr_mul_left hC (f * ep) hδg)
    have hCfe : ETr Ep₁ Em₁ (comm (f * ep) (g * ep)) := by
      have h1 : comm (f * ep) (g * ep) = comm f₁ g₁ - (comm (f₁ - f * ep) g₁ - comm (g₁ - g * ep) (f * ep)) := by
        rw [← hEq]; abel
      rw [h1]
      exact etr_sub hC hCommETr (etr_sub hC hC1 hC2)
    have hZ : tr₁ (comm f₁ g₁ - comm (f * ep) (g * ep)) = 0 := by
      rw [hEq, tr_sub hC hTr hC1 hC2,
          tr_comm_eq_zero_of_left hC hTr hδf g₁,
          tr_comm_eq_zero_of_left hC hTr hδg (f * ep), sub_self]
    rw [tr_sub hC hTr hCommETr hCfe] at hZ
    exact sub_eq_zero.mp hZ
  -- Step 4: Relate tr₁ (comm (f * ep) (g * ep)) to tr₁ (f * comm ep g)
  have hCE : ∀ x, ETr Ep₁ Em₁ (comm ep x) :=
    fun x => hETr_of_0 _ (comm_splitting_mem hC he₁ 0 x).1 (comm_splitting_mem hC he₁ 0 x).2
  have hEpEm : ETr Ep₁ Em₁ (ep * em) :=
    hETr_of_0 _ ((hC 0).1.2.2.1 _ _ hep) ((hC 0).2.2.2.2 _ _ hem)
  have hRel : tr₁ (comm (f * ep) (g * ep)) =
      tr₁ (f * comm ep g) - tr₁ (comm ep (f * g) * ep) := by
    have hAlg1 : comm (f * ep) (g * ep) = f * comm ep g * ep - g * comm ep f * ep := by
      simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]
      have hfg : f * (g * (ep * ep)) = g * (f * (ep * ep)) := by
        rw [← mul_assoc f g, hK f g hf hg, mul_assoc]
      rw [hfg]
      abel
    have hE1 : ETr Ep₁ Em₁ (f * comm ep g * ep) :=
      etr_mul_right hC (etr_mul_left hC f (hCE g)) ep
    have hE2 : ETr Ep₁ Em₁ (g * comm ep f * ep) :=
      etr_mul_right hC (etr_mul_left hC g (hCE f)) ep
    rw [hAlg1, tr_sub hC hTr hE1 hE2]
    -- Cyclic shift ep to the front in term 1 and g to the right in term 2
    have hT1 : tr₁ (f * comm ep g * ep) = tr₁ (ep * (f * comm ep g)) :=
      tr_mul_comm hC hTr (etr_mul_left hC f (hCE g)) ep
    have hT1' : tr₁ (ep * (f * comm ep g)) =
        tr₁ (f * (ep * comm ep g)) + tr₁ (comm ep f * comm ep g) := by
      have hEq : ep * (f * comm ep g) = f * (ep * comm ep g) + comm ep f * comm ep g := by
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]; abel
      rw [hEq, hTr.1 _ _ (etr_mul_left hC f (etr_mul_left hC ep (hCE g)))
                         (etr_mul_right hC (hCE f) (comm ep g))]
    have hT2 : tr₁ (g * comm ep f * ep) = tr₁ (ep * (g * comm ep f)) :=
      tr_mul_comm hC hTr (etr_mul_left hC g (hCE f)) ep
    have hT2' : tr₁ (ep * (g * comm ep f)) =
        tr₁ (g * (ep * comm ep f)) + tr₁ (comm ep g * comm ep f) := by
      have hEq : ep * (g * comm ep f) = g * (ep * comm ep f) + comm ep g * comm ep f := by
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_assoc]; abel
      rw [hEq, hTr.1 _ _ (etr_mul_left hC g (etr_mul_left hC ep (hCE f)))
                         (etr_mul_right hC (hCE g) (comm ep f))]
    have hCC : tr₁ (comm ep f * comm ep g) = tr₁ (comm ep g * comm ep f) :=
      tr_mul_comm hC hTr (hCE f) (comm ep g)
    rw [hT1, hT1', hT2, hT2', hCC]
    have hCancel : (tr₁ (f * (ep * comm ep g)) + tr₁ (comm ep g * comm ep f)) -
        (tr₁ (g * (ep * comm ep f)) + tr₁ (comm ep g * comm ep f)) =
        tr₁ (f * (ep * comm ep g)) - tr₁ (g * (ep * comm ep f)) := by abel
    rw [hCancel]
    -- Rewrite tr₁ (g * (ep * comm ep f)) = tr₁ (comm ep f * g * ep)
    have hT2'' : tr₁ (g * (ep * comm ep f)) = tr₁ ((comm ep f * g) * ep) := by
      have h1 : tr₁ (g * (ep * comm ep f)) = tr₁ ((ep * comm ep f) * g) := by
        rw [← tr_mul_comm hC hTr (etr_mul_left hC ep (hCE f)) g]
      have h2 : tr₁ ((ep * comm ep f) * g) = tr₁ ((comm ep f * g) * ep) := by
        rw [mul_assoc, ← tr_mul_comm hC hTr (etr_mul_right hC (hCE f) g) ep]
      exact h1.trans h2
    rw [hT2'']
    have hLeib : (comm ep f * g) * ep = comm ep (f * g) * ep - f * (comm ep g * ep) := by
      rw [comm_mul_right]; simp only [add_mul, mul_assoc]; abel
    rw [hLeib, tr_sub hC hTr (etr_mul_right hC (hCE (f * g)) ep)
                             (etr_mul_left hC f (etr_mul_right hC (hCE g) ep))]
    have hComb : tr₁ (f * (ep * comm ep g)) -
        (tr₁ (comm ep (f * g) * ep) - tr₁ (f * (comm ep g * ep))) =
        (tr₁ (f * (ep * comm ep g)) + tr₁ (f * (comm ep g * ep))) - tr₁ (comm ep (f * g) * ep) := by
      abel
    rw [hComb, ← hTr.1 _ _ (etr_mul_left hC f (etr_mul_left hC ep (hCE g)))
                           (etr_mul_left hC f (etr_mul_right hC (hCE g) ep))]
    congr 1
    have hSumEq : f * (ep * comm ep g) + f * (comm ep g * ep) =
        f * comm ep g - f * comm (ep * em) g := by
      dsimp only [em]
      simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_one, mul_assoc]
      abel
    have hNegC : f * comm (ep * em) g = -(f * comm g (ep * em)) := by
      simp only [OMA.S_mo_240045.comm, mul_sub]; abel
    have hETrC : ETr Ep₁ Em₁ (comm g (ep * em)) :=
      etr_sub hC (etr_mul_left hC g hEpEm) (etr_mul_right hC hEpEm g)
    have hZ : tr₁ (f * comm (ep * em) g) = 0 := by
      rw [hNegC, tr_neg hTr (etr_mul_left hC f hETrC),
          tr_comm_left_of_comm hC hTr (hK f g hf hg) hEpEm, neg_zero]
    rw [hSumEq, tr_sub hC hTr (etr_mul_left hC f (hCE g))
          (etr_mul_left hC f (etr_comm_left hC hEpEm g)), hZ, sub_zero]
  -- Step 5: Prove tr₁ (comm ep x) = 0 for all x, hence 2 * tr₁ (comm ep x * ep) = 0
  have hTrCommEp : ∀ x : E, tr₁ (comm ep x) = 0 := by
    intro x
    have hDecomp : x = x * ep + x * em := by
      dsimp only [ep, em]; simp only [mul_sub, mul_one]; abel
    have hPlus : ∀ a : E, Ep₁ 0 a → tr₁ (comm a ep) = 0 := by
      intro a ha
      have hId : comm a ep = comm (a * em) ep + comm (em * a) ep + comm (ep * em) a := by
        dsimp only [em]
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
        abel
      have h1 : ETr Ep₁ Em₁ (a * em) :=
        hETr_of_0 _ ((hC 0).1.2.2.1 _ _ ha) ((hC 0).2.2.2.2 _ _ hem)
      have h2 : ETr Ep₁ Em₁ (em * a) :=
        hETr_of_0 _ ((hC 0).1.2.2.2 _ _ ha) ((hC 0).2.2.2.1 _ _ hem)
      have hC1 := etr_comm_left hC h1 ep
      have hC2 := etr_comm_left hC h2 ep
      have hC3 := etr_comm_left hC hEpEm a
      rw [hId, hTr.1 _ _ (etr_add hC hC1 hC2) hC3, hTr.1 _ _ hC1 hC2,
          tr_comm_eq_zero_of_left hC hTr h1 ep,
          tr_comm_eq_zero_of_left hC hTr h2 ep,
          tr_comm_eq_zero_of_left hC hTr hEpEm a, add_zero, add_zero]
    have hMinus : ∀ b : E, Em₁ 0 b → tr₁ (comm b em) = 0 := by
      intro b hb
      have hId : comm b em = comm (b * ep) em + comm (ep * b) em + comm (em * ep) b := by
        have hepEq : ep = 1 - em := by dsimp only [em]; abel
        rw [hepEq]
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
        abel
      have h1 : ETr Ep₁ Em₁ (b * ep) :=
        hETr_of_0 _ ((hC 0).1.2.2.2 _ _ hep) ((hC 0).2.2.2.1 _ _ hb)
      have h2 : ETr Ep₁ Em₁ (ep * b) :=
        hETr_of_0 _ ((hC 0).1.2.2.1 _ _ hep) ((hC 0).2.2.2.2 _ _ hb)
      have hEmEp : ETr Ep₁ Em₁ (em * ep) :=
        hETr_of_0 _ ((hC 0).1.2.2.2 _ _ hep) ((hC 0).2.2.2.1 _ _ hem)
      have hC1 := etr_comm_left hC h1 em
      have hC2 := etr_comm_left hC h2 em
      have hC3 := etr_comm_left hC hEmEp b
      rw [hId, hTr.1 _ _ (etr_add hC hC1 hC2) hC3, hTr.1 _ _ hC1 hC2,
          tr_comm_eq_zero_of_left hC hTr h1 em,
          tr_comm_eq_zero_of_left hC hTr h2 em,
          tr_comm_eq_zero_of_left hC hTr hEmEp b, add_zero, add_zero]
    conv_lhs => rw [hDecomp]
    rw [comm_add_right, hTr.1 _ _ (hCE (x * ep)) (hCE (x * em))]
    have hP0 : tr₁ (comm ep (x * ep)) = 0 := by
      have hNeg : comm ep (x * ep) = -comm (x * ep) ep := by simp only [OMA.S_mo_240045.comm]; abel
      rw [hNeg, tr_neg hTr (by rw [← neg_neg (comm (x * ep) ep), ← hNeg]; exact etr_neg hC (hCE (x * ep))),
          hPlus (x * ep) ((hC 0).1.2.2.2 _ _ hep), neg_zero]
    have hM0 : tr₁ (comm ep (x * em)) = 0 := by
      have hEq : comm ep (x * em) = comm (x * em) em := by
        dsimp only [em]; simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [hEq, hMinus (x * em) ((hC 0).2.2.2.2 _ _ hem)]
    rw [hP0, hM0, add_zero]
  refine ⟨hCommETr, ?_, ?_⟩
  · rw [hIndep, hRes1, hRel, mul_sub]
    have hTwo : 2 * tr₁ (comm ep (f * g) * ep) = 0 := by
      rw [two_mul]
      have hSym : tr₁ (comm ep (f * g) * ep) = tr₁ (ep * comm ep (f * g)) :=
        tr_mul_comm hC hTr (hCE (f * g)) ep
      conv_lhs => rw [hSym]
      -- Use ep * comm ep x + comm ep x * ep = comm ep x - comm (ep * em) x
      rw [← hSym]
      conv_lhs => arg 1; rw [hSym]
      rw [← hTr.1 _ _ (etr_mul_left hC ep (hCE (f * g))) (etr_mul_right hC (hCE (f * g)) ep)]
      have hId : ep * comm ep (f * g) + comm ep (f * g) * ep =
          comm ep (f * g) - comm (ep * em) (f * g) := by
        dsimp only [em]
        simp only [OMA.S_mo_240045.comm, mul_sub, sub_mul, mul_one, mul_assoc]
        abel
      rw [hId, tr_sub hC hTr (hCE (f * g))
            (etr_comm_left hC hEpEm (f * g)),
          hTrCommEp (f * g), tr_comm_eq_zero_of_left hC hTr hEpEm (f * g), sub_self]
    rw [hTwo, sub_zero]
  · intro hidem
    rw [hIndep, hRes1, hRel]
    have hZ : tr₁ (comm ep (f * g) * ep) = 0 := by
      have hEq : comm ep (f * g) * ep = -((em * (f * g)) * ep) := by
        dsimp only [em]
        simp only [OMA.S_mo_240045.comm, sub_mul, one_mul, mul_assoc]
        rw [hidem]
        abel
      have hETrNeg : ETr Ep₁ Em₁ ((em * (f * g)) * ep) :=
        hETr_of_0 _ ((hC 0).1.2.2.2 _ _ hep) ((hC 0).2.2.2.1 _ _ ((hC 0).2.2.2.1 _ _ hem))
      have hETrRev : ETr Ep₁ Em₁ (ep * (em * (f * g))) := by
        have h0eq : ep * (em * (f * g)) = 0 := by
          dsimp only [em]
          rw [← mul_assoc, mul_sub, mul_one, hidem, sub_self, zero_mul]
        rw [h0eq]
        exact etr_zero_of_split hC he₁
      rw [hEq, tr_neg hTr hETrNeg, tr_mul_comm_of_prod hC hTr hETrNeg hETrRev]
      have h0eq : ep * (em * (f * g)) = 0 := by
        dsimp only [em]
        rw [← mul_assoc, mul_sub, mul_one, hidem, sub_self, zero_mul]
      rw [h0eq, tr_zero_of_etr hTr (etr_zero_of_split hC he₁), neg_zero]
    rw [hZ, sub_zero]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_240045.main := by
  intro k E _ _ _ m Ep Em tr K hC hTr hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Well-definedness in E_tr
    intro e he f₀ f σ
    exact orderedCommProd_mem_ETr hC he f₀ f σ
  · -- Part 2: Independence of splitting
    intro e₁ e₂ he₁ he₂ f₀ f hf₀ hf
    exact tateBeilinsonRes_indep_split hC hTr hK he₁ he₂ f₀ f hf₀ hf
  · -- Part 3: Kähler (m+1)-form identities
    intro e he f₀ f hf₀ hf
    have h0 : ETr Ep Em 0 := etr_zero_of_split hC he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 3.1: Additivity in f₀
      intro g₀
      unfold tateBeilinsonRes
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [← mul_add]
      congr 1
      have hEq : orderedCommProd e f σ (f₀ + g₀) =
          orderedCommProd e f σ f₀ + orderedCommProd e f σ g₀ := by
        simp only [orderedCommProd, foldl_eq_mul_listProd, add_mul]
      rw [hEq, hTr.1 _ _ (orderedCommProd_mem_ETr hC he f₀ f σ)
                         (orderedCommProd_mem_ETr hC he g₀ f σ)]
    · -- 3.2: k-homogeneity in f₀
      intro c
      unfold tateBeilinsonRes
      rw [my_mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      have hEq : orderedCommProd e f σ (c • f₀) = c • orderedCommProd e f σ f₀ := by
        simp only [orderedCommProd, foldl_eq_mul_listProd, smul_mul_assoc]
      rw [hEq, hTr.2.1 c _ (orderedCommProd_mem_ETr hC he f₀ f σ), mul_left_comm]
    · -- 3.3: Additivity in slot r
      intro r g h
      unfold tateBeilinsonRes
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [← mul_add]
      congr 1
      let p := σ.symm r
      let F : Fin (m + 1) → E := fun i => comm (e i) (f (σ i))
      have hUpd : ∀ y, orderedCommProd e (Function.update f r y) σ f₀ =
          f₀ * (listProd ((List.finRange (m + 1)).take p.1) F * comm (e p) y *
                listProd ((List.finRange (m + 1)).drop (p.1 + 1)) F) := by
        intro y
        unfold orderedCommProd
        rw [foldl_eq_mul_listProd]
        have hFun : (fun i => comm (e i) (Function.update f r y (σ i))) =
            Function.update F p (comm (e p) y) := by
          funext i
          by_cases hip : i = p
          · subst hip; simp only [p, Equiv.apply_symm_apply, Function.update_self]
          · have hne : σ i ≠ r := fun hEq => hip (by dsimp only [p]; rw [← hEq, Equiv.symm_apply_apply])
            simp only [F, Function.update_of_ne hne, Function.update_of_ne hip]
        rw [hFun, listProd_finRange_update]
      have hEq : orderedCommProd e (Function.update f r (g + h)) σ f₀ =
          orderedCommProd e (Function.update f r g) σ f₀ +
          orderedCommProd e (Function.update f r h) σ f₀ := by
        rw [hUpd (g + h), hUpd g, hUpd h, comm_add_right]
        simp only [mul_add, add_mul]
      rw [hEq, hTr.1 _ _ (orderedCommProd_mem_ETr hC he f₀ (Function.update f r g) σ)
                         (orderedCommProd_mem_ETr hC he f₀ (Function.update f r h) σ)]
    · -- 3.4: k-homogeneity in slot r
      intro r c g
      unfold tateBeilinsonRes
      rw [my_mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      let p := σ.symm r
      let F : Fin (m + 1) → E := fun i => comm (e i) (f (σ i))
      have hUpd : ∀ y, orderedCommProd e (Function.update f r y) σ f₀ =
          f₀ * (listProd ((List.finRange (m + 1)).take p.1) F * comm (e p) y *
                listProd ((List.finRange (m + 1)).drop (p.1 + 1)) F) := by
        intro y
        unfold orderedCommProd
        rw [foldl_eq_mul_listProd]
        have hFun : (fun i => comm (e i) (Function.update f r y (σ i))) =
            Function.update F p (comm (e p) y) := by
          funext i
          by_cases hip : i = p
          · subst hip; simp only [p, Equiv.apply_symm_apply, Function.update_self]
          · have hne : σ i ≠ r := fun hEq => hip (by dsimp only [p]; rw [← hEq, Equiv.symm_apply_apply])
            simp only [F, Function.update_of_ne hne, Function.update_of_ne hip]
        rw [hFun, listProd_finRange_update]
      have hEq : orderedCommProd e (Function.update f r (c • g)) σ f₀ =
          c • orderedCommProd e (Function.update f r g) σ f₀ := by
        rw [hUpd (c • g), hUpd g, comm_smul_right, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [hEq, hTr.2.1 c _ (orderedCommProd_mem_ETr hC he f₀ (Function.update f r g) σ),
          mul_left_comm]
    · -- 3.5: Alternating property
      intro a b hab hfab
      unfold tateBeilinsonRes
      refine sum_perm_swap_left_cancel hab _ (fun σ => ?_)
      congr 1
      unfold orderedCommProd
      rw [foldl_eq_mul_listProd, foldl_eq_mul_listProd]
      congr 1
      refine listProd_congr (fun i _ => ?_)
      congr 1
      change f (Equiv.swap a b (σ i)) = f (σ i)
      by_cases h1 : σ i = a
      · rw [h1, Equiv.swap_apply_left, hfab]
      · by_cases h2 : σ i = b
        · rw [h2, Equiv.swap_apply_right, hfab]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · -- 3.6: Vanishing on constants
      intro r c hfr
      unfold tateBeilinsonRes
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      have hProd0 : orderedCommProd e f σ f₀ = 0 := by
        unfold orderedCommProd
        rw [foldl_eq_mul_listProd, listProd_finRange_split _ (σ.symm r)]
        rw [Equiv.apply_symm_apply, hfr, comm_algebraMap_right, mul_zero, zero_mul, mul_zero]
      rw [hProd0, tr_zero_of_etr hTr h0, mul_zero]
    · -- 3.7: Full Leibniz rule
      intro r g h hg hh
      exact tateBeilinsonRes_leibniz hC hTr hK he f₀ f hf₀ hf r g h hg hh
  · -- Part 4: Exact agreement with Tate's n = 1 formula
    intro Ep₁ Em₁ tr₁ e₁ hC₁ hTr₁ he₁ f g f₁ f₂ g₁ g₂ hKf hKg hf₁ hf₂ hf_eq hg₁ hg₂ hg_eq
    exact tateBeilinsonRes_one_eq_tate hC₁ hTr₁ hK he₁ f g f₁ f₂ g₁ g₂ hKf hKg
      hf₁ hf₂ hf_eq hg₁ hg₂ hg_eq

