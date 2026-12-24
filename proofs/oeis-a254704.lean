import OMAStatements.S_oeis_a254704
import Mathlib

namespace OMA.Ties254704
open OMA.S_oeis_a254704 Finset PowerSeries

private def qa0 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i < v)
private def upto {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i ≤ v)
private def qa1 {W : ℕ} (y : Fin W → ℕ) (k v : ℕ) := (qa0 y v).card < k ∧ k < (upto y v).card

/-- A tie at the cut means fewer than k entries are strictly below v and more than k are at most v. -/
private theorem qa2 {W k v : ℕ} (y : Fin W → ℕ) :
    (∃ S : Finset (Fin W), S.card = k ∧ (∀ i ∈ S, y i ≤ v) ∧ (∃ i ∈ S, y i = v) ∧
      (∀ i ∉ S, v ≤ y i) ∧ (∃ i ∉ S, y i = v)) ↔ qa1 y k v := by
  have il (i) : i ∈ qa0 y v ↔ y i < v := by simp [qa0]
  have iu (i) : i ∈ upto y v ↔ y i ≤ v := by simp [upto]
  constructor
  · rintro ⟨S,hS,hlo,⟨i,hi,ei⟩,hhi,⟨j,hj,ej⟩⟩
    have hls : qa0 y v ⊆ S := by
      intro a ha
      by_contra hn
      exact ((il a).mp ha).not_ge (hhi a hn)
    have hsu : S ⊆ upto y v := fun a ha => (iu a).mpr (hlo a ha)
    rw [← hS]
    refine ⟨card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hls,?_⟩),
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsu,?_⟩)⟩
    · intro e
      have hh := (il i).mp (e.symm ▸ hi)
      omega
    · intro e
      exact hj (e.symm ▸ (iu j).mpr ej.le)
  · rintro ⟨hl,hu⟩
    have sub : qa0 y v ⊆ upto y v := fun i hi => (iu i).mpr ((il i).mp hi).le
    obtain ⟨S,hls,hsu,hs⟩ := exists_subsuperset_card_eq sub hl.le hu.le
    have lo : ∃ i ∈ S, i ∉ qa0 y v := by
      by_contra! h
      have := card_le_card (show S ⊆ qa0 y v from h)
      omega
    have hi : ∃ j ∈ upto y v, j ∉ S := by
      by_contra! h
      have := card_le_card (show upto y v ⊆ S from h)
      omega
    obtain ⟨i,hi',hni⟩ := lo
    obtain ⟨j,hj,hnj⟩ := hi
    refine ⟨S,hs,fun a ha => (iu a).mp (hsu ha),⟨i,hi',?_⟩,?_,⟨j,hnj,?_⟩⟩
    · exact le_antisymm ((iu i).mp (hsu hi')) (le_of_not_gt (fun h => hni ((il i).mpr h)))
    · intro a ha
      exact le_of_not_gt (fun h => ha (hls ((il a).mpr h)))
    · exact le_antisymm ((iu j).mp hj) (le_of_not_gt (fun h => hnj (hls ((il j).mpr h))))

private def win {W : ℕ} (f : ℕ → ℕ) (i : ℕ) (t : Fin W) := f (i+t.val)
private theorem qa3 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (qa0 y v).card = ∑ t : Fin W, if y t < v then 1 else 0 := by simp [qa0]
private theorem qa4 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (upto y v).card = ∑ t : Fin W, if y t ≤ v then 1 else 0 := by simp [upto]

/-- Sliding the window loses at most one of the entries counted at the qa0 threshold. -/
private theorem qa5 (f : ℕ → ℕ) (i d v w : ℕ) (h : v < w) :
    (upto (win (W:=d+1) f i) v).card ≤ (qa0 (win (W:=d+1) f (i+1)) w).card + 1 ∧
    (upto (win (W:=d+1) f (i+1)) v).card ≤ (qa0 (win (W:=d+1) f i) w).card + 1 := by
  have shared : (∑ j : Fin d, if f (i+1+j.val) ≤ v then 1 else 0) ≤
      ∑ j : Fin d, if f (i+1+j.val) < w then 1 else 0 := by
    apply sum_le_sum
    intro j _
    split <;> split <;> omega
  have ind (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simp only [qa4,qa3]
  constructor
  · rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add (ind (f i ≤ v)) shared
    exact hh.trans (by omega)
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add shared (ind (f (i+(Fin.last d).val).succ ≤ v))
    exact hh.trans (Nat.succ_le_succ (Nat.le_add_left _ _))

private theorem qa6 {f : ℕ → ℕ} {i d k v w : ℕ}
    (hv : qa1 (win (W:=d+1) f i) k v) (hw : qa1 (win (W:=d+1) f (i+1)) k w) :
    v=w := by
  unfold qa1 at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := (qa5 f i d v w h).1; omega
  · exact h
  · have := (qa5 f i d w v h).2; omega

private theorem qa7 {W : ℕ} {y : Fin W → ℕ} {k v w : ℕ}
    (hv : qa1 y k v) (hw : qa1 y k w) : v=w := by
  have cmp (a b : ℕ) (h : a < b) : (upto y a).card ≤ (qa0 y b).card :=
    card_le_card (by
      intro i hi
      have hy : y i ≤ a := by simpa [upto] using hi
      simpa [qa0] using (hy.trans_lt h))
  unfold qa1 at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := cmp _ _ h; omega
  · exact h
  · have := cmp _ _ h; omega


private abbrev Word (n : ℕ) := Fin 10 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def qa8 {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 10 → Tag :=
  fun i => tag v.val (x i).val

private def qa9 (c : Fin 10 → Tag) (i : Fin 6) : Prop :=
  let y (t : Fin 5) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def qaa (c : Fin 10 → Tag) := ∀ i, qa9 c i
private instance (c : Fin 10 → Tag) : Decidable (qaa c) := by unfold qaa qa9; infer_instance

private theorem qab {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 6) :
    qa9 (qa8 v x) i ↔ qa1 (win (W:=5) (get x) i.val) 2 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 5) : i.val+t.val < 10 := by omega
  simp only [qa9,qa8,qa1,qa3,qa4,win,hzero,htwo,OMA.S_oeis_a254704.get,
    dif_pos (bound _)]

private theorem qac {n : ℕ} (x : Word n) :
    good x = true ↔ ∀ i : Fin 6, ∃ v : Fin (n+1), qa1 (win (W:=5) (get x) i.val) 2 v.val := by
  simp only [good,decide_eq_true_eq,mem_powersetCard,subset_univ,true_and]
  constructor
  · intro h i
    obtain ⟨s,hs,v,hv,g⟩ := h i.val i.isLt
    exact ⟨⟨v,hv⟩,(qa2 _).mp ⟨s,hs,g⟩⟩
  · intro h i hi
    obtain ⟨v,hv⟩ := h ⟨i,hi⟩
    obtain ⟨s,hs,g⟩ := (qa2 _).mpr hv
    exact ⟨s,hs,v.val,v.isLt,g⟩

private theorem qad {n : ℕ} (x : Word n) :
    good x = true ↔ ∃ v : Fin (n+1), qaa (qa8 v x) := by
  rw [qac]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0
    have same : ∀ i : Fin 6, ∀ w : Fin (n+1), qa1 (win (W:=5) (get x) i.val) 2 w.val → v = w := by
      intro i
      induction i using Fin.induction with
      | zero => intro w hw; exact Fin.ext (qa7 hv hw)
      | succ j ih =>
        intro w hw
        obtain ⟨u,hu⟩ := h j.castSucc
        exact (ih u hu).trans (Fin.ext (qa6 hu hw))
    refine ⟨v,fun i => (qab _ _ _).mpr ?_⟩
    obtain ⟨w,hw⟩ := h i
    exact same i w hw ▸ hw
  · rintro ⟨v,h⟩ i
    exact ⟨v,(qab _ _ _).mp (h i)⟩

private theorem qae {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : qaa (qa8 v x)) (g : qaa (qa8 w x)) : v = w :=
  Fin.ext (qa7 ((qab _ _ 0).mp (h 0)) ((qab _ _ 0).mp (g 0)))


private def qaf (l h : ℕ) (c : Tag) := if c = 0 then l else if c = 1 then 1 else h
private theorem qag {n : ℕ} (v : Fin (n+1)) (c : Tag) :
    Fintype.card {x : Fin (n+1) // tag v.val x.val = c} = qaf v.val (n-v.val) c := by
  rw [Fintype.card_subtype]
  fin_cases c
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 0) = Iio v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      change _ ↔ x.val < v.val
      unfold tag
      split <;> (try split) <;> simp_all
    exact (congrArg Finset.card eqset).trans (Fin.card_Iio _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 1) = {v} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton,← Fin.val_inj]
      unfold tag
      split <;> (try split) <;> simp_all
      omega
    exact (congrArg Finset.card eqset).trans (card_singleton _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 2) = Ioi v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Ioi]
      change _ ↔ v.val < x.val
      unfold tag
      split <;> (try split) <;> simp_all <;> omega
    exact (congrArg Finset.card eqset).trans (Fin.card_Ioi _)

private abbrev qah (n : ℕ) (v : Fin (n+1)) (c : Fin 10 → Tag) :=
  (i : Fin 10) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev qai := {c : Fin 10 → Tag // qaa c}

private def qaj {n : ℕ} (z : Σ v : Fin (n+1), Σ c : qai, qah n v c.val) :
    {x : Word n // good x = true} :=
  let x := fun i => (z.2.2 i).val
  have hc : qa8 z.1 x = z.2.1.val := funext (fun i => (z.2.2 i).property)
  ⟨x,(qad x).mpr ⟨z.1,hc ▸ z.2.1.property⟩⟩

private theorem qak (n : ℕ) : Function.Bijective (@qaj n) := by
  constructor
  · rintro ⟨v,⟨c,hc⟩,x⟩ ⟨w,⟨d,hd⟩,y⟩ hh
    have eqxy : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val hh
    have colx : qa8 v (fun i => (x i).val) = c := funext fun i => (x i).property
    have coly : qa8 w (fun i => (y i).val) = d := funext fun i => (y i).property
    have h1 : qaa (qa8 v (fun i => (x i).val)) := by rw [colx]; exact hc
    have h2 : qaa (qa8 w (fun i => (x i).val)) := by rw [eqxy,coly]; exact hd
    have hv : v=w := qae h1 h2
    subst w
    have hcd : c=d := colx.symm.trans ((congrArg (qa8 v) eqxy).trans coly)
    subst d
    have : x=y := funext (fun i => Subtype.ext (congrFun eqxy i))
    subst y
    rfl
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (qad _).mp hx
    exact ⟨⟨v,⟨qa8 v x,hv⟩,fun i => ⟨x i,rfl⟩⟩,rfl⟩

private def qal (l h : ℕ) : ℕ := ∑ c : qai, ∏ i, qaf l h (c.val i)

private theorem qam (n : ℕ) : (a n : ℚ) =
    ∑ j ∈ range (n+1), (qal j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @qaj n z) (qak n))
  rw [Fintype.card_subtype] at e
  unfold a
  push_cast
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,qag,qal]


private def qan : (m : ℕ) → List (Fin m → Tag)
  | 0 => [Fin.elim0]
  | m+1 => (qan m).map (Fin.cons 0) ++ (qan m).map (Fin.cons 1) ++
      (qan m).map (Fin.cons 2)

private theorem qao (m : ℕ) (f : (Fin m → Tag) → ℕ) :
    ∑ c, f c = ((qan m).map f).sum := by
  induction m with
  | zero => simp [qan,Unique.eq_default (Fin.elim0 : Fin 0 → Tag)]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp f,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      qan,List.map_append,List.sum_append,List.map_map]
    rw [← ih,← ih,← ih,add_assoc]
    rfl

private def cnt (c : Fin 10 → Tag) (x : Tag) : ℕ := ∑ i, if c i = x then 1 else 0
private def exps (c : Fin 10 → Tag) : ℕ × ℕ := (cnt c 0,cnt c 2)
private def eval (l h : ℕ) (p : ℕ × ℕ) := l^p.1*h^p.2

private theorem qap (c : Fin 10 → Tag) (l h : ℕ) :
    ∏ i, qaf l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : qaf l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [qaf]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private abbrev Hist := List ((ℕ × ℕ) × ℕ)
private def bump (key : ℕ × ℕ) : Hist → Hist
  | [] => [(key,1)]
  | (p,k)::xs => if key=p then (p,k+1)::xs else (p,k)::bump key xs

/-- Each exponent pair records how many positions take a qa0 or a higher value. -/
private def qaq (xs : List (ℕ × ℕ)) : Hist := xs.foldr bump []
private def qar (l h : ℕ) (xs : Hist) := (xs.map (fun p => p.2*eval l h p.1)).sum

private theorem qas (key : ℕ × ℕ) (l h : ℕ) (xs : Hist) :
    qar l h (bump key xs) = eval l h key + qar l h xs := by
  induction xs with
  | nil => simp [qar,bump]
  | cons p xs ih =>
    rcases p with ⟨p,k⟩
    by_cases he : key=p
    · subst key
      simp [bump,qar,Nat.add_mul]
      omega
    · simp [bump,he,qar] at ih ⊢
      omega

private theorem qat (l h : ℕ) (xs : List (ℕ × ℕ)) :
    qar l h (qaq xs) = (xs.map (eval l h)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change qar l h (bump p (qaq xs)) = _
    rw [qas,ih,List.map_cons,List.sum_cons]


private def qau (c : Fin 10 → Tag) : Prop :=
  ((((if c 0 = 0 then 1 else 0 : ℕ) + ((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + (if c 4 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 0 ≠ 2 then 1 else 0 : ℕ) + ((if c 1 ≠ 2 then 1 else 0 : ℕ) + ((if c 2 ≠ 2 then 1 else 0 : ℕ) + ((if c 3 ≠ 2 then 1 else 0 : ℕ) + (if c 4 ≠ 2 then 1 else 0 : ℕ)))))) ∧ ((((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + (if c 5 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 1 ≠ 2 then 1 else 0 : ℕ) + ((if c 2 ≠ 2 then 1 else 0 : ℕ) + ((if c 3 ≠ 2 then 1 else 0 : ℕ) + ((if c 4 ≠ 2 then 1 else 0 : ℕ) + (if c 5 ≠ 2 then 1 else 0 : ℕ)))))) ∧ ((((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + (if c 6 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 2 ≠ 2 then 1 else 0 : ℕ) + ((if c 3 ≠ 2 then 1 else 0 : ℕ) + ((if c 4 ≠ 2 then 1 else 0 : ℕ) + ((if c 5 ≠ 2 then 1 else 0 : ℕ) + (if c 6 ≠ 2 then 1 else 0 : ℕ)))))) ∧ ((((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + (if c 7 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 3 ≠ 2 then 1 else 0 : ℕ) + ((if c 4 ≠ 2 then 1 else 0 : ℕ) + ((if c 5 ≠ 2 then 1 else 0 : ℕ) + ((if c 6 ≠ 2 then 1 else 0 : ℕ) + (if c 7 ≠ 2 then 1 else 0 : ℕ)))))) ∧ ((((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + (if c 8 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 4 ≠ 2 then 1 else 0 : ℕ) + ((if c 5 ≠ 2 then 1 else 0 : ℕ) + ((if c 6 ≠ 2 then 1 else 0 : ℕ) + ((if c 7 ≠ 2 then 1 else 0 : ℕ) + (if c 8 ≠ 2 then 1 else 0 : ℕ)))))) ∧ (((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + ((if c 8 = 0 then 1 else 0 : ℕ) + (if c 9 = 0 then 1 else 0 : ℕ))))) < 2 ∧ 2 < ((if c 5 ≠ 2 then 1 else 0 : ℕ) + ((if c 6 ≠ 2 then 1 else 0 : ℕ) + ((if c 7 ≠ 2 then 1 else 0 : ℕ) + ((if c 8 ≠ 2 then 1 else 0 : ℕ) + (if c 9 ≠ 2 then 1 else 0 : ℕ)))))))))))

private instance (c : Fin 10 → Tag) : Decidable (qau c) := by unfold qau; infer_instance

private theorem qav (c : Fin 10 → Tag) : qaa c ↔ qau c := by
  simp only [qaa,qa9,qau,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.forall_fin_zero,and_true]
  rfl

private def qaw (c : Fin 10 → Tag) : ℕ × ℕ :=
  (((if c 0 = 0 then 1 else 0 : ℕ) + ((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + ((if c 8 = 0 then 1 else 0 : ℕ) + (if c 9 = 0 then 1 else 0 : ℕ)))))))))), ((if c 0 = 2 then 1 else 0 : ℕ) + ((if c 1 = 2 then 1 else 0 : ℕ) + ((if c 2 = 2 then 1 else 0 : ℕ) + ((if c 3 = 2 then 1 else 0 : ℕ) + ((if c 4 = 2 then 1 else 0 : ℕ) + ((if c 5 = 2 then 1 else 0 : ℕ) + ((if c 6 = 2 then 1 else 0 : ℕ) + ((if c 7 = 2 then 1 else 0 : ℕ) + ((if c 8 = 2 then 1 else 0 : ℕ) + (if c 9 = 2 then 1 else 0 : ℕ)))))))))))

private theorem qax (c : Fin 10 → Tag) : exps c = qaw c := by
  simp only [exps,cnt,qaw,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl
private def qay {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) :=
  ((qan m).filter (fun c => decide (qau (e c)))).map (fun c => qaw (e c))

private def part {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) (l h : ℕ) :=
  ∑ c, if qaa (e c) then eval l h (exps (e c)) else 0

private theorem qaz (l h : ℕ) : qal l h = part id l h := by
  unfold part qal
  rw [← Finset.sum_subtype (univ.filter qaa) (by simp) (fun c : Fin 10 → Tag => ∏ i, qaf l h (c i))]
  simp only [Finset.sum_filter,qap,id_eq]

private theorem qb0 {m : ℕ} (e : (Fin (m+1) → Tag) → (Fin 10 → Tag)) (l h : ℕ) :
    part e l h = part (fun c => e (Fin.cons 0 c)) l h +
      (part (fun c => e (Fin.cons 1 c)) l h + part (fun c => e (Fin.cons 2 c)) l h) := by
  unfold part
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private theorem qb1 {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) (l h : ℕ) :
    part e l h = qar l h (qaq (qay e)) := by
  rw [part,qao,qat]
  unfold qay
  simp only [← qav,← qax]
  simp only [List.map_map,Function.comp_def]
  generalize qan m = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : qaa (e x) <;> simp [h,ih]

section

private theorem qb2 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 0 c)))) l h = 0 := by
  have forbid (c : Fin 8 → Tag) : ¬ qaa ((fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 0 c)))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : (1 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + ((if c 1 = 0 then 1 else 0 : ℕ) + (if c 2 = 0 then 1 else 0 : ℕ))))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem qb3 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ qaa ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : (1 + (0 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + (if c 1 = 0 then 1 else 0 : ℕ))))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem qb4 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((1,4),1), ((1,3),13), ((2,3),41), ((1,2),21), ((2,2),75), ((2,4),3), ((1,1),7), ((2,1),30), ((1,0),1), ((2,0),5)] := by decide +kernel

private theorem qb5 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    l + 7*l*h + 21*l*h^2 + 13*l*h^3 + l*h^4 + 5*l^2 + 30*l^2*h + 75*l^2*h^2 + 41*l^2*h^3 + 3*l^2*h^4 := by
  rw [qb1,qb4]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qb6 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 c)))))) =
    [((1,4),5), ((2,4),15), ((1,3),15), ((2,3),51), ((1,2),7), ((2,2),30), ((1,1),1), ((2,1),5)] := by decide +kernel

private theorem qb7 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 c))))) l h =
    l*h + 7*l*h^2 + 15*l*h^3 + 5*l*h^4 + 5*l^2*h + 30*l^2*h^2 + 51*l^2*h^3 + 15*l^2*h^4 := by
  rw [qb1,qb6]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qb8 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 c)))) l h =
    l + 8*l*h + 28*l*h^2 + 28*l*h^3 + 6*l*h^4 + 5*l^2 + 35*l^2*h + 105*l^2*h^2 + 92*l^2*h^3 + 18*l^2*h^4 := by
  rw [qb0,qb3,qb5,qb7]
  ring

private theorem qb9 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ qaa ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : (1 + (0 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + (if c 1 = 0 then 1 else 0 : ℕ))))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem qba : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 1 c)))))) =
    [((1,4),8), ((2,4),24), ((1,3),18), ((2,3),62), ((1,2),7), ((2,2),30), ((1,1),1), ((2,1),5)] := by decide +kernel

private theorem qbb (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 1 c))))) l h =
    l*h + 7*l*h^2 + 18*l*h^3 + 8*l*h^4 + 5*l^2*h + 30*l^2*h^2 + 62*l^2*h^3 + 24*l^2*h^4 := by
  rw [qb1,qba]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbc : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 2 c)))))) =
    [((1,4),6), ((2,4),18), ((1,3),4), ((2,3),16), ((1,2),1), ((2,2),5)] := by decide +kernel

private theorem qbd (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 2 c))))) l h =
    l*h^2 + 4*l*h^3 + 6*l*h^4 + 5*l^2*h^2 + 16*l^2*h^3 + 18*l^2*h^4 := by
  rw [qb1,qbc]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbe (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 c)))) l h =
    l*h + 8*l*h^2 + 22*l*h^3 + 14*l*h^4 + 5*l^2*h + 35*l^2*h^2 + 78*l^2*h^3 + 42*l^2*h^4 := by
  rw [qb0,qb9,qbb,qbd]
  ring

private theorem qbf (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 0 c))) l h =
    l + 9*l*h + 36*l*h^2 + 50*l*h^3 + 20*l*h^4 + 5*l^2 + 40*l^2*h + 140*l^2*h^2 + 170*l^2*h^3 + 60*l^2*h^4 := by
  rw [qb0,qb2,qb8,qbe]
  ring

private theorem qbg (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ qaa ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : (0 + (1 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + (if c 1 = 0 then 1 else 0 : ℕ))))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem qbh : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 c)))))) =
    [((1,4),1), ((1,3),13), ((2,3),31), ((1,2),21), ((2,2),60), ((2,4),2), ((1,1),7), ((2,1),24), ((1,0),1), ((2,0),4)] := by decide +kernel

private theorem qbi (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 c))))) l h =
    l + 7*l*h + 21*l*h^2 + 13*l*h^3 + l*h^4 + 4*l^2 + 24*l^2*h + 60*l^2*h^2 + 31*l^2*h^3 + 2*l^2*h^4 := by
  rw [qb1,qbh]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbj : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 c)))))) =
    [((1,4),5), ((2,4),10), ((1,3),15), ((2,3),39), ((1,2),7), ((2,2),24), ((1,1),1), ((2,1),4)] := by decide +kernel

private theorem qbk (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 c))))) l h =
    l*h + 7*l*h^2 + 15*l*h^3 + 5*l*h^4 + 4*l^2*h + 24*l^2*h^2 + 39*l^2*h^3 + 10*l^2*h^4 := by
  rw [qb1,qbj]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbl (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 c)))) l h =
    l + 8*l*h + 28*l*h^2 + 28*l*h^3 + 6*l*h^4 + 4*l^2 + 28*l^2*h + 84*l^2*h^2 + 70*l^2*h^3 + 12*l^2*h^4 := by
  rw [qb0,qbg,qbi,qbk]
  ring

private theorem qbm : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 c)))))) =
    [((1,4),1), ((1,3),13), ((2,3),21), ((1,2),21), ((2,2),45), ((2,4),1), ((1,1),7), ((2,1),18), ((1,0),1), ((2,0),3)] := by decide +kernel

private theorem qbn (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 c))))) l h =
    l + 7*l*h + 21*l*h^2 + 13*l*h^3 + l*h^4 + 3*l^2 + 18*l^2*h + 45*l^2*h^2 + 21*l^2*h^3 + l^2*h^4 := by
  rw [qb1,qbm]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbo : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((0,4),1), ((0,3),13), ((1,3),52), ((0,2),21), ((1,2),105), ((1,4),3), ((0,1),7), ((1,1),42), ((2,3),6), ((2,2),30), ((2,1),15), ((0,0),1), ((1,0),7), ((2,0),3)] := by decide +kernel

private theorem qbp (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    1 + 7*h + 21*h^2 + 13*h^3 + h^4 + 7*l + 42*l*h + 105*l*h^2 + 52*l*h^3 + 3*l*h^4 + 3*l^2 + 15*l^2*h + 30*l^2*h^2 + 6*l^2*h^3 := by
  rw [qb1,qbo]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbq : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 2 c)))))) =
    [((0,4),5), ((1,4),20), ((0,3),15), ((1,3),75), ((0,2),7), ((1,2),42), ((2,4),2), ((2,3),21), ((2,2),15), ((0,1),1), ((1,1),7), ((2,1),3)] := by decide +kernel

private theorem qbr (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 2 c))))) l h =
    h + 7*h^2 + 15*h^3 + 5*h^4 + 7*l*h + 42*l*h^2 + 75*l*h^3 + 20*l*h^4 + 3*l^2*h + 15*l^2*h^2 + 21*l^2*h^3 + 2*l^2*h^4 := by
  rw [qb1,qbq]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbs (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 c)))) l h =
    1 + 8*h + 28*h^2 + 28*h^3 + 6*h^4 + 8*l + 56*l*h + 168*l*h^2 + 140*l*h^3 + 24*l*h^4 + 6*l^2 + 36*l^2*h + 90*l^2*h^2 + 48*l^2*h^3 + 3*l^2*h^4 := by
  rw [qb0,qbn,qbp,qbr]
  ring

private theorem qbt : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 0 c)))))) =
    [((1,4),8), ((2,4),11), ((1,3),18), ((2,3),36), ((1,2),7), ((2,2),18), ((1,1),1), ((2,1),3)] := by decide +kernel

private theorem qbu (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 0 c))))) l h =
    l*h + 7*l*h^2 + 18*l*h^3 + 8*l*h^4 + 3*l^2*h + 18*l^2*h^2 + 36*l^2*h^3 + 11*l^2*h^4 := by
  rw [qb1,qbt]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbv : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 1 c)))))) =
    [((0,4),8), ((1,4),32), ((0,3),18), ((1,3),90), ((0,2),7), ((1,2),42), ((2,4),4), ((2,3),27), ((2,2),15), ((0,1),1), ((1,1),7), ((2,1),3)] := by decide +kernel

private theorem qbw (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 1 c))))) l h =
    h + 7*h^2 + 18*h^3 + 8*h^4 + 7*l*h + 42*l*h^2 + 90*l*h^3 + 32*l*h^4 + 3*l^2*h + 15*l^2*h^2 + 27*l^2*h^3 + 4*l^2*h^4 := by
  rw [qb1,qbv]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbx : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 2 c)))))) =
    [((0,4),6), ((1,4),30), ((0,3),4), ((1,3),24), ((0,2),1), ((1,2),7), ((2,4),9), ((2,3),9), ((2,2),3)] := by decide +kernel

private theorem qby (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 2 c))))) l h =
    h^2 + 4*h^3 + 6*h^4 + 7*l*h^2 + 24*l*h^3 + 30*l*h^4 + 3*l^2*h^2 + 9*l^2*h^3 + 9*l^2*h^4 := by
  rw [qb1,qbx]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qbz (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 c)))) l h =
    h + 8*h^2 + 22*h^3 + 14*h^4 + 8*l*h + 56*l*h^2 + 132*l*h^3 + 70*l*h^4 + 6*l^2*h + 36*l^2*h^2 + 72*l^2*h^3 + 24*l^2*h^4 := by
  rw [qb0,qbu,qbw,qby]
  ring

private theorem qc0 (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 1 c))) l h =
    1 + 9*h + 36*h^2 + 50*h^3 + 20*h^4 + 9*l + 72*l*h + 252*l*h^2 + 300*l*h^3 + 100*l*h^4 + 10*l^2 + 70*l^2*h + 210*l^2*h^2 + 190*l^2*h^3 + 39*l^2*h^4 := by
  rw [qb0,qbl,qbs,qbz]
  ring

private theorem qc1 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ qaa ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : (0 + (1 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + (if c 1 = 0 then 1 else 0 : ℕ))))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem qc2 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 1 c)))))) =
    [((1,4),11), ((2,4),25), ((1,3),20), ((2,3),56), ((1,2),7), ((2,2),24), ((1,1),1), ((2,1),4)] := by decide +kernel

private theorem qc3 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 1 c))))) l h =
    l*h + 7*l*h^2 + 20*l*h^3 + 11*l*h^4 + 4*l^2*h + 24*l^2*h^2 + 56*l^2*h^3 + 25*l^2*h^4 := by
  rw [qb1,qc2]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qc4 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 2 c)))))) =
    [((1,4),9), ((2,4),21), ((1,3),5), ((2,3),16), ((1,2),1), ((2,2),4)] := by decide +kernel

private theorem qc5 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 2 c))))) l h =
    l*h^2 + 5*l*h^3 + 9*l*h^4 + 4*l^2*h^2 + 16*l^2*h^3 + 21*l^2*h^4 := by
  rw [qb1,qc4]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qc6 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 c)))) l h =
    l*h + 8*l*h^2 + 25*l*h^3 + 20*l*h^4 + 4*l^2*h + 28*l^2*h^2 + 72*l^2*h^3 + 46*l^2*h^4 := by
  rw [qb0,qc1,qc3,qc5]
  ring

private theorem qc7 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 c)))))) =
    [((1,4),11), ((2,4),17), ((1,3),20), ((2,3),42), ((1,2),7), ((2,2),18), ((1,1),1), ((2,1),3)] := by decide +kernel

private theorem qc8 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 c))))) l h =
    l*h + 7*l*h^2 + 20*l*h^3 + 11*l*h^4 + 3*l^2*h + 18*l^2*h^2 + 42*l^2*h^3 + 17*l^2*h^4 := by
  rw [qb1,qc7]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qc9 : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((0,4),11), ((1,4),44), ((0,3),20), ((1,3),100), ((0,2),7), ((1,2),42), ((2,4),6), ((2,3),30), ((2,2),15), ((0,1),1), ((1,1),7), ((2,1),3)] := by decide +kernel

private theorem qca (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    h + 7*h^2 + 20*h^3 + 11*h^4 + 7*l*h + 42*l*h^2 + 100*l*h^3 + 44*l*h^4 + 3*l^2*h + 15*l^2*h^2 + 30*l^2*h^3 + 6*l^2*h^4 := by
  rw [qb1,qc9]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qcb : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 2 c)))))) =
    [((0,4),9), ((1,4),45), ((0,3),5), ((1,3),30), ((0,2),1), ((1,2),7), ((2,4),15), ((2,3),12), ((2,2),3)] := by decide +kernel

private theorem qcc (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 2 c))))) l h =
    h^2 + 5*h^3 + 9*h^4 + 7*l*h^2 + 30*l*h^3 + 45*l*h^4 + 3*l^2*h^2 + 12*l^2*h^3 + 15*l^2*h^4 := by
  rw [qb1,qcb]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qcd (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 c)))) l h =
    h + 8*h^2 + 25*h^3 + 20*h^4 + 8*l*h + 56*l*h^2 + 150*l*h^3 + 100*l*h^4 + 6*l^2*h + 36*l^2*h^2 + 84*l^2*h^3 + 38*l^2*h^4 := by
  rw [qb0,qc8,qca,qcc]
  ring

private theorem qce : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 0 c)))))) =
    [((1,4),10), ((2,4),18), ((1,3),5), ((2,3),12), ((1,2),1), ((2,2),3)] := by decide +kernel

private theorem qcf (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 0 c))))) l h =
    l*h^2 + 5*l*h^3 + 10*l*h^4 + 3*l^2*h^2 + 12*l^2*h^3 + 18*l^2*h^4 := by
  rw [qb1,qce]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qcg : qaq (qay (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 1 c)))))) =
    [((0,4),10), ((1,4),50), ((0,3),5), ((1,3),30), ((0,2),1), ((1,2),7), ((2,4),18), ((2,3),12), ((2,2),3)] := by decide +kernel

private theorem qch (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 1 c))))) l h =
    h^2 + 5*h^3 + 10*h^4 + 7*l*h^2 + 30*l*h^3 + 50*l*h^4 + 3*l^2*h^2 + 12*l^2*h^3 + 18*l^2*h^4 := by
  rw [qb1,qcg]
  simp only [qar,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem qci (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 2 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ qaa ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 (Fin.cons 2 c))))) c) := by
    intro hc
    have fast := (qav _).mp hc
    have hw : 2 < (0 + (0 + (0 + ((if c 0 ≠ 2 then 1 else 0 : ℕ) + (if c 1 ≠ 2 then 1 else 0 : ℕ))))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have b1 : (if c 1 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem qcj (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 c)))) l h =
    h^2 + 5*h^3 + 10*h^4 + 8*l*h^2 + 35*l*h^3 + 60*l*h^4 + 6*l^2*h^2 + 24*l^2*h^3 + 36*l^2*h^4 := by
  rw [qb0,qcf,qch,qci]
  ring

private theorem qck (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 2 c))) l h =
    h + 9*h^2 + 30*h^3 + 30*h^4 + 9*l*h + 72*l*h^2 + 210*l*h^3 + 180*l*h^4 + 10*l^2*h + 70*l^2*h^2 + 180*l^2*h^3 + 120*l^2*h^4 := by
  rw [qb0,qc6,qcd,qcj]
  ring

private theorem qcl (l h : ℕ) : part (fun c : Fin 10 → Tag => (show Fin 10 → Tag from c)) l h =
    1 + 10*h + 45*h^2 + 80*h^3 + 50*h^4 + 10*l + 90*l*h + 360*l*h^2 + 560*l*h^3 + 300*l*h^4 + 15*l^2 + 120*l^2*h + 420*l^2*h^2 + 540*l^2*h^3 + 219*l^2*h^4 := by
  rw [qb0,qbf,qc0,qck]
  ring

end

private def qcm (l h : ℕ) : ℕ :=
  219*h^4*l^2 + 300*h^4*l + 50*h^4 + 540*h^3*l^2 + 560*h^3*l + 80*h^3 + 420*h^2*l^2 + 360*h^2*l + 45*h^2 + 120*h*l^2 + 90*h*l + 10*h + 15*l^2 + 10*l + 1

private theorem qcn (l h : ℕ) : qal l h = qcm l h := by
  rw [qaz]
  exact (qcl l h).trans (by unfold qcm; ring)

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(n*(-4445*n - 14700) - 15316) - 4480) + t*(n*(n*(n*(2835*n + 20370) + 40950) + 28910) + t*(n*(n*(n*(5110*n + 15260) + 1960) - 21000) + t*(n*(n*(-15330*n - 42840) - 29050) + t*(n*(18396*n + 36540) + t*(-10220*n + 2190*t - 10465) + 14805) - 1050) - 10955) + 5250) + 295))/70

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(146*n + 1330) + 3640) + 4200) + 2639) + 1820) + 995) + 70)/70

private theorem qco (n b : ℕ) (hb : b ≤ n+1) :
    ∑ j ∈ range b, (qal j (n-j) : ℚ) = H n b := by
  induction b with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,H,zero_mul,zero_div]
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),qcn]
    unfold qcm H
    push_cast [Nat.cast_sub (show b ≤ n by omega)]
    ring

private theorem value (n : ℕ) : (a n : ℚ) = P n := by
  rw [qam,qco n (n+1) le_rfl]
  unfold H P
  push_cast
  ring

private theorem qcp (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+9 := ⟨n-9,by omega⟩
  simp only [show m+9-1 = m+8 by omega,show m+9-2 = m+7 by omega,show m+9-3 = m+6 by omega,show m+9-4 = m+5 by omega,show m+9-5 = m+4 by omega,show m+9-6 = m+3 by omega,show m+9-7 = m+2 by omega,show m+9-8 = m+1 by omega,value,P]
  push_cast
  ring

private theorem qcq :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (212 + 2846 * X + 6804 * X ^ 2 + 1163 * X ^ 3 - 472 * X ^ 4 - 48 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^8 = S - (8:ℕ) • (S*X^1) + (28:ℕ) • (S*X^2) - (56:ℕ) • (S*X^3) + (70:ℕ) • (S*X^4) - (56:ℕ) • (S*X^5) + (28:ℕ) • (S*X^6) - (8:ℕ) • (S*X^7) + (S*X^8) := by simp only [nsmul_eq_mul]; ring
  have rhs : (X * (212 + 2846 * X + 6804 * X ^ 2 + 1163 * X ^ 3 - 472 * X ^ 4 - 48 * X ^ 5 + 8 * X ^ 6 - X ^ 7) : PowerSeries ℚ) = (212:ℕ) • X^1 + (2846:ℕ) • X^2 + (6804:ℕ) • X^3 + (1163:ℕ) • X^4 - (472:ℕ) • X^5 - (48:ℕ) • X^6 + (8:ℕ) • X^7 - X^8 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases h : 9 ≤ n
  · have recn := qcp n h
    simp only [nsmul_eq_mul,if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega),
      if_pos (show 8 ≤ n by omega),
      if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n-1 < 1 by omega),
      if_neg (show ¬ n-2 < 1 by omega),
      if_neg (show ¬ n-3 < 1 by omega),
      if_neg (show ¬ n-4 < 1 by omega),
      if_neg (show ¬ n-5 < 1 by omega),
      if_neg (show ¬ n-6 < 1 by omega),
      if_neg (show ¬ n-7 < 1 by omega),
      if_neg (show ¬ n-8 < 1 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega)]
    norm_num
    linarith
  · interval_cases n <;> norm_num [value,P]

theorem result : type_of% @OMA.S_oeis_a254704.main := ⟨qcq,qcp⟩

end OMA.Ties254704

theorem OMA.solution : type_of% @OMA.S_oeis_a254704.main := OMA.Ties254704.result
