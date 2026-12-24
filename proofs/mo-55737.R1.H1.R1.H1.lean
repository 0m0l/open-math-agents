import OMAReductions.R_mo_55737_R1_H1_R1
-- Credit: @longvvy

/-!
# A bounded-area estimate by counting subwords

Give letters auxiliary labels and fold the expanded product one cancellation
at a time. In the resulting free group every label occurs at most twice
across the lifted relators and boundary together. Minimality rules out the
one kind of coincidence that could match two copies at the same position.

Score a long window positively if it is new in the ordered list of distinct
relators, and score its inverse negatively. The resulting signed subword
count has bounded defect. It controls the length of the boundary even for
arbitrarily long conjugators. Ordering by multiplicity lets us use estimates
for initial segments of the list.

To count exceptions, record one match per block of window starts whenever
possible. Each such match supplies a whole block of letters. The remaining
letters use ternary digits after the first letter of each word. The number
of blocks per word is bounded in terms of the density gap alone.
-/

open OMA.S_mo_55737 FreeGroup Filter
noncomputable section
namespace Astra

/- Lift the product to a larger free group. The two copies of a conjugator share labels. -/
abbrev A := Fin 2 × ℕ
abbrev G := FreeGroup A
abbrev W := List (A × Bool)
abbrev U := List (Fin 2 × Bool)
def rename (f : A → A) (w : W) : W := w.map fun x => (f x.1, x.2)
def project (w : W) : U := w.map fun x => (x.1.1, x.2)
def cnt (a : A) (w : W) := w.countP fun x => x.1 == a

@[simp] lemma project_app (u v : W) : project (u ++ v) = project u ++ project v :=
  List.map_append
@[simp] lemma project_cons (a : A) (b : Bool) (w : W) :
    project ((a,b) :: w) = (a.1,b) :: project w := rfl
@[simp] lemma project_len (w : W) : (project w).length = w.length := List.length_map _
@[simp] lemma cnt_app (a : A) (u v : W) : cnt a (u ++ v) = cnt a u + cnt a v :=
  List.countP_append
@[simp] lemma cnt_cons (a x : A) (b : Bool) (w : W) :
    cnt a ((x,b) :: w) = cnt a w + if x = a then 1 else 0 := by
  simp [cnt,List.countP_cons]
@[simp] lemma cnt_nil (a : A) : cnt a [] = 0 := rfl
@[simp] lemma project_inv (w : W) : project (invRev w) = invRev (project w) := by
  simp [project, invRev, List.map_reverse, Function.comp_def]
@[simp] lemma cnt_inv (a : A) (w : W) : cnt a (invRev w) = cnt a w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [invRev_cons, cnt_app, ih]
    rcases x with ⟨x,b⟩
    change cnt a w + cnt a [(x,!b)] = _
    simp

inductive Comb : List W → G → Prop where
| nil : Comb [] 1
| cons {t z} (u : W) (g : G) : Comb t z → Comb (u :: t) (g * mk u * g⁻¹ * z)

lemma Comb.change {s : List W} {z : G} (h : Comb s z) (f : A → A) :
    Comb (s.map (rename f)) (FreeGroup.map f z) := by
  induction h with
  | nil => rw [_root_.map_one]; exact .nil
  | cons u g _ ih =>
    simp only [List.map_cons, _root_.map_mul, _root_.map_inv, FreeGroup.map.mk]
    exact .cons _ _ ih

def Fct (T : Finset F) (l : List F) :=
  ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹

def Face (T : Finset F) (w : W) :=
  ∃ r ∈ T, project w = r.toWord ∨ project w = invRev r.toWord

structure Cert (T : Finset F) (k : ℕ) (s : List W) (w : W) : Prop where
  comb : Comb s (mk w)
  size : s.length = k
  faces : ∀ u ∈ s, Face T u
  bound : ∀ a, cnt a (w ++ s.flatten) ≤ 2

lemma tag (u : U) (n : ℕ) : ∃ w : W, project w = u ∧
    ∀ a : A, cnt a w ≤ 1 ∧ (cnt a w ≠ 0 → n ≤ a.2 ∧ a.2 < n + u.length) := by
  induction u generalizing n with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x u ih =>
    obtain ⟨w, hw, h⟩ := ih (n+1)
    refine ⟨((x.1,n),x.2) :: w, by rw [project_cons, hw], fun a => ?_⟩
    specialize h a
    rw [cnt_cons, List.length_cons]
    split
    · next he => subst a; simp only at h; omega
    · omega

lemma initial (T : Finset F) (l : List F) (hf : Fct T l) (n : ℕ) :
    ∃ s w, Cert T l.length s w ∧ mk (project w) = l.prod ∧
      ∀ a : A, a.2 < n → cnt a (w ++ s.flatten) = 0 := by
  induction l generalizing n with
  | nil =>
    exact ⟨[],[], ⟨.nil,rfl,by simp,by simp⟩, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨r,hr,g,hg⟩ := hf x (by simp)
    obtain ⟨y,hy,he⟩ : ∃ y : F, (y = r ∨ y = r⁻¹) ∧ x = g * y * g⁻¹ := by
      rcases hg with h|h
      · exact ⟨r,.inl rfl,h⟩
      · exact ⟨r⁻¹,.inr rfl,h⟩
    obtain ⟨p,hp,bp⟩ := tag g.toWord n
    obtain ⟨q,hq,bq⟩ := tag y.toWord (n + g.toWord.length)
    obtain ⟨s,w,c,hw,bw⟩ := ih (fun z hz => hf z (by simp [hz])) (n + g.toWord.length + y.toWord.length)
    refine ⟨q :: s, p ++ q ++ invRev p ++ w, ⟨?_, by simp [c.size], ?_, ?_⟩, ?_, ?_⟩
    · rw [← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk]
      exact .cons _ _ c.comb
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · refine ⟨r,hr,?_⟩
        rw [hq]
        rcases hy with rfl|rfl
        · exact .inl rfl
        · exact .inr (toWord_inv _)
      · exact c.faces _ h
    · intro a
      have b := c.bound a
      specialize bw a
      specialize bp a
      specialize bq a
      simp only [List.flatten_cons,cnt_app,cnt_inv] at b bw ⊢
      omega
    · simp only [project_app, project_inv, hp,hq, ← mul_mk, ← inv_mk, mk_toWord, hw, List.prod_cons, he]
    · intro a ha
      specialize bw a
      specialize bp a
      specialize bq a
      simp only [List.flatten_cons,cnt_app,cnt_inv] at bw ⊢
      omega

def join (x y a : A) := if a = y then x else a

lemma cnt_join (x y a : A) (w : W) :
    cnt a (rename (join x y) w) ≤ cnt a w + (if a = x then cnt y w else 0) := by
  induction w with
  | nil => simp [rename]
  | cons p w ih =>
    rcases p with ⟨z,b⟩
    change cnt a ((join x y z,b) :: rename (join x y) w) ≤ _
    simp only [cnt_cons, join] at *
    split_ifs at * <;> first | omega | grind

lemma pr_join {x y : A} (h : x.1 = y.1) (w : W) :
    project (rename (join x y) w) = project w := by
  simp only [project,rename,List.map_map,List.map_inj_left,Function.comp_apply,join]
  intro z _
  split
  · next e => rw [h, e]
  · rfl

lemma fold_step {T k s w u} (c : Cert T k s w) (h : Red.Step (project w) u) :
    ∃ s' w', Cert T k s' w' ∧ project w' = u := by
  generalize he : project w = v at h
  cases h with
  | @not l r a b =>
    obtain ⟨p,t,rfl,hp,ht⟩ := List.map_eq_append_iff.mp he
    cases t with
    | nil => contradiction
    | cons z t =>
      cases t with
      | nil => simp at ht
      | cons z' t =>
        rcases z with ⟨x,d⟩
        rcases z' with ⟨y,e⟩
        change (x.1,d) :: (y.1,e) :: project t = _ at ht
        simp only [List.cons.injEq, Prod.mk.injEq] at ht
        obtain ⟨⟨hx,rfl⟩,⟨hy,rfl⟩,ht⟩ := ht
        let f := join x y
        have pr : ∀ w, project (rename f w) = project w := pr_join (hx.trans hy.symm)
        refine ⟨s.map (rename f), rename f (p ++ t), ⟨?_, by simp [c.size], ?_, ?_⟩, ?_⟩
        · have hc := c.comb.change f
          rw [FreeGroup.map.mk] at hc
          have hxy : f y = f x := by simp [f,join]
          simp only [List.map_append, List.map_cons, hxy, ← mul_mk] at hc
          have ee : mk ((f x,d) :: (f x,!d) :: rename f t) = mk (rename f t) := by
            exact Quot.sound (Red.Step.not (L₁ := []) (L₂ := rename f t) (x := f x) (b := d))
          change Comb _ (mk (rename f p) * mk ((f x,d) :: (f x,!d) :: rename f t)) at hc
          rw [ee,mul_mk] at hc
          simpa only [rename,List.map_append] using hc
        · intro v hv
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
          unfold Face
          rw [pr]
          exact c.faces z hz
        · intro a'
          have hh : rename f (p ++ t) ++ (s.map (rename f)).flatten =
              rename f ((p ++ t) ++ s.flatten) := by
            simp [rename,List.map_flatten]
            rfl
          rw [hh]
          refine (cnt_join x y a' _).trans ?_
          have b₁ := c.bound a'
          have b₂ := c.bound y
          simp only [cnt_app,cnt_cons] at b₁ b₂ ⊢
          split
          · next ha => subst a'; simp only [↓reduceIte] at b₁ b₂; omega
          · omega
        · change project p = l at hp
          rw [pr,project_app,hp,ht]

lemma folded {T k s w} (c : Cert T k s w) :
    ∃ s' w', Cert T k s' w' ∧ project w' = reduce (project w) := by
  suffices ∀ t, Red (project w) t → ∃ s' w', Cert T k s' w' ∧ project w' = t from
    this _ reduce.red
  intro t h
  induction h with
  | refl => exact ⟨s,w,c,rfl⟩
  | tail _ h ih =>
    obtain ⟨s',w',c',rfl⟩ := ih
    exact fold_step c' h

/- A substitution at a single label removes an aligned inverse pair of faces. -/
lemma eval_away (a : A) (g : F) (w : W) (hw : cnt a w = 0) :
    lift (fun i => if i = a then g else of i.1) (mk w) = mk (project w) := by
  change _ = FreeGroup.map Prod.fst (mk w)
  rw [map_eq_lift, lift_mk, lift_mk]
  congr 1
  apply List.map_inj_left.mpr
  intro z hz
  have h : z.1 ≠ a := by
    intro e
    obtain ⟨p,t,he⟩ := List.append_of_mem hz
    rcases z with ⟨i,b⟩
    rw [he,cnt_app,cnt_cons,show i = a from e] at hw
    simp at hw
  simp [h]

def Clean (a : A) (p q : U) (b : Bool) (u : W) :=
  ∃ t v, u = t ++ (a,b) :: v ∧ project t = p ∧ project v = q

lemma kill {a : A} {p q : U} {b : Bool} :
    ∃ φ : G →* F, (∀ w, cnt a w = 0 → φ (mk w) = mk (project w)) ∧
      ∀ u, Clean a p q b u → cnt a u ≤ 1 → φ (mk u) = 1 := by
  let g := (mk p)⁻¹ * (mk q)⁻¹
  refine ⟨lift (fun i => if i = a then (if b then g else g⁻¹) else of i.1),
    eval_away _ _, ?_⟩
  rintro _ ⟨t,v,rfl,rfl,rfl⟩ hc
  simp [cnt_app,cnt_cons] at hc
  have ht : cnt a t = 0 := by omega
  have hv : cnt a v = 0 := by omega
  rw [← mul_mk,show (a,b) :: v = [(a,b)] ++ v from rfl,← mul_mk,
    _root_.map_mul,_root_.map_mul,eval_away _ _ _ ht,eval_away _ _ _ hv,lift_mk]
  cases b <;> simp [g, -mul_mk, -inv_mk]

lemma realize {T : Finset F} {s z} (c : Comb s z) (φ : G →* F)
    (faces : ∀ u ∈ s, Face T u) (a : A)
    (h : ∀ u ∈ s, if cnt a u = 0 then φ (mk u) = mk (project u) else φ (mk u) = 1) :
    ∃ l, Fct T l ∧ l.prod = φ z ∧ l.length + (s.filter fun u => cnt a u ≠ 0).length = s.length := by
  induction c with
  | nil => exact ⟨[], by simp [Fct], by simp, rfl⟩
  | @cons t z u g _ ih =>
    obtain ⟨l,hl,he,hn⟩ := ih (fun v hv => faces v (by simp [hv])) (fun v hv => h v (by simp [hv]))
    have hu := h u (by simp)
    simp only [_root_.map_mul, _root_.map_inv]
    split at hu
    · next hz =>
      refine ⟨φ g * mk (project u) * (φ g)⁻¹ :: l, ?_, by rw [List.prod_cons,hu,he], by simp [hz] at hn ⊢; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · obtain ⟨r,hr,hp|hp⟩ := faces u (by simp)
        · exact ⟨r,hr,φ g,.inl (by rw [hp,mk_toWord])⟩
        · exact ⟨r,hr,φ g,.inr (by rw [hp,← inv_mk,mk_toWord])⟩
      · exact hl _ hx
    · next hz => exact ⟨l,hl,by simp [hu,he],by simp [hz] at hn ⊢; omega⟩

lemma noMirror {α : Type} (u : List (α × Bool)) (hr : IsReduced u) (he : invRev u = u) :
    u = [] := by
  induction u using List.bidirectionalRec with
  | nil => rfl
  | singleton x =>
    rcases x with ⟨a,b⟩
    cases b <;> simp [invRev] at he
  | cons_append x u y ih =>
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    rw [invRev_cons, invRev_append] at he
    change (c,!d) :: (invRev u ++ [(a,!b)]) = _ at he
    simp only [List.cons.injEq, Prod.mk.injEq] at he
    obtain ⟨h,he⟩ := he
    have hm : invRev u = u := List.append_inj_left he (by simp)
    have hu' : IsReduced (u ++ [(c,d)]) := hr.drop 1
    have hu : u = [] := ih (List.isChain_append.mp hu').1 hm
    subst u
    obtain ⟨rfl,rfl⟩ := h
    cases d <;> simp [isReduced_cons_cons] at hr

lemma cnt_mem {u : W} {s : List W} (a : A) (h : u ∈ s) : cnt a u ≤ cnt a s.flatten := by
  obtain ⟨p,q,e⟩ := List.append_of_mem h
  rw [e,List.flatten_append,List.flatten_cons,cnt_app,cnt_app]
  omega

lemma cnt_erase {u : W} {s : List W} (a : A) (h : u ∈ s) :
    cnt a u + cnt a (s.erase u).flatten = cnt a s.flatten := by
  induction s with
  | nil => simp at h
  | cons v t ih =>
    by_cases hv : v = u
    · subst v; simp
    · have h' := ih ((List.mem_cons.mp h).resolve_left (Ne.symm hv))
      rw [List.erase_cons_tail (by simp [hv]), List.flatten_cons,List.flatten_cons,cnt_app,cnt_app]
      omega

structure Minimal (T : Finset F) (s : List W) (w : W) : Prop where
  cert : Cert T s.length s w
  least : ∀ l, Fct T l → l.prod = mk (project w) → s.length ≤ l.length

lemma incompatible {T s w} (m : Minimal T s w) {a p q b u v}
    (hu : u ∈ s) (hv : invRev v ∈ s)
    (cu : Clean a p q b u) (cv : Clean a p q b v)
    (hr : IsReduced (project u)) : False := by
  have aux : ∀ t, Clean a p q b t →
      0 < cnt a t ∧ project t = p ++ (a.1,b) :: q := by
    rintro _ ⟨r,z,rfl,rfl,rfl⟩
    simp
  obtain ⟨hup,heu⟩ := aux u cu
  obtain ⟨hvp,hev⟩ := aux v cv
  have hne : u ≠ invRev v := by
    intro he
    have hi : invRev (project u) = project u := by
      conv => rhs; rw [he,project_inv,hev,← heu]
    have hn := noMirror _ hr hi
    simp [heu] at hn
  have hvm : invRev v ∈ s.erase u := (List.mem_erase_of_ne hne.symm).mpr hv
  have e₁ := cnt_erase a hu
  have e₂ := cnt_erase a hvm
  rw [cnt_inv] at e₂
  have bd := m.cert.bound a
  rw [cnt_app] at bd
  obtain ⟨φ,hφ,hk⟩ := kill (a := a) (p := p) (q := q) (b := b)
  have h : ∀ t ∈ s, if cnt a t = 0 then φ (mk t) = mk (project t) else φ (mk t) = 1 := by
    intro t ht
    split
    · exact hφ _ ‹_›
    · next hn =>
      by_cases htu : t = u
      · subst t; exact hk _ cu (by omega)
      by_cases htv : t = invRev v
      · subst t; rw [← inv_mk,_root_.map_inv,hk _ cv (by omega),inv_one]
      have hmt := (List.mem_erase_of_ne htu).mpr ht
      have hct := cnt_mem a ((List.mem_erase_of_ne htv).mpr hmt)
      omega
  obtain ⟨l,hl,he,hn⟩ := realize m.cert.comb φ m.cert.faces a h
  have hle := m.least l hl (he.trans (hφ w (by omega)))
  have hm : u ∈ s.filter (fun t => cnt a t ≠ 0) := List.mem_filter.mpr ⟨hu,by simp [hup.ne']⟩
  have hp := List.length_pos_of_mem hm
  omega

open Finset

/- Signed counts of windows of length d + 1 have defect at most 3d. -/
def cut {α : Type} (w : List α) (i d : ℕ) := (w.drop i).take d

lemma cut_eq {α : Type} (p u v : List α) : cut (p ++ u ++ v) p.length u.length = u := by
  simp [cut]

lemma cut_inv {α : Type} (w : List (α × Bool)) (i d : ℕ) (h : i + d ≤ w.length) :
    cut (invRev w) (w.length - (i + d)) d = invRev (cut w i d) := by
  simp only [cut,invRev,List.map_drop,List.map_take,List.length_map,List.drop_reverse,
    List.take_reverse,List.length_take]
  rw [show w.length - (w.length - (i+d)) = i+d by omega, min_eq_left h,
    show i + d - d = i by omega,List.drop_take, Nat.add_sub_cancel_left]

structure Score (d : ℕ) where
  f : W → ℝ
  lo : ∀ u, -1 ≤ f u
  rev : ∀ u, f (invRev u) = - f u

namespace Score
variable {d : ℕ} (q : Score d)

def val (u : W) := ∑ i ∈ range (u.length - d), q.f (cut u i (d+1))

lemma neg (w : W) : q.val (invRev w) = - q.val w := by
  unfold val
  rw [invRev_length, ← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show w.length - d - 1 - i = w.length - (i + (d+1)) by omega, cut_inv _ _ _ (by omega),q.rev]

lemma lower (w : W) : -(w.length : ℝ) ≤ q.val w := by
  unfold val
  refine le_trans ?_ (sum_le_sum (s := range (w.length - d)) fun i _ => q.lo _)
  simp

lemma app (u v : W) : q.val u + q.val v - d ≤ q.val (u ++ v) := by
  let j := (u ++ v).length - d - (u.length - d) - (v.length - d)
  have hj : j ≤ d := by unfold j; rw [List.length_append]; omega
  let f := fun i => q.f (cut (u ++ v) i (d+1))
  have hu : ∑ i ∈ range (u.length - d), f i = q.val u := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    unfold f cut
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]
  have hv : ∑ i ∈ range (v.length - d), f (u.length - d + j + i) = q.val v := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have e : u.length - d + j = u.length := by unfold j; rw [List.length_append]; omega
    simp [f,cut,e,← List.drop_drop]
  have hm : -(d : ℝ) ≤ ∑ i ∈ range j, f (u.length - d + i) := by
    refine le_trans ?_ (sum_le_sum fun i _ => q.lo _)
    simpa using (show (j : ℝ) ≤ d by exact_mod_cast hj)
  change _ ≤ ∑ i ∈ range ((u ++ v).length - d), f i
  rw [show (u ++ v).length - d = u.length - d + j + (v.length - d) by
    unfold j; rw [List.length_append]; omega, sum_range_add,sum_range_add, hu,hv]
  linarith

lemma upper (u v : W) : q.val (u ++ v) ≤ q.val u + q.val v + d := by
  have h := q.app (invRev v) (invRev u)
  rw [← invRev_append,q.neg,q.neg,q.neg] at h
  linarith

lemma trim (u v : W) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ x t y, u = x ++ t ∧ v = invRev t ++ y ∧ IsReduced (x ++ y) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[],[],v,rfl,rfl,hv⟩
  | append_singleton u a ih =>
    by_cases h : IsReduced ((u ++ [a]) ++ v)
    · exact ⟨_,[],v,(List.append_nil _).symm,rfl,h⟩
    cases v with
    | nil => simp [hu] at h
    | cons b v =>
      have hb : ¬ (a.1 = b.1 → a.2 = b.2) := by
        intro he
        apply h
        exact List.IsChain.append hu hv (by simpa using he)
      push Not at hb
      obtain ⟨x,t,y,hx,hy,hr⟩ := ih v (List.isChain_append.mp hu).1 (hv.drop 1)
      have e : invRev [a] = [b] := by
        rcases a with ⟨a,i⟩
        rcases b with ⟨b,j⟩
        cases i <;> cases j <;> simp_all only [ne_eq,not_true_eq_false, and_false,
          invRev, List.reverse_singleton,List.map_singleton, Bool.not_false,Bool.not_true]
      exact ⟨x,t ++ [a],y,by simp [hx],by simp [invRev_append,e,hy],hr⟩

lemma mul (x y : G) : q.val x.toWord + q.val y.toWord - 3*d ≤ q.val (x*y).toWord := by
  obtain ⟨a,t,b,hx,hy,hr⟩ := trim x.toWord y.toWord isReduced_toWord isReduced_toWord
  have e : x * y = FreeGroup.mk (a ++ b) := by
    calc
      x * y = FreeGroup.mk x.toWord * FreeGroup.mk y.toWord := by rw [mk_toWord,mk_toWord]
      _ = _ := by rw [hx,hy,← mul_mk,← mul_mk,← inv_mk,← mul_mk]; group
  rw [e,toWord_mk,hr.reduce_eq,hx,hy]
  have h := q.upper (invRev t) b
  rw [q.neg] at h
  linarith [q.upper a t,q.app a b]

lemma total {s z} (h : Comb s z) (hr : ∀ u ∈ s, IsReduced u) :
    (s.map q.val).sum ≤ q.val z.toWord + 9 * d * s.length := by
  induction h with
  | nil => simp [val,toWord_one]
  | @cons t z u g _ ih =>
    specialize ih (fun v hv => hr v (by simp [hv]))
    have h₁ := q.mul g (FreeGroup.mk u)
    rw [toWord_mk,(hr u (by simp)).reduce_eq] at h₁
    have h₂ := q.mul (g * FreeGroup.mk u) g⁻¹
    rw [toWord_inv,q.neg] at h₂
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [q.mul (g * FreeGroup.mk u * g⁻¹) z]

end Score

open Classical

/- Mark new occurrences in the orientation of each face. The two signs cannot conflict. -/
section
variable {m : ℕ}

def flipW {α : Type} (e : Bool) (u : List (α × Bool)) := if e then invRev u else u

lemma flip_len {α : Type} (e : Bool) (u : List (α × Bool)) :
    (flipW e u).length = u.length := by cases e <;> simp [flipW, invRev_length]

def Mat (r : Fin m → F) (d : ℕ) (i : Fin m) (t : ℕ) (j : Fin m) (a : ℕ) (e : Bool) :=
  (j < i ∨ j = i ∧ a < t) ∧
  cut (r i).toWord t d = flipW e (cut (r j).toWord a d)

def Novel (r : Fin m → F) (d : ℕ) (i : Fin m) (t : ℕ) :=
  ¬ ∃ j a e, Mat r d i t j a e

def fresh (r : Fin m → F) (d L : ℕ) (i : Fin m) :=
  ((range (L-d)).filter (Novel r (d+1) i)).card

def Fav (s : List W) (r : Fin m → F) (d : ℕ) (v : W) :=
  ∃ u ∈ s, ∃ i : Fin m, ∃ e : Bool, ∃ t : ℕ,
    project (flipW e u) = (r i).toWord ∧ t + (d+1) ≤ u.length ∧ Novel r (d+1) i t ∧
    v = flipW e (cut (flipW e u) t (d+1))

lemma cut_project (w : W) (t d : ℕ) :
    project (cut w t d) = cut (project w) t d := by simp [cut,project,List.map_drop,List.map_take]

lemma cut_clean (u : W) (t d : ℕ) (h : t + (d+1) ≤ u.length) :
    ∃ a b v, cut u t (d+1) = (a,b) :: v ∧
      Clean a ((project u).take t) ((project u).drop (t+1)) b u := by
  have hl : 0 < (u.drop t).length := by rw [List.length_drop]; omega
  generalize he : u.drop t = z at hl
  cases z with
  | nil => simp at hl
  | cons x z =>
    refine ⟨x.1,x.2,z.take d,by simp [cut,he], u.take t,z,?_,?_,?_⟩
    · rw [← he,List.take_append_drop]
    · simp [project,List.map_take]
    · rw [← List.drop_drop]
      simp [project,← List.map_drop,he]

lemma same_cut_false {T s w} (h : Minimal T s w) {u v : W} (hu : u ∈ s)
    (hv : v ∈ s) {t d : ℕ} (hl : t + (d+1) ≤ u.length) (hk : t + (d+1) ≤ v.length)
    (he : project u = project (invRev v)) (hr : IsReduced (project u))
    (hc : cut u t (d+1) = cut (invRev v) t (d+1)) : False := by
  obtain ⟨a,b,x,hx,cu⟩ := cut_clean u t d hl
  obtain ⟨a',b',y,hy,cv⟩ := cut_clean (invRev v) t d (by rwa [invRev_length])
  rw [hx,hy] at hc
  simp only [List.cons.injEq,Prod.mk.injEq] at hc
  obtain ⟨⟨rfl,rfl⟩,_⟩ := hc
  rw [← he] at cv
  exact incompatible h hu (v := invRev v) (by rwa [invRev_invRev]) cu cv hr

lemma full_cut {α : Type} (w : List α) (t d : ℕ) (h : t+d ≤ w.length) :
    (cut w t d).length = d := by simp [cut]; omega

lemma exclusive {T s w} (h : Minimal T s w) (r : Fin m → F) (d : ℕ) (v : W)
    (hv : Fav s r d v) (hi : Fav s r d (invRev v)) : False := by
  obtain ⟨x,hx,i,e,t,px,lx,nx,rfl⟩ := hv
  obtain ⟨y,hy,j,f,a,py,ly,ny,he⟩ := hi
  generalize huv : cut (flipW e x) t (d+1) = u at he
  generalize hzv : cut (flipW f y) a (d+1) = z at he
  have pu := congrArg project huv.symm
  have pz := congrArg project hzv.symm
  rw [cut_project,px] at pu
  rw [cut_project,py] at pz
  have pe : u = flipW (e == f) z := by
    cases e <;> cases f <;> simp [flipW,invRev_invRev] at he ⊢
    all_goals first | exact he | exact invRev_injective he | rw [← he,invRev_invRev]
  have pp : cut (r i).toWord t (d+1) = flipW (e == f) (cut (r j).toWord a (d+1)) := by
    rw [← pu,← pz,pe]
    cases (e == f) <;> simp [flipW]
  have pp' : cut (r j).toWord a (d+1) = flipW (e == f) (cut (r i).toWord t (d+1)) := by
    rw [pp]; cases (e == f) <;> simp [flipW,invRev_invRev]
  have n₁ : ¬ (j < i ∨ j = i ∧ a < t) := fun hh => nx ⟨j,a,_,hh,pp⟩
  have n₂ : ¬ (i < j ∨ i = j ∧ t < a) := fun hh => ny ⟨i,t,_,hh,pp'⟩
  have ij : i = j := by omega
  have ta : t = a := by omega
  subst j a
  by_cases ee : e = f
  · subst f
    have mm : invRev (project z) = project z := by simp [pz,flipW] at pp ⊢; exact pp.symm
    have hr : IsReduced (project z) := by rw [pz]; exact (isReduced_toWord.drop _).take _
    have ze := noMirror _ hr mm
    have lz := full_cut (flipW e y) t (d+1) (by rwa [flip_len])
    rw [hzv,← project_len,ze] at lz
    simp at lz
  · cases e <;> cases f <;> simp [flipW,-project_inv] at ee px py huv hzv pe
    · exact same_cut_false h hx hy lx ly (px.trans py.symm)
        (by rw [px]; exact isReduced_toWord) (by rw [huv,hzv,pe])
    · exact same_cut_false h hy hx ly lx (py.trans px.symm)
        (by rw [py]; exact isReduced_toWord) (by rw [huv,hzv,pe])


def mark (s : List W) (r : Fin m → F) (d : ℕ) : Score d where
  f v := (if Fav s r d v then (1 : ℝ) else 0) - (if Fav s r d (invRev v) then 1 else 0)
  lo v := by split_ifs <;> norm_num
  rev v := by rw [invRev_invRev]; ring

lemma marked {T s w} (h : Minimal T s w) (r : Fin m → F) (d : ℕ) (u : W)
    (hu : u ∈ s) (i : Fin m) (e : Bool) (px : project (flipW e u) = (r i).toWord) :
    2 * (fresh r d u.length i : ℝ) - u.length ≤ (mark s r d).val u := by
  let q := mark s r d
  let f := fun t => q.f (flipW e (cut (flipW e u) t (d+1)))
  have hf : ∑ t ∈ range (u.length - d), f t = q.val u := by
    cases e
    · rfl
    · change ∑ t ∈ range (u.length - d), q.f (invRev (cut (invRev u) t (d+1))) = _
      simp only [q.rev,sum_neg_distrib]
      have he := q.neg u
      unfold Score.val at he
      rw [invRev_length] at he
      rw [he,neg_neg]
      rfl
  rw [← show ∑ t ∈ range (u.length - d), f t = (mark s r d).val u from hf]
  refine le_trans (b := ∑ t ∈ range (u.length-d), ((if Novel r (d+1) i t then (2 : ℝ) else 0) - 1)) ?_ ?_
  · rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    unfold fresh
    have hn : ((u.length-d : ℕ) : ℝ) ≤ u.length := by exact_mod_cast Nat.sub_le _ _
    linarith
  · refine sum_le_sum fun t ht => ?_
    split
    · next hn =>
      have hv : Fav s r d (flipW e (cut (flipW e u) t (d+1))) :=
        ⟨u,hu,i,e,t,px,by have := mem_range.mp ht; omega,hn,rfl⟩
      have hi := exclusive h r d _ hv
      simp [f,q,mark,hv,if_neg hi]
      norm_num
    · rw [zero_sub]; exact q.lo _

end

/- Use all initial segments, subtracting the smallest multiplicity at each step. -/
def Good (R : Finset F) (K L d : ℕ) (B : ℝ) :=
  ∀ (m : ℕ), m ≤ K → ∀ r : Fin m → F, Function.Injective r → (∀ i, r i ∈ R) →
    B * m ≤ ∑ i, (fresh r d L i : ℝ)

lemma prefix_fresh {m : ℕ} (r : Fin (m+1) → F) (d L : ℕ) (i : Fin m) :
    fresh (r ∘ Fin.castSucc) d L i = fresh r d L i.castSucc := by
  unfold fresh
  congr 1
  apply filter_congr
  intro t _
  unfold Novel
  apply not_congr
  constructor
  · rintro ⟨j,a,e,h,he⟩
    exact ⟨j.castSucc,a,e,by simpa using h,he⟩
  · rintro ⟨j,a,e,h,he⟩
    let k : Fin m := ⟨j.val,by have : i.castSucc.val = i.val := rfl; omega⟩
    exact ⟨k,a,e,by have : i.castSucc.val = i.val := rfl; have : k.val = j.val := rfl; omega,he⟩

lemma weighted {R K L d B} (g : Good R K L d B) {m : ℕ} (hm : m ≤ K)
    (r : Fin m → F) (hr : Function.Injective r) (hs : ∀ i, r i ∈ R)
    (c : Fin m → ℝ) (hc : Antitone c) (hp : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i, c i * ((fresh r d L i : ℝ) - B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let b := c (Fin.last m)
    have h := ih (by omega) (r ∘ Fin.castSucc) (hr.comp (Fin.castSucc_injective _))
      (fun i => hs _) (fun i => c i.castSucc - b)
      (fun i j hij => sub_le_sub (hc (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl)
      (fun i => sub_nonneg.mpr (hc (Fin.castSucc_lt_last i).le))
    simp only [prefix_fresh,sub_mul,sum_sub_distrib,← Finset.mul_sum] at h
    have hg : 0 ≤ ∑ i, ((fresh r d L i : ℝ) - B) := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
      exact sub_nonneg.mpr (g m.succ hm r hr hs)
    rw [Fin.sum_univ_castSucc] at hg ⊢
    rw [sum_sub_distrib] at hg
    have hh := mul_nonneg (hp (Fin.last m)) hg
    unfold b at h
    linarith

lemma sorted (x : List F) :
    ∃ e : Fin x.toFinset.card ≃ ↥x.toFinset,
    Antitone (fun i => x.count (e i).val) := by
  let f := fun i : ↥x.toFinset => toLex (OrderDual.toDual (x.count i.val),x.toFinset.equivFin i)
  let _ : LinearOrder ↥x.toFinset := LinearOrder.lift' f (by
    intro i j h
    exact x.toFinset.equivFin.injective (congrArg (fun z => (ofLex z).2) h))
  let e := (univ : Finset ↥x.toFinset).orderIsoOfFin (by simp : _ = x.toFinset.card)
  refine ⟨e.toEquiv.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _)), ?_⟩
  intro i j h
  exact Prod.Lex.monotone_fst (f (e i).val) (f (e j).val) (e.monotone h)

lemma avg {R K L d B} (g : Good R K L d B) (x : List F) (hx : x.length ≤ K)
    (hs : ∀ z ∈ x, z ∈ R) :
    ∃ (m : ℕ) (r : Fin m → F) (f : F → ℝ),
    B * x.length ≤ (x.map f).sum ∧
    ∀ z ∈ x, ∃ i, r i = z ∧ f z = fresh r d L i := by
  obtain ⟨e,he⟩ := sorted x
  let r := fun i => (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  let f := Function.extend r (fun i => (fresh r d L i : ℝ)) (fun _ => (0 : ℝ))
  have hf : ∀ i, f (r i) = fresh r d L i := fun i => hr.extend_apply _ _ _
  refine ⟨_,r,f,?_,?_⟩
  · have hw := weighted g (x.toFinset_card_le.trans hx) r hr
      (fun i => hs _ (List.mem_toFinset.mp (e i).property)) (fun i => (x.count (r i) : ℝ))
      (fun i j hij => Nat.cast_le.mpr (he hij)) (fun _ => Nat.cast_nonneg _)
    simp only [← hf,mul_sub,sum_sub_distrib,← Finset.sum_mul] at hw
    rw [sum_list_map_count,← x.sum_toFinset_count_eq_length,Nat.cast_sum,mul_comm]
    simp only [nsmul_eq_mul]
    rw [sum_subtype _ (p := fun z => z ∈ x.toFinset) (fun _ => Iff.rfl),
      sum_subtype x.toFinset (p := fun z => z ∈ x.toFinset) (fun _ => Iff.rfl),
      ← Equiv.sum_comp e,← Equiv.sum_comp e (fun z => (x.count z.val : ℝ) * f z.val)]
    exact sub_nonneg.mp hw
  · intro z hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,List.mem_toFinset.mpr hz⟩
    have hh : r i = z := congrArg Subtype.val hi
    exact ⟨i,hh,by rw [← hh,hf]⟩

lemma red_project {w : W} (h : IsReduced (project w)) : IsReduced w := by
  unfold FreeGroup.IsReduced project at h
  rw [List.isChain_map] at h
  exact h.imp (fun _ _ he e => he (congrArg (fun z : A => z.1) e))

lemma red_face {T u} (h : Face T u) : IsReduced u := by
  apply red_project
  obtain ⟨r,_,e|e⟩ := h
  · rw [e]; exact isReduced_toWord
  · rw [e,← toWord_inv]; exact isReduced_toWord

lemma map_score (s : List W) (f : W → ℝ) (L : ℕ) :
    (s.map (fun u => 2 * f u - L)).sum = 2 * (s.map f).sum - L * (s.length : ℝ) := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

lemma iso {R K L d B} (g : Good R K L d B) (T : Finset F) (hs : T ⊆ R)
    (hl : ∀ z ∈ R, z.toWord.length = L)
    (l : List F) (hk : l.length ≤ K) (hf : Fct T l)
    (hm : ∀ l', Fct T l' → l'.prod = l.prod → l.length ≤ l'.length) :
    (2 * B - L - 9 * d) * l.length ≤ (FreeGroup.norm l.prod : ℝ) := by
  obtain ⟨s₀,w₀,c₀,h₀,_⟩ := initial T l hf 0
  obtain ⟨s,w,c,hw⟩ := folded c₀
  rw [← toWord_mk,h₀] at hw
  have hmin : Minimal T s w := ⟨by rw [c.size]; exact c, by
    rw [hw,mk_toWord,c.size]; exact hm⟩
  have hp : ∀ u ∈ s, ∃ z ∈ T, ∃ e : Bool, project (flipW e u) = z.toWord := by
    intro u hu
    obtain ⟨z,hz,h|h⟩ := c.faces _ hu
    · exact ⟨z,hz,false,h⟩
    · exact ⟨z,hz,true,by simp [flipW,h,invRev_invRev]⟩
  choose! a ha he using hp
  obtain ⟨m,r,f,hf',hr⟩ := avg g (s.map a) (by rw [List.length_map,c.size]; exact hk) (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact hs (ha _ hu))
  let q := mark s r d
  have hle : (s.map (fun u => 2 * f (a u) - L)).sum ≤ (s.map q.val).sum := by
    refine List.sum_le_sum fun u hu => ?_
    obtain ⟨i,hi,hi'⟩ := hr (a u) (List.mem_map_of_mem hu)
    obtain ⟨e,hp'⟩ := he _ hu
    have len := hl (a u) (hs (ha _ hu))
    rw [← hp',project_len,flip_len] at len
    rw [hi',← len]
    rw [← hi] at hp'
    exact marked hmin r d u hu i e hp'
  rw [map_score s (fun u => f (a u)) L] at hle
  have ht := q.total c.comb (fun u hu => red_face (c.faces _ hu))
  have hw' : IsReduced w := red_project (by rw [hw]; exact isReduced_toWord)
  rw [toWord_mk,hw'.reduce_eq,c.size] at ht
  have hv := q.lower (invRev w)
  rw [q.neg,invRev_length,← project_len,hw] at hv
  rw [List.map_map,List.length_map,c.size] at hf'
  rw [c.size] at hle
  unfold FreeGroup.norm
  change B * l.length ≤ (s.map (fun u => f (a u))).sum at hf'
  linarith

/- Partition window starts into cells of width b. One match covers all centers in its cell. -/
section
abbrev Letter := Fin 2 × Bool
def opp (x : Letter) : Letter := (x.1,!x.2)
def atL (w : U) (i : ℕ) := w[i]?.getD (0,true)
lemma atL_eq {w : U} {i : ℕ} (h : i < w.length) : atL w i = w[i] := by
  rw [atL,List.getElem?_eq_getElem h]; rfl

lemma cut_inside {w : U} {t d i b : ℕ} (h : i+b ≤ d) :
    cut (cut w t d) i b = cut w (t+i) b := by
  simp only [cut,List.drop_take,List.drop_drop,List.take_take,min_eq_left (show b ≤ d-i by omega)]

lemma disjoint_inv {w : U} {t a d : ℕ} (hr : IsReduced w) (ha : a < t)
    (ht : t+d ≤ w.length) (he : cut w t d = invRev (cut w a d)) : a+d ≤ t := by
  by_contra! hb
  let p := a+d-t
  have hp : 0 < p := by unfold p; omega
  have h : invRev (cut w t p) = cut w t p := by
    have hh := cut_inv (cut w a d) (t-a) p (by rw [full_cut _ _ _ (by omega)]; unfold p; omega)
    rw [full_cut _ _ _ (by omega),show d - (t-a+p) = 0 by unfold p; omega,← he,
      cut_inside (by unfold p; omega),cut_inside (by unfold p; omega), Nat.add_zero,
      show a + (t-a) = t by omega] at hh
    exact hh.symm
  have hn := noMirror _ ((hr.drop t).take p) h
  have hz := full_cut w t p (by unfold p; omega)
  rw [show cut w t p = [] from hn] at hz
  simp at hz
  omega

lemma read_cut {w : U} {t d k : ℕ} (h : t+d ≤ w.length) (hk : k < d) :
    atL (cut w t d) k = atL w (t+k) := by
  rw [atL_eq (by rwa [full_cut _ _ _ h]), atL_eq (by omega)]
  simp [cut]

lemma read_inv {w : U} {k : ℕ} (h : k < w.length) :
    atL (invRev w) k = opp (atL w (w.length-1-k)) := by
  rw [atL_eq (by rwa [invRev_length]),atL_eq (by omega)]
  simp [invRev,opp,List.getElem_reverse]

variable {m L D b : ℕ}

abbrev Entry (m L : ℕ) := Fin L × Fin m × Fin L × Bool
abbrev Script (m L D : ℕ) := Fin m → Fin D → Option (Entry m L)

def Fits (r : Fin m → F) (b : ℕ) (c : Script m L D) :=
  ∀ i j, ∀ v ∈ c i j, v.1.val / b = j.val ∧ v.1.val + (2*b+1) ≤ L ∧
    Mat r (2*b+1) i v.1 v.2.1 v.2.2.1 v.2.2.2

def Literal (b : ℕ) (c : Script m L D) (z : Fin m × Fin L) :=
  ¬ ∃ j : Fin D, (z.2.val - b) / b = j.val ∧ z.2.val ≥ b ∧ z.2.val + b < L ∧ c z.1 j ≠ none

def lits (b : ℕ) (c : Script m L D) := univ.filter (Literal b c)

lemma same_cell {x y b : ℕ} (hb : 0 < b) (h : x / b = y / b) : x < y+b := by
  have hx := Nat.lt_mul_div_succ x hb
  rw [h,mul_add,mul_one,mul_comm b (y/b)] at hx
  have := Nat.div_mul_le_self y b
  omega

lemma used {r : Fin m → F} (hl : ∀ i, (r i).toWord.length = L)
    {i j : Fin m} {t a b : ℕ} {e : Bool} (ht : t+(2*b+1) ≤ L)
    (h : Mat r (2*b+1) i t j a e) : a+(2*b+1) ≤ L := by
  have hh := congrArg List.length h.2
  rw [full_cut _ _ _ (by rw [hl]; exact ht),flip_len] at hh
  simp only [cut,List.length_take,List.length_drop,hl] at hh
  omega

lemma cover_script (r : Fin m → F) (hl : ∀ i, (r i).toWord.length = L)
    (hL : 0 < L) (hb : 0 < b) (hD : L ≤ D*b) :
    ∃ c : Script m L D, Fits r b c ∧
    (lits b c).card ≤ ∑ i, (2*b + fresh r (2*b) L i) := by
  let P := fun (i : Fin m) (j : Fin D) (v : Entry m L) =>
    v.1.val / b = j.val ∧ v.1.val + (2*b+1) ≤ L ∧
    Mat r (2*b+1) i v.1 v.2.1 v.2.2.1 v.2.2.2
  let c : Script m L D := fun i j => if h : ∃ v, P i j v then some h.choose else none
  refine ⟨c,?_,?_⟩
  · intro i j v hv
    change P i j v
    unfold c at hv
    split at hv
    · next h => simpa [← show h.choose = v from Option.some.inj hv] using h.choose_spec
    · contradiction
  let bad := fun i => (range (L-2*b)).filter fun t => ¬ Novel r (2*b+1) i t
  have hbad : ∀ i, (bad i).card ≤ (univ.filter (fun k : Fin L => ¬ Literal b c (i,k))).card := by
    intro i
    let f : ℕ → Fin L := fun t => if h : t+b < L then ⟨t+b,h⟩ else ⟨0,hL⟩
    refine card_le_card_of_injOn f ?_ ?_
    · intro t ht
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      have ht' := mem_range.mp ht
      have hv : (f t).val = t+b := by simp [f,show t+b < L by omega]
      obtain ⟨k,a,e,hm⟩ := not_not.mp hn
      have ha := used hl (by omega) hm
      let j : Fin D := ⟨t/b,(Nat.div_lt_iff_lt_mul hb).mpr (by omega)⟩
      have he : ∃ v, P i j v := ⟨(⟨t,by omega⟩,k,⟨a,by omega⟩,e),rfl,by simp; omega,hm⟩
      refine mem_filter.mpr ⟨mem_univ _, fun h => h ⟨j,?_,?_,?_,?_⟩⟩
      · simp [hv,j]
      · simp [hv]
      · simp only [hv]; omega
      · unfold c; rw [dif_pos he]; simp
    · intro t ht u hu he
      have h₁ := mem_range.mp (mem_filter.mp ht).1
      have h₂ := mem_range.mp (mem_filter.mp hu).1
      simpa [f,show t+b < L by omega,show u+b < L by omega] using he
  unfold lits
  rw [card_filter,← univ_product_univ,sum_product]
  refine sum_le_sum fun i _ => ?_
  rw [← card_filter]
  have h := hbad i
  have e := card_filter_add_card_filter_not (s := univ) (fun k : Fin L => Literal b c (i,k))
  have e' := card_filter_add_card_filter_not (s := range (L-2*b)) (Novel r (2*b+1) i)
  rw [card_univ,Fintype.card_fin] at e
  rw [card_range] at e'
  unfold fresh
  unfold bad at h
  omega

end

/- Recover the words in order. A backward copy within a word cannot overlap its source. -/
section
def tern (x : Letter) : {y : Letter // y ≠ opp x} ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by
    change Fintype.card {y : Letter // ¬ y = opp x} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    simp [Letter])

def encode (x y : Letter) :=
  if h : y ≠ opp x then tern x ⟨y,h⟩ else (0 : Fin 3)

def digit (u : U) (k : ℕ) := encode (atL u (k-1)) (atL u k)

lemma digit_ok {u : U} (h : IsReduced u) {k : ℕ} (hk : k+1 < u.length) :
    atL u (k+1) ≠ opp (atL u k) := by
  have hh := List.isChain_iff_getElem.mp h k hk
  rw [atL_eq hk,atL_eq (by omega)]
  intro he
  rw [he] at hh
  have he' : u[k].2 = !u[k].2 := hh rfl
  cases hb : u[k].2 <;> simp [hb] at he'

variable {m L D b : ℕ}
def DataOf (b : ℕ) (c : Script m L D) (r : Fin m → F) :
    (Fin m → Letter) × (↥(lits b c) → Fin 3) :=
  (fun i => atL (r i).toWord 0, fun z => digit (r z.val.1).toWord z.val.2)

lemma copied {r s : Fin m → F} (hr : ∀ i, (r i).toWord.length = L)
    (hs : ∀ i, (s i).toWord.length = L) {i j : Fin m} {t a k : ℕ} {e : Bool}
    (ht : t+(2*b+1) ≤ L) (hm : Mat r (2*b+1) i t j a e)
    (hn : Mat s (2*b+1) i t j a e) (hk : t ≤ k) (hk' : k < t+(2*b+1))
    (earlier : ∀ p, p < L → (j < i ∨ j = i ∧ p < k) →
      atL (r j).toWord p = atL (s j).toWord p) :
    atL (r i).toWord k = atL (s i).toWord k := by
  have ha := used hr ht hm
  have xt : k-t < 2*b+1 := by omega
  have h₁ := read_cut (w := (r i).toWord) (t := t) (by rw [hr]; exact ht) xt
  have h₂ := read_cut (w := (s i).toWord) (t := t) (by rw [hs]; exact ht) xt
  rw [Nat.add_sub_of_le hk,hm.2] at h₁
  rw [Nat.add_sub_of_le hk,hn.2] at h₂
  rw [← h₁,← h₂]
  have h₃ := hm.1
  cases e
  · simp only [flipW,Bool.false_eq_true,↓reduceIte]
    rw [read_cut (by rw [hr]; exact ha) xt,read_cut (by rw [hs]; exact ha) xt]
    exact earlier _ (by omega) (by omega)
  · have lr := full_cut (r j).toWord a (2*b+1) (by rw [hr]; exact ha)
    have ls := full_cut (s j).toWord a (2*b+1) (by rw [hs]; exact ha)
    simp only [flipW,↓reduceIte]
    rw [read_inv (by rwa [lr]),read_inv (by rwa [ls]),lr,ls,
      read_cut (by rw [hr]; exact ha) (by omega),read_cut (by rw [hs]; exact ha) (by omega)]
    congr 1
    refine earlier _ (by omega) ?_
    rcases h₃ with hh|⟨rfl,hh⟩
    · exact .inl hh
    · have hd := disjoint_inv (w := (r j).toWord) isReduced_toWord hh
        (by rw [hr]; exact ht) hm.2
      omega

lemma decode {c : Script m L D} (hb : 0 < b) {r s : Fin m → F}
    (hr : ∀ i, (r i).toWord.length = L) (hs : ∀ i, (s i).toWord.length = L)
    (fr : Fits r b c) (fs : Fits s b c)
    (he : DataOf b c r = DataOf b c s) : r = s := by
  funext i
  induction i using (wellFounded_lt (α := Fin m)).induction with
  | h i prev =>
  apply toWord_injective
  apply List.ext_getElem ((hr i).trans (hs i).symm)
  intro k hk hk'
  rw [← atL_eq hk,← atL_eq hk']
  have kl : k < L := by rwa [hr] at hk
  clear hk hk'
  induction k using Nat.strong_induction_on with
  | h k ih =>
  by_cases h : Literal b c (i,⟨k,kl⟩)
  · cases k with
    | zero => exact congrFun (congrArg Prod.fst he) i
    | succ k =>
      have h₁ := digit_ok (u := (r i).toWord) isReduced_toWord (k := k) (by rw [hr]; exact kl)
      have h₂ := digit_ok (u := (s i).toWord) isReduced_toWord (k := k) (by rw [hs]; exact kl)
      have h₃ := ih k (by omega) (by omega)
      have hd : digit (r i).toWord (k+1) = digit (s i).toWord (k+1) :=
        congrFun (congrArg Prod.snd he) ⟨(i,⟨k+1,kl⟩),mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp only [digit,Nat.add_sub_cancel,h₃] at hd
      rw [h₃] at h₁
      unfold encode at hd
      rw [dif_pos h₁,dif_pos h₂] at hd
      exact congrArg Subtype.val ((tern (atL (s i).toWord k)).injective hd)
  · obtain ⟨j,hj,hk,_,hc⟩ := not_not.mp h
    change (k-b)/b = j.val at hj
    change b ≤ k at hk
    cases hv : c i j with
    | none => exact (hc hv).elim
    | some v =>
      have hmem : v ∈ c i j := hv
      obtain ⟨hv',ht,hm⟩ := fr i j v hmem
      have h₁ := same_cell hb (hv'.trans hj.symm)
      have h₂ := same_cell hb (hj.trans hv'.symm)
      refine copied hr hs ht hm (fs i j v hmem).2.2 (by omega) (by omega) ?_
      intro p hp hle
      rcases hle with hlt|⟨heq,hlt⟩
      · rw [prev _ hlt]
      · rw [heq]; exact ih p hlt hp

end

/- Complete every reduced path to a cyclically reduced word by adding one letter. -/
def pool (n : ℕ) : Finset F :=
  ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)

lemma pool_len {n : ℕ} {r : F} (hr : r ∈ pool n) : r.toWord.length = n+1 :=
  (Set.Finite.mem_toFinset (a := r) _).mp (mem_filter.mp hr).1

lemma path (x : Letter) (n : ℕ) :
    ∃ f : (Fin n → Fin 3) → U, Function.Injective f ∧
      ∀ a, (f a).length = n ∧ IsReduced (x :: f a) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => [],fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨rfl,.singleton⟩⟩
  | succ n ih =>
    choose f hi hf using ih
    let y := fun a : Fin (n+1) → Fin 3 => (tern x).symm (a 0)
    refine ⟨fun a => (y a).val :: f (y a).val (a ∘ Fin.succ),?_,?_⟩
    · intro a b he
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      have ha : a 0 = b 0 := (tern x).symm.injective (Subtype.ext h₁)
      have hh : a ∘ Fin.succ = b ∘ Fin.succ := hi (y b).val (by rw [h₁] at h₂; exact h₂)
      funext i
      refine Fin.cases ha (fun j => congrFun hh j) i
    · intro a
      obtain ⟨hl,hr⟩ := hf (y a).val (a ∘ Fin.succ)
      refine ⟨by rw [List.length_cons,hl],isReduced_cons_cons.mpr ⟨?_,hr⟩⟩
      have hy := (y a).property
      generalize (y a).val = z at *
      intro he
      by_contra hn
      exact hy (Prod.ext he.symm (by change z.2 = !x.2; cases hx : x.2 <;> cases hz : z.2 <;> simp [hx,hz] at hn ⊢))

lemma bridge (u : U) (hr : IsReduced u) :
    ∃ x : Letter, IsReduced ((x :: u) ++ (x :: u)) := by
  have ex : ∀ y z : Letter, ∃ x : Letter,
      (x.1 = y.1 → x.2 = y.2) ∧ (z.1 = x.1 → z.2 = x.2) := by decide
  obtain ⟨x,hx,hy⟩ := ex (u.head?.getD (0,true)) (u.getLast?.getD (0,true))
  have h : IsReduced (x :: u) := by
    cases u with
    | nil => exact .singleton
    | cons z t => exact isReduced_cons_cons.mpr ⟨hx,hr⟩
  refine ⟨x,List.IsChain.append h h ?_⟩
  intro a ha b hb
  have hb' : x = b := by simpa using hb
  subst b
  cases u with
  | nil =>
    have ha' : x = a := by simpa using ha
    simp [ha']
  | cons z t =>
    have he : (z :: t).getLast? = some a := by simpa using ha
    rw [he] at hy
    exact hy

lemma pool_bound (n : ℕ) : 3^n ≤ (pool n).card := by
  obtain ⟨f,hi,hf⟩ := path (0,true) n
  choose x hx using fun a => bridge (f a) ((hf a).2.drop 1)
  let g := fun a => mk (x a :: f a)
  have he : ∀ a, (g a).toWord = x a :: f a := fun a => by
    unfold g; rw [toWord_mk]
    exact IsReduced.reduce_eq (List.isChain_append.mp (hx a)).1
  have hg : Function.Injective g := by
    intro a b hab
    have t := congrArg FreeGroup.toWord hab
    rw [he,he] at t
    exact hi (List.cons.inj t).2
  have hsub : univ.image g ⊆ pool n := by
    refine image_subset_iff.mpr fun a _ => mem_filter.mpr ⟨?_,?_⟩
    · apply (Set.Finite.mem_toFinset _).mpr
      change (g a).toWord.length = n+1
      rw [he,List.length_cons,(hf a).1]
    · rw [FreeGroup.norm,toWord_mul,he,(hx a).reduce_eq,List.length_append,List.length_cons,(hf a).1]
      omega
  have h := card_le_card hsub
  simpa [card_image_of_injective _ hg,Fintype.card_fun] using h

/- Count fixed-size subsets containing specified distinct words. -/
lemma ratio {M P m : ℕ} (hp : M ≤ P) (hm : m ≤ M) :
    (P-m).choose (M-m) * P^m ≤ P.choose M * M^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (by omega)
    have eq := Nat.add_one_mul_choose_eq (P-(m+1)) (M-(m+1))
    rw [show P-(m+1)+1 = P-m by omega,show M-(m+1)+1 = M-m by omega] at eq
    have h : (M-m)*P ≤ (P-m)*M := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm M P]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left m hp) _
    apply le_of_mul_le_mul_left _ (show 0 < P-m by omega)
    calc
      _ = (P-m).choose (M-m) * P^m * ((M-m)*P) := by rw [pow_succ,← mul_assoc,eq]; ring
      _ ≤ (P.choose M * M^m) * ((P-m)*M) := Nat.mul_le_mul ih h
      _ = _ := by rw [pow_succ]; ring

lemma sample_bound (P U : Finset F) (M : ℕ) (hp : M ≤ P.card) (hU : U ⊆ P) :
    (((P.powersetCard M).filter (U ⊆ ·)).card : ℝ) ≤
      (P.powersetCard M).card * ((M : ℝ) / P.card)^U.card := by
  by_cases h : U.card ≤ M
  · have hle : ((P.powersetCard M).filter (U ⊆ ·)).card ≤
        ((P \ U).powersetCard (M-U.card)).card := by
      refine card_le_card_of_injOn (fun R => R \ U) ?_ ?_
      · intro R hR
        obtain ⟨hR,hsub⟩ := mem_filter.mp hR
        obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hR
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h₁ (Subset.refl _),by
          rw [card_sdiff_of_subset hsub,h₂]⟩
      · intro R hR S hS he
        have a := (mem_filter.mp hR).2
        have b := (mem_filter.mp hS).2
        simpa [sdiff_union_of_subset a,sdiff_union_of_subset b] using congrArg (· ∪ U) he
    rw [card_powersetCard,card_sdiff_of_subset hU] at hle
    by_cases h0 : U.card = 0
    · rw [h0,pow_zero,mul_one]; exact_mod_cast card_filter_le _ _
    have hpos : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
    rw [card_powersetCard,div_pow,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.mul_le_mul_right _ hle).trans (ratio hp h)
  · have hh : ((P.powersetCard M).filter (U ⊆ ·)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro R hR
      obtain ⟨ha,hb⟩ := mem_filter.mp hR
      exact h ((card_le_card hb).trans_eq (mem_powersetCard.mp ha).2)
    rw [hh,card_empty,Nat.cast_zero]
    positivity

lemma union_bound {α β : Type} (A : Finset α) (S : Finset β) (f : β → Finset α) (M : ℝ)
    (h : ∀ a ∈ A, ∃ b ∈ S, a ∈ f b) (hf : ∀ b ∈ S, ((f b).card : ℝ) ≤ M) :
    (A.card : ℝ) ≤ S.card * M := by
  have h₁ := (card_le_card (show A ⊆ S.biUnion f from fun a ha =>
    mem_biUnion.mpr (h a ha))).trans card_biUnion_le
  have h₂ := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at h₂
  refine le_trans ?_ h₂
  exact_mod_cast h₁

def poor (m : ℕ) (d L : ℕ) (B : ℝ) (r : Fin m → F) :=
  Function.Injective r ∧ (∑ i, (fresh r d L i : ℝ)) < B*m

def tuples (P : Finset F) (m d L : ℕ) (B : ℝ) :=
  ((univ : Finset (Fin m → ↥P)).image fun f i => (f i).val).filter (poor m d L B)

lemma mem_tuples {P : Finset F} {m d L : ℕ} {B : ℝ} {r : Fin m → F} :
    r ∈ tuples P m d L B ↔ (∀ i, r i ∈ P) ∧ poor m d L B r := by
  rw [tuples,mem_filter,and_congr_left_iff]
  intro _
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact fun i => (f i).property
  · intro h
    exact mem_image.mpr ⟨fun i => ⟨r i,h i⟩,mem_univ _,rfl⟩

def event (P : Finset F) (M m d L : ℕ) (B : ℝ) :=
  (P.powersetCard M).filter fun R => ∃ r : Fin m → F, (∀ i, r i ∈ R) ∧ poor m d L B r

lemma event_bound (P : Finset F) (M m d L : ℕ) (B : ℝ) (hp : M ≤ P.card) :
    ((event P M m d L B).card : ℝ) ≤ (tuples P m d L B).card *
      ((P.powersetCard M).card * ((M : ℝ) / P.card)^m) := by
  refine union_bound _ _ (fun r => (P.powersetCard M).filter (univ.image r ⊆ ·)) _ ?_ ?_
  · intro R hR
    obtain ⟨h, r,hs,hr⟩ := mem_filter.mp hR
    refine ⟨r,mem_tuples.mpr ⟨fun i => (mem_powersetCard.mp h).1 (hs i),hr⟩,
      mem_filter.mpr ⟨h,?_⟩⟩
    exact image_subset_iff.mpr fun i _ => hs i
  · intro r hr
    obtain ⟨hs,hi,_⟩ := mem_tuples.mp hr
    have h := sample_bound P (univ.image r) M hp (image_subset_iff.mpr fun i _ => hs i)
    rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at h

/- Bound the number of exceptional tuples by counting their descriptions. -/
lemma tuple_bound (P : Finset F) (m L D b : ℕ) (B : ℝ)
    (hl : ∀ z ∈ P, z.toWord.length = L) (hL : 0 < L) (hb : 0 < b) (hD : L ≤ D*b) :
    ((tuples P m (2*b) L B).card : ℝ) ≤
      ((((L : ℝ)*(m*(L*2))+1)^D)^m) * (4^m * 3^(((2*b : ℕ) + B)*m)) := by
  let S := tuples P m (2*b) L B
  let a := fun c : Script m L D => S.filter fun r => Fits r b c ∧
    ((lits b c).card : ℝ) ≤ ((2*b : ℕ) + B)*m
  have lens : ∀ r ∈ S, ∀ i, (r i).toWord.length = L :=
    fun r hr i => hl _ ((mem_tuples.mp hr).1 i)
  have hc : ((univ : Finset (Script m L D)).card : ℝ) = (((L : ℝ)*(m*(L*2))+1)^D)^m := by
    simp [Script,Entry]
  rw [← hc]
  refine union_bound S univ a _ ?_ ?_
  · intro r hr
    obtain ⟨c,hc,he⟩ := cover_script r (lens _ hr) hL hb hD
    refine ⟨c,mem_univ _,mem_filter.mpr ⟨hr,hc,?_⟩⟩
    have h := (mem_tuples.mp hr).2.2
    have h' : ((lits b c).card : ℝ) ≤ ↑(∑ i, (2*b + fresh r (2*b) L i)) := by exact_mod_cast he
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h'
    push_cast at h' ⊢
    linarith
  · intro c _
    by_cases h : (a c).Nonempty
    · obtain ⟨r,hr⟩ := h
      have hd := (mem_filter.mp hr).2.2
      have hi : Function.Injective (fun z : ↥(a c) => DataOf b c z.val) := by
        intro x y he
        obtain ⟨hx,fx,_⟩ := mem_filter.mp x.property
        obtain ⟨hy,fy,_⟩ := mem_filter.mp y.property
        exact Subtype.ext (decode hb (lens _ hx) (lens _ hy) fx fy he)
      have hn : (a c).card ≤ 4^m * 3^(lits b c).card := by
        simpa [Letter,Fintype.card_fun] using Fintype.card_le_of_injective _ hi
      refine le_trans (b := (4 : ℝ)^m * 3^(lits b c).card) (by exact_mod_cast hn) ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      positivity

/- Choose a constant number of cells and absorb polynomial factors into the exponential gap. -/
def N (δ : ℝ) (n : ℕ) := ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊

def base (δ : ℝ) (L : ℕ) := (1/2 + 3*δ/4) * L

lemma enough {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : N δ n ≤ (pool n).card := by
  refine le_trans ?_ (pool_bound n)
  apply Nat.ceil_le.mpr
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma frac {δ : ℝ} (hh : δ < 1/2) (n : ℕ) :
    (N δ n : ℝ) / (pool n).card ≤ 2 * 3^(-((1/2+δ)*n)) := by
  have hp : (3 : ℝ)^n ≤ (pool n).card := by exact_mod_cast pool_bound n
  have hx := Real.one_le_rpow (show (1 : ℝ) ≤ 3 by norm_num)
    (mul_nonneg (sub_nonneg.mpr hh.le) (Nat.cast_nonneg n))
  have h : (N δ n : ℝ) ≤ 2 * 3^((1/2-δ)*n) := by
    unfold N
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (3 : ℝ)^((1/2-δ)*n) by positivity)]
  refine (div_le_div₀ (by positivity) h (by positivity) hp).trans ?_
  rw [mul_div_assoc,← Real.rpow_natCast,← Real.rpow_sub (by norm_num : (0 : ℝ)<3),
      show (1/2-δ)*(n : ℝ) - n = -((1/2+δ)*n) by ring]

lemma power_bound (δ : ℝ) (hδ : 0 < δ) (K D : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    24 * (4 * ((K : ℝ)+1)) * (((n : ℝ)+1)*(K*((n+1:ℝ)*2))+1)^D ≤
      (3 : ℝ)^(δ/5 * ((n : ℝ)+1)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht' := (tendsto_exp_mul_div_rpow_atTop ((2*D : ℕ) : ℝ) (Real.log 3 * (δ/5))
    (mul_pos (Real.log_pos (by norm_num)) (by positivity))).comp ht
  filter_upwards [ht'.eventually (eventually_ge_atTop
    (24 * (4 * ((K : ℝ)+1)) * (2*K+1)^D))] with n hn
  change _ ≤ Real.exp (Real.log 3 * (δ/5) * ((n : ℝ)+1)) / ((n : ℝ)+1)^((2*D : ℕ) : ℝ) at hn
  rw [Real.rpow_natCast] at hn
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← mul_assoc (Real.log 3)]
  refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < ((n : ℝ)+1)^(2*D))).mp hn)
  rw [pow_mul,mul_assoc (24 * _),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma scale (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ n+1 ≤ D*b ∧
      ((2*b : ℕ) : ℝ) ≤ δ/20 * ((n : ℝ)+1) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (80/δ)
  have hd : 0 < (D : ℝ) := lt_trans (by positivity) hD
  have hdn : 0 < D := by exact_mod_cast hd
  have hc : 2 / (D : ℝ) ≤ δ/40 := by
    rw [div_le_iff₀ hd]
    linarith [(div_lt_iff₀ hδ).mp hD]
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop D] with n hn
  refine ⟨(n+1)/D+1,Nat.succ_pos _,(Nat.lt_mul_div_succ (n+1) hdn).le,?_⟩
  have hu : ((n+1 : ℕ) : ℝ) / D ≥ 1 := (one_le_div hd).mpr (by exact_mod_cast show D ≤ n+1 by omega)
  have hq : (((n+1)/D : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ)/D := Nat.cast_div_le
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((n+1 : ℕ) : ℝ) by positivity)
  rw [div_mul_eq_mul_div, mul_div_assoc] at hh
  push_cast at hu hh hq ⊢
  linarith

/- Each positive tuple size contributes at most a quarter divided by K + 1. -/
def price (K : ℕ) : ℝ := 1 / (4 * ((K : ℝ) + 1))

lemma small {δ : ℝ} (hh : δ < 1/2) {K D n b m : ℕ} (hm : m ≤ K)
    (hb : ((2*b : ℕ) : ℝ) ≤ δ/20 * ((n : ℝ)+1))
    (hn : 24 * (4 * ((K : ℝ)+1)) * (((n : ℝ)+1)*(K*((n+1:ℝ)*2))+1)^D ≤
      (3 : ℝ)^(δ/5 * ((n : ℝ)+1))) :
    ((((n : ℝ)+1)*(m*((n+1:ℝ)*2))+1)^D * (4 * 3^(((2*b : ℕ) : ℝ)+base δ (n+1)))) *
      ((N δ n : ℝ) / (pool n).card) ≤ price K := by
  have hx : (((n : ℝ)+1)*(m*((n+1:ℝ)*2))+1)^D ≤ (((n : ℝ)+1)*(K*((n+1:ℝ)*2))+1)^D := by
    gcongr
  have he : (((2*b : ℕ) : ℝ)+base δ (n+1)) + -((1/2+δ)*n) ≤
      1 - δ/5 * ((n : ℝ)+1) := by
    unfold base
    push_cast
    push_cast at hb
    linarith
  have hg := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3),Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
      Real.rpow_one] at hg
  let u := (((n : ℝ)+1)*(m*((n+1:ℝ)*2))+1)^D
  let v := (((n : ℝ)+1)*(K*((n+1:ℝ)*2))+1)^D
  refine (mul_le_mul_of_nonneg_left (frac hh n) (show 0 ≤ u * (4 * 3^(((2*b : ℕ) : ℝ)+base δ (n+1))) by unfold u; positivity)).trans ?_
  calc
    _ = 8 * u * ((3 : ℝ)^(((2*b : ℕ) : ℝ)+base δ (n+1)) * 3^(-((1/2+δ)*n))) := by unfold u; ring
    _ ≤ 8 * v * (3 / (3 : ℝ)^(δ/5 * ((n : ℝ)+1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hg (by positivity) (by unfold v; positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,price]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      unfold v
      linarith

lemma event_small {δ : ℝ} (hδ : 0 < δ) (hh : δ < 1/2) {K D n b m : ℕ} (hm : m ≤ K)
    (hp : 0 < b) (hD : n+1 ≤ D*b)
    (hb : ((2*b : ℕ) : ℝ) ≤ δ/20 * ((n : ℝ)+1))
    (hn : 24 * (4 * ((K : ℝ)+1)) * (((n : ℝ)+1)*(K*((n+1:ℝ)*2))+1)^D ≤
      (3 : ℝ)^(δ/5 * ((n : ℝ)+1))) :
    ((event (pool n) (N δ n) m (2*b) (n+1) (base δ (n+1))).card : ℝ) ≤
      price K * ((pool n).powersetCard (N δ n)).card := by
  by_cases hz : m = 0
  · subst m
    simp [event,poor,price]
    positivity
  let B := base δ (n+1)
  let p := ((n : ℝ)+1)*(m*((n+1:ℝ)*2))+1
  let S := ((pool n).powersetCard (N δ n)).card
  let z := (N δ n : ℝ) / (pool n).card
  have ht := tuple_bound (pool n) m (n+1) D b B (fun _ h => pool_len h) (Nat.succ_pos _) hp hD
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at ht
  have hs := small hh hm hb hn
  have hprice : price K ≤ 1 := by
    unfold price
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  refine (event_bound (pool n) (N δ n) m (2*b) (n+1) B (enough hδ n)).trans ?_
  refine (mul_le_mul_of_nonneg_right ht (by unfold z; positivity : 0 ≤ (S : ℝ) * z^m)).trans ?_
  calc
    _ = (p^D * (4 * 3^(((2*b : ℕ) : ℝ)+B)) * z)^m * S := by
      unfold p z S
      rw [mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_of_le_one (by positivity) (hs.trans hprice) hz).trans hs

/- Take the union bound and apply the deterministic estimate to every subpresentation. -/
lemma majority (P : Finset F) (K L d M : ℕ) (B : ℝ) (hp : M ≤ P.card)
    (h : ∀ m ≤ K, ((event P M m d L B).card : ℝ) ≤ price K * (P.powersetCard M).card) :
    (P.powersetCard M).card <
      2 * ((P.powersetCard M).filter (fun R => Good R K L d B)).card := by
  let S := P.powersetCard M
  let Gd := fun R => Good R K L d B
  have hb : ((S.filter (fun R => ¬Gd R)).card : ℝ) ≤
      (range (K+1)).card * (price K * (S.card : ℝ)) := by
    refine union_bound _ _ (fun m => event P M m d L B) _ ?_ (fun m hm => h m (mem_range_succ_iff.mp hm))
    intro R hR
    obtain ⟨hr,hn⟩ := mem_filter.mp hR
    unfold Gd Good at hn
    push Not at hn
    obtain ⟨m,hm,r,hi,hs,hl⟩ := hn
    exact ⟨m,mem_range_succ_iff.mpr hm,mem_filter.mpr ⟨hr,r,hs,hi,hl⟩⟩
  rw [card_range,Nat.cast_add,Nat.cast_one,← mul_assoc] at hb
  have hcost : ((K : ℝ)+1) * price K = 1/4 := by
    unfold price
    field_simp
  rw [hcost] at hb
  have hpos : (0 : ℝ) < S.card := by
    unfold S
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hp
  have hs : 2 * (S.filter (fun R => ¬Gd R)).card < S.card := by
    exact_mod_cast (show 2 * ((S.filter (fun R => ¬Gd R)).card : ℝ) < S.card by linarith)
  have he := card_filter_add_card_filter_not (s := S) Gd
  change S.card < 2 * (S.filter Gd).card
  omega

end Astra

open Astra Finset Classical

theorem OMA.solution : OMA.R_mo_55737_R1_H1_R1.H1 := by
  intro δ hδ hh K
  obtain ⟨D,hd⟩ := scale δ hδ
  filter_upwards [hd,power_bound δ hδ K D] with n h hn
  obtain ⟨b,hp,hD,hb⟩ := h
  have hg := majority (pool n) K (n+1) (2*b) (N δ n) (base δ (n+1)) (enough hδ n)
    (fun _ hm => event_small hδ hh hm hp hD hb hn)
  refine lt_of_lt_of_le hg (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro R hR
  obtain ⟨hr,good⟩ := mem_filter.mp hR
  refine mem_filter.mpr ⟨hr,?_⟩
  intro T hT l _ hk hm
  have hi := iso good T hT (fun _ hz => pool_len ((mem_powersetCard.mp hr).1 hz)) l hk hm.1 hm.2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg l.length)) hi
  unfold base
  rw [Nat.cast_add,Nat.cast_one]
  have ht := mul_nonneg hδ.le (show 0 ≤ (n : ℝ)+1 by positivity)
  linarith

end
