import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1
import Mathlib

/-! First-order case of Giammarresi, Restivo, Seibert and Thomas (1996).
We use directed walks for the neighborhoods in a Hanf argument. Each
quantifier requires only finitely many new walks and truncated counts.
Two passes of one-dimensional finite scans certify each count. -/

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1
open FirstOrder FirstOrder.Language Finset

namespace PictureLocality
noncomputable section
open scoped Classical

structure Grid (c m : ℕ) where
  n : ℕ
  pos : 0 < n
  pic : Picture n c
  marks : Fin m → Set (Pixel n)

variable {c m n : ℕ} {A B I : Type}
abbrev Sig (c m : ℕ) (A : Type) := (g : Grid c m) → Pixel g.n → A
abbrev Dir := Bool × Bool

def edge (p q : Pixel n) : Dir → Prop
  | (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  | (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
  | (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  | (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val

def input : Sig c m (Fin c × (Fin m → Prop)) :=
  fun g p => (g.pic p, fun i => p ∈ g.marks i)

structure Match {k : ℕ} (x : Pixel n → A) (y : Pixel k → A)
    (p : Pixel n) (q : Pixel k) : Prop where
  here : x p = y q
  forth : ∀ d u, edge p u d → ∃ v, edge q v d ∧ x u = y v
  back : ∀ d v, edge q v d → ∃ u, edge p u d ∧ x u = y v

lemma Match.map {k : ℕ} {x : Pixel n → A} {y : Pixel k → A}
    {p : Pixel n} {q : Pixel k} (h : Match x y p q) (f : A → B) :
    Match (fun u => f (x u)) (fun v => f (y v)) p q := by
  refine ⟨congrArg f h.here, ?_, ?_⟩
  · intro d u e
    obtain ⟨v,hv,hx⟩ := h.forth d u e
    exact ⟨v,hv,congrArg f hx⟩
  · intro d v e
    obtain ⟨u,hu,hx⟩ := h.back d v e
    exact ⟨u,hu,congrArg f hx⟩

def Forced (s : Sig c m A) : Prop :=
  ∀ (g : Grid c m) (x : Pixel g.n → A),
    (∀ p, ∃ (h : Grid c m) (q : Pixel h.n), input g p = input h q ∧
      Match x (s h) p q) → x = s g

def Good (f : Sig c m A) : Prop :=
  ∃ (S : Type) (_ : Finite S) (s : Sig c m S) (r : S → A),
    Forced s ∧ ∀ g p, r (s g p) = f g p

lemma basic : Good (input (c := c) (m := m)) := by
  refine ⟨_, inferInstance, input, id, ?_, fun _ _ => rfl⟩
  intro g x hx
  funext p
  obtain ⟨h,q,e,H⟩ := hx p
  exact H.here.trans e.symm

lemma Good.map {f : Sig c m A} (hf : Good f) (u : A → B) :
    Good (fun g p => u (f g p)) := by
  obtain ⟨S,hS,s,r,H,h⟩ := hf
  exact ⟨S,hS,s,u ∘ r,H,fun g p => congrArg u (h g p)⟩

lemma Good.pair {f : Sig c m A} {b : Sig c m B} (hf : Good f) (hb : Good b) :
    Good (fun g p => (f g p,b g p)) := by
  obtain ⟨S,hS,s,r,H,h⟩ := hf
  obtain ⟨T,hT,t,u,K,k⟩ := hb
  refine ⟨S × T, inferInstance, fun g p => (s g p,t g p), fun z => (r z.1,u z.2),
    ?_, fun g p => Prod.ext (h g p) (k g p)⟩
  intro g x hx
  have hs := H g (fun p => (x p).1) (by
    intro p
    obtain ⟨a,q,e,M⟩ := hx p
    exact ⟨a,q,e,M.map Prod.fst⟩)
  have ht := K g (fun p => (x p).2) (by
    intro p
    obtain ⟨a,q,e,M⟩ := hx p
    exact ⟨a,q,e,M.map Prod.snd⟩)
  exact funext fun p => Prod.ext (congrFun hs p) (congrFun ht p)

lemma goodFamily [Finite I] (f : I → Sig c m A) (hf : ∀ i, Good (f i)) :
    Good (fun g p i => f i g p) := by
  unfold Good at hf
  choose S hS s r hs hr using hf
  let : ∀ i, Finite (S i) := hS
  refine ⟨(∀ i, S i), inferInstance, fun g p i => s i g p, fun z i => r i (z i),
    ?_, fun g p => funext fun i => hr i g p⟩
  intro g x hx
  funext p i
  exact congrFun (hs i g (fun u => x u i) (by
    intro u
    obtain ⟨a,q,e,M⟩ := hx u
    exact ⟨a,q,e,M.map (fun z => z i)⟩)) p

/-! On each line store both a running sum and the sum at the end.
All additions saturate at K. -/
def line (b : Bool) (i j : Fin n) : Pixel n := if b then (j,i) else (i,j)
def fixed (b : Bool) (p : Pixel n) := if b then p.2 else p.1
def idx (b : Bool) (p : Pixel n) := if b then p.1 else p.2

@[simp] lemma line_id (b : Bool) (p : Pixel n) : line b (fixed b p) (idx b p) = p := by
  cases b <;> rfl

lemma neighbor (b t : Bool) (p q : Pixel n) :
    edge p q (b,t) ↔ fixed b p = fixed b q ∧
      (if t then (idx b q).val + 1 = (idx b p).val
       else (idx b p).val + 1 = (idx b q).val) := by
  cases b <;> cases t <;> simp [edge, fixed, idx, eq_comm]

lemma prev_exists (b : Bool) (p : Pixel n) (h : 0 < (idx b p).val) :
    ∃ q, edge p q (b,true) := by
  refine ⟨line b (fixed b p) ⟨(idx b p).val - 1, by omega⟩, ?_⟩
  rw [neighbor]
  have he := Nat.sub_add_cancel h
  cases b <;> simp [fixed,idx,line] at he ⊢ <;> exact he

lemma next_exists (b : Bool) (p : Pixel n) (h : (idx b p).val + 1 < n) :
    ∃ q, edge p q (b,false) := by
  refine ⟨line b (fixed b p) ⟨_,h⟩, ?_⟩
  rw [neighbor]
  cases b <;> simp [fixed,idx,line]

def clip (K a : ℕ) : Fin (K+1) := ⟨min K a, by omega⟩
lemma clip_add (K a b : ℕ) : clip K (a+b) = clip K ((clip K a).val + b) := by
  apply Fin.ext
  simp only [clip]
  omega

def runSum (b : Bool) (w : Pixel n → ℕ) (p : Pixel n) :=
  ∑ j ∈ Iic (idx b p), w (line b (fixed b p) j)

def fullSum (b : Bool) (w : Pixel n → ℕ) (p : Pixel n) :=
  ∑ j, w (line b (fixed b p) j)

lemma run_start {b : Bool} (w : Pixel n → ℕ) {p : Pixel n} (h : (idx b p).val = 0) :
    runSum b w p = w p := by
  have he : Iic (idx b p) = {idx b p} := by
    ext i
    rw [mem_Iic, mem_singleton]
    omega
  simp [runSum, he]

lemma run_step {b : Bool} (w : Pixel n → ℕ) {p q : Pixel n} (h : edge p q (b,true)) :
    runSum b w p = runSum b w q + w p := by
  obtain ⟨e,hj⟩ := (neighbor _ _ _ _).mp h
  simp only [if_true] at hj
  have he : Iic (idx b p) = insert (idx b p) (Iic (idx b q)) := by
    ext i
    rw [mem_Iic,mem_insert,mem_Iic]
    omega
  have hn : idx b p ∉ Iic (idx b q) := by rw [mem_Iic]; omega
  unfold runSum
  rw [he,sum_insert hn,line_id,e,add_comm]

lemma run_end {b : Bool} (w : Pixel n → ℕ) {p : Pixel n}
    (h : n ≤ (idx b p).val + 1) : runSum b w p = fullSum b w p := by
  have he : Iic (idx b p) = univ := by
    ext i
    simp only [mem_Iic,mem_univ,iff_true]
    omega
  rw [runSum,he,fullSum]

lemma Good.scan {f : Sig c m A} (hf : Good f) (w : A → ℕ) (b : Bool) (K : ℕ) :
    Good (fun g p => clip K (fullSum b (fun u => w (f g u)) p)) := by
  obtain ⟨S,hS,s,r,H,h⟩ := hf
  let W (g : Grid c m) (p : Pixel g.n) := w (f g p)
  let st : Sig c m (S × Fin (K+1) × Fin (K+1)) := fun g p =>
    (s g p, clip K (runSum b (W g) p), clip K (fullSum b (W g) p))
  refine ⟨_,inferInstance,st,fun z => z.2.2,?_, fun _ _ => rfl⟩
  intro g x hx
  have hs := H g (fun p => (x p).1) (by
    intro p
    obtain ⟨a,q,e,M⟩ := hx p
    exact ⟨a,q,e,M.map Prod.fst⟩)
  have hr : ∀ (i : ℕ) (p : Pixel g.n), (idx b p).val = i →
      (x p).2.1 = clip K (runSum b (W g) p) := by
    intro i
    induction i with
    | zero =>
      intro p hp
      obtain ⟨a,q,_,M⟩ := hx p
      have hq : (idx b q).val = 0 := by
        by_contra! hn
        obtain ⟨v,hv⟩ := prev_exists b q (by omega)
        obtain ⟨u,hu,_⟩ := M.back _ _ hv
        have hu' := (neighbor _ _ _ _).mp hu
        simp at hu'
        omega
      have e : W g p = W a q := by
        unfold W
        rw [← h,← h,← congrFun hs p]
        exact congrArg (fun z => w (r z.1)) M.here
      rw [M.here]
      change clip K (runSum b (W a) q) = _
      rw [run_start _ hq,run_start _ hp,e]
    | succ i ih =>
      intro p hp
      obtain ⟨a,q,_,M⟩ := hx p
      obtain ⟨u,hu⟩ := prev_exists b p (by omega)
      obtain ⟨v,hv,ev⟩ := M.forth _ _ hu
      have hu' := (neighbor _ _ _ _).mp hu
      simp at hu'
      have eq : clip K (runSum b (W a) v) = clip K (runSum b (W g) u) :=
        (congrArg (fun z => z.2.1) ev.symm).trans (ih u (by omega))
      have e : W g p = W a q := by
        unfold W
        rw [← h,← h,← congrFun hs p]
        exact congrArg (fun z => w (r z.1)) M.here
      rw [M.here]
      change clip K (runSum b (W a) q) = _
      rw [run_step _ hv,run_step _ hu,clip_add,eq,e,← clip_add]
  have ht : ∀ (i : ℕ) (p : Pixel g.n), g.n - (idx b p).val = i →
      (x p).2.2 = clip K (fullSum b (W g) p) := by
    intro i
    induction i with
    | zero => intro p hp; omega
    | succ i ih =>
      intro p hp
      obtain ⟨a,q,_,M⟩ := hx p
      by_cases hn : (idx b p).val + 1 < g.n
      · obtain ⟨u,hu⟩ := next_exists b p hn
        obtain ⟨v,hv,ev⟩ := M.forth _ _ hu
        have hu' := (neighbor _ _ _ _).mp hu
        simp at hu'
        have hv' := (neighbor _ _ _ _).mp hv
        rw [M.here,← show clip K (fullSum b (W a) v) = (st a q).2.2 from by
          change _ = clip K (fullSum b (W a) q)
          rw [fullSum,fullSum,hv'.1] ]
        have ee := ih u (by omega)
        rw [ev] at ee
        change clip K (fullSum b (W a) v) = _ at ee
        rw [ee,fullSum,fullSum,hu'.1]
      · have hq : a.n ≤ (idx b q).val + 1 := by
          by_contra! hh
          obtain ⟨v,hv⟩ := next_exists b q hh
          obtain ⟨u,hu,_⟩ := M.back _ _ hv
          have hu' := (neighbor _ _ _ _).mp hu
          simp at hu'
          omega
        rw [← run_end _ (le_of_not_gt hn),← hr _ p rfl,M.here]
        change clip K (fullSum b (W a) q) = clip K (runSum b (W a) q)
        rw [run_end _ hq]
  exact funext fun p => Prod.ext (congrFun hs p) (Prod.ext (hr _ p rfl) (ht _ p rfl))


lemma clip_sum (K : ℕ) (s : Finset I) (w : I → ℕ) :
    clip K (∑ i ∈ s, (clip K (w i)).val) = clip K (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,← clip_add,Nat.add_comm (w a),clip_add,ih,← clip_add,Nat.add_comm _ (w a)]

def pop (f : Sig c m A) (g : Grid c m) (a : A) :=
  Fintype.card {p // f g p = a}

lemma Good.count {f : Sig c m A} (hf : Good f) (a : A) (K : ℕ) :
    Good (fun g _ => clip K (pop f g a)) := by
  let w : A → ℕ := fun x => if x = a then 1 else 0
  have h := (hf.scan w false K).scan Fin.val true K
  convert h using 1
  funext g p
  simp only [fullSum, fixed, line, Bool.false_eq_true, ↓reduceIte]
  rw [clip_sum]
  unfold pop
  rw [Fintype.card_subtype,← Fintype.sum_prod_type (fun x : Pixel g.n => w (f g x))]
  unfold w
  simp [Finset.sum_boole]

/-! Directed walks act as partial injections. The output of a walk is
represented by the set of labels at its endpoint (empty at a boundary). -/
abbrev Walk := List Dir

def reach : Walk → Pixel n → Pixel n → Prop
  | [], p, q => p = q
  | d :: l, p, q => ∃ u, edge p u d ∧ reach l u q

lemma edge_det {p q u : Pixel n} {d : Dir} (h : edge p q d) (e : edge p u d) : q = u := by
  rcases d with ⟨b,t⟩
  cases b <;> cases t <;> simp [edge] at h e <;> apply Prod.ext <;> omega

lemma det {l : Walk} {p q u : Pixel n} (h : reach l p q) (e : reach l p u) : q = u := by
  induction l generalizing p with
  | nil => exact Eq.trans (Eq.symm h) e
  | cons d l ih =>
    obtain ⟨v,hv,hq⟩ := h
    obtain ⟨w,hw,hu⟩ := e
    rw [← edge_det hv hw] at hu
    exact ih hq hu

def rev (l : Walk) : Walk := l.reverse.map fun d => (d.1,!d.2)
lemma join_walk (l k : Walk) (p q : Pixel n) :
    reach (l ++ k) p q ↔ ∃ u, reach l p u ∧ reach k u q := by
  induction l generalizing p with
  | nil => simp [reach]
  | cons d l ih =>
    simp only [List.cons_append,reach,ih]
    grind

lemma reverse_walk (l : Walk) (p q : Pixel n) : reach (rev l) p q ↔ reach l q p := by
  induction l generalizing p q with
  | nil => simp [rev,reach,eq_comm]
  | cons d l ih =>
    rw [show rev (d :: l) = rev l ++ [(d.1,!d.2)] by simp [rev], join_walk]
    simp only [ih,reach,exists_eq_right]
    rcases d with ⟨b,t⟩
    cases b <;> cases t <;> simp [edge,and_comm]

def look (l : Walk) (f : Sig c m A) : Sig c m (Set A) :=
  fun g p a => ∃ q, reach l p q ∧ f g q = a

lemma Good.step [Finite A] {f : Sig c m A} (hf : Good f) (d : Dir) :
    Good (fun g p => {a | ∃ q, edge p q d ∧ f g q = a}) := by
  obtain ⟨S,hS,s,r,H,h⟩ := hf
  let st : Sig c m (S × Set A) := fun g p =>
    (s g p, {a | ∃ q, edge p q d ∧ f g q = a})
  refine ⟨_,inferInstance,st,Prod.snd,?_, fun _ _ => rfl⟩
  intro g x hx
  have hs := H g (fun p => (x p).1) (by
    intro p
    obtain ⟨a,q,e,M⟩ := hx p
    exact ⟨a,q,e,M.map Prod.fst⟩)
  funext p
  obtain ⟨a,q,e,M⟩ := hx p
  refine Prod.ext (congrFun hs p) ?_
  rw [M.here]
  have he : ∀ u v, x u = st a v → f g u = f a v := by
    intro u v ev
    rw [← h,← h,← congrFun hs u]
    exact congrArg (fun z => r z.1) ev
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,ev⟩ := M.back _ _ hv
    exact ⟨u,hu,he _ _ ev⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,ev⟩ := M.forth _ _ hu
    exact ⟨v,hv,(he _ _ ev).symm⟩

lemma Good.walk [Finite A] {f : Sig c m A} (hf : Good f) (l : Walk) : Good (look l f) := by
  induction l with
  | nil =>
    convert hf.map (fun a => ({a} : Set A)) using 1
    funext g p
    ext z
    change (∃ q, reach [] p q ∧ f g q = z) ↔ z = f g p
    simp [reach,eq_comm]
  | cons d l ih =>
    convert (ih.step d).map (fun s => ⋃₀ s) using 1
    funext g p
    ext z
    constructor
    · rintro ⟨q,⟨u,hu,hq⟩,hz⟩
      exact ⟨look l f g u, ⟨u,hu,rfl⟩, q,hq,hz⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,q,hq,hz⟩
      exact ⟨q,⟨u,hu,hq⟩,hz⟩

lemma displacement {k : ℕ} {p u : Pixel n} {q v : Pixel k} {l : Walk}
    (h : reach l p u) (e : reach l q v) :
    p.1.val + v.1.val = q.1.val + u.1.val ∧ p.2.val + v.2.val = q.2.val + u.2.val := by
  induction l generalizing p q with
  | nil =>
    simp only [reach] at h e
    subst u v
    omega
  | cons d l ih =>
    obtain ⟨a,ha,hu⟩ := h
    obtain ⟨b,hb,hv⟩ := e
    have := ih hu hv
    rcases d with ⟨i,j⟩
    cases i <;> cases j <;> simp [edge] at ha hb <;> omega

lemma Good.loop [Finite A] {f : Sig c m A} (hf : Good f) (l : Walk) :
    Good (fun (_g : Grid c m) p => reach l p p) := by
  by_cases h : ∃ (n : ℕ) (p : Pixel n), reach l p p
  · obtain ⟨n,p,hp⟩ := h
    convert (hf.walk l).map Set.Nonempty using 1
    funext g q
    apply propext
    constructor
    · intro hq
      exact ⟨_,q,hq,rfl⟩
    · rintro ⟨_,u,hu,rfl⟩
      have := displacement hp hu
      have e : q = u := Prod.ext (by omega) (by omega)
      rwa [← e] at hu
  · convert hf.map (fun _ => False) using 1
    funext g p
    exact propext (iff_false_intro (fun hp => h ⟨_,p,hp⟩))

/-! The old variables can exclude at most one candidate for each
(variable, walk) pair. Agreement on concatenations identifies exactly
which pairs lead to a common endpoint. -/
def origin (g : Grid c m) : Pixel g.n := (⟨0,g.pos⟩,⟨0,g.pos⟩)

structure Agree (f : Sig c m A) (L : Finset Walk) {g h : Grid c m}
    (x : Fin n → Pixel g.n) (y : Fin n → Pixel h.n) : Prop where
  base : f g (origin g) = f h (origin h)
  lab : ∀ i, f g (x i) = f h (y i)
  rel : ∀ i j l, l ∈ L → (reach l (x i) (x j) ↔ reach l (y i) (y j))

variable {g h : Grid c m} {x : Fin n → Pixel g.n} {y : Fin n → Pixel h.n}
  {f : Sig c m A} {L : Finset Walk}

lemma Agree.symm (H : Agree f L (g := g) (h := h) x y) :
    Agree f L (g := h) (h := g) y x :=
  ⟨H.base.symm, fun i => (H.lab i).symm, fun i j l hl => (H.rel i j l hl).symm⟩

def both (L : Finset Walk) := L ∪ L.image rev
def expand (L : Finset Walk) := L ∪ ((both L) ×ˢ (both L)).image
  (fun z => z.1 ++ rev z.2)

def marked (f : Sig c m A) (L : Finset Walk) : Sig c m (A × (↥L → Prop)) :=
  fun a p => (f a p, fun l => reach l.val p p)

def rich (f : Sig c m A) (L : Finset Walk) (n : ℕ) :=
  let F := marked f L
  let K := Fintype.card (Fin n × ↥(both L)) + 1
  fun (a : Grid c m) (p : Pixel a.n) =>
    (f a p, (fun l : ↥(both L) => look l.val F a p), fun z => clip K (pop F a z))

lemma Good.richData [Finite A] (hf : Good f) (L : Finset Walk) (n : ℕ) :
    Good (rich f L n) := by
  have hm : Good (marked f L) := hf.pair
    (goodFamily (fun l : ↥L => fun (a : Grid c m) p => reach l.val p p)
      (fun l => hf.loop l.val))
  exact hf.pair ((goodFamily _ (fun l : ↥(both L) => hm.walk l.val)).pair
    (goodFamily _ (fun z => hm.count z _)))

abbrev Addr (n : ℕ) (L : Finset Walk) := Fin n × ↥(both L)
def hits {k : ℕ} (x : Fin n → Pixel k) (i : Addr n L) (p : Pixel k) :=
  reach i.2.val (x i.1) p

lemma sameHit (H : Agree (rich f L n) (expand L) (g := g) (h := h) x y)
    {i : Addr n L} {p : Pixel g.n} {q : Pixel h.n} (hp : hits x i p) (hq : hits y i q)
    (j : Addr n L) : hits x j p ↔ hits y j q := by
  have e := H.rel i.1 j.1 (i.2.val ++ rev j.2.val)
    (mem_union_right _ (mem_image.mpr ⟨(i.2.val,j.2.val),
      mem_product.mpr ⟨i.2.property,j.2.property⟩,rfl⟩))
  rw [join_walk,join_walk] at e
  constructor
  · intro hj
    obtain ⟨u,hu,hv⟩ := e.mp ⟨p,hp,(reverse_walk _ _ _).mpr hj⟩
    rw [det hu hq] at hv
    exact (reverse_walk _ _ _).mp hv
  · intro hj
    obtain ⟨u,hu,hv⟩ := e.mpr ⟨q,hq,(reverse_walk _ _ _).mpr hj⟩
    rw [det hu hp] at hv
    exact (reverse_walk _ _ _).mp hv

lemma transfer (H : Agree (rich f L n) (expand L) (g := g) (h := h) x y)
    {i : Addr n L} {p : Pixel g.n} (hp : hits x i p) :
    ∃ q, hits y i q ∧ marked f L h q = marked f L g p := by
  have e : look i.2.val (marked f L) g (x i.1) = look i.2.val (marked f L) h (y i.1) :=
    congrFun (congrArg (fun z => z.2.1) (H.lab i.1)) i.2
  have Hm : marked f L g p ∈ look i.2.val (marked f L) g (x i.1) := ⟨p,hp,rfl⟩
  rw [e] at Hm
  exact Hm

lemma card_unique (T : Type) (a b : Fintype T) : @Fintype.card T a = @Fintype.card T b := by
  rw [Subsingleton.elim a b]

lemma findMatch (H : Agree (rich f L n) (expand L) (g := g) (h := h) x y)
    (p : Pixel g.n) : ∃ q, marked f L g p = marked f L h q ∧
      ∀ i : Addr n L, hits x i p ↔ hits y i q := by
  by_cases hn : ∃ i : Addr n L, hits x i p
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨q,hq,e⟩ := transfer H hi
    exact ⟨q,e.symm,sameHit H hi hq⟩
  let F := marked f L
  let z := F g p
  let U := {u // F g u = z}
  let V := {v // F h v = z}
  by_cases hv : ∃ v : V, ¬ ∃ i : Addr n L, hits y i v.val
  · obtain ⟨v,hv⟩ := hv
    exact ⟨v.val,v.property.symm, fun i =>
      iff_of_false (fun e => hn ⟨i,e⟩) (fun e => hv ⟨i,e⟩)⟩
  push Not at hv
  choose a ha using hv
  have ha' : Function.Injective a := by
    intro v w e
    have hv := ha v
    rw [e] at hv
    exact Subtype.ext (det hv (ha w))
  have small := Fintype.card_le_of_injective a ha'
  have lift : ∀ v : V, ∃ u : U, hits x (a v) u.val := by
    intro v
    obtain ⟨u,hu,he⟩ := transfer H.symm (ha v)
    exact ⟨⟨u,he.trans v.property⟩,hu⟩
  choose t ht using lift
  have inj : Function.Injective t := by
    intro v w e
    have hh := ht w
    rw [← e] at hh
    exact Subtype.ext (det ((sameHit H (ht v) (ha v) (a w)).mp hh) (ha w))
  have lt : Fintype.card V < Fintype.card U := by
    apply Fintype.card_lt_of_injective_not_surjective t inj
    intro hs
    obtain ⟨v,he⟩ := hs ⟨p,rfl⟩
    have hh := ht v
    rw [he] at hh
    exact hn ⟨_,hh⟩
  have eq := congrArg Fin.val (congrFun (congrArg (fun z => z.2.2) H.base) z)
  have cu : Fintype.card U = pop F g z := card_unique U _ _
  have cv : Fintype.card V = pop F h z := card_unique V _ _
  change min (Fintype.card (Addr n L) + 1) (pop F g z) =
    min (Fintype.card (Addr n L) + 1) (pop F h z) at eq
  omega

lemma extend (H : Agree (rich f L n) (expand L) (g := g) (h := h) x y)
    (p : Pixel g.n) : ∃ q, Agree f L (g := g) (h := h) (Fin.snoc x p) (Fin.snoc y q) := by
  obtain ⟨q,e,he⟩ := findMatch H p
  refine ⟨q,congrArg Prod.fst H.base,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last]; exact congrArg Prod.fst e
    | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact congrArg Prod.fst (H.lab i)
  · intro i j l hl
    have hd : l ∈ both L := mem_union_left _ hl
    have hr : rev l ∈ both L := mem_union_right _ (mem_image_of_mem rev hl)
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · exact Iff.of_eq (congrFun (congrArg Prod.snd e) ⟨l,hl⟩)
    · rename_i j
      rw [← reverse_walk,← reverse_walk l (y j) q]
      exact he (j,⟨rev l,hr⟩)
    · rename_i i
      exact he (i,⟨l,hd⟩)
    · rename_i i j
      exact H.rel i j l (mem_union_left _ hl)

/-! Structural induction on bounded formulas. -/
def holds (φ : (pixelLanguage c m).BoundedFormula Empty n)
    (g : Grid c m) (x : Fin n → Pixel g.n) : Prop :=
  letI := pixelStructure g.pic g.marks
  φ.Realize Empty.elim x

def Local (φ : (pixelLanguage c m).BoundedFormula Empty n) : Prop :=
  ∃ (A : Type) (_ : Finite A) (f : Sig c m A) (L : Finset Walk), Good f ∧
    ∀ (g h : Grid c m) (x : Fin n → Pixel g.n) (y : Fin n → Pixel h.n),
      Agree f L (g := g) (h := h) x y → (holds φ g x ↔ holds φ h y)

lemma single (d : Dir) (p q : Pixel n) : reach [d] p q ↔ edge p q d := by simp [reach]

-- Uses @Eloitor’s imported variable_only and the term cases from translate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7388d69a5009d84f0540096d420948ffee00dc23/reductions/opg-mso-alternation-hierarchy-over-pictures.R1.H2.R1.lean#L105-L162 (via LTS Wiki)
lemma locality (φ : (pixelLanguage c m).BoundedFormula Empty n) : Local φ := by
  induction φ with
  | falsum => exact ⟨_,inferInstance,input,∅,basic,fun _ _ _ _ _ => Iff.rfl⟩
  | equal s t =>
    obtain ⟨i,rfl⟩ := variable_only s
    obtain ⟨j,rfl⟩ := variable_only t
    refine ⟨_,inferInstance,input,{[]},basic,?_⟩
    intro g h x y H
    exact H.rel i j [] (mem_singleton_self _)
  | rel R ts =>
    choose u hu using fun i => variable_only (ts i)
    rw [funext hu]
    cases R with
    | horizontal =>
      refine ⟨_,inferInstance,input,{[(false,false)]},basic,?_⟩
      intro g h x y H
      exact (single _ _ _).symm.trans
        ((H.rel (u 0) (u 1) [(false,false)] (mem_singleton_self _)).trans (single _ _ _))
    | vertical =>
      refine ⟨_,inferInstance,input,{[(true,false)]},basic,?_⟩
      intro g h x y H
      exact (single _ _ _).symm.trans
        ((H.rel (u 0) (u 1) [(true,false)] (mem_singleton_self _)).trans (single _ _ _))
    | color a =>
      refine ⟨_,inferInstance,input,∅,basic,?_⟩
      intro g h x y H
      exact Iff.of_eq (congrArg (fun z : Fin c × (Fin m → Prop) => z.1 = a) (H.lab (u 0)))
    | mark i =>
      refine ⟨_,inferInstance,input,∅,basic,?_⟩
      intro g h x y H
      exact Iff.of_eq (congrArg (fun z => z.2 i) (H.lab (u 0)))
  | imp _ _ ha hb =>
    obtain ⟨A,hA,f,L,hf,ef⟩ := ha
    obtain ⟨B,hB,b,T,hb,eb⟩ := hb
    refine ⟨A × B,inferInstance,_,L ∪ T,hf.pair hb,?_⟩
    intro g h x y H
    exact imp_congr (ef g h x y ⟨congrArg Prod.fst H.base,
      fun i => congrArg Prod.fst (H.lab i),fun i j l hl => H.rel i j l (mem_union_left _ hl)⟩)
      (eb g h x y ⟨congrArg Prod.snd H.base,fun i => congrArg Prod.snd (H.lab i),
        fun i j l hl => H.rel i j l (mem_union_right _ hl)⟩)
  | @all k ψ ih =>
    obtain ⟨A,hA,f,L,hf,ef⟩ := ih
    refine ⟨_,inferInstance,rich f L k,expand L,hf.richData L k,?_⟩
    intro g h x y H
    change (∀ p, holds ψ g (Fin.snoc x p)) ↔ ∀ q, holds ψ h (Fin.snoc y q)
    constructor
    · intro hx q
      obtain ⟨p,hp⟩ := extend H.symm q
      exact (ef _ _ _ _ hp).mpr (hx p)
    · intro hy p
      obtain ⟨q,hq⟩ := extend H p
      exact (ef _ _ _ _ hq).mpr (hy q)


/-! A table consists of all local views occurring in true models with
the canonical state written in one-hot encoding. The consistency proof
allows a different model at each pixel. -/
def truth (φ : (pixelLanguage c m).Sentence) (g : Grid c m) :=
  letI := pixelStructure g.pic g.marks
  φ.Realize (Pixel g.n)

lemma truth_iff (φ : (pixelLanguage c m).Sentence) (g : Grid c m) :
    truth φ g ↔ holds φ g default := by
  unfold truth holds Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (Empty.elim : Empty → Pixel g.n) default]

lemma corner {p : Pixel h.n} {u : Pixel g.n → A} {v : Pixel h.n → A}
    (H : Match u v (origin g) p) : p = origin h := by
  have e (b : Bool) : (idx b p).val = 0 := by
    by_contra! hn
    obtain ⟨q,hq⟩ := prev_exists b p (by omega)
    obtain ⟨w,hw,_⟩ := H.back _ _ hq
    have := (neighbor _ _ _ _).mp hw
    cases b <;> simp [idx,origin] at this
  exact Prod.ext (Fin.ext (e true)) (Fin.ext (e false))

variable {a : ℕ}

def label (g : Grid c m) (B : Fin a → Set (Pixel g.n)) (p : Pixel g.n) :=
  (g.pic p, fun i => p ∈ Fin.append B g.marks i)

-- Adjacency from @Eloitor's H1, with the same boundary convention.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7388d69a5009d84f0540096d420948ffee00dc23/reductions/opg-mso-alternation-hierarchy-over-pictures.R1.H2.R1.lean#L456-L462 (via LTS Wiki)
def adj (p q : Pixel n) : Option Dir → Prop := fun dir =>
  match dir with
  | none => p = q
  | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
  | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val

lemma adj_edge (p q : Pixel n) (d : Dir) : adj p q (some d) ↔ edge p q d := by
  rcases d with ⟨b,t⟩
  cases b <;> cases t <;> rfl

def view (g : Grid c m) (B : Fin a → Set (Pixel g.n)) (p : Pixel g.n)
    (dt : Option Dir × Fin c × (Fin (a+m) → Prop)) :=
  ∃ q, adj p q dt.1 ∧ label g B q = dt.2

lemma view_eq {B : Fin a → Set (Pixel g.n)} {C : Fin a → Set (Pixel h.n)}
    {p : Pixel g.n} {q : Pixel h.n} (e : view g B p = view h C q) :
    Match (label g B) (label h C) p q := by
  constructor
  · have hp : view g B p (none,label g B p) := ⟨p,rfl,rfl⟩
    rw [e] at hp
    obtain ⟨v,hv,ev⟩ := hp
    change q = v at hv
    exact ev.symm.trans (congrArg _ hv.symm)
  · intro d u hu
    have hp : view g B p (some d,label g B u) := ⟨u,(adj_edge _ _ _).mpr hu,rfl⟩
    rw [e] at hp
    obtain ⟨v,hv,ev⟩ := hp
    exact ⟨v,(adj_edge _ _ _).mp hv,ev.symm⟩
  · intro d v hv
    have hq : view h C q (some d,label h C v) := ⟨v,(adj_edge _ _ _).mpr hv,rfl⟩
    rw [← e] at hq
    obtain ⟨u,hu,eu⟩ := hq
    exact ⟨u,(adj_edge _ _ _).mp hu,eu⟩

lemma label_input {B : Fin a → Set (Pixel g.n)} {C : Fin a → Set (Pixel h.n)}
    {p : Pixel g.n} {q : Pixel h.n} (e : label g B p = label h C q) :
    input g p = input h q := by
  have ec := congrArg Prod.fst e
  refine Prod.ext ec ?_
  funext i
  have he := congrFun (congrArg Prod.snd e) (Fin.natAdd a i)
  simp only [label,Fin.append_right] at he
  exact he

def bits (s : Sig c m A) (code : A ≃ Fin a) (g : Grid c m) (i : Fin a) : Set (Pixel g.n) :=
  {p | code (s g p) = i}

lemma decode (s : Sig c m A) (code : A ≃ Fin a)
    {B : Fin a → Set (Pixel g.n)} {p : Pixel g.n} {q : Pixel h.n}
    (e : label g B p = label h (bits s code h) q) (i : Fin a) :
    p ∈ B i ↔ code (s h q) = i := by
  have he := congrFun (congrArg Prod.snd e) (Fin.castAdd m i)
  simp only [label,Fin.append_left] at he
  exact Iff.of_eq he

lemma certificate (φ : (pixelLanguage c m).Sentence) (s : Sig c m A) (code : A ≃ Fin a)
    (hs : Forced s)
    (ht : ∀ g h, s g (origin g) = s h (origin h) → (truth φ g ↔ truth φ h))
    (g : Grid c m) (B : Fin a → Set (Pixel g.n))
    (ok : ∀ p, ∃ (h : Grid c m) (q : Pixel h.n), truth φ h ∧
      view g B p = view h (bits s code h) q) : truth φ g := by
  choose model point valid eq using ok
  let x (p : Pixel g.n) := s (model p) (point p)
  have readout (p : Pixel g.n) (h : Grid c m) (q : Pixel h.n)
      (e : label g B p = label h (bits s code h) q) : x p = s h q := by
    apply code.injective
    exact (decode s code (view_eq (eq p)).here _).mp ((decode s code e _).mpr rfl)
  have fx : x = s g := by
    apply hs
    intro p
    have M := view_eq (eq p)
    refine ⟨model p,point p,label_input M.here,rfl,?_,?_⟩
    · intro d u hu
      obtain ⟨v,hv,ev⟩ := M.forth _ _ hu
      exact ⟨v,hv,readout _ _ _ ev⟩
    · intro d v hv
      obtain ⟨u,hu,eu⟩ := M.back _ _ hv
      exact ⟨u,hu,readout _ _ _ eu⟩
  apply (ht g (model (origin g)) ?_).mpr (valid _)
  rw [← fx]
  exact congrArg (s _) (corner (g := g) (h := model (origin g)) (view_eq (eq (origin g))))

end
end PictureLocality

open PictureLocality

theorem OMA.solution : OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1.H1 := by
  classical
  intro c m _ φ
  obtain ⟨A,hA,f,L,hf,H⟩ := locality φ
  obtain ⟨S,hS,s,r,hs,hr⟩ := hf
  let _ := Fintype.ofFinite S
  let code := Fintype.equivFin S
  have ht (g h : Grid c m) (e : s g (origin g) = s h (origin h)) : truth φ g ↔ truth φ h := by
    rw [truth_iff,truth_iff]
    apply H
    refine ⟨?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    rw [← hr,← hr,e]
  refine ⟨Fintype.card S,fun v => ∃ (h : Grid c m) (q : Pixel h.n),
    truth φ h ∧ v = view h (bits s code h) q,?_⟩
  intro n hn P M
  let g : Grid c m := ⟨n,hn,P,M⟩
  constructor
  · intro h
    exact ⟨bits s code g,fun p => ⟨g,p,h,rfl⟩⟩
  · rintro ⟨B,hB⟩
    exact certificate φ s code hs ht g B hB
