import OMAStatements.S_mo_189431

namespace VolumePath
open Relation

abbrev Pt := ℕ × ℕ

def rect (w h : ℕ) (p : Pt) := p.1 ≤ w ∧ p.2 ≤ h

def near (p q : Pt) :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

def edge (p q : Pt) := near p q ∧ (p.1 = q.1 ∨ p.2 = q.2)

def inside (S : Pt → Prop) (p q : Pt) := S p ∧ S q ∧ edge p q

open scoped Classical in
noncomputable def flux (A R : Pt → Prop) (p q : Pt) : ℤ :=
  (if A p ∧ R q then 1 else 0) - (if R p ∧ A q then 1 else 0)

open scoped Classical in
lemma flux_eq {A R S : Pt → Prop} {p q : Pt}
    (hp : A p ∨ S p) (hq : A q ∨ S q)
    (dp : A p → ¬ R p) (dq : A q → ¬ R q)
    (f : R p → S q → R q) (g : R q → S p → R p) :
    flux A R p q = (if R q then 1 else 0) - (if R p then 1 else 0) := by
  unfold flux
  split_ifs <;> first | rfl | tauto

lemma telescope (F : ℕ → ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, F i 0 + F (i+1) 1 = F i 1 + F i 2) :
    (∑ i ∈ Finset.range n, F i 0) + F n 1 =
      F 0 1 + ∑ i ∈ Finset.range n, F i 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    omega

theorem crossing {w h : ℕ} (A S : Pt → Prop)
    (dis : ∀ p, S p → ¬ A p)
    (sep : ∀ p q, rect w h p → rect w h q → near p q → A p → A q ∨ S q)
    (l : ∀ y ≤ h, A (0,y))
    (r : ∀ y ≤ h, ¬ A (w,y) ∧ ¬ S (w,y)) :
    ∃ x y, S (x,0) ∧ S (y,h) ∧ ReflTransGen (inside S) (x,0) (y,h) := by
  classical
  let R := fun p => S p ∧ ∃ x, S (x,0) ∧ ReflTransGen (inside S) (x,0) p
  have step : ∀ p q, edge p q → R p → S q → R q := by
    rintro p q e ⟨s,x,t,u⟩ v
    exact ⟨v,x,t,u.tail ⟨s,v,e⟩⟩
  have dr : ∀ p, A p → ¬ R p := fun p a b => dis p b.1 a
  let F := flux A R
  have eq : ∀ p q, edge p q → (A p ∨ S p) → (A q ∨ S q) →
      F p q = (if R q then (1 : ℤ) else 0) - (if R p then 1 else 0) := by
    intro p q e hp hq
    suffices g : R q → S p → R p by
      have t := flux_eq hp hq (dr p) (dr q) (step p q e) g
      unfold F
      rw [t]
      split_ifs <;> rfl
    apply step
    unfold edge near at e ⊢
    have := @Eq.symm ℕ p.1 q.1
    have := @Eq.symm ℕ p.2 q.2
    tauto
  have square : ∀ x < w, ∀ y < h,
      F (x,y) (x+1,y) + F (x+1,y) (x+1,y+1) =
      F (x,y) (x,y+1) + F (x,y+1) (x+1,y+1) := by
    intro x hx y hy
    by_cases ha : ∃ p : Pt, (p.1 = x ∨ p.1 = x+1) ∧ (p.2 = y ∨ p.2 = y+1) ∧ A p
    · obtain ⟨p,px,py,ap⟩ := ha
      have all : ∀ q : Pt, (q.1 = x ∨ q.1 = x+1) → (q.2 = y ∨ q.2 = y+1) → A q ∨ S q := by
        intro q qx qy
        exact sep p q (by unfold rect; omega) (by unfold rect; omega) (by unfold near; omega) ap
      have a := all (x,y) (.inl rfl) (.inl rfl)
      have b := all (x+1,y) (.inr rfl) (.inl rfl)
      have c := all (x,y+1) (.inl rfl) (.inr rfl)
      have d := all (x+1,y+1) (.inr rfl) (.inr rfl)
      rw [eq _ _ (by simp [edge, near]; omega) a b, eq _ _ (by simp [edge, near]; omega) b d,
          eq _ _ (by simp [edge, near]; omega) a c, eq _ _ (by simp [edge, near]; omega) c d]
      ring
    · push Not at ha
      simp [F, flux, ha (x,y) (.inl rfl) (.inl rfl), ha (x+1,y) (.inr rfl) (.inl rfl),
        ha (x,y+1) (.inl rfl) (.inr rfl), ha (x+1,y+1) (.inr rfl) (.inr rfl)]
  let row := fun y => ∑ x ∈ Finset.range w, F (x,y) (x+1,y)
  have same : ∀ y ≤ h, row y = row 0 := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
      intro hy
      have hy' : y ≤ h := by omega
      have t := telescope (fun x i => if i = 0 then F (x,y) (x+1,y)
        else if i = 1 then F (x,y) (x,y+1) else F (x,y+1) (x+1,y+1)) w
        (fun x hx => square x hx y hy)
      have e1 : F (0,y) (0,y+1) = 0 := by
        simp [F, flux, dr _ (l y hy'), dr _ (l _ hy)]
      have e2 : F (w,y) (w,y+1) = 0 := by
        simp [F, flux, (r y hy').1, (r _ hy).1]
      simp only [↓reduceIte, one_ne_zero, Nat.reduceEqDiff, e1, e2, add_zero, zero_add] at t
      exact t.symm.trans (ih hy')
  have bot : ∀ x < w, F (x,0) (x+1,0) =
      (if A (x,0) then (1 : ℤ) else 0) - (if A (x+1,0) then 1 else 0) := by
    intro x hx
    have iffR : ∀ z, R (z,0) ↔ S (z,0) :=
        fun z => ⟨And.left, fun s => ⟨s,z,s,.refl⟩⟩
    have a := sep (x,0) (x+1,0) (by simp [rect]; omega) (by simp [rect]; omega)
      (by simp [near]; omega)
    have b := sep (x+1,0) (x,0) (by simp [rect]; omega) (by simp [rect]; omega)
      (by simp [near]; omega)
    simp only [F, flux, iffR]
    have := dis (x,0)
    have := dis (x+1,0)
    split_ifs <;> first | rfl | tauto

  have one : row 0 = 1 := by
    unfold row
    rw [Finset.sum_congr rfl (fun i hi => bot i (Finset.mem_range.mp hi)), Finset.sum_range_sub']
    simp only [ l 0 (Nat.zero_le _), (r 0 (Nat.zero_le _)).1,
      ↓reduceIte, sub_zero]
  by_contra! bad
  have top : ∀ y, ¬ R (y,h) := by
    rintro y ⟨s,x,t,u⟩
    exact bad x y t s u
  have zero : row h = 0 := by simp [row,F,flux,top]
  have := same h le_rfl
  omega

end VolumePath

namespace VolumePath
open Relation Finset

inductive Route {α : Type} [DecidableEq α] (E : α → α → Prop) (a : α) : α → Finset α → Prop
  | start : Route E a a {a}
  | snoc {b c s} : Route E a b s → E b c → c ∉ s → Route E a c (insert c s)

variable {α : Type} [DecidableEq α] {E : α → α → Prop} {a b c : α} {s : Finset α}

lemma Route.last (r : Route E a b s) : b ∈ s := by
  induction r with
  | start => simp
  | snoc => simp

lemma Route.cut (r : Route E a b s) (h : c ∈ s) :
    ∃ t ⊆ s, Route E a c t := by
  classical
  induction r with
  | start =>
    rw [mem_singleton] at h
    subst c
    exact ⟨_,Subset.rfl,.start⟩
  | @snoc x y u r e m ih =>
    rcases mem_insert.mp h with rfl | h
    · exact ⟨_,Subset.rfl,r.snoc e m⟩
    obtain ⟨t,ht,rt⟩ := ih h
    exact ⟨t,ht.trans (subset_insert _ _),rt⟩

lemma Route.more (r : Route E a b s) (e : E b c) :
    ∃ t, Route E a c t ∧ ∀ x ∈ t, x = c ∨ x ∈ s := by
  classical
  by_cases m : c ∈ s
  · obtain ⟨t,h,r'⟩ := r.cut m
    exact ⟨t,r',fun _ i => Or.inr (h i)⟩
  exact ⟨_,r.snoc e m,fun _ i => mem_insert.mp i⟩

lemma route_of_reach (r : ReflTransGen E a b) : ∃ s, Route E a b s := by
  induction r with
  | refl => exact ⟨_,.start⟩
  | tail _ e ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht,_⟩ := hs.more e
    exact ⟨t,ht⟩

lemma Route.enumerate (r : Route E a b s) :
    ∃ (n : ℕ) (f : ℕ → α), s.card = n+1 ∧ f 0 = a ∧ f n = b ∧
      (∀ i ≤ n, f i ∈ s) ∧ (∀ i < n, E (f i) (f (i+1))) ∧
      ∀ i j, i < j → j ≤ n → f i ≠ f j := by
  classical
  induction r with
  | start => exact ⟨0,fun _ => a,by simp,rfl,rfl,by simp,by simp,by intros; omega⟩
  | @snoc x y u r e m ih =>
    obtain ⟨n,f,card,start,stop,mem,adj,inj⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then f i else y, by rw [card_insert_of_notMem m,card],
      by simpa using start, by simp,?_,?_,?_⟩
    · intro i _
      dsimp only
      split
      · exact mem_insert_of_mem (mem i (by omega))
      · simp
    · intro i hi
      dsimp only
      rw [if_pos (by omega)]
      split
      · exact adj i (by omega)
      · have : i = n := by omega
        rwa [this,stop]
    · intro i j ij hj
      dsimp only
      rw [if_pos (by omega)]
      split
      · exact inj i j ij (by omega)
      · intro eq
        exact m (eq ▸ mem i (by omega) : y ∈ u)

lemma Route.invariant (r : Route E a b s) (P : α → Prop) (ha : P a)
    (step : ∀ x y, E x y → P y) : ∀ z ∈ s, P z := by
  classical
  induction r with
  | start => simpa
  | snoc _ e _ ih =>
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact step _ _ e
    exact ih z hz

lemma Route.span (r : Route E a b s) (X : α → ℕ)
    (step : ∀ x y, E x y → X y ≤ X x + 1) : X b + 1 ≤ X a + s.card := by
  classical
  induction r with
  | start => simp
  | snoc _ e m ih =>
    rw [card_insert_of_notMem m]
    have := step _ _ e
    omega

end VolumePath

namespace VolumePath

lemma hits {f : ℕ → ℕ} {n : ℕ} (lo : f 0 = 0)
    (step : ∀ i < n, f (i+1) ≤ f i + 1) (k : ℕ) (hi : k ≤ f n) :
    ∃ i ≤ n, f i = k := by
  induction n with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases a : k ≤ f n
    · obtain ⟨i,h,e⟩ := ih (fun j hj => step j (by omega)) a
      exact ⟨i,by omega,e⟩
    have := step n (by omega)
    exact ⟨_,le_rfl,by omega⟩

lemma gateLength {X Y : ℕ → ℕ} {n b m : ℕ} (lo : Y 0 = 0)
    (step : ∀ i < n, Y (i+1) ≤ Y i + 1)
    (dx : ∀ i < n, X (i+1) ≤ X i + 1)
    (left : ∀ i ≤ n, Y i % 8 = 0 → X i ≤ b+2)
    (right : ∀ i ≤ n, Y i % 8 = 4 → 2*b+2 < X i)
    (hi : 8*m ≤ Y n) : m*b ≤ n := by
  suffices h : ∀ j ≤ n, 8*m ≤ Y j → m*b ≤ j from h n le_rfl hi
  clear hi
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hj hy
    obtain ⟨k,hk,yk⟩ := hits lo (n := j) (fun i h => step i (by omega)) (8*m+4) (by omega)
    obtain ⟨l,hl,yl⟩ := hits lo (n := k) (fun i h => step i (by omega)) (8*m) (by omega)
    have h1 := ih l (by omega) (by omega)
    have h2 := left l (by omega) (by omega)
    have h3 := right k (by omega) (by omega)
    have d : ∀ t ≤ n, l ≤ t → X t + l ≤ X l + t := by
      intro t
      induction t with
      | zero =>
        intro _ h
        have : l = 0 := by omega
        simp [this]
      | succ t ht =>
        intro ht' h
        by_cases eq : l = t+1
        · simp [eq]
        have := ht (by omega) (by omega)
        have := dx t ht'
        omega
    have := d k (by omega) hl
    rw [Nat.succ_mul]
    omega

structure Gauge (w h : ℕ) (G : Pt → Prop) (X : Pt → ℕ) : Prop where
  step : ∀ p q, rect w h p → rect w h q → near p q → X q ≤ X p + 1
  flat : ∀ p q, rect w h p → rect w h q → near p q → ¬ G p → ¬ G q → X p = X q

lemma near_rev {p q : Pt} (e : near p q) : near q p :=
  ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩

def Snake (w h k : ℕ) (G : Pt → Prop) :=
  ∃ (n : ℕ) (f : ℕ → Pt), k ≤ n ∧ (∀ i ≤ n, rect w h (f i) ∧ G (f i)) ∧
    (∀ i < n, edge (f i) (f (i+1))) ∧ ∀ i j, i < j → j ≤ n → f i ≠ f j

theorem snake {w h b m : ℕ} {G : Pt → Prop} {X Y : Pt → ℕ}
    (gx : Gauge w h G X) (gy : Gauge w h G Y)
    (left : ∀ y ≤ h, X (0,y) = 0) (right : ∀ y ≤ h, 2*b+5 ≤ X (w,y))
    (bot : ∀ x ≤ w, Y (x,0) = 0) (top : ∀ x ≤ w, 8*m ≤ Y (x,h)) :
    Snake w h (m*b) G := by
  let A := fun p => X p ≤ b ∨ (Y p % 8 = 4 ∧ X p ≤ 2*b+2) ∨
    (¬ G p ∧ (X p ≤ b+1 ∨ (3 ≤ Y p % 8 ∧ Y p % 8 ≤ 5 ∧ X p ≤ 2*b+3)))
  let S := fun q => rect w h q ∧ ¬ A q ∧ ∃ p, rect w h p ∧ near p q ∧ A p
  have good : ∀ q, S q → G q := by
    rintro q ⟨rq,nq,p,rp,e,ap⟩
    by_contra ng
    apply nq
    right; right
    refine ⟨ng,?_⟩
    have a := gx.step p q rp rq e
    have c := gy.step p q rp rq e
    have d := gy.step q p rq rp (near_rev e)
    rcases ap with u | u | ⟨np,u⟩
    · left; omega
    · right; omega
    · rwa [← gx.flat p q rp rq e np ng, ← gy.flat p q rp rq e np ng]
  have r : ∀ y ≤ h, ¬ A (w,y) ∧ ¬ S (w,y) := by
    intro y hy
    have t := right y hy
    constructor
    · unfold A; omega
    · rintro ⟨rq,_,p,rp,e,ap⟩
      have := gx.step _ _ rp rq e
      unfold A at ap
      omega
  obtain ⟨x,y,sx,sy,c⟩ := crossing A S (fun _ s => s.2.1)
    (fun p q rp rq e ap => or_iff_not_imp_left.mpr fun n => ⟨rq,n,p,rp,e,ap⟩)
    (fun z hz => Or.inl (by rw [left z hz]; omega)) r
  obtain ⟨s,rs⟩ := route_of_reach c
  obtain ⟨n,f,_,f0,fn,mem,adj,inj⟩ := rs.enumerate
  have sf := fun i hi => rs.invariant S sx (fun _ _ e => e.2.1) (f i) (mem i hi)
  refine ⟨n,f,?_,fun i hi => ⟨(sf i hi).1,good _ (sf i hi)⟩,
    fun i hi => (adj i hi).2.2,inj⟩
  apply gateLength (X := X ∘ f) (Y := Y ∘ f)
  · simpa [f0] using bot x sx.1.1
  · intro i hi
    have e := adj i hi
    exact gy.step _ _ e.1.1 e.2.1.1 e.2.2.1
  · intro i hi
    have e := adj i hi
    exact gx.step _ _ e.1.1 e.2.1.1 e.2.2.1
  · intro i hi
    simp only [Function.comp_apply]
    obtain ⟨rq,_,p,rp,e,ap⟩ := sf i hi
    have := gx.step _ _ rp rq e
    have := gy.step _ _ rp rq e
    have := gy.step _ _ rq rp (near_rev e)
    unfold A at ap
    omega
  · intro i hi t
    exact Nat.lt_of_not_ge (fun u => (sf i hi).2.1 (.inr (.inl ⟨t,u⟩)))
  · simpa [fn] using top y sy.1.1

end VolumePath

namespace VolumePath
open Finset

def king (w h : ℕ) (p q : Pt) := rect w h p ∧ rect w h q ∧ near p q

open scoped Classical in
def Dense (w h t : ℕ) (G : Pt → Prop) :=
  ∀ a p s, rect w h a → Route (king w h) a p s → t < s.card →
    s.card ≤ 2 * (s.filter G).card

theorem getGauge {w h t : ℕ} {G : Pt → Prop} (dense : Dense w h t G)
    (U : Pt → ℕ) (lip : ∀ p q, near p q → U q ≤ U p + 1)
    (k : ℕ) :
    ∃ X, Gauge w h G X ∧ (∀ p, rect w h p → U p = 0 → X p = 0) ∧
      (∀ p, rect w h p → t ≤ U p → 2*k+1 ≤ U p → k ≤ X p) := by
  classical
  let P := fun (p : Pt) (i : ℕ) => i = k ∨ ∃ a s, U a = 0 ∧ rect w h a ∧
    Route (king w h) a p s ∧ (s.filter G).card ≤ i+1
  have ex : ∀ p, ∃ i, P p i := fun _ => ⟨k,.inl rfl⟩
  let X := fun p => Nat.find (ex p)
  have hs : ∀ p, P p (X p) := fun p => Nat.find_spec (ex p)
  have le : ∀ p i, P p i → X p ≤ i := fun p _ => Nat.find_min' (ex p)
  have move : ∀ p q, rect w h p → rect w h q → near p q →
      X q ≤ X p + if G q then 1 else 0 := by
    intro p q rp rq pq
    rcases hs p with hk | ⟨a,s,ua,ra,r,c⟩
    · have := le q k (.inl rfl)
      omega
    obtain ⟨u,ru,su⟩ := r.more (c := q) ⟨rp,rq,pq⟩
    apply le
    right
    refine ⟨a,u,ua,ra,ru,?_⟩
    have sub : u.filter G ⊆ (insert q s).filter G :=
      filter_subset_filter G fun x hx => mem_insert.mpr (su x hx)
    apply (card_le_card sub).trans
    rw [filter_insert]
    split
    · have := card_insert_le q (s.filter G)
      omega
    · omega
  refine ⟨X,⟨?_,?_⟩,?_,?_⟩
  · intro p q rp rq e
    have := move p q rp rq e
    split at this <;> omega
  · intro p q rp rq e np nq
    have a := move p q rp rq e
    have b := move q p rq rp (near_rev e)
    simp only [if_neg np,if_neg nq,add_zero] at a b
    exact le_antisymm b a
  · intro p rp up
    apply Nat.eq_zero_of_le_zero
    apply le
    exact .inr ⟨p,{p},up,rp,.start,(card_filter_le _ _).trans (by simp)⟩
  · intro p _ ht hk
    rcases hs p with e | ⟨a,s,ua,ra,r,c⟩
    · omega
    have span := r.span U (fun p q e => lip p q e.2.2)
    have := dense _ _ _ ra r (by omega)
    omega

theorem dense_snake {w h t b m : ℕ} {G : Pt → Prop} (dense : Dense w h t G)
    (tw : t ≤ w) (th : t ≤ h) (bw : 4*b+11 ≤ w) (mh : 16*m+1 ≤ h) :
    Snake w h (m*b) G := by
  obtain ⟨X,gx,l,r⟩ := getGauge dense Prod.fst (fun _ _ e => e.2.1) (2*b+5)
  obtain ⟨Y,gy,d,u⟩ := getGauge dense Prod.snd (fun _ _ e => e.2.2.2) (8*m)
  exact snake gx gy (fun y hy => l _ ⟨Nat.zero_le _,hy⟩ rfl)
    (fun y hy => r (w,y) ⟨le_rfl,hy⟩ tw (by dsimp; omega))
    (fun x hx => d _ ⟨hx,Nat.zero_le _⟩ rfl)
    (fun x hx => u (x,h) ⟨hx,le_rfl⟩ th (by dsimp; omega))

end VolumePath

namespace VolumePath
open Finset

def box (w h : ℕ) := range (w+1) ×ˢ range (h+1)
lemma mem_box {w h : ℕ} {p : Pt} : p ∈ box w h ↔ rect w h p := by
  simp [box,rect]

def nextPts (p : Pt) := Icc (p.1-1) (p.1+1) ×ˢ Icc (p.2-1) (p.2+1)

lemma next_card (p : Pt) : (nextPts p).card ≤ 9 := by
  rw [nextPts,card_product,Nat.card_Icc,Nat.card_Icc]
  exact Nat.mul_le_mul (show p.1+1+1-(p.1-1) ≤ 3 by omega)
    (show p.2+1+1-(p.2-1) ≤ 3 by omega)

def tracks (w h : ℕ) : ℕ → Finset (Pt × Finset Pt)
  | 0 => (box w h).image fun p => (p,{p})
  | n+1 => (tracks w h n).biUnion fun z =>
    (nextPts z.1).image fun q => (q, insert q z.2)

lemma tracks_card (w h n : ℕ) :
    (tracks w h n).card ≤ (w+1)*(h+1)*9^n := by
  induction n with
  | zero =>
    rw [tracks,pow_zero,mul_one]
    exact card_image_le.trans (by simp [box])
  | succ n ih =>
    rw [tracks,pow_succ,← mul_assoc]
    exact (card_biUnion_le_card_mul _ _ 9 (fun z _ =>
      card_image_le.trans (next_card z.1))).trans (Nat.mul_le_mul_right _ ih)

lemma tracks_mem {w h : ℕ} {a p : Pt} {s : Finset Pt}
    {E : Pt → Pt → Prop} (e : ∀ x y, E x y → near x y)
    (ha : rect w h a) (r : Route E a p s) :
    ∃ n, s.card = n+1 ∧ (p,s) ∈ tracks w h n := by
  induction r with
  | start => exact ⟨0,by simp,by rw [tracks]; exact mem_image_of_mem _ (mem_box.mpr ha)⟩
  | @snoc x y u _ xy m ih =>
    obtain ⟨n,c,t⟩ := ih
    have b : y ∈ nextPts x := by
      have := e x y xy
      unfold near at this
      simp only [nextPts,mem_product,mem_Icc]
      omega
    refine ⟨n+1,by rw [card_insert_of_notMem m,c],?_⟩
    rw [tracks]
    exact mem_biUnion.mpr ⟨(x,u),t,mem_image.mpr ⟨y,b,rfl⟩⟩

def marks (w h n : ℕ) : Finset (Finset Pt) :=
  (tracks w h n).biUnion fun z => if z.2.card = n+1 then z.2.powerset else ∅

lemma marks_card (w h n : ℕ) : (marks w h n).card ≤ (w+1)*(h+1)*9^n*2^(n+1) := by
  apply le_trans _ (Nat.mul_le_mul_right (2^(n+1)) (tracks_card w h n))
  apply card_biUnion_le_card_mul
  intro z _
  split
  · rename_i e
    rw [card_powerset,e]
  · simp

end VolumePath

namespace VolumePath
open Finset MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → Pt → Prop)

def Rare (w h : ℕ) : Prop :=
  ∀ s : Finset Pt, s ⊆ box w h →
    μ.real {ω | ∀ p ∈ s, ¬ G ω p} ≤ ((1/36 : ℝ)^2)^s.card

def obstruction (w h n : ℕ) : Set Ω :=
  ⋃ s ∈ marks w h n, {ω | s ⊆ box w h ∧ n ≤ 2*s.card ∧ ∀ p ∈ s, ¬ G ω p}

omit [MeasurableSpace Ω] in
lemma obstacle {w h t : ℕ} {ω : Ω} (bad : ¬ Dense w h t (G ω)) :
    ∃ n, t ≤ n ∧ n < (box w h).card ∧ ω ∈ obstruction G w h n := by
  classical
  unfold Dense at bad
  push Not at bad
  obtain ⟨a,p,s,ha,r,ts,c⟩ := bad
  obtain ⟨n,cn,mem⟩ := tracks_mem (fun _ _ e => e.2.2) ha r
  have sub : s ⊆ box w h := fun z hz =>
    mem_box.mpr (r.invariant _ ha (fun _ _ e => e.2.1) z hz)
  have := card_le_card sub
  let u := s.filter fun x => ¬ G ω x
  have sum : (s.filter (G ω)).card + u.card = s.card :=
    card_filter_add_card_filter_not (G ω)
  have mu : u ∈ marks w h n := by
    apply mem_biUnion.mpr
    refine ⟨(p,s),mem,?_⟩
    simp only [cn,↓reduceIte,mem_powerset]
    exact filter_subset _ _
  exact ⟨n,by omega,by omega,Set.mem_iUnion₂.mpr ⟨u,mu,(filter_subset _ _).trans sub,
    by omega,fun _ i => (mem_filter.mp i).2⟩⟩

lemma obstruction_est {w h : ℕ} (rare : Rare μ G w h) (n : ℕ) :
    μ.real (obstruction G w h n) ≤
      ((w:ℝ)+1)*(h+1)*2*(1/2)^n := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans (b := ∑ _s ∈ marks w h n, (1/36 : ℝ)^n)
  · apply sum_le_sum
    intro s _
    by_cases ok : s ⊆ box w h ∧ n ≤ 2*s.card
    · apply (measureReal_mono (μ := μ) (s₂ := {ω | ∀ p ∈ s, ¬ G ω p})
        (fun _ h => h.2.2)).trans
      apply (rare s ok.1).trans
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ok.2
    · have empty : {ω | s ⊆ box w h ∧ n ≤ 2*s.card ∧ ∀ p ∈ s, ¬ G ω p} = ∅ := by
        ext; simp; tauto
      rw [empty,measureReal_empty]
      positivity
  rw [sum_const,nsmul_eq_mul]
  have mc : ((marks w h n).card : ℝ) ≤ ((w:ℝ)+1)*(h+1)*9^n*2^(n+1) := by
    exact_mod_cast marks_card w h n
  apply (mul_le_mul_of_nonneg_right mc (show 0 ≤ (1/36 : ℝ)^n by positivity)).trans
  rw [pow_succ,show (1/2:ℝ) = 9*2*(1/36) by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

lemma half_sum (m : ℕ) : ∑ i ∈ range m, (1/2:ℝ)^i ≤ 2 := by
  have e : (∑ i ∈ range m, (1/2:ℝ)^i) + 2*(1/2)^m = 2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith [show (0:ℝ) ≤ (1/2)^m by positivity]

theorem peierls {w h t b m : ℕ} (rare : Rare μ G w h)
    (tw : t ≤ w) (th : t ≤ h) (bw : 4*b+11 ≤ w) (mh : 16*m+1 ≤ h) :
    μ.real {ω | ¬ Snake w h (m*b) (G ω)} ≤
      ((w:ℝ)+1)*(h+1)*4*(1/2)^t := by
  let B := fun i => obstruction G w h (t+i)
  let N := (box w h).card
  have sub : {ω | ¬ Snake w h (m*b) (G ω)} ⊆ ⋃ i ∈ range N, B i := by
    intro ω hω
    obtain ⟨n,tn,cn,mem⟩ := obstacle G (ω := ω) (t := t) (w := w) (h := h)
      (fun d => hω (dense_snake d tw th bw mh))
    refine Set.mem_iUnion₂.mpr ⟨n-t,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) cn),?_⟩
    simpa [B,Nat.add_sub_of_le tn] using mem
  apply (measureReal_mono sub (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  let C := ((w:ℝ)+1)*(h+1)*2*(1/2)^t
  apply le_trans (b := ∑ i ∈ range N, C*(1/2)^i)
  · apply sum_le_sum
    intro i _
    simpa [C,B,pow_add,mul_assoc] using obstruction_est μ G rare (t+i)
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (half_sum N) (show 0 ≤ C by unfold C; positivity)).trans
  unfold C
  exact le_of_eq (by ring)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431

def cell {d : ℕ} (n : ℕ) (v : Vertex d) := ∀ i, 0 ≤ v i ∧ v i < (n : ℤ)

def latticeStep {d : ℕ} (x y : Vertex d) :=
  ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1

lemma flipNext {d : ℕ} {x y : Vertex d} (e : latticeStep x y) : latticeStep y x := by
  obtain ⟨i,h⟩ := e
  exact ⟨i,h.symm⟩

def joinV {d : ℕ} (x : ℕ) (v : Vertex d) : Vertex (d+1) := Fin.cons (x : ℤ) v

lemma join_inj {d : ℕ} {x y : ℕ} {v u : Vertex d} (e : joinV x v = joinV y u) :
    x = y ∧ v = u := by
  constructor
  · simpa [joinV] using congrFun e 0
  · funext i
    simpa [joinV] using congrFun e i.succ

lemma join_cell {d x n : ℕ} {v : Vertex d} (hx : x < n) (hv : cell n v) :
    cell n (joinV x v) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [joinV,hx]
  | succ i => simpa [joinV] using hv i

lemma join_step {d : ℕ} (x : ℕ) (v : Vertex d) :
    latticeStep (joinV x v) (joinV (x+1) v) := by
  refine ⟨0,.inl ?_⟩
  funext i
  cases i using Fin.cases <;> simp [joinV]

lemma join_eq {d : ℕ} (x : ℕ) (v : Vertex d) (i : Fin d) :
    joinV x (v + Pi.single i 1) = joinV x v + Pi.single i.succ 1 := by
  funext j
  cases j using Fin.cases <;> simp [joinV,Pi.single_apply]

lemma join_tail {d : ℕ} (x : ℕ) {v u : Vertex d} (h : latticeStep v u) :
    latticeStep (joinV x v) (joinV x u) := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact ⟨i.succ,.inl (join_eq _ _ _)⟩
  exact ⟨i.succ,.inr (join_eq _ _ _)⟩

def zig (n i : ℕ) := if i/n % 2 = 0 then i%n else n-1-i%n

lemma div_cases {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((i+1)/n = i/n ∧ (zig n (i+1) = zig n i + 1 ∨ zig n i = zig n (i+1) + 1)) ∨
    ((i+1)/n = i/n+1 ∧ zig n (i+1) = zig n i) := by
  have a := Nat.div_add_mod i n
  have b := Nat.div_add_mod (i+1) n
  have u := Nat.mod_lt i hn
  have v := Nat.mod_lt (i+1) hn
  have l : i/n ≤ (i+1)/n := Nat.div_le_div_right (by omega)
  by_cases h : (i+1)/n = i/n
  · left
    refine ⟨h,?_⟩
    rw [h] at b
    unfold zig
    rw [h]
    split <;> omega
  have e : (i+1)/n = i/n+1 := by
    by_contra! bad
    have := Nat.mul_le_mul_left n (show i/n+2 ≤ (i+1)/n by omega)
    rw [Nat.mul_add,Nat.mul_two] at this
    omega
  right
  refine ⟨e,?_⟩
  rw [e,Nat.mul_succ] at b
  unfold zig
  rw [e]
  split_ifs <;> omega

theorem line (d n : ℕ) (hn : 0 < n) :
    ∃ f : ℕ → Vertex d, (∀ i < n^d, cell n (f i)) ∧
      (∀ i j, i < n^d → j < n^d → f i = f j → i = j) ∧
      (∀ i, i+1 < n^d → latticeStep (f i) (f (i+1))) := by
  induction d with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun _ => 0,fun _ _ i => Fin.elim0 i,by intros; omega,by intros; omega⟩
  | succ d ih =>
    obtain ⟨f,c,inj,adj⟩ := ih
    rw [pow_succ]
    have div : ∀ i < n^d*n, i/n < n^d := fun _ hi => (Nat.div_lt_iff_lt_mul hn).mpr hi
    refine ⟨fun i => joinV (zig n i) (f (i/n)),?_,?_,?_⟩
    · intro i hi
      apply join_cell _ (c _ (div i hi))
      have := Nat.mod_lt i hn
      unfold zig
      split <;> omega
    · intro i j hi hj e
      obtain ⟨z,g⟩ := join_inj e
      have h := inj _ _ (div i hi) (div j hj) g
      have a := Nat.div_add_mod i n
      have b := Nat.div_add_mod j n
      have := Nat.mod_lt i hn
      have := Nat.mod_lt j hn
      unfold zig at z
      rw [h] at z a
      split at z <;> omega
    · intro i hi
      dsimp only
      rcases div_cases hn i with ⟨h,e⟩ | ⟨h,e⟩
      · rw [h]
        rcases e with e|e
        · rw [e]; exact join_step _ _
        rw [e]; exact flipNext (join_step _ _)
      · rw [h,e]
        exact join_tail _ (adj _ (h ▸ div _ hi))

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset

def SitePath {d : ℕ} (n k : ℕ) (S : Vertex d → Prop) :=
  ∃ (l : ℕ) (f : ℕ → Vertex d), k ≤ l ∧ (∀ i ≤ l, cell n (f i) ∧ S (f i)) ∧
    (∀ i < l, latticeStep (f i) (f (i+1))) ∧ ∀ i j, i < j → j ≤ l → f i ≠ f j

lemma flatten {d n : ℕ} (hn : 0 < n) :
    ∃ F : Pt → Vertex (d+1), (∀ p, rect (n-1) (n^d-1) p → cell n (F p)) ∧
    (∀ p q, rect (n-1) (n^d-1) p → rect (n-1) (n^d-1) q → F p = F q → p = q) ∧
    (∀ p q, p ≠ q → rect (n-1) (n^d-1) p → rect (n-1) (n^d-1) q →
      edge p q → latticeStep (F p) (F q)) := by
  obtain ⟨f,c,j,a⟩ := line d n hn
  have hp := pow_pos hn d
  refine ⟨fun p => joinV p.1 (f p.2),?_,?_,?_⟩
  · rintro p ⟨x,y⟩
    exact join_cell (by omega) (c _ (by omega))
  · rintro p q ⟨_,y⟩ ⟨_,v⟩ e
    obtain ⟨x,g⟩ := join_inj e
    exact Prod.ext x (j _ _ (by omega) (by omega) g)
  · rintro ⟨x,y⟩ ⟨u,v⟩ ne r s e
    simp only [rect,edge,near,ne_eq,Prod.mk.injEq] at ne r s e
    dsimp only
    rcases e.2 with rfl | rfl
    · apply join_tail
      rcases (show v = y+1 ∨ y = v+1 by omega) with rfl|rfl
      · exact a _ (by omega)
      exact flipNext (a _ (by omega))
    · rcases (show u = x+1 ∨ x = u+1 by omega) with rfl|rfl
      · exact join_step _ _
      exact flipNext (join_step _ _)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (S : Ω → Vertex d → Prop)

def RareSites (n : ℕ) : Prop :=
  ∀ s : Finset (Vertex d), (∀ v ∈ s, cell n v) →
    μ.real {ω | ∀ v ∈ s, ¬ S ω v} ≤ ((1/36 : ℝ)^2)^s.card

theorem site_bound (hd : 2 ≤ d) {k : ℕ} (hk : 0 < k) (rare : RareSites μ S (32*k)) :
    μ.real {ω | ¬ SitePath (32*k) (k^d) (S ω)} ≤ (32*(k:ℝ))^d*4*(1/2)^k := by
  cases d with
  | zero => omega
  | succ d =>
    let n := 32*k
    have hn : 0 < n := by unfold n; omega
    have hp := pow_pos hn d
    obtain ⟨F,c,j,a⟩ := flatten (d := d) hn
    let G := fun ω p => S ω (F p)
    have rr : Rare μ G (n-1) (n^d-1) := by
      intro s hs
      have inj : Set.InjOn F ↑s := fun p x q y => j p q (mem_box.mp (hs x)) (mem_box.mp (hs y))
      have z := rare (s.image F) (by
        intro v hv
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        exact c _ (mem_box.mp (hs hp)))
      rw [card_image_of_injOn inj] at z
      apply le_trans _ z
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro ω h v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact h p hp
    have hh : 32*k^d ≤ n^d := by
      unfold n
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 32)
    have hk' := Nat.le_self_pow (show d ≠ 0 by omega) k
    have est := peierls μ G (t := k) (b := k) (m := k^d) rr (by unfold n; omega)
      (by omega) (by unfold n; omega) (by omega)
    have nw : ((n-1 : ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    have nh : ((n^d-1 : ℕ):ℝ)+1 = (n:ℝ)^d := by exact_mod_cast Nat.sub_add_cancel hp
    rw [nw,nh,← pow_succ'] at est
    have en : (n:ℝ) = 32*k := by unfold n; push_cast; rfl
    rw [en] at est
    apply le_trans _ est
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω h
    rintro ⟨l,f,len,m,e,u⟩
    apply h
    have r := fun i hi => (m i hi).1
    refine ⟨l,F ∘ f,by rwa [pow_succ],fun i hi => ⟨c _ (r i hi),(m i hi).2⟩,
      fun i hi => a _ _ (u i (i+1) (by omega) hi) (r _ (by omega)) (r _ hi) (e i hi),?_⟩
    exact fun i j' lt hj eq => u i j' lt hj (j _ _ (r i (by omega)) (r j' hj) eq)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Relation

variable {d : ℕ}

def link (ω : Configuration d) (N : ℕ) (owner : Vertex d → Vertex d)
    (u v x y : Vertex d) :=
  OpenAdjacent ω x y ∧ cell N x ∧ cell N y ∧
    (owner x = u ∨ owner x = v) ∧ (owner y = u ∨ owner y = v)

def Blocks (ω : Configuration d) (n N : ℕ) (G : Vertex d → Prop) :=
  ∃ owner rep : Vertex d → Vertex d,
    (∀ u, cell n u → G u → owner (rep u) = u ∧ cell N (rep u)) ∧
    ∀ u v, cell n u → G u → cell n v → G v → latticeStep u v →
      ReflTransGen (link ω N owner u v) (rep u) (rep v)

lemma ranked_path {ω : Configuration d} {N k : ℕ} {x y : Vertex d}
    {E : Vertex d → Vertex d → Prop} (T : Vertex d → ℕ)
    (step : ∀ u v, E u v → OpenAdjacent ω u v ∧ cell N v ∧ T v ≤ T u + 1)
    (cx : cell N x) (tx : T x = 0) (ty : k ≤ T y)
    (r : ReflTransGen E x y) {n : ℕ} (hn : N ≤ n)
    {a : ℝ} (ha : a * (n:ℝ)^d ≤ k) : HasLongPath ω n a := by
  obtain ⟨s,rs⟩ := route_of_reach r
  have span := rs.span T (fun u v e => (step u v e).2.2)
  have c := rs.invariant _ cx (fun u v e => (step u v e).2.1)
  obtain ⟨l,f,card,_,_,mem,adj,inj⟩ := rs.enumerate
  refine ⟨l,fun i => f i.val,ha.trans (by exact_mod_cast (show k ≤ l by omega)),?_,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (inj _ _ h (by omega) eq).elim
    · exact h
    exact (inj _ _ h (by omega) eq.symm).elim
  · intro j i
    obtain ⟨u,v⟩ := c _ (mem j.val (by omega)) i
    exact ⟨u,by dsimp only; omega⟩
  · intro j
    exact (step _ _ (adj j.val j.isLt)).1

theorem lift_blocks {ω : Configuration d} {m N n k : ℕ} {a : ℝ} {G : Vertex d → Prop}
    (blocks : Blocks ω m N G) (path : SitePath m k G) (hn : N ≤ n)
    (ha : a * (n:ℝ)^d ≤ k) : HasLongPath ω n a := by
  classical
  obtain ⟨owner,rep,own,join⟩ := blocks
  obtain ⟨l,f,len,c,e,inj⟩ := path
  let g := fun i : Fin (l+1) => f i.val
  have gi : Function.Injective g := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (inj _ _ h (by omega) eq).elim
    · exact h
    exact (inj _ _ h (by omega) eq.symm).elim
  let T := fun x => (Function.invFun g (owner x)).val
  have val : ∀ x i, i ≤ l → owner x = f i → T x = i := by
    intro x i hi h
    unfold T
    rw [h,show f i = g ⟨i,by omega⟩ from rfl,Function.leftInverse_invFun gi _]
  let E := fun x y => OpenAdjacent ω x y ∧ cell N y ∧ T y ≤ T x + 1
  have chain : ∀ i ≤ l, ReflTransGen E (rep (f 0)) (rep (f i)) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro hi
      have il : i ≤ l := by omega
      apply (ih il).trans
      have r := join _ _ (c i il).1 (c i il).2 (c _ hi).1 (c _ hi).2 (e i hi)
      refine ReflTransGen.mono ?_ _ _ r
      rintro x y ⟨op,_,cy,hx,hy⟩
      refine ⟨op,cy,?_⟩
      have vx := hx.imp (val x i il) (val x _ hi)
      have vy := hy.imp (val y i il) (val y _ hi)
      omega
  have first := own _ (c 0 (Nat.zero_le _)).1 (c 0 (Nat.zero_le _)).2
  have last := own _ (c l le_rfl).1 (c l le_rfl).2
  exact ranked_path T (fun _ _ h => h) first.2 (val _ 0 (Nat.zero_le _) first.1)
    (len.trans_eq (val _ l le_rfl last.1).symm) (chain l le_rfl) hn ha

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Filter
open scoped Topology

abbrev Param := Set.Icc (0:ℝ) 1

lemma law_prob (d : ℕ) (p : Param) : IsProbabilityMeasure (law d p) := by
  unfold law
  infer_instance

def Goal (d : ℕ) (p : Param) :=
  ∃ a : ℝ, 0 < a ∧ Tendsto (fun n : ℕ => law d p {ω | HasLongPath ω n a}) atTop (𝓝 1)

def BlockInput (d : ℕ) (p : Param) :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ G : Configuration d → Vertex d → Prop,
    RareSites (law d p) G (32*k) ∧ ∀ ω, Blocks ω (32*k) (C*k) (G ω)

lemma site_error (d : ℕ) :
    Tendsto (fun k : ℕ => (32*(k:ℝ))^d*4*(1/2)^k) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul ((32:ℝ)^d*4)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards with k
  rw [mul_pow]
  ring

lemma prob_limit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (e : ℕ → ℝ) (t : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, μ.real (A n)ᶜ ≤ e n) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 1) := by
  have lo : ∀ᶠ n in atTop, 1 - e n ≤ μ.real (A n) := by
    filter_upwards [h] with n hn
    have u := measureReal_union_le (μ := μ) (A n) (A n)ᶜ
    rw [Set.union_compl_self] at u
    have v : μ.real Set.univ = 1 := by simp [Measure.real]
    linarith
  have l := t.const_sub 1
  rw [sub_zero] at l
  have z : Tendsto (fun n => μ.real (A n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds lo
      (Eventually.of_forall fun _ => measureReal_le_one)
  simpa only [ofReal_measureReal (measure_ne_top μ _),ENNReal.ofReal_one] using
    ENNReal.tendsto_ofReal z

lemma scaling {C n d : ℕ} (hc : 0 < C) (hk : 0 < n/C) :
    (1/(2*(C:ℝ)))^d * (n:ℝ)^d ≤ ((n/C)^d : ℕ) := by
  have u := Nat.mod_lt n hc
  have v := Nat.div_add_mod n C
  have m : C ≤ C*(n/C) := by simpa using Nat.mul_le_mul_left C hk
  have le : (n:ℝ) ≤ (n/C : ℕ) * (2*(C:ℝ)) := by
    exact_mod_cast (show n ≤ n/C * (2*C) by rw [mul_left_comm,Nat.mul_comm (n/C)]; omega)
  rw [← mul_pow,one_div,inv_mul_eq_div,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr le) d

theorem reduce_blocks {d : ℕ} {p : Param} (hd : 2 ≤ d) (input : BlockInput d p) :
    Goal d p := by
  let _ := law_prob d p
  obtain ⟨C,hc,good⟩ := input
  let a := (1/(2*(C:ℝ)))^d
  refine ⟨a,by unfold a; positivity,?_⟩
  have t := Nat.tendsto_div_const_atTop hc.ne'
  apply prob_limit _ (fun n => {ω | HasLongPath ω n a}) _ ((site_error d).comp t)
  filter_upwards [t.eventually good,t.eventually (eventually_gt_atTop 0)] with n g hk
  obtain ⟨G,r,b⟩ := g
  apply le_trans _ (site_bound _ G hd hk r)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω bad path
  exact bad (lift_blocks (b ω) path (Nat.mul_div_le n C) (scaling hc hk))

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter Finset

variable {d : ℕ} (p : Param)

def outgoing (ω : Configuration d) (x : Vertex d) := ∀ i, ω (x,i) = true

lemma closed_edges (s : Finset (Vertex d × Fin d)) :
    (law d p).real {ω | ∀ e ∈ s, ω e = false} = (1-p.val)^s.card := by
  have h : {ω : Configuration d | ∀ e ∈ s, ω e = false} =
      Set.pi (↑s) (fun _ => {false}) := by
    ext ω
    simp [Set.pi]
  rw [h,Measure.real,law,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _),
    prod_const,ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ => x^s.card)
    (bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) rfl)

lemma outgoing_bound (s : Finset (Vertex d)) :
    (law d p).real {ω | ∀ v ∈ s, ¬ outgoing ω v} ≤ ((d:ℝ)*(1-p.val))^s.card := by
  classical
  let _ := law_prob d p
  let edges := fun f : (↥s → Fin d) =>
    (univ : Finset ↥s).image (fun i => (i.val,f i))
  let fail := fun f => {ω : Configuration d | ∀ e ∈ edges f, ω e = false}
  have sub : {ω : Configuration d | ∀ v ∈ s, ¬ outgoing ω v} ⊆ ⋃ f ∈ univ, fail f := by
    intro ω h
    have ex : ∀ v : ↥s, ∃ i, ω (v.val,i) = false := by
      intro v
      have hv := h v.val v.property
      unfold outgoing at hv
      push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact ⟨i,by simpa using hi⟩
    choose f hf using ex
    refine Set.mem_iUnion₂.mpr ⟨f,mem_univ _,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hf i
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have eq : ∀ f, (law d p).real (fail f) = (1-p.val)^s.card := by
    intro f
    unfold fail
    rw [closed_edges]
    have inj : Function.Injective (fun i : ↥s => (i.val,f i)) :=
      fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    simp [edges,card_image_of_injective _ inj]
  simp only [eq,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow,mul_pow]
  exact le_rfl

theorem high_density (hd : 2 ≤ d) (hp : (d:ℝ)*(1-p.val) ≤ (1/36:ℝ)^2) :
    Goal d p := by
  apply reduce_blocks hd
  refine ⟨32,by decide,Eventually.of_forall fun k => ⟨outgoing,?_,?_⟩⟩
  · intro s _
    exact (outgoing_bound p s).trans
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.property.2)) hp _)
  · intro ω
    refine ⟨id,id,fun _ c _ => ⟨rfl,c⟩,?_⟩
    rintro u v cu gu cv gv ⟨i,e⟩
    apply Relation.ReflTransGen.single
    refine ⟨⟨i,?_⟩,cu,cv,.inl rfl,.inr rfl⟩
    exact e.imp (fun h => ⟨gu i,h⟩) (fun h => ⟨gv i,h⟩)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter Relation
open scoped Topology

abbrev Bond (d : ℕ) := Vertex d × Fin d

variable {d : ℕ}

def cluster (ω : Configuration d) (x : Vertex d) :=
  {y | ReflTransGen (OpenAdjacent ω) x y}

def survives (d : ℕ) := {ω : Configuration d | ∃ x, (cluster ω x).Infinite}

lemma adj_mono {ω η : Configuration d} (h : ω ≤ η) {x y : Vertex d}
    (e : OpenAdjacent ω x y) : OpenAdjacent η x y := by
  have m : ∀ i, ω i = true → η i = true := by
    intro i hi
    have t := h i
    rw [hi] at t
    exact le_antisymm le_top t
  obtain ⟨i,e⟩ := e
  exact ⟨i,e.imp (fun a => ⟨m _ a.1,a.2⟩) (fun a => ⟨m _ a.1,a.2⟩)⟩

lemma cluster_mono {ω η : Configuration d} (h : ω ≤ η) (x : Vertex d) :
    cluster ω x ⊆ cluster η x :=
  fun _ r => ReflTransGen.mono (fun _ _ => adj_mono h) _ _ r

lemma finite_witness {ω : Configuration d} {x y : Vertex d} (r : y ∈ cluster ω x) :
    ∃ s : Finset (Bond d), (∀ i ∈ s, ω i = true) ∧
      ∀ η : Configuration d, (∀ i ∈ s, η i = true) → y ∈ cluster η x := by
  change ReflTransGen (OpenAdjacent ω) x y at r
  induction r with
  | refl => exact ⟨∅,by simp,fun _ _ => ReflTransGen.refl⟩
  | @tail a b _ e ih =>
    obtain ⟨s,h,t⟩ := ih
    obtain ⟨i,⟨u,v⟩|⟨u,v⟩⟩ := e
    · refine ⟨insert (a,i) s,by simp only [Finset.forall_mem_insert]; exact ⟨u,h⟩,fun η k => ?_⟩
      exact ReflTransGen.tail (t η (fun j m => k j (Finset.mem_insert_of_mem m)))
        ⟨i,.inl ⟨k _ (by simp),v⟩⟩
    · refine ⟨insert (b,i) s,by simp only [Finset.forall_mem_insert]; exact ⟨u,h⟩,fun η k => ?_⟩
      exact ReflTransGen.tail (t η (fun j m => k j (Finset.mem_insert_of_mem m)))
        ⟨i,.inr ⟨k _ (by simp),v⟩⟩

lemma measurable_reach (x y : Vertex d) :
    MeasurableSet {ω : Configuration d | y ∈ cluster ω x} := by
  let P := fun s : Finset (Bond d) =>
    ∀ η : Configuration d, (∀ i ∈ s, η i = true) → y ∈ cluster η x
  have e : {ω : Configuration d | y ∈ cluster ω x} =
      ⋃ s : Finset (Bond d), ⋃ _ : P s, ⋂ i ∈ s, {ω : Configuration d | ω i = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    exact ⟨fun h => let ⟨s,u,v⟩ := finite_witness h; ⟨s,v,u⟩,fun ⟨_,t,u⟩ => t ω u⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (show Measurable (fun ω : Configuration d => ω i) from measurable_pi_apply i) (measurableSet_singleton true)

lemma measurable_infinite (x : Vertex d) :
    MeasurableSet {ω : Configuration d | (cluster ω x).Infinite} := by
  have e : {ω : Configuration d | (cluster ω x).Infinite} =
      ⋂ s : Finset (Vertex d), ⋃ y, ⋃ _ : y ∉ s, {ω : Configuration d | y ∈ cluster ω x} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · intro inf s
      by_contra! h
      exact inf (s.finite_toSet.subset fun y m => by
        change y ∈ s
        by_contra a
        exact h y a m)
    · intro h fin
      obtain ⟨y,ny,m⟩ := h fin.toFinset
      exact ny (fin.mem_toFinset.mpr m)
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun _ => measurable_reach x y

lemma measurable_survives (d : ℕ) : MeasurableSet (survives d) := by
  unfold survives
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion measurable_infinite

lemma survives_transfer {ω η : Configuration d} (s : Set (Bond d)) (fin : s.Finite)
    (agree : ∀ i ∉ s, ω i = η i) (h : ω ∈ survives d) : η ∈ survives d := by
  obtain ⟨x,inf⟩ := h
  by_contra bad
  have small : ∀ z, (cluster η z).Finite :=
    fun z => Classical.byContradiction fun hz => bad ⟨z,hz⟩
  let ends := insert x ((Prod.fst '' s) ∪ ((fun i => i.1 + Pi.single i.2 1) '' s))
  have fe : ends.Finite := ((fin.image _).union (fin.image _)).insert _
  apply inf
  apply (fe.biUnion (fun z _ => small z)).subset
  intro y r
  change ReflTransGen (OpenAdjacent ω) x y at r
  induction r with
  | refl => exact Set.mem_iUnion₂.mpr ⟨x,Set.mem_insert _ _,ReflTransGen.refl⟩
  | @tail a b _ e ih =>
    obtain ⟨z,hz,t⟩ := Set.mem_iUnion₂.mp ih
    by_cases ab : OpenAdjacent η a b
    · exact Set.mem_iUnion₂.mpr ⟨z,hz,ReflTransGen.tail t ab⟩
    refine Set.mem_iUnion₂.mpr ⟨b,?_,ReflTransGen.refl⟩
    obtain ⟨i,⟨u,v⟩|⟨u,v⟩⟩ := e
    · have m : (a,i) ∈ s := by
        by_contra n
        exact ab ⟨i,.inl ⟨(agree _ n).symm.trans u,v⟩⟩
      exact .inr (.inr ⟨(a,i),m,v.symm⟩)
    · have m : (b,i) ∈ s := by
        by_contra n
        exact ab ⟨i,.inr ⟨(agree _ n).symm.trans u,v⟩⟩
      exact .inr (.inl ⟨(b,i),m,rfl⟩)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ}

abbrev coord (i : Bond d) : MeasurableSpace (Configuration d) :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

lemma tail_event (d : ℕ) :
    MeasurableSet[limsup (coord (d := d)) cofinite] (survives d) := by
  classical
  rw [limsup_eq_iInf_iSup,MeasurableSpace.measurableSet_iInf]
  intro s
  rw [MeasurableSpace.measurableSet_iInf]
  intro hs
  let F := fun (ω : Configuration d) (i : Bond d) => if i ∈ s then ω i else false
  have same : ∀ ω i, i ∉ sᶜ → ω i = F ω i := by
    intro ω i hi
    simp [F,show i ∈ s by simpa using hi]
  have eq : survives d = F ⁻¹' survives d := by
    ext ω
    exact ⟨survives_transfer sᶜ hs (same ω),
      survives_transfer sᶜ hs (fun i h => (same ω i h).symm)⟩
  have mf : Measurable[⨆ i ∈ s, coord i] F := by
    let _ : MeasurableSpace (Configuration d) := ⨆ i ∈ s, coord i
    refine (measurable_pi_iff (X := fun _ : Bond d => Bool) (g := F)).mpr ?_
    intro i
    by_cases hi : i ∈ s
    · simp only [F,if_pos hi]
      exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi (le_refl (coord i)))
    simp only [F,if_neg hi]
    exact measurable_const
  rw [eq]
  exact mf (measurable_survives d)

lemma survival_law (p : Param) (h : 0 < law d p {ω | (cluster ω 0).Infinite}) :
    law d p (survives d) = 1 := by
  have ind : iIndep coord (law d p) := by
    have e : iIndepFun (fun (i : Bond d) (ω : Configuration d) => ω i) (law d p) := by
      unfold law
      exact iIndepFun_infinitePi (X := fun _ (b : Bool) => b) (by fun_prop)
    exact e
  have le : ∀ i : Bond d, coord i ≤ (inferInstance : MeasurableSpace (Configuration d)) :=
    fun i => measurable_iff_comap_le.mp
      (show Measurable (fun ω : Configuration d => ω i) from measurable_pi_apply i)
  have z := measure_zero_or_one_of_measurableSet_limsup (f := cofinite)
    (p := Set.Finite) (ns := fun s : Finset (Bond d) => (s : Set (Bond d))) le ind
    (fun t ht => by simpa [mem_cofinite] using ht)
    (fun a b => ⟨a ∪ b,by simp,by simp⟩) (fun s => s.finite_toSet)
    (fun i => ⟨{i},by simp⟩) (tail_event d)
  exact z.resolve_left (ne_of_gt (h.trans_le (measure_mono fun _ hz => ⟨0,hz⟩)))

def cube (d m : ℕ) : Set (Vertex d) :=
  Set.Icc (fun _ => -(m:ℤ)) (fun _ => (m:ℤ))

lemma cube_finite (d m : ℕ) : (cube d m).Finite := Set.finite_Icc _ _

lemma cube_mono {m n : ℕ} (le : m ≤ n) : cube d m ⊆ cube d n :=
  Set.Icc_subset_Icc (fun _ => neg_le_neg (Int.ofNat_le.mpr le))
    (fun _ => Int.ofNat_le.mpr le)

lemma in_cube (x : Vertex d) : ∃ m, x ∈ cube d m := by
  let m := Finset.univ.sup (fun i => (x i).natAbs)
  have h : ∀ i, (x i).natAbs ≤ m := fun i =>
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  refine ⟨m,?_,?_⟩
  · intro i; change -(m:ℤ) ≤ x i; have := h i; omega
  · intro i; change x i ≤ (m:ℤ); have := h i; omega

def seedEvent (d m : ℕ) := {ω : Configuration d | ∃ x ∈ cube d m, (cluster ω x).Infinite}

theorem seed_limit (p : Param) (h : 0 < law d p {ω | (cluster ω 0).Infinite}) :
    Tendsto (fun m => law d p (seedEvent d m)) atTop (𝓝 1) := by
  have mono : Monotone (seedEvent d) := by
    rintro m n le ω ⟨x,c,hx⟩
    exact ⟨x,cube_mono le c,hx⟩
  have e : (⋃ m, seedEvent d m) = survives d := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_,x,_,u⟩
      exact ⟨x,u⟩
    · rintro ⟨x,u⟩
      obtain ⟨m,c⟩ := in_cube x
      exact ⟨m,x,c,u⟩
  have t := tendsto_measure_iUnion_atTop (μ := law d p) mono
  rw [e,survival_law p h] at t
  exact t

end VolumePath

namespace VolumePath
open MeasureTheory Finset
open scoped FinsetFamily

variable {ι : Type} [Fintype ι] (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]

lemma mass_modular (x y : ι → Bool) :
    (Measure.pi μ).real {x} * (Measure.pi μ).real {y} =
    (Measure.pi μ).real {x ⊓ y} * (Measure.pi μ).real {x ⊔ y} := by
  simp only [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (x i) (y i) with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  rw [inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]

theorem harris {A B : Set (ι → Bool)} (a : IsLowerSet A) (b : IsLowerSet B) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ (Measure.pi μ).real (A ∩ B) := by
  classical
  let f := fun x => (Measure.pi μ).real {x}
  have pos : 0 ≤ f := fun _ => measureReal_nonneg
  have h := four_functions_theorem f f f f pos pos pos pos
    (fun x y => (mass_modular μ x y).le) A.toFinset B.toFinset
  unfold f at h
  simp only [sum_measureReal_singleton,Set.coe_toFinset] at h
  have sub : (↑(A.toFinset ⊼ B.toFinset) : Set (ι → Bool)) ⊆ A ∩ B := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_infs.mp hx
    exact ⟨a inf_le_left (Set.mem_toFinset.mp hu),b inf_le_right (Set.mem_toFinset.mp hv)⟩
  exact h.trans ((mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
    (measureReal_mono sub (measure_ne_top _ _)))

lemma harris_family {κ : Type} (A : κ → Set (ι → Bool)) (lo : ∀ i, IsLowerSet (A i))
    (s : Finset κ) :
    (∏ i ∈ s, (Measure.pi μ).real (A i)) ≤ (Measure.pi μ).real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.real]
  | @insert i s hi ih =>
    rw [prod_insert hi,Finset.set_biInter_insert]
    apply (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
    apply harris μ (lo i)
    intro x y le h
    simp only [Set.mem_iInter] at h ⊢
    exact fun j hj => lo j le (h j hj)

theorem root_trick {κ : Type} [Fintype κ] (A : κ → Set (ι → Bool))
    (up : ∀ i, IsUpperSet (A i)) (j : κ)
    (eq : ∀ i, (Measure.pi μ).real (A i) = (Measure.pi μ).real (A j)) :
    (1 - (Measure.pi μ).real (A j)) ^ Fintype.card κ ≤
      1 - (Measure.pi μ).real (⋃ i, A i) := by
  classical
  have c : ∀ S : Set (ι → Bool), (Measure.pi μ).real Sᶜ = 1 - (Measure.pi μ).real S := by
    intro S
    rw [measureReal_compl (Set.toFinite S).measurableSet]
    simp [Measure.real]
  have t := harris_family μ (fun i => (A i)ᶜ) (fun i => (up i).compl) univ
  simp only [c,eq,prod_const,card_univ,← Set.compl_iUnion] at t
  simpa using t

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

variable {d : ℕ} (p : Param)

def localTo (s : Finset (Bond d)) (A : Set (Configuration d)) :=
  ∀ ω η : Configuration d, (∀ i ∈ s, ω i = η i) → ω ∈ A → η ∈ A

lemma local_repr {s : Finset (Bond d)} {A : Set (Configuration d)} (h : localTo s A) :
    ∃ B : Set (↥s → Bool), MeasurableSet B ∧
      A = (fun (ω : Configuration d) (i : ↥s) => ω i) ⁻¹' B := by
  let f := fun (ω : Configuration d) (i : ↥s) => ω i
  exact ⟨f '' A,(Set.toFinite _).measurableSet,Set.Subset.antisymm
    (fun ω hw => ⟨ω,hw,rfl⟩) (by
      rintro η ⟨ω,hw,e⟩
      exact h ω η (fun i hi => congrFun e ⟨i,hi⟩) hw)⟩

lemma local_meas {s : Finset (Bond d)} {A : Set (Configuration d)} (h : localTo s A) :
    MeasurableSet A := by
  obtain ⟨B,m,rfl⟩ := local_repr h
  exact (show Measurable (fun (ω : Configuration d) (i : ↥s) => ω i) by fun_prop) m

lemma local_indep {s t : Finset (Bond d)} {A B : Set (Configuration d)}
    (a : localTo s A) (b : localTo t B) (dis : Disjoint s t) :
    (law d p).real (A ∩ B) = (law d p).real A * (law d p).real B := by
  obtain ⟨U,u,rfl⟩ := local_repr a
  obtain ⟨V,v,rfl⟩ := local_repr b
  have e : iIndepFun (fun (i : Bond d) (ω : Configuration d) => ω i) (law d p) := by
    unfold law
    exact iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (by fun_prop)
  have eq := (e.indepFun_finset s t dis (by fun_prop)).measure_inter_preimage_eq_mul U V u v
  exact (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul

theorem closing {I J : Finset (Bond d)} (dis : Disjoint I J)
    (T : Configuration d → Finset (Bond d)) (sub : ∀ ω, T ω ⊆ J)
    (loc : ∀ ω η, (∀ i ∈ I, ω i = η i) → T ω = T η)
    (K : ℕ) (D : Set (Configuration d))
    (trap : ∀ ω, (T ω).Nonempty → (∀ i ∈ T ω, ω i = false) → ω ∈ D) :
    (law d p).real {ω | (T ω).Nonempty ∧ (T ω).card ≤ K} * (1-p.val)^K ≤
      (law d p).real D := by
  classical
  let _ := law_prob d p
  let L := J.powerset.filter fun s => s.Nonempty ∧ s.card ≤ K
  let A := fun s => {ω | T ω = s}
  let B := fun s : Finset (Bond d) => {ω : Configuration d | ∀ i ∈ s, ω i = false}
  let C := fun s => A s ∩ B s
  have a : ∀ s, localTo I (A s) := by
    intro s ω η eq h
    exact (loc ω η eq).symm.trans h
  have b : ∀ s, localTo s (B s) := by
    intro s ω η eq h i hi
    exact (eq i hi).symm.trans (h i hi)
  have cover : {ω | (T ω).Nonempty ∧ (T ω).card ≤ K} ⊆ ⋃ s ∈ L, A s :=
    fun ω h => Set.mem_iUnion₂.mpr ⟨T ω,mem_filter.mpr ⟨mem_powerset.mpr (sub ω),h⟩,rfl⟩
  have cs : (⋃ s ∈ L, C s) ⊆ D := by
    intro ω h
    obtain ⟨s,hs,e,c⟩ := Set.mem_iUnion₂.mp h
    change T ω = s at e
    exact trap ω (e.symm ▸ (mem_filter.mp hs).2.1) (by rw [e]; exact c)
  have pair : Set.PairwiseDisjoint (↑L) C := by
    intro s _ t _ ne
    exact Set.disjoint_left.mpr fun _ hs ht => ne (hs.1.symm.trans ht.1)
  apply le_trans _ (measureReal_mono cs (measure_ne_top _ _))
  rw [measureReal_biUnion_finset pair (fun s _ => (local_meas (a s)).inter (local_meas (b s)))
    (fun _ _ => measure_ne_top _ _)]
  apply le_trans (mul_le_mul_of_nonneg_right
    ((measureReal_mono cover (measure_ne_top (law d p) _)).trans (measureReal_biUnion_finset_le L A))
    (pow_nonneg (sub_nonneg.mpr p.property.2) K))
  rw [sum_mul]
  apply sum_le_sum
  intro s hs
  obtain ⟨j,_,sk⟩ := mem_filter.mp hs
  unfold C
  rw [local_indep p (a s) (b s) (dis.mono_right (mem_powerset.mp j))]
  unfold B
  rw [closed_edges]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (sub_nonneg.mpr p.property.2) (sub_le_self _ p.property.1) sk) measureReal_nonneg

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset Relation

variable {d : ℕ}

def tip (e : Bond d) := e.1 + Pi.single e.2 1

noncomputable def incident (d n : ℕ) : Finset (Bond d) :=
  let U := (cube_finite d n).toFinset ×ˢ (univ : Finset (Fin d))
  U ∪ U.image (fun e => (e.1 - Pi.single e.2 1,e.2))

lemma incident_iff {e : Bond d} {n : ℕ} :
    e ∈ incident d n ↔ e.1 ∈ cube d n ∨ tip e ∈ cube d n := by
  rcases e with ⟨x,i⟩
  simp only [incident,mem_union,mem_product,Set.Finite.mem_toFinset,mem_univ,and_true,mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨y,j⟩,h,e⟩
    rw [← e]
    simpa [tip] using h
  · intro h
    exact ⟨(x + Pi.single i 1,i),h,by simp⟩

open scoped Classical in
noncomputable def innerBonds (d n : ℕ) :=
  (incident d n).filter fun e => e.1 ∈ cube d n ∧ tip e ∈ cube d n

lemma inner_iff {e : Bond d} {n : ℕ} :
    e ∈ innerBonds d n ↔ e.1 ∈ cube d n ∧ tip e ∈ cube d n := by
  classical
  rw [innerBonds,mem_filter,incident_iff]
  tauto

noncomputable def shell (d n : ℕ) := incident d n \ innerBonds d n

noncomputable def restricted (ω : Configuration d) (n : ℕ) : Configuration d :=
  fun e => if e ∈ innerBonds d n then ω e else false

def reached (ω : Configuration d) (m n : ℕ) (y : Vertex d) :=
  ∃ x ∈ cube d m, y ∈ cluster (restricted ω n) x

open scoped Classical in
noncomputable def exits (ω : Configuration d) (m n : ℕ) :=
  (shell d n).filter fun e => reached ω m n e.1 ∨ reached ω m n (tip e)

lemma restricted_step {ω : Configuration d} {n : ℕ} {x y : Vertex d}
    (h : OpenAdjacent (restricted ω n) x y) : y ∈ cube d n := by
  obtain ⟨i,⟨e,rfl⟩|⟨e,rfl⟩⟩ := h
  · unfold restricted at e
    split at e
    · rename_i a
      exact (inner_iff.mp a).2
    contradiction
  · unfold restricted at e
    split at e
    · rename_i a
      exact (inner_iff.mp a).1
    contradiction

lemma reached_in {ω : Configuration d} {m n : ℕ} (mn : m ≤ n)
    {y : Vertex d} (hy : reached ω m n y) : y ∈ cube d n := by
  obtain ⟨x,c,r⟩ := hy
  change ReflTransGen (OpenAdjacent (restricted ω n)) x y at r
  cases r with
  | refl => exact cube_mono mn c
  | tail _ e => exact restricted_step e

lemma trapped {ω : Configuration d} {m n : ℕ} (mn : m ≤ n)
    (closed : ∀ e ∈ exits ω m n, ω e = false) : ω ∉ seedEvent d m := by
  classical
  rintro ⟨x,c,h⟩
  apply h
  apply (cube_finite d n).subset
  intro y r
  apply reached_in (ω := ω) mn
  change ReflTransGen (OpenAdjacent ω) x y at r
  induction r with
  | refl => exact ⟨x,c,ReflTransGen.refl⟩
  | @tail a b _ ab ih =>
    have ax := reached_in mn ih
    have e : OpenAdjacent (restricted ω n) a b := by
      obtain ⟨i,⟨op,rfl⟩|⟨op,rfl⟩⟩ := ab
      · by_cases u : (a,i) ∈ innerBonds d n
        · exact ⟨i,.inl ⟨by simp [restricted,u,op],rfl⟩⟩
        have f := closed (a,i) (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨incident_iff.mpr (.inl ax),u⟩,.inl ih⟩)
        simp [op] at f
      · by_cases u : (b,i) ∈ innerBonds d n
        · exact ⟨i,.inr ⟨by simp [restricted,u,op],rfl⟩⟩
        have f := closed (b,i) (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨incident_iff.mpr (.inr ax),u⟩,.inr ih⟩)
        simp [op] at f
    obtain ⟨z,hz,t⟩ := ih
    exact ⟨z,hz,ReflTransGen.tail t e⟩

lemma tip_bounds (e : Bond d) (n : ℕ) :
    (e.1 ∈ cube d n → tip e ∈ cube d (n+1)) ∧
    (tip e ∈ cube d n → e.1 ∈ cube d (n+1)) := by
  simp only [cube,Set.mem_Icc,Pi.le_def,tip,Pi.add_apply,Pi.single_apply]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> intro i <;>
    specialize a i <;> specialize b i <;> split_ifs at * <;> omega

def escapes (d m n : ℕ) :=
  {ω : Configuration d | ∃ x ∈ cube d m, ∃ y ∉ cube d n, y ∈ cluster ω x}

lemma exit_escape {ω : Configuration d} {m n : ℕ}
    (h : (exits ω m (n+1)).Nonempty) : ω ∈ escapes d m n := by
  classical
  obtain ⟨e,he⟩ := h
  obtain ⟨s,r⟩ := mem_filter.mp he
  have t := (mem_sdiff.mp s).2
  rw [inner_iff] at t
  have le : restricted ω (n+1) ≤ ω := by
    intro i
    unfold restricted
    split
    · exact le_rfl
    exact bot_le
  rcases r with ⟨x,c,u⟩|⟨x,c,u⟩
  · exact ⟨x,c,e.1,fun a => t ⟨cube_mono (by omega) a,(tip_bounds e n).1 a⟩,
      cluster_mono le x u⟩
  exact ⟨x,c,tip e,fun a => t ⟨(tip_bounds e n).2 a,cube_mono (by omega) a⟩,
    cluster_mono le x u⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Filter Finset
open scoped Topology

variable {d : ℕ} (p : Param)

def loss (d m n : ℕ) := escapes d m n \ seedEvent d m

lemma loss_meas (d m n : ℕ) : MeasurableSet (loss d m n) := by
  unfold loss escapes seedEvent
  apply MeasurableSet.diff
  · simp only [Set.ofPred_exists,Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro x
    by_cases hx : x ∈ cube d m
    · simp only [hx,Set.ofPred_true,Set.univ_inter]
      apply MeasurableSet.iUnion
      intro y
      by_cases hy : y ∈ cube d n
      · simp [hy]
      simpa [hy] using measurable_reach x y
    simp [hx]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro x
  by_cases hx : x ∈ cube d m
  · simpa [hx] using measurable_infinite x
  simp [hx]

lemma bounded_cube {S : Set (Vertex d)} (h : S.Finite) : ∃ n, S ⊆ cube d n := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := in_cube x
    exact ⟨max m n,Set.insert_subset (cube_mono (le_max_right _ _) hn)
      (hm.trans (cube_mono (le_max_left _ _)))⟩

lemma loss_limit (d m : ℕ) :
    Tendsto (fun n => (law d p).real (loss d m n)) atTop (𝓝 0) := by
  let _ := law_prob d p
  have mono : Antitone (loss d m) := by
    rintro i j ij ω ⟨⟨x,c,y,ny,r⟩,s⟩
    exact ⟨⟨x,c,y,fun u => ny (cube_mono ij u),r⟩,s⟩
  have empty : (⋂ n, loss d m n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω h
    have s := (Set.mem_iInter.mp h 0).2
    have fin : ∀ x ∈ cube d m, (cluster ω x).Finite :=
      fun x hx => Classical.byContradiction fun inf => s ⟨x,hx,inf⟩
    obtain ⟨n,b⟩ := bounded_cube ((cube_finite d m).biUnion fin)
    obtain ⟨x,c,y,ny,r⟩ := (Set.mem_iInter.mp h n).1
    exact ny (b (Set.mem_iUnion₂.mpr ⟨x,c,r⟩))
  have t := tendsto_measure_iInter_atTop (μ := law d p)
    (fun n => (loss_meas d m n).nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at t
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t

lemma exit_local (d m n : ℕ) (ω η : Configuration d)
    (eq : ∀ e ∈ innerBonds d n, ω e = η e) : exits ω m n = exits η m n := by
  classical
  have e : restricted ω n = restricted η n := by
    funext i
    unfold restricted
    split
    · exact eq _ (by assumption)
    rfl
  ext i
  simp only [exits,mem_filter]
  simp only [reached,e]

lemma few_bound (d m n K : ℕ) (mn : m ≤ n+1) :
    (law d p).real {ω | (exits ω m (n+1)).Nonempty ∧ (exits ω m (n+1)).card ≤ K} *
      (1-p.val)^K ≤ (law d p).real (loss d m n) := by
  classical
  apply closing p (I := innerBonds d (n+1)) (J := shell d (n+1))
    (T := fun ω => exits ω m (n+1)) _ (fun _ => filter_subset _ _) (exit_local d m (n+1))
  · intro ω h c
    exact ⟨exit_escape h,trapped mn c⟩
  · exact Finset.disjoint_left.mpr fun _ e h => (mem_sdiff.mp h).2 e

theorem many_exits (hp : p.val < 1) (d m K : ℕ) :
    Tendsto (fun n => (law d p).real
      {ω | ω ∈ seedEvent d m ∧ (exits ω m (n+1)).card ≤ K}) atTop (𝓝 0) := by
  let _ := law_prob d p
  have t := (loss_limit p d m).div_const ((1-p.val)^K)
  rw [zero_div] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop m] with n hn
  have mn : m ≤ n+1 := by omega
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hp) K)).mpr
  apply le_trans _ (few_bound p d m n K mn)
  apply mul_le_mul_of_nonneg_right _ (pow_pos (sub_pos.mpr hp) K).le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨s,c⟩
  exact ⟨by
    by_contra h
    exact trapped mn (fun i hi => (h ⟨i,hi⟩).elim) s,c⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {d : ℕ} (p : Param)

theorem abundant (hp : p.val < 1) (h : 0 < law d p {ω | (cluster ω 0).Infinite})
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      1 - ε < (law d p).real {ω | K < (exits ω m (n+1)).card} := by
  let _ := law_prob d p
  have t : Tendsto (fun m => (law d p).real (seedEvent d m)) atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (seed_limit p h)
  filter_upwards [t.eventually (Ioi_mem_nhds (show 1 - ε/2 < 1 by linarith))] with m hm
  intro K
  let A := fun n => {ω : Configuration d | K < (exits ω m (n+1)).card}
  let B := fun n => {ω : Configuration d | ω ∈ seedEvent d m ∧ (exits ω m (n+1)).card ≤ K}
  filter_upwards [(many_exits p hp d m K).eventually
    (Iio_mem_nhds (show (0:ℝ) < ε/2 by linarith))] with n hn
  have sub : seedEvent d m ⊆ A n ∪ B n := by
    intro ω s
    exact (lt_or_ge K (exits ω m (n+1)).card).imp id fun le => ⟨s,le⟩
  have u := (measureReal_mono sub (measure_ne_top (law d p) _)).trans
    (measureReal_union_le _ _)
  change 1 - ε/2 < (law d p).real (seedEvent d m) at hm
  change (law d p).real (B n) < ε/2 at hn
  change 1 - ε < (law d p).real (A n)
  linarith

def fill (s : Finset (Bond d)) (x : ↥s → Bool) : Configuration d :=
  fun i => if h : i ∈ s then x ⟨i,h⟩ else false

lemma eval_local (s : Finset (Bond d)) {A : Set (Configuration d)} (a : localTo s A) :
    (Measure.pi (fun _ : ↥s => bernoulliMeasure true false p)).real (fill s ⁻¹' A) =
      (law d p).real A := by
  have e : A = cylinder s (fill s ⁻¹' A) := by
    ext ω
    let η := fill s (fun i => ω i)
    have eq : ∀ i ∈ s, ω i = η i := by
      intro i hi
      simp [η,fill,hi]
    exact ⟨a ω η eq,a η ω (fun i hi => (eq i hi).symm)⟩
  unfold Measure.real
  conv_rhs => rw [e,law,Measure.infinitePi_cylinder _ (Set.toFinite _).measurableSet]

lemma local_root {κ : Type} [Fintype κ] (A : κ → Set (Configuration d))
    (s : Finset (Bond d)) (loc : ∀ i, localTo s (A i)) (up : ∀ i, IsUpperSet (A i))
    (j : κ) (eq : ∀ i, (law d p).real (A i) = (law d p).real (A j)) :
    (1 - (law d p).real (A j)) ^ Fintype.card κ ≤ 1 - (law d p).real (⋃ i, A i) := by
  have mono : Monotone (fill s) := by
    intro x y h i
    unfold fill
    split
    · exact h _
    exact le_rfl
  have union : localTo s (⋃ i, A i) := by
    intro ω η e h
    obtain ⟨i,mem⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i,loc i ω η e mem⟩
  rw [← eval_local p s union,Set.preimage_iUnion,← eval_local p s (loc j)]
  refine root_trick (fun _ : ↥s => bernoulliMeasure true false p) (fun i => fill s ⁻¹' A i) ?_ j ?_
  · exact fun i _ _ le h => up i (mono le) h
  · intro i
    rw [eval_local p s (loc i),eval_local p s (loc j),eq]

lemma exits_mono (m n : ℕ) {ω η : Configuration d} (h : ω ≤ η) :
    exits ω m n ⊆ exits η m n := by
  classical
  have le : restricted ω n ≤ restricted η n := by
    intro i
    unfold restricted
    split
    · exact h _
    exact le_rfl
  have r : ∀ x, reached ω m n x → reached η m n x := by
    rintro x ⟨y,c,e⟩
    exact ⟨y,c,cluster_mono le _ e⟩
  intro i hi
  simp only [exits,mem_filter] at hi ⊢
  exact ⟨hi.1,hi.2.imp (r _) (r _)⟩

open scoped Classical in
noncomputable def patch (m n K : ℕ) (F : Set (Bond d)) :=
  {ω : Configuration d | K < ((exits ω m n).filter (· ∈ F)).card}

theorem patch_bound {κ : Type} [Fintype κ] (m n K : ℕ)
    (F : κ → Set (Bond d)) (cover : ∀ e ∈ shell d n, ∃ i, e ∈ F i) (j : κ)
    (eq : ∀ i, (law d p).real (patch m n K (F i)) = (law d p).real (patch m n K (F j))) :
    (1 - (law d p).real (patch m n K (F j))) ^ Fintype.card κ ≤
      1 - (law d p).real {ω | Fintype.card κ * K < (exits ω m n).card} := by
  classical
  let _ := law_prob d p
  let A := fun i => patch m n K (F i)
  have loc : ∀ i, localTo (innerBonds d n) (A i) := by
    intro i ω η e
    simp only [A,patch,Set.mem_ofPred_eq,exit_local d m n ω η e,imp_self]
  have up : ∀ i, IsUpperSet (A i) := by
    intro i ω η le h
    exact lt_of_lt_of_le h (card_le_card (filter_subset_filter _ (exits_mono m n le)))
  apply (local_root p A _ loc up j eq).trans
  apply sub_le_sub_left
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  by_contra miss
  let V := fun i => (exits ω m n).filter (· ∈ F i)
  have all : exits ω m n ⊆ univ.biUnion V := by
    intro e he'
    obtain ⟨i,hi⟩ := cover e (mem_filter.mp he').1
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨he',hi⟩⟩
  have small : ∀ i ∈ univ, (V i).card ≤ K := fun i _ =>
    le_of_not_gt fun b => miss (Set.mem_iUnion.mpr ⟨i,b⟩)
  exact (not_le_of_gt h) ((card_le_card all).trans
    (by simpa only [card_univ] using card_biUnion_le_card_mul univ V K small))

end VolumePath

namespace VolumePath
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_189431
open scoped Topology

noncomputable def sites (d : ℕ) (p : Param) : Measure (Vertex d → Bool) :=
  Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false p)

lemma sites_rare (d n : ℕ) (p : Param) (hp : 1-p.val ≤ (1/36 : ℝ)^2) :
    RareSites (sites d p) (fun ω v => ω v = true) n := by
  intro s _
  have e : {ω : Vertex d → Bool | ∀ v ∈ s, ¬ ω v = true} =
      Set.pi (↑s) (fun _ => {false}) := by
    ext ω
    simp [Set.pi]
  rw [e,Measure.real,sites,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _),
    Finset.prod_const,ENNReal.toReal_pow]
  have a := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
    (measurableSet_singleton false) (by simp) rfl
  unfold Measure.real at a
  rw [a]
  exact pow_le_pow_left₀ (sub_nonneg.mpr p.property.2) hp _

def SiteVolume {d : ℕ} (n : ℕ) (ω : Vertex d → Bool) :=
  ∃ k : ℕ, (1/64:ℝ)^d * (n:ℝ)^d ≤ k ∧ SitePath n k (fun v => ω v = true)

theorem site_limit {d : ℕ} (hd : 2 ≤ d) (p : Param) (hp : 1-p.val ≤ (1/36 : ℝ)^2) :
    Tendsto (fun n => sites d p {ω | SiteVolume n ω}) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (sites d p) := by unfold sites; infer_instance
  have t := Nat.tendsto_div_const_atTop (show 32 ≠ 0 by decide)
  apply prob_limit _ (fun n => {ω | SiteVolume n ω}) _ ((site_error d).comp t)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hk
  apply le_trans _ (site_bound _ _ hd hk (sites_rare d _ p hp))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω bad path
  apply bad
  refine ⟨(n/32)^d,?_,?_⟩
  · rw [show (64:ℝ) = 2*((32:ℕ):ℝ) by norm_num]
    exact scaling (d := d) (C := 32) (n := n) (by decide) hk
  obtain ⟨l,f,u,m,e,j⟩ := path
  refine ⟨l,f,u,?_,e,j⟩
  intro i hi
  refine ⟨fun r => ?_,(m i hi).2⟩
  obtain ⟨a,b⟩ := (m i hi).1 r
  exact ⟨a,b.trans_le (Int.ofNat_le.mpr (Nat.mul_div_le n 32))⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Filter
open scoped Topology

lemma measurable_long (d n : ℕ) (a : ℝ) :
    MeasurableSet {ω : Configuration d | HasLongPath ω n a} := by
  apply local_meas (s := incident d n)
  rintro ω η h ⟨l,f,len,inj,c,e⟩
  have m : ∀ j, f j ∈ cube d n := by
    intro j
    refine ⟨?_,fun i => (c j i).2⟩
    intro i
    change -(n:ℤ) ≤ f j i
    have := (c j i).1
    omega
  refine ⟨l,f,len,inj,c,fun j => ?_⟩
  obtain ⟨i,⟨a',b⟩|⟨a',b⟩⟩ := e j
  · exact ⟨i,.inl ⟨(h _ (incident_iff.mpr (.inl (m j.castSucc)))).symm.trans a',b⟩⟩
  exact ⟨i,.inr ⟨(h _ (incident_iff.mpr (.inl (m j.succ)))).symm.trans a',b⟩⟩

def Coupled (d : ℕ) (p : Param) (C k : ℕ) (ε : ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Configuration d)
    (G : Ω → Vertex d → Prop), IsProbabilityMeasure μ ∧ MeasurePreserving X μ (law d p) ∧
    RareSites μ G (32*k) ∧ μ.real {ω | ¬ Blocks (X ω) (32*k) (C*k) (G ω)} ≤ ε

theorem coupling_est {d C k n : ℕ} {p : Param} {ε a : ℝ}
    (hd : 2 ≤ d) (hk : 0 < k) (hn : C*k ≤ n) (ha : a * (n:ℝ)^d ≤ ((k^d : ℕ) : ℝ))
    (coupled : Coupled d p C k ε) :
    (law d p).real {ω | HasLongPath ω n a}ᶜ ≤ (32*(k:ℝ))^d*4*(1/2)^k + ε := by
  obtain ⟨Ω,_,μ,X,G,prob,mp,r,b⟩ := coupled
  have e : (law d p).real {ω | HasLongPath ω n a}ᶜ =
      μ.real (X ⁻¹' {ω | HasLongPath ω n a}ᶜ) := by
    unfold Measure.real
    rw [mp.measure_preimage (measurable_long d n a).compl.nullMeasurableSet]
  rw [e]
  apply le_trans _ (add_le_add (site_bound μ G hd hk r) b)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  by_cases path : SitePath (32*k) (k^d) (G ω)
  · exact Or.inr fun blocks => h (lift_blocks blocks path hn ha)
  exact Or.inl path

theorem reduce_coupling {d C : ℕ} {p : Param} (hd : 2 ≤ d) (hc : 0 < C)
    (ε : ℕ → ℝ) (tε : Tendsto ε atTop (𝓝 0))
    (blocks : ∀ᶠ k in atTop, Coupled d p C k (ε k)) : Goal d p := by
  let _ := law_prob d p
  let a := (1/(2*(C:ℝ)))^d
  refine ⟨a,by unfold a; positivity,?_⟩
  have t := Nat.tendsto_div_const_atTop hc.ne'
  have u := (site_error d).add tε
  rw [add_zero] at u
  apply prob_limit _ (fun n => {ω | HasLongPath ω n a}) _ (u.comp t)
  filter_upwards [t.eventually blocks,t.eventually (eventually_gt_atTop 0)] with n b hk
  exact coupling_est hd hk (Nat.mul_div_le n C) (scaling hc hk) b

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

variable {d : ℕ} (p : Param)

def fully (s : Finset (Bond d)) := {ω : Configuration d | ∀ e ∈ s, ω e = true}

lemma full_local (s : Finset (Bond d)) : localTo s (fully s) :=
  fun _ _ eq h i hi => (eq i hi).symm.trans (h i hi)

lemma full_prob (s : Finset (Bond d)) : (law d p).real (fully s) = p.val^s.card := by
  have h : fully s = Set.pi (↑s) (fun _ => {true}) := by
    ext ω
    simp [Set.pi,fully]
  rw [h,Measure.real,law,Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton _),
    prod_const,ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ => x^s.card)
    (bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) rfl (by simp))

def missed (S : Finset (Finset (Bond d))) :=
  {ω : Configuration d | ∀ s ∈ S, ω ∉ fully s}

lemma missed_local (S : Finset (Finset (Bond d))) :
    localTo (S.biUnion id) (missed S) := by
  intro ω η eq h s hs m
  exact h s hs (full_local s η ω (fun i hi =>
    (eq i (mem_biUnion.mpr ⟨s,hs,hi⟩)).symm) m)

lemma miss_prob (S : Finset (Finset (Bond d))) (dis : Set.PairwiseDisjoint (↑S : Set (Finset (Bond d))) id) :
    (law d p).real (missed S) = ∏ s ∈ S, (1-p.val^s.card) := by
  let _ := law_prob d p
  induction S using Finset.induction_on with
  | empty => simp [missed,Measure.real]
  | @insert s S hs ih =>
    have sub : Set.PairwiseDisjoint (↑S : Set (Finset (Bond d))) id := dis.subset (coe_subset.mpr (subset_insert _ _))
    have sep : Disjoint s (S.biUnion id) := by
      apply disjoint_left.mpr
      intro i hi m
      obtain ⟨t,ht,it⟩ := mem_biUnion.mp m
      have st : s ≠ t := fun eq => hs (eq.symm ▸ ht)
      exact disjoint_left.mp (dis (mem_insert_self s S) (mem_insert_of_mem ht) st) hi it
    have loc : localTo s (fully s)ᶜ := fun ω η eq h m =>
      h (full_local s η ω (fun i hi => (eq i hi).symm) m)
    have e : missed (insert s S) = (fully s)ᶜ ∩ missed S := by
      ext
      simp [missed]
    rw [e,local_indep p loc (missed_local S) sep,probReal_compl_eq_one_sub
      (local_meas (full_local s)),full_prob,ih sub,prod_insert hs]

theorem sprinkle_bound {K L : ℕ} (S : Finset (Finset (Bond d)))
    (dis : Set.PairwiseDisjoint (↑S : Set (Finset (Bond d))) id) (num : K ≤ S.card) (size : ∀ s ∈ S, s.card ≤ L) :
    (law d p).real (missed S) ≤ (1-p.val^L)^K := by
  rw [miss_prob p S dis]
  have l : 0 ≤ 1-p.val^L := sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2)
  apply le_trans _ (pow_le_pow_of_le_one l (sub_le_self _ (pow_nonneg p.property.1 _)) num)
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2))
    fun s hs => sub_le_sub_left (pow_le_pow_of_le_one p.property.1 p.property.2 (size s hs)) _

lemma sprinkle_scale (hp : 0 < p.val) (L : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, (1-p.val^L)^K < ε := by
  have l : 0 ≤ 1-p.val^L := sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2)
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one l
    (sub_lt_self _ (pow_pos hp L))).eventually (Iio_mem_nhds he)).exists

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory

noncomputable def sprinkleRate (q p : Param) (h : q.val < p.val) : Param :=
  ⟨(p.val-q.val)/(1-q.val),by
    have hp := p.property.2
    have u : 0 < 1-q.val := by linarith
    exact ⟨div_nonneg (by linarith) u.le,(div_le_one u).mpr (by linarith)⟩⟩

lemma rate_pos (q p : Param) (h : q.val < p.val) : 0 < (sprinkleRate q p h).val :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_lt_of_le h p.property.2))

def eitherBit (x : Bool × Bool) := x.1 || x.2

lemma either_law (q p : Param) (h : q.val < p.val) :
    ((bernoulliMeasure true false q).prod
      (bernoulliMeasure true false (sprinkleRate q p h))).map eitherBit =
        bernoulliMeasure true false p := by
  let r := sprinkleRate q p h
  let μ := (bernoulliMeasure true false q).prod (bernoulliMeasure true false r)
  have me : Measurable eitherBit := measurable_of_finite _
  have _ : IsProbabilityMeasure (μ.map eitherBit) := Measure.isProbabilityMeasure_map me.aemeasurable
  have eq : (μ.map eitherBit) {false} = bernoulliMeasure true false p {false} := by
    have f : eitherBit ⁻¹' {false} = ({false} : Set Bool) ×ˢ {false} := by
      ext ⟨x,y⟩
      cases x <;> cases y <;> simp [eitherBit]
    rw [Measure.map_apply me (measurableSet_singleton _),f]
    unfold μ
    rw [Measure.prod_prod]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top
      (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)).mp
    have v : ∀ t : Param, (bernoulliMeasure true false t {false}).toReal = 1-t.val :=
      fun t => bernoulliMeasure_real_apply_of_notMem_of_mem t
        (measurableSet_singleton false) (by simp) rfl
    rw [ENNReal.toReal_mul,v,v,v]
    have nq := ne_of_gt (sub_pos.mpr (lt_of_lt_of_le h p.property.2))
    change (1-q.val)*(1-(p.val-q.val)/(1-q.val)) = 1-p.val
    field_simp
    ring
  change μ.map eitherBit = _
  apply Measure.ext_of_singleton
  intro b
  cases b with
  | false => exact eq
  | true =>
    have c : ({true} : Set Bool) = {false}ᶜ := by ext x; cases x <;> simp
    rw [c,prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _),eq]

lemma two_layers (ι : Type) (μ : Bool → Measure Bool) [∀ b, IsProbabilityMeasure (μ b)] :
    ((Measure.infinitePi (fun _ : ι => μ false)).prod
      (Measure.infinitePi (fun _ : ι => μ true))).map
      (fun x i => (x.1 i,x.2 i)) =
      Measure.infinitePi (fun _ : ι => (μ false).prod (μ true)) := by
  let P := fun b => Measure.infinitePi (fun _ : ι => μ b)
  have e := Measure.infinitePi_map_eval_prod (P := P) (show false ≠ true by decide)
  have c := Measure.infinitePi_map_curry (fun (b : Bool) (_ : ι) => μ b)
  have s := Measure.infinitePi_map_piCongrLeft (fun i : Bool × ι => μ i.1) (Equiv.prodComm ι Bool)
  have t := Measure.infinitePi_map_curry (fun (_ : ι) (b : Bool) => μ b)
  have a := Measure.infinitePi_map_eval_prod (P := μ) (show false ≠ true by decide)
  have b := Measure.infinitePi_map_pi (fun _ : ι => Measure.infinitePi μ)
    (f := fun _ x => (x false,x true)) (by fun_prop)
  rw [a] at b
  change (P false |>.prod (P true)).map _ = _
  rw [← e,Measure.map_map (by fun_prop) (by fun_prop)]
  unfold P
  rw [← c,← s,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [← t,Measure.map_map (by fun_prop) (by fun_prop)] at b
  exact b

theorem sprinkle_law (d : ℕ) (q p : Param) (h : q.val < p.val) :
    ((law d q).prod (law d (sprinkleRate q p h))).map
      (fun ω i => ω.1 i || ω.2 i) = law d p := by
  let μ := fun b : Bool => bernoulliMeasure true false (if b then sprinkleRate q p h else q)
  have e := two_layers (Bond d) μ
  have f := Measure.infinitePi_map_pi (fun _ : Bond d => (μ false).prod (μ true))
    (f := fun _ => eitherBit) (fun _ => measurable_of_finite _)
  rw [← e,Measure.map_map (by fun_prop) (by fun_prop)] at f
  unfold μ at f
  simp only [Bool.false_eq_true,↓reduceIte,either_law] at f
  exact f

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

abbrev Duo (d : ℕ) := Configuration d × Configuration d

variable {d : ℕ} (q e : Param)

def readPair (x : Duo d) (i : Bond d) := (x.1 i, x.2 i)

def pairLocal (s : Finset (Bond d)) (A : Set (Duo d)) :=
  ∀ x y, (∀ i ∈ s, readPair x i = readPair y i) → x ∈ A → y ∈ A

lemma pair_repr {s : Finset (Bond d)} {A : Set (Duo d)} (a : pairLocal s A) :
    ∃ B : Set (↥s → Bool × Bool), MeasurableSet B ∧
      A = (fun (x : Duo d) (i : ↥s) => readPair x i) ⁻¹' B := by
  let f := fun (x : Duo d) (i : ↥s) => readPair x i
  exact ⟨f '' A,(Set.toFinite _).measurableSet,Set.Subset.antisymm
    (fun x hx => ⟨x,hx,rfl⟩) (by
      rintro y ⟨x,hx,h⟩
      exact a x y (fun i hi => congrFun h ⟨i,hi⟩) hx)⟩

lemma pair_meas {s : Finset (Bond d)} {A : Set (Duo d)} (a : pairLocal s A) :
    MeasurableSet A := by
  obtain ⟨B,b,rfl⟩ := pair_repr a
  exact (show Measurable (fun (x : Duo d) (i : ↥s) => readPair x i) by
    unfold readPair; fun_prop) b

noncomputable def pairLaw (d : ℕ) (q e : Param) := (law d q).prod (law d e)

lemma pair_prob (d : ℕ) : IsProbabilityMeasure (pairLaw d q e) := by
  unfold pairLaw law
  infer_instance

lemma pair_indep {s t : Finset (Bond d)} {A B : Set (Duo d)}
    (a : pairLocal s A) (b : pairLocal t B) (dis : Disjoint s t) :
    (pairLaw d q e).real (A ∩ B) = (pairLaw d q e).real A * (pairLaw d q e).real B := by
  obtain ⟨U,u,rfl⟩ := pair_repr a
  obtain ⟨V,v,rfl⟩ := pair_repr b
  let μ := fun b : Bool => bernoulliMeasure true false (if b then e else q)
  let ν := Measure.infinitePi (fun _ : Bond d => (μ false).prod (μ true))
  have mp : MeasurePreserving readPair (pairLaw d q e) ν :=
    ⟨by unfold readPair; fun_prop,two_layers (Bond d) μ⟩
  have h : iIndepFun (fun (i : Bond d) (x : Bond d → Bool × Bool) => x i) ν :=
    iIndepFun_infinitePi (X := fun _ (z : Bool × Bool) => z) (by fun_prop)
  let f := fun (s : Finset (Bond d)) (x : Bond d → Bool × Bool) (i : ↥s) => x i
  have eq := (h.indepFun_finset s t dis (by fun_prop)).measure_inter_preimage_eq_mul U V u v
  have m : ∀ s, Measurable (f s) := by intro; unfold f; fun_prop
  have l := (m s) u
  have r := (m t) v
  change (pairLaw d q e).real (readPair ⁻¹' (f s ⁻¹' U ∩ f t ⁻¹' V)) =
    (pairLaw d q e).real (readPair ⁻¹' (f s ⁻¹' U)) * (pairLaw d q e).real (readPair ⁻¹' (f t ⁻¹' V))
  rw [mp.measureReal_preimage (l.inter r).nullMeasurableSet,
    mp.measureReal_preimage l.nullMeasurableSet,mp.measureReal_preimage r.nullMeasurableSet]
  exact (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul

lemma pair_bound {A : Set (Duo d)} (ma : MeasurableSet A)
    {B : Set (Configuration d)} (mb : MeasurableSet B) {δ : ℝ} (hδ : 0 ≤ δ)
    (cond : ∀ ω ∉ B, (law d e).real (Prod.mk ω ⁻¹' A) ≤ δ) :
    (pairLaw d q e).real A ≤ (law d q).real B + δ := by
  let _ := law_prob d q
  let _ := law_prob d e
  let D := B ×ˢ (Set.univ : Set (Configuration d))
  have md : MeasurableSet D := mb.prod MeasurableSet.univ
  have hd : (pairLaw d q e).real D = (law d q).real B := by
    simp [Measure.real,D,pairLaw,Measure.prod_prod]
  have small : (pairLaw d q e).real (A \ D) ≤ δ := by
    unfold pairLaw Measure.real
    rw [Measure.prod_apply (ma.diff md)]
    apply le_trans _ (ENNReal.toReal_ofReal hδ).le
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply le_trans (b := ∫⁻ _ : Configuration d, ENNReal.ofReal δ ∂law d q)
    · apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · have : Prod.mk x ⁻¹' (A \ D) = ∅ := by ext; simp [D,hx]
        simp [this]
      apply le_trans (measure_mono (Set.preimage_mono Set.sdiff_subset))
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr (cond x hx)
    simp
  let _ := pair_prob q e d
  exact (measureReal_mono (show A ⊆ D ∪ (A \ D) by tauto_set) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hd.le small))

lemma color_pack {α β : Type} [Fintype β] [Nonempty β] (c : α → β) (s : Finset α) :
    ∃ t ⊆ s, s.card ≤ t.card * Fintype.card β ∧ ∀ x ∈ t, ∀ y ∈ t, c x = c y := by
  classical
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => (s.filter fun x => c x = b).card)
    univ_nonempty
  exact ⟨_,filter_subset (fun x => c x = b) s,by
    simpa using card_le_mul_card_image_of_maps_to (s := s) (t := univ) (f := c)
      (fun _ _ => mem_univ _) _ hb, fun _ hx _ hy =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

theorem rare_pairs {β : Type} [Fintype β] [Nonempty β]
    (c : Vertex d → β) (I : Vertex d → Finset (Bond d)) (G : Duo d → Vertex d → Prop)
    (loc : ∀ v, pairLocal (I v) {x | ¬ G x v})
    (dis : ∀ v w, v ≠ w → c v = c w → Disjoint (I v) (I w))
    (bad : ∀ v, (pairLaw d q e).real {x | ¬ G x v} ≤ ((1/36 : ℝ)^2)^Fintype.card β)
    (n : ℕ) : RareSites (pairLaw d q e) G n := by
  classical
  let _ := pair_prob q e d
  let A := fun t : Finset (Vertex d) => {x | ∀ v ∈ t, ¬ G x v}
  let δ := ((1/36 : ℝ)^2)^Fintype.card β
  have prod : ∀ t, (∀ v ∈ t, ∀ w ∈ t, c v = c w) → (pairLaw d q e).real (A t) ≤ δ^t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [A,Measure.real]
    | @insert v t hv ih =>
      intro same
      have sub := subset_insert v t
      have sep : Disjoint (I v) (t.biUnion I) := by
        apply disjoint_left.mpr
        intro i hi h
        obtain ⟨w,hw,m⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (dis v w (by rintro rfl; contradiction)
          (same v (mem_insert_self _ _) w (sub hw))) hi m
      have l : pairLocal (t.biUnion I) (A t) := fun x y eq h w hw =>
        loc w x y (fun i hi => eq i (mem_biUnion.mpr ⟨w,hw,hi⟩)) (h w hw)
      have eq : A (insert v t) = {x | ¬ G x v} ∩ A t := by ext; simp [A]
      rw [eq,pair_indep q e (loc v) l sep,card_insert_of_notMem hv,pow_succ']
      exact mul_le_mul (bad v) (ih fun _ h _ k => same _ (sub h) _ (sub k))
        measureReal_nonneg (by unfold δ; positivity)
  intro s _
  obtain ⟨t,sub,num,same⟩ := color_pack c s
  apply (measureReal_mono (show A s ⊆ A t from fun _ h v hv => h v (sub hv))
    (measure_ne_top _ _)).trans
  apply (prod t same).trans
  unfold δ
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) num

end VolumePath

namespace VolumePath
open Relation

def unitMove (a b : ℤ × ℤ) :=
  a.1 ≤ b.1+1 ∧ b.1 ≤ a.1+1 ∧ a.2 ≤ b.2+1 ∧ b.2 ≤ a.2+1 ∧
  (a.1 = b.1 ∨ a.2 = b.2)

def quad (P : Pt → Prop) (i j : ℕ) :=
  (P (i,j) ↔ P (i+1,j)) ∧ (P (i,j) ↔ P (i,j+1)) ∧ (P (i,j+1) ↔ P (i+1,j+1))

def tile (i j : ℕ) (p : Pt) := (p.1 = i ∨ p.1 = i+1) ∧ (p.2 = j ∨ p.2 = j+1)

lemma quad_zero (P : Pt → Prop) (X : Pt → ℤ) (i j : ℕ)
    (s : ∀ p, P p → X p ≤ 0) (t : ∀ p, ¬ P p → 0 ≤ X p)
    (h : ∀ a b, a ≤ j+1 → b ≤ i+1 →
      (X (i,a) ≤ X (i+1,a)+1 ∧ X (i+1,a) ≤ X (i,a)+1) ∧
      (X (b,j) ≤ X (b,j+1)+1 ∧ X (b,j+1) ≤ X (b,j)+1))
    (bad : ¬ quad P i j) : ∃ p, tile i j p ∧ X p = 0 := by
  by_contra! n
  have eq : ∀ a b, tile i j a → tile i j b → (X a ≤ X b + 1 ∧ X b ≤ X a + 1) →
      (P a ↔ P b) := by
    intro a b ha hb d
    have := n a ha
    have := n b hb
    constructor
    · intro pa
      by_contra pb
      have := s _ pa
      have := t _ pb
      omega
    intro pb
    by_contra pa
    have := s _ pb
    have := t _ pa
    omega
  have u := h j i (by omega) (by omega)
  have v := h (j+1) i le_rfl (by omega)
  exact bad ⟨eq _ _ (by simp [tile]) (by simp [tile]) u.1,
    eq _ _ (by simp [tile]) (by simp [tile]) u.2,
    eq _ _ (by simp [tile]) (by simp [tile]) v.1⟩

lemma quad_flux (P Q : Pt → Prop) (i j : ℕ) (h : quad P i j ∨ quad Q i j) :
    flux P (fun p => ¬ P p ∧ Q p) (i,j) (i+1,j) +
    flux P (fun p => ¬ P p ∧ Q p) (i+1,j) (i+1,j+1) =
    flux P (fun p => ¬ P p ∧ Q p) (i,j) (i,j+1) +
    flux P (fun p => ¬ P p ∧ Q p) (i,j+1) (i+1,j+1) := by
  classical
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · by_cases p : P (i,j) <;> simp [flux,← c,← b,← a,p]
  by_cases q : Q (i,j)
  · have e : ∀ x y, Q x → Q y → flux P (fun p => ¬ P p ∧ Q p) x y =
        (if P x then (1:ℤ) else 0) - (if P y then 1 else 0) := by
      intro x y u v
      by_cases k : P x <;> by_cases l : P y <;> simp [flux,k,l,u,v]
    rw [e _ _ q (a.mp q),e _ _ (a.mp q) (c.mp (b.mp q)),e _ _ q (b.mp q),
      e _ _ (b.mp q) (c.mp (b.mp q))]
    ring
  simp [flux,← c,← b,← a,q]

lemma tile_eq {i a b : ℕ} (f : ℕ → ℤ)
    (h : f i = f (i+1)) (u : a = i ∨ a = i+1) (v : b = i ∨ b = i+1) :
    f a = f b := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp [h]

theorem grid_meet (f g : ℕ → ℤ × ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : ∀ i < m, unitMove (f i) (f (i+1))) (hg : ∀ j < n, unitMove (g j) (g (j+1)))
    (x : ∀ j ≤ n, (f 0).1 ≤ (g j).1 ∧ (g j).1 ≤ (f m).1)
    (y : ∀ i ≤ m, (g 0).2 ≤ (f i).2 ∧ (f i).2 ≤ (g n).2) :
    ∃ i ≤ m, ∃ j ≤ n, f i = g j := by
  classical
  by_contra! miss
  let P := fun p : Pt => (f p.1).1 < (g p.2).1 ∨ p.1 = 0
  let Q := fun p : Pt => (g p.2).2 < (f p.1).2 ∨ p.2 = 0
  let F := flux P (fun p => ¬ P p ∧ Q p)
  have square : ∀ i < m, ∀ j < n, F (i,j) (i+1,j) + F (i+1,j) (i+1,j+1) =
      F (i,j) (i,j+1) + F (i,j+1) (i+1,j+1) := by
    intro i hi j hj
    apply quad_flux
    by_contra! h
    have a := hf i hi
    have b := hg j hj
    unfold unitMove at a b
    let X := fun p : Pt => (f p.1).1 - (g p.2).1
    let Y := fun p : Pt => (g p.2).2 - (f p.1).2
    have chooseZero : ∀ (R : Pt → Prop) (Z : Pt → ℤ), ¬ quad R i j →
        (∀ p, ¬ R p → 0 ≤ Z p) →
        (∀ p, tile i j p → R p → Z p ≤ 0) →
        (∀ u v, u ≤ j+1 → v ≤ i+1 →
          (Z (i,u) ≤ Z (i+1,u)+1 ∧ Z (i+1,u) ≤ Z (i,u)+1) ∧
          (Z (v,j) ≤ Z (v,j+1)+1 ∧ Z (v,j+1) ≤ Z (v,j)+1)) →
        ∃ p, tile i j p ∧ Z p = 0 := by
      intro R Z bad t s step
      let R' := fun p => if tile i j p then R p else Z p < 0
      have eq : quad R' i j ↔ quad R i j := by simp [quad,R',tile]
      apply quad_zero R' Z i j _ _ step (mt eq.mp bad)
      · intro p
        unfold R'
        split
        · exact s p (by assumption)
        exact le_of_lt
      intro p
      unfold R'
      split
      · exact t p
      exact le_of_not_gt
    obtain ⟨p,⟨pi,pj⟩,px⟩ := chooseZero P X h.1
      (by simp only [P,X]; intros; omega)
      (by rintro p ⟨_,u⟩; have := x p.2 (by omega); simp only [P,X]; rintro (h|h)
          · omega
          rw [h]; omega)
      (by simp only [X]; intros; omega)
    obtain ⟨q,⟨qi,qj⟩,qy⟩ := chooseZero Q Y h.2
      (by simp only [Q,Y]; intros; omega)
      (by rintro q ⟨u,_⟩; have := y q.1 (by omega); simp only [Q,Y]; rintro (h|h)
          · omega
          rw [h]; omega)
      (by simp only [Y]; intros; omega)
    have ex := sub_eq_zero.mp px
    have ey := sub_eq_zero.mp qy
    rcases a.2.2.2.2 with af|af <;> rcases b.2.2.2.2 with bg|bg
    · exact miss q.1 (by omega) q.2 (by omega) (Prod.ext
        ((tile_eq (fun k => (f k).1) af qi pi).trans
          (ex.trans (tile_eq (fun k => (g k).1) bg pj qj))) ey.symm)
    · exact miss q.1 (by omega) p.2 (by omega) (Prod.ext
        ((tile_eq (fun k => (f k).1) af qi pi).trans ex)
        (ey.symm.trans (tile_eq (fun k => (g k).2) bg qj pj)))
    · exact miss p.1 (by omega) q.2 (by omega) (Prod.ext
        (ex.trans (tile_eq (fun k => (g k).1) bg pj qj))
        ((tile_eq (fun k => (f k).2) af pi qi).trans ey.symm))
    exact miss p.1 (by omega) p.2 (by omega) (Prod.ext ex
      ((tile_eq (fun k => (f k).2) af pi qi).trans
        (ey.symm.trans (tile_eq (fun k => (g k).2) bg qj pj))))
  let row := fun j => ∑ i ∈ Finset.range m, F (i,j) (i+1,j)
  have same : ∀ j ≤ n, row j = row 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have t := telescope (fun i k => if k = 0 then F (i,j) (i+1,j)
        else if k = 1 then F (i,j) (i,j+1) else F (i,j+1) (i+1,j+1)) m
        (fun i hi => square i hi j hj)
      have l : F (0,j) (0,j+1) = 0 := by simp [F,flux,P]
      have r : F (m,j) (m,j+1) = 0 := by
        simp [F,flux,P,hm.ne',not_lt.mpr (x _ hj).2,not_lt.mpr (x j (by omega)).2]
      simp only [↓reduceIte,one_ne_zero,Nat.reduceEqDiff,l,r,add_zero,zero_add] at t
      exact t.symm.trans (ih (by omega))
  have top : row n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have u := Finset.mem_range.mp hi
    simp [F,flux,Q,hn.ne',not_lt.mpr (y i u.le).2,not_lt.mpr (y (i+1) u).2]
  have bot : row 0 = 1 := by
    have step : ∀ i, F (i,0) (i+1,0) =
        (if P (i,0) then (1:ℤ) else 0) - (if P (i+1,0) then 1 else 0) := by
      intro i
      simp only [F,flux,Q,or_true,and_true]
      split_ifs <;> omega
    simp only [row,step,Finset.sum_range_sub']
    simp [P,hm.ne',not_lt.mpr (x 0 (by omega)).2]
  exact zero_ne_one (top.symm.trans ((same n le_rfl).trans bot))

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Relation Finset

variable {d : ℕ} {ω η : Configuration d} {A B : Set (Vertex d)} {x y z : Vertex d}

def hop (ω : Configuration d) (A : Set (Vertex d)) (x y : Vertex d) :=
  OpenAdjacent ω x y ∧ x ∈ A ∧ y ∈ A

abbrev Way (ω : Configuration d) (A : Set (Vertex d)) := ReflTransGen (hop ω A)

lemma way_rev (w : Way ω A x y) : Way ω A y x := by
  induction w with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨⟨i,e⟩,a,b⟩ := h
    exact ih.head ⟨⟨i,e.symm⟩,b,a⟩

lemma way_inc (w : Way ω A x y) (h : ω ≤ η) (s : A ⊆ B) : Way η B x y :=
  ReflTransGen.mono (fun _ _ e => ⟨adj_mono h e.1,s e.2.1,s e.2.2⟩) _ _ w

lemma way_end (w : Way ω A x y) (h : x ∈ A) : y ∈ A := by
  cases w with
  | refl => exact h
  | tail _ e => exact e.2.2

noncomputable def betweenV (x y : Vertex d) := Icc (x ⊓ y) (x ⊔ y)

lemma between_iff : z ∈ betweenV x y ↔
    ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i) := by
  simp only [betweenV,mem_Icc,Pi.le_def,Pi.inf_apply,Pi.sup_apply,forall_and]

noncomputable def column (x y : Vertex d) := betweenV x y ×ˢ (univ : Finset (Fin d))

lemma column_size {k : ℕ} (small : ∀ i, x i ≤ y i + k ∧ y i ≤ x i + k) :
    (column x y).card ≤ (k+1)^d*d := by
  rw [column,card_product,card_univ,Fintype.card_fin,betweenV,Pi.card_Icc]
  apply Nat.mul_le_mul_right
  have eq : (k+1)^d = ∏ _ : Fin d, (k+1) := by simp
  rw [eq]
  apply prod_le_prod'
  intro i _
  simp only [Int.card_Icc,Pi.inf_apply,Pi.sup_apply]
  have := small i
  omega

lemma column_connect (sub : ∀ z ∈ betweenV x y, z ∈ A) (full : ω ∈ fully (column x y)) :
    Way ω A x y := by
  let C := betweenV x y
  have climb : ∀ t : Vertex d, t ∈ C → ∀ n : ℕ, (∑ i, (t i - min (x i) (y i)).toNat) = n →
      Way ω A (x ⊓ y) t := by
    intro t ht n
    induction n generalizing t with
    | zero =>
      intro e
      have eq : x ⊓ y = t := by
        funext i
        have h := between_iff.mp ht i
        have u := (sum_eq_zero_iff_of_nonneg
          (fun i _ => Nat.zero_le (t i - min (x i) (y i)).toNat)).mp e i (mem_univ _)
        change min (x i) (y i) = t i
        omega
      rw [eq]
    | succ n ih =>
      intro e
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne (Nat.succ_ne_zero _))
      let a := t - Pi.single i (1:ℤ)
      have ha : a ∈ C := by
        apply between_iff.mpr
        intro j
        have h := between_iff.mp ht j
        simp only [a,Pi.sub_apply,Pi.single_apply]
        split_ifs with u
        · subst j; omega
        omega
      have sum : (∑ j, (a j - min (x j) (y j)).toNat) = n := by
        have r : (∑ j, (t j - min (x j) (y j)).toNat) =
            ∑ j, ((a j - min (x j) (y j)).toNat + if j = i then 1 else 0) := by
          apply sum_congr rfl
          intro j _
          simp only [a,Pi.sub_apply,Pi.single_apply]
          split_ifs with u
          · subst j; omega
          omega
        rw [sum_add_distrib] at r
        simp at r
        omega
      exact (ih a ha sum).tail ⟨⟨i,.inl ⟨full _ (mem_product.mpr ⟨ha,mem_univ _⟩),
        by simp [a]⟩⟩,sub _ ha,sub _ ht⟩
  exact (way_rev (climb x (between_iff.mpr (by intro i; omega)) _ rfl)).trans
    (climb y (between_iff.mpr (by intro i; omega)) _ rfl)

lemma adj_move (a b : Fin d) (ab : a ≠ b) (h : OpenAdjacent ω x y) :
    unitMove (x a,x b) (y a,y b) := by
  obtain ⟨i,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h <;>
    simp only [unitMove,Pi.add_apply,Pi.single_apply] <;> split_ifs <;> omega

lemma walk_coords (w : Way ω A x y) (hx : x ∈ A) :
    ∃ (m : ℕ) (f : ℕ → Vertex d), f 0 = x ∧ f m = y ∧
    (∀ i ≤ m, f i ∈ A ∧ Way ω A x (f i)) ∧
    (∀ i < m, OpenAdjacent ω (f i) (f (i+1))) := by
  obtain ⟨s,r⟩ := route_of_reach w
  obtain ⟨m,f,_,l,h,u,e,_⟩ := r.enumerate
  refine ⟨m,f,l,h,?_,fun i hi => (e i hi).1⟩
  intro i
  induction i with
  | zero => intro; rw [l]; exact ⟨hx,.refl⟩
  | succ i ih =>
    intro hi
    exact ⟨(e i hi).2.2,(ih (by omega)).2.tail (e i hi)⟩

theorem way_meet (a b : Fin d) (ab : a ≠ b) {u v : Vertex d}
    (h : Way ω A x y) (l : x ∈ A) (g : Way ω B u v) (m : u ∈ B)
    (wide : x a < y a) (tall : u b < v b)
    (s : ∀ z ∈ B, x a ≤ z a ∧ z a ≤ y a) (t : ∀ z ∈ A, u b ≤ z b ∧ z b ≤ v b) :
    ∃ z ∈ A, ∃ w ∈ B, Way ω A x z ∧ Way ω B u w ∧ z a = w a ∧ z b = w b := by
  obtain ⟨k,f,f0,fk,fm,fe⟩ := walk_coords h l
  obtain ⟨r,j,j0,jr,jm,je⟩ := walk_coords g m
  have kp : 0 < k := by
    by_contra! bad
    rw [show k = 0 by omega,f0] at fk
    rw [fk] at wide
    omega
  have rp : 0 < r := by
    by_contra! bad
    rw [show r = 0 by omega,j0] at jr
    rw [jr] at tall
    omega
  obtain ⟨i,hi,o,ho,eq⟩ := grid_meet (fun i => (f i a,f i b)) (fun i => (j i a,j i b))
    k r kp rp (fun i h => adj_move a b ab (fe i h)) (fun i h => adj_move a b ab (je i h))
    (by intro i hi; rw [f0,fk]; exact s _ (jm i hi).1)
    (by intro i hi; rw [j0,jr]; exact t _ (fm i hi).1)
  exact ⟨_,(fm i hi).1,_,(jm o ho).1,(fm i hi).2,(jm o ho).2,Prod.mk.inj eq⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset Relation

structure Tiling (d : ℕ) where
  W : Fin d → ℕ
  pos : ∀ i, 0 < W i

variable {d : ℕ}

def forward (u : Vertex d) (i : Fin d) := u + Pi.single i 1

lemma forward_le (u : Vertex d) (i j : Fin d) :
    u j ≤ forward u i j ∧ forward u i j ≤ u j + 1 := by
  simp only [forward,Pi.add_apply,Pi.single_apply]
  split <;> omega

def agrees (A : Set (Vertex d)) (ω η : Configuration d) :=
  ∀ x ∈ A, ∀ i, ω (x,i) = η (x,i)

lemma way_agree {A : Set (Vertex d)} {ω η : Configuration d} {x y : Vertex d}
    (e : agrees A ω η) (h : Way ω A x y) : Way η A x y := by
  refine ReflTransGen.mono ?_ _ _ h
  rintro a b ⟨⟨i,⟨t,r⟩|⟨t,r⟩⟩,ha,hb⟩
  · exact ⟨⟨i,.inl ⟨(e _ ha i).symm.trans t,r⟩⟩,ha,hb⟩
  exact ⟨⟨i,.inr ⟨(e _ hb i).symm.trans t,r⟩⟩,ha,hb⟩

namespace Tiling
variable (T : Tiling d)

def lo (u : Vertex d) : Vertex d := fun j => u j * T.W j
def hi (u : Vertex d) : Vertex d := fun j => T.lo u j + T.W j - 1
def room (u : Vertex d) : Set (Vertex d) := Set.Icc (T.lo u) (T.hi u)
def hall (u : Vertex d) (i : Fin d) := T.room u ∪ T.room (forward u i)
def owner (x : Vertex d) : Vertex d := fun j => x j / T.W j

lemma home (u : Vertex d) : T.lo u ∈ T.room u := by
  refine ⟨le_rfl,fun i => ?_⟩
  change T.lo u i ≤ T.lo u i + (T.W i : ℤ) - 1
  have := T.pos i
  omega

lemma owned {u x : Vertex d} (h : x ∈ T.room u) : T.owner x = u := by
  funext i
  apply (Int.ediv_eq_iff_of_pos (show (0:ℤ) < T.W i by exact_mod_cast T.pos i)).mpr
  refine ⟨h.1 i,?_⟩
  have a : x i ≤ T.hi u i := h.2 i
  unfold hi lo at a
  omega

lemma shifted (u : Vertex d) (i j : Fin d) :
    T.lo (forward u i) j = T.lo u j + if j = i then (T.W j : ℤ) else 0 := by
  simp only [lo,forward,Pi.add_apply,Pi.single_apply]
  split <;> ring

lemma hall_iff {u x : Vertex d} {i : Fin d} :
    x ∈ T.hall u i ↔ T.lo u ≤ x ∧ x ≤ T.hi (forward u i) := by
  have s : ∀ j, T.lo u j ≤ T.lo (forward u i) j := by
    intro j
    rw [shifted]
    split <;> omega
  constructor
  · rintro (h|h)
    · exact ⟨h.1,fun j => (h.2 j).trans (sub_le_sub (add_le_add_left (s j) _) le_rfl)⟩
    exact ⟨fun j => (s j).trans (h.1 j),h.2⟩
  rintro ⟨a,b⟩
  by_cases h : x i ≤ T.hi u i
  · left
    refine ⟨a,fun j => ?_⟩
    by_cases e : j = i
    · exact e.symm ▸ h
    simpa [hi,shifted,e] using b j
  right
  refine ⟨fun j => ?_,b⟩
  rw [shifted]
  split_ifs with e
  · subst j; change ¬ x i ≤ T.lo u i + (T.W i : ℤ) - 1 at h; change T.lo u i + (T.W i : ℤ) ≤ x i; omega
  simpa using a j

lemma hall_between {u x y : Vertex d} {i : Fin d}
    (hx : x ∈ T.hall u i) (hy : y ∈ T.hall u i) :
    ∀ z ∈ betweenV x y, z ∈ T.hall u i := by
  intro z hz
  obtain ⟨a,b⟩ := T.hall_iff.mp hx
  obtain ⟨c,e⟩ := T.hall_iff.mp hy
  exact T.hall_iff.mpr ⟨fun j => (le_min (a j) (c j)).trans (between_iff.mp hz j).1,
    fun j => (between_iff.mp hz j).2.trans (max_le (b j) (e j))⟩

def size := univ.sup T.W + 1

lemma fits {n : ℕ} {u x : Vertex d} (hu : cell n u) (h : x ∈ T.room u) :
    cell (T.size*n) x := by
  intro j
  obtain ⟨a,b⟩ := hu j
  have t : T.W j ≤ T.size := (le_sup (f := T.W) (mem_univ j)).trans (Nat.le_succ _)
  have ub : (u j + 1) * T.W j ≤ (T.size:ℤ)*n := by
    rw [mul_comm (T.size:ℤ)]
    exact mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  rw [add_mul,one_mul] at ub
  have l : T.lo u j ≤ x j := h.1 j
  have r : x j ≤ T.hi u j := h.2 j
  unfold hi lo at r
  unfold lo at l
  have := mul_nonneg a (Int.natCast_nonneg (T.W j))
  rw [Nat.cast_mul]
  omega

noncomputable def watch (u : Vertex d) : Finset (Bond d) :=
  ((Icc u (fun j => u j + 2)).biUnion fun v => Icc (T.lo v) (T.hi v)) ×ˢ univ

lemma watched {u v x : Vertex d} (i : Fin d) (h : x ∈ T.room v)
    (p : ∀ j, u j ≤ v j ∧ v j ≤ u j + 2) : (x,i) ∈ T.watch u :=
  mem_product.mpr ⟨mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨fun j => (p j).1,fun j => (p j).2⟩,
    mem_Icc.mpr h⟩,mem_univ _⟩

def shade (u : Vertex d) : Fin d → Fin 3 := fun j => ⟨(u j % 3).toNat,by omega⟩

lemma separate (u v : Vertex d) (ne : u ≠ v) (eq : shade u = shade v) :
    Disjoint (T.watch u) (T.watch v) := by
  apply disjoint_left.mpr
  rintro ⟨x,i⟩ h k
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (mem_product.mp h).1
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (mem_product.mp k).1
  have e : a = b := (T.owned (x := x) (mem_Icc.mp xa)).symm.trans
    (T.owned (mem_Icc.mp xb))
  subst b
  apply ne
  funext j
  have l : u j ≤ a j := (mem_Icc.mp ha).1 j
  have r : a j ≤ u j + 2 := (mem_Icc.mp ha).2 j
  have p : v j ≤ a j := (mem_Icc.mp hb).1 j
  have t : a j ≤ v j + 2 := (mem_Icc.mp hb).2 j
  have c : (u j % 3).toNat = (v j % 3).toNat := congrArg Fin.val (congrFun eq j)
  omega

end Tiling
end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset Relation MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

def merged (x : Duo d) : Configuration d := fun b => x.1 b || x.2 b

structure Anchor (T : Tiling d) where
  rep : Configuration d → Vertex d → Vertex d
  valid : ∀ ω u, rep ω u ∈ T.room u
  reads : ∀ ω η u, (∀ i, agrees (T.hall u i) ω η) → rep ω u = rep η u

namespace Anchor
variable {T : Tiling d} (R : Anchor T)

def joins (x : Duo d) (u : Vertex d) (i : Fin d) :=
  Way (merged x) (T.hall u i) (R.rep x.1 u) (R.rep x.1 (forward u i))

def good (x : Duo d) (u : Vertex d) := ∀ i, R.joins x u i

lemma joins_local (u : Vertex d) (i : Fin d) :
    pairLocal (T.watch u) {x | ¬ R.joins x u i} := by
  intro x y e bad h
  have eq : ∀ v, (∀ j, u j ≤ v j ∧ v j ≤ u j + 1) → ∀ k, ∀ z ∈ T.hall v k,
      ∀ l, readPair x (z,l) = readPair y (z,l) := by
    intro v hv k z hz l
    apply e
    rcases hz with hz|hz
    · exact T.watched _ hz (by intro j; have := hv j; omega)
    exact T.watched _ hz (by intro j; have := hv j; have := forward_le v k j; omega)
  have rep : ∀ v, (∀ j, u j ≤ v j ∧ v j ≤ u j + 1) → R.rep x.1 v = R.rep y.1 v :=
    fun v hv => R.reads _ _ _ fun k z hz l => congrArg Prod.fst (eq v hv k z hz l)
  have self : ∀ j, u j ≤ u j ∧ u j ≤ u j + 1 := by intro; omega
  apply bad
  unfold joins
  rw [rep u self,rep _ (forward_le u i)]
  exact way_agree (fun z hz l => congrArg eitherBit (eq u self i z hz l).symm) h

lemma makes_blocks (x : Duo d) (k : ℕ) :
    Blocks (merged x) (32*k) (T.size*32*k) (R.good x) := by
  rw [mul_assoc]
  refine ⟨T.owner,R.rep x.1,fun u hu _ =>
    ⟨T.owned (R.valid _ _),T.fits hu (R.valid _ _)⟩,?_⟩
  rintro u v cu gu cv gv ⟨i,uv⟩
  have h : Way (merged x) (T.room u ∪ T.room v) (R.rep x.1 u) (R.rep x.1 v) := by
    rcases uv with rfl|rfl
    · exact gu i
    rw [Set.union_comm]
    exact way_rev (gv i)
  have m : ∀ z ∈ T.room u ∪ T.room v,
      cell (T.size*(32*k)) z ∧ (T.owner z = u ∨ T.owner z = v) := by
    rintro z (a|b)
    · exact ⟨T.fits cu a,.inl (T.owned a)⟩
    exact ⟨T.fits cv b,.inr (T.owned b)⟩
  exact ReflTransGen.mono (fun _ _ a =>
    ⟨a.1,(m _ a.2.1).1,(m _ a.2.2).1,(m _ a.2.1).2,(m _ a.2.2).2⟩) _ _ h

def offers (ω : Configuration d) (u : Vertex d) (i : Fin d) (r L : ℕ) :=
  ∃ S : Fin r → Finset (Bond d), (∀ t, (S t).Nonempty ∧ (S t).card ≤ L) ∧
    (∀ t t', t ≠ t' → Disjoint (S t) (S t')) ∧
    ∀ t η, η ∈ fully (S t) → R.joins (ω,η) u i

lemma offer_bound (e : Param) {ω : Configuration d} {u : Vertex d} {i : Fin d} {r L : ℕ}
    (h : R.offers ω u i r L) :
    (law d e).real {η | ¬ R.joins (ω,η) u i} ≤ (1-e.val^L)^r := by
  classical
  let _ := law_prob d e
  obtain ⟨S,n,dis,ok⟩ := h
  let V := univ.image S
  have inj : Function.Injective S := by
    intro t j eq
    by_contra ne
    obtain ⟨b,hb⟩ := (n t).1
    exact disjoint_left.mp (dis t j ne) hb (eq ▸ hb)
  apply le_trans _ (sprinkle_bound e V _ _ _)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro η bad s hs full
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact bad (ok t η full)
  · intro s hs t ht ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    exact dis a b (mt (congrArg S) ne)
  · simp [V,card_image_of_injective _ inj]
  intro s hs
  obtain ⟨t,_,rfl⟩ := mem_image.mp hs
  exact (n t).2

def prepared (q : Param) (δ : ℝ) (r L : ℕ) :=
  ∀ u i, ∃ B : Set (Configuration d), MeasurableSet B ∧ (law d q).real B ≤ δ ∧
    ∀ ω ∉ B, R.offers ω u i r L

lemma prepared_bad (q e : Param) {δ : ℝ} {r L : ℕ} (h : R.prepared q δ r L)
    (small : (1-e.val^L)^r ≤ δ) (u : Vertex d) :
    (pairLaw d q e).real {x | ¬ R.good x u} ≤ d*(δ+δ) := by
  let _ := pair_prob q e d
  let A := fun i => {x | ¬ R.joins x u i}
  have sub : {x | ¬ R.good x u} ⊆ ⋃ i ∈ univ, A i := by
    intro x bad
    obtain ⟨i,hx⟩ := not_forall.mp bad
    exact Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hx⟩
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have eq : (d:ℝ)*(δ+δ) = ∑ _i : Fin d, (δ+δ) := by simp [mul_add]
  rw [eq]
  apply sum_le_sum
  intro i _
  obtain ⟨B,m,b,s⟩ := h u i
  exact (pair_bound q e (pair_meas (R.joins_local u i)) m
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ e.property.1 e.property.2)) _)
    (fun ω hw => R.offer_bound e (s ω hw))).trans (add_le_add b small)

end Anchor

theorem reduce_offers (hd : 2 ≤ d) (q p : Param) (lt : q.val < p.val) (L : ℕ)
    (h : ∀ r : ℕ, 0 < r → ∀ δ : ℝ, 0 < δ → ∃ (T : Tiling d) (R : Anchor T),
      R.prepared q δ r L) : Goal d p := by
  let e := sprinkleRate q p lt
  let _ := pair_prob q e d
  let b := ((1/36 : ℝ)^2)^Fintype.card (Fin d → Fin 3)
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let δ := b/(2*d)
  have pos : 0 < δ := by unfold δ b; positivity
  obtain ⟨r,hr⟩ := sprinkle_scale e (rate_pos q p lt) L pos
  obtain ⟨T,R,hR⟩ := h (r+1) (by omega) δ pos
  have small : (1-e.val^L)^(r+1) ≤ δ :=
    (pow_le_pow_of_le_one (sub_nonneg.mpr (pow_le_one₀ e.property.1 e.property.2))
      (sub_le_self _ (pow_nonneg e.property.1 _)) (Nat.le_succ r)).trans hr.le
  have rare : ∀ n, RareSites (pairLaw d q e) R.good n := by
    apply rare_pairs q e Tiling.shade T.watch _ _ T.separate
    · intro v
      apply (R.prepared_bad q e hR small v).trans
      change (d:ℝ)*(δ+δ) ≤ b
      unfold δ
      exact le_of_eq (by field_simp; ring)
    intro v x y eq bad g
    obtain ⟨i,m⟩ := not_forall.mp bad
    exact R.joins_local v i x y eq m (g i)
  apply reduce_coupling hd (C := T.size*32) (by unfold Tiling.size; positivity)
    (fun _ => 0) tendsto_const_nhds
  filter_upwards with k
  refine ⟨Duo d,inferInstance,pairLaw d q e,merged,R.good,inferInstance,
    ⟨by unfold merged; fun_prop,sprinkle_law d q p lt⟩,rare _,?_⟩
  simp [R.makes_blocks]

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset Relation MeasureTheory

variable {d r K : ℕ}

def spans (ω : Configuration d) (A : Set (Vertex d)) (a : Fin d) (l h : ℤ) (x : Vertex d) :=
  x ∈ A ∧ x a = l ∧ ∃ y, y a = h ∧ Way ω A x y

lemma spans_agree {ω η : Configuration d} {A : Set (Vertex d)} {a : Fin d}
    {l h : ℤ} {x : Vertex d} (e : agrees A ω η) (s : spans ω A a l h x) :
    spans η A a l h x := by
  obtain ⟨m,k,y,t,w⟩ := s
  exact ⟨m,k,y,t,way_agree e w⟩

structure Strips (d r K : ℕ) extends Tiling d where
  a : Fin d
  b : Fin d
  ab : a ≠ b
  wide : 2 ≤ W a
  tall : 2 ≤ W b
  thin : ∀ i, i ≠ a → i ≠ b → W i ≤ K
  band : Vertex d → Fin r → Set ℤ
  sep : ∀ u s t, s ≠ t → Disjoint (band u s) (band u t)

namespace Strips
variable (S : Strips d r K)

def horiz (ω : Configuration d) (u x : Vertex d) :=
  spans ω (S.room u) S.a (S.lo u S.a) (S.hi u S.a) x ∧
  spans ω (S.hall u S.a) S.a (S.lo u S.a) (S.hi (forward u S.a) S.a) x

def north (u : Vertex d) (i : Fin d) (t : Fin r) :=
  {z ∈ S.hall u i | S.lo (forward u i) S.a ≤ z S.a ∧
    z S.a ≤ S.hi (forward u i) S.a ∧ z S.a ∈ S.band (forward u i) t}

def vert (ω : Configuration d) (u : Vertex d) (i : Fin d) (t : Fin r) :=
  ∃ x, spans ω (S.north u i t) S.b (S.lo u S.b) (S.hi (forward u i) S.b) x

lemma horiz_eq (u : Vertex d) {ω η : Configuration d} (e : agrees (S.hall u S.a) ω η) :
    S.horiz ω u = S.horiz η u := by
  have f : agrees (S.hall u S.a) η ω := fun x h i => (e x h i).symm
  funext x
  exact propext ⟨fun h =>
    ⟨spans_agree (fun z hz => e z (.inl hz)) h.1,spans_agree e h.2⟩,fun h =>
    ⟨spans_agree (fun z hz => f z (.inl hz)) h.1,spans_agree f h.2⟩⟩

open scoped Classical in
noncomputable def pick (u : Vertex d) (P : Vertex d → Prop) :=
  if h : ∃ x, P x ∧ x ∈ S.room u then Classical.choose h else S.lo u

noncomputable def anchor : Anchor S.toTiling where
  rep ω u := S.pick u (S.horiz ω u)
  valid ω u := by
    unfold pick
    split
    · rename_i h; exact (Classical.choose_spec h).2
    exact S.home _
  reads ω η u h := by rw [S.horiz_eq u (h S.a)]

lemma chosen {u : Vertex d} {ω : Configuration d} (h : ∃ x, S.horiz ω u x) :
    S.horiz ω u (S.anchor.rep ω u) := by
  obtain ⟨x,hx⟩ := h
  have a : ∃ y, S.horiz ω u y ∧ y ∈ S.room u := ⟨x,hx,hx.1.1⟩
  change S.horiz ω u (S.pick u (S.horiz ω u))
  rw [pick,dif_pos a]
  exact (Classical.choose_spec a).1

lemma span_hall {u x : Vertex d} {ω : Configuration d} (i : Fin d) (h : S.horiz ω u x) :
    spans ω (S.hall u i) S.a (S.lo u S.a) (S.hi (forward u i) S.a) x := by
  by_cases e : S.a = i
  · subst i; exact h.2
  obtain ⟨⟨m,l,y,t,w⟩,_⟩ := h
  exact ⟨.inl m,l,y,by simpa [Tiling.hi,Tiling.shifted,e] using t,
    way_inc w le_rfl Set.subset_union_left⟩

lemma close {u x y : Vertex d} {i : Fin d} (hx : x ∈ S.hall u i) (hy : y ∈ S.hall u i)
    (a : x S.a = y S.a) (b : x S.b = y S.b) :
    (column x y).card ≤ (2*K+1)^d*d := by
  apply column_size
  intro j
  by_cases ja : j = S.a
  · subst j; omega
  by_cases jb : j = S.b
  · subst j; omega
  have m := S.thin j ja jb
  have bounds : ∀ z ∈ S.hall u i, S.lo u j ≤ z j ∧ z j ≤ S.lo u j + ↑(2*K) := by
    intro z hz
    obtain ⟨l,h⟩ := S.hall_iff.mp hz
    have t : z j ≤ S.hi (forward u i) j := h j
    rw [Tiling.hi,Tiling.shifted] at t
    exact ⟨l j,by split_ifs at t <;> omega⟩
  have := bounds _ hx
  have := bounds _ hy
  omega

lemma bridge {u x y : Vertex d} {i : Fin d} {t : Fin r} {ω : Configuration d}
    {A : Set (Vertex d)} {l : ℤ} (sub : A ⊆ S.hall u i)
    (le : l ≤ S.lo (forward u i) S.a) (lt : l < S.hi (forward u i) S.a)
    (h : spans ω A S.a l (S.hi (forward u i) S.a) x)
    (v : spans ω (S.north u i t) S.b (S.lo u S.b) (S.hi (forward u i) S.b) y) :
    ∃ C : Finset (Bond d), C.Nonempty ∧ C.card ≤ (2*K+1)^d*d ∧
      (∀ e ∈ C, e.1 S.a ∈ S.band (forward u i) t) ∧
      ∀ η ∈ fully C, Way (merged (ω,η)) (S.hall u i) x y := by
  obtain ⟨hx,ex,p,ep,hp⟩ := h
  obtain ⟨hy,ey,q,eq,hq⟩ := v
  have tall : y S.b < q S.b := by
    rw [ey,eq,Tiling.hi,Tiling.shifted]
    have := S.tall
    split <;> omega
  obtain ⟨z,hz,w,hw,hz',hw',a,b⟩ := way_meet S.a S.b S.ab hp hx hq hy
    (by rwa [ex,ep]) tall (by
      intro z m
      rw [ex,ep]
      exact ⟨le.trans m.2.1,m.2.2.1⟩) (by
      intro z m
      rw [ey,eq]
      have k := S.hall_iff.mp (sub m)
      exact ⟨k.1 _,k.2 _⟩)
  refine ⟨column z w,⟨(z,S.a),mem_product.mpr ⟨between_iff.mpr (by intro; exact ⟨min_le_left _ _, le_max_left _ _⟩),mem_univ _⟩⟩,
    S.close (sub hz) hw.1 a b,?_,?_⟩
  · intro e he
    have k := between_iff.mp (mem_product.mp he).1 S.a
    rw [show e.1 S.a = w S.a by omega]
    exact hw.2.2.2
  intro η hη
  have bb : ∀ x y : Bool, x ≤ (x || y) ∧ y ≤ (x || y) := by decide
  have l1 : ω ≤ merged (ω,η) := fun j => (bb _ (η j)).1
  have l2 : η ≤ merged (ω,η) := fun j => (bb (ω j) _).2
  apply (way_inc hz' l1 sub).trans
  apply (way_inc (column_connect (S.hall_between (sub hz) hw.1) hη) l2 Set.Subset.rfl).trans
  exact way_inc (way_rev hw') l1 (fun _ h => h.1)

theorem two_bridges {ω : Configuration d} {u : Vertex d} {i : Fin d}
    (h : ∃ x, S.horiz ω u x) (k : ∃ x, S.horiz ω (forward u i) x)
    (v : ∀ t, S.vert ω u i t) :
    S.anchor.offers ω u i r (2*((2*K+1)^d*d)) := by
  have le : S.lo u S.a ≤ S.lo (forward u i) S.a := by
    rw [Tiling.shifted]
    split <;> omega
  have lt : S.lo (forward u i) S.a < S.hi (forward u i) S.a := by
    rw [Tiling.hi]
    have := S.wide
    omega
  choose y hy using v
  choose C hc sc bc jc using fun t =>
    S.bridge Set.Subset.rfl le (le.trans_lt lt) (S.span_hall i (S.chosen h)) (hy t)
  choose D hd sd bd jd using fun t =>
    S.bridge Set.subset_union_right le_rfl lt (S.chosen k).1 (hy t)
  let E := fun t => C t ∪ D t
  have banded : ∀ t, ∀ e ∈ E t, e.1 S.a ∈ S.band (forward u i) t :=
    fun t e m => (mem_union.mp m).elim (bc t e) (bd t e)
  refine ⟨E,fun t => ⟨(hc t).mono subset_union_left,?_⟩,?_,?_⟩
  · apply (card_union_le _ _).trans
    have := sc t
    have := sd t
    omega
  · intro s t ne
    exact disjoint_left.mpr fun e he hf =>
      Set.disjoint_left.mp (S.sep _ _ _ ne) (banded s e he) (banded t e hf)
  intro t η full
  exact (jc t η (fun _ m => full _ (mem_union.mpr (.inl m)))).trans
    (way_rev (jd t η (fun _ m => full _ (mem_union.mpr (.inr m)))))

end Strips
end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset Relation MeasureTheory

variable {d r K : ℕ}

lemma cut_way {ω : Configuration d} {A : Set (Vertex d)} {x y : Vertex d}
    (a : Fin d) (l : ℤ) (lx : x a ≤ l) (w : Way ω A x y) (h : l ≤ y a) :
    ∃ z, z a = l ∧ Way ω {v ∈ A | v a ≤ l} x z := by
  have aux : ∀ v, Way ω A x v →
      (∃ z, z a = l ∧ Way ω {v ∈ A | v a ≤ l} x z) ∨
      (v a < l ∧ Way ω {v ∈ A | v a ≤ l} x v) := by
    intro v p
    induction p with
    | refl =>
      rcases lx.eq_or_lt with e|e
      · exact .inl ⟨x,e,.refl⟩
      exact .inr ⟨e,.refl⟩
    | @tail u v _ e ih =>
      rcases ih with r|⟨lt,t⟩
      · exact .inl r
      have k : v a ≤ l := by
        obtain ⟨i,⟨_,g⟩|⟨_,g⟩⟩ := e.1 <;> have z := congrFun g a <;>
          simp only [Pi.add_apply,Pi.single_apply] at z <;> split_ifs at z <;> omega
      have q := t.tail (c := v) ⟨e.1,⟨e.2.1,lt.le⟩,e.2.2,k⟩
      rcases k.eq_or_lt with m|m
      · exact .inl ⟨v,m,q⟩
      exact .inr ⟨m,q⟩
  exact (aux _ w).resolve_right fun u => (not_lt.mpr h) u.1

namespace Strips
variable (S : Strips d r K)

def across (ω : Configuration d) (u : Vertex d) :=
  ∃ x, spans ω (S.hall u S.a) S.a (S.lo u S.a) (S.hi (forward u S.a) S.a) x

lemma prefix_horiz {ω : Configuration d} {u : Vertex d} (h : S.across ω u) :
    ∃ x, S.horiz ω u x := by
  obtain ⟨x,hx⟩ := h
  have sub : {z ∈ S.hall u S.a | z S.a ≤ S.hi u S.a} ⊆ S.room u := by
    rintro z ⟨m,le⟩
    obtain ⟨l,b⟩ := S.hall_iff.mp m
    refine ⟨l,fun j => ?_⟩
    by_cases e : j = S.a
    · subst j; exact le
    simpa [Tiling.hi,Tiling.shifted,e] using b j
  have l : x S.a ≤ S.hi u S.a := by
    rw [hx.2.1,Tiling.hi]
    have := S.wide
    omega
  obtain ⟨y,e,w⟩ := hx.2.2
  have t : S.hi u S.a ≤ y S.a := by
    rw [e,Tiling.hi,Tiling.hi,Tiling.shifted,if_pos rfl]
    omega
  obtain ⟨z,ez,p⟩ := cut_way S.a _ l w t
  exact ⟨x,⟨sub ⟨hx.1,l⟩,hx.2.1,z,ez,way_inc p le_rfl sub⟩,hx⟩

lemma measurable_across (u : Vertex d) : MeasurableSet {ω | ¬ S.across ω u} := by
  apply local_meas (s := S.watch u)
  rintro ω η e bad ⟨x,hx⟩
  apply bad
  refine ⟨x,spans_agree ?_ hx⟩
  rintro z (h|h) j
  · exact (e _ (S.watched j h (by intro; omega))).symm
  exact (e _ (S.watched j h (by intro k; have := forward_le u S.a k; omega))).symm

lemma measurable_vert (u : Vertex d) (i : Fin d) (t : Fin r) :
    MeasurableSet {ω | ¬ S.vert ω u i t} := by
  apply local_meas (s := S.watch u)
  rintro ω η e bad ⟨x,hx⟩
  apply bad
  refine ⟨x,spans_agree ?_ hx⟩
  intro z hz j
  rcases hz.1 with h|h
  · exact (e _ (S.watched j h (by intro; omega))).symm
  exact (e _ (S.watched j h (by intro k; have := forward_le u i k; omega))).symm

def reliable (q : Param) (ε : ℝ) :=
  (∀ u, (law d q).real {ω | ¬ S.across ω u} ≤ ε) ∧
  ∀ u i t, (law d q).real {ω | ¬ S.vert ω u i t} ≤ ε

lemma ready (q : Param) {ε : ℝ} (h : S.reliable q ε) :
    S.anchor.prepared q ((r+2 : ℝ)*ε) r (2*((2*K+1)^d*d)) := by
  let _ := law_prob d q
  intro u i
  let A := fun v => {ω | ¬ S.across ω v}
  let B := fun t => {ω | ¬ S.vert ω u i t}
  refine ⟨(A u ∪ A (forward u i)) ∪ (⋃ t ∈ univ, B t),
    ((S.measurable_across u).union (S.measurable_across _)).union
      (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => S.measurable_vert u i t),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    have a := (measureReal_union_le (μ := law d q) (A u) (A (forward u i))).trans
      (add_le_add (h.1 u) (h.1 _))
    have b := (measureReal_biUnion_finset_le (μ := law d q) univ B).trans
      (sum_le_sum (fun t _ => h.2 u i t))
    apply (add_le_add a b).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  intro ω hw
  apply S.two_bridges
  · exact S.prefix_horiz (Classical.byContradiction fun m => hw (.inl (.inl m)))
  · exact S.prefix_horiz (Classical.byContradiction fun m => hw (.inl (.inr m)))
  intro t
  exact Classical.byContradiction fun m => hw (.inr (Set.mem_iUnion₂.mpr ⟨t,mem_univ _,m⟩))

end Strips

def SlabInput (d : ℕ) (q : Param) :=
  ∃ K, ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ S : Strips d r K, S.reliable q ε

theorem reduce_slab (hd : 2 ≤ d) (q p : Param) (lt : q.val < p.val) (slab : SlabInput d q) :
    Goal d p := by
  obtain ⟨K,h⟩ := slab
  apply reduce_offers hd q p lt (2*((2*K+1)^d*d))
  intro r hr δ hδ
  obtain ⟨S,s⟩ := h r hr (δ/(r+2)) (by positivity)
  have b := S.ready q s
  rw [mul_div_cancel₀ _ (by positivity : (r:ℝ)+2 ≠ 0)] at b
  exact ⟨_,S.anchor,b⟩

end VolumePath

namespace VolumePath
open Finset Relation

noncomputable def risk := ((1/36 : ℝ)^2)

lemma risk_bounds : 0 < risk ∧ risk < 1 := by norm_num [risk]

def blocked (w h : ℕ) (F : Finset Pt) :=
  ∃ A : Pt → Prop, (∀ x ≤ w, (x,0) ∉ F → A (x,0)) ∧
    (∀ p q, rect w h p → rect w h q → edge p q → A p → q ∉ F → A q) ∧
    (∀ x ≤ w, ¬ A (x,h))

lemma blocked_sparse {w h : ℕ} {F : Finset Pt} (hw : 7 ≤ w) (stop : blocked w h F) :
    ¬ Dense w h w (fun p => p ∉ F) := by
  intro dense
  obtain ⟨R,init,step,miss⟩ := stop
  obtain ⟨X,g,l,r⟩ := getGauge dense Prod.fst (fun _ _ e => e.2.1) 3
  let A := fun p => X p = 0 ∨ (p ∈ F ∧ X p ≤ 1)
  let S := fun q => rect w h q ∧ ¬ A q ∧ ∃ p, rect w h p ∧ near p q ∧ A p
  have ok : ∀ q, S q → q ∉ F := by
    rintro q ⟨rq,n,p,rp,e,a⟩ b
    apply n
    right
    refine ⟨b,?_⟩
    rcases a with a|⟨c,k⟩
    · have := g.step p q rp rq e
      omega
    rwa [← g.flat p q rp rq e (not_not.mpr c) (not_not.mpr b)]
  have right : ∀ y ≤ h, ¬ A (w,y) ∧ ¬ S (w,y) := by
    intro y hy
    have high := r (w,y) ⟨le_rfl,hy⟩ le_rfl hw
    constructor
    · unfold A; omega
    rintro ⟨rq,_,p,rp,e,a⟩
    have := g.step _ _ rp rq e
    unfold A at a
    omega
  obtain ⟨x,y,sx,sy,c⟩ := crossing A S (fun _ s => s.2.1)
    (fun p q rp rq e ap => or_iff_not_imp_left.mpr fun n => ⟨rq,n,p,rp,e,ap⟩)
    (fun _ hz => .inl (l _ ⟨Nat.zero_le _,hz⟩ rfl)) right
  have go : ∀ p, ReflTransGen (inside S) (x,0) p → R p := by
    intro p path
    induction path with
    | refl => exact init _ sx.1.1 (ok _ sx)
    | tail _ e ih => exact step _ _ e.1.1 e.2.1.1 e.2.2 ih (ok _ e.2.1)
  exact miss y sy.1.1 (go _ c)

inductive Search (w h : ℕ) : Finset Pt → Finset Pt → ℝ → Prop
  | done {Y F z} : z ≤ 0 → Search w h Y F z
  | stuck {Y F z} : z ≤ 1 → Disjoint Y F → blocked w h F → Search w h Y F z
  | average {Y F z a b t} : 0 ≤ t → t ≤ 1 → z ≤ (1-t)*a+t*b →
      Search w h Y F a → Search w h Y F b → Search w h Y F z
  | trial {Y F z a b t} (p : Pt) : 0 ≤ t → t ≤ risk → z ≤ (1-t)*a+t*b →
      Search w h (insert p Y) F a → Search w h Y (insert p F) b → Search w h Y F z

open scoped Classical in
noncomputable def charge (Y F s : Finset Pt) (n : ℕ) :=
  if n ≤ 2*s.card ∧ Disjoint s Y then risk^(s \ F).card else 0

lemma charge_nonneg (Y F s : Finset Pt) (n : ℕ) : 0 ≤ charge Y F s n := by
  unfold charge
  split
  · exact pow_nonneg risk_bounds.1.le _
  exact le_rfl

lemma charge_trial (Y F s : Finset Pt) (n : ℕ) (p : Pt) {t : ℝ}
    (he : t ≤ risk) :
    (1-t)*charge (insert p Y) F s n + t*charge Y (insert p F) s n ≤ charge Y F s n := by
  classical
  unfold charge
  by_cases hp : p ∈ s
  · have d : ¬ Disjoint s (insert p Y) := fun h =>
      disjoint_left.mp h hp (mem_insert_self _ _)
    simp only [d,and_false,↓reduceIte,mul_zero,zero_add]
    split
    · have c : (s \ F).card ≤ (s \ insert p F).card + 1 := by
        apply le_trans _ (card_insert_le p (s \ insert p F))
        apply card_le_card
        intro x hx
        simp only [mem_insert,mem_sdiff] at hx ⊢
        tauto
      apply (mul_le_mul_of_nonneg_right he (pow_nonneg risk_bounds.1.le _)).trans
      rw [← pow_succ']
      exact pow_le_pow_of_le_one risk_bounds.1.le risk_bounds.2.le c
    simp
  have e : s \ insert p F = s \ F := by
    ext x
    simp only [mem_sdiff,mem_insert]
    by_cases g : x = p
    · subst x; tauto
    tauto
  have d : Disjoint s (insert p Y) ↔ Disjoint s Y := by simp [hp]
  simp only [e,d]
  exact le_of_eq (by ring)

noncomputable def cost (w h : ℕ) (Y F : Finset Pt) :=
  ∑ i ∈ range (box w h).card, ∑ s ∈ marks w h (w+i), charge Y F s (w+i)

lemma cost_nonneg (w h : ℕ) (Y F : Finset Pt) : 0 ≤ cost w h Y F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nonneg _ _ _ _

lemma cost_stuck {w h : ℕ} {Y F : Finset Pt} (hw : 7 ≤ w) (dis : Disjoint Y F) (stop : blocked w h F) :
    1 ≤ cost w h Y F := by
  obtain ⟨n,hn,bn,hobs⟩ := obstacle (fun _ : Unit => fun p => p ∉ F) (ω := ())
    (blocked_sparse hw stop)
  obtain ⟨s,ms,_,sn,m⟩ := Set.mem_iUnion₂.mp hobs
  have sub : s ⊆ F := fun x hx => not_not.mp (m x hx)
  apply le_trans _ (single_le_sum (f := fun i => ∑ s ∈ marks w h (w+i), charge Y F s (w+i))
    (fun _ _ => sum_nonneg fun _ _ => charge_nonneg _ _ _ _)
    (mem_range.mpr (show n-w < (box w h).card by omega)))
  rw [Nat.add_sub_of_le hn]
  apply le_trans _ (single_le_sum (f := fun s => charge Y F s n)
    (fun _ _ => charge_nonneg _ _ _ _) ms)
  simp [charge,sn,dis.symm.mono_left sub,sdiff_eq_empty_iff_subset.mpr sub]

lemma Search.bound {w h : ℕ} {Y F : Finset Pt} {z : ℝ}
    (a : Search w h Y F z) (hw : 7 ≤ w) : z ≤ cost w h Y F := by
  induction a with
  | done l => exact l.trans (cost_nonneg _ _ _ _)
  | stuck l d b => exact l.trans (cost_stuck hw d b)
  | average ht h e _ _ ia ib =>
    exact e.trans (by nlinarith)
  | trial p ht h e _ _ ia ib =>
    apply e.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ia (sub_nonneg.mpr (h.trans risk_bounds.2.le)))
      (mul_le_mul_of_nonneg_left ib ht)).trans
    unfold cost
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => charge_trial _ _ _ _ p h

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 Finset MeasureTheory Filter
open scoped Topology

lemma cost_initial (w h : ℕ) :
    cost w h ∅ ∅ ≤ ((w:ℝ)+1)*(h+1)*4*(1/2)^w := by
  classical
  have single : ∀ n, (∑ s ∈ marks w h n, charge ∅ ∅ s n) ≤
      ((w:ℝ)+1)*(h+1)*2*(1/2)^n := by
    intro n
    apply le_trans (b := ∑ _s ∈ marks w h n, (1/36 : ℝ)^n)
    · apply sum_le_sum
      intro s _
      unfold charge risk
      split
      · rename_i a
        rw [sdiff_empty,← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) a.1
      positivity
    rw [sum_const,nsmul_eq_mul]
    have mc : ((marks w h n).card : ℝ) ≤ ((w:ℝ)+1)*(h+1)*9^n*2^(n+1) := by
      exact_mod_cast marks_card w h n
    apply (mul_le_mul_of_nonneg_right mc (show 0 ≤ (1/36 : ℝ)^n by positivity)).trans
    rw [pow_succ,show (1/2:ℝ) = 9*2*(1/36) by norm_num,mul_pow,mul_pow]
    exact le_of_eq (by ring)
  let C := ((w:ℝ)+1)*(h+1)*2*(1/2)^w
  apply le_trans (b := ∑ i ∈ range (box w h).card, C*(1/2)^i)
  · apply sum_le_sum
    intro i _
    simpa [C,pow_add,mul_assoc] using single (w+i)
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (half_sum _) (show 0 ≤ C by unfold C; positivity)).trans
  unfold C
  exact le_of_eq (by ring)

theorem Search.estimate {w h : ℕ} {z : ℝ} (hS : Search w h ∅ ∅ z) (hw : 7 ≤ w) :
    z ≤ ((w:ℝ)+1)*(h+1)*4*(1/2)^w := (hS.bound hw).trans (cost_initial _ _)

lemma search_scale (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ h : ℕ, h ≤ C*w → ∀ z, Search w h ∅ ∅ z → z ≤ ε := by
  have l := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (8*((C:ℝ)+1))
  rw [mul_zero] at l
  filter_upwards [eventually_ge_atTop 7,l.eventually (Iio_mem_nhds he)] with w hw hs
  intro h hh z s
  apply (s.estimate hw).trans
  apply le_trans _ (le_of_lt (show 8*((C:ℝ)+1)*((w:ℝ)^2*(1/2)^w) < ε from hs))
  have t : (h:ℝ) ≤ C*(w:ℝ) := by exact_mod_cast hh
  have a : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  apply le_trans (b := (2*(w:ℝ))*(((C:ℝ)+1)*w)*4*(1/2)^w)
  · gcongr <;> linarith
  exact le_of_eq (by ring)

variable {d : ℕ}

def AdaptiveSlab (d : ℕ) (q : Param) :=
  ∃ K, ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop, ∃ S : Strips d r K,
    (∀ u, ∃ h ≤ C*w, Search w h ∅ ∅ ((law d q).real {ω | ¬ S.across ω u})) ∧
    ∀ u i t, ∃ h ≤ C*w, Search w h ∅ ∅ ((law d q).real {ω | ¬ S.vert ω u i t})

theorem adaptive_slab {q : Param} (h : AdaptiveSlab d q) : SlabInput d q := by
  obtain ⟨K,k⟩ := h
  refine ⟨K,?_⟩
  intro r hr ε he
  obtain ⟨C,c⟩ := k r hr
  obtain ⟨w,⟨S,a,b⟩,t⟩ := (c.and (search_scale C he)).exists
  refine ⟨S,?_,?_⟩
  · intro u
    obtain ⟨m,l,h⟩ := a u
    exact t m l _ h
  intro u i j
  obtain ⟨m,l,h⟩ := b u i j
  exact t m l _ h

theorem reduce_adaptive (hd : 2 ≤ d) (q p : Param) (lt : q.val < p.val)
    (h : AdaptiveSlab d q) : Goal d p :=
  reduce_slab hd q p lt (adaptive_slab h)

def frontier (w h : ℕ) (Y F : Finset Pt) (p : Pt) :=
  p ∈ box w h ∧ p ∉ Y ∧ p ∉ F ∧ (p.2 = 0 ∨ ∃ q ∈ Y, edge q p)

theorem search_of_progress {w h : ℕ} (P : Finset Pt → Finset Pt → ℝ → Prop)
    (bound : ∀ Y F z, P Y F z → z ≤ 1)
    (top : ∀ Y F z, P Y F z → ∀ x ≤ w, (x,h) ∈ Y → z ≤ 0)
    (next : ∀ Y F z, P Y F z → ∀ p, frontier w h Y F p →
      ∃ a b t, 0 ≤ t ∧ t ≤ risk ∧ z ≤ (1-t)*a+t*b ∧
      (a ≤ 0 ∨ P (insert p Y) F a) ∧ (b ≤ 0 ∨ P Y (insert p F) b))
    {z : ℝ} (start : P ∅ ∅ z) : Search w h ∅ ∅ z := by
  classical
  suffices aux : ∀ n : ℕ, ∀ Y F z, (box w h \ (Y ∪ F)).card ≤ n →
      Disjoint Y F → P Y F z → Search w h Y F z from
    aux _ _ _ _ le_rfl (by simp) start
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y F z le dis ok
    by_cases hz : z ≤ 0
    · exact .done hz
    by_cases f : ∃ p, frontier w h Y F p
    · obtain ⟨p,hp⟩ := f
      obtain ⟨a,b,t,l,r,u,ha,hb⟩ := next Y F z ok p hp
      have dec : (box w h \ insert p (Y ∪ F)).card < n := by
        apply lt_of_lt_of_le _ le
        apply card_lt_card
        refine ⟨sdiff_subset_sdiff (Subset.rfl) (subset_insert _ _),?_⟩
        intro sub
        exact (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hp.1,
          fun m => (mem_union.mp m).elim hp.2.1 hp.2.2.1⟩))).2 (mem_insert_self _ _)
      apply Search.trial p l r u
      · rcases ha with a|a
        · exact .done a
        apply ih _ dec _ _ _ _ _ a
        · simp
        simp [hp.2.2.1,dis]
      rcases hb with b|b
      · exact .done b
      apply ih _ dec _ _ _ _ _ b
      · simp
      simp [hp.2.1,dis]
    apply Search.stuck (bound _ _ _ ok) dis
    refine ⟨fun p => p ∈ Y,?_,?_,?_⟩
    · intro x hx m
      by_contra a
      exact f ⟨_,mem_box.mpr ⟨hx,Nat.zero_le _⟩,a,m,.inl rfl⟩
    · intro p q _ rq e yp m
      by_contra a
      exact f ⟨q,mem_box.mpr rq,a,m,.inr ⟨p,yp,e⟩⟩
    exact fun x hx m => hz (top _ _ _ ok x hx m)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {d : ℕ}

lemma or_mp (q p : Param) (h : q.val < p.val) :
    MeasurePreserving merged (pairLaw d q (sprinkleRate q p h)) (law d p) :=
  ⟨by unfold merged; fun_prop,sprinkle_law d q p h⟩

lemma lower_mono {A : Set (Configuration d)} (m : MeasurableSet A) (lo : IsLowerSet A)
    (q p : Param) (le : q.val ≤ p.val) : (law d p).real A ≤ (law d q).real A := by
  rcases le.eq_or_lt with e|e
  · rw [Subtype.ext e]
  let r := sprinkleRate q p e
  let _ := law_prob d r
  let _ := law_prob d q
  let _ := pair_prob q r d
  have sub : merged ⁻¹' A ⊆ A ×ˢ (Set.univ : Set (Configuration d)) := by
    intro x hx
    have b : ∀ a b : Bool, a ≤ (a || b) := by decide
    exact ⟨lo (show x.1 ≤ merged x from fun i => b _ _) hx,Set.mem_univ _⟩
  rw [← (or_mp q p e).measureReal_preimage m.nullMeasurableSet]
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  simp [Measure.real,pairLaw,Measure.prod_prod]

noncomputable def repeatRate (e : Param) (n : ℕ) : Param :=
  ⟨1-(1-e.val)^n,sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr e.property.2)
    (sub_le_self _ e.property.1)),sub_le_self _ (pow_nonneg (sub_nonneg.mpr e.property.2) _)⟩

lemma repeat_step (e : Param) (he : 0 < e.val) (h1 : e.val < 1) (n : ℕ) :
    ∃ h : (repeatRate e n).val < (repeatRate e (n+1)).val,
      sprinkleRate (repeatRate e n) (repeatRate e (n+1)) h = e := by
  have z : 0 < (1-e.val)^n := pow_pos (by linarith) _
  refine ⟨?_,?_⟩
  · simp only [repeatRate,pow_succ]
    nlinarith
  apply Subtype.ext
  simp only [sprinkleRate,repeatRate,pow_succ,sub_sub_cancel]
  apply (div_eq_iff z.ne').mpr
  ring

lemma repeat_scale (q e : Param) (hq : q.val < 1) (he : 0 < e.val) :
    ∃ n : ℕ, q.val ≤ (repeatRate e (n+1)).val := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr e.property.2)
    (sub_lt_self 1 he)
  obtain ⟨n,h⟩ := (t.eventually (Iio_mem_nhds (sub_pos.mpr hq))).exists
  have u := pow_le_pow_of_le_one (sub_nonneg.mpr e.property.2)
    (sub_le_self _ e.property.1) (Nat.le_succ n)
  change (1-e.val)^n < 1-q.val at h
  exact ⟨n,by simp only [repeatRate]; linarith only [h,show (1-e.val)^(n+1) ≤ (1-e.val)^n from u]⟩

lemma subadd_prob (e : Param) (he : 0 < e.val) (h1 : e.val < 1)
    (A : ℕ → Set (Configuration d)) (m : ∀ k, MeasurableSet (A k))
    (add : ∀ k l x y, x ∈ A k → y ∈ A l → merged (x,y) ∈ A (k+l))
    (k n : ℕ) :
    ((law d e).real (A k))^(n+1) ≤ (law d (repeatRate e (n+1))).real (A ((n+1)*k)) := by
  induction n with
  | zero =>
    rw [zero_add,pow_one,one_mul,show repeatRate e 1 = e by ext; simp [repeatRate]]
  | succ n ih =>
    let q := repeatRate e (n+1)
    obtain ⟨h,eq⟩ := repeat_step e he h1 (n+1)
    have mp := or_mp (d := d) q (repeatRate e (n+1+1)) h
    change sprinkleRate q _ h = e at eq
    rw [eq] at mp
    let _ := pair_prob q e d
    rw [pow_succ,Nat.succ_mul,← mp.measureReal_preimage (m _).nullMeasurableSet]
    apply (mul_le_mul_of_nonneg_right ih measureReal_nonneg).trans
    have sub : A ((n+1)*k) ×ˢ A k ⊆ merged ⁻¹' A ((n+1)*k+k) :=
      fun x z => add _ _ _ _ z.1 z.2
    apply le_trans _ (measureReal_mono (μ := pairLaw d q e) sub (measure_ne_top _ _))
    let _ := law_prob d e
    let _ := law_prob d (repeatRate e (n+1))
    simp [pairLaw,Measure.real,Measure.prod_prod,q]

noncomputable def splice (I : Set (Bond d)) (x : Duo d) : Configuration d := by
  classical
  exact fun i => if i ∈ I then x.2 i else x.1 i

lemma splice_mp (q : Param) (I : Set (Bond d)) :
    MeasurePreserving (splice I) (pairLaw d q q) (law d q) := by
  classical
  let μ := bernoulliMeasure true false q
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let ν := Measure.infinitePi (fun _ : Bond d => μ.prod μ)
  have pair : MeasurePreserving readPair (pairLaw d q q) ν :=
    ⟨by unfold readPair; fun_prop,two_layers (Bond d) (fun _ => μ)⟩
  let f := fun (i : Bond d) (x : Bool × Bool) => if i ∈ I then x.2 else x.1
  have mf : ∀ i, Measurable (f i) := fun _ => measurable_of_finite _
  have lawf : ∀ i, (μ.prod μ).map (f i) = μ := by
    intro i
    by_cases h : i ∈ I
    · simpa [f,h] using (measurePreserving_snd (μ := μ) (ν := μ)).map_eq
    simpa [f,h] using (measurePreserving_fst (μ := μ) (ν := μ)).map_eq
  have mp : MeasurePreserving (fun x i => f i (x i)) ν (law d q) := by
    refine ⟨measurable_pi_lambda _ fun i => (mf i).comp (measurable_pi_apply i),?_⟩
    unfold ν
    rw [Measure.infinitePi_map_pi _ mf]
    simp only [lawf]
    rfl
  exact mp.comp pair

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset Relation

variable {d : ℕ}

theorem dilute (q e : Param) (he : 0 < e.val) (h1 : e.val < 1)
    (I : Set (Bond d)) (A : ℕ → Set (Configuration d))
    (m : ∀ k, MeasurableSet (A k)) (lo : ∀ k, IsLowerSet (A k))
    (add : ∀ ω k l x y, splice I (ω,x) ∈ A k → splice I (ω,y) ∈ A l →
      splice I (ω,merged (x,y)) ∈ A (k+l))
    (n : ℕ) (hn : q.val ≤ (repeatRate e (n+1)).val)
    (k : ℕ) {δ : ℝ} (hd : 0 < δ)
    (small : (law d q).real (A ((n+1)*k)) ≤ δ^(n+1)*δ) :
    (pairLaw d q e).real (splice I ⁻¹' A k) ≤ δ + δ := by
  let _ := law_prob d q
  let _ := law_prob d e
  let _ := pair_prob q q d
  let D := fun j => splice I ⁻¹' A j
  have md : ∀ j, MeasurableSet (D j) := fun j => (splice_mp q I).measurable (m j)
  let f := fun ω => law d q (Prod.mk ω ⁻¹' D ((n+1)*k))
  have mf : Measurable f := measurable_measure_prodMk_left (md _)
  let t := ENNReal.ofReal (δ^(n+1))
  let B := {ω | t ≤ f ω}
  have mb : MeasurableSet B := measurableSet_le measurable_const mf
  have bound : (law d q).real B ≤ δ := by
    apply le_of_mul_le_mul_left _ (pow_pos hd (n+1))
    apply le_trans _ small
    rw [← (splice_mp q I).measureReal_preimage (m _).nullMeasurableSet]
    have u : t * law d q B ≤ pairLaw d q q (D ((n+1)*k)) := by
      rw [pairLaw,Measure.prod_apply (md _)]
      exact mul_meas_ge_le_lintegral mf t
    have a := ENNReal.toReal_mono (measure_ne_top _ _) u
    rw [ENNReal.toReal_mul,show t.toReal = δ^(n+1) from ENNReal.toReal_ofReal (by positivity)] at a
    exact a
  apply le_trans _ (add_le_add bound (le_refl δ))
  apply pair_bound q e (md _) mb hd.le
  intro ω hw
  let E := fun j => Prod.mk ω ⁻¹' D j
  have me : ∀ j, MeasurableSet (E j) := fun j => measurable_prodMk_left (md j)
  have lower : ∀ j, IsLowerSet (E j) := by
    intro j x y le h
    apply lo j (show splice I (ω,y) ≤ splice I (ω,x) from ?_) h
    intro i
    simp only [splice]
    split
    · exact le _
    exact le_rfl
  have a := (subadd_prob e he h1 E me (add ω) k n).trans
    (lower_mono (me _) (lower _) _ _ hn)
  have b := ENNReal.toReal_mono (show t ≠ ⊤ from ENNReal.ofReal_ne_top)
    (le_of_not_ge (show ¬ t ≤ f ω from hw))
  rw [show t.toReal = δ^(n+1) from ENNReal.toReal_ofReal (by positivity)] at b
  exact le_of_not_gt fun z => (not_lt.mpr (a.trans b))
    (pow_lt_pow_left₀ z hd.le (Nat.succ_ne_zero n))

def contacts (A : Set (Vertex d)) : Set (Bond d) := {i | i.1 ∈ A ∨ tip i ∈ A}

def accessible (D A : Set (Vertex d)) (ω : Configuration d) (z : Vertex d) :=
  ∃ x ∈ A, x ∈ D ∧ Way ω D x z

open scoped Classical in
noncomputable def outlets (D A : Set (Vertex d)) (U : Finset (Vertex d)) (ω : Configuration d) :=
  U.filter (accessible D A ω)

lemma splice_reach (D A : Set (Vertex d)) (ω x y : Configuration d) (z : Vertex d)
    (h : accessible D A (splice (contacts A) (ω,merged (x,y))) z) :
    accessible D A (splice (contacts A) (ω,x)) z ∨
    accessible D A (splice (contacts A) (ω,y)) z := by
  classical
  let f := fun x => splice (contacts A) (ω,x)
  obtain ⟨u,ua,ud,w⟩ := h
  change Way (f (merged (x,y))) D u z at w
  induction w with
  | refl => exact .inl ⟨u,ua,ud,.refl⟩
  | @tail a b _ ab ih =>
    by_cases hb : b ∈ A
    · exact .inl ⟨b,hb,ab.2.2,.refl⟩
    by_cases ha : a ∈ A
    · have op : OpenAdjacent (f x) a b ∨ OpenAdjacent (f y) a b := by
        obtain ⟨i,⟨t,h⟩|⟨t,h⟩⟩ := ab.1
        · have c : (a,i) ∈ contacts A := .inl ha
          simp only [f,splice,c,↓reduceIte,merged,Bool.or_eq_true] at t
          exact t.imp (fun g => ⟨i,.inl ⟨by simp [f,splice,c,g],h⟩⟩)
            (fun g => ⟨i,.inl ⟨by simp [f,splice,c,g],h⟩⟩)
        have c : (b,i) ∈ contacts A := .inr (by change b + Pi.single i 1 ∈ A; rwa [← h])
        simp only [f,splice,c,↓reduceIte,merged,Bool.or_eq_true] at t
        exact t.imp (fun g => ⟨i,.inr ⟨by simp [f,splice,c,g],h⟩⟩)
          (fun g => ⟨i,.inr ⟨by simp [f,splice,c,g],h⟩⟩)
      exact op.imp (fun e => ⟨a,ha,ab.2.1,.single ⟨e,ab.2⟩⟩)
        (fun e => ⟨a,ha,ab.2.1,.single ⟨e,ab.2⟩⟩)
    have keep : ∀ v, accessible D A (f v) a → accessible D A (f v) b := by
      rintro v ⟨l,m,n,p⟩
      refine ⟨l,m,n,p.tail ⟨?_,ab.2⟩⟩
      obtain ⟨i,⟨t,h⟩|⟨t,h⟩⟩ := ab.1
      · have c : (a,i) ∉ contacts A := by simp [contacts,tip,ha,← h,hb]
        exact ⟨i,.inl ⟨by simpa [f,splice,c] using t,h⟩⟩
      have c : (b,i) ∉ contacts A := by simp [contacts,tip,hb,← h,ha]
      exact ⟨i,.inr ⟨by simpa [f,splice,c] using t,h⟩⟩
    exact ih.imp (keep x) (keep y)

theorem reopen (q e : Param) (he : 0 < e.val) (h1 : e.val < 1)
    (D A : Set (Vertex d)) (fin : D.Finite) (U : Finset (Vertex d))
    (n : ℕ) (hn : q.val ≤ (repeatRate e (n+1)).val)
    (k : ℕ) {δ : ℝ} (hd : 0 < δ)
    (small : (law d q).real {ω | (outlets D A U ω).card ≤ (n+1)*k} ≤ δ^(n+1)*δ) :
    (pairLaw d q e).real {x | (outlets D A U (splice (contacts A) x)).card ≤ k} ≤ δ + δ := by
  classical
  apply dilute q e he h1 (contacts A) (fun j => {ω | (outlets D A U ω).card ≤ j})
    _ _ _ n hn k hd small
  · intro j
    apply local_meas (s := fin.toFinset ×ˢ univ)
    intro ω η eq h
    change (outlets D A U η).card ≤ j
    change (outlets D A U ω).card ≤ j at h
    apply le_trans _ h
    apply card_le_card
    intro z hz
    obtain ⟨m,u,hu,du,w⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,u,hu,du,way_agree
      (fun x hx i => (eq _ (mem_product.mpr ⟨fin.mem_toFinset.mpr hx,mem_univ i⟩)).symm) w⟩
  · intro j ω η le h
    change (outlets D A U η).card ≤ j
    change (outlets D A U ω).card ≤ j at h
    apply le_trans _ h
    apply card_le_card
    intro z hz
    obtain ⟨m,u,hu,du,w⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,u,hu,du,way_inc w le Set.Subset.rfl⟩
  intro ω a b x y hx hy
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  apply le_trans _ (Nat.add_le_add hx hy)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨m,g⟩ := mem_filter.mp hz
  exact mem_union.mpr ((splice_reach _ _ _ _ _ _ g).imp
    (fun l => mem_filter.mpr ⟨m,l⟩) (fun l => mem_filter.mpr ⟨m,l⟩))

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset Relation

variable {d : ℕ}

def internal (D : Set (Vertex d)) : Set (Bond d) := {i | i.1 ∈ D ∧ tip i ∈ D}

def discovered (D A : Set (Vertex d)) (ω : Configuration d) :=
  A ∪ {z | accessible D A ω z}

lemma discovered_closed {D A : Set (Vertex d)} {ω : Configuration d} {x y : Vertex d}
    (m : x ∈ discovered D A ω) (e : hop ω D x y) : y ∈ discovered D A ω := by
  right
  rcases m with h|⟨u,a,b,p⟩
  · exact ⟨x,h,e.2.1,.single e⟩
  exact ⟨u,a,b,p.tail e⟩

lemma discovered_min {D A V : Set (Vertex d)} {ω : Configuration d} (start : A ⊆ V)
    (closed : ∀ x y, x ∈ V → hop ω D x y → y ∈ V) : discovered D A ω ⊆ V := by
  rintro z (m|⟨u,a,_,p⟩)
  · exact start m
  induction p with
  | refl => exact start a
  | tail _ e ih => exact closed _ _ ih e

lemma hop_transfer {D V : Set (Vertex d)} {ω η : Configuration d}
    (eq : ∀ i ∈ internal D ∩ contacts V, ω i = η i)
    {x y : Vertex d} (m : x ∈ V) (h : hop ω D x y) : hop η D x y := by
  obtain ⟨⟨i,⟨e,rfl⟩|⟨e,rfl⟩⟩,a,b⟩ := h
  · exact ⟨⟨i,.inl ⟨(eq (x,i) ⟨⟨a,b⟩,.inl m⟩).symm.trans e,rfl⟩⟩,a,b⟩
  exact ⟨⟨i,.inr ⟨(eq (y,i) ⟨⟨b,a⟩,.inr m⟩).symm.trans e,rfl⟩⟩,a,b⟩

theorem discovered_local {D A V : Set (Vertex d)} {ω η : Configuration d}
    (eq : ∀ i ∈ internal D ∩ contacts V, ω i = η i) (h : discovered D A ω = V) :
    discovered D A η = V := by
  subst V
  apply Set.Subset.antisymm
  · apply discovered_min Set.subset_union_left
    exact fun _ _ m e => discovered_closed m (hop_transfer (fun _ k => (eq _ k).symm) m e)
  rintro z (hz|⟨u,a,b,p⟩)
  · exact .inl hz
  right
  refine ⟨u,a,b,?_⟩
  induction p with
  | refl => exact .refl
  | tail r e ih => exact ih.tail (hop_transfer eq (.inr ⟨u,a,b,r⟩) e)

noncomputable def opened (A : Set (Vertex d)) (x : Duo d) :=
  merged (splice (contacts A) x, x.2)

lemma opened_eq {A : Set (Vertex d)} {x y : Duo d} {i : Bond d}
    (h : i ∉ contacts A → x.1 i = y.1 i) (e : x.2 i = y.2 i) :
    opened A x i = opened A y i := by
  classical
  by_cases m : i ∈ contacts A
  · simp [opened,merged,splice,m,e]
  simp [opened,merged,splice,m,e,h m]

def within (I : Set (Bond d)) (H : Set (Configuration d)) :=
  ∀ ω η, (∀ i ∈ I, ω i = η i) → ω ∈ H → η ∈ H

lemma within_mono {I J : Set (Bond d)} (sub : I ⊆ J) {H : Set (Configuration d)}
    (h : within I H) : within J H := fun x y k => h x y (fun i hi => k i (sub hi))

lemma within_meas {I : Set (Bond d)} (fin : I.Finite)
    {H : Set (Configuration d)} (h : within I H) : MeasurableSet H :=
  local_meas (s := fin.toFinset) (fun x y eq => h x y (fun i m => eq i (fin.mem_toFinset.mpr m)))

lemma internal_fin {D : Set (Vertex d)} (fin : D.Finite) : (internal D).Finite :=
  (fin.prod (Set.finite_univ (α := Fin d))).subset (fun _ h => ⟨h.1,Set.mem_univ _⟩)

lemma contact_fin {A : Set (Vertex d)} (fin : A.Finite) : (contacts A).Finite := by
  obtain ⟨n,hn⟩ := bounded_cube fin
  apply (incident d n).finite_toSet.subset
  intro e h
  exact incident_iff.mpr (Or.imp (fun m => hn m) (fun m => hn m) h)

lemma within_indep (q : Param) {I J : Set (Bond d)} (f : I.Finite) (g : J.Finite)
    {H B : Set (Configuration d)} (h : within I H) (b : within J B) (dis : Disjoint I J) :
    (law d q).real (H ∩ B) = (law d q).real H * (law d q).real B := by
  apply local_indep q (s := f.toFinset) (t := g.toFinset)
  · exact fun x y eq => h x y fun i hi => eq i (f.mem_toFinset.mpr hi)
  · exact fun x y eq => b x y fun i hi => eq i (g.mem_toFinset.mpr hi)
  exact disjoint_left.mpr fun _ m n =>
    Set.disjoint_left.mp dis (f.mem_toFinset.mp m) (g.mem_toFinset.mp n)

def stage (D A V : Set (Vertex d)) (η : Configuration d) :=
  {ω | discovered D A (opened A (ω,η)) = V}

lemma stage_fresh (D A V : Set (Vertex d)) (η : Configuration d) :
    within (internal D \ contacts A) (stage D A V η) := by
  intro x y eq h
  exact discovered_local (fun i hi => opened_eq (x := (x,η)) (fun m => eq i ⟨hi.1,m⟩) rfl) h

lemma stage_past (D A V : Set (Vertex d)) (η : Configuration d)
    {H : Set (Configuration d)} (h : within (contacts A) H) :
    within (contacts V) (H ∩ stage D A V η) := by
  rintro x y eq ⟨hx,m⟩
  have sub : A ⊆ V := by
    change discovered D A (opened A (x,η)) = V at m
    rw [← m]
    exact Set.subset_union_left
  refine ⟨h x y (fun i hi => eq i (Or.imp (fun a => sub a) (fun a => sub a) hi)) hx,?_⟩
  exact discovered_local (fun i hi => opened_eq (x := (x,η)) (fun _ => eq i hi.2) rfl) m

theorem stage_indep (q : Param) {D A : Set (Vertex d)} (f : D.Finite) (g : A.Finite)
    {H : Set (Configuration d)} (h : within (contacts A) H)
    (V : Set (Vertex d)) (η : Configuration d) :
    (law d q).real (H ∩ stage D A V η) =
    (law d q).real H * (law d q).real (stage D A V η) :=
  within_indep q (contact_fin g) ((internal_fin f).subset Set.sdiff_subset)
    h (stage_fresh _ _ _ _) (Set.disjoint_left.mpr fun _ a b => b.2 a)

end VolumePath

namespace VolumePath
open MeasureTheory Finset

variable {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def fraction (E H : Set Ω) := μ.real (H ∩ E) / μ.real H

lemma fraction_mul (E H : Set Ω) :
    fraction μ E H * μ.real H = μ.real (H ∩ E) := by
  unfold fraction
  by_cases e : μ.real H = 0
  · have z := measureReal_mono (μ := μ) (Set.inter_subset_left (s := H) (t := E))
    have : μ.real (H ∩ E) = 0 := le_antisymm (z.trans e.le) measureReal_nonneg
    simp [e,this]
  exact div_mul_cancel₀ _ e

lemma fraction_le (E H : Set Ω) : fraction μ E H ≤ 1 := by
  rcases measureReal_nonneg (μ := μ) (s := H) |>.eq_or_lt with h|h
  · simp [fraction,← h]
  exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact measureReal_mono Set.inter_subset_left)

lemma best_part (E : Set Ω) (s : Finset ι) (B : ι → Set Ω)
    (dis : Set.PairwiseDisjoint (↑s) B) (m : ∀ i ∈ s, MeasurableSet (B i)) :
    ∃ a : ℝ, (a ≤ 0 ∨ ∃ i ∈ s, 0 < μ.real (B i) ∧ a = fraction μ E (B i)) ∧
      μ.real ((⋃ i ∈ s, B i) ∩ E) ≤ a * μ.real (⋃ i ∈ s, B i) := by
  classical
  obtain ⟨a,ha,maxa⟩ : ∃ a : ℝ,
      (a ≤ 0 ∨ ∃ i ∈ s, 0 < μ.real (B i) ∧ a = fraction μ E (B i)) ∧
      ∀ i ∈ s, fraction μ E (B i) ≤ a := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,.inl le_rfl,by simp⟩
    obtain ⟨i,hi,h⟩ := exists_max_image s (fun j => fraction μ E (B j)) hs
    refine ⟨_,?_,h⟩
    by_cases p : 0 < μ.real (B i)
    · exact .inr ⟨i,hi,p,rfl⟩
    have e := le_antisymm (not_lt.mp p) measureReal_nonneg
    left; simp [fraction,e]
  refine ⟨a,ha,?_⟩
  rw [measureReal_biUnion_finset dis m (fun _ _ => measure_ne_top _ _),mul_sum]
  have sub : (⋃ i ∈ s, B i) ∩ E ⊆ ⋃ i ∈ s, B i ∩ E := by
    rintro x ⟨h,e⟩
    obtain ⟨i,hi,b⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,b,e⟩
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← fraction_mul]
  exact mul_le_mul_of_nonneg_right (maxa i hi) measureReal_nonneg

structure Refinement (H : Set Ω) (P Q : Set Ω → Prop) where
  B : ι → Set Ω
  yes : Finset ι
  no : Finset ι
  first : ∀ i ∈ yes, P (B i)
  second : ∀ i ∈ no, Q (B i)
  meas : ∀ i, MeasurableSet (B i)
  sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  split : Disjoint yes no
  cover : H = (⋃ i ∈ yes, B i) ∪ (⋃ i ∈ no, B i)
  rate : μ.real (⋃ i ∈ no, B i) ≤ risk * μ.real H

lemma refine_fraction (E H : Set Ω) (pos : 0 < μ.real H)
    {P Q : Set Ω → Prop} (s : Refinement (ι := ι) μ H P Q) :
    ∃ a b t, 0 ≤ t ∧ t ≤ risk ∧ fraction μ E H ≤ (1-t)*a+t*b ∧
      (a ≤ 0 ∨ ∃ A, P A ∧ 0 < μ.real A ∧ a = fraction μ E A) ∧
      (b ≤ 0 ∨ ∃ A, Q A ∧ 0 < μ.real A ∧ b = fraction μ E A) := by
  let L := ⋃ i ∈ s.yes, s.B i
  let R := ⋃ i ∈ s.no, s.B i
  have dis : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro x h k
    obtain ⟨i,hi,a⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨j,hj,b⟩ := Set.mem_iUnion₂.mp k
    exact Set.disjoint_left.mp (s.sep i j (by rintro rfl; exact disjoint_left.mp s.split hi hj)) a b
  have m : MeasurableSet R := MeasurableSet.biUnion s.no.countable_toSet fun i _ => s.meas i
  have eq : μ.real H = μ.real L + μ.real R := by
    rw [s.cover]
    exact measureReal_union dis m (measure_ne_top _ _) (measure_ne_top _ _)
  obtain ⟨a,ha,ea⟩ := best_part μ E s.yes s.B (fun i _ j _ => s.sep i j) (fun i _ => s.meas i)
  obtain ⟨b,hb,eb⟩ := best_part μ E s.no s.B (fun i _ j _ => s.sep i j) (fun i _ => s.meas i)
  refine ⟨a,b,μ.real R / μ.real H,div_nonneg measureReal_nonneg pos.le,
    (div_le_iff₀ pos).mpr s.rate,?_,ha.imp_right ?_,hb.imp_right ?_⟩
  · apply (div_le_iff₀ pos).mpr
    have sub : H ∩ E ⊆ (L ∩ E) ∪ (R ∩ E) := by
      rw [s.cover]
      rintro x ⟨u|v,e⟩
      · exact .inl ⟨u,e⟩
      exact .inr ⟨v,e⟩
    apply (measureReal_mono sub (measure_ne_top _ _)).trans
    apply (measureReal_union_le _ _).trans
    apply (add_le_add ea eb).trans
    change a*μ.real L + b*μ.real R ≤ _
    field_simp
    nlinarith [congrArg (fun x => a*x) eq]
  · rintro ⟨i,hi,p,e⟩
    exact ⟨_,s.first i hi,p,e⟩
  rintro ⟨i,hi,p,e⟩
  exact ⟨_,s.second i hi,p,e⟩

theorem explore {w h : ℕ} (E : Set Ω) (P : Finset Pt → Finset Pt → Set Ω → Prop)
    (start : P ∅ ∅ Set.univ)
    (goal : ∀ Y F H, P Y F H → ∀ x ≤ w, (x,h) ∈ Y → Disjoint H E)
    (step : ∀ Y F H, P Y F H → ∀ p, frontier w h Y F p →
      Nonempty (Refinement (ι := ι) μ H (P (insert p Y) F) (P Y (insert p F)))) :
    Search w h ∅ ∅ (μ.real E) := by
  apply search_of_progress (fun Y F z => ∃ H, P Y F H ∧ 0 < μ.real H ∧ z = fraction μ E H)
  · rintro Y F _ ⟨H,_,_,rfl⟩
    exact fraction_le _ _ _
  · rintro Y F _ ⟨H,m,_,rfl⟩ x hx g
    simp [fraction,Set.disjoint_iff_inter_eq_empty.mp (goal _ _ _ m x hx g)]
  · rintro Y F _ ⟨H,m,a,rfl⟩ p hp
    exact refine_fraction μ E H a (step _ _ _ m p hp).some
  exact ⟨_,start,by simp [Measure.real],by simp [fraction,Measure.real]⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

abbrev Slot (d : ℕ) (κ : Type) := Option κ × Bond d
abbrev Field (d : ℕ) (κ : Type) := Slot d κ → Bool

variable {d : ℕ} {κ : Type} (q e : Param)

noncomputable def bitLaw (j : Option κ) : Measure Bool :=
  bernoulliMeasure true false (j.elim q (fun _ => e))

noncomputable def fieldLaw (d : ℕ) (κ : Type) :=
  Measure.infinitePi (fun i : Slot d κ => bitLaw q e i.1)

lemma bit_prob (i : Option κ) : IsProbabilityMeasure (bitLaw q e i) := by
  unfold bitLaw
  infer_instance

lemma field_prob (d : ℕ) (κ : Type) : IsProbabilityMeasure (fieldLaw q e d κ) := by
  unfold fieldLaw bitLaw
  infer_instance

def draw (j : κ) (x : Field d κ) : Duo d :=
  (fun b => x (none,b),fun b => x (some j,b))

lemma draw_mp (j : κ) : MeasurePreserving (draw j) (fieldLaw q e d κ) (pairLaw d q e) := by
  let _ := bit_prob (κ := κ) q e
  let P := fun i : Option κ => Measure.infinitePi (fun _ : Bond d => bitLaw q e i)
  have p : ∀ i, IsProbabilityMeasure (P i) := by intro; unfold P; infer_instance
  have a := Measure.infinitePi_map_curry (fun (i : Option κ) (_ : Bond d) => bitLaw q e i)
  have b := Measure.infinitePi_map_eval_prod (P := P) (show none ≠ some j by simp)
  unfold P at b
  rw [← a,Measure.map_map (by fun_prop) (by fun_prop)] at b
  exact ⟨by unfold draw; fun_prop,b⟩

def readsOnly (I : Set (Slot d κ)) (H : Set (Field d κ)) :=
  ∀ x y : Field d κ, (∀ i ∈ I, x i = y i) → x ∈ H → y ∈ H

lemma field_repr {I : Set (Slot d κ)} (fin : I.Finite)
    {H : Set (Field d κ)} (a : readsOnly I H) :
    ∃ B : Set (↥fin.toFinset → Bool), MeasurableSet B ∧
      H = (fun (x : Field d κ) (i : ↥fin.toFinset) => x i) ⁻¹' B := by
  let f := fun (x : Field d κ) (i : ↥fin.toFinset) => x i
  exact ⟨f '' H,(Set.toFinite _).measurableSet,Set.Subset.antisymm
    (fun x hx => ⟨x,hx,rfl⟩) (by
      rintro y ⟨x,hx,h⟩
      exact a x y (fun i hi => congrFun h ⟨i,fin.mem_toFinset.mpr hi⟩) hx)⟩

lemma field_meas {I : Set (Slot d κ)} (fin : I.Finite)
    {H : Set (Field d κ)} (a : readsOnly I H) : MeasurableSet H := by
  obtain ⟨B,m,rfl⟩ := field_repr fin a
  exact (show Measurable (fun (x : Field d κ) (i : ↥fin.toFinset) => x i) by fun_prop) m

lemma field_indep {I J : Set (Slot d κ)} (f : I.Finite) (g : J.Finite)
    {H B : Set (Field d κ)} (h : readsOnly I H) (b : readsOnly J B) (dis : Disjoint I J) :
    (fieldLaw q e d κ).real (H ∩ B) =
    (fieldLaw q e d κ).real H * (fieldLaw q e d κ).real B := by
  classical
  obtain ⟨U,u,rfl⟩ := field_repr f h
  obtain ⟨V,v,rfl⟩ := field_repr g b
  have a : iIndepFun (fun (i : Slot d κ) (x : Field d κ) => x i) (fieldLaw q e d κ) := by
    unfold fieldLaw bitLaw
    exact iIndepFun_infinitePi (X := fun _ (z : Bool) => z) (by fun_prop)
  have sep : Disjoint f.toFinset g.toFinset := disjoint_left.mpr fun _ m n =>
    Set.disjoint_left.mp dis (f.mem_toFinset.mp m) (g.mem_toFinset.mp n)
  have eq := (a.indepFun_finset _ _ sep (by fun_prop)).measure_inter_preimage_eq_mul U V u v
  exact (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul

open scoped Classical in
noncomputable def anyBit (x : Option κ → Bool) : Bool :=
  decide (∃ i, x i = true)

noncomputable def total (x : Field d κ) : Configuration d :=
  fun b => anyBit (fun i => x (i,b))

lemma opened_le (x : Field d κ) (j : κ) (A : Set (Vertex d)) :
    opened A (draw j x) ≤ total x := by
  classical
  intro i
  by_cases a : x (none,i) = true
  · simp [total,anyBit,show ∃ k, x (k,i) = true from ⟨none,a⟩]
  by_cases b : x (some j,i) = true
  · simp [total,anyBit,show ∃ k, x (k,i) = true from ⟨some j,b⟩]
  simp only [opened,merged,splice,draw]
  split <;> simp [a,b]

variable [Fintype κ]

lemma bit_union_bound :
    (Measure.infinitePi (bitLaw (κ := κ) q e)).real (anyBit ⁻¹' {true}) ≤
      q.val + Fintype.card κ * e.val := by
  classical
  let _ := bit_prob (κ := κ) q e
  let μ := Measure.infinitePi (bitLaw (κ := κ) q e)
  let A := fun i => {x : Option κ → Bool | x i = true}
  have val : ∀ i, μ.real (A i) = (i.elim q (fun _ => e)).val := by
    intro i
    have mp := measurePreserving_eval_infinitePi (bitLaw (κ := κ) q e) i
    exact (mp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
      (bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp))
  have sub : anyBit ⁻¹' {true} ⊆ A none ∪ ⋃ j ∈ univ, A (some j) := by
    intro x h
    simp only [Set.mem_preimage,Set.mem_singleton_iff,anyBit,decide_eq_true_eq] at h
    obtain ⟨_|j,m⟩ := h
    · exact .inl m
    exact .inr (Set.mem_iUnion₂.mpr ⟨j,mem_univ _,m⟩)
  apply (measureReal_mono sub (measure_ne_top μ _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add (val none).le
  apply (measureReal_biUnion_finset_le _ _).trans
  simp [val]

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

variable {κ : Type} {d w h : ℕ} {q e : Param}

structure Survey (κ : Type) (d w h : ℕ) (q e : Param) where
  area : Set (Vertex d)
  source : Set (Vertex d)
  finite : area.Finite
  start : source ⊆ area
  zone : Pt → Set (Vertex d)
  useZone : ∀ p, zone p ⊆ area
  color : Pt → κ
  apart : ∀ p s, p ≠ s → color p = color s → Disjoint (zone p) (zone s)
  live : Pt → Set (Vertex d) → Prop
  grows : ∀ p A B, A ⊆ B → live p A → live p B
  trial : ∀ p ∈ box w h, ∀ A, source ⊆ A → A ⊆ area →
    (p.2 = 0 ∨ ∃ s ∈ box w h, live s A ∧ edge s p) →
    (pairLaw d q e).real {x | ¬ live p (discovered (zone p) A (opened A x))} ≤ risk

namespace Survey
variable (S : Survey κ d w h q e)

def past (T : Finset Pt) (A : Set (Vertex d)) : Set (Slot d κ) :=
  {i | (i.1 = none ∧ i.2 ∈ contacts A) ∨
    ∃ p ∈ T, i.1 = some (S.color p) ∧ i.2 ∈ internal (S.zone p)}

def fresh (p : Pt) (A : Set (Vertex d)) : Set (Slot d κ) :=
  {i | i.2 ∈ internal (S.zone p) ∧
    ((i.1 = none ∧ i.2 ∉ contacts A) ∨ i.1 = some (S.color p))}

lemma past_fin (T : Finset Pt) {A : Set (Vertex d)} (m : A ⊆ S.area) :
    (S.past T A).Finite := by
  have f := (contact_fin (S.finite.subset m)).image (fun i => ((none : Option κ), i))
  have g := T.finite_toSet.biUnion (fun p _ =>
    (internal_fin (S.finite.subset (S.useZone p))).image (fun i => (some (S.color p),i)))
  apply (f.union g).subset
  rintro ⟨i,b⟩ (⟨e,h⟩|⟨p,t,e,h⟩)
  · exact .inl ⟨b,h,Prod.ext e.symm rfl⟩
  exact .inr (Set.mem_iUnion₂.mpr ⟨p,t,b,h,Prod.ext e.symm rfl⟩)

lemma fresh_fin (p : Pt) (A : Set (Vertex d)) : (S.fresh p A).Finite := by
  apply ((Set.finite_singleton (none : Option κ) |>.insert (some (S.color p))).prod
    (internal_fin (S.finite.subset (S.useZone p)))).subset
  exact fun _ m => ⟨m.2.elim (fun h => .inr h.1) Or.inl,m.1⟩

lemma sep {T : Finset Pt} {p : Pt} (hp : p ∉ T) (A : Set (Vertex d)) :
    Disjoint (S.past T A) (S.fresh p A) := by
  apply Set.disjoint_left.mpr
  rintro i (⟨e,m⟩|⟨s,t,e,m⟩) ⟨z,⟨u,k⟩|u⟩
  · exact k m
  · simp [e] at u
  · simp [e] at u
  exact Set.disjoint_left.mp (S.apart p s (by rintro rfl; contradiction)
    (Option.some.inj (u.symm.trans e))) z.1 m.1

def reveal (A : Set (Vertex d)) (p : Pt) (x : Field d κ) :=
  discovered (S.zone p) A (opened A (draw (S.color p) x))

lemma reveal_eq (A : Set (Vertex d)) (p : Pt) {x y : Field d κ}
    (e : ∀ i ∈ S.fresh p A, x i = y i) : S.reveal A p x = S.reveal A p y := by
  symm
  apply discovered_local (ω := opened A (draw (S.color p) x)) _ rfl
  exact fun i hi => opened_eq (x := draw (S.color p) x)
    (fun m => e (none,i) ⟨hi.1,.inl ⟨rfl,m⟩⟩) (e (_,i) ⟨hi.1,.inr rfl⟩)

lemma reveal_area {A : Set (Vertex d)} (sub : A ⊆ S.area) (p : Pt) (x : Field d κ) :
    S.reveal A p x ⊆ S.area := by
  rintro z (h|⟨_,_,hz,m⟩)
  · exact sub h
  exact S.useZone p (way_end m hz)

lemma reveal_past (T : Finset Pt) (A V : Set (Vertex d)) (p : Pt)
    {H : Set (Field d κ)} (h : readsOnly (S.past T A) H) :
    readsOnly (S.past (insert p T) V) (H ∩ {x | S.reveal A p x = V}) := by
  rintro x y eq ⟨hx,hv⟩
  change S.reveal A p x = V at hv
  subst V
  refine ⟨h x y ?_ hx,?_⟩
  · intro i hi
    apply eq
    rcases hi with ⟨a,b⟩|⟨s,t,c,m⟩
    · exact .inl ⟨a,Or.imp Or.inl Or.inl b⟩
    exact .inr ⟨s,mem_insert_of_mem t,c,m⟩
  apply discovered_local (ω := opened A (draw (S.color p) x)) _ rfl
  exact fun i hi => opened_eq (x := draw (S.color p) x)
    (fun _ => eq (none,i) (.inl ⟨rfl,hi.2⟩))
    (eq (_,i) (.inr ⟨p,mem_insert_self _ _,rfl,hi.1⟩))

def state (Y F : Finset Pt) (H : Set (Field d κ)) :=
  ∃ A, S.source ⊆ A ∧ A ⊆ S.area ∧
    (∀ s ∈ Y, s ∈ box w h ∧ S.live s A) ∧ readsOnly (S.past (Y ∪ F) A) H ∧
    ∀ x ∈ H, A ⊆ discovered S.area S.source (total x)

lemma reveal_step {A : Set (Vertex d)} {x : Field d κ}
    (ha : A ⊆ discovered S.area S.source (total x)) (p : Pt) :
    S.reveal A p x ⊆ discovered S.area S.source (total x) := by
  apply discovered_min ha
  intro u v hu m
  exact discovered_closed hu ⟨adj_mono (opened_le x _ _) m.1,
    S.useZone p m.2.1,S.useZone p m.2.2⟩

end Survey
end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

variable {κ : Type} {d w h : ℕ} {q e : Param}

namespace Survey
variable (S : Survey κ d w h q e)

lemma live_meas (p : Pt) (A : Set (Vertex d)) :
    MeasurableSet {x : Duo d | ¬ S.live p (discovered (S.zone p) A (opened A x))} := by
  let f := internal_fin (S.finite.subset (S.useZone p))
  apply pair_meas (s := f.toFinset)
  intro x y eq hx
  have m : discovered (S.zone p) A (opened A y) = discovered (S.zone p) A (opened A x) := by
    apply discovered_local (ω := opened A x) _ rfl
    intro i hi
    have g := eq i (f.mem_toFinset.mpr hi.1)
    exact opened_eq (x := x) (y := y) (fun _ => congrArg Prod.fst g) (congrArg Prod.snd g)
  exact fun a => hx (m ▸ a)

theorem refine_stage {Y F : Finset Pt} {H : Set (Field d κ)} (state : S.state Y F H)
    {p : Pt} (hp : frontier w h Y F p) :
    Nonempty (Refinement (ι := Set (Vertex d)) (fieldLaw q e d κ) H
      (S.state (insert p Y) F) (S.state Y (insert p F))) := by
  classical
  let μ := fieldLaw q e d κ
  let _ := field_prob q e d κ
  obtain ⟨A,sa,sub,live,past,reach⟩ := state
  let R := S.reveal A p
  let B := fun V => H ∩ {x | R x = V}
  have fin : (Set.range R).Finite := S.finite.powerset.subset (by
    rintro V ⟨x,rfl⟩
    exact S.reveal_area sub p x)
  let yes := fin.toFinset.filter (S.live p)
  let no := fin.toFinset.filter fun v => ¬ S.live p v
  have m : ∀ x, R x ∈ fin.toFinset := fun x => fin.mem_toFinset.mpr ⟨x,rfl⟩
  have sep : p ∉ Y ∪ F := fun a => (mem_union.mp a).elim hp.2.1 hp.2.2.1
  have past' : ∀ V, readsOnly (S.past (insert p (Y ∪ F)) V) (B V) :=
    fun V => S.reveal_past _ _ _ _ past
  have seen : ∀ V, ∀ x ∈ B V, V ⊆ discovered S.area S.source (total x) := by
    rintro V x ⟨a,b⟩
    change R x = V at b
    rw [← b]
    exact S.reveal_step (reach x a) p
  have info : ∀ V ∈ fin.toFinset, A ⊆ V ∧ V ⊆ S.area := by
    intro V v
    obtain ⟨x,rfl⟩ := fin.mem_toFinset.mp v
    exact ⟨Set.subset_union_left,S.reveal_area sub p x⟩
  refine ⟨⟨B,yes,no,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro V v
    obtain ⟨a,b⟩ := mem_filter.mp v
    obtain ⟨av,vs⟩ := info V a
    refine ⟨V,sa.trans av,vs,?_,by simpa using past' V,seen V⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|c
    · exact ⟨hp.1,b⟩
    exact ⟨(live s c).1,S.grows _ _ _ av (live s c).2⟩
  · intro V v
    obtain ⟨av,vs⟩ := info V (mem_filter.mp v).1
    exact ⟨V,sa.trans av,vs,fun s c =>
      ⟨(live s c).1,S.grows _ _ _ av (live s c).2⟩,by simpa using past' V,seen V⟩
  · intro V
    refine (field_meas (S.past_fin _ sub) past).inter (field_meas (S.fresh_fin p A) ?_)
    exact fun x y eq h => (S.reveal_eq A p eq).symm.trans h
  · intro V W ne
    exact Set.disjoint_left.mpr fun _ a b => ne (a.2.symm.trans b.2)
  · exact disjoint_left.mpr fun _ a b => (mem_filter.mp b).2 (mem_filter.mp a).2
  · ext x
    constructor
    · intro hx
      by_cases a : S.live p (R x)
      · exact .inl (Set.mem_iUnion₂.mpr ⟨R x,mem_filter.mpr ⟨m x,a⟩,hx,rfl⟩)
      exact .inr (Set.mem_iUnion₂.mpr ⟨R x,mem_filter.mpr ⟨m x,a⟩,hx,rfl⟩)
    rintro (a|a) <;> obtain ⟨_,_,b,_⟩ := Set.mem_iUnion₂.mp a <;> exact b
  let bad := {x | ¬ S.live p (R x)}
  have loc : readsOnly (S.fresh p A) bad := by
    intro x y eq b t
    exact b ((show R y = R x from (S.reveal_eq A p eq).symm) ▸ t)
  have small : μ.real bad ≤ risk := by
    have mp := draw_mp (d := d) q e (S.color p)
    apply le_trans (mp.measureReal_preimage (S.live_meas p A).nullMeasurableSet).le
    apply S.trial p hp.1 _ sa sub
    rcases hp.2.2.2 with a|⟨s,c,m⟩
    · exact .inl a
    exact .inr ⟨s,(live _ c).1,(live _ c).2,m⟩
  have inc : (⋃ V ∈ no, B V) ⊆ H ∩ bad := by
    intro x a
    obtain ⟨V,v,b,c⟩ := Set.mem_iUnion₂.mp a
    change R x = V at c
    exact ⟨b,fun t => (mem_filter.mp v).2 (c ▸ t)⟩
  apply (measureReal_mono inc (measure_ne_top _ _)).trans
  rw [field_indep q e (S.past_fin _ sub) (S.fresh_fin p A) past loc (S.sep sep A),mul_comm]
  exact mul_le_mul_of_nonneg_right small measureReal_nonneg

theorem search (E : Set (Configuration d))
    (target : ∀ ω ∈ E, ∀ x ≤ w, ¬ S.live (x,h) (discovered S.area S.source ω)) :
    Search w h ∅ ∅ ((fieldLaw q e d κ).real (total ⁻¹' E)) := by
  let _ := field_prob q e d κ
  apply explore _ _ S.state _ _ (fun _ _ _ s _ p => S.refine_stage s p)
  · exact ⟨S.source,Set.Subset.rfl,S.start,by simp,fun _ _ _ _ => Set.mem_univ _,
      fun _ _ => Set.subset_union_left⟩
  rintro Y F H ⟨A,_,_,l,_,r⟩ x hx m
  exact Set.disjoint_left.mpr fun y a b => target _ b x hx (S.grows _ _ _ (r y a) (l _ m).2)

end Survey
end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset

variable {κ : Type} [Fintype κ] {d w h : ℕ} (q e : Param)

lemma bool_law (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∃ p : Param, p.val = μ.real {true} ∧ μ = bernoulliMeasure true false p := by
  let p : Param := ⟨μ.real {true},measureReal_nonneg,measureReal_le_one⟩
  have m : μ {true} = bernoulliMeasure true false p {true} := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl (by simp)).symm
  refine ⟨p,rfl,Measure.ext_of_singleton fun i => ?_⟩
  cases i with
  | true => exact m
  | false =>
    have c : ({false} : Set Bool) = {true}ᶜ := by ext x; cases x <;> simp
    rw [c,prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _),m]

lemma total_mp :
    ∃ p : Param, p.val ≤ q.val + Fintype.card κ * e.val ∧
      MeasurePreserving total (fieldLaw q e d κ) (law d p) := by
  let _ := bit_prob (κ := κ) q e
  let μ := Measure.infinitePi (bitLaw (κ := κ) q e)
  have m : Measurable (anyBit (κ := κ)) := measurable_of_finite _
  let _ : IsProbabilityMeasure (μ.map anyBit) := Measure.isProbabilityMeasure_map m.aemeasurable
  obtain ⟨p,r,b⟩ := bool_law (μ.map anyBit)
  refine ⟨p,?_,?_,?_⟩
  · rw [r,Measure.real,Measure.map_apply m (measurableSet_singleton _)]
    exact bit_union_bound q e
  · exact measurable_pi_lambda _ fun _ => m.comp (by fun_prop)
  have a := Measure.infinitePi_map_curry (fun (_ : Bond d) (j : Option κ) => bitLaw q e j)
  have f := Measure.infinitePi_map_pi (fun _ : Bond d => μ)
    (f := fun _ => anyBit) (fun _ => m)
  rw [b] at f
  unfold μ at f
  have flip := Measure.infinitePi_map_piCongrLeft
    (fun i : Bond d × Option κ => bitLaw q e i.2) (Equiv.prodComm (Option κ) (Bond d))
  rw [← a,← flip,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at f
  exact f

namespace Survey
variable {q e}

theorem compare (S : Survey κ d w h q e) (p : Param)
    (le : q.val + Fintype.card κ * e.val ≤ p.val)
    {E : Set (Configuration d)} (m : MeasurableSet E) (down : IsLowerSet E)
    (target : ∀ ω ∈ E, ∀ x ≤ w, ¬ S.live (x,h) (discovered S.area S.source ω)) :
    Search w h ∅ ∅ ((law d p).real E) := by
  obtain ⟨r,l,mp⟩ := total_mp (d := d) (κ := κ) q e
  have z := S.search E target
  rw [mp.measureReal_preimage m.nullMeasurableSet] at z
  exact Search.average (t := 0) le_rfl zero_le_one
    (by simpa using lower_mono m down r p (l.trans le)) z z

end Survey

lemma choose_rate (L : ℕ) {p : Param} (lt : q.val < p.val) :
    ∃ e : Param, 0 < e.val ∧ e.val < 1 ∧ q.val + L*e.val ≤ p.val := by
  let t := (p.val-q.val)/((L:ℝ)+2)
  have pos : 0 < t := div_pos (sub_pos.mpr lt) (by positivity)
  have bound : t < 1 := by
    apply (div_lt_one (by positivity : 0 < (L:ℝ)+2)).mpr
    linarith [q.property.1,p.property.2,(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  refine ⟨⟨t,pos.le,bound.le⟩,pos,bound,?_⟩
  change q.val + L*t ≤ p.val
  have v : t*((L:ℝ)+2) = p.val-q.val := div_mul_cancel₀ _ (by positivity)
  nlinarith

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset Relation

variable {d : ℕ}

def ballV (c : Vertex d) (n : ℕ) := {x : Vertex d | ∀ i, c i - n ≤ x i ∧ x i ≤ c i + n}

lemma ball_fin (c : Vertex d) (n : ℕ) : (ballV c n).Finite :=
  (Set.finite_Icc (fun i => c i - (n:ℤ)) (fun i => c i + (n:ℤ))).subset
    fun _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩

lemma ball_zero (d n : ℕ) : ballV (0 : Vertex d) n = cube d n := by
  ext x
  simp [ballV,cube,Pi.le_def,forall_and]

lemma ball_mono {c : Vertex d} {n m : ℕ} (le : n ≤ m) : ballV c n ⊆ ballV c m := by
  intro x hx i
  have := hx i
  omega

def orient (s : Bool) (z : ℤ) := if s then -z else z

abbrev Spin (d : ℕ) := Equiv.Perm (Fin d) × (Fin d → Bool)

def plane (c : Vertex d) (n : ℕ) (a : Fin d) (s : Fin d → Bool) :=
  {x ∈ ballV c n | orient (s a) (x a - c a) = n ∧ ∀ j, 0 ≤ orient (s j) (x j - c j)}

def face (d n : ℕ) (a : Fin d) := plane (0 : Vertex d) n a (fun _ => false)

variable (c : Vertex d) (s : Spin d)

def pointMap : Vertex d ≃ Vertex d where
  toFun x j := c j + orient (s.2 j) (x (s.1.symm j))
  invFun y i := orient (s.2 (s.1 i)) (y (s.1 i) - c (s.1 i))
  left_inv x := by funext i; simp [orient]; split <;> omega
  right_inv y := by funext j; simp [orient]; split <;> omega

lemma point_ball {x : Vertex d} {n : ℕ} (h : x ∈ ballV 0 n) :
    pointMap c s x ∈ ballV c n := by
  intro j
  have a := h (s.1.symm j)
  simp only [pointMap,Equiv.coe_fn_mk,orient,Pi.zero_apply] at a ⊢
  split <;> omega

lemma point_step (x : Vertex d) (i : Fin d) :
    pointMap c s (x + Pi.single i 1) =
      if s.2 (s.1 i) then pointMap c s x - Pi.single (s.1 i) 1
      else pointMap c s x + Pi.single (s.1 i) 1 := by
  funext j
  by_cases h : j = s.1 i
  · subst j
    split <;> simp [pointMap,orient, *] <;> ring
  have u : s.1.symm j ≠ i := fun e => h (s.1.symm_apply_eq.mp e)
  split <;> simp [pointMap,h,u]

def offset (i : Fin d) : Vertex d := if s.2 i then Pi.single i 1 else 0

def bondMap : Bond d ≃ Bond d where
  toFun b := (pointMap c s b.1 - offset s (s.1 b.2),s.1 b.2)
  invFun b := ((pointMap c s).symm (b.1 + offset s b.2),s.1.symm b.2)
  left_inv b := by simp
  right_inv b := by simp

def rotate (ω : Configuration d) : Configuration d := fun i => ω ((bondMap c s).symm i)

lemma rotate_mp (p : Param) : MeasurePreserving (rotate c s) (law d p) (law d p) :=
  by
    refine ⟨by unfold rotate; fun_prop,?_⟩
    have h : rotate c s = ⇑(MeasurableEquiv.piCongrLeft (fun _ => Bool) (bondMap c s)) := by
      funext ω j
      obtain ⟨i,rfl⟩ := (bondMap c s).surjective j
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [rotate]
    rw [h]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : Bond d => bernoulliMeasure true false p)
      (bondMap c s)

lemma rot_pos {ω : Configuration d} {x : Vertex d} {i : Fin d} (h : ω (x,i) = true) :
    OpenAdjacent (rotate c s ω) (pointMap c s x) (pointMap c s (x + Pi.single i 1)) := by
  have e : rotate c s ω (bondMap c s (x,i)) = true := by simp [rotate,h]
  change rotate c s ω (pointMap c s x - offset s (s.1 i),s.1 i) = true at e
  rw [point_step]
  refine ⟨s.1 i,?_⟩
  split_ifs with g
  · right; exact ⟨by simpa [offset,g] using e,by simp⟩
  exact .inl ⟨by simpa [offset,g] using e,rfl⟩

lemma rot_adj {ω : Configuration d} {x y : Vertex d} (h : OpenAdjacent ω x y) :
    OpenAdjacent (rotate c s ω) (pointMap c s x) (pointMap c s y) := by
  obtain ⟨i,⟨m,rfl⟩|⟨m,rfl⟩⟩ := h
  · exact rot_pos c s m
  obtain ⟨j,h⟩ := rot_pos c s m
  exact ⟨j,h.symm⟩

lemma rot_access {ω : Configuration d} {z : Vertex d} {m n : ℕ}
    (h : accessible (ballV 0 n) (ballV 0 m) ω z) :
    accessible (ballV c n) (ballV c m) (rotate c s ω) (pointMap c s z) := by
  obtain ⟨x,hx,k,p⟩ := h
  refine ⟨_,point_ball c s hx,point_ball c s k,?_⟩
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨rot_adj c s e.1,point_ball c s e.2.1,point_ball c s e.2.2⟩

def rich (D A U : Set (Vertex d)) (K : ℕ) :=
  {ω : Configuration d | ∃ T : Finset (Vertex d), K < T.card ∧
    ∀ z ∈ T, z ∈ U ∧ accessible D A ω z}

lemma rich_upper (D A U : Set (Vertex d)) (K : ℕ) : IsUpperSet (rich D A U K) := by
  rintro ω η le ⟨T,k,t⟩
  refine ⟨T,k,?_⟩
  intro z hz
  obtain ⟨u,x,a,b,w⟩ := t z hz
  exact ⟨u,x,a,b,way_inc w le Set.Subset.rfl⟩

lemma rich_local (D A U : Set (Vertex d)) (K : ℕ) : within (internal D) (rich D A U K) := by
  rintro ω η eq ⟨T,k,t⟩
  refine ⟨T,k,?_⟩
  intro z hz
  obtain ⟨u,x,a,b,w⟩ := t z hz
  exact ⟨u,x,a,b,ReflTransGen.mono
    (fun _ _ e => hop_transfer (V := D) (fun _ h => eq _ h.1) e.2.1 e) _ _ w⟩

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset Relation Filter
open scoped Topology

variable {d : ℕ}

lemma on_face {x : Vertex d} {n : ℕ} (h : x ∈ ballV 0 (n+1)) (m : x ∉ ballV 0 n)
    (a : Fin d) : ∃ s : Spin d, pointMap 0 s x ∈ face d (n+1) a := by
  change ¬ ∀ i, (0 : Vertex d) i - n ≤ x i ∧ x i ≤ (0 : Vertex d) i + n at m
  push Not at m
  obtain ⟨i,hi⟩ := m
  let p := Equiv.swap a i
  let s : Spin d := (p,fun j => decide (x (p.symm j) < 0))
  refine ⟨s,point_ball 0 s h,?_,?_⟩
  · have u := h i
    simp [s,pointMap,p,orient] at hi u ⊢
    split <;> omega
  intro j
  simp [s,pointMap,orient]
  split <;> omega

lemma reached_access {ω : Configuration d} {x : Vertex d} {m n : ℕ}
    (mn : m ≤ n) (h : reached ω m n x) :
    accessible (ballV 0 n) (ballV 0 m) ω x := by
  rw [ball_zero,ball_zero]
  obtain ⟨z,a,w⟩ := h
  refine ⟨z,a,cube_mono mn a,ReflTransGen.mono ?_ _ _ w⟩
  intro u v e
  have g : restricted ω n ≤ ω := by
    intro b
    unfold restricted
    split
    · exact le_rfl
    exact bot_le
  obtain ⟨i,t⟩ := e
  exact ⟨adj_mono g ⟨i,t⟩,restricted_step (ω := ω) ⟨i,t.symm⟩,restricted_step ⟨i,t⟩⟩

def standard (m n K : ℕ) (a : Fin d) := rich (ballV 0 n) (ballV 0 m) (face d n a) K

lemma fan_cover {m n K : ℕ} (mn : m ≤ n+1) (a : Fin d) :
    {ω : Configuration d | Fintype.card (Spin d) * (K*d + K*d) < (exits ω m (n+1)).card} ⊆
      ⋃ s : Spin d, (rotate 0 s) ⁻¹' standard m (n+1) K a := by
  classical
  intro ω many
  by_contra miss
  let T := fun s : Spin d =>
    outlets (ballV 0 (n+1)) (ballV 0 m) (ball_fin (0 : Vertex d) (n+1)).toFinset (rotate 0 s ω)
  let U := fun s => (T s).filter (· ∈ face d (n+1) a)
  have small : ∀ s, (U s).card ≤ K := by
    intro s
    apply le_of_not_gt
    intro big
    apply miss
    apply Set.mem_iUnion.mpr
    refine ⟨s,U s,big,?_⟩
    intro z hz
    obtain ⟨t,u⟩ := mem_filter.mp hz
    exact ⟨u,(mem_filter.mp t).2⟩
  let V := fun s => ((U s).image (pointMap 0 s).symm) ×ˢ (univ : Finset (Fin d))
  let B := fun s => V s ∪ (V s).image (fun b => (b.1 - Pi.single b.2 1,b.2))
  have bound : ∀ s ∈ univ, (B s).card ≤ K*d + K*d := by
    intro s _
    have l : (V s).card ≤ K*d := by
      unfold V
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_image_le.trans (small s))
    exact (card_union_le _ _).trans (Nat.add_le_add l (card_image_le.trans l))
  have take : ∀ x, reached ω m (n+1) x → x ∉ cube d n → ∀ j, ∃ s, (x,j) ∈ V s := by
    intro x h k j
    have b := reached_in mn h
    rw [← ball_zero] at b k
    obtain ⟨s,t⟩ := on_face b k a
    refine ⟨s,mem_product.mpr ⟨mem_image.mpr ⟨pointMap 0 s x,?_,by simp⟩,mem_univ _⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(ball_fin (0 : Vertex d) (n+1)).mem_toFinset.mpr t.1,
      rot_access 0 s (reached_access mn h)⟩,t⟩
  have sub : exits ω m (n+1) ⊆ univ.biUnion B := by
    intro i hi
    obtain ⟨t,u⟩ := mem_filter.mp hi
    have g := (mem_sdiff.mp t).2
    rw [inner_iff] at g
    rcases u with h|h
    · obtain ⟨s,b⟩ := take _ h (fun c =>
        g ⟨cube_mono (by omega) c,(tip_bounds i n).1 c⟩) i.2
      exact mem_biUnion.mpr ⟨s,mem_univ _,mem_union.mpr (.inl b)⟩
    obtain ⟨s,b⟩ := take _ h (fun c =>
      g ⟨(tip_bounds i n).2 c,cube_mono (by omega) c⟩) i.2
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_union.mpr (.inr
      (mem_image.mpr ⟨_,b,by simp [tip]⟩))⟩
  exact (not_le.mpr many) ((card_le_card sub).trans
    (by simpa only [card_univ] using card_biUnion_le_card_mul univ B _ bound))

theorem fan_limit (p : Param) (hp : p.val < 1)
    (surv : 0 < law d p {ω | (cluster ω 0).Infinite}) (a : Fin d)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      (law d p).real (standard m (n+1) K a)ᶜ ≤ δ := by
  classical
  let _ := law_prob d p
  let b := Fintype.card (Spin d)
  filter_upwards [abundant p hp surv (pow_pos pos b)] with m hm
  intro K
  filter_upwards [hm (b*(K*d + K*d)),eventually_ge_atTop m] with n hn le
  let A := standard m (n+1) K a
  let I := internal (ballV (0 : Vertex d) (n+1))
  have fin : I.Finite := internal_fin (ball_fin _ _)
  have l : within I A := rich_local _ _ _ _
  let W := fun s : Spin d => rotate 0 s ⁻¹' A
  let J := ⋃ s : Spin d, (bondMap 0 s).symm '' I
  have fj : J.Finite := Set.finite_iUnion (fun s => fin.image _)
  have loc : ∀ s, localTo fj.toFinset (W s) := by
    intro s ω η eq h
    apply l (rotate 0 s ω) (rotate 0 s η) _ h
    exact fun i hi => eq _ (fj.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨s,i,hi,rfl⟩))
  have up : ∀ s, IsUpperSet (W s) := fun s ω η e h =>
    rich_upper _ _ _ _ (show rotate 0 s ω ≤ rotate 0 s η from fun i => e _) h
  have eq : ∀ s, (law d p).real (W s) = (law d p).real A := fun s =>
    (rotate_mp 0 s p).measureReal_preimage (within_meas fin l).nullMeasurableSet
  let j : Spin d := (Equiv.refl _,fun _ => false)
  have z := local_root p W _ loc up j (fun s => (eq s).trans (eq j).symm)
  rw [eq j,← probReal_compl_eq_one_sub (within_meas fin l)] at z
  have v := measureReal_mono (μ := law d p) (fan_cover (K := K) (by omega : m ≤ n+1) a)
  apply le_of_not_gt
  intro bad
  have r := pow_le_pow_left₀ pos.le bad.le b
  have f := r.trans z
  change 1 - δ^b < (law d p).real {ω | b*(K*d+K*d) < (exits ω m (n+1)).card} at hn
  exact (not_lt.mpr (show (law d p).real (⋃ s, W s) ≤ 1 - δ^b by linarith only [f]))
    (hn.trans_le v)

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset Relation

variable {d : ℕ}

lemma move_fan (p : Param) (m n K : ℕ) (a i : Fin d) (c : Vertex d) (g : Fin d → Bool)
    (A : Set (Vertex d)) (sub : ballV c m ⊆ A) :
    (law d p).real (rich (ballV c n) A (plane c n i g) K)ᶜ ≤
    (law d p).real (standard m n K a)ᶜ := by
  classical
  let _ := law_prob d p
  let s : Spin d := (Equiv.swap a i,g)
  have t : ∀ x ∈ face d n a, pointMap c s x ∈ plane c n i g := by
    rintro x ⟨b,l,r⟩
    simp [orient] at l r
    refine ⟨point_ball _ _ b,?_,?_⟩
    · simp [pointMap,s,orient]; split <;> omega
    intro j
    have h := r (s.1.symm j)
    change 0 ≤ orient (s.2 j) (c j + orient (s.2 j) (x (s.1.symm j)) - c j)
    cases s.2 j <;> simp [orient,h]
  have h : rotate c s ⁻¹' (rich (ballV c n) A (plane c n i g) K)ᶜ ⊆
      (standard m n K a)ᶜ := by
    rintro ω bad ⟨T,k,u⟩
    apply bad
    refine ⟨T.image (pointMap c s),by rw [card_image_of_injective _ (pointMap c s).injective]; exact k,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨y,a,b,w⟩ := rot_access c s (u x hx).2
    exact ⟨t x (u x hx).1,y,sub a,b,w⟩
  rw [← (rotate_mp c s p).measureReal_preimage
    (within_meas (internal_fin (ball_fin c n)) (rich_local _ _ _ _)).compl.nullMeasurableSet]
  exact measureReal_mono h

noncomputable def nest (m : ℕ) (x : Vertex d) :=
  (ball_fin x m).toFinset ×ˢ (univ : Finset (Fin d))

lemma nest_mem {m : ℕ} {x : Vertex d} {i : Bond d} :
    i ∈ nest m x ↔ i.1 ∈ ballV x m := by simp [nest]

lemma nest_size (m : ℕ) (x : Vertex d) : (nest m x).card ≤ (2*m+1)^d*d := by
  let a := fun i => x i - (m:ℤ)
  let b := fun i => x i + (m:ℤ)
  apply le_trans (b := (Icc a b ×ˢ (univ : Finset (Fin d))).card)
  · apply card_le_card
    intro i h
    have t := nest_mem.mp h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨fun j => (t j).1,fun j => (t j).2⟩,mem_univ _⟩
  rw [card_product,Pi.card_Icc,card_univ,Fintype.card_fin]
  have k : ∀ i, (Icc (a i) (b i)).card = 2*m+1 := by
    intro j
    rw [Int.card_Icc]
    unfold a b; omega
  simp [k]

lemma nest_reached {m : ℕ} {A D : Set (Vertex d)} {x : Vertex d} {ω : Configuration d}
    (h : accessible D A ω x) (s : ballV x m ⊆ D) (f : ω ∈ fully (nest m x)) :
    ballV x m ⊆ discovered D A ω := by
  intro z hz
  have sub : ∀ y ∈ betweenV x z, y ∈ ballV x m := by
    intro y hy i
    have := between_iff.mp hy i
    have := hz i
    omega
  have w : Way ω D x z := column_connect (fun y hy => s (sub y hy))
    (fun _ hi => f _ (nest_mem.mpr (sub _ (mem_product.mp hi).1)))
  obtain ⟨a,b,c,u⟩ := h
  exact .inr ⟨a,b,c,u.trans w⟩

def residue (m : ℕ) (x : Vertex d) (j : Fin d) : Fin (2*m+1) :=
  ⟨(x j % ((2*m+1:ℕ):ℤ)).toNat,by
    have := Int.emod_lt_of_pos (x j) (show (0:ℤ) < ((2*m+1:ℕ):ℤ) by omega)
    omega⟩

lemma spaced (m : ℕ) {x y : Vertex d} (h : residue m x = residue m y) (ne : x ≠ y) :
    Disjoint (nest m x) (nest m y) := by
  apply disjoint_left.mpr
  intro i u v
  apply ne
  funext j
  have a := nest_mem.mp u j
  have b := nest_mem.mp v j
  let M : ℤ := ((2*m+1 : ℕ) : ℤ)
  have pos : 0 < M := by unfold M; omega
  have e : (x j % M).toNat = (y j % M).toNat := congrArg Fin.val (congrFun h j)
  have p := Int.emod_nonneg (x j) pos.ne'
  have q := Int.emod_nonneg (y j) pos.ne'
  have r := Int.emod_add_mul_ediv (x j) M
  have t := Int.emod_add_mul_ediv (y j) M
  have z : M = 2*(m:ℤ)+1 := by unfold M; omega
  rcases lt_trichotomy (x j / M) (y j / M) with l|l|l
  · have := mul_le_mul_of_nonneg_left (show x j / M + 1 ≤ y j / M by omega) pos.le
    rw [mul_add,mul_one] at this; omega
  · rw [l] at r; omega
  have := mul_le_mul_of_nonneg_left (show y j / M + 1 ≤ x j / M by omega) pos.le
  rw [mul_add,mul_one] at this; omega

theorem bloom (p : Param) (m k : ℕ) (T : Finset (Vertex d))
    (big : k * Fintype.card (Fin d → Fin (2*m+1)) < T.card) :
    (law d p).real {ω | ∀ x ∈ T, ω ∉ fully (nest m x)} ≤
    (1-p.val^((2*m+1)^d*d))^k := by
  classical
  let _ := law_prob d p
  obtain ⟨U,sub,b,eq⟩ := color_pack (residue m) T
  have num : k ≤ U.card := by
    by_contra! l
    exact (not_le.mpr big) (b.trans (Nat.mul_le_mul_right _ l.le))
  have inj : Set.InjOn (nest (d := d) m) (U : Set (Vertex d)) := by
    intro x hx y hy g
    by_contra ne
    have m1 : (x, (Classical.choice (show Nonempty (Fin d) from by
      by_contra empty; apply ne; funext j; exact (empty ⟨j⟩).elim))) ∈ nest m x :=
      nest_mem.mpr (by intro j; dsimp; omega)
    exact disjoint_left.mp (spaced m (eq x hx y hy) ne) m1 (g ▸ m1)
  apply le_trans _ (sprinkle_bound p (U.image (nest m)) _ _ _)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω h s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact h x (sub hx)
  · intro s hs t ht ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact spaced m (eq x hx y hy) (mt (congrArg (nest m)) ne)
  · rwa [card_image_of_injOn inj]
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact nest_size m x

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Finset Relation Filter

variable {d : ℕ}

lemma triple_bound (q r e : Param) {A : Set (Duo d × Configuration d)} (ma : MeasurableSet A)
    {B : Set (Duo d)} (mb : MeasurableSet B) {δ : ℝ} (hδ : 0 ≤ δ)
    (cond : ∀ ω ∉ B, (law d e).real (Prod.mk ω ⁻¹' A) ≤ δ) :
    (((pairLaw d q r).prod (law d e))).real A ≤ (pairLaw d q r).real B + δ := by
  let _ := pair_prob q r d
  let _ := law_prob d e
  let D := B ×ˢ (Set.univ : Set (Configuration d))
  have md : MeasurableSet D := mb.prod MeasurableSet.univ
  have hd : (((pairLaw d q r).prod (law d e))).real D = (pairLaw d q r).real B := by
    simp [Measure.real,D,pairLaw,Measure.prod_prod]
  have small : (((pairLaw d q r).prod (law d e))).real (A \ D) ≤ δ := by
    unfold Measure.real
    rw [Measure.prod_apply (ma.diff md)]
    apply le_trans _ (ENNReal.toReal_ofReal hδ).le
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply le_trans (b := ∫⁻ _ : Duo d, ENNReal.ofReal δ ∂pairLaw d q r)
    · apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · have : Prod.mk x ⁻¹' (A \ D) = ∅ := by ext; simp [D,hx]
        simp [this]
      apply le_trans (measure_mono (Set.preimage_mono Set.sdiff_subset))
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr (cond x hx)
    simp
  exact (measureReal_mono (show A ⊆ D ∪ (A \ D) by tauto_set) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hd.le small))

lemma rich_eq {U : Set (Vertex d)} (f : U.Finite)
    (D A : Set (Vertex d)) (k : ℕ) :
    (rich D A U k)ᶜ = {ω | (outlets D A f.toFinset ω).card ≤ k} := by
  classical
  ext ω
  constructor
  · intro h
    change (outlets D A f.toFinset ω).card ≤ k
    apply le_of_not_gt
    exact fun m => h ⟨_,m,fun _ a =>
      ⟨f.mem_toFinset.mp (mem_filter.mp a).1,(mem_filter.mp a).2⟩⟩
  rintro h ⟨T,n,t⟩
  exact (not_le.mpr n) ((card_le_card (show T ⊆ outlets D A f.toFinset ω from
    fun x hx => mem_filter.mpr ⟨f.mem_toFinset.mpr (t x hx).1,(t x hx).2⟩)).trans h)

def Step (d : ℕ) (q e : Param) (m n : ℕ) :=
  ∀ (c : Vertex d) (i : Fin d) (g : Fin d → Bool) (D A : Set (Vertex d)),
    D.Finite → ballV c (n+m) ⊆ D → ballV c m ⊆ A →
    (pairLaw d q e).real {x | ¬ ∃ z ∈ plane c n i g,
      ballV z m ⊆ discovered D A (opened A x)} ≤ risk

lemma extra_draw (q r e : Param) (lt : r.val < e.val) :
    MeasurePreserving (fun x : Duo d × Configuration d => (x.1.1,merged (x.1.2,x.2)))
      ((pairLaw d q r).prod (law d (sprinkleRate r e lt))) (pairLaw d q e) := by
  let _ := law_prob d q
  let _ := law_prob d r
  let _ := law_prob d (sprinkleRate r e lt)
  let _ := pair_prob r (sprinkleRate r e lt) d
  exact ((MeasurePreserving.id (law d q)).prod (or_mp r e lt)).comp
    (measurePreserving_prodAssoc _ _ _)

lemma opened_more (A : Set (Vertex d)) (x : Duo d) (η : Configuration d) :
    splice (contacts A) x ≤ opened A (x.1,merged (x.2,η)) ∧
    η ≤ opened A (x.1,merged (x.2,η)) := by
  classical
  have b : ∀ a b c : Bool, a ≤ (a || (b || c)) ∧ c ≤ (a || (b || c)) ∧
      b ≤ ((b || c) || (b || c)) ∧ c ≤ ((b || c) || (b || c)) := by decide
  constructor <;> intro i <;> simp only [opened,merged,splice] <;> split <;>
    first | exact (b (x.1 i) (x.2 i) (η i)).1 | exact (b (x.1 i) (x.2 i) (η i)).2.1 |
      exact (b (x.1 i) (x.2 i) (η i)).2.2.1 | exact (b (x.1 i) (x.2 i) (η i)).2.2.2

theorem slab_step (a : Fin d) (q e : Param) (hq : q.val < 1)
    (h : 0 < law d q {ω | (cluster ω 0).Infinite}) (he : 0 < e.val) :
    ∃ m n : ℕ, 1 ≤ m ∧ 2*m ≤ n ∧ Step d q e m n := by
  classical
  let r : Param := ⟨e.val/2,by constructor <;> linarith [e.property.2]⟩
  have hr : 0 < r.val := half_pos he
  have lt : r.val < e.val := half_lt_self he
  let t := sprinkleRate r e lt
  let _ := law_prob d q
  let _ := law_prob d t
  let _ := pair_prob q r d
  let δ := risk/3
  have hd : 0 < δ := div_pos risk_bounds.1 (by norm_num)
  obtain ⟨j,hj⟩ := repeat_scale q r hq hr
  obtain ⟨m,hm,mp⟩ := ((fan_limit q hq h a (mul_pos (pow_pos hd (j+1)) hd)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨k,hk⟩ := sprinkle_scale t (rate_pos _ _ _) ((2*m+1)^d*d) hd
  let L := k * Fintype.card (Fin d → Fin (2*m+1))
  obtain ⟨n,hn,nm⟩ := ((hm ((j+1)*L)).and (eventually_ge_atTop (2*m))).exists
  refine ⟨m,n+1,mp,by omega,?_⟩
  intro c i g D A f area start
  let U := plane c (n+1) i g
  have fu : U.Finite := (ball_fin c (n+1)).subset (fun _ b => b.1)
  let W := ballV c (n+1)
  let B := {x : Duo d | (outlets W A fu.toFinset (splice (contacts A) x)).card ≤ L}
  have mb : MeasurableSet B := by
    have u := within_meas (internal_fin (ball_fin c (n+1))) (rich_local W A U L)
    have v := u.compl
    rw [rich_eq fu] at v
    exact (splice_mp q (contacts A)).measurable v
  have small : (pairLaw d q r).real B ≤ δ+δ := by
    apply reopen q r hr (lt.trans_le e.property.2) W A (ball_fin _ _) fu.toFinset j hj L hd
    rw [← rich_eq fu]
    exact (move_fan q m (n+1) _ a i c g A start).trans hn
  let E := {x : Duo d | ¬ ∃ z ∈ U, ballV z m ⊆ discovered D A (opened A x)}
  have me : MeasurableSet E := by
    let b := internal_fin f
    apply pair_meas (s := b.toFinset)
    intro x y eq bad
    have v : discovered D A (opened A y) = discovered D A (opened A x) := by
      apply discovered_local (ω := opened A x) _ rfl
      intro l hl
      have w := eq l (b.mem_toFinset.mpr hl.1)
      exact opened_eq (x := x) (y := y) (fun _ => congrArg Prod.fst w) (congrArg Prod.snd w)
    simp only [E,Set.mem_ofPred_eq,v]
    exact bad
  change (pairLaw d q e).real E ≤ risk
  let mp := extra_draw (d := d) q r e lt
  rw [← mp.measureReal_preimage me.nullMeasurableSet]
  apply le_trans _ (show (pairLaw d q r).real B + δ ≤ risk by unfold δ at *; linarith only [small])
  apply triple_bound q r t (mp.measurable me) mb hd.le
  intro x hx
  let T := outlets W A fu.toFinset (splice (contacts A) x)
  apply le_trans _ ((bloom t m k T (lt_of_not_ge hx)).trans hk.le)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro η bad z hz op
  obtain ⟨m1,b⟩ := mem_filter.mp hz
  have uz : z ∈ U := fu.mem_toFinset.mp m1
  obtain ⟨v,hv,dv,w⟩ := b
  have sub : W ⊆ D := (ball_mono (Nat.le_add_right _ _)).trans area
  have seed : ballV z m ⊆ D := by
    intro y hy
    apply area
    intro l
    have := uz.1 l
    have := hy l
    omega
  have more := opened_more A x η
  apply bad
  refine ⟨z,uz,nest_reached ⟨v,hv,sub dv,way_inc w more.1 sub⟩ seed ?_⟩
  intro l hl
  have v := more.2 l
  rw [op l hl] at v
  exact le_antisymm le_top v

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset Relation

variable {d : ℕ} {m n w h : ℕ} {a b : Fin d}

def center (c : Vertex d) (a b : Fin d) (n : ℕ) (p : Pt) : Vertex d :=
  fun j => c j + if j = a then (p.1:ℤ)*n else if j = b then (p.2:ℤ)*n else 0

lemma center_a (c : Vertex d) (a b : Fin d) (n : ℕ) (p : Pt) :
    center c a b n p a = c a + (p.1:ℤ)*n := by simp [center]

lemma center_b (c : Vertex d) (ab : a ≠ b) (n : ℕ) (p : Pt) :
    center c a b n p b = c b + (p.2:ℤ)*n := by simp [center,ab.symm]

lemma center_edge (c : Vertex d) (ab : a ≠ b) {s p : Pt} (ne : s ≠ p) (e : edge s p)
    (n : ℕ) :
    ∃ i : Fin d, (center c a b n p i = center c a b n s i + n ∨
      center c a b n p i = center c a b n s i - n) ∧
      ∀ j, j ≠ i → center c a b n p j = center c a b n s j := by
  simp only [edge,near] at e
  have diff : s.1 ≠ p.1 ∨ s.2 ≠ p.2 := by
    by_contra! k
    exact ne (Prod.ext k.1 k.2)
  rcases e.2 with u|u
  · refine ⟨b,?_,fun j hj => by simp [center,hj,u]⟩
    rw [center_b c ab,center_b c ab]
    rcases (show p.2 = s.2+1 ∨ s.2 = p.2+1 by omega) with h|h
    · left; rw [h]; push_cast; ring
    right; rw [h]; push_cast; ring
  refine ⟨a,?_,fun j hj => by simp [center,hj,u]⟩
  rw [center_a,center_a]
  rcases (show p.1 = s.1+1 ∨ s.1 = p.1+1 by omega) with h|h
  · left; rw [h]; push_cast; ring
  right; rw [h]; push_cast; ring

lemma steering {u v x : Vertex d} (hx : x ∈ ballV u n) {i : Fin d}
    (hi : v i = u i + n ∨ v i = u i - n) (rest : ∀ j, j ≠ i → v j = u j)
    (mn : m ≤ n) :
    ballV x (n+m) ⊆ ballV v (4*n) ∧
    ∃ g, plane x n i g ⊆ ballV v n := by
  constructor
  · intro z hz j
    have := hx j
    have := hz j
    by_cases e : j = i
    · subst j; omega
    rw [rest j e]
    omega
  let g := fun j => decide (if j = i then v i < u i else v j < x j)
  refine ⟨g,?_⟩
  rintro z ⟨hz,eq,sign⟩ j
  have := hx j
  have := hz j
  by_cases e : j = i
  · subst j
    simp only [orient,g,decide_eq_true_eq] at eq
    split at eq <;> omega
  have t := sign j
  simp only [orient,g,if_neg e,decide_eq_true_eq] at t
  have := rest j e
  split at t <;> omega

abbrev Paint := Fin 10 × Fin 10
def paint (p : Pt) : Paint := (⟨p.1%10,by omega⟩,⟨p.2%10,by omega⟩)

lemma paint_sep (c : Vertex d) (ab : a ≠ b) (hn : 0 < n) (p s : Pt)
    (ne : p ≠ s) (eq : paint p = paint s) :
    Disjoint (ballV (center c a b n p) (4*n)) (ballV (center c a b n s) (4*n)) := by
  have key : ∀ x y : ℕ, ∀ z k : ℤ, x%10 = y%10 →
      (k + (x:ℤ)*n - ↑(4*n) ≤ z ∧ z ≤ k + (x:ℤ)*n + ↑(4*n)) →
      (k + (y:ℤ)*n - ↑(4*n) ≤ z ∧ z ≤ k + (y:ℤ)*n + ↑(4*n)) → x = y := by
    intro x y z k e hx hy
    rcases lt_trichotomy x y with l|l|l
    · have t := Nat.mul_le_mul_right n (show x + 10 ≤ y by omega)
      rw [Nat.add_mul] at t; omega
    · exact l
    have t := Nat.mul_le_mul_right n (show y + 10 ≤ x by omega)
    rw [Nat.add_mul] at t; omega
  apply Set.disjoint_left.mpr
  intro z u v
  have l := u a
  have r := v a
  have t := u b
  have k := v b
  rw [center_a] at l r
  rw [center_b c ab] at t k
  exact ne (Prod.ext (key _ _ _ _ (congrArg (fun p : Paint => p.1.val) eq) l r)
    (key _ _ _ _ (congrArg (fun p : Paint => p.2.val) eq) t k))

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset Relation

variable {d : ℕ} {m n w h : ℕ} {a b : Fin d} {q e p : Param}

lemma cross_portion {ω : Configuration d} {A D : Set (Vertex d)} {l t : ℤ}
    (lt : l < t) (fit : ∀ z ∈ D, l ≤ z b → z b ≤ t → z ∈ A)
    {x y : Vertex d} (dx : x ∈ D) (lx : x b ≤ l) (r : Way ω D x y) (ty : t ≤ y b) :
    ∃ z, spans ω A b l t z := by
  have aux : ∀ u, Way ω D x u → (∃ z, spans ω A b l t z) ∨
      (u b < t ∧ (l ≤ u b → ∃ z ∈ A, z b = l ∧ Way ω A z u)) := by
    intro u path
    induction path with
    | refl =>
      right
      exact ⟨by omega,fun le => ⟨x,fit _ dx le (by omega),by omega,.refl⟩⟩
    | @tail u v _ edge ih =>
      rcases ih with h|⟨low,k⟩
      · exact .inl h
      have step : v b ≤ u b + 1 := by
        obtain ⟨i,⟨_,g⟩|⟨_,g⟩⟩ := edge.1 <;> have z := congrFun g b <;>
          simp only [Pi.add_apply,Pi.single_apply] at z <;> split_ifs at z <;> omega
      have cont : l ≤ v b → ∃ z ∈ A, z b = l ∧ Way ω A z v := by
        intro lev
        have mv := fit v edge.2.2 lev (by omega)
        rcases lev.eq_or_lt with h|h
        · exact ⟨v,mv,h.symm,.refl⟩
        have le : l ≤ u b := by omega
        obtain ⟨z,m,g,w⟩ := k le
        exact ⟨z,m,g,w.tail ⟨edge.1,fit u edge.2.1 le low.le,mv⟩⟩
      by_cases h : v b < t
      · exact .inr ⟨h,cont⟩
      obtain ⟨z,m,g,w⟩ := cont (by omega)
      exact .inl ⟨z,m,g,v,by omega,w⟩
  exact (aux y r).resolve_right (fun z => (not_lt.mpr ty) z.1)

def active (c : Vertex d) (m n : ℕ) (A : Set (Vertex d)) :=
  ∃ x ∈ ballV c n, ballV x m ⊆ A

theorem rectangle_search (ab : a ≠ b) (mp : 1 ≤ m) (mn : 2*m ≤ n)
    (step : Step d q e m n) (le : q.val + Fintype.card Paint * e.val ≤ p.val)
    (A : Set (Vertex d)) (fin : A.Finite) (l t : ℤ) (lt : l < t)
    (c : Vertex d) (start : c b + ↑m ≤ l) (last : t ≤ c b + (h:ℤ)*n - n)
    (fits : ∀ s ∈ box w h, ∀ z ∈ ballV (center c a b n s) (4*n),
      l ≤ z b → z b ≤ t → z ∈ A) :
    Search w h ∅ ∅ ((law d p).real {ω | ¬ ∃ x, spans ω A b l t x}) := by
  classical
  let C := center c a b n
  let Z := fun s => if s ∈ box w h then ballV (C s) (4*n) else ∅
  let D := ⋃ s ∈ box w h, Z s
  let U := {z ∈ D | z b ≤ l}
  have zd : ∀ s, Z s ⊆ D := by
    intro s
    by_cases u : s ∈ box w h
    · exact fun _ m => Set.mem_iUnion₂.mpr ⟨s,u,m⟩
    simp [Z,u]
  have zf : ∀ s, (Z s).Finite := by
    intro s
    unfold Z
    split
    · exact ball_fin _ _
    exact Set.finite_empty
  have df : D.Finite := (box w h).finite_toSet.biUnion (fun s _ => zf s)
  have eq : ∀ s ∈ box w h, Z s = ballV (C s) (4*n) := fun _ m => if_pos m
  have dis : ∀ s u, s ≠ u → paint s = paint u → Disjoint (Z s) (Z u) := by
    intro s u ne g
    unfold Z
    split_ifs
    · exact paint_sep c ab (by omega) s u ne g
    all_goals simp
  have live : ∀ s V W, V ⊆ W → active (C s) m n V → active (C s) m n W :=
    fun _ _ _ sub ⟨x,g,k⟩ => ⟨x,g,k.trans sub⟩
  have test : ∀ s ∈ box w h, ∀ V, U ⊆ V → V ⊆ D →
      (s.2 = 0 ∨ ∃ u ∈ box w h, active (C u) m n V ∧ edge u s) →
      (pairLaw d q e).real {x | ¬ active (C s) m n (discovered (Z s) V (opened V x))} ≤ risk := by
    let _ := pair_prob q e d
    intro s hs V uv _ f
    by_cases yes : active (C s) m n V
    · have all : ∀ x, active (C s) m n (discovered (Z s) V (opened V x)) :=
        fun _ => live _ _ _ Set.subset_union_left yes
      simpa [all] using risk_bounds.1.le
    rcases f with zero|⟨u,_,hu,k⟩
    · exfalso
      apply yes
      refine ⟨C s,by intro j; omega,?_⟩
      intro z hz
      apply uv
      refine ⟨zd s (by rw [eq s hs]; exact ball_mono (by omega) hz),?_⟩
      have r := (hz b).2
      unfold C at r
      rw [center_b c ab,zero,Nat.cast_zero,zero_mul,add_zero] at r
      exact r.trans start
    have ne : u ≠ s := by rintro rfl; contradiction
    obtain ⟨i,g,rest⟩ := center_edge c ab ne k n
    obtain ⟨x,hx,xv⟩ := hu
    obtain ⟨sub,f,planeSub⟩ := steering hx g rest (show m ≤ n by omega)
    apply le_trans _ (step x i f (Z s) V (zf s) (by rw [eq s hs]; exact sub) xv)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro y bad ⟨z,hz,r⟩
    exact bad ⟨z,planeSub hz,r⟩
  let S : Survey Paint d w h q e := ⟨D,U,df,fun _ a => a.1,Z,zd,paint,dis,
    fun s => active (C s) m n,live,test⟩
  apply S.compare p le
  · apply within_meas (internal_fin fin)
    rintro ω η g bad ⟨x,mx,r,y,my,v⟩
    apply bad
    exact ⟨x,mx,r,y,my,ReflTransGen.mono
      (fun _ _ k => hop_transfer (V := A) (fun _ t => (g _ t.1).symm) k.2.1 k) _ _ v⟩
  · rintro ω η g bad ⟨x,mx,r,y,my,v⟩
    exact bad ⟨x,mx,r,y,my,way_inc v g Set.Subset.rfl⟩
  rintro ω bad i _ ⟨z,hz,r⟩
  have big : t ≤ z b := by
    have bound : center c a b n (i,h) b - n ≤ z b := (hz b).1
    rw [center_b c ab] at bound
    exact last.trans bound
  have seen : z ∈ discovered D U ω := r (by intro j; omega)
  rcases seen with s|⟨x,u,v,k⟩
  · exact (not_lt.mpr (big.trans s.2)) lt
  apply bad
  apply cross_portion lt _ v u.2 k big
  intro y hy
  obtain ⟨s,hs,m⟩ := Set.mem_iUnion₂.mp hy
  exact fits s hs y (by rwa [← eq s hs])

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset

variable {d m n w h r : ℕ} {a b : Fin d} {q e p : Param}

def tube (a b : Fin d) (n w : ℕ) (O : Vertex d) (l t : ℤ) :=
  {z : Vertex d | l ≤ z b ∧ z b ≤ t ∧ ∀ j, j ≠ b →
    O j ≤ z j ∧ z j < O j + (if j = a then (((w+9)*n : ℕ) : ℤ) else ((9*n : ℕ) : ℤ))}

lemma tube_search (ab : a ≠ b) (mp : 1 ≤ m) (mn : 2*m ≤ n)
    (step : Step d q e m n) (le : q.val + Fintype.card Paint * e.val ≤ p.val)
    (A : Set (Vertex d)) (fin : A.Finite) (l t : ℤ) (lt : l < t)
    (O : Vertex d) (length : t + 2*(n:ℤ) ≤ l + (h:ℤ)*n)
    (sub : tube a b n w O l t ⊆ A) :
    Search w h ∅ ∅ ((law d p).real {ω | ¬ ∃ x, spans ω A b l t x}) := by
  let c := fun i => if i = b then l - (n:ℤ) else O i + 4*n
  apply rectangle_search ab mp mn step le A fin l t lt c (by simp [c]; omega)
    (by simp [c]; omega)
  intro s hs z hz lz tz
  apply sub
  refine ⟨lz,tz,?_⟩
  intro j jb
  have u := hz j
  have v := (mem_box.mp hs).1
  have k : (s.1:ℤ)*n ≤ w*(n:ℤ) := by exact_mod_cast Nat.mul_le_mul_right n v
  have y : (0:ℤ) ≤ (s.1:ℤ)*n := by positivity
  simp only [center,c,if_neg jb] at u
  by_cases g : j = a
  · rw [if_pos g] at u ⊢
    push_cast at u ⊢
    constructor <;> nlinarith
  rw [if_neg g] at u ⊢
  omega

def widths (a b : Fin d) (n w r : ℕ) (j : Fin d) :=
  if j = a ∨ j = b then r*((w+9)*n) else 9*n

def pattern (ab : a ≠ b) (hn : 2 ≤ n) (hr : 0 < r) (w : ℕ) :
    Strips d r (9*n) where
  W := widths a b n w r
  pos := by intro j; unfold widths; split <;> positivity
  a := a
  b := b
  ab := ab
  wide := by
    simp [widths]
    exact hn.trans ((Nat.le_mul_of_pos_left _ (show 0 < w+9 by omega)).trans
      (Nat.le_mul_of_pos_left _ hr))
  tall := by
    simp [widths]
    exact hn.trans ((Nat.le_mul_of_pos_left _ (show 0 < w+9 by omega)).trans
      (Nat.le_mul_of_pos_left _ hr))
  thin := by intro j ja jb; simp [widths,ja,jb]
  band := fun u s =>
    let B : ℤ := ((w+9)*n : ℕ)
    let x := u a * (↑r*B) + (s.val:ℤ)*B
    Set.Ico x (x+B)
  sep := by
    intro u s t ne
    apply Set.disjoint_left.mpr
    intro y hy hz
    let B : ℤ := ((w+9)*n : ℕ)
    let x := u a * (↑r*B)
    change x + (s.val:ℤ)*B ≤ y ∧ y < x + (s.val:ℤ)*B + B at hy
    change x + (t.val:ℤ)*B ≤ y ∧ y < x + (t.val:ℤ)*B + B at hz
    have pos : 0 ≤ B := by unfold B; positivity
    rcases lt_or_gt_of_ne (mt Fin.ext ne) with l|l
    · have v := mul_le_mul_of_nonneg_right (show (s.val:ℤ)+1 ≤ t.val by omega) pos
      rw [add_mul,one_mul] at v; omega
    have v := mul_le_mul_of_nonneg_right (show (t.val:ℤ)+1 ≤ s.val by omega) pos
    rw [add_mul,one_mul] at v; omega

def tallCount (r w : ℕ) := 2*r*(w+9)+2

lemma tall_le (hw : 1 ≤ w) (r : ℕ) : tallCount r w ≤ (20*r+2)*w := by
  unfold tallCount
  nlinarith

lemma hall_fin (T : Tiling d) (u : Vertex d) (i : Fin d) : (T.hall u i).Finite :=
  (Set.finite_Icc _ _).union (Set.finite_Icc _ _)

lemma hall_length (T : Tiling d) (u : Vertex d) (i j : Fin d)
    (eq : T.W j = r*((w+9)*n)) (large : 2 ≤ T.W j) :
    T.lo u j < T.hi (forward u i) j ∧
    T.hi (forward u i) j + 2*(n:ℤ) ≤ T.lo u j + ↑(tallCount r w)*(n:ℤ) := by
  have k : (tallCount r w:ℤ)*n = 2*(T.W j:ℤ)+2*(n:ℤ) := by
    rw [eq,tallCount]; push_cast; ring
  rw [Tiling.hi,Tiling.shifted,k]
  split <;> omega


lemma along (ab : a ≠ b) (hn : 2 ≤ n) (hr : 0 < r) (w : ℕ)
    (mp : 1 ≤ m) (mn : 2*m ≤ n) (step : Step d q e m n)
    (le : q.val + Fintype.card Paint * e.val ≤ p.val) (u : Vertex d) :
    Search w (tallCount r w) ∅ ∅
      ((law d p).real {ω | ¬ (pattern ab hn hr w).across ω u}) := by
  let S := pattern ab hn hr w
  let T := S.toTiling
  have eq : T.W a = r*((w+9)*n) := by change widths a b n w r a = _; simp [widths]
  obtain ⟨lt,k⟩ := hall_length T u a a eq S.wide
  apply tube_search ab.symm mp mn step le _ (hall_fin T u a) _ _ lt (T.lo u) k
  rintro z ⟨l,t,f⟩
  apply T.hall_iff.mpr
  constructor
  · intro j
    by_cases ja : j = a
    · subst j; exact l
    exact (f j ja).1
  intro j
  by_cases ja : j = a
  · subst j; exact t
  have y := (f j ja).2
  change z j ≤ T.lo (forward u a) j + (T.W j : ℤ) - 1
  rw [Tiling.shifted,if_neg ja,add_zero]
  have eqj : T.W j = widths a b n w r j := rfl
  rw [eqj,widths]
  by_cases jb : j = b
  · rw [if_pos (.inr jb)]
    rw [if_pos jb] at y
    have := Nat.le_mul_of_pos_left ((w+9)*n) hr
    omega
  rw [if_neg (not_or.mpr ⟨ja,jb⟩)]
  rw [if_neg jb] at y
  omega

end VolumePath

namespace VolumePath
open OMA.S_mo_189431 MeasureTheory Finset Filter

variable {d m n w r : ℕ} {a b : Fin d} {q e p : Param}

lemma upright (ab : a ≠ b) (hn : 2 ≤ n) (hr : 0 < r) (w : ℕ)
    (mp : 1 ≤ m) (mn : 2*m ≤ n) (step : Step d q e m n)
    (le : q.val + Fintype.card Paint * e.val ≤ p.val) (u : Vertex d) (i : Fin d) (s : Fin r) :
    Search w (tallCount r w) ∅ ∅
      ((law d p).real {ω | ¬ (pattern ab hn hr w).vert ω u i s}) := by
  let S := pattern ab hn hr w
  let T := S.toTiling
  let v := forward u i
  let B : ℤ := ((w+9)*n : ℕ)
  let x := T.lo v a + (s.val:ℤ)*B
  let O := fun j => if j = a then x else T.lo u j
  have wa : T.W a = r*((w+9)*n) := by change widths a b n w r a = _; simp [widths]
  have wb : T.W b = r*((w+9)*n) := by change widths a b n w r b = _; simp [widths]
  have eq : (T.W a:ℤ) = (r:ℤ)*B := by rw [wa,Nat.cast_mul]
  have fin : (S.north u i s).Finite := (hall_fin T u i).subset (fun _ h => h.1)
  obtain ⟨lt,k⟩ := hall_length T u i b wb S.tall
  apply tube_search ab mp mn step le _ fin _ _ lt O k
  rintro z ⟨l,t,f⟩
  have range : x ≤ z a ∧ z a < x+B := by simpa [O,B] using f a ab
  have small : T.lo v a ≤ z a ∧ z a ≤ T.hi v a := by
    have non : 0 ≤ B := by unfold B; positivity
    have upper := mul_le_mul_of_nonneg_right (show (s.val:ℤ)+1 ≤ r by omega) non
    rw [add_mul,one_mul] at upper
    have lower := mul_nonneg (Int.natCast_nonneg s.val) non
    rw [Tiling.hi,eq]
    unfold x at range
    omega
  refine ⟨T.hall_iff.mpr ⟨?_,?_⟩,small.1,small.2,?_⟩
  · intro j
    by_cases jb : j = b
    · subst j; exact l
    by_cases ja : j = a
    · subst j
      apply le_trans _ small.1
      unfold v
      rw [Tiling.shifted]
      split <;> omega
    simpa only [O,if_neg ja] using (f j jb).1
  · intro j
    by_cases jb : j = b
    · subst j; exact t
    by_cases ja : j = a
    · subst j; exact small.2
    have y := (f j jb).2
    simp only [O,if_neg ja] at y
    change z j ≤ T.lo (forward u i) j + (T.W j:ℤ) - 1
    have width : T.W j = 9*n := by
      change widths a b n w r j = _
      simp [widths,ja,jb]
    rw [Tiling.shifted,width]
    split <;> omega
  change z a ∈ Set.Ico (v a * (↑r*B) + (s.val:ℤ)*B) (v a * (↑r*B) + (s.val:ℤ)*B + B)
  unfold x Tiling.lo at range
  rw [eq] at range
  exact range

theorem constructed (ab : a ≠ b) (mp : 1 ≤ m) (mn : 2*m ≤ n)
    (step : Step d q e m n) (le : q.val + Fintype.card Paint * e.val ≤ p.val) :
    AdaptiveSlab d p := by
  have hn : 2 ≤ n := by omega
  refine ⟨9*n,?_⟩
  intro r hr
  refine ⟨20*r+2,?_⟩
  filter_upwards [eventually_ge_atTop 1] with w hw
  exact ⟨pattern ab hn hr w,
    fun u => ⟨_,tall_le hw r,along ab hn hr w mp mn step le u⟩,
    fun u i s => ⟨_,tall_le hw r,upright ab hn hr w mp mn step le u i s⟩⟩

theorem volume_order (hd : 2 ≤ d) (p : Param) (super : Supercritical d p) : Goal d p := by
  obtain ⟨q,hq,h⟩ := super
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  obtain ⟨t,l,r⟩ := exists_between hq
  let u : Param := ⟨t,q.property.1.trans l.le,r.le.trans p.property.2⟩
  obtain ⟨e,he,_,bound⟩ := choose_rate q (Fintype.card Paint) (p := u) l
  obtain ⟨m,n,mp,mn,k⟩ := slab_step a q e (hq.trans_le p.property.2) h he
  exact reduce_adaptive hd u p r (constructed ab mp mn k bound)

end VolumePath

theorem OMA.solution : type_of% @OMA.S_mo_189431.main := by
  intro d hd p h
  exact VolumePath.volume_order (by omega) p h
