/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @billylubanski (upstream commit 066ab2bec43c4c984641a470ddcae7b9c5240a8e).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a328079.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a328079

open OMA.S_oeis_a328079 Relation
open scoped PowerSeries
namespace Gasket
abbrev Cell (n : Nat) := Fin (side n) × Fin (side n)
abbrev Drawing := (Nat → Nat → Prop) × (Nat → Nat → Prop)
def drawing (m k : Nat) : Drawing :=
  (fun x y => x ≠ 0 ∧ (passes (2^m) k).vertical x y = true,
   fun x y => y ≠ 0 ∧ (passes (2^m) k).horizontal x y = true)
abbrev board (n : Nat) := drawing ((n+1)/2) n
def evenP (p : Nat → Prop) (j : Nat) : Prop := (@Finset.filter _ p (Classical.decPred _) (Finset.range (j+1))).card % 2 = 0
lemma pen (w : Nat → Bool) (j : Nat) : penDown w j = true ↔ evenP (fun t => t ≠ 0 ∧ w t = true) j := by
  unfold evenP
  have h : (Finset.Icc 1 j).filter (fun t => w t = true) = @Finset.filter _ (fun t => t ≠ 0 ∧ w t = true) (Classical.decPred _) (Finset.range (j+1)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hw : w t = true <;> simp [hw] ; omega
  simp [penDown, h]
lemma drawing_zero (m x y : Nat) (hx : x < 2^m) (hy : y < 2^m) : ¬(drawing m 0).1 x y ∧ ¬(drawing m 0).2 x y := by
  simp [drawing,passes,boundary,hx,hy,show x ≠ 2^m by omega,show y ≠ 2^m by omega]
lemma drawing_step (m k x y : Nat) (hx : x < 2^m) (hy : y < 2^m) (hk : k/2+1 ≤ m) :
    let d := drawing m k
    let e := drawing m (k+1)
    let u := 2^(m-(k/2+1))
    (if k%2=0 then
      (e.2 x y ↔ d.2 x y) ∧ (e.1 x y ↔ d.1 x y ∨ x%(2*u)=u ∧ evenP (d.2 x) y)
    else
      (e.1 x y ↔ d.1 x y) ∧ (e.2 x y ↔ d.2 x y ∨ y%(2*u)=u ∧ evenP (fun i => d.1 i y) x)) := by
  let u : Nat := 2^(m-(k/2+1))
  have hu : 0 ≠ (2:Nat)^(m-(k/2+1)) := ne_of_lt (by positivity)
  have he : (2:Nat)^m / 2^(k/2+1) = u := by
    rw [show (2:Nat)^m=2^(m-(k/2+1))*2^(k/2+1) by rw [←pow_add]; congr 1; omega, Nat.mul_div_cancel _ (by positivity)]
  dsimp only
  by_cases h : k%2=0
  · simp only [h,if_true,drawing,passes,weave,he,decide_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hx,hy,true_and,and_true,pen]
    by_cases h0 : x=0
    · simp [h0,u,hu]
    · simp [h0,Nat.pos_of_ne_zero h0,u]
  · simp only [h,if_false,drawing,passes,weave,he,decide_false,Bool.false_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hx,hy,true_and,and_true,pen]
    by_cases h0 : y=0
    · simp [h0,u,hu]
    · simp [h0,Nat.pos_of_ne_zero h0,u]
lemma openSq (m k : Nat) (hk : (k+1)/2 ≤ m) (x y : Nat) (hx : x+1<2^m) (hy : y+1<2^m) :
    ¬(drawing m k).1 (x+1) (y+1) → ¬(drawing m k).2 (x+1) (y+1) → ¬(drawing m k).1 (x+1) y ∧ ¬(drawing m k).2 x (y+1) := by
  induction k with
  | zero => exact fun _ _ => ⟨(drawing_zero _ _ _ hx (by omega)).1,(drawing_zero _ _ _ (by omega) hy).2⟩
  | succ k ih =>
    classical
    have hxy := drawing_step m k (x+1) (y+1) hx hy (by omega)
    have hx' := drawing_step m k (x+1) y hx (by omega) (by omega)
    have hy' := drawing_step m k x (y+1) (by omega) hy (by omega)
    by_cases h : k%2=0
    · simp only [h, if_true] at hxy hx' hy'
      simp only [hxy.1,hxy.2,hx'.2,hy'.1,not_or]
      rintro ⟨hv,hw⟩ hh
      obtain ⟨hv',hh'⟩ := ih (by omega) hv hh
      refine ⟨⟨hv',fun ⟨hm,hp⟩ => hw ⟨hm,?_⟩⟩,hh'⟩
      unfold evenP at hp ⊢
      rwa [Finset.range_add_one, Finset.filter_insert, if_neg hh]
    · simp only [h, if_false] at hxy hx' hy'
      simp only [hxy.1,hxy.2,hx'.1,hy'.2,not_or]
      rintro hv ⟨hh,hw⟩
      obtain ⟨hv',hh'⟩ := ih (by omega) hv hh
      refine ⟨hv',hh',fun ⟨hm,hp⟩ => hw ⟨hm,?_⟩⟩
      unfold evenP at hp ⊢
      rwa [Finset.range_add_one, Finset.filter_insert, if_neg hv]

variable {n : Nat}
abbrev CornerP (d : Drawing) (x y : Nat) := (x=0 ∨ d.1 x y) ∧ (y=0 ∨ d.2 x y)
def Corner (a : Cell n) := CornerP (board n) a.1 a.2
def Down (a b : Cell n) :=
    (b.1.val+1=a.1.val ∧ b.2=a.2 ∧ ¬(board n).1 a.1.val b.2.val) ∨
    (b.2.val+1=a.2.val ∧ b.1=a.1 ∧ ¬(board n).2 b.1.val a.2.val)
lemma down_dec {a b : Cell n} (h : Down a b) : b.1.val+b.2.val < a.1.val+a.2.val := by
  rcases h with ⟨h,eq,_⟩|⟨h,eq,_⟩ <;> rw [eq] <;> omega
lemma adj (a b : Cell n) : (cells n).Adj a b ↔ a ≠ b ∧ (Down b a ∨ Down a b) := by
  have A (p q : Nat) (S : Prop) (z : Bool) : (p=q+1 ∧ S ∧ z=false) ↔ (q+1=p ∧ S ∧ ¬(p≠0 ∧ z=true)) := by
    cases z <;> by_cases h : S <;> simp [h] <;> omega
  have eg : passes (2 ^ ((n+1)/2)) n = grid n := rfl
  dsimp only [cells,SimpleGraph.fromRel,Down,board,drawing]
  simp only [eg,A]
  constructor <;> rintro ⟨hne,h⟩ <;> refine ⟨hne,?_⟩ <;>
    rcases h with (⟨h,e,w⟩|⟨h,e,w⟩)|(⟨h,e,w⟩|⟨h,e,w⟩)
  · exact .inl (.inl ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inl (.inr ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inr (.inl ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inr (.inr ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inl (.inl ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inl (.inr ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inr (.inl ⟨h,e.symm,by rwa [←e]⟩)
  · exact .inr (.inr ⟨h,e.symm,by rwa [←e]⟩)
lemma down_adj {a b : Cell n} (h : Down a b) : (cells n).Adj a b := by
  refine (adj a b).mpr ⟨fun e => ?_, Or.inr h⟩
  subst b; exact (Nat.lt_irrefl _) (down_dec h)
lemma down_normal (a : Cell n) : Corner a ↔ ∀ b, ¬Down a b := by
  constructor
  · intro ⟨u,v⟩ b
    rintro (⟨h,e,h'⟩|⟨h,e,h'⟩)
    · rw [e] at h'; rcases u with u|u <;> first | omega | contradiction
    · rw [e] at h'; rcases v with v|v <;> first | omega | contradiction
  · intro h
    constructor
    · by_contra! hc
      let j : Fin (side n) := ⟨a.1.val-1, by have := a.1.isLt; omega⟩
      exact h (j,a.2) (.inl ⟨by dsimp [j]; omega,rfl,hc.2⟩)
    · by_contra! hc
      let j : Fin (side n) := ⟨a.2.val-1, by have := a.2.isLt; omega⟩
      exact h (a.1,j) (.inr ⟨by dsimp [j]; omega,rfl,hc.2⟩)
lemma diamond (a b c : Cell n) (hb : Down a b) (hc : Down a c) : ∃ e, ReflGen Down b e ∧ ReflTransGen Down c e := by
  have mixed (b c : Cell n) (bx : b.1.val+1=a.1.val) (byy : b.2=a.2) (bw : ¬(board n).1 a.1.val b.2.val)
      (cy : c.2.val+1=a.2.val) (cx : c.1=a.1) (cw : ¬(board n).2 c.1.val a.2.val) : Down b (b.1,c.2) ∧ Down c (b.1,c.2) := by
    rw [byy] at bw; rw [cx] at cw
    have h := openSq ((n+1)/2) n (le_refl _) b.1.val c.2.val
    rw [bx,cy] at h
    have g := h a.1.isLt a.2.isLt bw cw
    exact ⟨.inr ⟨cy.trans (congrArg Fin.val byy.symm),rfl,by simpa [byy] using g.2⟩,.inl ⟨bx.trans (congrArg Fin.val cx.symm),rfl,by simpa [cx] using g.1⟩⟩
  rcases hb with ⟨hx,hy,hw⟩|⟨hy,hx,hw⟩ <;> rcases hc with ⟨hx',hy',hw'⟩|⟨hy',hx',hw'⟩
  · have e : b = c := Prod.ext (Fin.ext (by omega)) (hy.trans hy'.symm)
    subst c; exact ⟨b,.refl,.refl⟩
  · have g := mixed b c hx hy hw hy' hx' hw'
    exact ⟨_,.single g.1,.single g.2⟩
  · have g := mixed c b hx' hy' hw' hy hx hw
    exact ⟨_,.single g.2,.single g.1⟩
  · have e : b = c := Prod.ext (hx.trans hx'.symm) (Fin.ext (by omega))
    subst c; exact ⟨b,.refl,.refl⟩
lemma corner_exists (a : Cell n) : ∃ b, Corner b ∧ (cells n).Reachable a b := by
  by_cases ha : Corner a
  · exact ⟨a,ha,.rfl⟩
  rw [down_normal] at ha
  push Not at ha
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc,hr⟩ := corner_exists b
  exact ⟨c,hc,(down_adj hb).reachable.trans hr⟩
termination_by a.1.val+a.2.val
decreasing_by exact down_dec hb
lemma joins (a b : Cell n) (hr : ReflTransGen (cells n).Adj a b) : Join (ReflTransGen Down) a b := by
  have he := equivalence_join_reflTransGen (@diamond n)
  induction hr with
  | refl => exact he.refl _
  | tail _ h ih =>
    apply he.trans ih
    rcases ((adj _ _).mp h).2 with h|h
    · exact ⟨_,.refl,.single h⟩
    · exact ⟨_,.single h,.refl⟩
lemma corner_count (n : Nat) : a n = Nat.card {c : Cell n // Corner c} := by
  apply Nat.card_congr
  symm
  apply Equiv.ofBijective (fun (c : {c : Cell n // Corner c}) => (cells n).connectedComponentMk c.val)
  constructor
  · intro a b e
    have hr := SimpleGraph.ConnectedComponent.exact e
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    obtain ⟨t,at',bt⟩ := joins _ _ hr
    have norm {u v : Cell n} (hu : Corner u) (hv : ReflTransGen Down u v) : u=v := by
      rcases hv.cases_head with h|⟨w,hw,_⟩
      · exact h
      · exact False.elim (down_normal u |>.mp hu w hw)
    exact Subtype.ext ((norm a.property at').trans (norm b.property bt).symm)
  · intro c
    induction c using Quot.inductionOn with
    | _ a =>
      obtain ⟨b,hb,hr⟩ := corner_exists a
      exact ⟨⟨b,hb⟩, SimpleGraph.ConnectedComponent.sound hr.symm⟩

abbrev wd (k : Nat) := 2^(k/2)
abbrev ht (k : Nat) := 2^((k+1)/2)
abbrev ux (m k : Nat) := 2^(m-k/2)
abbrev uy (m k : Nat) := 2^(m-(k+1)/2)
def rot (k : Nat) (d : Drawing) : Drawing := if k%2=0 then d else (fun x y => d.2 y x,fun x y => d.1 y x)
lemma rot_step (m k x y : Nat) (hk : k/2+1 ≤ m) (hx : x<2^m) (hy : y<2^m) :
    let d := rot k (drawing m k)
    let e := rot (k+1) (drawing m (k+1))
    let u := 2^(m-(k/2+1))
    (e.1 y x ↔ d.2 x y) ∧ (e.2 y x ↔ d.1 x y ∨ x%(2*u)=u ∧ evenP (d.2 x) y) := by
  dsimp only
  by_cases h : k%2=0
  · simpa only [rot,h,show ¬(k+1)%2=0 by omega,if_true,if_false] using drawing_step m k x y hx hy hk
  · simpa only [rot,h,show (k+1)%2=0 by omega,if_true,if_false] using drawing_step m k y x hy hx hk
lemma penCount (p : Nat → Prop) (a b : Nat → Bool) (v Y : Nat) (_hv : 0<v)
    (hp : ∀ j≤Y, p j ↔ j≠0 ∧ v∣j ∧ a (j/v)) (hz : b 0=true) (hs : ∀ j, b (j+1)=xor (b j) (a (j+1))) : evenP p Y ↔ b (Y/v) := by
  classical
  induction Y with
  | zero =>
    have h : ¬p 0 := by simpa using hp 0 (by omega)
    simp [evenP, Finset.filter_singleton, h,hz]
  | succ Y ih =>
    have h := ih fun j hj => hp j (by omega)
    have hy := hp (Y+1) (by omega)
    unfold evenP at h ⊢
    rw [Finset.range_add_one (n := Y+1),Finset.filter_insert]
    by_cases hd : v ∣ Y+1
    · rw [Nat.succ_div_of_dvd hd,hs]; rw [Nat.succ_div_of_dvd hd] at hy
      cases e : a (Y/v+1) <;> simp [hd,e] at hy
      · simpa [hy] using h
      · rw [if_pos hy, Finset.card_insert_of_notMem (by simp)]
        cases h' : b (Y/v) <;> simp [h'] at h ⊢ <;> omega
    · have hny : ¬p (Y+1) := fun g => hd (hy.mp g).2.1
      simpa [hny,Nat.succ_div_of_not_dvd hd] using h
abbrev Wall (F : Nat → Nat → Nat → Bool) (k u v x y : Nat) := x≠0 ∧ u∣x ∧ F k (x/u) (y/v)
abbrev FloorW (F : Nat → Nat → Nat → Bool) (k u v x y : Nat) := y≠0 ∧ v∣y ∧ F k (x/u) (y/v)
lemma normWalls (V H B : Nat → Nat → Nat → Bool)
    (sv : ∀ k x y d, d<2 → V (k+1) y (2*x+d)=H k x y)
    (sh : ∀ k x y, H (k+1) y (2*x)=V k x y ∧ H (k+1) y (2*x+1)=B k x y)
    (sb : ∀ k x y, B k x (y+1)=xor (B k x y) (H k x (y+1))) (hb : ∀ k x, x<wd k → B k x 0=true)
    (m k : Nat) (hk : (k+1)/2 ≤ m) (x y : Nat) (hx : x<2^m) (hy : y<2^m) :
    let d := rot k (drawing m k)
    (d.1 x y ↔ Wall V k (ux m k) (uy m k) x y) ∧ (d.2 x y ↔ FloorW H k (ux m k) (uy m k) x y) := by
  induction k generalizing x y with
  | zero =>
    have A (t : Nat) (h : t<2^m) (h' : t≠0) : ¬2^m∣t := fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h') hd; omega
    have hz := drawing_zero m x y hx hy
    change ((drawing m 0).1 x y ↔ x≠0 ∧ 2^m∣x ∧ V 0 (x/2^m) (y/2^m)) ∧ ((drawing m 0).2 x y ↔ y≠0 ∧ 2^m∣y ∧ H 0 (x/2^m) (y/2^m))
    exact ⟨⟨fun h => (hz.1 h).elim,fun h => (A x hx h.1 h.2.1).elim⟩,⟨fun h => (hz.2 h).elim,fun h => (A y hy h.1 h.2.1).elim⟩⟩
  | succ k ih =>
    let u := 2^(m-(k/2+1))
    have hu : 0<u := by dsimp [u]; positivity
    have u0 : ux m k=u*2 := by rw [ux,show m-k/2=m-(k/2+1)+1 by omega,pow_succ]
    have v0 : uy m (k+1)=u := by simp only [uy,u,show (k+1+1)/2=k/2+1 by omega]
    have hwidth : ux m k*wd k=2^m := by rw [ux,wd,←pow_add,show m-k/2+k/2=m by omega]
    have hcut := rot_step m k y x (by omega) hy hx
    dsimp only at hcut ⊢
    have hold := ih (by omega) y x hy hx
    let p := y/(ux m k)
    let q := x/(uy m k)
    have hp : p<wd k := (Nat.div_lt_iff_lt_mul (by dsimp [ux]; positivity)).mpr (by simpa [Nat.mul_comm] using hy.trans_le hwidth.ge)
    have hpc := penCount ((rot k (drawing m k)).2 y) (H k p) (B k p) (uy m k) x (by dsimp [uy]; positivity) (fun j hj => (ih (by omega) y j hy (by omega)).2) (hb k p hp) (sb k p)
    have hdiv : (y/u)/2=p := by simp only [p,u0,Nat.div_div_eq_div_mul]
    have vnew := sv k p q (y/u%2) (by omega)
    rw [show 2*p+y/u%2=y/u by omega] at vnew
    constructor
    · rw [hcut.1,hold.2]; simp only [Wall,FloorW,v0]
      change (x≠0 ∧ uy m k∣x ∧ H k p q) ↔ (x≠0 ∧ uy m k∣x ∧ V (k+1) q (y/u)); rw [vnew]
    · rw [hcut.2,hold.1,hpc]; simp only [FloorW,Wall,v0]
      change (y≠0 ∧ ux m k∣y ∧ V k p q) ∨ y%(2*u)=u ∧ B k p q ↔ y≠0 ∧ u∣y ∧ H (k+1) q (y/u)
      by_cases hdy : u∣y
      · obtain ⟨t,rfl⟩ := hdy
        rw [Nat.mul_div_cancel_left t hu] at hdiv ⊢
        have hm : u*t%(2*u)=u*(t%2) := by rw [Nat.mul_comm 2, Nat.mul_mod_mul_left]
        have he : ux m k∣u*t ↔ 2∣t := by rw [u0,Nat.mul_dvd_mul_iff_left hu]
        have hh := sh k p q
        rw [hm,he]
        rcases (show t=2*p ∨ t=2*p+1 by omega) with e|e
        · rw [e,hh.1]; simp [hu.ne', Ne.symm hu.ne']
        · rw [e,hh.2]; simp [hu.ne',Nat.add_mod]
      · have hn : ¬ux m k∣y := fun g => hdy (dvd_of_mul_right_dvd (u0 ▸ g) : u ∣ y)
        have hm : y%(2*u)≠u := by
          intro h; have h' := Nat.mod_mod_of_dvd y (dvd_mul_left u 2)
          rw [h,Nat.mod_self] at h'; exact hdy (Nat.dvd_of_mod_eq_zero h'.symm)
        simp [hn,hm,hdy]

abbrev P := Bool × Bool
def child (d : Bool) (t p : P) : P := (xor t.2 p.2, if d then t.2 else xor t.1 p.1)
def ab : Nat → Int → Int → P
  | 0, x, y => (decide (x=0 ∧ y=0), decide (x=0 ∧ y=0))
  | k+1, x, y => child (decide (y%2≠0)) (ab k (y/2) x) (ab k (y/2) (x-1))
def par (a b c d : Bool) := xor (xor a b) (xor c d)
def mask (f : Int → Int → Bool) (x y j : Int) := par (f x y) (f (x-1) y) (f x (y-j)) (f (x-1) (y-j))
abbrev V (k : Nat) (x y : Int) := mask (fun u v => (ab k u v).1) x y 2
abbrev H (k : Nat) (x y : Int) := mask (fun u v => (ab k u v).2) x y 2
abbrev penM (k : Nat) (x y : Int) := mask (fun u v => (ab k u v).2) x y 1
lemma ab_neg (k : Nat) (x y : Int) (h : x<0 ∨ y<0) : ab k x y = (false,false) := by
  induction k generalizing x y with
  | zero => simp [ab, show ¬(x=0 ∧ y=0) by omega]
  | succ k ih => simp only [ab, ih _ _ (show y/2<0 ∨ x<0 by omega), ih _ _ (show y/2<0 ∨ x-1<0 by omega), child]; simp
lemma ab_even (k : Nat) (x y : Int) : ab (k+1) x (2*y) = child false (ab k y x) (ab k y (x-1)) := by simp [ab]
lemma ab_odd (k : Nat) (x y : Int) : ab (k+1) x (2*y+1) = child true (ab k y x) (ab k y (x-1)) := by simp [ab, Int.add_ediv_of_dvd_left]
lemma vstep (k : Nat) (x y : Int) : V (k+1) y (2*x) = H k x y ∧ V (k+1) y (2*x+1) = H k x y := by
  simp only [V,H,mask, show 2*x-2=2*(x-1) by ring, show 2*x+1-2=2*(x-1)+1 by ring, ab_even,ab_odd,child,par,show y-1-1=y-2 by ring]
  generalize (ab k x y).2 = a; generalize (ab k (x-1) y).2 = b; generalize (ab k x (y-1)).2 = c; generalize (ab k (x-1) (y-1)).2 = d; generalize (ab k x (y-2)).2 = e; generalize (ab k (x-1) (y-2)).2 = f; decide +revert
lemma hstep (k : Nat) (x y : Int) : H (k+1) y (2*x) = V k x y ∧ H (k+1) y (2*x+1) = penM k x y := by
  simp only [V,H,penM,mask, show 2*x-2=2*(x-1) by ring, show 2*x+1-2=2*(x-1)+1 by ring, ab_even,ab_odd,child,par,show y-1-1=y-2 by ring,Bool.false_eq_true,if_false,if_true]
  generalize ab k x y = a; generalize ab k (x-1) y = b; generalize ab k x (y-1) = c; generalize ab k (x-1) (y-1) = d; generalize ab k x (y-2) = e; generalize ab k (x-1) (y-2) = f; decide +revert
lemma pen_succ (k : Nat) (x y : Int) : penM k x (y+1) = xor (penM k x y) (H k x (y+1)) := by
  simp only [penM,H,mask,par,show y+1-2=y-1 by ring,add_sub_cancel_right]
  generalize (ab k x y).2 = a; generalize (ab k (x-1) y).2 = b; generalize (ab k x (y-1)).2 = c; generalize (ab k (x-1) (y-1)).2 = d; generalize (ab k x (y+1)).2 = e; generalize (ab k (x-1) (y+1)).2 = f; decide +revert
lemma pen_zero (k : Nat) (x : Int) : penM k x 0 = H k x 0 := by simp [penM,H,mask,ab_neg]
lemma boundaryM (k : Nat) : (∀ y : Nat, y < ht k → V k 0 y = true) ∧ (∀ x : Nat, x < wd k → H k x 0 = true) := by
  induction k with
  | zero => norm_num [wd,ht]; simp [V,H,mask,ab,par]
  | succ k ih =>
    constructor
    · intro y hy
      change y<2^((k+1+1)/2) at hy
      have e : (k+1+1)/2=k/2+1 := by omega
      rw [e,pow_succ] at hy
      have h : y/2 < 2^(k/2) := by omega
      have g := vstep k (y/2 : Nat) 0
      have h0 := ih.2 _ h
      rcases (show (y:Int)=2*↑(y/2:Nat) ∨ (y:Int)=2*↑(y/2:Nat)+1 by omega) with e|e
      · exact e ▸ (g.1.trans h0)
      · exact e ▸ (g.2.trans h0)
    · intro x hx; simpa using (hstep k 0 x).1.trans (ih.1 _ hx)

abbrev field (s u : Nat) : Nat := s >>> (6*u) &&& 63
def pairBits (s i : Nat) := ((s >>> i) &&& 1) + 2 * ((s >>> (i+2)) &&& 1)
def step (s d : Nat) :=
  let v := field s 0
  let h := field s 1
  let a := v ^^^ (v >>> 2)
  let b := h ^^^ (h >>> 2)
  if d = 0 then
    pairBits b 0 + 20 * pairBits b 1 + 64 * (pairBits a 0 + 4 * pairBits h 1 + 16 * pairBits a 1)
  else
    5 * pairBits b 0 + 16 * pairBits b 1 + 64 * (pairBits h 0 + 4 * pairBits a 0 + 16 * pairBits h 1)
def edgeBit (m : Nat) := (m ^^^ (m >>> 1) ^^^ (m >>> 4) ^^^ (m >>> 5)) &&& 1
def pack (a b c d e f : P) :=
  let m := fun (g : P → Bool) => (g a).toNat+2*(g b).toNat+4*(g c).toNat+8*(g d).toNat+16*(g e).toNat+32*(g f).toNat
  m Prod.fst + 64*m Prod.snd
def window (k : Nat) (x y : Int) := pack (ab k x y) (ab k (x-1) y) (ab k x (y-1)) (ab k (x-1) (y-1)) (ab k x (y-2)) (ab k (x-1) (y-2))
set_option maxHeartbeats 2000000 in
lemma packEven (a b c d e f : P) : pack (child false a c) (child false c e) (child true b d) (child true d f) (child false b d) (child false d f) = step (pack a b c d e f) 0 := by decide +revert +kernel
set_option maxHeartbeats 2000000 in
lemma packOdd (a b c d e f : P) : pack (child true a c) (child true c e) (child false a c) (child false c e) (child true b d) (child true d f) = step (pack a b c d e f) 1 := by decide +revert +kernel
lemma windowStep (k : Nat) (x y : Int) : window (k+1) y (2*x) = step (window k x y) 0 ∧ window (k+1) y (2*x+1) = step (window k x y) 1 := by
  simp only [window,show 2*x-1=2*(x-1)+1 by ring,show 2*x-2=2*(x-1) by ring,show 2*x+1-2=2*(x-1)+1 by ring,add_sub_cancel_right,ab_odd,ab_even,show y-1-1=y-2 by ring,packEven,packOdd,and_self]
lemma packEdge (a b c d e f : P) : edgeBit (pack a b c d e f) * edgeBit (pack a b c d e f >>> 6) = (if xor (xor a.1 b.1) (xor e.1 f.1) ∧ xor (xor a.2 b.2) (xor e.2 f.2) then 1 else 0) := by decide +revert +kernel

def states : Nat → List Nat
  | 0 => [65]
  | n+1 => let l := states n; (l ++ l.map (step · 0) ++ l.map (step · 1)).eraseDups
def count : Nat → Nat → Int
  | 0, s => (edgeBit s * edgeBit (s >>> 6) : Nat)
  | n+1, s => count n (step s 0) + count n (step s 1)
def recVal (a : Nat → Int) := 8*a 0-16*a 1+12*a 2-12*a 4+20*a 5-12*a 6-4*a 7+7*a 8-6*a 9+2*a 10+2*a 11-a 12
abbrev reachable := eval% states 12
abbrev table := eval% (reachable.map fun s => ((List.range 14).map (count · s)).toArray).toArray
def guess (s n : Nat) : Int := (table[reachable.idxOf s]!)[n]!
set_option maxRecDepth 10000 in
lemma closed : ∀ s ∈ reachable, step s 0 ∈ reachable ∧ step s 1 ∈ reachable := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma certificate : ∀ s ∈ reachable, guess s 0 = count 0 s ∧
    (∀ j : Fin 13, guess s (j+1) = guess (step s 0) j + guess (step s 1) j) ∧
    recVal (fun j => guess s (1+j)) = 0 := by decide +kernel
lemma guess_eq (j : Nat) (hj : j < 14) (s : Nat) (hs : s ∈ reachable) : guess s j = count j s := by
  induction j generalizing s with
  | zero => exact (certificate s hs).1
  | succ j ih =>
    have hj' : j < 13 := by omega
    exact ((certificate s hs).2.1 ⟨j,hj'⟩).trans (congrArg₂ (·+·) (ih (by omega) _ (closed s hs).1) (ih (by omega) _ (closed s hs).2))
lemma recurrence (n s : Nat) (hs : s ∈ reachable) : recVal (fun j => count (n+1+j) s) = 0 := by
  induction n generalizing s with
  | zero =>
    have h := (certificate s hs).2.2
    simp only [recVal] at h ⊢
    simpa (disch := decide) only [guess_eq _ _ _ hs] using h
  | succ n ih =>
    have h₁ := ih _ (closed s hs).1
    have h₂ := ih _ (closed s hs).2
    have f (i : Nat) : count (n.succ+1+i) s = count (n+1+i) (step s 0) + count (n+1+i) (step s 1) := by rw [show n.succ+1+i=(n+1+i)+1 by omega]; rfl
    simp only [recVal, f] at *; linear_combination h₁ + h₂

open Finset Classical
lemma sumStride (u w : Nat) (hu : 0<u) (f : Nat → Int) :
    ∑ x ∈ range (w*u), (if u∣x then f (x/u) else 0) = ∑ j ∈ range w, f j := by
  rw [←sum_filter]
  have he : (range (w*u)).filter (u∣·) = (range w).image (·*u) := by
    ext x; simp only [mem_filter,mem_range,mem_image]; constructor
    · rintro ⟨h,h'⟩; exact ⟨x/u,(Nat.div_lt_iff_lt_mul hu).mpr h, Nat.div_mul_cancel h'⟩
    · rintro ⟨j,h,rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_right h hu,dvd_mul_left _ _⟩
  rw [he, sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right hu h)]; simp [hu]
lemma sumPair (N : Nat) (f : Nat → Nat → Int) : (∑ i : Fin N, ∑ j : Fin N, f i j) = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  simp_rw [Fin.sum_univ_eq_sum_range (f _) N]; exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range N, f i j) N
lemma cornerSum (n : Nat) : (a n : Int) = ∑ x ∈ range (side n), ∑ y ∈ range (side n), (if CornerP (rot n (board n)) x y then (1:Int) else 0) := by
  classical
  have hc : a n = Nat.card {c : Cell n // CornerP (board n) c.1 c.2} := corner_count n
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_subtype,←sum_boole]
  rw [Fintype.sum_prod_type,sumPair _ (fun x y => if CornerP (board n) x y then 1 else 0)]
  by_cases hn : n%2=0
  · simp only [rot,hn,if_true]
  · rw [Finset.sum_comm (s := range _) (t := range _)]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    simp only [rot,if_neg hn,CornerP]; split_ifs <;> tauto
lemma sumShrink (d : Drawing) (N w h u v : Nat) (hu : 0<u) (hv : 0<v) (hw : w*u=N) (hh : h*v=N) (V H : Nat → Nat → Bool)
    (bv : ∀ j<h, V 0 j=true) (bh : ∀ i<w, H i 0=true)
    (walls : ∀ x<N, ∀ y<N, (d.1 x y ↔ x≠0 ∧ u∣x ∧ V (x/u) (y/v)) ∧ (d.2 x y ↔ y≠0 ∧ v∣y ∧ H (x/u) (y/v))) :
    ∑ x ∈ range N, ∑ y ∈ range N, (if CornerP d x y then (1:Int) else 0) =
    ∑ i ∈ range w, ∑ j ∈ range h, (if V i j ∧ H i j then (1:Int) else 0) := by
  classical
  calc
    _ = ∑ x ∈ range N, (if u∣x then ∑ y ∈ range N, (if v∣y then (if V (x/u) (y/v) ∧ H (x/u) (y/v) then (1:Int) else 0) else 0) else 0) := by
      apply sum_congr rfl; intro x hx
      conv_rhs => rw [show (0:Int) = ∑ _y ∈ range N, (0:Int) by simp]
      rw [←sum_ite_irrel]; apply sum_congr rfl; intro y hy
      have ⟨hv',hh'⟩ := walls x (mem_range.mp hx) y (mem_range.mp hy)
      have bz := bv (y/v) ((Nat.div_lt_iff_lt_mul hv).mpr (hh ▸ mem_range.mp hy))
      have az := bh (x/u) ((Nat.div_lt_iff_lt_mul hu).mpr (hw ▸ mem_range.mp hx))
      by_cases X : x=0 <;> by_cases Y : y=0 <;> simp_all [CornerP] <;> split_ifs <;> tauto
    _ = _ := by
      have inner (i : Nat) := sumStride v h hv (fun j => if V i j ∧ H i j then (1:Int) else 0)
      rw [hh] at inner; simp_rw [inner]
      exact hw ▸ sumStride u w hu (fun i => ∑ j ∈ range h, if V i j ∧ H i j then 1 else 0)
lemma sumDouble (w : Nat) (f : Nat → Int) : ∑ x ∈ range (2*w), f x = ∑ i ∈ range w, (f (2*i) + f (2*i+1)) := by
  induction w with
  | zero => simp
  | succ w ih => rw [Nat.mul_succ, show 2*w+2=2*w+1+1 by omega, sum_range_succ, sum_range_succ, ih,sum_range_succ]; ring
lemma sum_model (C : Nat → Nat → Int) (win : Nat → Nat → Nat → Nat) (step : Nat → Nat → Nat) (hz : win 0 0 0=65)
    (hs : ∀ n s, C (n+1) s = C n (step s 0) + C n (step s 1))
    (hw : ∀ k x y, win (k+1) y (2*x)=step (win k x y) 0 ∧ win (k+1) y (2*x+1)=step (win k x y) 1) (k m : Nat) :
    ∑ i ∈ range (wd k), ∑ j ∈ range (ht k), C m (win k i j) = C (m+k) 65 := by
  induction k generalizing m with
  | zero => simp [wd,ht,hz]
  | succ k ih =>
    have e : ht (k+1)=2*wd k := by simp [ht,wd,show (k+1+1)/2=k/2+1 by omega, pow_succ, Nat.mul_comm]
    rw [show wd (k+1)=ht k by rfl,e]
    simp_rw [sumDouble _ (fun j => C m (win (k+1) _ j)), (hw _ _ _).1, (hw _ _ _).2, ←hs]
    rw [sum_comm]; exact ih (m+1) |>.trans (by rw [show m+1+k=m+(k+1) by omega])
lemma glue (p : Prop) (d e : Decidable p) : @ite Int p d 1 0 = Int.ofNat (@ite Nat p e 1 0) := by
  cases d <;> cases e <;> first | rfl | contradiction
lemma actual (n : Nat) : (a n : Int) = count n 65 := by
  let v := fun (k x y : Nat) => V k x y
  let h := fun (k x y : Nat) => H k x y
  let b := fun (k x y : Nat) => penM k x y
  have sv (k x y d : Nat) (hd : d<2) : v (k+1) y (2*x+d)=h k x y := by
    interval_cases d
    · simpa [v,h] using (vstep k x y).1
    · simpa [v,h] using (vstep k x y).2
  have sh (k x y : Nat) : h (k+1) y (2*x)=v k x y ∧ h (k+1) y (2*x+1)=b k x y := by simpa [v,h,b] using hstep k x y
  have sb (k x y : Nat) : b k x (y+1)=xor (b k x y) (h k x (y+1)) := by simpa [b,h] using pen_succ k x y
  have hb (k x : Nat) (hx : x<wd k) : b k x 0=true := (pen_zero k x).trans ((boundaryM k).2 _ hx)
  let m := (n+1)/2
  have walls := normWalls v h b sv sh sb hb m n (le_refl m)
  have hx : wd n * ux m n = side n := by rw [wd,ux,side,←pow_add]; congr 1 ; dsimp [m] ; omega
  have hy : ht n * uy m n = side n := by rw [ht,uy,side,←pow_add]; congr 1 ; dsimp [m] ; omega
  rw [cornerSum, sumShrink _ _ (wd n) (ht n) (ux m n) (uy m n) (by dsimp [ux]; positivity) (by dsimp [uy]; positivity) hx hy (v n) (h n) (boundaryM n).1 (boundaryM n).2 (fun x hx y hy => walls x y hx hy)]
  let win := fun (k x y : Nat) => window k x y
  have hw (k x y : Nat) : win (k+1) y (2*x)=step (win k x y) 0 ∧ win (k+1) y (2*x+1)=step (win k x y) 1 := by simpa [win] using windowStep k x y
  have sm := sum_model count win step (by decide) (fun _ _ => rfl) hw n 0
  rw [Nat.zero_add] at sm
  rw [←sm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  simp only [win,window,count,packEdge,v,h,V,H,mask,par]
  apply glue

open PowerSeries
abbrev countEquation : Prop :=
    let x : ℤ⟦X⟧ := X
    ((1-x)*(x^2+1)*(2*x^2-1)*(4*x^7-4*x^6+4*x^4-2*x^3+2*x^2+x-1))*(PowerSeries.mk fun n => (a n : Int)) =
    1-3*x^2+x^3-2*x^4-5*x^5+8*x^6-x^7-4*x^8+8*x^9-4*x^10+4*x^12
lemma castC (r i : Nat) (f : ℤ⟦X⟧) : coeff i ((r : ℤ⟦X⟧) * f) = (r:Int) * coeff i f := by simpa only [nsmul_eq_mul] using map_nsmul (coeff (R := Int) i) r f
lemma numC (r i : Nat) [r.AtLeastTwo] (f : ℤ⟦X⟧) : coeff i ((OfNat.ofNat r : ℤ⟦X⟧) * f) = (OfNat.ofNat r : Int) * coeff i f := by exact castC r i f
set_option maxHeartbeats 2000000 in
lemma genfunc (c : Nat → Int) (ha : ∀ n, (a n : Int)=c n) (init : (List.range 13).map c = [1,2,3,5,9,15,27,48,91,169,325,618,1201]) (rec : ∀ n, recVal (fun j => c (n+1+j))=0) : countEquation := by
  let A := PowerSeries.mk fun n => (a n : Int)
  let x := (X : ℤ⟦X⟧)
  change _ * A = _
  have denom : ((1-x)*(x^2+1)*(2*x^2-1)*(4*x^7-4*x^6+4*x^4-2*x^3+2*x^2+x-1))*A = A+x*(-2*A+x*(-2*A+x*(6*A+x*(-7*A+x*(4*A+x*(12*A+x*(-20*A+x*(12*A+x*(0*A+x*(-12*A+x*(16*A+x*(-8*A)))))))))))) := by ring
  rw [denom]; apply PowerSeries.ext; intro n
  have cA (i : Nat) : coeff i A = c i := by simp [A,ha]
  change c 0 :: c 1 :: c 2 :: c 3 :: c 4 :: c 5 :: c 6 :: c 7 :: c 8 :: c 9 :: c 10 :: c 11 :: c 12 :: [] = _ at init
  simp only [List.cons.injEq, and_true] at init
  obtain ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12⟩ := init
  by_cases h : n≤12
  · interval_cases n <;> simp only [x,map_sub,map_add,neg_mul,map_neg,coeff_succ_X_mul,coeff_zero_X_mul,coeff_one,coeff_X_pow,numC 2,numC 3,numC 4,numC 5,numC 6,numC 7,numC 8,numC 12,numC 16,numC 20,cA,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,zero_mul,map_zero] <;> norm_num
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+13 := ⟨n-13, by omega⟩
    simp (disch := omega) only [x,map_sub,map_add,neg_mul,map_neg,coeff_succ_X_mul,coeff_one,coeff_X_pow,numC 2,numC 3,numC 4,numC 5,numC 6,numC 7,numC 8,numC 12,numC 16,numC 20,cA,zero_mul,map_zero,if_neg]
    have hr := rec m
    dsimp only [recVal] at hr
    linear_combination -hr
lemma gasketZero : (a 0 : Int) = 1 := (actual 0).trans (by decide)
lemma gasketShift : X * PowerSeries.mk delta = (1 - X) * (PowerSeries.mk fun n => (a n : Int)) - 1 := by
  rw [sub_mul,one_mul]; apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [coeff_zero_X_mul,gasketZero]
  | succ n => simp [delta,coeff_one]
end Gasket

open Gasket PowerSeries
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a328079.main := by
  have h := genfunc (fun n => count n 65) actual (by decide +kernel) (fun n => recurrence n 65 (by decide))
  apply X_mul_cancel
  rw [mul_left_comm,gasketShift]
  unfold countEquation at h
  dsimp only at h
  linear_combination h