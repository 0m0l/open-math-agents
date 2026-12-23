import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Exceptional anchors on a dominating pentagon

Separate the distance-two support case from the residual family with at least
three occupied anchors for every dominating pentagon. Once the regular vertices
have their canonical pentagon colors, each exceptional vertex has two choices.
Diagonal exceptional edges force individual signs. Consecutive exceptional
edges give directed implications. The extension to an induced vertex subset is
possible exactly when no directed path leads from a forced positive sign to a
forced negative sign. The five cyclic cuts also give a quantitative bound on
the number of unsatisfied constraints, including multiplicity from distinct
neighbors. The final repair inequality generalizes the
opposed-pair construction in upstream PR #20722 to phase assignments with
nonzero error after an adjacent-pair deletion.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H2_R1
open Finset SimpleGraph

open scoped Classical in
/-- Every nonempty independent pentagon-neighbor set is a singleton or the two
neighbors of a unique regular color. The singleton is labeled by its sole root. -/
theorem anchor_labels {V : Type*} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : Fin 5 → V) (cyc : ∀ i, G.Adj (v i) (v (i+1)))
    (dom : ∀ x, ∃ i, G.Adj x (v i)) :
    ∃ a : V → Fin 5, ∀ x j, G.Adj x (v j) ↔
      if ∃! i, G.Adj x (v i) then j=a x else j=a x+1 ∨ a x=j+1 := by
  classical
  let N (x : V) := univ.filter fun j => G.Adj x (v j)
  have tab : ∀ S : Finset (Fin 5), S.Nonempty → (∀ i∈S, i+1∉S) →
    ∃ a, ∀ j, j∈S ↔ if S.card=1 then j=a else j=a+1 ∨ a=j+1 := by decide +kernel
  have mem (x : V) (j : Fin 5) : j∈N x ↔ G.Adj x (v j) := by simp [N]
  have pick (x : V) : ∃ a : Fin 5, ∀ j, G.Adj x (v j) ↔
      if ∃! i, G.Adj x (v i) then j=a else j=a+1 ∨ a=j+1 := by
    obtain ⟨j,hj⟩ := dom x
    obtain ⟨a,ha⟩ := tab (N x) ⟨j,(mem x j).2 hj⟩ (fun i hi hk =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem x i).1 hi,(mem x (i+1)).1 hk,cyc i⟩))
    exact ⟨a,fun j => by simpa only [Finset.card_eq_one_iff_existsUnique,mem] using ha j⟩
  choose a ha using pick
  exact ⟨a,ha⟩

/-- Only three kinds of constraints occur: a forced sign at either endpoint,
or a positive sign propagated one step backwards around the pentagon. -/
private theorem phase_table :
    let atRoot (e : Bool) (a j : Fin 5) : Prop := if e then j=a else j=a+1 ∨ a=j+1
    let paint (e : Bool) (a : Fin 5) (s : Bool) := if e then a+(if s then 1 else -1) else a
    let force (e f : Bool) (a b : Fin 5) (s : Bool) : Prop :=
      e=true ∧ b=a+(if f=s then -2 else 2)
    let arrow (e f : Bool) (a b : Fin 5) : Prop := e=true ∧ f=true ∧ a=b+1
    ∀ (e f s t : Bool) (a b : Fin 5),
      (∀ j, ¬(atRoot e a j ∧ atRoot f b j)) →
      ((paint f b t=paint e a s+1 ∨ paint e a s=paint f b t+1) ↔
      (force e f a b true → s=true) ∧ (force e f a b false → s=false) ∧
      (force f e b a true → t=true) ∧ (force f e b a false → t=false) ∧
      (arrow e f a b → s=true → t=true) ∧ (arrow f e b a → t=true → s=true)) := by
  intro atRoot paint force arrow e f s t
  cases e <;> cases f <;> cases s <;> cases t <;> simp [atRoot,paint,force,arrow] <;> decide +kernel

/-- The implication closure of the forced positive vertices is the least
assignment of positive signs satisfying the arrows. -/
private theorem sign_assignment {V : Type*} (P M : V → Prop) (A : V → V → Prop) :
    (∃ f : V → Bool, (∀ x, P x → f x=true) ∧ (∀ x, M x → f x=false) ∧
      ∀ x y, A x y → f x=true → f y=true) ↔
      ¬ ∃ x y, P x ∧ Relation.ReflTransGen A x y ∧ M y := by
  classical
  constructor
  · rintro ⟨f,hp,hm,ha⟩ ⟨x,y,hx,path,hy⟩
    have positive : f y=true := by
      clear hy
      induction path with
      | refl => exact hp x hx
      | tail _ last ih => exact ha _ _ last ih
    simp_all
  · intro safe
    let plus (y : V) : Prop := ∃ x, P x ∧ Relation.ReflTransGen A x y
    refine ⟨fun y => decide (plus y),?_,?_,?_⟩
    · intro x hx
      exact decide_eq_true ⟨x,hx,.refl⟩
    · intro y hy
      apply decide_eq_false
      rintro ⟨x,hx,hxy⟩
      exact safe ⟨x,y,hx,hxy,hy⟩
    · intro x y xy hx
      obtain ⟨z,hz,hzx⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨z,hz,hzx.tail xy⟩

/-- A vertex is forced positive by a regular neighbor two roots forward, or
by an exceptional neighbor two roots back. Negative forces reverse these directions.
A diagonal exceptional edge forces both of its endpoints. -/
theorem extension_criterion {V : Type*} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : Fin 5 → V) (a : V → Fin 5) (e : V → Bool)
    (label : ∀ x j, G.Adj x (v j) ↔ if e x then j=a x else j=a x+1 ∨ a x=j+1)
    (keep : V → Prop) :
    let paint (x : V) (s : Bool) := if e x then a x+(if s then 1 else -1) else a x
    let force (x y : V) (s : Bool) : Prop := e x=true ∧ a y=a x+(if e y=s then -2 else 2)
    let pin (s : Bool) (x : V) := keep x ∧ ∃ y, keep y ∧ G.Adj x y ∧ force x y s
    let step (x y : V) := keep x ∧ keep y ∧ G.Adj x y ∧ e x=true ∧ e y=true ∧ a x=a y+1
    (∃ s : V → Bool, ∀ x y, keep x → keep y → G.Adj x y →
      paint y (s y)=paint x (s x)+1 ∨ paint x (s x)=paint y (s y)+1) ↔
      ¬∃ x y, pin true x ∧ Relation.ReflTransGen step x y ∧ pin false y := by
  classical
  intro paint force pin step
  have sep (x y : V) (xy : G.Adj x y) (i : Fin 5) :
      ¬((if e x then i=a x else i=a x+1 ∨ a x=i+1) ∧
        (if e y then i=a y else i=a y+1 ∨ a y=i+1)) :=
    fun h => tri _ (is3Clique_triple_iff.mpr ⟨xy,(label x i).2 h.1,(label y i).2 h.2⟩)
  have rule (x y : V) (s t : Bool) (xy : G.Adj x y) :=
    phase_table (e x) (e y) s t (a x) (a y) (sep x y xy)
  rw [← sign_assignment (pin true) (pin false) step]
  constructor
  · rintro ⟨s,valid⟩
    refine ⟨s,?_,?_,?_⟩
    · rintro x ⟨hx,y,hy,xy,fr⟩
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).1 fr
    · rintro x ⟨hx,y,hy,xy,fr⟩
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).2.1 fr
    · rintro x y ⟨hx,hy,xy,ex,ey,ar⟩ hs
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).2.2.2.2.1 ⟨ex,ey,ar⟩ hs
  · rintro ⟨s,pos,neg,ar⟩
    refine ⟨s,fun x y hx hy xy => (rule x y _ _ xy).mpr ?_⟩
    exact ⟨fun h => pos _ ⟨hx,y,hy,xy,h⟩, fun h => neg _ ⟨hx,y,hy,xy,h⟩,
      fun h => pos _ ⟨hy,x,hx,xy.symm,h⟩, fun h => neg _ ⟨hy,x,hx,xy.symm,h⟩,
      fun h => ar _ _ ⟨hx,hy,xy,h⟩, fun h => ar _ _ ⟨hy,hx,xy.symm,h⟩⟩

private theorem cost_table :
    let atRoot (e : Bool) (a j : Fin 5) : Prop := if e then j=a else j=a+1 ∨ a=j+1
    let paint (e : Bool) (a : Fin 5) (s : Bool) := if e then a+(if s then 1 else -1) else a
    let side (k z : Fin 5) := decide (z-k=1 ∨ z-k=3)
    let fee (e f : Bool) (a b : Fin 5) (s t : Bool) : ℕ :=
      (if e=true ∧ b=a+(if f=(!s) then -2 else 2) then 1 else 0) +
      (if e=true ∧ f=true ∧ a=b+1 ∧ s=true ∧ t=false then 1 else 0)
    ∀ (e f s t : Bool) (a b : Fin 5),
      (∀ j, ¬(atRoot e a j ∧ atRoot f b j)) →
      (∑ k, if side k (paint e a s) = side k (paint f b t) then (1:ℕ) else 0) =
        1+2*(fee e f a b s t+fee f e b a t s) := by
  intro atRoot paint side fee e f s t
  cases e <;> cases f <;> cases s <;> cases t <;> dsimp [atRoot,paint,side,fee] <;> decide +kernel

open scoped Classical in
theorem cut_capacity (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (a : Fin 25 → Fin 5) (e : Fin 25 → Bool)
    (label : ∀ x j, G.Adj x (v j) ↔ if e x then j=a x else j=a x+1 ∨ a x=j+1)
    (bad : ∀ f : Fin 25 → Bool, 50 < ∑ x,∑ y,if G.Adj x y ∧ f x=f y then (1:ℕ) else 0)
    (s : Fin 25 → Bool) :
    let fee (x y : Fin 25) := if G.Adj x y then
      (if e x=true ∧ a y=a x+(if e y=(!s x) then -2 else 2) then (1:ℕ) else 0) +
      (if e x=true ∧ e y=true ∧ a x=a y+1 ∧ s x=true ∧ s y=false then 1 else 0) else 0
    260 ≤ (∑ x,∑ y, if G.Adj x y then 1 else 0) + 4*(∑ x,∑ y,fee x y) := by
  classical
  intro fee
  let w (x y : Fin 25) : ℕ := if G.Adj x y then 1 else 0
  let g (x : Fin 25) := if e x then a x+(if s x then 1 else -1) else a x
  let side (k : Fin 5) (x : Fin 25) := decide (g x-k=1 ∨ g x-k=3)
  let mono (k : Fin 5) (x y : Fin 25) : ℕ := if G.Adj x y ∧ side k x=side k y then 1 else 0
  have point (x y : Fin 25) : (∑ k,mono k x y)=w x y+2*(fee x y+fee y x) := by
    by_cases xy : G.Adj x y
    · have sep (i : Fin 5) :
        ¬((if e x then i=a x else i=a x+1 ∨ a x=i+1) ∧
          (if e y then i=a y else i=a y+1 ∨ a y=i+1)) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨xy,(label x i).2 h.1,(label y i).2 h.2⟩)
      simpa only [mono,w,fee,side,g,xy,xy.symm,true_and,if_true] using
        cost_table (e x) (e y) (s x) (s y) (a x) (a y) sep
    · have yx : ¬G.Adj y x := fun h => xy h.symm
      simp [mono,w,fee,xy,yx]
  have each (k : Fin 5) : 52 ≤ ∑ x,∑ y,mono k x y := by
    have h := bad (side k)
    have even := OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.even_cost G (side k)
    change 50 < ∑ x,∑ y,mono k x y at h
    change 2 ∣ ∑ x,∑ y,mono k x y at even
    omega
  have h : 260 ≤ ∑ k,∑ x,∑ y,mono k x y := by
    simpa using (sum_le_sum (s:=univ) fun k _ => each k)
  have sw : (∑ k,∑ x,∑ y,mono k x y) = ∑ x,∑ y,∑ k,mono k x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [sw] at h
  simp_rw [point,mul_add,sum_add_distrib,←Finset.mul_sum] at h
  have rev : (∑ x,∑ y,fee y x) = ∑ x,∑ y,fee x y := sum_comm
  rw [rev] at h
  change 260 ≤ (∑ x,∑ y,w x y)+4*(∑ x,∑ y,fee x y)
  omega

open scoped Classical

theorem two_or_three {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V)
    (cyc : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i)) :
    let S : Finset (Fin 5) := univ.filter fun i =>
      ∃ x : V, (∃! j, G.Adj x (v j)) ∧ G.Adj x (v i)
    3 ≤ S.card ∨ ∃ (w : Fin 5 → V) (k : Fin 5), (k=1 ∨ k=2) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧ (∀ x, ∃ i, G.Adj x (w i)) ∧
      ∀ x, (∃! j, G.Adj x (w j)) → G.Adj x (w 0) ∨ G.Adj x (w k) := by
  classical
  intro S
  by_cases many : 3 ≤ S.card
  · exact Or.inl many
  have cover : ∀ T : Finset (Fin 5), T.card ≤ 2 → ∃ b k : Fin 5,
      (k=1 ∨ k=2) ∧ ∀ j∈T, j=b ∨ j=b+k := by decide +kernel
  obtain ⟨b,k,hk,supp⟩ := cover S (by omega)
  let w (j : Fin 5) := v (b+j)
  refine Or.inr ⟨w,k,hk,?_,?_,?_⟩
  · intro i
    simpa only [w,← add_assoc] using cyc (b+i)
  · intro x
    obtain ⟨j,hj⟩ := dom x
    exact ⟨j-b,by simpa only [w,add_sub_cancel] using hj⟩
  · rintro x ⟨j,hj,uniq⟩
    have shift (i : Fin 5) : b + (i-b) = i := by abel
    have ux : ∃! i, G.Adj x (v i) := by
      refine ⟨b+j,hj,fun i hi => ?_⟩
      have h : i-b=j := uniq _ (by simpa [w,shift] using hi)
      rw [←h,shift]
    have mem : b+j ∈ S := mem_filter.mpr ⟨mem_univ _,x,ux,hj⟩
    rcases supp _ mem with z|z
    · left
      simpa only [w,add_zero, z] using (show G.Adj x (v (b+j)) from hj)
    · right
      simpa only [w,z] using (show G.Adj x (v (b+j)) from hj)

open Finset SimpleGraph
private theorem damaged_pair_masks :
    let bit (s : Fin 4) (a k : Fin 5) : Bool :=
      if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
      else decide (k=a ∨ k=a+2)
    ∀ (s t : Fin 4) (a b : Fin 5),
      ((s<2 ∧ t<2 ∧ (s=0 ∨ t=0)) ∨
       (s=2 ∧ t=1) ∨ (s=1 ∧ t=2) ∨ (s=3 ∧ t=0) ∨ (s=0 ∧ t=3) ∨
       (s=2 ∧ t=3) ∨ (s=3 ∧ t=2)) →
      (∑ k, if bit s a k=bit t b k then (1:ℕ) else 0) +
        (if s=2 ∧ t=3 then 2 else 0) + (if s=3 ∧ t=2 then 2 else 0) ≤
      1+(if s=3 then 1 else 0)+(if t=3 then 1 else 0) +
        2*(if s<2 ∧ t<2 then (if a=b then 2 else if b=a+1 ∨ a=b+1 then 0 else 1) else 0) := by decide +kernel


set_option maxHeartbeats 800000 in
open scoped Classical in
theorem deletion_capacity (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (bad : ∀ f : Fin 25 → Bool, 50 < ∑ x,∑ y,if G.Adj x y ∧ f x=f y then (1:ℕ) else 0)
    (p q : Fin 25) (pq : G.Adj p q) (g : Fin 25 → Fin 5) :
    let w (x y : Fin 25) : ℕ := if G.Adj x y then 1 else 0
    let loss (x y : Fin 25) := if G.Adj x y then
      (if (x≠p ∧ x≠q) ∧ (y≠p ∧ y≠q) then
        (if g x=g y then (2:ℕ) else if g y=g x+1 ∨ g x=g y+1 then 0 else 1) else 0)
      else 0
    264 ≤ (∑ x,∑ y,w x y)+2*(∑ y,w q y)+2*(∑ x,∑ y,loss x y) := by
  classical
  intro w loss
  let kind (i : Fin 25) : Fin 4 :=
    if i=p then 2 else if i=q then 3 else if G.Adj p i then 1 else 0
  let bit (s : Fin 4) (a k : Fin 5) : Bool :=
    if s=2 then false else if s=3 then true else if s=1 then decide (k≠a+1)
    else decide (k=a ∨ k=a+2)
  let color (k : Fin 5) (i : Fin 25) := bit (kind i) (g i) k
  have ne := pq.ne
  have kp : kind p=2 := by simp [kind]
  have kq : kind q=3 := by simp [kind,ne.symm]
  have two (i) : kind i=2 ↔ i=p := by
    by_cases hp : i=p <;> by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have three (i) : kind i=3 ↔ i=q := by
    by_cases hp : i=p
    · subst i; simp [kp,ne]
    · by_cases hq : i=q <;> by_cases h : G.Adj p i <;> simp [kind,hp,hq,h,ne.symm]
  have shadow {i} (h : G.Adj p i) (hq : i≠q) : kind i=1 := by simp [kind,h.ne.symm,hq,h]
  have ordinary {i} (h : G.Adj q i) (hp : i≠p) : kind i=0 := by
    have no : ¬G.Adj p i := fun pi => tri _ (is3Clique_triple_iff.mpr ⟨pq,pi,h⟩)
    simp [kind,h.ne.symm,hp,no]
  have core {i} (hp : i≠p) (hq : i≠q) : kind i<2 := by
    by_cases h : G.Adj p i <;> simp [kind,hp,hq,h]
  have retained (i : Fin 25) : kind i<2 ↔ i≠p ∧ i≠q := by
    constructor
    · intro h
      constructor <;> rintro rfl
      · rw [kp] at h; exact (lt_irrefl _ h)
      · rw [kq] at h; exact (by decide : ¬ (3:Fin 4)<2) h
    · exact fun h => core h.1 h.2
  have edge (i j : Fin 25) :
      (∑ k, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0) +
      (if i=p then if j=q then 2 else 0 else 0) +
      (if i=q then if j=p then 2 else 0 else 0) ≤
      w i j + (if i=q then w i j else 0) + (if j=q then w i j else 0) + 2*loss i j := by
    by_cases h : G.Adj i j
    · have typed :
          ((kind i<2 ∧ kind j<2 ∧ (kind i=0 ∨ kind j=0)) ∨
          (kind i=2 ∧ kind j=1) ∨ (kind i=1 ∧ kind j=2) ∨ (kind i=3 ∧ kind j=0) ∨
          (kind i=0 ∧ kind j=3) ∨ (kind i=2 ∧ kind j=3) ∨ (kind i=3 ∧ kind j=2)) := by
        by_cases ip : i=p
        · subst i
          by_cases jq : j=q
          · subst j; simp [kp,kq]
          · simp [kp,shadow h jq]
        by_cases iq : i=q
        · subst i
          by_cases jp : j=p
          · subst j; simp [kp,kq]
          · simp [kq,ordinary h jp]
        by_cases jp : j=p
        · subst j; simp [kp,shadow h.symm iq]
        by_cases jq : j=q
        · subst j; simp [kq,ordinary h.symm ip]
        apply Or.inl
        refine ⟨core ip iq,core jp jq,?_⟩
        by_cases pi : G.Adj p i
        · have pj : ¬G.Adj p j := fun z => tri _ (is3Clique_triple_iff.mpr ⟨pi,z,h⟩)
          exact Or.inr (by simp [kind,jp,jq,pj])
        · exact Or.inl (by simp [kind,ip,iq,pi])
      have eq := damaged_pair_masks (kind i) (kind j) (g i) (g j) typed
      change (∑ k, if color k i=color k j then (1:ℕ) else 0) +
        (if kind i=2 ∧ kind j=3 then 2 else 0) +
        (if kind i=3 ∧ kind j=2 then 2 else 0) ≤
        1+(if kind i=3 then 1 else 0)+(if kind j=3 then 1 else 0) +
          2*(if kind i<2 ∧ kind j<2 then
            (if g i=g j then 2 else if g j=g i+1 ∨ g i=g j+1 then 0 else 1) else 0) at eq
      simpa only [loss,h,true_and,w,if_true,two,three,retained,ite_and] using eq
    · have npq : ¬(i=p ∧ j=q) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq)
      have nqp : ¬(i=q ∧ j=p) := fun ⟨a,b⟩ => h (a ▸ b ▸ pq.symm)
      simp [loss,h,w,← ite_and,npq,nqp]
  let cost (k : Fin 5) := ∑ i,∑ j, if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0
  have eq := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => edge i j))
  simp only [sum_add_distrib] at eq
  have point (a b : Fin 25) :
      (∑ i : Fin 25, ∑ j : Fin 25, if i=a then if j=b then (2:ℕ) else 0 else 0) = 2 := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have row : (∑ i : Fin 25,∑ j : Fin 25, if i=q then w i j else 0)=∑ j,w q j := by
    simp_rw [← Finset.ite_sum_zero]
    simp
  have col : (∑ i : Fin 25,∑ j : Fin 25, if j=q then w i j else 0)=∑ j,w q j := by
    simp only [sum_ite_eq',mem_univ,if_true]
    exact sum_congr rfl (fun i _ => by simp only [w,G.adj_comm i q])
  have swap : (∑ k,cost k) = ∑ i,∑ j,∑ k,if G.Adj i j ∧ color k i=color k j then (1:ℕ) else 0 := by
    dsimp only [cost]
    rw [sum_comm]
    simp_rw [sum_comm (s:= (univ : Finset (Fin 5))) (t:= (univ : Finset (Fin 25)))]
  rw [← swap,point,point,col,row] at eq
  have each (k : Fin 5) : 52≤cost k := by
    have even := OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.even_cost G (color k)
    have h := bad (color k)
    change 2 ∣ cost k at even
    change 50 < cost k at h
    omega
  have total : 260≤∑ k,cost k := by simpa using (sum_le_sum (s:=univ) fun k _ => each k)
  simp only [←Finset.mul_sum] at eq
  omega

open scoped Classical

/-- A dominating pentagon whose exceptional vertices attach to two roots at
distance two. The number of exceptions is unrestricted. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i : Fin 5, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 2)) →
    ∃ f : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ)

/-- Every dominating pentagon has at least three exceptional anchors. Its
canonical phase assignment has a forced conflict after every adjacent-pair
deletion, and every sign assignment obeys the five-cut capacity inequality. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ u : Fin 5 → Fin 25, (∀ i, G.Adj (u i) (u (i+1))) → (∀ x, ∃ i, G.Adj x (u i)) →
      3 ≤ (univ.filter fun j => ∃ x, (∃! i , G.Adj x (u i)) ∧ G.Adj x (u j)).card) →
    ∀ v : Fin 5 → Fin 25, (∀ i, G.Adj (v i) (v (i+1))) → (∀ x, ∃ i, G.Adj x (v i)) →
    let exc (x : Fin 25) := decide (∃! i , G.Adj x (v i))
    (∃ p q, exc p=true ∧ exc q=true ∧ G.Adj p q) →
    ∀ a : Fin 25 → Fin 5,
    (∀ x j, G.Adj x (v j) ↔ if exc x then j=a x else j=a x+1 ∨ a x=j+1) →
    (∀ p q, G.Adj p q →
      let keep x := x≠p ∧ x≠q
      let pin (sign : Bool) (x : Fin 25) := keep x ∧ ∃ y,
        keep y ∧ G.Adj x y ∧ exc x=true ∧ a y=a x+(if exc y=sign then -2 else 2)
      let step x y := keep x ∧ keep y ∧ G.Adj x y ∧
        exc x=true ∧ exc y=true ∧ a x=a y+1
      ∃ x y, pin true x ∧ Relation.ReflTransGen step x y ∧ pin false y) →
    (∀ sign : Fin 25 → Bool,
      let fee x y := if G.Adj x y then
        (if exc x=true ∧ a y=a x+(if exc y=(!sign x) then -2 else 2) then (1:ℕ) else 0) +
        (if exc x=true ∧ exc y=true ∧ a x=a y+1 ∧ sign x=true ∧ sign y=false then 1 else 0)
        else 0
      260 ≤ S+4*(∑ x,∑ y,fee x y)) →
    (∀ p q, G.Adj p q → ∀ g : Fin 25 → Fin 5,
      let loss x y := if G.Adj x y then
        (if (x≠p ∧ x≠q) ∧ (y≠p ∧ y≠q) then
          (if g x=g y then (2:ℕ) else if g y=g x+1 ∨ g x=g y+1 then 0 else 1) else 0)
        else 0
      264 ≤ S+2*d q+2*(∑ x,∑ y,loss x y)) →
    ∃ f : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro nonconsecutive distributed G tri w d S low high rooted bip deleted noPair v cyc dom X edge
  by_cases has : ∃ u : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (u i) (u (i+1))) ∧ (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (u i)) ∧ (∀ x : Fin 25, (∃! i : Fin 5, G.Adj x (u i)) → G.Adj x (u 0) ∨ G.Adj x (u 2))
  · obtain ⟨u,cu,du,anch⟩ := has
    exact nonconsecutive G tri low high rooted bip u cu du anch
  have widespread (u : Fin 5 → Fin 25) (cu : (∀ i : Fin 5, G.Adj (u i) (u (i+1)))) (du : (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (u i))) :
      3 ≤ (univ.filter fun j : Fin 5 => ∃ x : Fin 25, (∃! i : Fin 5, G.Adj x (u i)) ∧ G.Adj x (u j)).card := by
    rcases two_or_three G u cu du with many|⟨z,k,hk,cz,dz,az⟩
    · convert many using 1
      congr 1
      ext j
      simp
    · rcases hk with rfl|rfl
      · exact (noPair ⟨z,cz,dz,az⟩).elim
      · exact (has ⟨z,cz,dz,az⟩).elim
  let exc (x : Fin 25) := decide (∃! i, G.Adj x (v i))
  obtain ⟨a,ha⟩ := anchor_labels G tri v cyc dom
  have label (x : Fin 25) (j : Fin 5) : G.Adj x (v j) ↔ if exc x then j=a x else j=a x+1 ∨ a x=j+1 := by
    simpa only [exc,decide_eq_true_eq] using ha x j
  by_contra none
  have bad (f : Fin 25 → Bool) : 50 < ∑ x,∑ y,if G.Adj x y ∧ f x=f y then (1:ℕ) else 0 :=
    lt_of_not_ge (fun h => none ⟨f,h⟩)
  apply none
  have exceptionalEdge : ∃ p q, exc p=true ∧ exc q=true ∧ G.Adj p q := by
    obtain ⟨p,hp,q,hq,pq,_⟩ := edge
    refine ⟨p,q,?_,?_,pq⟩
    · exact decide_eq_true ((mem_filter.mp hp).2)
    · exact decide_eq_true ((mem_filter.mp hq).2)
  apply distributed G tri low high rooted bip deleted widespread v cyc dom exceptionalEdge a label
  · intro p q pq keep pin step
    by_contra absent
    obtain ⟨sign,maps⟩ := (extension_criterion G tri v a exc label keep).2 absent
    apply deleted p q pq
    refine ⟨fun x => if exc x then a x+(if sign x then 1 else -1) else a x,?_⟩
    intro x xp xq y yp yq xy
    exact maps x y ⟨xp,xq⟩ ⟨yp,yq⟩ xy
  · exact cut_capacity G tri v a exc label bad
  · exact deletion_capacity G tri bad

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H2_R1
