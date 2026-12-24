import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1
/-!
# Two strong spanning subdigraphs with threshold 399

Reserve two edge-disjoint paths from a maximum-indegree vertex t to a
maximum-outdegree vertex s by a unit augmentation. In the residual digraph
build outward and inward connections twice. The maximum number of used
incoming or outgoing arcs per vertex grows as 2, 8, 26, 80, 242. The last
application needs minimum semidegree strictly greater than 5 * 80 - 2.
-/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V]
abbrev Graph (V : Type) := V → V → Prop
noncomputable def deg (G : Graph V) (x : V) := (univ.filter (G x)).card
def Bound (G : Graph V) (k : ℕ) := ∀ x, deg G x ≤ k ∧ deg (swap G) x ≤ k
variable {G H : Graph V} {a b : V} {d e : ℕ}
lemma smaller (h : G ≤ H) (x : V) : deg G x ≤ deg H x :=
  card_le_card (monotone_filter_right _ (fun y _ => h x y))
lemma Bound.sub (p : Bound H d) (h : G ≤ H) : Bound G d :=
  fun x => ⟨(smaller h x).trans (p x).1,
    (smaller (G := swap G) (H := swap H) (fun i j => h j i) x).trans (p x).2⟩
lemma Bound.rev (p : Bound G d) : Bound (swap G) d := fun x => ⟨(p x).2,(p x).1⟩
lemma adddeg (G H : Graph V) (x : V) : deg (G ⊔ H) x ≤ deg G x + deg H x := by
  unfold deg
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_univ, true_and, Pi.sup_apply, sup_Prop_eq, mem_union] at *
  exact hy
lemma Bound.join (p : Bound G d) (q : Bound H e) : Bound (G ⊔ H) (d+e) :=
  fun x => ⟨(adddeg G H x).trans (Nat.add_le_add (p x).1 (q x).1),
    (adddeg (swap G) (swap H) x).trans (Nat.add_le_add (p x).2 (q x).2)⟩
noncomputable def flux (G : Graph V) (f : V → ℤ) :=
  ∑ x : V, ∑ y : V, if G x y then f x - f y else 0
lemma flux_add (h : ∀ x y, ¬ (G x y ∧ H x y)) (f : V → ℤ) :
    flux (G ⊔ H) f = flux G f + flux H f := by
  unfold flux
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.sup_apply,sup_Prop_eq]
  by_cases g : G x y
  · simp [g, show ¬ H x y from fun t => h x y ⟨g,t⟩]
  · simp [g]
def Line (G : Graph V) (a b : V) :=
  Bound G 1 ∧ (∀ f, flux G f = f a - f b)
lemma path (h : ReflTransGen G a b) : ∃ P ≤ G, Line P a b := by
  suffices ∃ S : Set V, b ∈ S ∧ ∀ z ∈ S, ∃ P ≤ G, Line P a z ∧
      (∀ x y, P x y → x ∈ S ∧ y ∈ S ∧ x ≠ z) by
    obtain ⟨S,hb,hh⟩ := this
    obtain ⟨P,hP,p,_⟩ := hh b hb
    exact ⟨P,hP,p⟩
  induction h with
  | refl =>
    refine ⟨{a},rfl,?_⟩
    rintro z (rfl : z = a)
    refine ⟨fun _ _ => False,fun _ _ h => h.elim,⟨?_,?_⟩,fun _ _ h => h.elim⟩
    · simp [Bound,deg,swap]
    · simp [flux]
  | @tail u v _ huv ih =>
    obtain ⟨S,hu,hh⟩ := ih
    by_cases hv : v ∈ S
    · exact ⟨S,hv,hh⟩
    refine ⟨insert v S,Set.mem_insert _ _,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · obtain ⟨P,hP,p,ps⟩ := hh u hu
      let E : Graph V := fun x y => x = u ∧ y = z
      refine ⟨P ⊔ E,sup_le hP ?_,⟨?_,?_⟩,?_⟩
      · rintro x y ⟨rfl,rfl⟩
        exact huv
      · intro x
        constructor
        · by_cases hx : x = u
          · subst x
            apply card_le_one.mpr
            intro i hi j hj
            have eq (w) (hw : (P ⊔ E) u w) : w = z :=
              Or.elim hw (fun l => ((ps _ _ l).2.2 rfl).elim) And.right
            exact (eq i (mem_filter.mp hi).2).trans (eq j (mem_filter.mp hj).2).symm
          · simpa [deg,E,hx] using (p.1 x).1
        · by_cases hx : x = z
          · subst x
            apply card_le_one.mpr
            intro i hi j hj
            have eq (w) (hw : (P ⊔ E) w z) : w = u :=
              Or.elim hw (fun l => (hv (ps _ _ l).2.1).elim) And.left
            exact (eq i (mem_filter.mp hi).2).trans (eq j (mem_filter.mp hj).2).symm
          · simpa [deg,E,hx,swap] using (p.1 x).2
      · intro f
        rw [flux_add (fun x y h => (ps _ _ h.1).2.2 h.2.1),p.2]
        have he : flux E f = f u - f z := by
          unfold flux
          rw [sum_eq_single u]
          · simp [E]
          · intro x _ hx
            simp [E,hx]
          · simp
        omega
      · intro x y h
        rcases h with h|⟨rfl,rfl⟩
        · exact ⟨Set.mem_insert_of_mem _ (ps _ _ h).1,Set.mem_insert_of_mem _ (ps _ _ h).2.1,
            fun t => hv (t ▸ (ps _ _ h).1)⟩
        · exact ⟨Set.mem_insert_of_mem _ hu,Set.mem_insert _ _,fun t => hv (t ▸ hu)⟩
    · obtain ⟨P,hP,p,ps⟩ := hh z hz
      exact ⟨P,hP,p,fun x y h => ⟨Set.mem_insert_of_mem _ (ps _ _ h).1,
        Set.mem_insert_of_mem _ (ps _ _ h).2.1,(ps _ _ h).2.2⟩⟩
end ArcPacking

/- A path has unit flux. Reverse it, augment once, and cancel opposite arcs. -/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V] {G H : Graph V} {a b : V} {d e : ℕ}

omit [Fintype V] in
lemma liftReach (h : G ≤ H) (p : ReflTransGen G a b) : ReflTransGen H a b :=
  ReflTransGen.mono h _ _ p
lemma splitFlux (h : H ≤ G) (f : V → ℤ) :
    flux G f = flux H f + flux (fun x y => G x y ∧ ¬ H x y) f := by
  let K : Graph V := fun x y => G x y ∧ ¬ H x y
  have eq : G = H ⊔ K := by
    funext x y
    exact propext (show G x y ↔ H x y ∨ (G x y ∧ ¬ H x y) from
      ⟨fun g => or_iff_not_imp_left.mpr fun n => ⟨g,n⟩, fun t => t.elim (h x y) And.left⟩)
  exact (congrArg (fun R => flux R f) eq).trans (flux_add (fun _ _ t => t.2.2 t.1) f)
lemma positive (h : ∀ f, flux G f = f a - f b) : ReflTransGen G a b := by
  by_contra hn
  let f : V → ℤ := fun x => if ReflTransGen G a x then 1 else 0
  have hh : flux G f ≤ 0 := by
    apply sum_nonpos
    intro x _
    apply sum_nonpos
    intro y _
    split
    next g =>
      by_cases hx : ReflTransGen G a x
      · simp [f,hx,hx.tail g]
      · simp [f,hx]; split <;> decide
    · exact le_rfl
  rw [h] at hh
  simp [f,ReflTransGen.refl,hn] at hh

def Robust (G : Graph V) := ∀ F : Finset (V × V), F.card < 399 →
    ∀ x y, ReflTransGen (fun u v => G u v ∧ (u,v) ∉ F) x y
omit [Fintype V] in
lemma crossing (p : ReflTransGen G a b) (S : V → Prop) (ha : S a) (hb : ¬ S b) :
    ∃ x y, G x y ∧ S x ∧ ¬ S y := by
  induction p with
  | refl => exact (hb ha).elim
  | @tail u v _ g ih =>
    by_cases hu : S u
    · exact ⟨u,v,g,hu,hb⟩
    exact ih hu
lemma augment (r : Robust G) (hp : Line H a b) :
    ReflTransGen (fun x y => (G x y ∧ ¬ H x y) ∨ H y x) a b := by
  let R : Graph V := fun x y => (G x y ∧ ¬ H x y) ∨ H y x
  let S := ReflTransGen R a
  by_contra hn
  have ha : S a := .refl
  have cut (x y) (g : G x y) (hx : S x) (hy : ¬ S y) : H x y := by
    by_contra n
    exact hy (hx.tail (.inl ⟨g,n⟩))
  obtain ⟨u,v,g,hu,hv⟩ := crossing (r ∅ (by simp) a b) S ha hn
  obtain ⟨w,z,g',hw,hz⟩ := crossing (r {(u,v)} (by simp) a b) S ha hn
  let E : Graph V := fun x y => x = u ∧ y = v
  have he : E ≤ H := by
    rintro x y ⟨rfl,rfl⟩
    exact cut _ _ g.1 hu hv
  let f : V → ℤ := fun x => if S x then 1 else 0
  have fe : flux E f = 1 := by
    unfold flux
    rw [sum_eq_single u]
    · simp [E,f,hu,hv]
    · intro x _ hx
      simp [E,hx]
    · simp
  have eq := splitFlux he f
  rw [hp.2,fe,show f a = 1 by simp [f,ha],show f b = 0 by simp [f,show ¬ S b from hn]] at eq
  let K : Graph V := fun x y => H x y ∧ ¬ E x y
  have pos : 0 < flux K f := by
    have nn (x y) : 0 ≤ (@ite ℤ (K x y) (Classical.propDecidable _) (f x - f y) 0) := by
      split
      next h =>
        by_cases hy : S y
        · have hx : S x := hy.tail (Or.inr h.1)
          simp [f,hx,hy]
        · simp [f,hy]; split <;> decide
      · exact le_rfl
    unfold flux
    refine sum_pos' ?_ ?_
    · exact fun x _ => sum_nonneg (fun y _ => nn x y)
    refine ⟨w,mem_univ _,sum_pos' (fun y _ => nn w y) ⟨z,mem_univ _,?_⟩⟩
    have kw : K w z := ⟨cut _ _ g'.1 hw hz,fun t => g'.2 (mem_singleton.mpr (Prod.ext t.1 t.2))⟩
    simp [kw,f,hw,hz]
  change 1 - 0 = 1 + flux K f at eq
  omega

lemma pair (r : Robust G) (a b : V) :
    ∃ P Q : Graph V, P ≤ G ∧ Q ≤ G ∧ Bound P 1 ∧ Bound Q 1 ∧
      (∀ x y, ¬ (P x y ∧ Q x y)) ∧ ReflTransGen P a b ∧ ReflTransGen Q a b := by
  obtain ⟨P,p,hp⟩ := path (liftReach (H := G) (fun _ _ h => h.1) (r ∅ (by simp) a b))
  obtain ⟨Q,q,hq⟩ := path (augment r hp)
  let C : Graph V := fun x y => P x y ∧ Q y x
  let U : Graph V := fun x y => P x y ∧ ¬ C x y
  let W : Graph V := fun x y => Q x y ∧ ¬ swap C x y
  let T := U ⊔ W
  have wu (x y) (w : W x y) : G x y ∧ ¬ P x y :=
    (q x y w.1).resolve_right (fun h => w.2 ⟨h,w.1⟩)
  have tg : T ≤ G := sup_le (fun x y h => p x y h.1) (fun x y h => (wu x y h).1)
  have ft (f : V → ℤ) : flux T f = 2 * (f a - f b) := by
    have e1 : flux P f = flux C f + flux U f := splitFlux (fun _ _ h => h.1) f
    have e2 : flux Q f = flux (swap C) f + flux W f := splitFlux (fun _ _ h => h.2) f
    have e3 : flux (swap C) f = -flux C f := by
      unfold flux
      rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : C x y <;> simp [swap,h]
    unfold T
    rw [flux_add (fun x y h => (wu x y h.2).2 h.1.1)]
    rw [hp.2] at e1
    rw [hq.2] at e2
    omega
  have rt : ReflTransGen T a b := by
    by_contra hn
    let f : V → ℤ := fun x => if ReflTransGen T a x then 1 else 0
    have hh : flux T f ≤ 0 := by
      apply sum_nonpos
      intro x _
      apply sum_nonpos
      intro y _
      split
      next g =>
        by_cases hx : ReflTransGen T a x
        · simp [f,hx,hx.tail g]
        · simp [f,hx]; split <;> decide
      · exact le_rfl
    rw [ft] at hh
    simp [f,ReflTransGen.refl,hn] at hh
  obtain ⟨A,at',ha⟩ := path rt
  let B : Graph V := fun x y => T x y ∧ ¬ A x y
  have rb : ReflTransGen B a b := by
    apply positive
    intro f
    have eq : flux T f = flux A f + flux B f := splitFlux at' f
    rw [ft,ha.2] at eq
    omega
  obtain ⟨L,lb,hl⟩ := path rb
  exact ⟨A,L,le_trans at' tg,fun x y h => tg x y (lb x y h).1,ha.1,hl.1,
    fun x y h => (lb x y h.2).2 h.1,positive ha.2,positive hl.2⟩
end ArcPacking

/- A cut count preserves reachability from a maximum-outdegree vertex. -/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V] {G H : Graph V} {a b : V} {d e : ℕ}

def Semi (G : Graph V) := ∀ x y, x ≠ y → G x y ∨ G y x
def Good (G : Graph V) := Semi G ∧ (∀ x, ¬ G x x) ∧
  (∀ x, 399 ≤ deg G x) ∧ (∀ x, 399 ≤ deg (swap G) x)
lemma Good.rev (g : Good G) : Good (swap G) :=
  ⟨fun x y n => (g.1 x y n).symm,g.2.1,g.2.2.2,g.2.2.1⟩

lemma minimum [Nontrivial V] (r : Robust G) (x : V) : 399 ≤ deg (swap G) x := by
  obtain ⟨y,hy⟩ := exists_ne x
  by_contra! h
  let F := (univ.filter (swap G x)).image (fun z => (z,x))
  have lt : F.card < 399 := lt_of_le_of_lt card_image_le h
  rcases (r F lt y x).cases_tail with e|⟨z,_,g,n⟩
  · exact hy e.symm
  · exact n (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩)
omit [Fintype V] in
lemma robustRev (r : Robust G) : Robust (swap G) := by
  intro F h x y
  have p := r (F.image Prod.swap) (lt_of_le_of_lt card_image_le h) y x
  apply liftReach (G := swap (fun u v => G u v ∧ (u,v) ∉ F.image Prod.swap)) _ (ReflTransGen.swap _ _ p)
  exact fun u v t => ⟨t.1,fun m => t.2 (mem_image.mpr ⟨(u,v),m,rfl⟩)⟩

lemma countSplit (A : Finset V) (G : Graph V) (x : V) :
    (A.filter (G x)).card + (Aᶜ.filter (G x)).card = deg G x := by
  rw [← card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro y hy h
    exact (mem_compl.mp (mem_filter.mp h).1) (mem_filter.mp hy).1),← filter_union]
  simp [deg]
omit [Fintype V] in
lemma average (s : Semi G) (B : Finset V) (ne : B.Nonempty) :
    ∃ b ∈ B, B.card ≤ 2 * (B.filter (G b)).card + 1 := by
  let N := fun (R : Graph V) (x : V) => (B.filter (R x)).card
  have eq : ∑ x ∈ B, N G x = ∑ x ∈ B, N (swap G) x := by
    have rep (R : Graph V) (x : V) : N R x = ∑ y ∈ B, if R x y then 1 else 0 := by
      simp [N,sum_boole]
    simp only [rep]
    rw [sum_comm]
  have ex : ∃ b ∈ B, N (swap G) b ≤ N G b := by
    by_contra! hn
    exact (ne_of_lt (sum_lt_sum_of_nonempty ne hn)) eq
  obtain ⟨b,hb,h⟩ := ex
  refine ⟨b,hb,?_⟩
  have le : B.erase b ⊆ B.filter (G b) ∪ B.filter (swap G b) := by
    intro x hx
    obtain ⟨n,m⟩ := mem_erase.mp hx
    exact mem_union.mpr ((s b x n.symm).imp (fun t => mem_filter.mpr ⟨m,t⟩)
      (fun t => mem_filter.mpr ⟨m,t⟩))
  have l := (card_le_card le).trans (card_union_le _ _)
  rw [card_erase_of_mem hb] at l
  unfold N at h
  omega

def Free (G H : Graph V) : Graph V := fun x y => G x y ∧ ¬ H x y
lemma king (g : Good G) (p : ∀ x, deg G x ≤ deg G a)
    (h : Bound H d) (hd : d ≤ 80) (z : V) : ReflTransGen (Free G H) a z := by
  let A := univ.filter (ReflTransGen (Free G H) a)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have cross (x y) (hx : x ∈ A) (hy : y ∈ Aᶜ) (t : G x y) : H x y := by
    by_contra n
    exact mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.tail ⟨t,n⟩⟩)
  by_contra hn
  have hz : z ∈ Aᶜ := mem_compl.mpr fun m => hn (mem_filter.mp m).2
  obtain ⟨b,hb,avg⟩ := average g.1 Aᶜ ⟨z,hz⟩
  have c1 : (Aᶜ.filter (G a)).card ≤ d := by
    apply le_trans _ (h a).1
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,cross a y ha (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩
  have c2 : (A.filter (G a)).card ≤ A.card - 1 := by
    rw [← card_erase_of_mem ha]
    apply card_le_card
    intro y hy
    obtain ⟨m,t⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => g.2.1 a (e ▸ t),m⟩
  have c3 : (A.filter (swap G b)).card ≤ d := by
    apply le_trans _ (h b).2
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,cross y b (mem_filter.mp hy).1 hb (mem_filter.mp hy).2⟩
  have c4 : A.card ≤ (A.filter (G b)).card + (A.filter (swap G b)).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    have n : b ≠ y := fun e => mem_compl.mp hb (e.symm ▸ hy)
    exact mem_union.mpr ((g.1 b y n).imp (fun t => mem_filter.mpr ⟨hy,t⟩)
      (fun t => mem_filter.mpr ⟨hy,t⟩))
  have c5 : (Aᶜ.filter (swap G b)).card ≤ Aᶜ.card - 1 := by
    rw [← card_erase_of_mem hb]
    apply card_le_card
    intro y hy
    obtain ⟨m,t⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => g.2.1 b (by subst y; exact t),m⟩
  have := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
  have := p b
  have := g.2.2.2 b
  have := countSplit A G a
  have := countSplit A G b
  have := countSplit A (swap G) b
  omega
end ArcPacking

/- Insert vertices one at a time into a spanning directed path. -/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V] {G H : Graph V} {a b : V} {d e : ℕ}

inductive Route (G : Graph V) : V → Finset V → Prop
| one (x) : Route G x {x}
| push {x y S} : G x y → x ∉ S → Route G y S → Route G x (insert x S)

variable {S : Finset V}
omit [Fintype V] in
lemma Route.start (t : Route G a S) : a ∈ S := by
  cases t with
  | one => simp
  | push => simp

omit [Fintype V] in
lemma Route.extend (t : Route G a S) (n : b ∉ S)
    (c : ∀ x ∈ S, G b x ∨ G x b) :
    Route G b (insert b S) ∨ Route G a (insert b S) := by
  induction t with
  | one x =>
    rcases c x (mem_singleton_self _) with l|l
    · exact .inl (.push l n (.one x))
    · have eq : insert b ({x} : Finset V) = insert x {b} := by ext; simp [or_comm]
      rw [eq]
      exact .inr (.push l (by simpa [ne_comm] using n) (.one b))
  | @push x y S xy nx t ih =>
    rcases c x (mem_insert_self _ _) with l|l
    · exact .inl (.push l n (.push xy nx t))
    right
    rw [insert_comm]
    have nx' : x ∉ insert b S := by simp_all [ne_comm]
    rcases ih (fun m => n (mem_insert_of_mem m)) (fun z hz => c z (mem_insert_of_mem hz)) with e|e
    · exact .push l nx' e
    · exact .push xy nx' e

def CompleteOn (G : Graph V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y ∨ G y x
omit [Fintype V] in
lemma route (c : CompleteOn G S) (ne : S.Nonempty) : ∃ a, Route G a S := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert b S n ih =>
    by_cases h : S.Nonempty
    · obtain ⟨a,t⟩ := ih (fun x hx y hy => c x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) h
      rcases t.extend n (fun x hx => c b (mem_insert_self _ _) x (mem_insert_of_mem hx)
        (fun e => n (e.symm ▸ hx))) with l|l
      · exact ⟨b,l⟩
      · exact ⟨a,l⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨b,.one b⟩

def Inside (G : Graph V) (S : Finset V) := ∀ x y, G x y → x ∈ S ∧ y ∈ S
lemma Route.sparse (t : Route G a S) : ∃ P ≤ G, Bound P 1 ∧ Inside P S ∧
    (∀ x, ¬ P x a) ∧ ∀ x ∈ S, ReflTransGen P a x := by
  induction t with
  | one x =>
    refine ⟨fun _ _ => False,fun _ _ h => h.elim,?_,fun _ _ h => h.elim,fun _ => id,?_⟩
    · simp [Bound,deg,swap]
    · intro y hy
      rw [mem_singleton.mp hy]
  | @push x y S xy nx t ih =>
    obtain ⟨P,p,b,i,n,r⟩ := ih
    let E : Graph V := fun u v => u = x ∧ v = y
    refine ⟨P ⊔ E,sup_le p ?_,?_,?_,?_,?_⟩
    · rintro u v ⟨rfl,rfl⟩
      exact xy
    · intro z
      constructor
      · by_cases h : z = x
        · subst z
          have e (v) : ¬ P x v := fun l => nx (i x v l).1
          simp [deg,E,e,card_le_one]
        · simpa [deg,E,h] using (b z).1
      · by_cases h : z = y
        · subst z
          simp [deg,E,swap,n,card_le_one]
        · simpa [deg,E,h,swap] using (b z).2
    · intro u v h
      rcases h with l|⟨rfl,rfl⟩
      · exact ⟨mem_insert_of_mem (i _ _ l).1,mem_insert_of_mem (i _ _ l).2⟩
      · exact ⟨mem_insert_self _ _,mem_insert_of_mem t.start⟩
    · intro u h
      rcases h with l|l
      · exact nx (i _ _ l).2
      · exact nx (l.2.symm ▸ t.start)
    · intro u h
      rcases mem_insert.mp h with rfl|m
      · exact .refl
      · exact .head (b := y) (Or.inr ⟨rfl,rfl⟩) (ReflTransGen.mono le_sup_left _ _ (r _ m))
end ArcPacking

/- Remove maximal semicomplete blocks. Each removal costs every remaining
vertex at least one missing neighbour, so at most 2d + 1 blocks are needed. -/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V] {G H : Graph V} {a b : V} {d e : ℕ}

variable {S T : Finset V}
lemma separate (i : Inside G S) (j : Inside H T) (n : Disjoint S T)
    (p : Bound G 1) (q : Bound H 1) : Bound (G ⊔ H) 1 := by
  intro x
  by_cases h : x ∈ S
  · have no (y) : ¬ H x y := fun t => disjoint_left.mp n h (j _ _ t).1
    have ni (y) : ¬ H y x := fun t => disjoint_left.mp n h (j _ _ t).2
    simpa [deg,swap,no,ni] using p x
  · have no (y) : ¬ G x y := fun t => h (i _ _ t).1
    have ni (y) : ¬ G y x := fun t => h (i _ _ t).2
    simpa [deg,swap,no,ni] using q x
def Miss (G : Graph V) (x y : V) := ¬ (G x y ∨ G y x)
omit [Fintype V] in
lemma block (G : Graph V) (S : Finset V) (ne : S.Nonempty) :
    ∃ T ⊆ S, CompleteOn G T ∧ T.Nonempty ∧ ∀ x ∈ S \ T, ∃ y ∈ T, Miss G x y := by
  let L := S.powerset.filter (CompleteOn G)
  obtain ⟨a,m⟩ := ne
  have ma : ({a} : Finset V) ∈ L := by
    simp [L,CompleteOn,m]
  obtain ⟨T,mt,hi⟩ := exists_max_image L card ⟨_,ma⟩
  obtain ⟨sub,c⟩ := mem_filter.mp mt
  have st := mem_powerset.mp sub
  refine ⟨T,st,c,card_pos.mp (lt_of_lt_of_le (by simp : 0 < ({a} : Finset V).card) (hi _ ma)),?_⟩
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  by_contra! h
  have e (y) (hy : y ∈ T) : G x y ∨ G y x := not_not.mp (h y hy)
  have mx : insert x T ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m st),?_⟩
    intro u hu v hv nv
    rcases mem_insert.mp hu with rfl|mu
    · rcases mem_insert.mp hv with rfl|mv
      · exact (nv rfl).elim
      · exact e _ mv
    · rcases mem_insert.mp hv with rfl|mv
      · exact (e _ mu).symm
      · exact c _ mu _ mv nv
  have := hi _ mx
  rw [card_insert_of_notMem n] at this
  omega

lemma cover (nl : ∀ x, ¬ G x x) (reach : ∀ x, ReflTransGen G a x)
    (k : ℕ) (lim : ∀ x ∈ S, (S.filter (Miss G x)).card ≤ k) :
    ∃ P ≤ G, Bound P 1 ∧ Inside P S ∧ ∃ Q ≤ G, Bound Q k ∧
      ∀ x ∈ S, ReflTransGen (P ⊔ Q) a x := by
  induction k generalizing S with
  | zero =>
    have empty : S = ∅ := by
      by_contra n
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr n
      have l := lim x hx
      have p : 0 < (S.filter (Miss G x)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [Miss,nl]⟩⟩
      omega
    subst S
    refine ⟨⊥,bot_le,?_,?_,⊥,bot_le,?_,?_⟩ <;> simp [Bound,deg,Inside,swap]
  | succ k ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨T,st,c,nt,miss⟩ := block G S ne
      have smaller' (x) (hx : x ∈ S \ T) : ((S \ T).filter (Miss G x)).card ≤ k := by
        obtain ⟨y,hy,my⟩ := miss x hx
        have l : (S \ T).filter (Miss G x) ⊂ S.filter (Miss G x) := by
          refine ⟨filter_subset_filter _ sdiff_subset,fun h => ?_⟩
          have m := h (mem_filter.mpr ⟨st hy,my⟩)
          exact (mem_sdiff.mp (mem_filter.mp m).1).2 hy
        have := card_lt_card l
        have := lim x (mem_sdiff.mp hx).1
        omega
      obtain ⟨P,p,b,i,Q,q,d,r⟩ := ih smaller'
      obtain ⟨u,t⟩ := route c nt
      obtain ⟨A,j,z,w,_,f⟩ := t.sparse
      obtain ⟨B,l,m⟩ := path (reach u)
      refine ⟨P ⊔ A,sup_le p j,separate i w (disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 v) b z,?_,Q ⊔ B,sup_le q l,d.join m.1,?_⟩
      · intro x y h
        rcases h with h|h
        · exact ⟨(mem_sdiff.mp (i _ _ h).1).1,(mem_sdiff.mp (i _ _ h).2).1⟩
        · exact ⟨st (w _ _ h).1,st (w _ _ h).2⟩
      · intro x hx
        by_cases h : x ∈ T
        · exact (liftReach (le_trans le_sup_right le_sup_right) (positive m.2)).trans
            (liftReach (le_trans le_sup_right le_sup_left) (f _ h))
        · exact liftReach (sup_le_sup le_sup_left le_sup_left) (r x (mem_sdiff.mpr ⟨hx,h⟩))
    · rw [not_nonempty_iff_eq_empty.mp ne]
      refine ⟨⊥,bot_le,?_,?_,⊥,bot_le,?_,?_⟩ <;> simp [Bound,deg,Inside,swap]

lemma fan (g : Good G) (p : ∀ x, deg G x ≤ deg G a) (h : Bound H d) (hd : d ≤ 80) :
    ∃ P ≤ Free G H, Bound P (2*d+2) ∧ ∀ x, ReflTransGen P a x := by
  have lim (x : V) (_ : x ∈ (univ : Finset V)) :
      (univ.filter (Miss (Free G H) x)).card ≤ 2*d+1 := by
    have inc : univ.filter (Miss (Free G H) x) ⊆ insert x (univ.filter ((H ⊔ swap H) x)) := by
      intro y hy
      by_cases e : y = x
      · simp [e]
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
      have l := (mem_filter.mp hy).2
      rcases g.1 x y (Ne.symm e) with t|t
      · exact Or.inl (by by_contra n; exact l (.inl ⟨t,n⟩))
      · exact Or.inr (by by_contra n; exact l (.inr ⟨t,n⟩))
    have b := ((h.join h.rev) x).1
    unfold deg at b
    have := (card_le_card inc).trans (card_insert_le _ _)
    omega
  obtain ⟨P,l,b,_,Q,j,z,r⟩ := cover (fun x t => g.2.1 x t.1) (king g p h hd) _ lim
  exact ⟨P ⊔ Q,sup_le l j,by convert b.join z using 1; omega, fun x => r x (mem_univ _)⟩
end ArcPacking

/- Join each colour along x to t, t to s, and s to y. -/
open scoped Classical
open Finset Relation Function
namespace ArcPacking
variable {V : Type} [Fintype V] {G H : Graph V} {a b : V} {d e : ℕ}

lemma inward (g : Good G) (p : ∀ x, deg (swap G) x ≤ deg (swap G) b)
    (h : Bound H d) (hd : d ≤ 80) :
    ∃ P ≤ Free G H, Bound P (2*d+2) ∧ ∀ x, ReflTransGen P x b := by
  obtain ⟨P,l,u,r⟩ := fan g.rev p h.rev hd
  exact ⟨swap P,fun x y => l y x,u.rev,fun x => ReflTransGen.swap _ _ (r x)⟩

lemma extendPair (g : Good G) (p : ∀ x, deg G x ≤ deg G a)
    (q : ∀ x, deg (swap G) x ≤ deg (swap G) b)
    (h : Bound H d) (hd : d + (2*d+2) ≤ 80) :
    ∃ P ≤ Free G H, Bound (H ⊔ P) (d+(2*d+2)+(2*(d+(2*d+2))+2)) ∧
      (∀ x, ReflTransGen P a x) ∧ (∀ x, ReflTransGen P x b) := by
  obtain ⟨A,u,z,r⟩ := fan g p h (by omega)
  obtain ⟨B,v,w,t⟩ := inward g q (h.join z) hd
  refine ⟨A ⊔ B,sup_le u ?_,?_,fun x => liftReach le_sup_left (r x),
    fun x => liftReach le_sup_right (t x)⟩
  · exact fun x y l => ⟨(v x y l).1,fun e => (v x y l).2 (Or.inl e)⟩
  · rw [← sup_assoc]
    exact (h.join z).join w
end ArcPacking

open ArcPacking
theorem OMA.solution : OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1.H1 := by
  refine ⟨399,by decide,?_⟩
  intro n hn G nl _ semi robust
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  have r : Robust G := robust
  have g : Good G := ⟨semi,nl,minimum (robustRev r),minimum r⟩
  obtain ⟨s,_,ps⟩ := exists_max_image univ (deg G) univ_nonempty
  obtain ⟨t,_,pt⟩ := exists_max_image univ (deg (swap G)) univ_nonempty
  have p := fun x => ps x (mem_univ _)
  have q := fun x => pt x (mem_univ _)
  obtain ⟨A,B,ag,bg,ab,bb,dis,ra,rb⟩ := pair r t s
  obtain ⟨U,u,h,us,ut⟩ := extendPair g p q (ab.join bb) (by decide)
  obtain ⟨W,w,_,ws,wt⟩ := extendPair g p q h (by decide)
  let c : Fin n → Fin n → Fin 2 := fun x y => if B x y ∨ W x y then 1 else 0
  have red : A ⊔ U ≤ (fun x y => G x y ∧ c x y = 0) := by
    intro x y l
    have e : ¬ W x y := fun v => (w x y v).2 (Or.imp_left Or.inl l)
    rcases l with l|l
    · exact ⟨ag x y l,if_neg (not_or.mpr ⟨fun m => dis x y ⟨l,m⟩,e⟩)⟩
    · exact ⟨(u x y l).1,if_neg (not_or.mpr ⟨fun m => (u x y l).2 (Or.inr m),e⟩)⟩
  have blue : B ⊔ W ≤ (fun x y => G x y ∧ c x y = 1) := by
    intro x y l
    exact ⟨Or.elim l (bg x y) (fun m => (w x y m).1),if_pos l⟩
  refine ⟨c,?_⟩
  intro i x y
  fin_cases i
  · apply liftReach red
    exact (liftReach le_sup_right (ut x)).trans
      ((liftReach le_sup_left ra).trans (liftReach le_sup_right (us y)))
  · apply liftReach blue
    exact (liftReach le_sup_right (wt x)).trans
      ((liftReach le_sup_left rb).trans (liftReach le_sup_right (ws y)))
