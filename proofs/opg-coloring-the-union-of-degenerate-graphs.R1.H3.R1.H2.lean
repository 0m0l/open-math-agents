import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1

/- Credit: Astra 6.3 Medium.

This is a direct proof of the low-density and small-order boundary.
The reduction explains how to obtain it from Kostochka and Yancey's
critical graph bounds. Here we use only the reduction's sparsity
estimate, and a local coloring argument in the style of Brooks.

Prescribe colors on the vertices of degree above five. There are at
most three of them. A minimal set of remaining vertices to which the
coloring does not extend must be a whole component. Removing a vertex
without disconnecting it shows that adjacent such vertices have exactly
the same forbidden colors. This also works inside the two ends of a
component with a cut vertex. Counting edges from these ends to the
high-degree vertices rules out cuts. In the disconnected case we use
a second prescription to force another obstructing component, which
would make a high-degree vertex exceed its degree bound. Finally a
nonadjacent pair with a common neighbor can be given a common color,
allowing a greedy extension through the connected remainder. -/

namespace Thin
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H B U : Finset V} {c : V → Fin 5}

def proper (G : SimpleGraph V) (U : Finset V) (c : V → Fin 5) :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y

def possible (G : SimpleGraph V) (H : Finset V) (c : V → Fin 5) (U : Finset V) :=
  ∃ f, proper G (H ∪ U) f ∧ ∀ x ∈ H, f x = c x

omit [Fintype V] [DecidableRel G.Adj] in
lemma subset_possible (h : possible G H c B) (s : U ⊆ B) : possible G H c U := by
  obtain ⟨f,p,q⟩ := h
  have a : H ∪ U ⊆ H ∪ B := union_subset_union (Subset.refl _) s
  exact ⟨f,fun x hx y hy => p x (a hx) y (a hy),q⟩

def closed (G : SimpleGraph V) (B U : Finset V) :=
  ∀ x ∈ U, ∀ y ∈ B, G.Adj x y → y ∈ U

def together (G : SimpleGraph V) (B : Finset V) :=
  ∀ U ⊆ B, U.Nonempty → closed G B U → B ⊆ U

omit [Fintype V] [DecidableRel G.Adj] in
lemma both (h : closed G B U) : closed G B (B \ U) := by
  intro x hx y hy a
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hy,fun k => n (h _ k _ m a.symm)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma glue (h : closed G B U) (p : possible G H c U) (q : possible G H c (B \ U)) :
    possible G H c B := by
  obtain ⟨f,p,u⟩ := p
  obtain ⟨g,q,v⟩ := q
  let t (x : V) := if x ∈ U then f x else g x
  have l (x) (hx : x ∈ H ∪ U) : t x = f x := by
    unfold t
    split
    · rfl
    · rename_i n
      have m := (mem_union.mp hx).resolve_right n
      rw [u _ m,v _ m]
  have r (x) (hx : x ∈ H ∪ (B \ U)) : t x = g x := by
    unfold t
    split
    · rename_i m
      have n := (mem_union.mp hx).resolve_right fun e => (mem_sdiff.mp e).2 m
      rw [u _ n,v _ n]
    · rfl
  refine ⟨t,?_,fun x hx => (l x (mem_union_left _ hx)).trans (u _ hx)⟩
  intro x hx y hy e
  have side : x ∈ H ∪ U ∧ y ∈ H ∪ U ∨ x ∈ H ∪ (B \ U) ∧ y ∈ H ∪ (B \ U) := by
    simp only [mem_union,mem_sdiff] at *
    unfold closed at h
    grind [Adj.symm]
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · rw [l _ a,l _ b]
    exact p _ a _ b e
  · rw [r _ a,r _ b]
    exact q _ a _ b e

omit [Fintype V] [DecidableRel G.Adj] in
lemma put {x : V} {i : Fin 5} (p : proper G B c) (n : x ∉ B)
    (fresh : ∀ y ∈ B, G.Adj x y → c y ≠ i) :
    proper G (insert x B) (Function.update c x i) := by
  intro u hu v hv e
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · exact False.elim (e.ne rfl)
  · rw [Function.update_self,Function.update_of_ne e.ne.symm]
    exact (fresh _ b e).symm
  · rw [Function.update_self,Function.update_of_ne e.ne]
    exact fresh _ a e.symm
  · rw [Function.update_of_ne (show u ≠ x by rintro rfl; contradiction),
        Function.update_of_ne (show v ≠ x by rintro rfl; contradiction)]
    exact p _ a _ b e

structure Hard (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (c : V → Fin 5) (B : Finset V) : Prop where
  dis : Disjoint B H
  pc : proper G H c
  low : ∀ x ∈ B, G.degree x = 5
  bad : ¬ possible G H c B
  small : ∀ U ⊂ B, possible G H c U

lemma hardPart (p : proper G H c) (s : Disjoint B H) (deg : ∀ x ∈ B, G.degree x = 5)
    (no : ¬ possible G H c B) : ∃ U ⊆ B, Hard G H c U := by
  let F := B.powerset.filter fun U => ¬ possible G H c U
  have m : B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩
  obtain ⟨U,u,mi⟩ := exists_min_image F card ⟨B,m⟩
  obtain ⟨a,b⟩ := mem_filter.mp u
  have r := mem_powerset.mp a
  refine ⟨U,r,s.mono_left r,p,fun x h => deg x (r h),b,?_⟩
  intro W w
  by_contra bad
  exact (not_lt_of_ge (mi W (mem_filter.mpr ⟨mem_powerset.mpr (w.1.trans r),bad⟩)))
    (card_lt_card w)

lemma Hard.ne (h : Hard G H c B) : B.Nonempty := by
  by_contra! z
  exact h.bad ⟨c,by rw [z,union_empty]; exact h.pc,fun _ _ => rfl⟩

lemma Hard.con (h : Hard G H c B) : together G B := by
  intro U s n cl
  by_contra no
  obtain ⟨x,hx⟩ := n
  exact h.bad (glue cl (h.small U ⟨s,no⟩) (h.small _ ⟨sdiff_subset,
    fun b => (mem_sdiff.mp (b (s hx))).2 hx⟩))

lemma Hard.full (h : Hard G H c B) {x : V} (m : x ∈ B) :
    G.neighborFinset x ⊆ H ∪ B ∧
      ∀ y ∈ H, ∀ z ∈ H, G.Adj x y → G.Adj x z → c y = c z → y = z := by
  obtain ⟨f,p,q⟩ := h.small _ (erase_ssubset m)
  let S := H ∪ B.erase x
  let A := G.neighborFinset x ∩ S
  have nx : x ∉ S := fun k => (mem_union.mp k).elim (disjoint_left.mp h.dis m)
    (fun r => (mem_erase.mp r).1 rfl)
  have all : univ ⊆ A.image f := by
    intro i _
    by_contra miss
    have ok := put (x:=x) (i:=i) p nx (fun y hy e eq => miss
      (mem_image.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩,eq⟩))
    apply h.bad
    refine ⟨Function.update f x i,?_,?_⟩
    · rwa [←union_insert,insert_erase m] at ok
    · intro y hy
      rw [Function.update_of_ne (show y ≠ x from fun e => nx (mem_union_left _ (e ▸ hy)))]
      exact q _ hy
  have a : A ⊆ G.neighborFinset x := inter_subset_left
  have b : 5 ≤ (A.image f).card := by simpa using card_le_card all
  have d := card_le_card a
  rw [G.card_neighborFinset_eq_degree,h.low _ m] at d
  have eq : A = G.neighborFinset x := eq_of_subset_of_card_le a (by
    rw [G.card_neighborFinset_eq_degree,h.low _ m]; exact b.trans card_image_le)
  constructor
  · rw [←eq]
    exact (show A ⊆ S from inter_subset_right).trans
      (union_subset_union (Subset.refl _) (erase_subset _ _))
  · intro y hy z hz e u v
    apply card_image_iff.mp (show (A.image f).card = A.card by have := card_image_le (s:=A) (f:=f); omega)
    · rw [eq]; exact (G.mem_neighborFinset _ _).mpr e
    · rw [eq]; exact (G.mem_neighborFinset _ _).mpr u
    · rw [q _ hy,q _ hz,v]


lemma Hard.ad (h : Hard G H c B) {x y : V} (m : x ∈ B) (e : G.Adj x y) :
    y ∈ H ∪ B := (h.full m).1 ((G.mem_neighborFinset _ _).mpr e)

lemma Hard.extend (h : Hard G H c B) {S : Finset V} {f : V → Fin 5}
    (hs : H ⊆ S) (p : proper G S f) (q : ∀ z ∈ H, f z = c z)
    (t : together G (B \ S)) : Hard G S f (B \ S) := by
  have bad : ¬ possible G S f (B \ S) := by
    rintro ⟨g,r,s⟩
    have sub : H ∪ B ⊆ S ∪ (B \ S) := by
      intro x m
      simp only [mem_union,mem_sdiff] at *
      grind
    exact h.bad ⟨g,fun x mx y my => r x (sub mx) y (sub my),
      fun z hz => (s _ (hs hz)).trans (q _ hz)⟩
  obtain ⟨U,u,m⟩ := hardPart p (show Disjoint (B \ S) S from (disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 b))
    (fun _ x => h.low _ (mem_sdiff.mp x).1) bad
  have eq : B \ S = U := Subset.antisymm (t U u m.ne (fun _ a _ b e =>
    (mem_union.mp (m.ad a e)).resolve_left (mem_sdiff.mp b).2)) u
  rwa [eq]

lemma Hard.same (h : Hard G H c B) {x y z : V} (a : x ∈ B) (b : y ∈ B)
    (t : together G (B.erase x)) (e : G.Adj x y) (m : z ∈ H) (g : G.Adj y z) :
    ∃ w ∈ H, G.Adj x w ∧ c w = c z := by
  by_contra! no
  have d := disjoint_left.mp h.dis a
  have p := put h.pc d no
  have eq : B \ insert x H = B.erase x := by
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    have : v ∈ B → v ∉ H := fun hm => disjoint_left.mp h.dis hm
    tauto
  have r := h.extend (subset_insert x H) p (fun u hu => Function.update_of_ne
    (show u ≠ x by rintro rfl; contradiction) _ _) (by rw [eq]; exact t)
  rw [eq] at r
  have yz : z ≠ x := by rintro rfl; contradiction
  exact yz ((r.full (mem_erase.mpr ⟨e.ne.symm,b⟩)).2 z (mem_insert_of_mem m)
    x (mem_insert_self _ _) g e.symm (by rw [Function.update_self,Function.update_of_ne yz]))

def cut (G : SimpleGraph V) (B A : Finset V) (z : V) :=
  A.Nonempty ∧ A ⊆ B.erase z ∧ closed G (B.erase z) A

omit [Fintype V] [DecidableRel G.Adj] in
lemma leaf {A : Finset V} {z : V} (con : together G B) (m : z ∈ B) (k : cut G B A z) :
    ∃ X ⊆ A, ∃ v ∈ B, cut G B X v ∧ together G X ∧
      ∀ x ∈ X, together G (B.erase x) := by
  let F := A.powerset.filter fun X => ∃ v ∈ B, cut G B X v
  
  · have fa : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),z,m,k⟩
    obtain ⟨X,x,mi⟩ := exists_min_image F card ⟨A,fa⟩
    obtain ⟨xa,v,vb,cx⟩ := mem_filter.mp x
    have sub := mem_powerset.mp xa
    have min (Y : Finset V) (u : Y ⊆ X) (w) (wb : w ∈ B) (q : cut G B Y w) :
        X ⊆ Y := by
      have r := mi Y (mem_filter.mpr ⟨mem_powerset.mpr (u.trans sub),w,wb,q⟩)
      exact (eq_of_subset_of_card_le u r).symm.subset
    refine ⟨X,sub,v,vb,cx,?_,?_⟩
    · intro Y y n cl
      exact min Y y v vb ⟨n,y.trans cx.2.1,fun i a j b e =>
        cl _ a _ (cx.2.2 _ (y a) _ b e) e⟩
    · intro i hi U u n cl
      have ib := (mem_erase.mp (cx.2.1 hi)).2
      have force (Y : Finset V) (y : Y ⊆ B.erase i) (yn : Y.Nonempty)
          (yc : closed G (B.erase i) Y) : v ∈ Y := by
        by_contra nv
        have outside : Y ⊆ X := by
          by_contra ns
          obtain ⟨j,hj,jx⟩ := not_subset.mp ns
          have co : closed G B (Y \ X) := by
            intro a ha b hb e
            obtain ⟨ay,ax⟩ := mem_sdiff.mp ha
            have an : a ≠ v := by rintro rfl; contradiction
            have bx : b ∉ X := fun q =>
              ax (cx.2.2 _ q _ (mem_erase.mpr ⟨an,(mem_erase.mp (y ay)).2⟩) e.symm)
            have bi : b ≠ i := by rintro rfl; contradiction
            exact mem_sdiff.mpr ⟨yc _ ay _ (mem_erase.mpr ⟨bi,hb⟩) e,bx⟩
          exact nv (mem_sdiff.mp (con _ (sdiff_subset.trans (y.trans (erase_subset _ _)))
            ⟨j,mem_sdiff.mpr ⟨hj,jx⟩⟩ co vb)).1
        exact (mem_erase.mp (y (min Y outside i ib ⟨yn,y,yc⟩ hi))).1 rfl
      by_contra bad
      obtain ⟨j,jm,jn⟩ := not_subset.mp bad
      have b := force _ sdiff_subset ⟨j,mem_sdiff.mpr ⟨jm,jn⟩⟩ (both cl)
      exact (mem_sdiff.mp b).2 (force U u n cl)


structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : Prop where
  many : 8 ≤ Fintype.card V
  hi : H.card ≤ 3
  dn : ∀ x ∉ H, G.degree x = 5
  up : ∀ x ∈ H, 6 ≤ G.degree x ∧ G.degree x + H.card ≤ 9
  sharp : Fintype.card V ≠ 11 → ∀ x ∈ H, G.degree x + H.card ≤ 8
  thin : H.card = 2 → ∃ x ∈ H, G.degree x ≤ 6
  order : H.card = 3 → Fintype.card V = 11
  robust : ∀ S : Finset V, S.card ≤ 2 → together G (univ \ S)
  avoid : ∀ x : V, (G.induce {u | u ≠ x}).Colorable 5
  no : ¬ G.Colorable 5

lemma Core.failed (h : Core G H) (p : proper G H c) : ∃ B, Hard G H c B := by
  have n : ¬ possible G H c (univ \ H) := by
    rintro ⟨f,r,_⟩
    have e : H ∪ (univ \ H) = univ := union_sdiff_of_subset (subset_univ _)
    rw [e] at r
    exact h.no ⟨Coloring.mk f (fun {x y} => r x (mem_univ _) y (mem_univ _))⟩
  obtain ⟨B,_,b⟩ := hardPart p (disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 b)
    (fun _ m => h.dn _ (mem_sdiff.mp m).2) n
  exact ⟨B,b⟩

lemma Core.caps (h : Core G H) {A : Finset V} (a : A.Nonempty) (d : Disjoint A H)
    (cl : closed G (univ \ H) A) (n : ¬univ \ H ⊆ A) :
    H.card = 3 ∧ A.card ≤ 5 ∧ 3 ≤ A.card ∧
    ∀ z ∈ H, ∃ x ∈ A, G.Adj x z := by
  have sub : A ⊆ univ \ H := fun _ m => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp d m⟩
  have hc : H.card = 3 := by
    have := h.hi
    by_contra! b
    exact n (h.robust H (by omega) A sub a cl)
  have size (X : Finset V) (s : X ⊆ univ \ H) (u : X.Nonempty)
      (r : closed G (univ \ H) X) : 3 ≤ X.card := by
    obtain ⟨v,m⟩ := u
    have nbr : G.neighborFinset v ⊆ X.erase v ∪ H := by
      intro w y
      have e := (G.mem_neighborFinset _ _).mp y
      by_cases b : w ∈ H
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,r _ m _ (mem_sdiff.mpr ⟨mem_univ _,b⟩) e⟩)
    have l := (card_le_card nbr).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree,h.dn _ (mem_sdiff.mp (s m)).2,card_erase_of_mem m] at l
    omega
  have u := size _ sub a cl
  have y := size _ sdiff_subset (sdiff_nonempty.mpr n) (both cl)
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ H),card_univ,h.order hc] at y
  refine ⟨hc,by omega,u,?_⟩
  intro z m
  by_contra! no
  have full : univ \ H.erase z ⊆ A := by
    apply h.robust _ (by rw [card_erase_of_mem m,hc]) A _ a
    · intro i mi j mj e
      by_cases eq : j = z
      · exact False.elim (no i mi (eq ▸ e))
      exact cl _ mi _ (mem_sdiff.mpr ⟨mem_univ _,fun q =>
        (mem_sdiff.mp mj).2 (mem_erase.mpr ⟨eq,q⟩)⟩) e
    · exact fun _ q => mem_sdiff.mpr ⟨mem_univ _,fun x =>
        disjoint_left.mp d q (mem_erase.mp x).2⟩
  exact disjoint_right.mp d m (full (by simp))

lemma Hard.cl (h : Hard G H c B) : closed G (univ \ H) B :=
  fun _ m _ n e => (mem_union.mp (h.ad m e)).resolve_left (mem_sdiff.mp n).2

lemma Hard.prop (h : Hard G H c B) {A : Finset V}
    (sub : A ⊆ B) (co : together G A) (free : ∀ x ∈ A, together G (B.erase x))
    {z : V} (hz : z ∈ H) {u : V} (hu : u ∈ A) (e : G.Adj u z) :
    ∀ x ∈ A, ∃ w ∈ H, G.Adj x w ∧ c w = c z := by
  let T := A.filter fun x => ∃ w ∈ H, G.Adj x w ∧ c w = c z
  have n : u ∈ T := mem_filter.mpr ⟨hu,z,hz,e,rfl⟩
  have f : closed G A T := by
    intro x hx y hy d
    obtain ⟨m,w,k,a,b⟩ := mem_filter.mp hx
    obtain ⟨v,vh,g,t⟩ := h.same (sub hy) (sub m) (free y hy) d.symm k a
    exact mem_filter.mpr ⟨hy,v,vh,g,t.trans b⟩
  exact fun _ m => (mem_filter.mp (co T (filter_subset _ _) ⟨u,n⟩ f m)).2


lemma Core.pair (h : Core G H) {a b x : V} (aH : a ∈ H) (bH : b ∈ H)
    (xL : x ∉ H) (xa : G.Adj x a) (xb : G.Adj x b)
    (con : together G (univ \ H)) (n : a ≠ b) : G.Adj a b := by
  by_contra no
  have sz : Fintype.card H ≤ Fintype.card (Fin 5) := by
    rw [Fintype.card_coe,Fintype.card_fin]; have := h.hi; omega
  let j := (Function.Embedding.nonempty_of_card_le sz).some
  let f (x : V) : Fin 5 := if hx : x ∈ H then j ⟨x,hx⟩ else 0
  have inj : Set.InjOn f ↑H := by
    intro x hx y hy e
    simp only [f,dif_pos (show x ∈ H from hx),dif_pos (show y ∈ H from hy)] at e
    exact congrArg Subtype.val (j.injective e)
  have p : proper G H (Function.update f a (f b)) := by
    intro i m k s d
    by_cases u : i = a
    · subst i
      rw [Function.update_self,Function.update_of_ne d.ne.symm]
      exact fun e => no ((inj bH s e).symm ▸ d)
    by_cases v : k = a
    · subst k
      rw [Function.update_self,Function.update_of_ne d.ne]
      exact fun e => no (inj m bH e ▸ d.symm)
    rw [Function.update_of_ne u,Function.update_of_ne v]
    exact fun e => d.ne (inj m s e)
  obtain ⟨C,r⟩ := h.failed p
  have xc : x ∈ C := con _ (fun _ m => mem_sdiff.mpr
    ⟨mem_univ _,disjoint_left.mp r.dis m⟩) r.ne r.cl (mem_sdiff.mpr ⟨mem_univ _,xL⟩)
  exact n ((r.full xc).2 a aH b bH xa xb (by rw [Function.update_self,Function.update_of_ne n.symm]))

def high (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (x : V) := H.filter (G.Adj x)

lemma Hard.bound (r : Hard G H c B) {A : Finset V} {v x : V}
    (cutA : cut G B A v) (m : x ∈ A) : 5 ≤ A.card + (high G H x).card := by
  have b := (mem_erase.mp (cutA.2.1 m)).2
  have s : G.neighborFinset x ⊆ insert v (A.erase x ∪ high G H x) := by
    intro y k
    have e := (G.mem_neighborFinset _ _).mp k
    by_cases n : y = v
    · exact mem_insert.mpr (.inl n)
    apply mem_insert_of_mem
    rcases mem_union.mp (r.ad b e) with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,cutA.2.2 _ m _ (mem_erase.mpr ⟨n,h⟩) e⟩)
  have u := (card_le_card s).trans (card_insert_le _ _)
  have t := card_union_le (A.erase x) (high G H x)
  rw [card_erase_of_mem m] at t
  rw [G.card_neighborFinset_eq_degree,r.low _ b] at u
  have g := card_pos.mpr (show A.Nonempty from ⟨x,m⟩)
  omega

lemma Hard.leaves (r : Hard G H c B) (fail : ¬ ∀ x ∈ B, together G (B.erase x)) :
    ∃ A D : Finset V, ∃ v w : V, ∃ t ∈ B, t ∉ A ∪ D ∧ Disjoint A D ∧
      cut G B A v ∧ cut G B D w ∧ together G A ∧ together G D ∧
      (∀ x ∈ A, together G (B.erase x)) ∧ (∀ x ∈ D, together G (B.erase x)) := by
  push Not at fail
  obtain ⟨t,tb,bad⟩ := fail
  unfold together at bad
  push Not at bad
  obtain ⟨U,u,n,p,ns⟩ := bad
  obtain ⟨A,a,v,_,k,f,m⟩ := leaf r.con tb (A:=U) ⟨n,u,p⟩
  obtain ⟨D,d,w,_,l,g,o⟩ := leaf r.con tb (A:=B.erase t \ U)
    ⟨sdiff_nonempty.mpr ns,sdiff_subset,both p⟩
  refine ⟨A,D,v,w,t,tb,?_,?_,k,l,f,g,m,o⟩
  · exact fun z => (mem_union.mp z).elim (fun h => (mem_erase.mp (u (a h))).1 rfl)
      (fun h => (mem_erase.mp (mem_sdiff.mp (d h)).1).1 rfl)
  · exact disjoint_left.mpr fun _ h i => (mem_sdiff.mp (d i)).2 (a h)


lemma Hard.sub (r : Hard G H c B) : B ⊆ univ \ H :=
  fun _ m => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp r.dis m⟩

lemma Hard.count (_r : Hard G H c B) {A D : Finset V} {v w t : V}
    (tb : t ∈ B) (nt : t ∉ A ∪ D) (dis : Disjoint A D) (a : cut G B A v) (d : cut G B D w) :
    A.card + D.card + 1 ≤ B.card := by
  have f := card_le_card (insert_subset tb (union_subset
    (a.2.1.trans (erase_subset v B)) (d.2.1.trans (erase_subset w B))))
  rwa [card_insert_of_notMem nt,card_union_of_disjoint dis] at f

lemma smallFull {A : Finset V}
    (cl : closed G (univ \ H) A) (n : A.card ≤ 3) (hc : H.card = 3)
    {x : V} (m : x ∈ A) (d : G.degree x = 5) : G.neighborFinset x = A.erase x ∪ H := by
  have sub : G.neighborFinset x ⊆ A.erase x ∪ H := by
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    by_cases b : y ∈ H
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,cl _ m _ (mem_sdiff.mpr ⟨mem_univ _,b⟩) e⟩)
  apply eq_of_subset_of_card_le sub
  rw [G.card_neighborFinset_eq_degree,d]
  apply (card_union_le _ _).trans
  rw [card_erase_of_mem m]
  omega

lemma Hard.noSmallCut (r : Hard G H c B) (h : Core G H) (n : ¬ univ \ H ⊆ B) :
    ∀ x ∈ B, together G (B.erase x) := by
  obtain ⟨hc,bc,_,_⟩ := h.caps r.ne r.dis r.cl n
  by_contra bad
  obtain ⟨A,D,v,w,t,tb,nt,dis,a,d,_⟩ := r.leaves bad
  have l := r.count tb nt dis a d
  have bound (X : Finset V) (z) (k : cut G B X z) : 2 ≤ X.card := by
    obtain ⟨x,m⟩ := k.1
    have b := r.bound k m
    have u := card_le_card (show high G H x ⊆ H from filter_subset _ _)
    omega
  have aa := bound A v a
  have dd := bound D w d
  have rest : ((univ \ H) \ B).card = 3 := by
    rw [card_sdiff_of_subset r.sub,card_sdiff_of_subset (subset_univ _),card_univ,h.order hc]
    omega
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < H.card by omega)
  have all (X : Finset V) (z') (k : cut G B X z') (e : X.card = 2) :
      X ⊆ G.neighborFinset z := by
    intro x m
    have b := r.bound k m
    have eq : high G H x = H := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp
      (show z ∈ high G H x by rw [eq]; exact mz)).2.symm
  have un : A ∪ D ⊆ G.neighborFinset z :=
    union_subset (all A v a (by omega)) (all D w d (by omega))
  have s : A ∪ D ⊆ B := union_subset (a.2.1.trans (erase_subset _ _)) (d.2.1.trans (erase_subset _ _))
  have sub : ((univ \ H) \ B) ⊆ G.neighborFinset z := by
    intro x hx
    apply (G.mem_neighborFinset _ _).mpr
    apply Adj.symm
    apply (G.mem_neighborFinset _ _).mp
    rw [smallFull (both r.cl) rest.le hc hx
      (h.dn _ (mem_sdiff.mp (mem_sdiff.mp hx).1).2)]
    exact mem_union_right _ mz
  have ds : Disjoint (A ∪ D) ((univ \ H) \ B) :=
    disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 (s p)
  have size := card_le_card (union_subset un sub)
  rw [card_union_of_disjoint ds,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at size
  have cap := (h.up _ mz).2
  omega

lemma Hard.entire (r : Hard G H c B) (h : Core G H) (n : ¬univ \ H ⊆ B)
    {z : V} (m : z ∈ H) (unique : ∀ w ∈ H, c w = c z → w = z) :
    B ⊆ G.neighborFinset z := by
  obtain ⟨x,hx,e⟩ := (h.caps r.ne r.dis r.cl n).2.2.2 z m
  intro y hy
  obtain ⟨w,mw,d,t⟩ := r.prop (Subset.refl _) r.con (r.noSmallCut h n) m hx e y hy
  rw [unique w mw t] at d
  exact (G.mem_neighborFinset _ _).mpr d.symm

lemma Hard.mainComponent (r : Hard G H c B) (h : Core G H) (inj : Set.InjOn c ↑H) :
    univ \ H ⊆ B := by
  by_contra no
  obtain ⟨hc,_,bc,_⟩ := h.caps r.ne r.dis r.cl no
  have all (z) (m : z ∈ H) := r.entire h no m (fun _ p => inj p m)
  have witness : ∃ (f : V → Fin 5) (C : Finset V) (z : V), z ∈ H ∧ Hard G H f C ∧
      Disjoint B C ∧ ∀ w ∈ H, f w = f z → w = z := by
    by_cases cl : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → G.Adj a b
    · obtain ⟨x,l,n⟩ := not_subset.mp no
      obtain ⟨F⟩ := h.avoid x
      let f (v : V) := if a : v ≠ x then F ⟨v,a⟩ else 0
      have o (v) (m : v ∈ H ∪ B) : v ≠ x := by
        rintro rfl
        exact (mem_union.mp m).elim (mem_sdiff.mp l).2 n
      have p : proper G (H ∪ B) f := by
        intro i mi j mj e
        simp only [f,dif_pos (o _ mi),dif_pos (o _ mj)]
        exact F.valid (show (G.induce {u | u ≠ x}).Adj ⟨i,o _ mi⟩ ⟨j,o _ mj⟩ from e)
      have ph : proper G H f := fun _ a _ b => p _ (mem_union_left _ a) _ (mem_union_left _ b)
      obtain ⟨C,u⟩ := h.failed ph
      obtain ⟨z,mz⟩ := card_pos.mp (show 0 < H.card by omega)
      refine ⟨f,C,z,mz,u,?_,fun w mw e => of_not_not fun ne => ph _ mw _ mz (cl _ mw _ mz ne) e⟩
      apply Finset.disjoint_left.mpr
      intro v mv cv
      have a : C ⊆ B ∩ C := u.con _ inter_subset_right
        ⟨v,mem_inter.mpr ⟨mv,cv⟩⟩ (fun _ s _ y d => mem_inter.mpr
          ⟨r.cl _ (mem_inter.mp s).1 _ (u.sub y) d,y⟩)
      exact u.bad (subset_possible (G:=G) (H:=H) (c:=f) (B:=B)
        ⟨f,p,fun _ _ => rfl⟩ (a.trans inter_subset_left))
    · push Not at cl
      obtain ⟨a,ma,b,mb,ne,na⟩ := cl
      let f := Function.update c a (c b)
      have p : proper G H f := by
        intro i m j s d
        unfold f
        by_cases u : i = a
        · subst i
          rw [Function.update_self,Function.update_of_ne d.ne.symm]
          exact fun e => na ((inj mb s e).symm ▸ d)
        by_cases v : j = a
        · subst j
          rw [Function.update_self,Function.update_of_ne d.ne]
          exact fun e => na (inj m mb e ▸ d.symm)
        rw [Function.update_of_ne u,Function.update_of_ne v]
        exact fun e => d.ne (inj m s e)
      obtain ⟨C,u⟩ := h.failed p
      obtain ⟨z,mz,nz⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a,b} : Finset V).card < H.card by simp [ne,hc])
      simp only [mem_insert,mem_singleton,not_or] at nz
      refine ⟨f,C,z,mz,u,?_,?_⟩
      · apply Finset.disjoint_left.mpr
        intro v mv cv
        exact ne ((u.full cv).2 a ma b mb
          ((G.mem_neighborFinset _ _).mp (all a ma mv)).symm
          ((G.mem_neighborFinset _ _).mp (all b mb mv)).symm
          (by unfold f; rw [Function.update_self,Function.update_of_ne ne.symm]))
      · intro w mw e
        unfold f at e
        rw [Function.update_of_ne nz.1] at e
        by_cases q : w = a
        · subst w
          rw [Function.update_self] at e
          exact False.elim (nz.2 (inj mb mz e).symm)
        rw [Function.update_of_ne q] at e
        exact inj mw mz e
  obtain ⟨f,C,z,mz,u,d,unique⟩ := witness
  have nc : ¬univ \ H ⊆ C := by
    obtain ⟨b,m⟩ := r.ne
    exact fun s => disjoint_left.mp d m (s (r.sub m))
  have size := (h.caps u.ne u.dis u.cl nc).2.2.1
  have sub := union_subset (all z mz) (u.entire h nc mz unique)
  have cl : closed G (univ \ H) (B ∪ C) := by
    intro i m j y e
    exact (mem_union.mp m).elim (fun a => mem_union_left _ (r.cl _ a _ y e))
      (fun a => mem_union_right _ (u.cl _ a _ y e))
  have full : univ \ H ⊆ B ∪ C := by
    by_contra bad
    have cap := (h.caps (r.ne.mono subset_union_left) (disjoint_union_left.mpr ⟨r.dis,u.dis⟩) cl bad).2.1
    rw [card_union_of_disjoint d] at cap
    omega
  have lt := card_le_card (full.trans sub)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,h.order hc,G.card_neighborFinset_eq_degree] at lt
  have b := (h.up _ mz).2
  omega


lemma Hard.uniform (r : Hard G H c B) (inj : Set.InjOn c ↑H) {A : Finset V}
    (s : A ⊆ B) (co : together G A) (f : ∀ x ∈ A, together G (B.erase x))
    {x y : V} (a : x ∈ A) (b : y ∈ A) : high G H x ⊆ high G H y := by
  intro z m
  obtain ⟨u,e⟩ := mem_filter.mp m
  obtain ⟨w,d,q,t⟩ := r.prop s co f u a e y b
  rw [inj d u t] at q
  exact mem_filter.mpr ⟨u,q⟩

lemma Hard.bigHigh (r : Hard G H c B) (h : Core G H) (inj : Set.InjOn c ↑H)
    {A : Finset V} {v x : V} (k : cut G B A v) (co : together G A)
    (f : ∀ x ∈ A, together G (B.erase x)) (m : x ∈ A) (sz : A.card + 3 ≤ B.card) :
    2 ≤ (high G H x).card ∧ ∀ a ∈ high G H x, A ⊆ G.neighborFinset a := by
  have s := k.2.1.trans (erase_subset v B)
  constructor
  · by_contra! lo
    let S := insert v (high G H x)
    have cap : S.card ≤ 2 := (card_insert_le _ _).trans (by omega)
    have sub : A ⊆ univ \ S := by
      intro y b
      refine mem_sdiff.mpr ⟨mem_univ _,fun q => ?_⟩
      exact (mem_insert.mp q).elim (mem_erase.mp (k.2.1 b)).1
        (fun a => disjoint_left.mp r.dis (s b) (mem_filter.mp a).1)
    have cl : closed G (univ \ S) A := by
      intro y b z zc e
      have n := (mem_sdiff.mp zc).2
      rcases mem_union.mp (r.ad (s b) e) with t|t
      · exact False.elim (n (mem_insert_of_mem (r.uniform inj s co f b m (mem_filter.mpr ⟨t,e⟩))))
      exact k.2.2 _ b _ (mem_erase.mpr ⟨fun a => n (mem_insert.mpr (.inl a)),t⟩) e
    have d := card_le_card (h.robust S cap A sub k.1 cl)
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at d
    have b := card_le_univ B
    omega
  · intro a ha y b
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (r.uniform inj s co f m b ha)).2.symm

set_option maxHeartbeats 750000 in
lemma Hard.noBigCut (r : Hard G H c B) (h : Core G H) (inj : Set.InjOn c ↑H)
    (full : univ \ H ⊆ B) : ∀ x ∈ B, together G (B.erase x) := by
  by_contra bad
  obtain ⟨A,D,v,w,t,tb,nt,dis,a,d,ca,cd,fa,fd⟩ := r.leaves bad
  obtain ⟨x,mx⟩ := a.1
  obtain ⟨y,my⟩ := d.1
  let T := high G H x
  let U := high G H y
  have ts : T ⊆ H := filter_subset _ _
  have us : U ⊆ H := filter_subset _ _
  have tc := card_le_card ts
  have uc := card_le_card us
  have lo : 5 ≤ A.card + T.card := r.bound a mx
  have so : 5 ≤ D.card + U.card := r.bound d my
  have l := r.count tb nt dis a d
  have hi := h.hi
  obtain ⟨at2,rowA⟩ := r.bigHigh h inj a ca fa mx (by omega)
  obtain ⟨du2,rowD⟩ := r.bigHigh h inj d cd fd my (by omega)
  change 2 ≤ T.card at at2
  change 2 ≤ U.card at du2
  have ith := card_le_card (union_subset ts us)
  have ins := card_union_add_card_inter T U
  obtain ⟨z,m,cap⟩ : ∃ z ∈ T ∩ U, G.degree z ≤ 6 := by
    by_cases nh : H.card = 3
    · obtain ⟨z,m⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
      have e := (h.up z (ts (mem_inter.mp m).1)).2
      exact ⟨z,m,by omega⟩
    obtain ⟨z,m,b⟩ := h.thin (by omega)
    rw [eq_of_subset_of_card_le ts (by omega),eq_of_subset_of_card_le us (by omega)]
    exact ⟨z,mem_inter.mpr ⟨m,m⟩,b⟩
  obtain ⟨zt,zu⟩ := mem_inter.mp m
  have zh := ts zt
  have cover := union_subset (rowA _ zt) (rowD _ zu)
  have sub := union_subset (a.2.1.trans (erase_subset _ _)) (d.2.1.trans (erase_subset _ _))
  have eq : B = univ \ H := Subset.antisymm r.sub full
  have con : together G (univ \ H) := eq ▸ r.con
  have extra {i : V} {Z : Finset V} (e : Z = high G H i) (ib : i ∈ B) (zi : z ∈ Z) :
      A.card + D.card + (Z.card - 1) ≤ G.degree z := by
    subst Z
    have n : high G H i \ {z} ⊆ G.neighborFinset z := by
      intro j jm
      obtain ⟨hj,ne⟩ := mem_sdiff.mp jm
      apply (G.mem_neighborFinset _ _).mpr
      exact h.pair zh (mem_filter.mp hj).1 (disjoint_left.mp r.dis ib)
        (mem_filter.mp zi).2 (mem_filter.mp hj).2 con
        (fun b => ne (mem_singleton.mpr b.symm))
    have u := card_le_card (union_subset cover n)
    have ds : Disjoint (A ∪ D) (high G H i \ {z}) := r.dis.mono sub (sdiff_subset.trans (show high G H i ⊆ H from filter_subset _ _))
    rw [card_union_of_disjoint ds,card_union_of_disjoint dis,sdiff_singleton_eq_erase,
      card_erase_of_mem zi,G.card_neighborFinset_eq_degree] at u
    exact u
  have i := extra (i:=x) (Z:=T) rfl (mem_erase.mp (a.2.1 mx)).2 zt
  have j := extra (i:=y) (Z:=U) rfl (mem_erase.mp (d.2.1 my)).2 zu
  by_cases hh : H.card = 3
  · have tc3 : T = H := eq_of_subset_of_card_le ts (by omega)
    have uc3 : U = H := eq_of_subset_of_card_le us (by omega)
    have all (q) (qh : q ∈ H) : G.neighborFinset q = A ∪ D ∪ H.erase q := by
      have qt : q ∈ T := tc3.symm ▸ qh
      have qu : q ∈ U := uc3.symm ▸ qh
      have e : H.erase q ⊆ G.neighborFinset q := by
        intro b bm
        obtain ⟨n,s⟩ := mem_erase.mp bm
        exact (G.mem_neighborFinset _ _).mpr (h.pair qh s
          (disjoint_left.mp r.dis (mem_erase.mp (a.2.1 mx)).2)
          (mem_filter.mp qt).2 (mem_filter.mp (show b ∈ T by rw [tc3]; exact s)).2 con n.symm)
      symm
      refine eq_of_subset_of_card_le (union_subset (union_subset (rowA q qt) (rowD q qu)) e) ?_
      rw [card_union_of_disjoint (r.dis.mono sub (erase_subset _ _)),card_union_of_disjoint dis,
        card_erase_of_mem qh,G.card_neighborFinset_eq_degree]
      have g := (h.up q qh).2
      omega
    have sz : B.card = 8 := by
      rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,h.order hh,hh]
    let R := B \ (A ∪ D)
    have rc : R.card = 4 := by
      unfold R
      rw [card_sdiff_of_subset sub,card_union_of_disjoint dis]
      omega
    obtain ⟨u,ur,nu⟩ := exists_mem_notMem_of_card_lt_card (show ({v,w} : Finset V).card < R.card by
      have := card_insert_le v ({w} : Finset V); rw [card_singleton] at this; omega)
    obtain ⟨ub,uad⟩ := mem_sdiff.mp ur
    simp only [mem_insert,mem_singleton,not_or] at nu
    have nbr : G.neighborFinset u ⊆ R := by
      intro b bm
      have e := (G.mem_neighborFinset _ _).mp bm
      rcases mem_union.mp (r.ad ub e) with p|p
      · have y := (G.mem_neighborFinset _ _).mpr e.symm
        rw [all b p] at y
        exact False.elim ((mem_union.mp y).elim uad (fun m' =>
          disjoint_left.mp r.dis ub (mem_erase.mp m').2))
      · exact mem_sdiff.mpr ⟨p,fun k => (mem_union.mp k).elim
          (fun b' => uad (mem_union_left _ (a.2.2 _ b' _ (mem_erase.mpr ⟨nu.1,ub⟩) e.symm)))
          (fun b' => uad (mem_union_right _ (d.2.2 _ b' _ (mem_erase.mpr ⟨nu.2,ub⟩) e.symm)))⟩
    have no := card_le_card nbr
    rw [G.card_neighborFinset_eq_degree,r.low _ ub,rc] at no
    omega
  · omega


set_option maxHeartbeats 750000 in
lemma Hard.endgame (r : Hard G H c B) (h : Core G H) (inj : Set.InjOn c ↑H) : False := by
  have full := r.mainComponent h inj
  have eq : B = univ \ H := Subset.antisymm r.sub full
  have co : together G (univ \ H) := eq ▸ r.con
  have fr := r.noBigCut h inj full
  have n := h.many
  have all (z) (m : z ∈ H) (b) (u : b ∈ B) : G.Adj b z := by
    have more : H.card < (G.neighborFinset z).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := h.hi
      have := (h.up z m).1
      omega
    obtain ⟨x,p,q⟩ := exists_mem_notMem_of_card_lt_card more
    obtain ⟨w,mw,e,t⟩ := r.prop (Subset.refl _) r.con fr m
      (full (mem_sdiff.mpr ⟨mem_univ _,q⟩)) ((G.mem_neighborFinset _ _).mp p).symm b u
    rwa [inj mw m t] at e
  have bound (z) (m : z ∈ H) : H.card = 1 ∧ Fintype.card V = 8 := by
    obtain ⟨x,p⟩ := r.ne
    have s : univ.erase z ⊆ G.neighborFinset z := by
      intro w k
      have ne := (mem_erase.mp k).1
      apply (G.mem_neighborFinset _ _).mpr
      by_cases wm : w ∈ H
      · exact h.pair m wm (disjoint_left.mp r.dis p) (all z m x p) (all w wm x p) co ne.symm
      exact (all z m w (full (mem_sdiff.mpr ⟨mem_univ _,wm⟩))).symm
    have c' := card_le_card s
    rw [card_erase_of_mem (mem_univ _),card_univ,G.card_neighborFinset_eq_degree] at c'
    have t := (h.up z m).2
    have g := card_pos.mpr (show H.Nonempty from ⟨z,m⟩)
    have b := h.sharp (by omega) z m
    omega
  have hc : H.card ≤ 1 := by
    by_contra! big
    obtain ⟨z,m⟩ := card_pos.mp (show 0 < H.card by omega)
    have := (bound z m).1
    omega
  have bc : 7 ≤ B.card := by rw [eq,card_sdiff_of_subset (subset_univ _),card_univ]; omega
  have wedge : ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬G.Adj y z := by
    by_contra! done
    obtain ⟨a,p⟩ := r.ne
    let T := B.filter fun u => u = a ∨ G.Adj a u
    have sub : B ⊆ T := by
      apply r.con T (filter_subset _ _) ⟨a,mem_filter.mpr ⟨p,.inl rfl⟩⟩
      intro x mx y my e
      obtain ⟨xB,q⟩ := mem_filter.mp mx
      refine mem_filter.mpr ⟨my,or_iff_not_imp_left.mpr fun yn => ?_⟩
      rcases q with rfl|d
      · exact e
      exact done x xB a p y my d.symm e (Ne.symm yn)
    have sm : B ⊆ insert a (G.neighborFinset a) := by
      intro x m
      exact mem_insert.mpr ((mem_filter.mp (sub m)).2.imp_right (G.mem_neighborFinset _ _).mpr)
    have bad := (card_le_card sm).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree,r.low _ p] at bad
    omega
  obtain ⟨x,mx,y,my,z,mz,e,d,ne,no⟩ := wedge
  let S := insert y (insert z H)
  have con : together G (B \ S) := by
    have beq : B \ S = univ \ S := by
      ext i
      simp only [eq,S,mem_sdiff,mem_univ,mem_insert]
      tauto
    rw [beq]
    by_cases small : S.card ≤ 2
    · exact h.robust S small
    have sz : S.card = 3 := by
      have a := card_insert_le y (insert z H)
      have b := card_insert_le z H
      unfold S at *
      omega
    have uv : Fintype.card V = 8 := by
      have a := card_insert_le y (insert z H)
      have b := card_insert_le z H
      unfold S at sz
      obtain ⟨i,m⟩ := card_pos.mp (show 0 < H.card by omega)
      exact (bound _ m).2
    have size (U : Finset V) (u : U ⊆ univ \ S) (a : U.Nonempty) (cl : closed G (univ \ S) U) :
        3 ≤ U.card := by
      obtain ⟨v,m⟩ := a
      have vS := (mem_sdiff.mp (u m)).2
      have vb := full (mem_sdiff.mpr ⟨mem_univ v,fun b => vS (mem_insert_of_mem (mem_insert_of_mem b))⟩)
      have sub : G.neighborFinset v ⊆ U.erase v ∪ S := by
        intro b bm
        have ad := (G.mem_neighborFinset _ _).mp bm
        by_cases i : b ∈ S
        · exact mem_union_right _ i
        exact mem_union_left _ (mem_erase.mpr ⟨ad.ne.symm,cl _ m _ (mem_sdiff.mpr ⟨mem_univ _,i⟩) ad⟩)
      have l := (card_le_card sub).trans (card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree,r.low _ vb,card_erase_of_mem m,sz] at l
      omega
    intro U u a cl
    by_contra bad
    have t := size U u a cl
    have l := size _ sdiff_subset (sdiff_nonempty.mpr bad) (both cl)
    rw [card_sdiff_of_subset u,card_sdiff_of_subset (subset_univ _),card_univ,uv,sz] at l
    omega
  obtain ⟨i,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (H.image c).card < (univ : Finset (Fin 5)).card by
      have u := card_image_le (f:=c) (s:=H); simp; omega)
  have yh := disjoint_left.mp r.dis my
  have zh := disjoint_left.mp r.dis mz
  have p := put (x:=z) (i:=i) r.pc zh (fun b m _ a => miss (mem_image.mpr ⟨b,m,a⟩))
  have p' := put (x:=y) (i:=i) p (by simp [ne,yh]) (by
    intro b m a w
    rcases mem_insert.mp m with rfl|k
    · exact no a
    rw [Function.update_of_ne (show b ≠ z by rintro rfl; contradiction)] at w
    exact miss (mem_image.mpr ⟨b,k,w⟩))
  have new := r.extend (show H ⊆ S from fun _ m => mem_insert_of_mem (mem_insert_of_mem m)) p'
    (fun b m => by
      rw [Function.update_of_ne (show b ≠ y by rintro rfl; contradiction),
        Function.update_of_ne (show b ≠ z by rintro rfl; contradiction)]) con
  have xs : x ∈ B \ S := mem_sdiff.mpr ⟨mx,by simp [S,e.ne,d.ne,disjoint_left.mp r.dis mx]⟩
  exact ne ((new.full xs).2 y (by simp [S]) z (by simp [S]) e d (by simp [ne.symm]))


omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma byConnectivity {A : Set V} (p : (G.induce A).Connected)
    (eq : ∀ x, x ∈ A ↔ x ∈ B) : together G B := by
  intro U sub n cl
  obtain ⟨x,m⟩ := n
  intro y hy
  have r := p.preconnected ⟨x,(eq _).mpr (sub m)⟩ ⟨y,(eq _).mpr hy⟩
  obtain ⟨w⟩ := r
  have go {u v : A} (q : (G.induce A).Walk u v) (h : u.val ∈ U) : v.val ∈ U := by
    induction q with
    | nil => exact h
    | cons e _ ih => exact ih (cl _ h _ ((eq _).mp (Subtype.property _)) e)
  exact go w m

lemma reserve (min : ∀ x, 5 ≤ G.degree x) (hn : 8 ≤ Fintype.card V)
    (cap : 2*G.edgeFinset.card ≤ 5*Fintype.card V + 2 ∨
      (Fintype.card V ≤ 11 ∧ G.edgeFinset.card ≤ 3*Fintype.card V - 4))
    (conn : G.Connected)
    (one : ∀ v : V, (G.induce {u | u ≠ v}).Connected)
    (two : ∀ x y : V, x ≠ y → (G.induce {u | u ≠ x ∧ u ≠ y}).Connected)
    (av : ∀ v, (G.induce {u | u ≠ v}).Colorable 5)
    (no : ¬ G.Colorable 5) : False := by
  let T := univ.filter fun x => 6 ≤ G.degree x
  have card (A : Finset V) : 5*A.card + (A ∩ T).card ≤ ∑ i ∈ A, G.degree i := by
    have a : A ∩ T = A.filter (fun x => 6 ≤ G.degree x) := by ext i; simp [T]
    rw [a,card_filter]
    have u : 5*A.card = ∑ _i ∈ A, (5 : ℕ) := by simp [mul_comm]
    rw [u,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := min i
    split <;> omega
  have e := card univ
  rw [card_univ,univ_inter,G.sum_degrees_eq_twice_card_edges] at e
  have sz : T.card ≤ 3 := by omega
  have upper (i) (m : i ∈ T) :
      G.degree i + T.card ≤ 9 ∧ (Fintype.card V ≠ 11 → G.degree i + T.card ≤ 8) := by
      have d := (mem_filter.mp m).2
      have u := card (univ.erase i)
      have t : univ.erase i ∩ T = T.erase i := by ext j; simp
      rw [t,card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ] at u
      have a := sum_erase_add univ (fun i => G.degree i) (mem_univ i)
      rw [G.sum_degrees_eq_twice_card_edges] at a
      have := card_pos.mpr (show T.Nonempty from ⟨i,m⟩)
      omega
  have main : Core G T := by
    refine ⟨hn,sz,?_,fun i m => ⟨(mem_filter.mp m).2,(upper i m).1⟩,
      fun ne i m => (upper i m).2 ne,?_,by intro; omega,?_,av,no⟩
    · intro i m
      have := min i
      simp [T] at m
      omega
    · intro t
      by_contra! huge
      have b : 5 * Fintype.card V + 2*T.card ≤ ∑ i, G.degree i := by
        have v : T.card = ∑ i : V, if i ∈ T then 1 else 0 := by simp
        rw [v,mul_sum]
        rw [show 5 * Fintype.card V = ∑ _i : V, (5 : ℕ) by simp [mul_comm],←sum_add_distrib]
        apply sum_le_sum
        intro i _
        have := min i
        split
        · rename_i m
          have := huge i m
          omega
        · omega
      rw [G.sum_degrees_eq_twice_card_edges] at b
      omega
    · intro S s
      interval_cases he : S.card
      · have z := he
        rw [card_eq_zero.mp z,sdiff_empty]
        intro A a b u
        have t := byConnectivity (G:=G) (B:=univ) (A:=Set.univ)
        have f : (G.induce Set.univ).Connected := by
          exact (G.induceUnivIso).connected_iff.mpr conn
        exact t f (by simp) A a b u
      · have z := he
        obtain ⟨x,rfl⟩ := card_eq_one.mp z
        exact byConnectivity (one x) (by simp)
      · have z := he
        obtain ⟨x,y,m,rfl⟩ := card_eq_two.mp z
        exact byConnectivity (two x y m) (by simp)
  have cz : Fintype.card T ≤ Fintype.card (Fin 5) := by
    rw [Fintype.card_coe,Fintype.card_fin]; omega
  let j := (Function.Embedding.nonempty_of_card_le cz).some
  let f (x : V) : Fin 5 := if hx : x ∈ T then j ⟨x,hx⟩ else 0
  have inj : Set.InjOn f ↑T := by
    intro x hx y hy a
    simp only [f,dif_pos (show x ∈ T from hx),dif_pos (show y ∈ T from hy)] at a
    exact congrArg Subtype.val (j.injective a)
  obtain ⟨B,r⟩ := main.failed (c:=f) (fun x hx y hy a b => a.ne (inj hx hy b))
  exact r.endgame main inj

end Thin

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1.H2 := by
  intro V _ _ F D _ _ hn forest degenerate _ conn one two min _ _ av _ boundary
  by_contra no
  refine Thin.reserve min hn ?_ conn one two av no
  rw [OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.card_edgeFinset_congr (F ⊔ D) (i2:=F.fintypeEdgeSetSup D)]
  rcases boundary with small|large
  · exact .inr ⟨small,OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.edge_bound_union
      F D forest degenerate (by omega)⟩
  · exact .inl large.2.2
