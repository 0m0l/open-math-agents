import OMAStatements.S_mo_88864
import Mathlib

/-!
The uniform bound on the length of monochromatic paths is a separate
quantifier from the dimension. A single finite obstruction can rule out a
specified bound. To rule out a palette on an infinite host one needs such
obstructions for every bound at the same dimension.

Finite test graphs are labelled on natural numbers with only finitely many
nonisolated vertices. A separation coloring is a locally checkable certificate:
vertices at positive distance at most the test scale receive distinct colors.
It lets all the tests share a finite palette even after they are assembled.
-/
-- Credit: @Deldor14
namespace OMA.R_mo_88864_R1
open OMA.S_mo_88864 Filter Finset SimpleGraph
open scoped Classical Topology BigOperators

/-- All edges of a test lie in an initial interval. -/
private structure Test (D s q : ℕ) where
  graph : SimpleGraph ℕ
  order : ℕ
  support : ∀ i j, graph.Adj i j → i < order ∧ j < order
  degree_bound : ∀ v, (graph.neighborSet v).encard ≤ D
  label : ℕ → Fin (q+1)
  separates : ∀ x y, graph.edist x y ≤ s → label x = label y → x = y

private def Step {V : Type} (G : SimpleGraph V) {n m : ℕ} (s : ℕ)
    (p : Fin (m+1) ↪ (Fin n → V)) : Prop :=
  ∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ s

/-- All paths used by a test stay in the finite support interval. -/
private def Forces {D s q : ℕ} (T : Test D s q) (n k B : ℕ) : Prop :=
  ∀ c : (Fin n → ℕ) → Fin k, ∃ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → ℕ)),
    (∀ i j, p i j < T.order) ∧ Step T.graph s p ∧ (∀ i j, c (p i) = c (p j)) ∧ B < m+1

private def Good {V : Type} (G : SimpleGraph V) (n s k B : ℕ) : Prop :=
  ∃ c : (Fin n → V) → Fin k, ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → V)),
    Step G s p → (∀ i j, c (p i) = c (p j)) → m+1 ≤ B

private def Palette {V : Type} (G : SimpleGraph V) (n s : ℕ) : Set ℕ :=
  {k | ∃ B, Good G n s k B}

private lemma count_eq {V : Type} (G : SimpleGraph V) (n s) :
    colorCount G n s = sInf (Palette G n s) := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨c,B,h⟩; exact ⟨B,c,h⟩
  · rintro ⟨B,c,h⟩; exact ⟨c,B,h⟩

/-- Compactness at a fixed bound, retaining uniformity across components. -/
theorem finite_test_iff {V : Type} (G : SimpleGraph V) (n s k B : ℕ) :
    Good G n s k B ↔ ∀ S : Finset (Fin n → V), ∃ c : (Fin n → V) → Fin k,
      ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → V)), (∀ i, p i ∈ S) →
      Step G s p → (∀ i j, c (p i) = c (p j)) → m+1 ≤ B := by
  constructor
  · rintro ⟨c,h⟩ S
    exact ⟨c,fun m p _ => h m p⟩
  · intro localColor
    choose color ok using localColor
    obtain ⟨c,h⟩ := Finset.rado_selection color
    refine ⟨c,?_⟩
    intro m p st mono
    obtain ⟨S,sub,agree⟩ := h (univ.map p)
    have mem (i) : p i ∈ univ.map p := mem_map_of_mem p (mem_univ i)
    exact ok S m p (fun i => sub (mem i)) st
      (fun i j => (agree _ (mem i)).symm.trans ((mono i j).trans (agree _ (mem j))))

private def host (D s q : ℕ) : SimpleGraph (Test D s q × ℕ) where
  Adj x y := x.1 = y.1 ∧ x.1.graph.Adj x.2 y.2
  symm := ⟨by rintro ⟨a,x⟩ ⟨b,y⟩ ⟨rfl,h⟩; exact ⟨rfl,h.symm⟩⟩
  loopless := ⟨fun x h => h.2.ne rfl⟩

private def emptyTest (D s q : ℕ) : Test D s q where
  graph := ⊥
  order := 0
  support := fun _ _ h => False.elim h
  degree_bound := by simp
  label := fun _ => 0
  separates := by
    intro x y le _
    by_contra ne
    simpa [edist_bot_of_ne ne] using le

private lemma host_degree (D s q) (v : Test D s q × ℕ) :
    ((host D s q).neighborSet v).encard ≤ D := by
  let f : (host D s q).neighborSet v → v.1.graph.neighborSet v.2 := fun w => ⟨w.val.2,w.property.2⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (Prod.ext (x.property.1.symm.trans y.property.1) (congrArg Subtype.val eq))
  exact (ENat.card_le_card_of_injective inj).trans (v.1.degree_bound v.2)

private lemma project_walk {D s q} {x y : Test D s q × ℕ}
    (p : (host D s q).Walk x y) : x.1 = y.1 ∧ x.1.graph.edist x.2 y.2 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have eq := e.1
    have ab := e.2
    refine ⟨eq.trans ih.1,?_⟩
    have le : a.1.graph.edist b.2 c.2 ≤ p.length := eq.symm ▸ ih.2
    have tri := a.1.graph.edist_triangle (u:=a.2) (v:=b.2) (w:=c.2)
    rw [edist_eq_one_iff_adj.mpr ab] at tri
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one]
    exact tri.trans (by simpa only [add_comm] using add_le_add_left le 1)

private lemma separates_host {D s q} {x y : Test D s q × ℕ}
    (h : (host D s q).edist x y ≤ s) (same : x.1.label x.2 = y.1.label y.2) : x = y := by
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top ((lt_of_le_of_lt h (ENat.natCast_lt_top _)).ne)
  obtain ⟨eq,le⟩ := project_walk p
  apply Prod.ext eq
  apply x.1.separates _ _ (le.trans (hp ▸ h))
  simpa only [eq] using same

private lemma finite_palette (D s q n : ℕ) : (Palette (host D s q) n s).Nonempty := by
  classical
  let Q := Fin n → Fin (q+1)
  let c (v : Fin n → Test D s q × ℕ) : Fin (Fintype.card Q) := Fintype.equivFin Q (fun i => (v i).1.label (v i).2)
  refine ⟨_,1,c,?_⟩
  intro m p st mono
  by_contra! no
  have hm : 0 < m := by omega
  let i : Fin m := ⟨0,hm⟩
  have eq := (Fintype.equivFin Q).injective (mono i.castSucc i.succ)
  have both : p i.castSucc = p i.succ := by
    funext j
    apply separates_host _ (congrFun eq j)
    exact (single_le_sum (f:=fun a => (host D s q).edist (p i.castSucc a) (p i.succ a))
      (fun _ _ => zero_le) (mem_univ j)).trans (st i)
  have bad := congrArg Fin.val (p.injective both)
  simp [i] at bad

private lemma hom_edist {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (x y) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases top : G.edist x y = ⊤
  · simp [top]
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top top
  simpa only [Walk.length_map,hp] using (p.map f).edist_le

private lemma forced_bad {D s q n k B} {T : Test D s q} (bad : Forces T n k B) :
    ¬ Good (host D s q) n s k B := by
  rintro ⟨c,ok⟩
  let f : T.graph →g host D s q := ⟨fun i => (T,i),fun h => ⟨rfl,h⟩⟩
  let lift : (Fin n → ℕ) ↪ (Fin n → Test D s q × ℕ) :=
    ⟨fun z i => (T,z i),fun x y eq => funext (fun i => congrArg Prod.snd (congrFun eq i))⟩
  obtain ⟨m,p,_,st,mono,long⟩ := bad (fun z => c (lift z))
  apply (Nat.not_lt_of_ge (ok m (p.trans lift) _ mono)) long
  intro i
  exact (sum_le_sum (fun j _ => hom_edist f (p i.castSucc j) (p i.succ j))).trans (st i)

private lemma palette_mono {V : Type} {G : SimpleGraph V} {n s j k B} (jk : j ≤ k)
    (ok : Good G n s j B) : Good G n s k B := by
  obtain ⟨c,h⟩ := ok
  exact ⟨fun z => (c z).castLE jk,fun m p st eq => h m p st (fun i j => Fin.ext (congrArg (fun z : Fin k => z.val) (eq i j)))⟩

private lemma large_count {D s q n k} (h : ∀ B, ∃ T : Test D s q, Forces T n k B) :
    k < colorCount (host D s q) n s := by
  rw [count_eq]
  by_contra! le
  obtain ⟨B,ok⟩ := Nat.sInf_mem (finite_palette D s q n)
  obtain ⟨T,ht⟩ := h B
  exact forced_bad ht (palette_mono le ok)

private def truncateGraph (G : SimpleGraph ℕ) (M : ℕ) : SimpleGraph ℕ where
  Adj x y := G.Adj x y ∧ x < M ∧ y < M
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def balls {V : Type} (near : V → Finset V) : ℕ → V → Finset V
  | 0,v => {v}
  | t+1,v => (near v).biUnion (balls near t)

private lemma balls_bound {V : Type} (near : V → Finset V) {d : ℕ}
    (bd : ∀ v, (near v).card ≤ d) (v : V) (t : ℕ) : (balls near t v).card ≤ d^t := by
  induction t generalizing v with
  | zero => simp [balls]
  | succ t ih =>
    calc
      _ ≤ ∑ w ∈ near v, (balls near t w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ near v, d^t := sum_le_sum (fun w _ => ih w)
      _ ≤ d^(t+1) := by simpa [pow_succ,mul_comm] using Nat.mul_le_mul_right (d^t) (bd v)

private lemma walks_in_balls {V : Type} {G : SimpleGraph V} (near : V → Finset V)
    (self : ∀ v, v ∈ near v) (next : ∀ x y, G.Adj x y → y ∈ near x)
    {x y : V} (p : G.Walk x y) (t : ℕ) (len : p.length ≤ t) : y ∈ balls near t x := by
  induction t generalizing x y with
  | zero =>
    have h : p.length = 0 := by omega
    obtain rfl := p.eq_of_length_eq_zero h
    simp [balls]
  | succ t ih =>
    cases p with
    | nil => exact mem_biUnion.mpr ⟨_,self _,ih (.nil) (Nat.zero_le _)⟩
    | cons h w => exact mem_biUnion.mpr ⟨_,next _ _ h,ih w (by simpa using len)⟩

/-- A graph of degree at most D has a finite separation palette shared by all
graphs with the same bound. Greedy coloring on finite sets uses (D+1)^s+1
colors; compactness gives the same bound on an infinite host. -/
theorem separation_palette {V : Type} (G : SimpleGraph V) (D s : ℕ)
    (bd : ∀ v, (G.neighborSet v).encard ≤ D) :
    ∃ c : V → Fin ((D+1)^s+1), ∀ x y, G.edist x y ≤ s → c x = c y → x = y := by
  classical
  have fin (v) : (G.neighborSet v).Finite :=
    Set.encard_lt_top_iff.mp ((bd v).trans_lt (ENat.natCast_lt_top D))
  let near (v : V) := insert v (fin v).toFinset
  have card (v) : (near v).card ≤ D+1 := by
    have le := bd v
    rw [(fin v).encard_eq_coe_toFinset_card] at le
    have h : (fin v).toFinset.card ≤ D := by exact_mod_cast le
    exact (card_insert_le ..).trans (by omega)
  let A (v) := balls near s v
  have in_ball {v w} (h : G.edist v w ≤ s) : w ∈ A v := by
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top ((lt_of_le_of_lt h (ENat.natCast_lt_top _)).ne)
    have len : p.length ≤ s := by exact_mod_cast hp ▸ h
    exact walks_in_balls near (fun v => mem_insert_self ..)
      (fun x y e => mem_insert_of_mem ((fin x).mem_toFinset.mpr e)) p s len
  let C := Fin ((D+1)^s+1)
  have localColor (S : Finset V) : ∃ c : V → C, ∀ x ∈ S, ∀ y ∈ S,
      G.edist x y ≤ s → c x = c y → x = y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert v S fresh ih =>
      obtain ⟨c,ok⟩ := ih
      have small : ((A v).image c).card < (univ : Finset C).card := by
        simpa [C] using Nat.lt_succ_of_le ((card_image_le).trans (balls_bound near card v s) :
          ((A v).image c).card ≤ (D+1)^s)
      obtain ⟨col,_,new⟩ := exists_mem_notMem_of_card_lt_card small
      let g (x) := if x = v then col else c x
      refine ⟨g,?_⟩
      intro x hx y hy d eq
      by_cases xv : x = v <;> by_cases yv : y = v
      · exact xv.trans yv.symm
      · subst x
        exact (new ((by simpa [g,yv] using eq : col = c y) ▸ mem_image_of_mem c (in_ball d))).elim
      · subst y
        have d' : G.edist v x ≤ s := by rwa [edist_comm]
        exact (new ((by simpa [g,xv] using eq.symm : col = c x) ▸ mem_image_of_mem c (in_ball d'))).elim
      · exact ok x ((mem_insert.mp hx).resolve_left xv) y ((mem_insert.mp hy).resolve_left yv) d
          (by simpa [g,xv,yv] using eq)
  choose c ok using localColor
  obtain ⟨color,agree⟩ := Finset.rado_selection c
  refine ⟨color,?_⟩
  intro x y le eq
  obtain ⟨T,sub,same⟩ := agree {x,y}
  have xmem : x ∈ ({x,y} : Finset V) := by simp
  have ymem : y ∈ ({x,y} : Finset V) := by simp
  exact ok T x (sub xmem) y (sub ymem) le ((same _ xmem).symm.trans (eq.trans (same _ ymem)))

private lemma finite_routes {V : Type} (G : SimpleGraph V) (A : Finset V) :
    ∃ U : Finset V, A ⊆ U ∧ ∀ x ∈ A, ∀ y ∈ A, G.edist x y ≠ ⊤ →
    ∃ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y ∧ ∀ z ∈ p.support, z ∈ U := by
  classical
  have one (xy : V × V) : ∃ T : Finset V, G.edist xy.1 xy.2 ≠ ⊤ →
      ∃ p : G.Walk xy.1 xy.2, (p.length : ℕ∞) = G.edist xy.1 xy.2 ∧ ∀ z ∈ p.support, z ∈ T := by
    by_cases h : G.edist xy.1 xy.2 = ⊤
    · exact ⟨∅,fun no => (no h).elim⟩
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top h
    exact ⟨p.support.toFinset,fun _ => ⟨p,hp,fun _ hz => List.mem_toFinset.mpr hz⟩⟩
  choose T ok using one
  refine ⟨A ∪ (A ×ˢ A).biUnion T,subset_union_left,?_⟩
  intro x hx y hy reachable
  obtain ⟨p,hp,inside⟩ := ok (x,y) reachable
  exact ⟨p,hp,fun z hz => mem_union_right _ (mem_biUnion.mpr
    ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,inside z hz⟩)⟩

/-- Finite witness transfer with no countability or precoloring assumption on
the original vertex type. The test palette size depends only on D and s. -/
theorem finite_witness_any {V : Type} [Nonempty V] {D s n k B : ℕ} (G : SimpleGraph V)
    (bd : ∀ v, (G.neighborSet v).encard ≤ D) (fails : ¬ Good G n s k B) :
    ∃ T : Test D s ((D+1)^s), Forces T n k B := by
  classical
  rw [finite_test_iff] at fails
  push Not at fails
  obtain ⟨S,hard⟩ := fails
  let A := S.biUnion (fun x => univ.image x)
  have coord {x : Fin n → V} (hx : x ∈ S) (i) : x i ∈ A :=
    mem_biUnion.mpr ⟨x,hx,mem_image_of_mem x (mem_univ i)⟩
  obtain ⟨U,au,routes⟩ := finite_routes G A
  let M := Fintype.card U
  let e : U ≃ Fin M := Fintype.equivFin U
  let put (v : V) := if h : v ∈ U then (e ⟨v,h⟩).val else M
  let get (i : ℕ) := if h : i < M then (e.symm ⟨i,h⟩).val else Classical.arbitrary V
  have less {v} (h : v ∈ U) : put v < M := by simpa [put,h] using (e ⟨v,h⟩).isLt
  have back {v} (h : v ∈ U) : get (put v) = v := by simp [get,put,h]
  have forth {i} (h : i < M) : put (get i) = i := by simp [get,put,h]
  let J := truncateGraph (G.comap get) M
  have dj (v) : (J.neighborSet v).encard ≤ D := by
    let f : J.neighborSet v → G.neighborSet (get v) := fun j => ⟨get j.val,j.property.1⟩
    have inj : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      exact (forth i.property.2.2).symm.trans ((congrArg put (congrArg Subtype.val eq)).trans
        (forth j.property.2.2))
    exact (ENat.card_le_card_of_injective inj).trans (bd _)
  let f : G.induce (↑U : Set V) →g J := ⟨fun v => put v.1,by
    intro x y h
    change G.Adj x.val y.val at h
    exact ⟨by simpa only [comap_adj,back x.property,back y.property] using h,less x.property,less y.property⟩⟩
  have metric {x y : V} (hx : x ∈ A) (hy : y ∈ A) : J.edist (put x) (put y) ≤ G.edist x y := by
    by_cases top : G.edist x y = ⊤
    · simp [top]
    obtain ⟨p,hp,inside⟩ := routes x hx y hy top
    let w := p.induce (↑U : Set V) inside
    have len : w.length = p.length := by
      have l := w.length_support
      simp only [w,Walk.support_induce,List.length_attachWith,Walk.length_support] at l
      dsimp [w]
      omega
    exact (w.map f).edist_le.trans_eq (by simpa [Walk.length_map,len] using hp)
  obtain ⟨label,separation⟩ := separation_palette J D s dj
  let T : Test D s ((D+1)^s) := ⟨J,M,fun _ _ h => h.2,dj,label,separation⟩
  refine ⟨T,?_⟩
  intro c
  obtain ⟨m,p,inside,steps,mono,long⟩ := hard (fun z => c (put ∘ z))
  let p' : Fin (m+1) ↪ (Fin n → ℕ) := ⟨fun i => put ∘ p i,by
    intro i j eq
    apply p.injective
    funext w
    have h := congrArg get (congrFun eq w)
    change get (put (p i w)) = get (put (p j w)) at h
    simpa only [back (au (coord (inside i) w)),back (au (coord (inside j) w))] using h⟩
  exact ⟨m,p',fun i j => less (au (coord (inside i) j)),fun i =>
    (sum_le_sum (fun j _ => metric (coord (inside i.castSucc) j) (coord (inside i.succ) j))).trans (steps i),
    mono,long⟩

/-- A single disjoint-union host suffices at each degree bound and scale. -/
theorem universal_all {V : Type} [Nonempty V] (G : SimpleGraph V) (D s n : ℕ)
    (bd : ∀ v, (G.neighborSet v).encard ≤ D) :
    colorCount G n s ≤ colorCount (host D s ((D+1)^s)) n s := by
  rw [count_eq,count_eq]
  obtain ⟨B,hB⟩ := Nat.sInf_mem (finite_palette D s ((D+1)^s) n)
  apply Nat.sInf_le
  refine ⟨B,?_⟩
  by_contra no
  obtain ⟨T,ht⟩ := finite_witness_any G bd no
  exact forced_bad ht hB

/-- A binary layer with one live coordinate in each of r blocks of width t.
Its t^r points have pairwise distance at most 2r in the Cartesian power. -/
theorem binary_layers {V : Type} {G : SimpleGraph V} {a b : V} (ab : G.Adj a b)
    (r t k B : ℕ) (large : k * B < t^r) :
    ¬ Good G (r*t) (2*r) k B := by
  classical
  let idx : Fin r × Fin t ≃ Fin (r*t) := finProdFinEquiv
  let word (x : Fin r → Fin t) (j : Fin (r*t)) := if (idx.symm j).2 = x (idx.symm j).1 then b else a
  have inj : Function.Injective word := by
    intro x y eq
    funext i
    by_contra neq
    have := congrFun eq (idx (i,x i))
    simpa [word,neq,ab.ne.symm] using this
  have close (x y : Fin r → Fin t) : powerDist G (word x) (word y) ≤ (2*r : ℕ) := by
    let dist (j : Fin (r*t)) := G.edist (word x j) (word y j)
    change ∑ j, dist j ≤ _
    rw [← idx.sum_comp dist,Fintype.sum_prod_type]
    have bound (i : Fin r) : ∑ j : Fin t, dist (idx (i,j)) ≤ 2 := by
      calc
        _ ≤ ∑ j : Fin t, ((if j = x i then 1 else 0 : ℕ∞) + (if j = y i then 1 else 0)) := by
          apply sum_le_sum
          intro j _
          simp only [dist,word,Equiv.symm_apply_apply]
          split_ifs <;> simp [edist_eq_one_iff_adj.mpr ab,edist_eq_one_iff_adj.mpr ab.symm]
        _ = _ := by simp [sum_add_distrib]; rfl
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => bound i)
  rintro ⟨c,ok⟩
  let X := Fin r → Fin t
  let fib (j : Fin k) := univ.filter (fun x : X => c (word x) = j)
  have ex : ∃ j, B < (fib j).card := by
    by_contra! no
    have tot : (univ : Finset X).card = ∑ j, (fib j).card :=
      card_eq_sum_card_fiberwise (f:=fun x : X => c (word x)) (t:=univ) (fun _ _ => mem_univ _)
    have h := sum_le_sum (s:=univ) (fun j _ => no j)
    rw [← tot] at h
    simp [X] at h
    omega
  obtain ⟨j,hj⟩ := ex
  let f := (Fintype.equivFin (fib j)).symm
  let pick : Fin (B+1) ↪ (fib j) := (Fin.castLEEmb (by simpa using hj : B+1 ≤ Fintype.card (fib j))).trans f.toEmbedding
  let p : Fin (B+1) ↪ (Fin (r*t) → V) := (pick.trans (Function.Embedding.subtype _)).trans ⟨word,inj⟩
  have mono (i) : c (p i) = j := (mem_filter.mp (pick i).property).2
  have h := ok B p (fun i => close _ _) (fun i l => (mono i).trans (mono l).symm)
  omega

private def FiniteTest (D s q n k B : ℕ) : Prop :=
  ∃ (M : ℕ) (G : SimpleGraph ℕ) (l : ℕ → Fin (q+1)),
    (∀ i j, G.Adj i j → i < M ∧ j < M) ∧ (∀ i, (G.neighborSet i).encard ≤ D) ∧
    (∀ i j, G.edist i j ≤ s → l i = l j → i = j) ∧
    ∀ c : (Fin n → ℕ) → Fin k, ∃ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → ℕ)),
      (∀ i j, p i j < M) ∧ (∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ s) ∧
      (∀ i j, c (p i) = c (p j)) ∧ B < m+1

private theorem package_test {D s q n k B : ℕ} :
    FiniteTest D s q n k B ↔ ∃ T : Test D s q, Forces T n k B := by
  constructor
  · rintro ⟨M,G,l,supp,deg,sep,h⟩
    exact ⟨⟨G,M,supp,deg,l,sep⟩,h⟩
  · rintro ⟨T,h⟩
    exact ⟨T.order,T.graph,T.label,T.support,T.degree_bound,T.separates,h⟩

/-- Finite-size stage. A polynomial palette must fail even when the allowed
path length is exponential in the dimension. The degree, scale and size of
the separation palette are fixed once and for all. -/
def H1 : Prop :=
  let test := fun (D s q n k B : ℕ) => ∃ (M : ℕ) (G : SimpleGraph ℕ) (l : ℕ → Fin (q+1)),
    (∀ i j, G.Adj i j → i < M ∧ j < M) ∧ (∀ i, (G.neighborSet i).encard ≤ D) ∧
    (∀ i j, G.edist i j ≤ s → l i = l j → i = j) ∧
    ∀ c : (Fin n → ℕ) → Fin k, ∃ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → ℕ)),
      (∀ i j, p i j < M) ∧ (∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ s) ∧
      (∀ i j, c (p i) = c (p j)) ∧ B < m+1
  ∃ (D s q : ℕ) (a : ℝ), 0 < s ∧ 0 < a ∧
  ∀ᶠ n : ℕ in atTop, test D s q n ⌊(n:ℝ)^a⌋₊ (2^n)

/-- Amplification stage. A finite test that reaches the exponential threshold
should yield tests for arbitrarily large length bounds at the same dimension.
A smaller positive palette exponent or larger fixed structural constants suffice. -/
def H2 : Prop :=
  let test := fun (D s q n k B : ℕ) => ∃ (M : ℕ) (G : SimpleGraph ℕ) (l : ℕ → Fin (q+1)),
    (∀ i j, G.Adj i j → i < M ∧ j < M) ∧ (∀ i, (G.neighborSet i).encard ≤ D) ∧
    (∀ i j, G.edist i j ≤ s → l i = l j → i = j) ∧
    ∀ c : (Fin n → ℕ) → Fin k, ∃ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → ℕ)),
      (∀ i j, p i j < M) ∧ (∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ s) ∧
      (∀ i j, c (p i) = c (p j)) ∧ B < m+1
  ∀ (D s q : ℕ) (a : ℝ), 0 < s → 0 < a →
  ∃ (D' s' q' : ℕ) (b : ℝ), 0 < s' ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    test D s q n ⌊(n:ℝ)^a⌋₊ (2^n) →
    ∀ B, test D' s' q' n ⌊(n:ℝ)^b⌋₊ B

/-- The two finite stages are both necessary. In particular the exponential
cutoff in the first stage imposes no extra assumption on a positive answer. -/
theorem stages_necessary (yes : type_of% @OMA.S_mo_88864.main) : H1 ∧ H2 := by
  obtain ⟨V,inf,G,D,s,a,bd,hs,ha,lim⟩ := yes
  let _ : Infinite V := inf
  have all : ∀ᶠ n : ℕ in atTop, ∀ B, ∃ T : Test D s ((D+1)^s),
      Forces T n ⌊(n:ℝ)^a⌋₊ B := by
    filter_upwards [lim.eventually_gt_atTop 1,eventually_gt_atTop 0] with n big pos
    have np : 0 < (n:ℝ) := by exact_mod_cast pos
    have low : (n:ℝ)^a < colorCount G n s := by
      simpa using (lt_div_iff₀ (Real.rpow_pos_of_pos np a)).mp big
    intro B
    apply finite_witness_any G bd
    intro colored
    have few : colorCount G n s ≤ ⌊(n:ℝ)^a⌋₊ := by
      rw [count_eq]
      exact Nat.sInf_le ⟨B,colored⟩
    exact low.not_ge ((by exact_mod_cast few : (colorCount G n s:ℝ) ≤ (⌊(n:ℝ)^a⌋₊:ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg np.le _)))
  refine ⟨⟨D,s,(D+1)^s,a,hs,ha,all.mono (fun n h => package_test.mpr (h (2^n)))⟩,?_⟩
  intro _ _ _ _ _ _
  exact ⟨D,s,(D+1)^s,a,hs,ha,all.mono (fun _ h _ B => package_test.mpr (h B))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_88864.main := by
  rintro ⟨D,s,q,a,hs,ha,finiteTest⟩ amplify
  obtain ⟨D',s',q',b,hs',hb,strong⟩ := amplify D s q a hs ha
  let W := Test D' s' q' × ℕ
  let e : ℕ ↪ W := ⟨fun i => (emptyTest D' s' q',i),fun _ _ eq => congrArg Prod.snd eq⟩
  let _ : Infinite W := Infinite.of_injective e e.injective
  refine ⟨W,inferInstance,host D' s' q',D',s',b/2,host_degree D' s' q',hs',by positivity,?_⟩
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(b/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < b/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' atTop _ lim
  filter_upwards [finiteTest,strong,eventually_gt_atTop 0] with n small big positive
  have count := large_count (fun B => package_test.mp (big small B))
  have bound : (n:ℝ)^b ≤ (colorCount (host D' s' q') n s' : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast count)
  have np : 0 < (n:ℝ) := by exact_mod_cast positive
  apply (le_div_iff₀ (Real.rpow_pos_of_pos np _)).mpr
  rw [← Real.rpow_add np,show b/2 + b/2 = b by ring]
  exact bound

end OMA.R_mo_88864_R1
