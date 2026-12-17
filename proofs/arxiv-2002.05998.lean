/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 4d763b02b6bf679cf47cb694804605645945a21e).
Proof from @MattGaiser (PR #185597, commit 431c705a27311ea51254bb437a2bb73153c16f7d).
Source: https://github.com/MattGaiser/open-math-agents/blob/431c705a27311ea51254bb437a2bb73153c16f7d/proofs/arxiv-2002.05998.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2002_05998

/-!
The general representation uses two families of grid paths. The zigzags create
rectangular grids of crossings. The staircases have one designated contact
on every straight run. In a monotone representation the first and last shared
edges of these contacts charge to bends, endpoints and uniquely specified
crossings. Their number exceeds that capacity at both four and six bends.
-/

namespace X1EPG
open OMA.S_arxiv_2002_05998

abbrev P := Pt

def east : P := (1,0)
def north : P := (0,1)
def west : P := (-1,0)
def south : P := (0,-1)

def trail (x : P) : List P → List P
  | [] => [x]
  | d :: ds => x :: trail (x+d) ds

def de (x : P) : List P → List (P × P)
  | [] => []
  | d :: ds => (x,d) :: de (x+d) ds

theorem trail_length (x : P) (ds : List P) : (trail x ds).length = ds.length + 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp [trail,ih]

theorem trail_steps (x : P) (ds : List P) : steps (trail x ds) = ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp [steps,trail]
    | cons v vs =>
      change (x + d - x) :: steps (trail (x+d) (v::vs)) = _
      rw [add_sub_cancel_left, ih]

theorem trail_uEdges (x : P) (ds : List P) :
    gridEdges (trail x ds) = (de x ds).map (fun e => s(e.1,e.1+e.2)) := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => rfl
    | cons v vs =>
      change _ :: gridEdges (trail (x+d) (v::vs)) = _ :: _
      rw [ih]

theorem de_append (x : P) (a b : List P) : de x (a ++ b) = de x a ++ de (x + a.sum) b := by
  induction a generalizing x with
  | nil => simp [de]
  | cons a as ih => simp [de,ih,add_assoc]

theorem recover (x : P) (xs : List P) : trail x (steps (x::xs)) = x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change x :: trail (x + (y-x)) (steps (y::ys)) = _
    rw [add_sub_cancel,ih]

def turns (ds : List P) : ℕ := (ds.zip ds.tail).countP (fun p => p.1 != p.2)

theorem bends_trail (x : P) (ds : List P) : bends (trail x ds) = turns ds := by
  simp [bends,turns,trail_steps]

theorem turns_two (u v : P) (ds : List P) :
    turns (u::v::ds) = (if u=v then 0 else 1) + turns (v::ds) := by
  by_cases h : u=v <;> simp [turns,h,Nat.add_comm]

def lineKey (e : P × P) : Bool × ℤ := if e.2 = east then (false,e.1.2) else (true,e.1.1)

def lev (p : P) : ℤ := p.1+p.2

def asc (d : P) : Prop := d=east ∨ d=north

theorem lev_add (x d : P) (h : asc d) : lev (x+d) = lev x + 1 := by
  rcases h with rfl|rfl <;> simp [lev,east,north] <;> omega

theorem line_next (x d : P) (h : asc d) : lineKey (x+d,d) = lineKey (x,d) := by
  rcases h with rfl|rfl <;> simp [lineKey,east,north]

theorem step_ne_reverse {x y d e : P} (hd : asc d) (he : asc e)
    (h : s(x,x+d) = s(y,y+e)) : x=y ∧ d=e := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl,hh⟩ | ⟨h1,h2⟩
  · exact ⟨rfl,add_left_cancel hh⟩
  · have ha := lev_add x d hd
    have hb := lev_add y e he
    rw [h2] at ha
    rw [←h1] at hb
    omega

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

abbrev Edge := P × P

def node (e : Edge) (s : Bool) : P := if s then e.1+e.2 else e.1

def neighbor (e : Edge) (s : Bool) : Edge :=
  if s then (e.1+e.2,e.2) else (e.1-e.2,e.2)

def along (e : Edge) : ℤ := if e.2 = east then e.1.1 else e.1.2

structure Wire (k : ℕ) where
  edges : Finset Edge
  up : ∀ e ∈ edges, asc e.2
  node_inj : ∀ e ∈ edges, ∀ f ∈ edges, ∀ s, node e s = node f s → e = f
  along_inj : ∀ e ∈ edges, ∀ f ∈ edges, e.2=f.2 → along e=along f → e=f
  line : Edge → Fin (k+1)
  line_eq : ∀ e ∈ edges, ∀ f ∈ edges, line e=line f → lineKey e=lineKey f
  joint : P → Fin (k+2)
  joint_eq : ∀ e ∈ edges, ∀ f ∈ edges, ∀ s t, neighbor e s ∉ edges →
    neighbor f t ∉ edges → joint (node e s)=joint (node f t) → node e s=node f t

private theorem pick_edge {k : ℕ} (a b : Wire k) (h : ∃ e ∈ a.edges, e ∈ b.edges) (s : Bool) :
    ∃ e ∈ a.edges, e ∈ b.edges ∧ ¬ (neighbor e s ∈ a.edges ∧ neighbor e s ∈ b.edges) := by
  classical
  let u := a.edges ∩ b.edges
  obtain ⟨e,he,hb⟩ := h
  have hn : u.Nonempty := ⟨e,Finset.mem_inter.mpr ⟨he,hb⟩⟩
  cases s with
  | false =>
    obtain ⟨v,hv,hm⟩ := u.exists_min_image (fun w => lev w.1) hn
    obtain ⟨ha,hb'⟩ := Finset.mem_inter.mp hv
    refine ⟨v,ha,hb',fun hh => ?_⟩
    have hh' := hm _ (Finset.mem_inter.mpr hh)
    have ht := lev_add (v.1-v.2) v.2 (a.up v ha)
    rw [sub_add_cancel] at ht
    change lev v.1 ≤ lev (v.1-v.2) at hh'
    omega
  | true =>
    obtain ⟨v,hv,hm⟩ := u.exists_max_image (fun w => lev w.1) hn
    obtain ⟨ha,hb'⟩ := Finset.mem_inter.mp hv
    refine ⟨v,ha,hb',fun hh => ?_⟩
    have hh' := hm _ (Finset.mem_inter.mpr hh)
    have ht := lev_add v.1 v.2 (a.up v ha)
    change lev (v.1+v.2) ≤ lev v.1 at hh'
    omega

abbrev Token (B : Type) (k : ℕ) := B × Fin (k+1) × Bool

def tokSide {B k} (t : Token B k) := t.2.2

structure Incidences {A B : Type} (k : ℕ) (a : A → Wire k) (b : B → Wire k) where
  owner : B → Fin (k+1) → A
  inj : ∀ y, Function.Injective (owner y)
  disjA : ∀ x x' e, e ∈ (a x).edges → e ∈ (a x').edges → x=x'
  disjB : ∀ y y' e, e ∈ (b y).edges → e ∈ (b y').edges → y=y'
  edge : Token B k → Edge
  memA : ∀ t, edge t ∈ (a (owner t.1 t.2.1)).edges
  memB : ∀ t, edge t ∈ (b t.1).edges
  extremal : ∀ t, ¬ (neighbor (edge t) (tokSide t) ∈ (a (owner t.1 t.2.1)).edges ∧
    neighbor (edge t) (tokSide t) ∈ (b t.1).edges)

namespace Incidences
variable {A B : Type} {k : ℕ} {a : A → Wire k} {b : B → Wire k}
variable (H : Incidences k a b)

abbrev who (t : Token B k) := H.owner t.1 t.2.1
abbrev whereAt (t : Token B k) := node (H.edge t) (tokSide t)
def atA (t : Token B k) := neighbor (H.edge t) (tokSide t) ∉ (a (H.who t)).edges

theorem btip {t : Token B k} (ht : ¬ H.atA t) : neighbor (H.edge t) (tokSide t) ∉ (b t.1).edges := by
  classical
  exact fun hb => H.extremal t ⟨not_not.mp ht,hb⟩

theorem identify {t u : Token B k} (hy : t.1=u.1) (hs : tokSide t=tokSide u)
    (he : H.edge t=H.edge u) : t=u := by
  have hw := H.disjA _ _ _ (he ▸ H.memA t) (H.memA u)
  rcases t with ⟨y,i,s⟩; rcases u with ⟨z,j,r⟩
  change y=z at hy
  change s=r at hs
  subst z; subst r
  have hij : i=j := H.inj y hw
  subst j; rfl

theorem bident {t u : Token B k} (hy : t.1=u.1) (hs : tokSide t=tokSide u)
    (hp : H.whereAt t=H.whereAt u) : t=u := by
  apply H.identify hy hs
  apply (b u.1).node_inj _ (hy ▸ H.memB t) _ (H.memB u) (tokSide u)
  simpa only [whereAt,hs] using hp

def aSlot (t : Token B k) : A × Fin (k+2) × Bool :=
  (H.who t,(a (H.who t)).joint (H.whereAt t),tokSide t)

def bSlot (t : Token B k) : B × Fin (k+2) := (t.1,(b t.1).joint (H.whereAt t))

theorem aSlot_inj {t u : Token B k} (ht : H.atA t) (hu : H.atA u) (h : H.aSlot t=H.aSlot u) : t=u := by
  have w : H.who t=H.who u := congrArg Prod.fst h
  have j := congrArg (fun z : A × Fin (k+2) × Bool => z.2.1) h
  have s : tokSide t=tokSide u := congrArg (fun z : A × Fin (k+2) × Bool => z.2.2) h
  change (a (H.who t)).joint _ = (a (H.who u)).joint _ at j
  rw [w] at j
  have tA : H.edge t ∈ (a (H.who u)).edges := w ▸ H.memA t
  have tt : neighbor (H.edge t) (tokSide t) ∉ (a (H.who u)).edges := w ▸ ht
  have hp := (a (H.who u)).joint_eq _ tA _ (H.memA u) _ _ tt hu j
  rw [s] at hp
  have he := (a (H.who u)).node_inj _ tA _ (H.memA u) _ hp
  exact H.identify (H.disjB _ _ _ (he ▸ H.memB t) (H.memB u)) s he

theorem bSlot_point {t u : Token B k} (ht : ¬ H.atA t) (hu : ¬ H.atA u)
    (h : H.bSlot t=H.bSlot u) : t.1=u.1 ∧ H.whereAt t=H.whereAt u := by
  have w : t.1=u.1 := congrArg (fun z : B × Fin (k+2) => z.1) h
  have j := congrArg Prod.snd h
  change (b t.1).joint _ = (b u.1).joint _ at j
  rw [w] at j
  exact ⟨w,(b u.1).joint_eq _ (w ▸ H.memB t) _ (H.memB u) _ _ (w ▸ H.btip ht) (H.btip hu) j⟩

def paired (t u : Token B k) := tokSide t=false ∧ tokSide u=true ∧
  ¬ H.atA u ∧ u.1=t.1 ∧ H.whereAt u=H.whereAt t

def extra (t : Token B k) := ∃ u, H.paired t u

theorem single_inj {t u : Token B k} (ht : ¬ H.atA t) (hu : ¬ H.atA u)
    (et : ¬ H.extra t) (eu : ¬ H.extra u) (h : H.bSlot t=H.bSlot u) : t=u := by
  obtain ⟨w,p⟩ := H.bSlot_point ht hu h
  apply H.bident w _ p
  cases st : tokSide t <;> cases su : tokSide u
  · rfl
  · exact (et ⟨u,st,su,hu,w.symm,p.symm⟩).elim
  · exact (eu ⟨t,su,st,ht,w,p⟩).elim
  · rfl

theorem different {t u : Token B k} (ht : ¬ H.atA t) (h : H.paired t u) :
    (H.edge t).2 ≠ (H.edge u).2 := by
  intro he
  obtain ⟨st,su,_,w,p⟩ := h
  change node _ _ = node _ _ at p
  simp only [st,su,node,ite_true,ite_false,Bool.false_eq_true] at p
  have hn : neighbor (H.edge t) (tokSide t) = H.edge u := by
    apply Prod.ext
    · simp [neighbor,st,←p,he]
    · simp [neighbor,st,he]
  exact H.btip ht (hn ▸ w ▸ H.memB u)

private theorem perpendicular {e f : Edge} (he : asc e.2) (hf : asc f.2) (hn : e.2≠f.2)
    (hp : f.1+f.2=e.1) : f.2=(if (lineKey e).1 then east else north) ∧ along f+1=(lineKey e).2 := by
  rcases e with ⟨p,d⟩; rcases f with ⟨q,v⟩
  change asc d at he; change asc v at hf
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact (hn rfl).elim
  · have hy : q.2+1=p.2 := congrArg Prod.snd hp
    simpa [lineKey,along,east,north] using hy
  · have hx : q.1+1=p.1 := congrArg Prod.fst hp
    simpa [lineKey,along,east,north] using hx
  · exact (hn rfl).elim

private theorem axis_cross {e f e' f' : Edge}
    (he : asc e.2) (hf : asc f.2) (he' : asc e'.2) (hf' : asc f'.2)
    (hen : e.2 ≠ f.2) (hen' : e'.2 ≠ f'.2) (hk : lineKey e = lineKey e')
    (hp : f.1+f.2=e.1) (hp' : f'.1+f'.2=e'.1) : f.2=f'.2 ∧ along f=along f' := by
  obtain ⟨d,q⟩ := perpendicular he hf hen hp
  obtain ⟨d',q'⟩ := perpendicular he' hf' hen' hp'
  rw [hk] at d q
  exact ⟨d.trans d'.symm,by omega⟩

def crossSlot (t u : Token B k) : A × A × Fin (k+1) :=
  (H.who t,H.who u,(a (H.who t)).line (H.edge t))

theorem cross_inj {t u t' u' : Token B k} (ht : ¬ H.atA t) (ht' : ¬ H.atA t')
    (p : H.paired t u) (p' : H.paired t' u') (eq : H.crossSlot t u = H.crossSlot t' u') : t=t' := by
  have w : H.who t=H.who t' := congrArg Prod.fst eq
  have v : H.who u=H.who u' := congrArg (fun z : A × A × Fin (k+1) => z.2.1) eq
  have l := congrArg (fun z : A × A × Fin (k+1) => z.2.2) eq
  change (a (H.who t)).line _ = (a (H.who t')).line _ at l
  rw [w] at l
  have li := (a (H.who t')).line_eq _ (w ▸ H.memA t) _ (H.memA t') l
  have pot : (H.edge u).1+(H.edge u).2=(H.edge t).1 := by
    simpa [whereAt,node,p.1,p.2.1] using p.2.2.2.2
  have pot' : (H.edge u').1+(H.edge u').2=(H.edge t').1 := by
    simpa [whereAt,node,p'.1,p'.2.1] using p'.2.2.2.2
  obtain ⟨d,h⟩ := axis_cross ((a _).up _ (H.memA t)) ((a _).up _ (H.memA u))
    ((a _).up _ (H.memA t')) ((a _).up _ (H.memA u'))
    (H.different ht p) (H.different ht' p') li pot pot'
  have he := (a (H.who u')).along_inj _ (v ▸ H.memA u) _ (H.memA u') d h
  have hB := H.disjB _ _ _ (he ▸ H.memB u) (H.memB u')
  have wt := p.2.2.2.1.symm.trans (hB.trans p'.2.2.2.1)
  apply H.bident wt (p.1.trans p'.1.symm)
  simp only [whereAt,node,p.1,p'.1,Bool.false_eq_true,ite_false]
  rw [←pot,←pot',he]

end Incidences
end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

def track (x : P) (ds : List P) : Finset Edge := (de x ds).toFinset

@[simp] theorem track_nil (x : P) : track x [] = ∅ := rfl
@[simp] theorem track_cons (x d : P) (ds : List P) :
    track x (d::ds) = insert (x,d) (track (x+d) ds) := by simp [track,de]

def upword (ds : List P) := ∀ d ∈ ds, asc d

theorem up_tail {d : P} {ds : List P} (h : upword (d::ds)) : upword ds :=
  fun _ hm => h _ (List.mem_cons_of_mem _ hm)

theorem up_head {d : P} {ds : List P} (h : upword (d::ds)) : asc d := h _ (by simp)

theorem track_up {ds : List P} (h : upword ds) {x : P} {e : Edge} (he : e∈track x ds) : asc e.2 := by
  induction ds generalizing x with
  | nil => simp at he
  | cons d ds ih =>
    rcases Finset.mem_insert.mp (track_cons _ _ _ ▸ he) with rfl | hh
    · exact up_head h
    · exact ih (up_tail h) hh

theorem track_bounds {ds : List P} (h : upword ds) {x : P} {e : Edge}
    (he : e∈track x ds) : x.1≤e.1.1 ∧ x.2≤e.1.2 := by
  induction ds generalizing x with
  | nil => simp at he
  | cons d ds ih =>
    rw [track_cons] at he
    rcases Finset.mem_insert.mp he with rfl | hh
    · exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨h1,h2⟩ := ih (up_tail h) hh
      rcases up_head h with hd|hd <;> subst d <;> simp [east,north] at h1 h2 <;> omega

theorem lev_bound {ds : List P} (h : upword ds) {x : P} {e : Edge}
    (he : e∈track x ds) : lev x≤lev e.1 := by
  obtain ⟨h1,h2⟩ := track_bounds h he
  exact add_le_add h1 h2

theorem time_unique {ds : List P} (h : upword ds) {x : P} {e f : Edge}
    (he : e∈track x ds) (hf : f∈track x ds) (ht : lev e.1=lev f.1) : e=f := by
  induction ds generalizing x with
  | nil => simp at he
  | cons d ds ih =>
    rw [track_cons] at he hf
    rcases Finset.mem_insert.mp he with rfl|he <;> rcases Finset.mem_insert.mp hf with rfl|hf
    · rfl
    · have hb := lev_bound (up_tail h) hf
      have hh := lev_add x d (up_head h)
      change lev x = _ at ht
      omega
    · have hb := lev_bound (up_tail h) he
      have hh := lev_add x d (up_head h)
      change _=lev x at ht
      omega
    · exact ih (up_tail h) he hf

theorem node_unique {ds : List P} (h : upword ds) {x : P} {e f : Edge}
    (he : e∈track x ds) (hf : f∈track x ds) (s : Bool) (eq : node e s=node f s) : e=f := by
  apply time_unique h he hf
  cases s with
  | false => exact congrArg lev eq
  | true =>
    have ha := lev_add e.1 e.2 (track_up h he)
    have hb := lev_add f.1 f.2 (track_up h hf)
    change e.1+e.2=f.1+f.2 at eq
    rw [eq] at ha
    omega

private theorem motion_lt {x d : P} {f : Edge} (h : asc d) (hf : f.2=d)
    (hb : (x+d).1≤f.1.1 ∧ (x+d).2≤f.1.2) : along (x,d)<along f := by
  rcases h with rfl | rfl
  · simp [along, east] at hb hf ⊢
    simp [hf]
    omega
  · simp [along, east, north] at hb hf ⊢
    simp [hf]
    omega

theorem motion_unique {ds : List P} (h : upword ds) {x : P} {e f : Edge}
    (he : e∈track x ds) (hf : f∈track x ds) (hd : e.2=f.2) (hm : along e=along f) : e=f := by
  induction ds generalizing x with
  | nil => simp at he
  | cons d ds ih =>
    rw [track_cons] at he hf
    rcases Finset.mem_insert.mp he with rfl|he <;> rcases Finset.mem_insert.mp hf with rfl|hf
    · rfl
    · exact False.elim ((motion_lt (up_head h) hd.symm (track_bounds (up_tail h) hf)).ne hm)
    · exact False.elim ((motion_lt (up_head h) hd (track_bounds (up_tail h) he)).ne hm.symm)
    · exact ih (up_tail h) he hf

def lines (x : P) (ds : List P) : Finset (Bool × ℤ) := (track x ds).image lineKey

@[simp] theorem lines_cons (x d : P) (ds : List P) : lines x (d::ds)=insert (lineKey (x,d)) (lines (x+d) ds) := by
  simp [lines]

theorem lines_card {ds : List P} (h : upword ds) (x : P) : (lines x ds).card ≤ turns ds+1 := by
  induction ds generalizing x with
  | nil => simp [lines,turns]
  | cons d ds ih =>
    cases ds with
    | nil => simp [lines,turns]
    | cons z zs =>
      rw [lines_cons,turns_two]
      have hb := ih (up_tail h) (x+d)
      by_cases hz : d=z
      · subst z
        have hm : lineKey (x,d)∈lines (x+d) (d::zs) := by
          rw [lines_cons,←line_next x d (up_head h)]
          simp
        rw [Finset.insert_eq_of_mem hm]
        simpa using hb
      · have hc := Finset.card_insert_le (lineKey (x,d)) (lines (x+d) (z::zs))
        simp only [hz,if_false]
        omega

def afterJ (x d : P) : List P → Finset P
  | [] => {x}
  | z::zs => if d=z then afterJ (x+z) z zs else insert x (afterJ (x+z) z zs)

def joints (x : P) : List P → Finset P
  | [] => {x}
  | d::ds => insert x (afterJ (x+d) d ds)

theorem afterJ_card (x d : P) (ds : List P) : (afterJ x d ds).card ≤ turns (d::ds)+1 := by
  induction ds generalizing x d with
  | nil => simp [afterJ,turns]
  | cons z zs ih =>
    rw [turns_two,afterJ]
    have hb := ih (x+z) z
    split_ifs with hh
    · omega
    · have hc := Finset.card_insert_le x (afterJ (x+z) z zs)
      omega

theorem joints_card (x : P) (ds : List P) : (joints x ds).card ≤ turns ds+2 := by
  cases ds with
  | nil => simp [joints,turns]
  | cons d ds =>
    exact (Finset.card_insert_le _ _).trans (by have := afterJ_card (x+d) d ds; omega)

theorem tip_joint {ds : List P} (h : upword ds) {x : P} {e : Edge} (he : e∈track x ds) (s : Bool)
    (hn : neighbor e s ∉ track x ds) : node e s∈joints x ds := by
  induction ds generalizing x with
  | nil => simp at he
  | cons d ds ih =>
    rw [track_cons] at he hn
    rcases Finset.mem_insert.mp he with rfl|he
    · cases s with
      | false => simp [node,joints]
      | true =>
        cases ds with
        | nil => simp [node,joints,afterJ]
        | cons z zs =>
          by_cases hz : d=z
          · subst z
            exact False.elim (hn (by simp [neighbor]))
          · simp [node,joints,afterJ,hz]
    · have htail := up_tail h
      have hj := ih htail he (fun hh => hn (Finset.mem_insert_of_mem hh))
      cases ds with
      | nil => simp at he
      | cons z zs =>
        change _ ∈ insert (x+d) (afterJ ((x+d)+z) z zs) at hj
        change _ ∈ insert x (afterJ (x+d) d (z::zs))
        by_cases hz : d=z
        · subst z
          rw [afterJ,if_pos rfl]
          apply Finset.mem_insert_of_mem
          rcases Finset.mem_insert.mp hj with eq|hm
          · cases s with
            | false =>
              have head : (x+d,d)∈track (x+d) (d::zs) := by simp
              have same := node_unique htail he head false eq
              subst e
              exact False.elim (hn (by simp [neighbor]))
            | true =>
              have hb := lev_bound htail he
              have ha := lev_add e.1 e.2 (track_up htail he)
              change e.1+e.2=x+d at eq
              rw [eq] at ha
              omega
          · exact hm
        · rw [afterJ,if_neg hz]
          exact Finset.mem_insert_of_mem hj

noncomputable def codeIn {α : Type} [DecidableEq α] (S : Finset α) {n : ℕ}
    (bound : S.card≤n) (hn : 0<n) (x : α) : Fin n :=
  if h : x∈S then (Fintype.equivFin S ⟨x,h⟩).castLE (by simpa using bound) else ⟨0,hn⟩

theorem codeIn_eq {α : Type} [DecidableEq α] {S : Finset α} {n : ℕ} {bd : S.card≤n} {hn : 0<n}
    {x y : α} (hx : x∈S) (hy : y∈S) (eq : codeIn S bd hn x = codeIn S bd hn y) : x=y := by
  simp only [codeIn,dif_pos hx,dif_pos hy] at eq
  have hh := congrArg Fin.val eq
  exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext hh))

noncomputable def wireOf {k : ℕ} (x : P) (ds : List P) (h : upword ds) (hb : turns ds≤k) : Wire k where
  edges := track x ds
  up := fun _ he => track_up h he
  node_inj := fun _ he _ hf s eq => node_unique h he hf s eq
  along_inj := fun _ he _ hf hd eq => motion_unique h he hf hd eq
  line := fun e => codeIn (lines x ds) ((lines_card h x).trans (by omega)) (by omega) (lineKey e)
  line_eq := fun _ he _ hf eq => codeIn_eq (Finset.mem_image_of_mem _ he) (Finset.mem_image_of_mem _ hf) eq
  joint := codeIn (joints x ds) ((joints_card x ds).trans (by omega)) (by omega)
  joint_eq := fun _ he _ hf s t h1 h2 eq => codeIn_eq (tip_joint h he s h1) (tip_joint h hf t h2) eq

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

namespace Incidences
variable {A B : Type} {k : ℕ} {a : A → Wire k} {b : B → Wire k}
variable (H : Incidences k a b)

noncomputable def allocation (t : Token B k) :
    (A × Fin (k+2) × Bool) ⊕ ((B × Fin (k+2)) ⊕ (A × A × Fin (k+1))) := by
  classical
  exact if H.atA t then .inl (H.aSlot t) else if he : H.extra t then
    .inr (.inr (H.crossSlot t he.choose)) else .inr (.inl (H.bSlot t))

theorem allocation_inj : Function.Injective H.allocation := by
  classical
  intro t u hu
  by_cases at' : H.atA t <;> by_cases au : H.atA u
  · exact H.aSlot_inj at' au (by simpa [allocation,at',au] using hu)
  · by_cases eu : H.extra u <;> simp [allocation,at',au,eu] at hu
  · by_cases et : H.extra t <;> simp [allocation,at',au,et] at hu
  · by_cases et : H.extra t <;> by_cases eu : H.extra u
    · exact H.cross_inj at' au et.choose_spec eu.choose_spec (by simpa [allocation,at',au,et,eu] using hu)
    · simp [allocation,at',au,et,eu] at hu
    · simp [allocation,at',au,et,eu] at hu
    · exact H.single_inj at' au et eu (by simpa [allocation,at',au,et,eu] using hu)

include H in
theorem count [Fintype A] [Fintype B] :
    k * Fintype.card B ≤ (k+1)*(Fintype.card A)^2 + 2*(k+2)*Fintype.card A := by
  have hc := Fintype.card_le_of_injective _ H.allocation_inj
  simp only [Token,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
  nlinarith

end Incidences

abbrev meets (p q : List P) := ∃ e ∈ gridEdges p, e ∈ gridEdges q

theorem meets_symm {p q : List P} (h : meets p q) : meets q p := by
  obtain ⟨e,hp,hq⟩ := h
  exact ⟨e,hq,hp⟩

def pathGraph {V : Type} (f : V → List P) : SimpleGraph V where
  Adj u v := u≠v ∧ meets (f u) (f v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,meets_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def wirePath {k : ℕ} (p : List P) (ha : IsAscending p) (hb : bends p≤k) : Wire k :=
  wireOf (p.headD 0) (steps p) ha hb

theorem wirePath_iff {k : ℕ} {p : List P} {ha : IsAscending p} {hb : bends p≤k}
    (e : Sym2 P) : e ∈ gridEdges p ↔ ∃ t ∈ (wirePath p ha hb).edges, s(t.1,t.1+t.2)=e := by
  cases p with
  | nil => simp [wirePath,wireOf,track,de,steps,gridEdges]
  | cons x xs =>
    change _ ↔ ∃ t∈track x (steps (x::xs)), _
    have eq := trail_uEdges x (steps (x::xs))
    rw [recover] at eq
    rw [eq,List.mem_map]
    simp only [track,List.mem_toFinset]

theorem meet_wire {k : ℕ} {p q : List P} {ap : IsAscending p} {bp : bends p≤k}
    {aq : IsAscending q} {bq : bends q≤k} (h : meets p q) :
    ∃ t∈(wirePath p ap bp).edges, t∈(wirePath q aq bq).edges := by
  obtain ⟨e,hp,hq⟩ := h
  obtain ⟨t,ht,elt⟩ := (wirePath_iff e).mp hp
  obtain ⟨u,hu,elu⟩ := (wirePath_iff e).mp hq
  have eq := step_ne_reverse ((wirePath p ap bp).up t ht) ((wirePath q aq bq).up u hu) (elt.trans elu.symm)
  exact ⟨t,ht,Prod.ext eq.1 eq.2 ▸ hu⟩

theorem from_wire {k : ℕ} {p q : List P} {ap : IsAscending p} {bp : bends p≤k}
    {aq : IsAscending q} {bq : bends q≤k} {e : Edge} (hp : e∈(wirePath p ap bp).edges)
    (hq : e∈(wirePath q aq bq).edges) : meets p q :=
  ⟨_,(wirePath_iff _).mpr ⟨e,hp,rfl⟩,(wirePath_iff _).mpr ⟨e,hq,rfl⟩⟩

theorem witness {A B : Type} [Fintype A] [Fintype B] (k : ℕ)
    (f : A → List P) (g : B → List P)
    (hf : ∀ a, IsGridPath (f a) ∧ bends (f a)≤k) (hg : ∀ b, IsGridPath (g b) ∧ bends (g b)≤k)
    (df : ∀ x y, meets (f x) (f y) → x=y) (dg : ∀ x y, meets (g x) (g y) → x=y)
    (owners : B → Fin (k+1) → A) (inject : ∀ b, Function.Injective (owners b))
    (touch : ∀ b i, meets (f (owners b i)) (g b))
    (large : (k+1)*(Fintype.card A)^2 + 2*(k+2)*Fintype.card A < k*Fintype.card B) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), InB k G ∧ ¬ InBm k G := by
  classical
  let e := Fintype.equivFin (A ⊕ B)
  let path : Fin (Fintype.card (A ⊕ B)) → List P := fun v => (e.symm v).elim f g
  let G := pathGraph path
  have pathA (x : A) : path (e (.inl x))=f x := by simp [path]
  have pathB (y : B) : path (e (.inr y))=g y := by simp [path]
  have valid (v) : IsGridPath (path v) ∧ bends (path v)≤k := by
    dsimp [path]; cases e.symm v with | inl a => exact hf a | inr b => exact hg b
  refine ⟨_,G,⟨path,⟨fun v => (valid v).1,fun u v h => ⟨And.right,fun m => ⟨h,m⟩⟩⟩,fun v => (valid v).2⟩,?_⟩
  rintro ⟨p,hrep,hbm⟩
  let mk (v) := wirePath (p v) (hbm v).2 (hbm v).1
  let a : A → Wire k := fun x => mk (e (.inl x))
  let b : B → Wire k := fun y => mk (e (.inr y))
  have cl (x y : A) (ed) (hx : ed∈(a x).edges) (hy : ed∈(a y).edges) : x=y := by
    by_contra ne
    have diff : e (.inl x) ≠ e (.inl y) := by simpa using ne
    have hm := ((hrep.2 _ _ diff).mpr (from_wire hx hy)).2
    rw [pathA,pathA] at hm
    exact ne (df _ _ hm)
  have cr (x y : B) (ed) (hx : ed∈(b x).edges) (hy : ed∈(b y).edges) : x=y := by
    by_contra ne
    have diff : e (.inr x) ≠ e (.inr y) := by simpa using ne
    have hm := ((hrep.2 _ _ diff).mpr (from_wire hx hy)).2
    rw [pathB,pathB] at hm
    exact ne (dg _ _ hm)
  have common (y : B) (i : Fin (k+1)) : ∃ ed∈(a (owners y i)).edges, ed∈(b y).edges := by
    have diff : e (.inl (owners y i)) ≠ e (.inr y) := by simp
    apply meet_wire
    apply (hrep.2 _ _ diff).mp
    exact ⟨diff,by rw [pathA,pathB]; exact touch y i⟩
  choose ed ha hb hn using fun t : Token B k => pick_edge (a (owners t.1 t.2.1)) (b t.1) (common _ _) (tokSide t)
  let H : Incidences k a b := ⟨owners,inject,cl,cr,ed,ha,hb,hn⟩
  exact (Nat.not_le_of_lt large) H.count

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

abbrev Key := Bool × P

def axisD (v : Bool) : P := if v then north else east

def tile (u : Key) : Sym2 P := s(u.2,u.2+axisD u.1)

theorem tile_inj : Function.Injective tile := by
  intro u v h
  have au (b : Bool) : asc (axisD b) := by cases b <;> simp [axisD,asc]
  obtain ⟨p,d⟩ := step_ne_reverse (au u.1) (au v.1) h
  apply Prod.ext _ p
  cases e : u.1 <;> cases f : v.1 <;> simp_all [axisD,east,north]

def squareStep (d : P) := asc d ∨ d=west ∨ d=south

def proper (ds : List P) := ∀ d∈ds, squareStep d

def key (x d : P) : Key := if d=east then (false,x) else if d=north then (true,x)
  else if d=west then (false,x+west) else (true,x+south)

@[simp] theorem key_e (x : P) : key x east=(false,x) := by simp [key]
@[simp] theorem key_n (x : P) : key x north=(true,x) := by simp [key,north,east]
@[simp] theorem key_w (x : P) : key x west=(false,x+west) := by simp [key,west,north,east]
@[simp] theorem key_s (x : P) : key x south=(true,x+south) := by simp [key,south,west,north,east]

theorem tile_key (x d : P) (hd : squareStep d) : tile (key x d) = s(x,x+d) := by
  rcases hd with (rfl|rfl)|rfl|rfl
  · rfl
  · simp [tile,axisD]
  · rw [key_w,tile,Sym2.eq_iff]; right; simp [axisD,east,west,Prod.ext_iff]
  · rw [key_s,tile,Sym2.eq_iff]; right; simp [axisD,north,south,Prod.ext_iff]

def inks (x : P) : List P → Finset Key
  | [] => ∅
  | d::ds => insert (key x d) (inks (x+d) ds)

theorem inks_append (x : P) (u v : List P) : inks x (u++v)= inks x u ∪ inks (x+u.sum) v := by
  induction u generalizing x with
  | nil => simp [inks]
  | cons d ds ih => simp [inks,ih,add_assoc]

theorem drawn_edges (x : P) (ds : List P) (hp : proper ds) (e : Sym2 P) :
    e∈gridEdges (trail x ds) ↔ ∃ u∈inks x ds, tile u=e := by
  rw [trail_uEdges]
  induction ds generalizing x with
  | nil => simp [de,inks]
  | cons d ds ih =>
    have hd := hp d (by simp)
    have ht : proper ds := fun v h => hp _ (List.mem_cons_of_mem _ h)
    simp [de, inks, tile_key x d hd, ih _ ht, eq_comm]

theorem common_ink {x y : P} {u v : List P} (hu : proper u) (hv : proper v) :
    meets (trail x u) (trail y v) ↔ ∃ z∈inks x u, z∈inks y v := by
  constructor
  · rintro ⟨e,he,hf⟩
    obtain ⟨a,ha,ea⟩ := (drawn_edges x u hu e).mp he
    obtain ⟨b,hb,eb⟩ := (drawn_edges y v hv e).mp hf
    exact ⟨a,ha,tile_inj (ea.trans eb.symm) ▸ hb⟩
  · rintro ⟨z,hx,hy⟩
    exact ⟨tile z,(drawn_edges _ _ hu _).mpr ⟨z,hx,rfl⟩,(drawn_edges _ _ hv _).mpr ⟨z,hy,rfl⟩⟩

def shift (n : ℕ) (d : P) : P := ((n : ℤ)*d.1,(n : ℤ)*d.2)

@[simp] theorem shift_zero (d : P) : shift 0 d=0 := by ext <;> simp [shift]
@[simp] theorem shift_succ (n : ℕ) (d : P) : shift (n+1) d=d+shift n d := by
  ext <;> simp [shift,add_mul,add_comm]

theorem repeat_sum (n : ℕ) (d : P) : (List.replicate n d).sum=shift n d := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih]

theorem ink_run {z : Key} (x d : P) (n : ℕ) : z∈inks x (List.replicate n d) ↔
    ∃ i : ℕ, i<n ∧ z=key (x+shift i d) d := by
  induction n generalizing x with
  | zero => simp [inks]
  | succ n ih =>
    rw [List.replicate_succ,inks,Finset.mem_insert,ih]
    constructor
    · rintro (hx|⟨i,hi,rfl⟩)
      · exact ⟨0,Nat.zero_lt_succ _,by simpa using hx⟩
      · exact ⟨i+1,by omega,by rw [shift_succ,add_assoc]⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => left; simp
      | succ i => right; exact ⟨i,by omega,by rw [shift_succ,add_assoc]⟩

abbrev Leg := P × ℕ

def moves (segs : List Leg) : List P := segs.flatMap (fun l => List.replicate l.2 l.1)

@[simp] theorem moves_nil : moves []=[] := rfl
@[simp] theorem moves_cons (d : P) (n : ℕ) (ls : List Leg) :
  moves ((d,n)::ls) = List.replicate n d ++ moves ls := rfl

def covers (x : P) (z : Key) : List Leg → Prop
  | [] => False
  | (d,n)::ls => (∃ i : ℕ, i<n ∧ z=key (x+shift i d) d) ∨ covers (x+shift n d) z ls

theorem ink_legs (x : P) (z : Key) (ls : List Leg) : z∈inks x (moves ls) ↔ covers x z ls := by
  induction ls generalizing x with
  | nil => simp [inks,covers]
  | cons l ls ih => rcases l with ⟨d,n⟩; rw [moves_cons,inks_append,repeat_sum,Finset.mem_union,ink_run,ih,covers]

theorem moves_proper {ls : List Leg} (h : ∀ l∈ls,squareStep l.1) : proper (moves ls) := by
  intro d hd
  obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp hd
  have eq := List.eq_of_mem_replicate hr
  exact eq ▸ h l hl

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

def runPts (x d : P) : ℕ → List P
  | 0 => []
  | n+1 => x :: runPts (x+d) d n

theorem mem_runPts (x d p : P) (n : ℕ) : p∈runPts x d n ↔ ∃ i : ℕ, i<n ∧ p=x+shift i d := by
  induction n generalizing x with
  | zero => simp [runPts]
  | succ n ih =>
    rw [runPts,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [shift_succ,add_assoc]⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => left; simp
      | succ i => right; exact ⟨i,by omega,by rw [shift_succ,add_assoc]⟩

theorem run_nodup (x d : P) (hd : squareStep d) (n : ℕ) : (runPts x d n).Nodup := by
  induction n generalizing x with
  | zero => simp [runPts]
  | succ n ih =>
    rw [runPts,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨i,hi,hx⟩ := (mem_runPts _ _ _ _).mp h
    rcases hd with (rfl|rfl)|rfl|rfl <;>
      simp [shift,east,west,north,south,Prod.ext_iff] at hx <;> omega

theorem trail_run (x d : P) (n : ℕ) (ds : List P) :
    trail x (List.replicate n d ++ ds)=runPts x d n ++ trail (x+shift n d) ds := by
  induction n generalizing x with
  | zero => simp [runPts]
  | succ n ih => simp [runPts,List.replicate_succ,trail,ih,add_assoc]

def onRoute (x p : P) : List Leg → Prop
  | [] => p=x
  | (d,n)::ls => (∃ i : ℕ, i<n ∧ p=x+shift i d) ∨ onRoute (x+shift n d) p ls

theorem onRoute_iff (x p : P) (ls : List Leg) : p∈trail x (moves ls) ↔ onRoute x p ls := by
  induction ls generalizing x with
  | nil => simp [onRoute,trail]
  | cons l ls ih => rcases l with ⟨d,n⟩; rw [moves_cons,trail_run,List.mem_append,mem_runPts,ih,onRoute]

def separates (x : P) : List Leg → Prop
  | [] => True
  | (d,n)::ls => (∀ i : ℕ, i<n → ¬ onRoute (x+shift n d) (x+shift i d) ls) ∧
    separates (x+shift n d) ls

theorem legs_nodup (x : P) (ls : List Leg) (hs : separates x ls)
    (hp : ∀ l∈ls,squareStep l.1) : (trail x (moves ls)).Nodup := by
  induction ls generalizing x with
  | nil => simp [trail]
  | cons l ls ih =>
    rcases l with ⟨d,n⟩
    rw [moves_cons,trail_run,List.nodup_append]
    refine ⟨run_nodup x d (hp (d,n) (by simp)) n,ih _ hs.2 (fun l h => hp _ (List.mem_cons_of_mem _ h)),?_⟩
    intro p h1 q h2 eq
    subst q
    obtain ⟨i,hi,rfl⟩ := (mem_runPts _ _ _ _).mp h1
    exact hs.1 i hi ((onRoute_iff _ _ _).mp h2)

theorem turns_cons_le (d : P) (ds : List P) : turns (d::ds)≤turns ds+1 := by
  cases ds with
  | nil => simp [turns]
  | cons e es => rw [turns_two]; split <;> omega

theorem turns_repeated (n : ℕ) (d : P) (ds : List P) :
    turns (List.replicate (n+1) d ++ ds)=turns (d::ds) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    have h : turns (d :: (List.replicate (n+1) d ++ ds))=turns (List.replicate (n+1) d ++ ds) := by
      rw [List.replicate_succ,List.cons_append,turns_two,if_pos rfl,zero_add]
    exact h.trans ih

theorem turns_legs (ls : List Leg) : turns (moves ls)≤ls.length-1 := by
  induction ls with
  | nil => simp [turns]
  | cons l ls ih =>
    rcases l with ⟨d,n⟩
    cases n with
    | zero => simp only [moves_cons,List.replicate_zero,List.nil_append,List.length_cons]; omega
    | succ n =>
      rw [moves_cons,turns_repeated]
      cases ls with
      | nil => simp [turns]
      | cons z zs =>
        have hc := turns_cons_le d (moves (z::zs))
        simp only [List.length_cons] at ih ⊢
        omega

theorem trail_valid {x : P} {ls : List Leg} (hp : ∀ l∈ls,squareStep l.1)
    (hs : separates x ls) (hn : (moves ls).length>0) : IsGridPath (trail x (moves ls)) := by
  refine ⟨by rw [trail_length]; omega,legs_nodup _ _ hs hp,?_⟩
  rw [trail_steps]
  intro d hd
  rcases moves_proper hp d hd with (rfl|rfl)|rfl|rfl <;> norm_num [east,north,south,west]

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

theorem east_run (x : P) (z : Key) (n : ℕ) :
    (∃ i : ℕ, i<n ∧ z=key (x+shift i east) east) ↔
    z.1=false ∧ z.2.2=x.2 ∧ x.1≤z.2.1 ∧ z.2.1<x.1+n := by
  rcases x with ⟨a,b⟩; rcases z with ⟨v,c,d⟩
  change (∃ i : ℕ, i<n ∧ (v,c,d)=(false,(a+(i:ℤ)*1,b+(i:ℤ)*0))) ↔ _
  simp only [Prod.mk.injEq,mul_one,mul_zero,add_zero]
  constructor
  · rintro ⟨i,hi,hv,hx,hy⟩; exact ⟨hv,hy,by omega,by omega⟩
  · rintro ⟨hv,hy,lo,hi⟩; exact ⟨(c-a).toNat,by omega,hv,by omega,hy⟩

theorem west_run (x : P) (z : Key) (n : ℕ) :
    (∃ i : ℕ, i<n ∧ z=key (x+shift i west) west) ↔
    z.1=false ∧ z.2.2=x.2 ∧ x.1-(n:ℤ)≤z.2.1 ∧ z.2.1<x.1 := by
  rcases x with ⟨a,b⟩; rcases z with ⟨v,c,d⟩
  change (∃ i : ℕ, i<n ∧ (v,c,d)=(false,(a+(i:ℤ)*(-1)+(-1),b+(i:ℤ)*0+0))) ↔ _
  simp only [Prod.mk.injEq,mul_neg,mul_one,mul_zero,add_zero]
  constructor
  · rintro ⟨i,hi,hv,hx,hy⟩; exact ⟨hv,hy,by omega,by omega⟩
  · rintro ⟨hv,hy,lo,hi⟩; exact ⟨(a-c-1).toNat,by omega,hv,by omega,hy⟩

theorem north_run (x : P) (z : Key) (n : ℕ) :
    (∃ i : ℕ, i<n ∧ z=key (x+shift i north) north) ↔
    z.1=true ∧ z.2.1=x.1 ∧ x.2≤z.2.2 ∧ z.2.2<x.2+n := by
  rcases x with ⟨a,b⟩; rcases z with ⟨v,c,d⟩
  change (∃ i : ℕ, i<n ∧ (v,c,d)=(true,(a+(i:ℤ)*0,b+(i:ℤ)*1))) ↔ _
  simp only [Prod.mk.injEq,mul_one,mul_zero,add_zero]
  constructor
  · rintro ⟨i,hi,hv,hx,hy⟩; exact ⟨hv,hx,by omega,by omega⟩
  · rintro ⟨hv,hx,lo,hi⟩; exact ⟨(d-b).toNat,by omega,hv,hx,by omega⟩

theorem south_run (x : P) (z : Key) (n : ℕ) :
    (∃ i : ℕ, i<n ∧ z=key (x+shift i south) south) ↔
    z.1=true ∧ z.2.1=x.1 ∧ x.2-(n:ℤ)≤z.2.2 ∧ z.2.2<x.2 := by
  rcases x with ⟨a,b⟩; rcases z with ⟨v,c,d⟩
  change (∃ i : ℕ, i<n ∧ (v,c,d)=(true,(a+(i:ℤ)*0+0,b+(i:ℤ)*(-1)+(-1)))) ↔ _
  simp only [Prod.mk.injEq,mul_neg,mul_one,mul_zero,add_zero]
  constructor
  · rintro ⟨i,hi,hv,hx,hy⟩; exact ⟨hv,hx,by omega,by omega⟩
  · rintro ⟨hv,hx,lo,hi⟩; exact ⟨(b-d-1).toNat,by omega,hv,hx,by omega⟩

theorem covers_empty (x : P) (z : Key) : ¬ covers x z [] := id

theorem covers_east (x : P) (z : Key) (n : ℕ) (ls : List Leg) :
    covers x z ((east,n)::ls) ↔ (z.1=false ∧ z.2.2=x.2 ∧ x.1≤z.2.1 ∧ z.2.1<x.1+n) ∨ covers (x+shift n east) z ls := by
  rw [covers,east_run]

theorem covers_west (x : P) (z : Key) (n : ℕ) (ls : List Leg) :
    covers x z ((west,n)::ls) ↔ (z.1=false ∧ z.2.2=x.2 ∧ x.1-(n:ℤ)≤z.2.1 ∧ z.2.1<x.1) ∨ covers (x+shift n west) z ls := by
  rw [covers,west_run]

theorem covers_north (x : P) (z : Key) (n : ℕ) (ls : List Leg) :
    covers x z ((north,n)::ls) ↔ (z.1=true ∧ z.2.1=x.1 ∧ x.2≤z.2.2 ∧ z.2.2<x.2+n) ∨ covers (x+shift n north) z ls := by
  rw [covers,north_run]

theorem covers_south (x : P) (z : Key) (n : ℕ) (ls : List Leg) :
    covers x z ((south,n)::ls) ↔ (z.1=true ∧ z.2.1=x.1 ∧ x.2-(n:ℤ)≤z.2.2 ∧ z.2.2<x.2) ∨ covers (x+shift n south) z ls := by
  rw [covers,south_run]

structure Pen where
  initial : P
  legs : List Leg

def Pen.path (D : Pen) := trail D.initial (moves D.legs)
def Pen.ink (D : Pen) (z : Key) := covers D.initial z D.legs
def Pen.units (D : Pen) := ∀ l∈D.legs,squareStep l.1

theorem Pen.meet {D E : Pen} (hd : D.units) (he : E.units) :
    meets D.path E.path ↔ ∃ z, D.ink z ∧ E.ink z := by
  rw [Pen.path,Pen.path,common_ink (moves_proper hd) (moves_proper he)]
  simp only [Pen.ink,ink_legs]

def turnPt (o : Bool) (x : P) : P := if o then x.swap else x

def turnKey (o : Bool) (z : Key) : Key := if o then (!z.1,z.2.swap) else z

def baseLegs (s : ℕ) := [(east,60000),(north,10000),(west,60000),(north,10000),(east,60000)] ++
  (if s=2 then [] else [(north,10000),(west,60000)] : List Leg)

def basePen (s : ℕ) (o : Bool) (z : ℤ) : Pen :=
  ⟨turnPt o (z-10000,z),(baseLegs s).map (fun l => (turnPt o l.1,l.2))⟩

def baseProfile (s : ℕ) (z : ℤ) (e : Key) :=
  if e.1 then
    (e.2.1=z+50000 ∧ ((z≤e.2.2 ∧ e.2.2<z+10000) ∨
      (s=3 ∧ z+20000≤e.2.2 ∧ e.2.2<z+30000))) ∨
    (e.2.1=z-10000 ∧ z+10000≤e.2.2 ∧ e.2.2<z+20000)
  else (e.2.2=z ∨ e.2.2=z+10000 ∨ e.2.2=z+20000 ∨ (s=3 ∧ e.2.2=z+30000)) ∧
    z-10000≤e.2.1 ∧ e.2.1<z+50000

@[simp] theorem turn_e : east.swap=north := rfl
@[simp] theorem turn_w : west.swap=south := rfl
@[simp] theorem turn_n : north.swap=east := rfl
@[simp] theorem turn_s : south.swap=west := rfl

theorem base_units (s : ℕ) (hs : s=2 ∨ s=3) (o : Bool) (z : ℤ) : (basePen s o z).units := by
  rcases hs with rfl|rfl <;> cases o <;>
    simp [Pen.units,basePen,baseLegs,turnPt,squareStep,asc]

theorem base_profile {s : ℕ} (hs : s=2 ∨ s=3) (o : Bool) (z : ℤ) (e : Key) :
    (basePen s o z).ink e ↔ baseProfile s z (turnKey o e) := by
  rcases e with ⟨v,x,y⟩
  rcases hs with rfl|rfl <;> cases o <;> cases v <;>
    norm_num [Pen.ink,basePen,baseLegs,turnPt,turnKey,baseProfile] <;>
    simp only [covers_east,covers_west,covers_north,covers_south,covers_empty] <;>
    norm_num [shift,east,west,north,south,Prod.mk_add_mk] <;> omega

theorem base_valid {s : ℕ} (hs : s=2 ∨ s=3) (o : Bool) (z : ℤ) :
    IsGridPath (basePen s o z).path ∧ bends (basePen s o z).path≤2*s := by
  constructor
  · apply trail_valid (base_units _ hs _ _)
    · rcases hs with rfl|rfl <;> cases o <;>
        norm_num [basePen,baseLegs,turnPt,separates,onRoute,shift,east,west,north,south,Prod.mk_add_mk,Prod.ext_iff] <;>
        (repeat' first | apply And.intro | intro) <;> omega
    · rcases hs with rfl|rfl <;> cases o <;>
        change 0 < (List.replicate 60000 _ ++ _).length <;>
        rw [List.length_append,List.length_replicate] <;> omega
  · apply (bends_trail _ _).le.trans
    apply (turns_legs _).trans
    rcases hs with rfl|rfl <;> cases o <;> norm_num [basePen,baseLegs]

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

def stairLegs (s : ℕ) : List Leg := [(east,1),(north,2),(east,2),(north,2)] ++
  (if s=2 then [(east,1)] else [(east,2),(north,2),(east,1)])

def stair (s : ℕ) (p : P) : Pen := ⟨(p.1-1,p.2),stairLegs s⟩

def blockEdge (x y : ℤ) (e : Key) : Prop := e=(false,(x-1,y)) ∨ e=(true,(x,y)) ∨
   e=(true,(x,y+1)) ∨ e=(false,(x,y+2))

def stairProfile (s : ℕ) (p : P) (e : Key) :=
  ∃ r : Fin s, blockEdge (p.1+2*(r.val : ℤ)) (p.2+2*(r.val : ℤ)) e

theorem stair_units {s : ℕ} (hs : s=2 ∨ s=3) (p : P) : (stair s p).units := by
  rcases hs with rfl|rfl <;> simp [Pen.units,stair,stairLegs,squareStep,asc]

theorem stair_valid {s : ℕ} (hs : s=2 ∨ s=3) (p : P) :
    IsGridPath (stair s p).path ∧ bends (stair s p).path≤2*s := by
  constructor
  · apply trail_valid (stair_units hs p)
    · rcases hs with rfl|rfl <;>
        norm_num [stair,stairLegs,separates,onRoute,shift,east,north,Prod.mk_add_mk,Prod.ext_iff] <;>
        (repeat' first | apply And.intro | intro) <;> omega
    · rcases hs with rfl|rfl <;> dsimp only [stair] <;> decide
  · apply (bends_trail _ _).le.trans
    apply (turns_legs _).trans
    rcases hs with rfl|rfl <;> dsimp only [stair] <;> decide

theorem stair_profile {s : ℕ} (hs : s=2 ∨ s=3) (p : P) (e : Key) :
    (stair s p).ink e ↔ stairProfile s p e := by
  rcases e with ⟨v,x,y⟩
  rcases hs with rfl|rfl <;> cases v <;>
    norm_num [Pen.ink,stair,stairLegs,stairProfile,Fin.exists_fin_succ,blockEdge,Prod.ext_iff] <;>
    simp only [covers_east,covers_north,covers_empty] <;>
    norm_num [shift,east,north,Prod.mk_add_mk] <;> omega

abbrev Chunk (s : ℕ) := Fin (120/s) × Fin (120-s)

def bendPos (s : ℕ) (site : P) (a : Chunk s) : P :=
    (1000*site.1+2*(s : ℤ)*a.1.val,1000*site.2+2*(a.2.val : ℤ))

theorem stair_box {s : ℕ} (hs : s=2 ∨ s=3) {g : P} {a : Chunk s} {e : Key}
    (h : stairProfile s (bendPos s g a) e) :
    (1000*g.1-1 ≤ e.2.1 ∧ e.2.1 < 1000*g.1+240) ∧
    (1000*g.2 ≤ e.2.2 ∧ e.2.2 < 1000*g.2+240) := by
  obtain ⟨r,hr⟩ := h
  have hc := a.1.isLt; have hj := a.2.isLt; have hl := r.isLt
  rcases hs with rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl <;>
    norm_num [bendPos] at * <;> omega

theorem chunk_unique {s : ℕ} (hs : s=2 ∨ s=3) {g : P} {a b : Chunk s} {e : Key}
    (ha : stairProfile s (bendPos s g a) e) (hb : stairProfile s (bendPos s g b) e) : a=b := by
  obtain ⟨r,hr⟩ := ha; obtain ⟨z,hz⟩ := hb
  have h1:=r.isLt; have h2:=z.isLt
  apply Prod.ext <;> apply Fin.ext <;>
    rcases hs with rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl <;>
    rcases hz with hh|hh|hh|hh <;> norm_num [bendPos,Prod.ext_iff] at * <;> omega

abbrev Gp := Fin 3
abbrev Lane := Fin 120
abbrev Base := Bool × Gp × Lane

def posCode (g : Gp) (i : Lane) : ℤ := 1000*g.val+2*(i.val : ℤ)

def drawBase (s : ℕ) (a : Base) := basePen s a.1 (posCode a.2.1 a.2.2)

theorem posCode_le (g : Gp) (i : Lane) : 0≤posCode g i ∧ posCode g i<2240 := by
  have hg:=g.isLt; have hi:=i.isLt
  dsimp [posCode]; omega

theorem posCode_inj {g h : Gp} {i j : Lane} (hp : posCode g i=posCode h j) : g=h ∧ i=j := by
  have hi:=i.isLt; have hj:=j.isLt; dsimp [posCode] at hp
  constructor <;> apply Fin.ext <;> omega

theorem base_separate {s : ℕ} (hs : s=2 ∨ s=3) (a b : Base) {e : Key}
    (ha : (drawBase s a).ink e) (hb : (drawBase s b).ink e) : a=b := by
  rcases a with ⟨o,g,i⟩; rcases b with ⟨u,h,j⟩; rcases e with ⟨v,x,y⟩
  have aa := (base_profile hs o (posCode g i) (v,x,y)).mp ha
  have ab := (base_profile hs u (posCode h j) (v,x,y)).mp hb
  obtain ⟨l1,z1⟩:=posCode_le g i; obtain ⟨l2,z2⟩:=posCode_le h j
  suffices ho : o=u ∧ posCode g i=posCode h j by
    obtain ⟨rfl,he⟩ := ho; obtain ⟨rfl,rfl⟩:=posCode_inj he; rfl
  cases o <;> cases u <;> cases v <;> simp [baseProfile,turnKey] at * <;> omega

end X1EPG

namespace X1EPG

abbrev Per := Bool × Bool × Gp
abbrev Patch (s : ℕ) := (Fin (s+1) × Fin (s+1) × Gp × Gp) ⊕ Per

def loG (r : Gp) : Gp := if r.val=2 then 1 else 0
def hiG (r : Gp) : Gp := if r.val=0 then 1 else 2

def rowG (l : Bool) (r : Gp) := if l then loG r else hiG r
def colG (l : Bool) (r : Gp) := if l then hiG r else loG r

def perSite (q : Per) : P :=
  turnPt q.1 (if q.2.1 then -10+(hiG q.2.2).val else 50+(loG q.2.2).val,
    if q.2.1 then 20+(loG q.2.2).val else (hiG q.2.2).val)

def site {s : ℕ} : Patch s → P
  | .inl (i,j,g,h) => (10*(i.val : ℤ)+g.val,10*(j.val : ℤ)+h.val)
  | .inr q => perSite q

def rowBase {s : ℕ} : Patch s → Lane → Base
  | .inl (_,_,_,h), z => (false,h,z)
  | .inr (o,l,r), z => (o,if o then colG l r else rowG l r,z)

def colBase {s : ℕ} : Patch s → Lane → Base
  | .inl (_,_,g,_), z => (true,g,z)
  | .inr (o,l,r), z => (o,if o then rowG l r else colG l r,z)

private theorem per_unique : ∀ p q : Per, perSite p=perSite q → p=q := by decide
private theorem per_outside : ∀ p : Per, (perSite p).1<0 ∨ 40≤(perSite p).1 ∨
    (perSite p).2<0 ∨ 40≤(perSite p).2 := by decide

private theorem central_not_per {s : ℕ} (hs : s≤3) (i j : Fin (s+1)) (g h : Gp) (q : Per) :
    site (.inl (i,j,g,h)) ≠ perSite q := by
  intro e
  have x := congrArg Prod.fst e; have y:=congrArg Prod.snd e
  have a:=i.isLt; have b:=j.isLt; have c:=g.isLt; have d:=h.isLt
  have out:=per_outside q
  change 10*(i.val : ℤ)+g.val=(perSite q).1 at x
  change 10*(j.val : ℤ)+h.val=(perSite q).2 at y
  omega

theorem site_inj {s : ℕ} (hs : s≤3) : Function.Injective (site (s:=s)) := by
  rintro (⟨i,j,g,h⟩|p) (⟨i',j',g',h'⟩|q) eq
  · have x := congrArg Prod.fst eq; have y := congrArg Prod.snd eq
    change 10*(i.val : ℤ)+g.val=10*(i'.val : ℤ)+g'.val at x
    change 10*(j.val : ℤ)+h.val=10*(j'.val : ℤ)+h'.val at y
    have c:=g.isLt; have d:=h.isLt; have c':=g'.isLt; have d':=h'.isLt
    have h1 : i=i' := Fin.ext (by omega)
    have h2 : j=j' := Fin.ext (by omega)
    have h3 : g=g' := Fin.ext (by omega)
    have h4 : h=h' := Fin.ext (by omega)
    simp [h1,h2,h3,h4]
  · exact (central_not_per hs i j g h q eq).elim
  · exact (central_not_per hs i' j' g' h' p eq.symm).elim
  · exact congrArg Sum.inr (per_unique p q eq)

theorem row_lane {s : ℕ} (p : Patch s) (i : Lane) : (rowBase p i).2.2=i := by
  rcases p with ⟨a,b,c,d⟩|⟨o,l,r⟩ <;> rfl

theorem col_lane {s : ℕ} (p : Patch s) (i : Lane) : (colBase p i).2.2=i := by
  rcases p with ⟨a,b,c,d⟩|⟨o,l,r⟩ <;> rfl

theorem row_col {s : ℕ} (p : Patch s) (i j : Lane) : rowBase p i≠colBase p j := by
  rcases p with ⟨a,b,c,d⟩|⟨o,l,r⟩
  · simp [rowBase,colBase]
  · have hh : ∀ (l : Bool) (r : Gp), rowG l r≠colG l r := by decide
    cases o <;> simp [rowBase,colBase,hh,Ne.symm (hh l r)]

theorem patch_row {s : ℕ} (hs : s=2 ∨ s=3) (p : Patch s) (h : Lane) (x : ℤ)
    (hx : 1000*(site p).1-1≤x) (hx' : x<1000*(site p).1+240) :
    (drawBase s (rowBase p h)).ink (false,(x,1000*(site p).2+2*(h.val : ℤ))) := by
  apply (base_profile hs _ _ _).mpr
  have hh := h.isLt
  rcases p with ⟨i,j,g,b⟩|⟨o,l,r⟩
  · have hi:=i.isLt; have hj:=j.isLt; have hg:=g.isLt; have hb:=b.isLt
    rcases hs with rfl|rfl <;> simp [rowBase,site,baseProfile,turnKey,posCode] at * <;> omega
  · rcases hs with rfl|rfl <;> cases o <;> cases l <;> fin_cases r <;>
      norm_num [rowBase,site,perSite,turnPt,turnKey,baseProfile,posCode,rowG,colG,loG,hiG] at * <;> omega

theorem patch_col {s : ℕ} (hs : s=2 ∨ s=3) (p : Patch s) (h : Lane) (y : ℤ)
    (hy : 1000*(site p).2≤y) (hy' : y<1000*(site p).2+240) :
    (drawBase s (colBase p h)).ink (true,(1000*(site p).1+2*(h.val : ℤ),y)) := by
  apply (base_profile hs _ _ _).mpr
  have hh := h.isLt
  rcases p with ⟨i,j,g,b⟩|⟨o,l,r⟩
  · have hi:=i.isLt; have hj:=j.isLt; have hg:=g.isLt; have hb:=b.isLt
    rcases hs with rfl|rfl <;> simp [colBase,site,baseProfile,turnKey,posCode] at * <;> omega
  · rcases hs with rfl|rfl <;> cases o <;> cases l <;> fin_cases r <;>
      norm_num [colBase,site,perSite,turnPt,turnKey,baseProfile,posCode,rowG,colG,loG,hiG] at * <;> omega

end X1EPG

namespace X1EPG
open OMA.S_arxiv_2002_05998

abbrev Outer (s : ℕ) := Patch s × Chunk s

def drawOuter {s : ℕ} (b : Outer s) := stair s (bendPos s (site b.1) b.2)

theorem outer_separate {s : ℕ} (hs : s=2 ∨ s=3) (b c : Outer s) {e : Key}
    (hb : (drawOuter b).ink e) (hc : (drawOuter c).ink e) : b=c := by
  rcases b with ⟨p,v⟩; rcases c with ⟨q,w⟩
  have hpb := (stair_profile hs _ e).mp hb
  have hpc := (stair_profile hs _ e).mp hc
  obtain ⟨⟨l1,h1⟩,l2,h2⟩ := stair_box hs hpb
  obtain ⟨⟨l3,h3⟩,l4,h4⟩ := stair_box hs hpc
  simp only at l1 h1 l2 h2 l3 h3 l4 h4
  have sites : site p=site q := Prod.ext (by omega) (by omega)
  have eq : p=q := site_inj (by omega) sites
  subst q
  exact congrArg (Prod.mk p) (chunk_unique hs hpb hpc)

def rowLane {s : ℕ} (v : Chunk s) (i : Fin (s+1)) : Lane :=
  ⟨v.2.val+i.val,by have h:=v.2.isLt; have hh:=i.isLt; omega⟩

def colLane {s : ℕ} (hs : s=2 ∨ s=3) (v : Chunk s) (i : Fin s) : Lane :=
  ⟨s*v.1.val+i.val,by have h:=v.1.isLt; have hh:=i.isLt; rcases hs with rfl|rfl <;> norm_num at * <;> omega⟩

abbrev Index (s : ℕ) := Fin (s+1) ⊕ Fin s

noncomputable def indices (s : ℕ) : Fin (2*s+1) ≃ Index s :=
  (Fintype.equivFinOfCardEq (by simp [Index]; omega)).symm

def participants {s : ℕ} (hs : s=2 ∨ s=3) (b : Outer s) : Index s → Base
  | .inl i => rowBase b.1 (rowLane b.2 i)
  | .inr i => colBase b.1 (colLane hs b.2 i)

theorem part_inj {s : ℕ} (hs : s=2 ∨ s=3) (b : Outer s) : Function.Injective (participants hs b) := by
  rintro (i|i) (j|j) eq
  · have e:=congrArg (fun a : Base => a.2.2.val) eq
    change (rowBase _ _).2.2.val=(rowBase _ _).2.2.val at e
    simp only [row_lane,rowLane] at e
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exact (row_col _ _ _ eq).elim
  · exact (row_col _ _ _ eq.symm).elim
  · have e:=congrArg (fun a : Base => a.2.2.val) eq
    change (colBase _ _).2.2.val=(colBase _ _).2.2.val at e
    simp only [col_lane,colLane] at e
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem meet_row {s : ℕ} (hs : s=2 ∨ s=3) (p : Patch s) (v : Chunk s) (i : Fin (s+1)) :
    ∃ e, (drawBase s (rowBase p (rowLane v i))).ink e ∧ stairProfile s (bendPos s (site p) v) e := by
  let a := bendPos s (site p) v
  by_cases hi : i.val<s
  · let r : Fin s := ⟨i.val,hi⟩
    let e : Key := (false,(a.1+2*(r.val : ℤ)-1,a.2+2*(r.val : ℤ)))
    have h : stairProfile s (bendPos s (site p) v) e := ⟨r,Or.inl rfl⟩
    obtain ⟨⟨l,u⟩,_⟩ := stair_box hs h
    refine ⟨e,?_,h⟩
    have eq : e=(false,(e.2.1,1000*(site p).2+2*((rowLane v i).val : ℤ))) := by
      dsimp [e,a,bendPos,rowLane,r]; congr 2; ring
    rw [eq]
    exact patch_row hs p _ _ l u
  · have htop : i.val=s := by have := i.isLt; omega
    let r : Fin s := ⟨s-1,by omega⟩
    let e : Key := (false,(a.1+2*(r.val : ℤ),a.2+2*(r.val : ℤ)+2))
    have h : stairProfile s (bendPos s (site p) v) e := ⟨r,Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨⟨l,u⟩,_⟩ := stair_box hs h
    refine ⟨e,?_,h⟩
    have eq : e=(false,(e.2.1,1000*(site p).2+2*((rowLane v i).val : ℤ))) := by
      dsimp [e,a,bendPos,rowLane,r]; rw [htop]; congr 2; omega
    rw [eq]; exact patch_row hs p _ _ l u

private theorem meet_col {s : ℕ} (hs : s=2 ∨ s=3) (p : Patch s) (v : Chunk s) (i : Fin s) :
    ∃ e, (drawBase s (colBase p (colLane hs v i))).ink e ∧ stairProfile s (bendPos s (site p) v) e := by
  let a := bendPos s (site p) v
  let e : Key := (true,(a.1+2*(i.val : ℤ),a.2+2*(i.val : ℤ)))
  have h : stairProfile s (bendPos s (site p) v) e := ⟨i,Or.inr (Or.inl rfl)⟩
  obtain ⟨_,l,u⟩ := stair_box hs h
  refine ⟨e,?_,h⟩
  have eq : e=(true,(1000*(site p).1+2*((colLane hs v i).val : ℤ),e.2.2)) := by
    dsimp [e,a,bendPos,colLane]; congr 2; ring
  rw [eq]; exact patch_col hs p _ _ l u

theorem grid_separation {s : ℕ} (hs : s=2 ∨ s=3) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), InB (2*s) G ∧ ¬ InBm (2*s) G := by
  refine witness (2*s) (fun a : Base => (drawBase s a).path) (fun b : Outer s => (drawOuter b).path)
    (fun a => base_valid hs _ _) (fun b => stair_valid hs _) ?_ ?_
    (fun b i => participants hs b (indices s i)) (fun b => (part_inj hs b).comp (indices s).injective) ?_ ?_
  · intro x y h
    obtain ⟨e,he,hy⟩ := (Pen.meet (base_units _ hs _ _) (base_units _ hs _ _)).mp h
    exact base_separate hs x y he hy
  · intro x y h
    obtain ⟨e,he,hy⟩ := (Pen.meet (stair_units hs _) (stair_units hs _)).mp h
    exact outer_separate hs x y he hy
  · intro b i
    apply (Pen.meet (base_units _ hs _ _) (stair_units hs _)).mpr
    change ∃ e, (drawBase s (participants hs b (indices s i))).ink e ∧ (drawOuter b).ink e
    cases indices s i with
    | inl r =>
      obtain ⟨e,ha,hb⟩ := meet_row hs b.1 b.2 r
      exact ⟨e,ha,(stair_profile hs _ _).mpr hb⟩
    | inr r =>
      obtain ⟨e,ha,hb⟩ := meet_col hs b.1 b.2 r
      exact ⟨e,ha,(stair_profile hs _ _).mpr hb⟩
  · rcases hs with rfl|rfl <;> norm_num [Base,Outer,Patch,Chunk,Per,Gp,Lane]

end X1EPG

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05998.main := by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact X1EPG.grid_separation (s:=2) (Or.inl rfl)
  · exact X1EPG.grid_separation (s:=3) (Or.inr rfl)
