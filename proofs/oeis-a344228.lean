import OMAStatements.S_oeis_a344228
-- Credit: @FahadSirafy
-- AI assistance: OpenAI Codex
-- A344228, the total number of linear intervals in type-B Cambrian lattices.
namespace A344228
open Relation (ReflTransGen TransGen)
open Function (Bijective Injective update_of_ne)
open Finset (card_le_card disjoint_left mem_Icc mem_Iic mem_Ioo mem_filter)
open Finset (mem_image mem_insert mem_inter mem_range mem_sdiff mem_singleton)
open Finset (mem_symmDiff mem_union mem_univ mul_sum sum_congr)
open Fintype (ofFinite)
open List (mem_map mem_toFinset)
open Nat (add_sub_cancel card_congr card_sigma lt_succ_self sub_le succ_lt_succ)
open Nat (zero_le)
open Equiv (ofBijective permCongrHom)
open Equiv.Perm (inv_def mul_apply)
open scoped Classical
abbrev Coloring := ℕ → Bool
abbrev lowerSide : Coloring := fun _ => false
abbrev Word (n : ℕ) := List (Fin n)

namespace Polygon
def Alternates (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
  (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
  (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
  (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a)
def position (M : ℕ) (upper : Coloring) (x : ℕ) : ℕ :=
  if upper x then 2 * M + 1 - x else x
abbrev Chord := ℕ × ℕ
def Crosses (M : ℕ) (upper : Coloring) (e f : Chord) : Prop :=
  Alternates (position M upper e.1) (position M upper e.2)
    (position M upper f.1) (position M upper f.2)
structure Quad (M : ℕ) where
  a : ℕ
  i : ℕ
  j : ℕ
  c : ℕ
  ai : a < i
  ij : i < j
  jc : j < c
  bound : c ≤ M
set_option maxHeartbeats 4000000 in
theorem quadrilateral_crossings {M : ℕ} (u : Coloring) (q : Quad M) :
    ¬ Crosses M u (q.a,q.i) (q.j,q.c) ∧
    (Crosses M u (q.a,q.j) (q.i,q.c) ↔ u q.i = u q.j) ∧
    (Crosses M u (q.a,q.c) (q.i,q.j) ↔ u q.i ≠ u q.j) := by
  obtain ⟨a,i,j,c,hai,hij,hjc,hc⟩ := q
  dsimp
  cases ha : u a <;> cases hi : u i <;> cases hj : u j <;> cases hd : u c <;>
    simp [Crosses, position, Alternates, ha, hi, hj, hd] <;> omega
set_option maxHeartbeats 8000000 in
theorem crosses_side {a b c d x y : ℕ} (hd : Alternates a c b d)
    (hs : Alternates a b x y) : Alternates a c x y ∨ Alternates b d x y := by
  unfold Alternates at *
  rcases hd with h|h|h|h|h|h|h|h <;> rcases hs with s|s|s|s|s|s|s|s <;> omega
def Valid (M : ℕ) (e : Chord) : Prop := e.1 < e.2 ∧ e.2 ≤ M
structure Triangulation (M : ℕ) (u : Coloring) where
  edges : Set Chord
  valid : ∀ e ∈ edges, Valid M e
  compatible : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Crosses M u e f
  maximal : ∀ e, Valid M e → (∀ f ∈ edges, ¬ Crosses M u e f) → e ∈ edges
theorem Triangulation.eq_of_subset {M u} {S T : Triangulation M u} (h : S.edges ⊆ T.edges) : S=T := by
  have back e (he : e∈T.edges) := S.maximal e (T.valid _ he) (fun f hf => T.compatible _ he _ (h hf))
  cases S; cases T; congr 1
  exact Set.Subset.antisymm h back
theorem Triangulation.exists_lost {M u} {S T : Triangulation M u} (ne : S≠T) :
    ∃ e, e∈S.edges ∧ e∉T.edges := by
  by_contra! h
  exact ne (Triangulation.eq_of_subset (fun _ => h _))
def Triangulation.relabel {M N u v} (T : Triangulation M u) (f : Chord → Chord)
    (valid : ∀ {e}, Valid M e → Valid N (f e))
    (onto : ∀ {e}, Valid N e → ∃ d, Valid M d ∧ f d=e)
    (cross : ∀ {e d}, Valid M e → Valid M d → (Crosses N v (f e) (f d) ↔ Crosses M u e d)) :
    Triangulation N v where
  edges := f '' T.edges
  valid := by rintro _ ⟨e,he,rfl⟩; exact valid (T.valid e he)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨d,hd,rfl⟩
    exact (cross (T.valid _ he) (T.valid _ hd)).not.mpr (T.compatible _ he _ hd)
  maximal := by
    intro e ve safe
    obtain ⟨d,vd,rfl⟩ := onto ve
    refine ⟨d,T.maximal d vd ?_,rfl⟩
    exact fun a ha h => safe _ ⟨a,ha,rfl⟩ ((cross vd (T.valid _ ha)).mpr h)
def Boundary (M : ℕ) (u : Coloring) (e : Chord) : Prop :=
  Valid M e ∧ ∀ f, Valid M f → ¬ Crosses M u e f
set_option maxHeartbeats 1000000 in
theorem crossingPattern {M a b x y} (u : Coloring) (ab : a < b) (bm : b ≤ M) (xy : x < y) (ym : y ≤ M) :
    Crosses M u (a,b) (x,y) ↔
      (a<x ∧ x<b ∧ ((b<y ∧ u x=u b) ∨ (y<b ∧ u x≠u y))) ∨
      (x<a ∧ a<y ∧ ((y<b ∧ u a=u y) ∨ (b<y ∧ u a≠u b))) := by
  have eqn (r : ℕ) (bound : r≤M) : 2*M+1-r+r=2*M+1 := Nat.sub_add_cancel (by omega)
  have e₁ := eqn a (by omega); have e₂ := eqn b bm
  have e₃ := eqn x (by omega); have e₄ := eqn y ym
  by_cases ha : a=x <;> by_cases hb : a=y <;> by_cases hc : b=x <;> by_cases hd : b=y
  all_goals try (subst_vars; simp [Crosses,Alternates] <;> omega)
  all_goals cases ua : u a <;> cases ub : u b <;> cases ux : u x <;> cases uy : u y <;>
    simp [Crosses,position,Alternates,ua,ub,ux,uy] <;> omega
theorem rimPattern {M a b} (u : Coloring) (ab : a<b) (bm : b≤M) :
    Boundary M u (a,b) ↔ ∃ s : Bool,(0<a → u a=s) ∧ (b<M → u b=s) ∧
      ∀ z,a<z → z<b → u z≠s := by
  constructor
  · intro rim
    have no {x y : ℕ} (xy : x<y) (ym : y≤M) :=
      (crossingPattern u ab bm xy ym).not.mp (rim.2 _ ⟨xy,ym⟩)
    by_cases l : 0<a
    · refine ⟨u a,by simp,fun h => ?_,fun z az zb => ?_⟩
      · have := no (by omega : 0<M) le_rfl;grind
      · have := no (by omega : 0<z) (by omega : z≤M);grind
    by_cases r : b<M
    · refine ⟨u b,by grind,by simp,fun z az zb=>?_⟩
      have := no (by omega : z<M) le_rfl;grind
    refine ⟨!(u 1),by grind,by grind,fun z az zb=>?_⟩
    by_cases k : 1<z
    · have := no k (by omega : z≤M);grind
    · have : z=1:=by omega
      subst z;cases u 1 <;> decide
  · rintro ⟨s,lo,hi,gap⟩
    refine ⟨⟨ab,bm⟩,?_⟩
    rintro ⟨x,y⟩ ⟨xy,ym⟩ c
    change x<y at xy;change y≤M at ym
    have h := (crossingPattern u ab bm xy ym).mp c
    cases s <;> grind
section
variable {M} (q : Quad M) (u : Coloring)
include q u
def Quad.r := if u q.i = u q.j then q.j else q.c
def Quad.s := if u q.i = u q.j then q.c else q.j
theorem Quad.cross :
    Crosses M u (q.a, q.r u) (q.i, q.s u) := by
  obtain ⟨_,h,k⟩ := quadrilateral_crossings u q
  by_cases eq : u q.i = u q.j <;> simp [r, s, eq, h, k]
theorem Quad.bounds :
    q.a < q.i ∧ q.i < q.r u ∧ q.i < q.s u ∧ q.r u ≤ M ∧ q.s u ≤ M := by
  obtain ⟨a,i,j,c,hai,hij,hjc,hc⟩ := q
  simp only [r, s]
  split <;> omega
end
structure Flip {M u} (q : Quad M) (T U : Triangulation M u) : Prop where
  exchange :
    (((q.a, q.r u) ∈ T.edges ∧ (q.i, q.s u) ∈ U.edges) ∨
     ((q.i, q.s u) ∈ T.edges ∧ (q.a, q.r u) ∈ U.edges))
  outside : ∀ e, e ≠ (q.a, q.r u) → e ≠ (q.i, q.s u) → (e ∈ T.edges ↔ e ∈ U.edges)
theorem Flip.symm {M u} {q : Quad M} {T U : Triangulation M u} (f : Flip q T U) :
    Flip q U T where
  exchange := by rcases f.exchange with ⟨h,k⟩|⟨h,k⟩; exact Or.inr ⟨k,h⟩; exact Or.inl ⟨k,h⟩
  outside e h k := (f.outside e h k).symm
theorem alternates_swap₁ {a b c d} : Alternates a b c d → Alternates b a c d := by
  simp only [Alternates, or_left_comm, or_comm, imp_self]
theorem alternates_swap₂ {a b c d} : Alternates a b c d → Alternates a b d c := by
  simp only [Alternates, or_left_comm, or_comm, imp_self]
theorem alternates_comm {a b c d} : Alternates a b c d → Alternates c d a b := by
  simp only [Alternates, or_assoc, or_left_comm, or_comm, imp_self]
section
variable {M u} {q : Quad M} {T U : Triangulation M u} (f : Flip q T U)
include f
set_option maxHeartbeats 1000000 in
theorem Flip.commonSide
    {e : Chord} {x y : ℕ} (hv : Valid M e) (hx : x = q.a ∨ x = q.r u)
    (hy : y = q.i ∨ y = q.s u)
    (ends : e = (x,y) ∨ e = (y,x)) : e ∈ T.edges ∧ e ∈ U.edges := by
  suffices one : ∀ {V W : Triangulation M u}, Flip q V W → e ∈ V.edges from ⟨one f,one f.symm⟩
  intro V W g;apply V.maximal _ hv
  intro d h c
  have xy : Crosses M u (x,y) d := by rcases ends with rfl|rfl;exact c;exact alternates_swap₁ c
  have left : d≠(q.a,q.r u) := by grind [Crosses,Alternates]
  have right : d≠(q.i,q.s u) := by grind [Crosses,Alternates]
  have w:=(g.outside d left right).mp h
  have cross := q.cross u
  have ends : Crosses M u (q.a,q.r u) d ∨ Crosses M u (q.i,q.s u) d := by
    unfold Crosses at *
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact crosses_side cross xy
    · exact (crosses_side (alternates_swap₂ cross) xy).imp id alternates_swap₁
    · exact (crosses_side (alternates_swap₁ cross) xy).imp alternates_swap₁ id
    · exact (crosses_side (alternates_swap₁ (alternates_swap₂ cross)) xy).imp alternates_swap₁ alternates_swap₁
  rcases g.exchange with ⟨a,b⟩|⟨b,a⟩
  · exact ends.elim (V.compatible _ a _ h) (W.compatible _ b _ w)
  · exact ends.elim (W.compatible _ a _ w) (V.compatible _ b _ h)
theorem Flip.rails :
    ((q.i,q.r u)∈T.edges ∧ (q.i,q.r u)∈U.edges) ∧ ((q.a,q.s u)∈T.edges ∧ (q.a,q.s u)∈U.edges) := by
  have b:=q.bounds u
  exact ⟨f.commonSide ⟨b.2.1,b.2.2.2.1⟩ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
    f.commonSide ⟨b.1.trans b.2.2.1,b.2.2.2.2⟩ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)⟩
theorem Flip.carry {R : Chord→Prop}
    (h : ∀ e∈T.edges,R e) (lift : R (q.i,q.r u) → R (q.a,q.s u) → R (q.a,q.r u) ∧ R (q.i,q.s u)) :
    ∀ e∈U.edges,R e := by
  have z:=lift (h _ f.rails.1.1) (h _ f.rails.2.1)
  intro e m
  by_cases a:e=(q.a,q.r u)
  · exact a ▸ z.1
  by_cases b:e=(q.i,q.s u)
  · exact b ▸ z.2
  exact h _ ((f.outside e a b).mpr m)
end
def Quad.opposite {M} (q : Quad M) : Quad M where
  a := M-q.c
  i := M-q.j
  j := M-q.i
  c := M-q.a
  ai := by have := q.bound; have := q.jc; omega
  ij := by have := q.bound; have := q.jc; have := q.ij; omega
  jc := by have := q.bound; have := q.jc; have := q.ij; have := q.ai; omega
  bound := sub_le ..
inductive OrbitFlip {M u} (q : Quad M) (T U : Triangulation M u) : Prop
  | single (f : Flip q T U)
  | paired {W : Triangulation M u} (f : Flip q T W) (g : Flip q.opposite W U)
def Anchored {M u} (p : ℕ) (T U : Triangulation M u) : Prop :=
  ∃ q : Quad M, q.i = p ∧ OrbitFlip q T U
theorem OrbitFlip.preserve {M u} {q : Quad M} {T U : Triangulation M u}
    (f : OrbitFlip q T U) (hp : q.i < M - q.i) {e : Chord} (he : e.2 ≤ q.i) :
    e ∈ T.edges ↔ e ∈ U.edges := by
  have h := q.bounds u
  have left := fun {V W : Triangulation M u} (s : Flip q V W) =>
    s.outside e (by rintro rfl; dsimp at he; omega) (by rintro rfl; dsimp at he; omega)
  cases f with
  | single s => exact left s
  | paired s t =>
    apply (left s).trans
    apply t.outside
    all_goals
      rintro rfl
      simp only [Quad.r, Quad.s, Quad.opposite] at he
      by_cases hbank : u (M-q.j) = u (M-q.i) <;> simp [hbank] at he <;> (have := q.ai; omega)
theorem path_preserve {M u p} {T U : Triangulation M u} (hp : p < M-p)
    (h : ReflTransGen (Anchored p) T U) {e : Chord} (he : e.2 ≤ p) :
    e ∈ T.edges ↔ e ∈ U.edges := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨q,rfl,f⟩ := h
    exact ih.trans (f.preserve hp he)
def Spanning {M u} (T U : Triangulation M u) : Prop :=
  ∀ e ∈ T.edges, e ∈ U.edges → Boundary M u e
theorem OrbitFlip.smallSide {M u} {q : Quad M} {T U : Triangulation M u}
    (f : OrbitFlip q T U) : (q.a,q.i) ∈ T.edges := by
  have v : Valid M (q.a,q.i) :=
    ⟨q.ai, le_trans (Nat.le_of_lt (lt_trans q.ij q.jc)) q.bound⟩
  cases f with
  | single s => exact (s.commonSide v (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1
  | paired s _ => exact (s.commonSide v (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1
theorem boundary_at_step {M u p} {S T U V : Triangulation M u} {q : Quad M}
    (hp : p < M-p) (hS : ReflTransGen (Anchored p) S T)
    (hU : OrbitFlip q T U) (hi : q.i = p)
    (hV : ReflTransGen (Anchored p) U V) (sp : Spanning S V) :
    Boundary M u (q.a,p) := by
  subst p
  have ed := hU.smallSide
  exact sp _ ((path_preserve hp hS (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mpr ed)
    ((path_preserve hp hV (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mp
      ((hU.preserve hp (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mp ed))
theorem boundary_lower_unique {M p a b : ℕ} {u : Coloring} (hp : p<M)
    (ha : Boundary M u (a,p)) (hb : Boundary M u (b,p)) : a=b := by
  obtain ⟨s,ls,rs,gs⟩ := (rimPattern u ha.1.1 ha.1.2).mp ha
  obtain ⟨t,lt,rt,gt⟩ := (rimPattern u hb.1.1 hb.1.2).mp hb
  have ap : a<p := ha.1.1
  have bp : b<p := hb.1.1
  have := gs b; have := gt a; have := rs hp; have := rt hp
  grind
def imageChord (φ : ℕ → ℕ) (e : Chord) : Chord :=
  (min (φ e.1) (φ e.2), max (φ e.1) (φ e.2))
def Away (M a p x : ℕ) : Prop := x ≠ a ∧ x ≠ p ∧ x ≠ M-a ∧ x ≠ M-p

abbrev Half (M : ℕ) := Triangulation M lowerSide
theorem sorted_cross {M a b x y : ℕ} (ab : a < b) (xy : x < y) :
    Crosses M lowerSide (a,b) (x,y) ↔
      a < x ∧ x < b ∧ b < y ∨ x < a ∧ a < y ∧ y < b := by
  simp only [Crosses, position, Bool.false_eq_true, if_false, Alternates]
  omega

theorem outerEdge {M : ℕ} (pos : 0 < M) (T : Half M) : (0,M) ∈ T.edges := by
  apply T.maximal _ ⟨pos,le_rfl⟩
  rintro ⟨x,y⟩ he
  obtain ⟨lt,hi⟩ := T.valid _ he
  change y ≤ M at hi
  rw [sorted_cross pos lt]
  omega

end Polygon
namespace Local
open Polygon
def chordList (M : ℕ) : List Chord :=
  (List.range (M+1)).flatMap fun a =>
    ((List.range (M+1)).filter (fun b => decide (a<b))).map (fun b => (a,b))
theorem mem_chordList {M : ℕ} (e : Chord) : e ∈ chordList M ↔ Valid M e := by
  obtain ⟨a,b⟩ := e
  simp [chordList,Valid]
  omega
noncomputable def code {M u} (T : Triangulation M u) : Finset Chord := by
  exact (chordList M).toFinset.filter fun e => e∈T.edges
@[simp] theorem mem_code {M u} (T : Triangulation M u) (e : Chord) : e ∈ code T ↔ e∈T.edges := by
  simp only [code,mem_filter,mem_toFinset,mem_chordList]
  exact ⟨And.right,fun h => ⟨T.valid _ h,h⟩⟩
end Local
namespace Polygon
section
open Local
end
def halfTurn (h v : ℕ) := if v < h then v+h else v-h
def orderedChord (x y : ℕ) : Chord := (min x y,max x y)
theorem image_ordered (f : ℕ→ℕ) (x y : ℕ) :
    imageChord f (orderedChord x y) = orderedChord (f x) (f y) := by
  grind [imageChord, orderedChord]
theorem image_valid_of_inverse {M N e} (f g : ℕ→ℕ) (v : Valid M e)
    (bound : ∀ x, x≤M → f x≤N) (inv : ∀ x, x≤M → g (f x)=x) : Valid N (imageChord f e) := by
  grind [Valid, imageChord]
theorem image_undo {M e} (f g : ℕ→ℕ) (v : Valid M e) (inv : ∀ x, x≤M → g (f x)=x) :
    imageChord g (imageChord f e)=e := by
  change imageChord _ (orderedChord _ _)=_
  rw [image_ordered,inv _ (v.1.le.trans v.2),inv _ v.2]
  exact Prod.ext (min_eq_left v.1.le) (max_eq_right v.1.le)
theorem positioned_sorted {M u a b x y} :
    Crosses M u (orderedChord a b) (orderedChord x y) ↔ Crosses M u (a,b) (x,y) := by
  grind [orderedChord, Crosses, alternates_swap₁, alternates_swap₂]
def HalfTurnInvariant {h : ℕ} (T : Triangulation (2*h-1) lowerSide) : Prop :=
  ∀ e ∈ T.edges, orderedChord (halfTurn h e.1) (halfTurn h e.2) ∈ T.edges
def turnChord (h : ℕ) := imageChord (halfTurn h)
theorem turn_double {h} (hh : 0<h) {e : Chord} (v : Valid (2*h-1) e) :
    turnChord h (turnChord h e) = e := by
  apply image_undo _ _ v
  intro x hx; unfold halfTurn;split_ifs <;> omega
theorem fixed_turn_diameter {h a b} (hh : 0<h) (ab : a<b) (bh : b<2*h)
    (fixed : turnChord h (a,b)=(a,b)) : a<h ∧ b=a+h := by
  dsimp [turnChord,imageChord,halfTurn] at fixed
  split_ifs at fixed <;> simp only [Prod.mk.injEq] at fixed <;> omega

def oppHalf (h : ℕ) (e : Chord) : Chord :=
  if e.2 = h then (0,h+e.1) else (h+e.1,h+e.2)
theorem oppHalf_valid {h a b : ℕ} (ab : a<b) (bh : b≤h) :
    Valid (2*h-1) (oppHalf h (a,b)) := by
  dsimp [Valid,oppHalf]
  split <;> dsimp <;> omega
section
variable {h a b x y : ℕ} (ab : a<b) (bh : b≤h) (xy : x<y) (yh : y≤h)
include ab bh xy yh
theorem oppHalf_cross :
    Crosses (2*h-1) lowerSide (oppHalf h (a,b)) (oppHalf h (x,y)) ↔
    Crosses h lowerSide (a,b) (x,y) := by
  rw [sorted_cross ab xy]
  dsimp [oppHalf]
  split <;> split <;> rw [sorted_cross (by omega) (by omega)] <;> omega
theorem cross_halves :
    ¬Crosses (2*h-1) lowerSide (a,b) (oppHalf h (x,y)) := by
  dsimp [oppHalf]
  split <;> rw [sorted_cross ab (by omega)] <;> omega
end
section
variable {h a b : ℕ}
theorem oppHalf_turn (ab : a<b) (bh : b≤h) :
    orderedChord (halfTurn h a) (halfTurn h b) = oppHalf h (a,b) := by
  dsimp [orderedChord,halfTurn,oppHalf]
  split_ifs <;> ext <;> dsimp <;> omega
theorem oppHalf_twice (ab : a<b) (bh : b≤h) :
    orderedChord (halfTurn h (oppHalf h (a,b)).1) (halfTurn h (oppHalf h (a,b)).2) = (a,b) := by
  dsimp [orderedChord,halfTurn,oppHalf]
  split_ifs <;> ext <;> dsimp <;> omega
theorem inside_halves (hh : 0<h) (ab : a<b) (bh : b<2*h)
    (hc : ¬Crosses (2*h-1) lowerSide (a,b) (0,h)) :
    b ≤ h ∨ ∃ x y, x<y ∧ y≤h ∧ oppHalf h (x,y) = (a,b) := by
  rw [sorted_cross ab hh] at hc
  by_cases bsmall : b≤h
  · exact Or.inl bsmall
  right
  by_cases zero : a=0
  · exact ⟨b-h,h,by omega,le_rfl,by simp [oppHalf,zero]; omega⟩
  · exact ⟨a-h,b-h,by omega,by omega,by simp [oppHalf, show b-h≠h by omega]; omega⟩
end
def glueHalf {h : ℕ} (hh : 0<h) (T : Half h) : Half (2*h-1) where
  edges := T.edges ∪ oppHalf h '' T.edges
  valid := by
    rintro ⟨a,b⟩ (he|⟨⟨x,y⟩,hf,he⟩)
    · obtain ⟨ab,bh⟩ := T.valid _ he
      change b≤h at bh
      exact ⟨ab,by change b≤2*h-1; omega⟩
    · rw [←he]
      exact oppHalf_valid (T.valid _ hf).1 (T.valid _ hf).2
  compatible := by
    rintro e (he|⟨⟨a,b⟩,he,rfl⟩) f (hf|⟨⟨x,y⟩,hf,rfl⟩)
    · exact T.compatible _ he _ hf
    · exact cross_halves (T.valid _ he).1 (T.valid _ he).2 (T.valid _ hf).1 (T.valid _ hf).2
    · exact fun bad => cross_halves (T.valid _ hf).1 (T.valid _ hf).2
        (T.valid _ he).1 (T.valid _ he).2 (alternates_comm bad)
    · exact (oppHalf_cross (T.valid _ he).1 (T.valid _ he).2
        (T.valid _ hf).1 (T.valid _ hf).2).not.mpr (T.compatible _ he _ hf)
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ ok
    change b ≤ 2*h-1 at bh
    have outer := ok _ (Or.inl (outerEdge hh T))
    rcases inside_halves hh ab (by omega) outer with half|⟨x,y,xy,yh,eq⟩
    · exact Or.inl (T.maximal _ ⟨ab,half⟩ (fun f hf => ok _ (Or.inl hf)))
    · refine Or.inr ⟨(x,y),T.maximal _ ⟨xy,yh⟩ ?_,eq⟩
      rintro ⟨s,t⟩ he cross
      apply ok _ (Or.inr ⟨_,he,rfl⟩)
      rw [←eq]
      exact (oppHalf_cross xy yh (T.valid _ he).1 (T.valid _ he).2).mpr cross
theorem glue_symmetric {h} (hh : 0<h) (T : Half h) : HalfTurnInvariant (glueHalf hh T) := by
  rintro ⟨a,b⟩ (he|⟨⟨x,y⟩,hf,eq⟩)
  · exact Or.inr ⟨_,he,(oppHalf_turn (T.valid _ he).1 (T.valid _ he).2).symm⟩
  · have := oppHalf_twice (T.valid _ hf).1 (T.valid _ hf).2
    rw [eq] at this
    rw [this]
    exact Or.inl hf
theorem mem_glue_lower {h a b : ℕ} (hh : 0<h) (T : Half h) (bh : b≤h) :
    (a,b) ∈ (glueHalf hh T).edges ↔ (a,b) ∈ T.edges := by
  refine ⟨fun he => T.maximal _ ⟨((glueHalf hh T).valid _ he).1,bh⟩ ?_,Or.inl⟩
  exact fun f hf => (glueHalf hh T).compatible _ he f (Or.inl hf)
def cutHalf {h} (hh : 0<h) (U : Half (2*h-1)) (d : (0,h)∈U.edges) : Half h where
  edges := {e | e.2≤h ∧ e∈U.edges}
  valid _ e := ⟨(U.valid _ e.2).1,e.1⟩
  compatible _ e _ f := U.compatible _ e.2 _ f.2
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ safe
    change a<b at ab
    change b≤h at bh
    refine ⟨bh,U.maximal _ ⟨ab,by change b≤2*h-1;omega⟩ ?_⟩
    rintro ⟨x,y⟩ e
    by_cases yh : y≤h
    · exact safe _ ⟨yh,e⟩
    · have xy : x<y := (U.valid _ e).1
      have no := (sorted_cross hh xy).not.mp (U.compatible _ d _ e)
      rw [sorted_cross ab xy]
      omega
theorem glue_cut {h} (hh : 0<h) (U : Half (2*h-1)) (d : (0,h)∈U.edges)
    (hs : HalfTurnInvariant U) : glueHalf hh (cutHalf hh U d)=U := by
  apply Triangulation.eq_of_subset
  rintro e (he|⟨⟨a,b⟩,he,rfl⟩)
  · exact he.2
  · have v:=(cutHalf hh U d).valid _ he
    simpa only [oppHalf_turn v.1 v.2] using hs _ he.2
end Polygon

namespace Polygon.Cyclic
def shift (N s x : ℕ) := if x+s < N then x+s else x+s-N
def chordMap (f : ℕ → ℕ) (e : Chord) := orderedChord (f e.1) (f e.2)
private def around (a b c : ℕ) := a<b ∧ b<c ∨ b<c ∧ c<a ∨ c<a ∧ a<b
private theorem around_shift {N s a b c : ℕ} (_hs : s ≤ N) (ha : a<N) (hb : b<N) (hc : c<N) :
    around (shift N s a) (shift N s b) (shift N s c) ↔ around a b c := by
  dsimp [shift]; split_ifs <;> unfold around <;> omega
private theorem alternates_around (a b c d : ℕ) :
    Alternates a b c d ↔ (around a c b ∧ around b d a ∨ around a d b ∧ around b c a) := by
  unfold Alternates around
  omega
theorem rot_cross {N s a b c d : ℕ} (hs : s ≤ N) (ha : a<N) (hb : b<N) (hc : c<N) (hd : d<N) :
    Crosses (N-1) lowerSide (chordMap (shift N s) (a,b)) (chordMap (shift N s) (c,d)) ↔
    Crosses (N-1) lowerSide (a,b) (c,d) := by
  change Crosses _ _ (orderedChord _ _) (orderedChord _ _) ↔ Alternates a b c d
  rw [positioned_sorted]
  change Alternates (shift N s a) (shift N s b) (shift N s c) (shift N s d) ↔ Alternates a b c d
  rw [alternates_around,alternates_around,around_shift hs ha hc hb,
    around_shift hs hb hd ha,around_shift hs ha hd hb,around_shift hs hb hc ha]
end Polygon.Cyclic

namespace TypeB
abbrev Grp (n : ℕ) := (CoxeterMatrix.B n).Group
abbrev csB (n : ℕ) := (CoxeterMatrix.B n).toCoxeterSystem
noncomputable abbrev simple {n} (i : Fin n) := (csB n).simple i
abbrev Letter (n : ℕ) := {p : ℕ × Bool // p.1 < n}
def step (n i : ℕ) (p : ℕ × Bool) : ℕ × Bool :=
  if i + 1 < n then
    if p.1 = i then (i + 1, p.2) else if p.1 = i + 1 then (i, p.2) else p
  else if p.1 = i then (i, !p.2) else p
private theorem step_bounded {n i : ℕ} (hi : i < n) {p : ℕ × Bool} (hp : p.1 < n) :
    (step n i p).1 < n := by
  unfold step
  split_ifs <;> simp_all
private theorem step_involutive (n i : ℕ) (p : ℕ × Bool) :
    step n i (step n i p) = p := by
  rcases p with ⟨k, b⟩
  by_cases hi : i + 1 < n <;> by_cases hk : k = i <;> by_cases hk' : k = i + 1 <;>
    simp (disch := omega) [step, *]
def generator {n : ℕ} (i : Fin n) : Equiv.Perm (Letter n) where
  toFun p := ⟨step n i p.val, step_bounded i.isLt p.property⟩
  invFun p := ⟨step n i p.val, step_bounded i.isLt p.property⟩
  left_inv p := Subtype.ext (step_involutive n i p.val)
  right_inv p := Subtype.ext (step_involutive n i p.val)
@[simp] theorem generator_val {n : ℕ} (i : Fin n) (x : Letter n) :
    (generator i x).val = step n i x.val := rfl
@[simp] theorem generator_inv {n : ℕ} (i : Fin n) : (generator i)⁻¹ = generator i := rfl
section
variable {n i k : ℕ} {b : Bool}
private theorem step_up (hi : i + 1 < n) (h : k = i) :
    step n i (k, b) = (i + 1, b) := by simp [step, hi, h]
private theorem step_down (hi : i + 1 < n) (h : k = i + 1) :
    step n i (k, b) = (i, b) := by simp [step, hi, h]
private theorem step_fix (h : k ≠ i) (h' : k ≠ i + 1) :
    step n i (k, b) = (k, b) := by simp [step, h, h']
private theorem representationStepFlip (hi : ¬ i + 1 < n) (h : k = i) :
    step n i (k, b) = (i, !b) := by simp [step, hi, h]
end
section
variable {n : ℕ} {i j : Fin n}
include n
private theorem two_relation (h : i.val + 1 < j.val) :
    (generator i * generator j) ^ 2 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (k, b)))) = (k, b)
  have hi := i.isLt
  have hj := j.isLt
  by_cases hlast : j.val + 1 < n <;>
    by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = i.val + 1 <;>
    by_cases hk₃ : k = j.val <;> by_cases hk₄ : k = j.val + 1 <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix, representationStepFlip, Bool.not_not] <;> congr 1 <;> omega)
private theorem three_relation 
    (hadj : i.val + 1 = j.val) (hj : j.val + 1 < n) :
    (generator i * generator j) ^ 3 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (step n i (step n j (k, b)))))) = (k, b)
  by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = j.val <;> by_cases hk₃ : k = j.val + 1 <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix] <;> congr 1 <;> omega)
private theorem four_relation 
    (hadj : i.val + 1 = j.val) (hj : j.val + 1 = n) :
    (generator i * generator j) ^ 4 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (step n i (step n j
    (step n i (step n j (k, b)))))))) = (k, b)
  by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = j.val <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix, representationStepFlip, Bool.not_not] <;> congr 1 <;> omega)
private theorem rel_of_lt (h : i < j) :
    (generator i * generator j) ^ ((CoxeterMatrix.B n) i j) = 1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := h
  change (_ * _) ^ (if i = j then 1 else if
    (i.val = n - 1 ∧ j.val = n - 2 ∨ j.val = n - 1 ∧ i.val = n - 2) then 4
    else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) = 1
  rw [if_neg h.ne]
  split_ifs with hex hneigh
  · exact four_relation (by omega) (by omega)
  · exact three_relation (by omega) (by omega)
  · exact two_relation (by omega)
end
theorem generator_relations (n : ℕ) : (CoxeterMatrix.B n).IsLiftable (@generator n) := by
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact rel_of_lt h
  · subst j
    rw [(CoxeterMatrix.B n).diagonal, pow_one]
    exact inv_mul_cancel (generator i)
  · rw [(CoxeterMatrix.B n).symmetric]
    have hrev := congrArg Inv.inv (rel_of_lt h)
    simpa only [← inv_pow, mul_inv_rev, generator_inv, inv_one] using hrev
noncomputable def representation (n : ℕ) : Grp n →* Equiv.Perm (Letter n) :=
  (csB n).lift ⟨generator, generator_relations n⟩
@[simp] theorem representation_simple {n : ℕ} (i : Fin n) :
    representation n (simple i) = generator i :=
  (csB n).lift_apply_simple _ i
def opposite {n : ℕ} (p : Letter n) : Letter n := ⟨(p.val.1, !p.val.2), p.property⟩
def signedPermutations (n : ℕ) : Subgroup (Equiv.Perm (Letter n)) where
  carrier := {p | ∀ x, p (opposite x) = opposite (p x)}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := by
    change p (q (opposite x)) = opposite (p (q x))
    rw [hq, hp]
  inv_mem' {p} hp x := by
    apply p.injective
    rw [hp (p⁻¹ x)]
    simp
private theorem generator_signed {n : ℕ} (i : Fin n) : generator i ∈ signedPermutations n := by
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (k, !b) = ((step n i (k, b)).1, !(step n i (k, b)).2)
  by_cases hi : i.val + 1 < n <;> by_cases h : k = i.val <;> by_cases h' : k = i.val + 1 <;>
    simp [step, *]
theorem representation_signed {n : ℕ} (w : Grp n) :
    representation n w ∈ signedPermutations n := by
  apply (csB n).simple_induction w
  · intro i
    rw [representation_simple]
    exact generator_signed i
  · simp
  · intro x y hx hy
    rw [map_mul]
    exact (signedPermutations n).mul_mem hx hy
noncomputable def signedRepresentation (n : ℕ) :
    Grp n →* signedPermutations n :=
  (representation n).codRestrict _ representation_signed
end TypeB

namespace Reading
section
open Polygon
def active (M : ℕ) (u : Coloring) (time : ℕ → ℕ) (t x : ℕ) : Prop :=
  x = 0 ∨ x = M ∨ (u x = true ↔ time x ≤ t)
def pathEdge (P : ℕ → Prop) (a b : ℕ) : Prop :=
  P a ∧ P b ∧ ∀ x, a < x → x < b → ¬ P x
def sweepEdges (M : ℕ) (u : Coloring) (time : ℕ → ℕ) : Set Chord :=
  {e | Valid M e ∧ ∃ t, pathEdge (active M u time t) e.1 e.2}
private theorem change_of_enter {M t s k} {u : Coloring} {v : ℕ → ℕ}
    (h₁ : ¬active M u v t k) (h₂ : active M u v s k) :
    (u k = true ∧ t < s) ∨ (u k = false ∧ s < t) := by
  unfold active at *
  cases e : u k <;> simp [e] at * <;> omega
private theorem sweep_compatible_ordered {M a b c d} {u : Coloring} {v : ℕ→ℕ}
    (he : (a,b)∈sweepEdges M u v) (hf : (c,d)∈sweepEdges M u v) (h : a≤c) :
    ¬Crosses M u (a,b) (c,d) := by
  obtain ⟨⟨ab,bm⟩,t,at',bt,tm⟩ := he
  obtain ⟨⟨cd,dm⟩,s,cs,ds,sm⟩ := hf
  change c<d at cd
  rw [crossingPattern u ab bm cd dm]
  rintro (⟨ac,cb,⟨bd,cols⟩|⟨db,cols⟩⟩|z)
  · have := change_of_enter (tm c ac cb) cs
    have := change_of_enter (sm b cb bd) bt
    grind
  · have := change_of_enter (tm c ac cb) cs
    have := change_of_enter (tm d (by omega) db) ds
    grind
  · omega
theorem sweep_compatible {M : ℕ} {u : Coloring} {v : ℕ → ℕ}
    (e : Chord) (he : e ∈ sweepEdges M u v) (f : Chord) (hf : f ∈ sweepEdges M u v) :
    ¬Crosses M u e f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  rcases le_total a c with h|h
  · exact sweep_compatible_ordered he hf h
  · exact fun hc => sweep_compatible_ordered hf he h (alternates_comm hc)
def starts (M : ℕ) (u : Coloring) (a b k : ℕ) :=
  ((k = a ∨ k = b) ∧ 0 < k ∧ k < M ∧ u k = true) ∨ (a < k ∧ k < b ∧ u k = false)
def stops (M : ℕ) (u : Coloring) (a b k : ℕ) :=
  ((k = a ∨ k = b) ∧ 0 < k ∧ k < M ∧ u k = false) ∨ (a < k ∧ k < b ∧ u k = true)
private theorem gap_at {M s} (P : ℕ→Prop) (p0 : P 0) (pm : P M) (sm : s<M) :
    ∃ l r, l ≤ s ∧ s < r ∧ r≤M ∧ pathEdge P l r := by
  let l := Nat.findGreatest P s
  have ex : ∃ r, s < r ∧ P r := ⟨M,sm,pm⟩
  obtain ⟨sr,pr⟩:=Nat.find_spec ex
  refine ⟨l,Nat.find ex,Nat.findGreatest_le s,sr,Nat.find_min' ex ⟨sm,pm⟩,
    Nat.findGreatest_spec (zero_le s) p0,pr,?_⟩
  intro i li ir hi
  by_cases k : i ≤ s
  · exact (Nat.findGreatest_is_greatest li k) hi
  · exact (Nat.find_min ex ir) ⟨by omega,hi⟩
def belowCut (u : Coloring) (e : Chord) (k : ℕ) : Bool :=
  if k ≤ e.1 then u e.1 else if e.2 ≤ k then u e.2 else !(u k)
section
variable {M : ℕ} {u : Coloring} {a b k : ℕ} (hab : a < b)
include hab
theorem cut_starts 
    (h : starts M u a b k) : belowCut u (a,b) k = true := by
  unfold belowCut
  rcases h with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩ <;> dsimp only <;> split_ifs <;> grind
theorem cut_stops 
    (h : stops M u a b k) : belowCut u (a,b) k = false := by
  unfold belowCut
  rcases h with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩ <;> dsimp only <;> split_ifs <;> grind
end
set_option maxHeartbeats 8000000 in
theorem cut_mono {M a b l r p q : ℕ} {u : Coloring}
    (hab : a < b) (hb : b ≤ M) (hlr : l < r) (hr : r ≤ M)
    (hcomp : ¬ Crosses M u (a,b) (l,r))
    (hp : starts M u a b p) (hq : stops M u a b q)
    (h : belowCut u (l,r) p = false) : belowCut u (l,r) q = false := by
  by_contra! hh
  unfold belowCut at h hh
  simp only [Bool.not_eq_false] at hh
  simp only [Crosses, position, Alternates] at hcomp
  rcases hp with ⟨rfl|rfl,h₀,hM,hu₁⟩|⟨hl,hr',hu₁⟩ <;>
    rcases hq with ⟨rfl|rfl,h₁,hN,hu₂⟩|⟨hl',hr'',hu₂⟩ <;>
    split_ifs at h hh <;> simp_all only [Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] <;>
    grind (splits := 16)

private theorem two_cuts {M u v x y t} (xi : 0<x ∧ x<M) (yi : 0<y ∧ y<M) (xy:x<y)
    (diff : decide (v x≤t)≠decide (v y≤t)) :
    ∃ e∈sweepEdges M u v,belowCut u e x=decide (v x≤t) ∧ belowCut u e y=decide (v y≤t) := by
  let P:=active M u v t
  let G k:=k=x∨x<k∧P k∧u k=decide (v x≤t)
  let s:=Nat.findGreatest G (y-1)
  have hit : G x := Or.inl rfl
  have sm : G s := Nat.findGreatest_spec (by omega : x≤y-1) hit
  have xs : x ≤ s := Nat.le_findGreatest (by omega : x≤y-1) hit
  have sy : s≤y-1 := Nat.findGreatest_le _
  obtain ⟨l,r,ls,sr,rm,path⟩:=gap_at P (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega : s<M)
  refine ⟨(l,r),⟨⟨by omega,rm⟩,t,path⟩,?_⟩
  obtain ⟨pl,pr,gap⟩:=path
  have eval {k} (ki:0<k ∧ k<M) (lk:l≤k) (kr:k≤r) : belowCut u (l,r) k=decide (v k≤t) := by
    have act : P k ↔ k=l ∨ k=r := by
      constructor
      · intro pk;by_contra! n;exact gap k (by omega) (by omega) pk
      · rintro (rfl|rfl) <;> assumption
    dsimp only [P,active] at act
    unfold belowCut; dsimp only
    split_ifs <;> grind
  constructor
  · obtain z|⟨zx,ps,col⟩ := sm
    · exact eval xi (by omega) (by omega)
    · have same : s=l := by by_contra n;exact gap s (by omega) sr ps
      simp [belowCut,←same,col,zx.le]
  · by_cases yr : y≤r
    · exact eval yi (by omega) yr
    · have ng : ¬G r := Nat.findGreatest_is_greatest sr (by omega : r≤y-1)
      have us : u r≠decide (v x≤t) := fun e=>ng (Or.inr ⟨by omega,pr,e⟩)
      simp only [belowCut,not_le.mpr (show l<y by omega),show r≤y by omega,if_true,if_false]
      grind only
theorem witness_cut {M u v x y} (xi:0 < x ∧ x < M) (yi:0 < y ∧ y < M) (tm:v y < v x) :
    ∃ e∈sweepEdges M u v,belowCut u e x=false ∧ belowCut u e y=true := by
  have no:=not_le.mpr tm
  rcases lt_trichotomy x y with xy|rfl|yx
  · simpa [no] using two_cuts (u:=u) (v:=v) (t:=v y) xi yi xy (by simp [no])
  · exact False.elim ((lt_irrefl _) tm)
  · obtain ⟨e,he,h,d⟩:=two_cuts (u:=u) (v:=v) (t:=v y) yi xi yx (by simp [no])
    exact ⟨e,he,by simpa [no] using d,by simpa using h⟩

private theorem starts_before_stops {M a b p q : ℕ} {u : Coloring} {v : ℕ→ℕ}
    (hab:a < b) (hb:b ≤ M) (inj:∀ i j,0 < i → i < M → 0 < j → j < M → v i=v j → i=j)
    (safe:∀ f∈sweepEdges M u v,¬Crosses M u (a,b) f) (st:starts M u a b p) (sp:stops M u a b q) :
    v p < v q := by
  have pi : 0 < p ∧ p < M := by unfold starts at st;omega
  have qi : 0 < q ∧ q < M := by unfold stops at sp;omega
  rcases lt_trichotomy (v p) (v q) with lt|eq|gt
  · exact lt
  · obtain rfl:=inj p q pi.1 pi.2 qi.1 qi.2 eq
    have h:=cut_starts hab st;have k:=cut_stops hab sp;grind
  · obtain ⟨⟨l,r⟩,he,lo,hi⟩:=witness_cut (u:=u) pi qi gt
    have h:=cut_mono hab hb he.1.1 he.1.2 (safe _ he) st sp lo
    rw [h] at hi;contradiction
private theorem edge_of_precedence {M a b : ℕ} {u : Coloring} {v : ℕ→ℕ}
    (hpos : ∀ k, 0<k → k<M → 0<v k) (hab : a<b) (hb : b≤M)
    (hpre : ∀ p q, starts M u a b p → stops M u a b q → v p<v q) :
    (a,b)∈sweepEdges M u v := by
  let F := (Finset.range (M+1)).filter (starts M u a b)
  let t := F.sup v
  have lo {k} (h : starts M u a b k) : v k≤t := by
    apply Finset.le_sup (f:=v)
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold starts at h;omega),h⟩
  have hi {k} (h : stops M u a b k) : t<v k := by
    apply (Finset.sup_lt_iff (hpos _ (by unfold stops at h;omega) (by unfold stops at h;omega))).mpr
    exact fun z hz=>hpre z k (mem_filter.mp hz).2 h
  have atEnd (k) (e : k=a ∨ k=b) : active M u v t k := by
    unfold active;cases z : u k <;> grind only [starts,stops]
  refine ⟨⟨hab,hb⟩,t,atEnd a (Or.inl rfl),atEnd b (Or.inr rfl),?_⟩
  intro k ak kb
  unfold active;cases z : u k <;> grind only [starts,stops]
theorem sweep_maximal {M : ℕ} {u : Coloring} {v : ℕ → ℕ}
    (hpos : ∀ k, 0 < k → k < M → 0 < v k)
    (hinj : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (e : Chord) (he : Valid M e) (hc : ∀ f ∈ sweepEdges M u v, ¬Crosses M u e f) :
    e ∈ sweepEdges M u v :=
  edge_of_precedence hpos he.1 he.2 (fun _ _ => starts_before_stops he.1 he.2 hinj hc)
theorem sweepEdges_iff_precedence {M a b : ℕ} {u : Coloring} {v : ℕ → ℕ}
    (hpos : ∀ k, 0 < k → k < M → 0 < v k)
    (hinj : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (hab : a < b) (hb : b ≤ M) :
    (a,b) ∈ sweepEdges M u v ↔ ∀ p q, starts M u a b p → stops M u a b q → v p < v q :=
  ⟨fun h _ _ => starts_before_stops hab hb hinj (sweep_compatible _ h),
    edge_of_precedence hpos hab hb⟩
def sweepTriangulation {M : ℕ} (u : Coloring) (v : ℕ → ℕ)
    (hp : ∀ k, 0 < k → k < M → 0 < v k)
    (hi : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j) :
    Triangulation M u where
  edges := sweepEdges M u v
  valid _ he := he.1
  compatible := sweep_compatible
  maximal := sweep_maximal hp hi
theorem sweep_fiber {M : ℕ} {u : Coloring} {v : ℕ → ℕ}
    (hp : ∀ k, 0 < k → k < M → 0 < v k)
    (hi : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (T : Triangulation M u) :
    T = sweepTriangulation u v hp hi ↔ ∀ e ∈ T.edges, ∀ p q,
      starts M u e.1 e.2 p → stops M u e.1 e.2 q → v p < v q := by
  constructor
  · rintro rfl e he
    exact (sweepEdges_iff_precedence hp hi he.1.1 he.1.2).mp he
  · intro h
    apply Triangulation.eq_of_subset
    intro e he
    exact (sweepEdges_iff_precedence hp hi (T.valid e he).1 (T.valid e he).2).mpr (h e he)
end

section
open Polygon TypeB
def letterRank {n : ℕ} (x : Letter n) : ℕ :=
  if x.val.2 then x.val.1+1 else 2*n-x.val.1
section
variable {n : ℕ} (x : Letter n)
theorem letterRank_bounds :
    0 < letterRank x ∧ letterRank x < 2*n+1 := by
  unfold letterRank
  have h := x.property
  split <;> omega
private theorem opposite_rank :
    letterRank (opposite x) = 2*n+1 - letterRank x := by
  grind [letterRank, opposite]
end
def rankLetter {n : ℕ} (k : ℕ) (hk₀ : 0 < k) (hk : k < 2*n+1) : Letter n :=
  if h : k ≤ n then ⟨(k-1,true), by dsimp; omega⟩
  else ⟨(2*n-k,false),by dsimp; omega⟩
@[simp] theorem rank_letterRank {n : ℕ} (k : ℕ) (h₀ : 0 < k) (h : k < 2*n+1) :
    letterRank (rankLetter k h₀ h) = k := by
  unfold rankLetter
  split <;> simp [letterRank] <;> omega
@[simp] theorem letterRank_inverse {n : ℕ} (x : Letter n) :
    rankLetter (letterRank x) (letterRank_bounds x).1 (letterRank_bounds x).2 = x := by
  grind [Subtype.ext, letterRank, rankLetter]
private theorem rank_inj {n : ℕ} : Injective (@letterRank n) := by
  intro x y h
  rw [← letterRank_inverse x, ← letterRank_inverse y]
  congr 1
def sweepTime {n : ℕ} (p : signedPermutations n) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k < 2*n+1 then letterRank (p.val.symm (rankLetter k h.1 h.2)) else 0
section
variable {n : ℕ} (p : signedPermutations n)
theorem sweepTime_bounds (k : ℕ)
    (hl : 0 < k) (hh : k < 2*n+1) : 0 < sweepTime p k ∧ sweepTime p k < 2*n+1 := by
  rw [sweepTime,dif_pos ⟨hl,hh⟩]
  exact letterRank_bounds _
theorem sweepTime_inj {i j : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) (hj : 0 < j ∧ j < 2*n+1)
    (h : sweepTime p i = sweepTime p j) : i = j := by
  simp only [sweepTime, dif_pos hi, dif_pos hj] at h
  simpa only [rank_letterRank] using congrArg letterRank (p.val.symm.injective (rank_inj h))
theorem sweepTime_opposite {i : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) : sweepTime p (2*n+1-i) = 2*n+1-sweepTime p i := by
  have hj : 0 < 2*n+1-i ∧ 2*n+1-i < 2*n+1 := by omega
  have he : rankLetter (2*n+1-i) hj.1 hj.2 = opposite (rankLetter i hi.1 hi.2) := by
    apply rank_inj
    rw [rank_letterRank, opposite_rank, rank_letterRank]
  have hcomm := (p⁻¹ : signedPermutations n).property (rankLetter i hi.1 hi.2)
  simp only [sweepTime, dif_pos hi, dif_pos hj, he]
  change letterRank (((p⁻¹ : signedPermutations n).val) (opposite _)) = _
  rw [hcomm,opposite_rank]; rfl
end
section
variable {n : ℕ} (ω : Word n)
include ω
def negUpper (k : ℕ) : Bool :=
  decide (1 < k ∧ (ω.map Fin.val).idxOf (k-1) < (ω.map Fin.val).idxOf (k-2))
def upper (k : ℕ) : Bool :=
  if k = 0 ∨ 2*n+1 ≤ k then false
  else if k ≤ n then negUpper ω k else !(negUpper ω (2*n+1-k))
theorem upper_opposite {i : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) : upper ω (2*n+1-i) = !(upper ω i) := by
  grind [upper]
def eta (p : signedPermutations n) : Triangulation (2*n+1) (upper ω) :=
  sweepTriangulation (upper ω) (sweepTime p)
    (fun k h₁ h₂ => (sweepTime_bounds p k h₁ h₂).1)
    (fun _ _ h₁ h₂ h₃ h₄ => sweepTime_inj p ⟨h₁,h₂⟩ ⟨h₃,h₄⟩)
end
@[simp] theorem sweepTime_at_letter {n : ℕ} (p : signedPermutations n) (x : Letter n) :
    sweepTime p (letterRank x) = letterRank (p.val.symm x) := by
  rw [sweepTime,dif_pos (letterRank_bounds x),letterRank_inverse]
def Anti (M : ℕ) (u : Coloring) := ∀ i, 0 < i → i < M → u (M-i) = !(u i)
section
variable {n : ℕ} {u : Coloring} (anti : Anti (2*n+1) u) (p : signedPermutations n)
include anti p
private theorem active_opposite
    (t k : ℕ) (hk : k ≤ 2*n+1) :
    active (2*n+1) u (sweepTime p) t k ↔
      active (2*n+1) u (sweepTime p) (2*n-t) (2*n+1-k) := by
  rcases Nat.eq_zero_or_pos k with rfl|h₀
  · simp [active]
  rcases eq_or_lt_of_le hk with rfl|hh
  · simp [active]
  have hj : 0 < 2*n+1-k ∧ 2*n+1-k < 2*n+1 := by omega
  have htime := sweepTime_bounds p k h₀ hh
  simp only [active,sweepTime_opposite p ⟨h₀,hh⟩,anti k h₀ hh]
  cases u k <;> simp <;> omega
theorem symmetric_sweep_edge {a b : ℕ} (he : (a,b) ∈ sweepEdges (2*n+1) u (sweepTime p)) :
    (2*n+1-b,2*n+1-a) ∈ sweepEdges (2*n+1) u (sweepTime p) := by
  obtain ⟨⟨hab,hb⟩,t,hA,hB,hm⟩ := he
  change a < b at hab
  change b ≤ 2*n+1 at hb
  refine ⟨⟨by dsimp; omega,by dsimp; omega⟩,2*n-t,
    (active_opposite anti p t b hb).mp hB,(active_opposite anti p t a (by omega)).mp hA,?_⟩
  intro k hl hr hx
  have hkl : a < 2*n+1-k := by omega
  have hkr : 2*n+1-k < b := by omega
  apply hm (2*n+1-k) hkl hkr
  apply (active_opposite anti p t (2*n+1-k) (by omega)).mpr
  rwa [show 2*n+1-(2*n+1-k)=k by omega]
end
theorem eta_centrally_symmetric {n : ℕ} (ω : Word n) (p : signedPermutations n)
    {a b : ℕ} (he : (a,b) ∈ (eta ω p).edges) :
    (2*n+1-b, 2*n+1-a) ∈ (eta ω p).edges :=
  symmetric_sweep_edge (u:=upper ω) (fun _ a b => upper_opposite ω ⟨a,b⟩) p he
end

section
open Polygon TypeB
def Avoids (M : ℕ) (u : Coloring) (v : ℕ → ℕ) : Prop :=
  ∀ a k b, 0 < a → a < k → k < b → b < M → v b < v a →
    (u k = true → v b < v k) ∧ (u k = false → v k < v a)
set_option maxHeartbeats 800000 in
private theorem avoid_separation {M u v x y} (av : Avoids M u v) (xi : 0<x ∧ x<M) (yi : 0<y ∧ y<M)
    (xy : x < y) (inv : v y < v x) {e} (mem : e∈sweepEdges M u v) :
    belowCut u e y=false → belowCut u e x=false := by
  obtain ⟨a,b⟩ := e
  obtain ⟨⟨ab,bm⟩,t,ha,hb,all⟩ := mem
  change a < b at ab
  change b ≤ M at bm
  unfold Avoids at av
  intro no
  by_contra! old
  simp only [Bool.not_eq_false] at old
  unfold belowCut at no old
  dsimp only at no old
  have ax (k) (ak : a<k) (kb : k<b) := all k ak kb
  simp only [active] at ha hb ax
  cases ca : u a <;> cases cb : u b <;> cases cx : u x <;> cases cy : u y <;>
    simp only [ca,cb,cx,cy,Bool.not_true,Bool.not_false] at no old ha hb <;>
    split_ifs at no old <;> grind (splits := 10) only
private theorem avoids_le {M u v w} (av : Avoids M u v) (eq : sweepEdges M u v=sweepEdges M u w)
    (inj : ∀ x y, 0<x → x<M → 0<y → y<M → w x=w y → x=y) {a b}
    (ai : 0<a ∧ a<M) (bi : 0<b ∧ b<M) (ab : a<b) (inv : v b<v a) : w b<w a := by
  by_contra! wrong
  have lt := wrong.lt_of_ne (fun e=>ab.ne (inj a b ai.1 ai.2 bi.1 bi.2 e))
  obtain ⟨e,mem,lo,hi⟩ := witness_cut (u:=u) bi ai lt
  rw [←eq] at mem
  rw [avoid_separation av ai bi ab inv mem lo] at hi
  contradiction
end

open Polygon
section
variable {M u} (T : Triangulation M u)
include T
def Needs (p q : ℕ) : Prop :=
  ∃ e ∈ T.edges, starts M u e.1 e.2 p ∧ stops M u e.1 e.2 q
def Forced : ℕ → ℕ → Prop := Relation.TransGen (Needs T)
private def afterCuts (k : ℕ) : Set Chord :=
  {e | e ∈ T.edges ∧ belowCut u e k = false}
end
private theorem needs_increases {M u} {T : Triangulation M u} {p q : ℕ} (h : Needs T p q) :
    afterCuts T p ⊂ afterCuts T q := by
  obtain ⟨⟨a,b⟩,he,hp,hq⟩ := h
  have hevalid := T.valid _ he
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · rintro ⟨l,r⟩ ⟨hf,hcut⟩
    have hfvalid := T.valid _ hf
    exact ⟨hf, cut_mono hevalid.1 hevalid.2 hfvalid.1 hfvalid.2 (T.compatible _ he _ hf) hp hq hcut⟩
  · intro heq
    have hm : (a,b) ∈ afterCuts T q := ⟨he,cut_stops hevalid.1 hq⟩
    rw [← heq] at hm
    have hn := hm.2
    rw [cut_starts hevalid.1 hp] at hn
    contradiction
theorem forced_irrefl {M u} (T : Triangulation M u) : ∀ x, ¬ Forced T x x := by
  have all {x y} (h : Forced T x y) : afterCuts T x ⊂ afterCuts T y := by
    induction h with
    | single e => exact needs_increases e
    | tail _ e ih => exact lt_trans ih (needs_increases e)
  exact fun x h => (lt_irrefl (afterCuts T x)) (all h)
section
variable {M u} {T : Triangulation M u} {x y k : ℕ}
theorem needs_split (h : Needs T x y)
    (h₁ : y < k) (h₂ : k < x) :
    (u k = true → Needs T x k) ∧ (u k = false → Needs T k y) := by
  obtain ⟨⟨a,b⟩,he,hp,hq⟩ := h
  have hab : a < b := (T.valid _ he).1
  have ha : a < k := by unfold stops at hq; dsimp at hq; grind
  have hb : k < b := by unfold starts at hp; dsimp at hp; grind
  exact ⟨fun hk => ⟨_,he,hp,Or.inr ⟨ha,hb,hk⟩⟩,fun hk => ⟨_,he,Or.inr ⟨ha,hb,hk⟩,hq⟩⟩
theorem forced_split (h : Forced T x y)
    (h₁ : y < k) (h₂ : k < x) :
    (u k = true → Forced T x k) ∧ (u k = false → Forced T k y) := by
  induction h with
  | single e =>
    exact ⟨fun h => .single ((needs_split e h₁ h₂).1 h),fun h => .single ((needs_split e h₁ h₂).2 h)⟩
  | @tail m y hprev e ih =>
    rcases lt_trichotomy m k with hm|rfl|hm
    · obtain ⟨hA,hB⟩ := ih hm
      exact ⟨hA,fun h => .tail (hB h) e⟩
    · exact ⟨fun _ => hprev,fun _ => .single e⟩
    · obtain ⟨hA,hB⟩ := needs_split e h₁ hm
      exact ⟨fun h => .tail hprev (hA h),fun h => .single (hB h)⟩
end
section
variable {M u} (T : Triangulation M u)
include T
def canonical (x y : ℕ) : Prop :=
  Forced T x y ∨ (x < y ∧ ¬Forced T y x)
theorem canonical_irrefl (x) : ¬canonical T x x := by
  simp [canonical,forced_irrefl]
theorem canonical_total {x y : ℕ} (h : x ≠ y) :
    canonical T x y ∨ canonical T y x := by
  unfold canonical
  rcases lt_or_gt_of_ne h with h|h <;> tauto
end
theorem canonical_trans {M u} {T : Triangulation M u} {x y z : ℕ}
    (h : canonical T x y) (g : canonical T y z) : canonical T x z := by
  have split {a b k : ℕ} (h : Forced T a b) (hk : b < k) (hk' : k < a) :
      Forced T a k ∨ Forced T k b := by
    have sp := forced_split h hk hk'
    cases hu : u k
    · exact Or.inr (sp.2 hu)
    · exact Or.inl (sp.1 hu)
  have tr {a b c : ℕ} : Forced T a b → Forced T b c → Forced T a c := Relation.TransGen.trans
  unfold canonical at *
  by_contra! hbad
  rcases lt_trichotomy x y with xy|xy|yx <;> rcases lt_trichotomy y z with yz|yz|zy <;>
    rcases lt_trichotomy x z with xz|xz|zx <;> grind [forced_irrefl]
section
variable {M u} (T : Triangulation M u)
include T
open scoped Classical in
noncomputable def predecessors (k : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 M).filter fun i => canonical T i k
noncomputable def canonicalTime (k : ℕ) : ℕ :=
  (predecessors T k).card+1
private theorem canonicalTime_pos (k : ℕ) : 0 < canonicalTime T k :=
  Nat.zero_lt_succ _
theorem canonicalTime_lt {x y : ℕ} (hx : 0 < x ∧ x < M)
    (h : canonical T x y) : canonicalTime T x < canonicalTime T y := by

  apply succ_lt_succ
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_exists_subset_erase]
  refine ⟨x,mem_filter.mpr ⟨mem_Ioo.mpr hx,h⟩,?_⟩
  intro i hi
  obtain ⟨mem,lt⟩ := mem_filter.mp hi
  exact Finset.mem_erase.mpr ⟨fun e=>canonical_irrefl T x (e ▸ lt),mem_filter.mpr ⟨mem,canonical_trans lt h⟩⟩
theorem canonicalTime_lt_iff {x y : ℕ}
    (hx : 0 < x ∧ x < M) (hy : 0 < y ∧ y < M) :
    canonicalTime T x < canonicalTime T y ↔ canonical T x y := by
  refine ⟨fun hl => ?_,canonicalTime_lt T hx⟩
  have hne : x ≠ y := by rintro rfl; omega
  exact (canonical_total T hne).resolve_right (fun h => (Nat.not_le_of_gt hl) (canonicalTime_lt T hy h).le)
theorem canonicalTime_inj {x y : ℕ}
    (hx : 0 < x ∧ x < M) (hy : 0 < y ∧ y < M)
    (h : canonicalTime T x = canonicalTime T y) : x = y := by
  by_contra ne
  rcases canonical_total T ne with hl|hl
  · exact (canonicalTime_lt T hx hl).ne h
  · exact (canonicalTime_lt T hy hl).ne h.symm
theorem canonicalTime_bounds {x : ℕ} (hx : 0 < x ∧ x < M) :
    0 < canonicalTime T x ∧ canonicalTime T x < M := by

  have sub : predecessors T x ⊂ Finset.Ioo 0 M := by
    rw [Finset.ssubset_iff_exists_subset_erase]
    refine ⟨x,mem_Ioo.mpr hx,fun i hi=>?_⟩
    obtain ⟨mem,lt⟩ := mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun e=>canonical_irrefl T x (e ▸ lt),mem⟩
  have h := Finset.card_lt_card sub
  rw [Nat.card_Ioo] at h
  exact ⟨canonicalTime_pos _ _,by unfold canonicalTime; omega⟩
theorem canonicalTime_avoids : Avoids M u (canonicalTime T) := by
  intro a k b h₀ ha hb hM hba
  have h := (canonicalTime_lt_iff T (by omega : 0 < b ∧ b < M) (by omega : 0 < a ∧ a < M)).mp hba
  have hf : Forced T b a := h.resolve_right (by omega)
  obtain ⟨h₁,h₂⟩ := forced_split hf ha hb
  exact ⟨fun h => canonicalTime_lt T (by omega) (Or.inl (h₁ h)),
    fun h => canonicalTime_lt T (by omega) (Or.inl (h₂ h))⟩
theorem canonicalTime_sweeps :
    T = sweepTriangulation u (canonicalTime T) (fun k _ _ => canonicalTime_pos T k)
      (fun _ _ h₁ h₂ h₃ h₄ => canonicalTime_inj T ⟨h₁,h₂⟩ ⟨h₃,h₄⟩) := by
  apply (sweep_fiber ..).mpr
  intro e he i j hi hj
  have hv := T.valid e he
  have hbound : 0 < i ∧ i < M := by unfold starts at hi; unfold Valid at hv; grind
  exact canonicalTime_lt T hbound (Or.inl (.single ⟨e,he,hi,hj⟩))
end
end Reading

namespace TypeB
abbrev Rnk (n : ℕ) := Fin (2*n)
def rankEquiv (n : ℕ) : Letter n ≃ Rnk n where
  toFun x := ⟨if x.val.2 then x.val.1 else 2*n-1-x.val.1, by have := x.property; split <;> omega⟩
  invFun x := ⟨if x.val < n then (x.val,true) else (2*n-1-x.val,false), by
    have := x.isLt; split <;> simp <;> omega⟩
  left_inv := by
    grind
  right_inv := by
    grind
def oppositeRank {n : ℕ} (x : Rnk n) : Rnk n := ⟨2*n-1-x.val, by have := x.isLt; omega⟩
@[simp] theorem oppositeRank_opposite {n : ℕ} (x : Rnk n) :
    oppositeRank (oppositeRank x) = x := by apply Fin.ext; dsimp [oppositeRank]; omega
@[simp] theorem oppositeRank_lt {n : ℕ} (x y : Rnk n) :
    oppositeRank x < oppositeRank y ↔ y < x := by
  change 2*n-1-x.val < 2*n-1-y.val ↔ y.val < x.val
  have := x.isLt; have := y.isLt; omega
theorem rank_opposite {n : ℕ} (x : Letter n) :
    rankEquiv n (opposite x) = oppositeRank (rankEquiv n x) := by
  grind [rankEquiv, oppositeRank, opposite]
noncomputable def rankPerm (n : ℕ) : Grp n →* Equiv.Perm (Rnk n) :=
  (permCongrHom (rankEquiv n)).toMonoidHom.comp (representation n)
theorem rankPerm_rank {n : ℕ} (w : Grp n) (x : Letter n) :
    rankPerm n w (rankEquiv n x) = rankEquiv n (representation n w x) := by
  simp [rankPerm, permCongrHom]
@[simp] theorem rankPerm_opposite {n : ℕ} (w : Grp n) (x : Rnk n) :
    rankPerm n w (oppositeRank x) = oppositeRank (rankPerm n w x) := by
  obtain ⟨x,rfl⟩ := (rankEquiv n).surjective x
  rw [←rank_opposite,rankPerm_rank,rankPerm_rank,representation_signed w x,rank_opposite]
def loRank {n : ℕ} (i : Fin n) : Rnk n := ⟨i.val,by omega⟩
def hiRank {n : ℕ} (i : Fin n) : Rnk n := ⟨i.val+1,by omega⟩
theorem simple_rank_val {n : ℕ} (i : Fin n) (x : Rnk n) :
    (rankPerm n (simple i) x).val =
      if x.val = i.val ∨ x.val = 2*n-2-i.val then x.val+1
      else if x.val = i.val+1 ∨ x.val = 2*n-1-i.val then x.val-1 else x.val := by
  obtain ⟨⟨⟨k,b⟩,hk⟩,rfl⟩ := (rankEquiv n).surjective x
  rw [rankPerm_rank, representation_simple]
  have hi := i.isLt
  cases b <;> simp only [rankEquiv, Equiv.coe_fn_mk, generator_val, Bool.false_eq_true,
    if_false, if_true] <;> unfold step <;> split_ifs <;> simp_all <;> omega

section
open scoped symmDiff
def wall {n : ℕ} (x y : Rnk n) : Finset (Rnk n × Rnk n) :=
  {(x,y),(y,x),(oppositeRank x,oppositeRank y),(oppositeRank y,oppositeRank x)}
@[simp] theorem wall_swap {n : ℕ} (x y : Rnk n) : wall y x = wall x y := by
  ext t
  simp only [wall,mem_insert,mem_singleton]
  tauto
@[simp] theorem wall_opposite {n : ℕ} (x y : Rnk n) :
    wall (oppositeRank x) (oppositeRank y) = wall x y := by
  ext t
  simp only [wall,mem_insert,mem_singleton,oppositeRank_opposite]
  tauto
theorem wall_eq_iff {n : ℕ} (x y a b : Rnk n) :
    wall x y = wall a b ↔ (x,y) ∈ wall a b := by
  constructor
  · intro h; rw [←h]; simp [wall]
  · simp only [wall,mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      change wall _ _ = wall _ _ <;> simp only [wall_swap,wall_opposite] <;> rfl
def before {n : ℕ} (u : Grp n) (x y : Rnk n) : Prop :=
  rankPerm n u⁻¹ x < rankPerm n u⁻¹ y
def separates {n : ℕ} (u v : Grp n) (x y : Rnk n) : Prop :=
  ¬(before u x y ↔ before v x y)
section
variable {n : ℕ} (u v : Grp n) (x y : Rnk n)
include n
private theorem separates_swap :
    separates u v y x ↔ separates u v x y := by
  by_cases he : x=y
  · subst y; rfl
  have hne (w : Grp n) : rankPerm n w⁻¹ x ≠ rankPerm n w⁻¹ y := (rankPerm n w⁻¹).injective.ne he
  unfold separates before
  rcases (hne u).lt_or_gt with h|h <;> rcases (hne v).lt_or_gt with h'|h' <;> grind
private theorem separates_opposite :
    separates u v (oppositeRank x) (oppositeRank y) ↔ separates u v x y := by
  simpa only [separates,before,rankPerm_opposite,oppositeRank_lt] using separates_swap u v x y
end
noncomputable def separatingWalls {n : ℕ} (u v : Grp n) : Finset (Finset (Rnk n × Rnk n)) := by
  exact (Finset.univ.filter (fun p : Rnk n × Rnk n => separates u v p.1 p.2)).image (fun p => wall p.1 p.2)
theorem mem_separatingWalls {n : ℕ} (u v : Grp n) (x y : Rnk n) :
    wall x y ∈ separatingWalls u v ↔ separates u v x y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
    have hd : separates u v a b := (mem_filter.mp hab).2
    have hxy := (wall_eq_iff a b x y).mp he
    simp only [wall,mem_insert,mem_singleton,Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hd
    · exact (separates_swap ..).mp hd
    · exact (separates_opposite ..).mp hd
    · exact (separates_swap ..).mp ((separates_opposite ..).mp hd)
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
set_option maxHeartbeats 3000000 in
private theorem simple_flip {n : ℕ} (i : Fin n) (x y : Rnk n) :
    (¬(rankPerm n (simple i) x < rankPerm n (simple i) y ↔ x < y)) ↔
      (x,y) ∈ wall (loRank i) (hiRank i) := by
  simp only [wall, mem_insert,mem_singleton,Prod.mk.injEq,
    ← Fin.val_inj,Fin.lt_def,loRank,hiRank,oppositeRank,simple_rank_val]
  have := x.isLt; have := y.isLt; have := i.isLt
  split_ifs <;> omega
section
variable {n : ℕ} (w : Grp n)
private theorem perm_wall_mem (x y a b : Rnk n) :
    (rankPerm n w⁻¹ x, rankPerm n w⁻¹ y) ∈ wall a b ↔
      (x,y) ∈ wall (rankPerm n w a) (rankPerm n w b) := by
  have h (s t : Rnk n) : rankPerm n w⁻¹ s = t ↔ s = rankPerm n w t := by
    rw [map_inv]; exact (rankPerm n w).symm_apply_eq
  simp only [wall,mem_insert,mem_singleton,Prod.mk.injEq,h,rankPerm_opposite]
theorem step_flip (i : Fin n) (x y : Rnk n) :
    separates (w * simple i) w x y ↔
      wall x y = wall (rankPerm n w (loRank i)) (rankPerm n w (hiRank i)) := by
  unfold separates before
  rw [mul_inv_rev,CoxeterSystem.inv_simple,map_mul]
  simp only [mul_apply]
  rw [simple_flip,perm_wall_mem,wall_eq_iff]
end
end

section
open scoped symmDiff
private theorem exists_wall {n : ℕ} {w : Finset (Rnk n × Rnk n)} {a b : Grp n}
    (h : w ∈ separatingWalls a b) : ∃ x y, w = wall x y := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp h
  exact ⟨x,y,rfl⟩
noncomputable def crossedWall {n : ℕ} (u : Grp n) (i : Fin n) :=
  wall (rankPerm n u (loRank i)) (rankPerm n u (hiRank i))
theorem walls_step {n : ℕ} (u v : Grp n) (i : Fin n) :
    separatingWalls (u*simple i) v = separatingWalls u v ∆ {crossedWall u i} := by
  ext z
  by_cases hz : ∃ x y, z = wall x y
  · obtain ⟨x,y,rfl⟩ := hz
    rw [mem_symmDiff,mem_separatingWalls,mem_separatingWalls]
    simp only [mem_singleton, crossedWall, ← step_flip, separates]
    tauto
  · have hm (a b : Grp n) : z ∉ separatingWalls a b := fun h => hz (exists_wall h)
    have hne : z ≠ crossedWall u i := fun h => hz ⟨_,_,h⟩
    simp [mem_symmDiff,hm,hne]
private theorem vec_mono {N : ℕ} {p : Fin N → Fin N}
    (h : ∀ x y : Fin N, y.val = x.val+1 → p x < p y) : StrictMono p := by
  cases N with
  | zero => intro x; exact x.elim0
  | succ N => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ rfl
private theorem matrix_entry {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (CoxeterMatrix.B n) ⟨i, by omega⟩ ⟨j,hj⟩ =
    (if i+1 = j then if j+1 = n then 4 else 3 else 2) := by
  change (if (⟨i, by omega⟩ : Fin n) = ⟨j,hj⟩ then 1 else if
    (i = n - 1 ∧ j = n - 2 ∨ j = n - 1 ∧ i = n - 2) then 4
    else if j + 1 = i ∨ i + 1 = j then 3 else 2) = _
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨j,hj⟩ := by intro e; have h : i = j := congrArg Fin.val e; omega
  rw [if_neg hne]
  split_ifs <;> omega
private theorem card_toggle_lt {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (s ∆ {a}).card < s.card ↔ a ∈ s := by
  by_cases h : a ∈ s
  · have he : s ∆ {a} = s.erase a := by
      ext x; by_cases hx : x = a <;> simp_all [mem_symmDiff,and_comm]
    simp only [he,h,iff_true]; exact Finset.card_erase_lt_of_mem h
  · have he : s ∆ {a} = insert a s := by
      ext x; by_cases hx : x = a <;> simp_all [mem_symmDiff]
    simp [he,h]
namespace SortProof
open Relation
private theorem normalForm {α} (R : α→α→Prop) (h : α→ℕ) (lt : ∀{x y},R x y → h y<h x)
    (x : α) : ∃ t,ReflTransGen R x t ∧ ∀y,¬R t y := by
  by_cases step : ∃ y,R x y
  · obtain ⟨y,hy⟩ := step
    obtain ⟨t,p,q⟩ := normalForm R h lt y
    exact ⟨t,p.head hy,q⟩
  · exact ⟨x,.refl,fun y r=>step ⟨y,r⟩⟩
termination_by h x
decreasing_by exact lt hy

theorem normalUnique {α} (R : α→α→Prop) (h : α→ℕ) (lt : ∀{x y},R x y → h y<h x)
    (join : ∀{x y z},R x y→R x z→∃t,ReflTransGen R y t ∧ ReflTransGen R z t)
    (x a b : α) (pa : ReflTransGen R x a) (pb : ReflTransGen R x b)
    (fa : ∀y,¬R a y) (fb : ∀y,¬R b y) : a=b := by
  rcases pa.cases_head with rfl|⟨y,xy,ya⟩ <;> rcases pb.cases_head with rfl|⟨z,xz,zb⟩
  · rfl
  · exact (fa _ xz).elim
  · exact (fb _ xy).elim
  · obtain ⟨t,yt,zt⟩ := join xy xz
    obtain ⟨s,ts,fs⟩ := normalForm R h lt t
    exact (normalUnique R h lt join y a s ya (yt.trans ts) fa fs).trans
      (normalUnique R h lt join z b s zb (zt.trans ts) fb fs).symm
termination_by h x
decreasing_by all_goals apply lt; assumption

private noncomputable def atN {n} (g : Grp n) (x : ℕ) := if e : x<2*n then (rankPerm n g ⟨x,e⟩).val else 0
private theorem at_step {n} (g : Grp n) (i : Fin n) (x : ℕ) (h : x<2*n) :
    atN (g*simple i) x = atN g
      (if x=i.val ∨ x=2*n-2-i.val then x+1 else if x=i.val+1 ∨ x=2*n-1-i.val then x-1 else x) := by
  let t : Rnk n := ⟨x,h⟩
  have e := simple_rank_val i t
  change (rankPerm n (simple i) t).val = _ at e
  rw [←show t.val=x from rfl] at *
  rw [←e,atN,dif_pos t.isLt,map_mul,mul_apply,atN,dif_pos (Fin.isLt _)]
private def desc {n} (g : Grp n) (i : Fin n) := atN g (i.val+1)<atN g i.val
private def down {n} (x y : Grp n) := ∃i:Fin n,desc x i ∧ y=x*simple i
private theorem at_op {n} (g : Grp n) {x} (hx : x<2*n) : atN g (2*n-1-x) = 2*n-1-atN g x := by
  let z : Rnk n := ⟨x,hx⟩
  change atN g (oppositeRank z).val = 2*n-1-atN g z.val
  rw [atN,dif_pos (Fin.isLt _),atN,dif_pos (Fin.isLt _)]
  exact congrArg Fin.val (rankPerm_opposite g z)
private def route {n} (g : Grp n) : Word n → Prop
  | [] => True
  | i::l => desc g i ∧ route (g*simple i) l
private theorem walk {n} (g : Grp n) (l : Word n) (ok : route g l) :
    ReflTransGen down g (g*(csB n).wordProd l) := by
  induction l generalizing g with
  | nil => simpa using (ReflTransGen.refl : ReflTransGen down g g)
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons,←mul_assoc]
    exact (ih _ ok.2).head ⟨i,ok.1,rfl⟩
private theorem meet {n} {g : Grp n} {i j : Fin n} (l k : Word n)
    (hl : route (g*simple i) l) (hk : route (g*simple j) k)
    (br : (csB n).wordProd (i::l)=(csB n).wordProd (j::k)) :
    ∃t,ReflTransGen down (g*simple i) t ∧ ReflTransGen down (g*simple j) t := by
  refine ⟨_,walk _ _ hl,?_⟩
  rw [mul_assoc,←CoxeterSystem.wordProd_cons,br,CoxeterSystem.wordProd_cons,←mul_assoc]
  exact walk _ _ hk
private theorem orderedJoin {n} {g : Grp n} {i j : Fin n} (ij:i<j) (a:desc g i) (b:desc g j) :
    ∃t,ReflTransGen down (g*simple i) t ∧ ReflTransGen down (g*simple j) t := by
  have hm := @matrix_entry n i.val j.val ij j.isLt
  have braid (m : ℕ) (h : (CoxeterMatrix.B n) i j=m) := by
    have e := (csB n).wordProd_braidWord_eq i j
    rw [CoxeterSystem.braidWord,CoxeterSystem.braidWord,(CoxeterMatrix.B n).symmetric j i,h] at e
    exact e
  have := i.isLt;have := j.isLt
  by_cases adj : i.val+1=j.val
  · rw [if_pos adj] at hm
    unfold desc at a b
    rw [←adj] at b
    by_cases center : j.val+1=n
    · rw [if_pos center] at hm
      have hi := at_op g (x:=i.val) (by omega)
      have hj := at_op g (x:=j.val) (by omega)
      rw [show 2*n-1-i.val=i.val+3 by omega] at hi
      rw [show 2*n-1-j.val=i.val+2 by omega,←adj] at hj
      have bound : atN g i.val < 2*n := by rw [atN,dif_pos (by omega)];exact Fin.isLt _
      have o : atN g (i.val+1+1+1) < atN g (i.val+1+1) := by
        change atN g (i.val+3) < atN g (i.val+2)
        omega
      refine meet [j,i,j] [i,j,i] ?_ ?_ (braid 4 hm)
      all_goals simp (disch:=omega) only [route,desc,at_step,←adj,if_pos,if_neg,if_true,if_false,or_true,true_or,or_false,false_or,add_sub_cancel,and_true]
      · exact ⟨o.trans (b.trans a),o.trans b,b⟩
      · exact ⟨b.trans a,o.trans (b.trans a),o⟩
    · rw [if_neg center] at hm
      refine meet [j,i] [i,j] ?_ ?_ (braid 3 hm).symm
      all_goals simp (disch:=omega) only [route,desc,at_step,←adj,if_pos,if_neg,if_true,if_false,or_true,true_or,or_false,false_or,add_sub_cancel,and_true]
      all_goals omega
  · rw [if_neg adj] at hm
    change i.val < j.val at ij
    refine meet [j] [i] ?_ ?_ (braid 2 hm)
    all_goals simp (disch:=omega) only [route,desc,at_step,if_neg,and_true] at * <;> assumption
private theorem diamond {n} {g y z : Grp n} (a:down g y) (b:down g z) :
    ∃t,ReflTransGen down y t ∧ ReflTransGen down z t := by
  obtain ⟨i,ai,rfl⟩ := a
  obtain ⟨j,bj,rfl⟩ := b
  rcases lt_trichotomy i j with h|rfl|h
  · exact orderedJoin h ai bj
  · exact ⟨_,.refl,.refl⟩
  · simpa only [and_comm] using orderedJoin h bj ai

private theorem desc_rank {n} (g : Grp n) (i : Fin n) : desc g i ↔
    rankPerm n g (hiRank i) < rankPerm n g (loRank i) := by
  have := i.isLt
  simp only [desc,atN,dif_pos (by omega : i.val+1 < 2*n),dif_pos (by omega : i.val<2*n)]
  rfl
theorem cost {n} (g : Grp n) (i : Fin n) :
    (separatingWalls (g*simple i) 1).card < (separatingWalls g 1).card ↔
      rankPerm n g (hiRank i)<rankPerm n g (loRank i) := by
  rw [walls_step,card_toggle_lt,crossedWall,mem_separatingWalls]
  have first : before g (rankPerm n g (loRank i)) (rankPerm n g (hiRank i)) := by
    simpa [before] using (show loRank i < hiRank i from lt_succ_self _)
  unfold separates
  simp only [first,true_iff]
  simp only [before,inv_one,map_one,Equiv.Perm.one_apply,not_lt]
  exact le_iff_lt_or_eq.trans (or_iff_left ((rankPerm n g).injective.ne (Fin.ne_of_gt (lt_succ_self _))))
private theorem height_drop {n} {x y : Grp n} (e : down x y) :
    (separatingWalls y 1).card < (separatingWalls x 1).card := by
  obtain ⟨i,h,rfl⟩ := e
  exact (cost x i).mpr ((desc_rank x i).mp h)
private theorem orient {n} (x : Grp n) (i : Fin n) :
    down x (x*simple i) ∨ down (x*simple i) x := by
  by_cases h : desc x i
  · exact Or.inl ⟨i,h,rfl⟩
  refine Or.inr ⟨i,?_,((csB n).simple_mul_simple_cancel_right i).symm⟩
  have hi := i.isLt
  have ne : atN x (i.val+1) ≠ atN x i.val := by
    intro eq
    apply (show hiRank i ≠ loRank i by intro bad;have := congrArg Fin.val bad;dsimp [hiRank,loRank] at this;omega)
    apply (rankPerm n x).injective
    apply Fin.ext
    simpa only [hiRank,loRank,atN,dif_pos (by omega : i.val+1<2*n),dif_pos (by omega : i.val<2*n)] using eq
  unfold desc at *
  simp (disch:=omega) only [at_step,if_true,if_false,if_pos,if_neg,or_true,true_or,or_false,false_or,add_sub_cancel]
  omega

theorem faithful (n : ℕ) : Injective (rankPerm n) := by
  apply (injective_iff_map_eq_one _).2
  intro g hg
  choose f moves stop using normalForm (@down n) (fun x=>(separatingWalls x 1).card) height_drop
  have unique := normalUnique (@down n) _ height_drop diamond
  have equal {x y : Grp n} (e : down x y) : f x=f y :=
    unique x _ _ (moves x) ((moves y).head e) (stop _) (stop _)
  have all (x : Grp n) : f x=f 1 := by
    apply (csB n).simple_induction_right (p:=fun y=>f y=f 1) x rfl
    intro v i h
    rcases orient v i with a|b
    · exact (equal a).symm.trans h
    · exact (equal b).trans h
  have fixed (x : Grp n) (h : rankPerm n x=1) : x=f x := by
    refine unique x _ _ .refl (moves x) ?_ (stop x)
    rintro y ⟨i,s,_⟩
    have ord := (desc_rank x i).mp s
    rw [h] at ord
    exact (Nat.not_lt_of_ge (Nat.le_succ i.val)) ord
  exact (fixed g hg).trans ((all g).trans (fixed 1 (map_one _)).symm)
theorem rigid {n} (p : Equiv.Perm (Rnk n))
    (op : ∀ x,p (oppositeRank x)=oppositeRank (p x))
    (hs : ∀ i:Fin n,p (loRank i)<p (hiRank i)) : p=1 := by
  apply Equiv.ext
  have mono : StrictMono p := by
    apply vec_mono
    intro x y xy
    by_cases low : x.val<n
    · exact (show y=hiRank ⟨x.val,low⟩ from Fin.ext xy) ▸ hs ⟨x.val,low⟩
    · let i : Fin n := ⟨2*n-1-y.val,by have := y.isLt;omega⟩
      have a : x=oppositeRank (hiRank i) := Fin.ext (by dsimp [oppositeRank,hiRank,i];omega)
      have b : y=oppositeRank (loRank i) := Fin.ext (by dsimp [oppositeRank,loRank,i];omega)
      rw [a,b,op,op,oppositeRank_lt]
      exact hs i
  exact fun x => le_antisymm (mono.le_id x) (mono.id_le x)

theorem onto (n : ℕ) : Function.Surjective (signedRepresentation n) := by
  intro target
  let convert := permCongrHom (rankEquiv n)
  let q := convert (target⁻¹).val
  have rev (x : Rnk n) : q (oppositeRank x)=oppositeRank (q x) := by
    obtain ⟨x,rfl⟩ := (rankEquiv n).surjective x
    have v (k : Letter n) : q (rankEquiv n k)=rankEquiv n ((target⁻¹).val k) := by simp [q,convert,permCongrHom]
    rw [←rank_opposite,v,v,(target⁻¹).property x,rank_opposite]
  let F (g:Grp n) := q*(rankPerm n g)
  let f (g:Grp n) : Lex (Rnk n→Rnk n) := toLex (F g)
  obtain ⟨_,⟨g,rfl⟩,minimum⟩ := (Set.toFinite (Set.range f)).exists_minimal (Set.range_nonempty f)
  have fixed := rigid (F g) (fun x=>by simp [F,rankPerm_opposite,rev]) (by
    intro i
    apply lt_of_not_ge
    intro bad
    have ne := (F g).injective.ne (show loRank i ≠ hiRank i from Fin.ne_of_lt (lt_succ_self _))
    have lt : f (g*simple i)<f g := by
      refine ⟨loRank i,?_,?_⟩
      · intro y hy
        change q (rankPerm n (g*simple i) y)=q (rankPerm n g y)
        rw [map_mul,mul_apply]
        congr 2
        apply Fin.ext
        have := i.isLt;change y.val < i.val at hy
        rw [simple_rank_val i y]
        split_ifs <;> omega
      · change q (rankPerm n (g*simple i) (loRank i))<_
        rw [map_mul,mul_apply]
        have eq : rankPerm n (simple i) (loRank i)=hiRank i := by
          apply Fin.ext
          rw [simple_rank_val i (loRank i)]
          simp [loRank,hiRank]
        rw [eq];exact lt_of_le_of_ne bad ne.symm
    exact lt.not_ge (minimum ⟨_,rfl⟩ lt.le))
  refine ⟨g,Subtype.ext (convert.injective ?_)⟩
  change rankPerm n g = convert target.val
  change convert (target⁻¹).val * rankPerm n g=1 at fixed
  change convert (target.val)⁻¹ * rankPerm n g=1 at fixed
  rw [map_inv,inv_mul_eq_one] at fixed
  exact fixed.symm
end SortProof
noncomputable def coxeterSignedEquiv (n : ℕ) : Grp n ≃* signedPermutations n :=
  MulEquiv.ofBijective (signedRepresentation n) ⟨fun _ _ h=>SortProof.faithful n
    (congrArg (fun z : signedPermutations n=>(permCongrHom (rankEquiv n)) z.val) h),SortProof.onto n⟩
private theorem exists_descent {n : ℕ} {u v : Grp n} (hne : u ≠ v) :
    ∃ i : Fin n, crossedWall u i ∈ separatingWalls u v := by
  by_contra! h
  let w := v⁻¹*u
  have hneg (i : Fin n) : rankPerm n w (loRank i) < rankPerm n w (hiRank i) := by
    have hab : before u (rankPerm n u (loRank i)) (rankPerm n u (hiRank i)) := by
      simpa [before] using (show loRank i < hiRank i from lt_succ_self _)
    have hx := fun e => h i ((mem_separatingWalls _ _ _ _).mpr e)
    change ¬ separates u v _ _ at hx
    unfold separates at hx
    simpa only [w,map_mul,mul_apply,before] using (Classical.not_not.mp hx).mp hab
  have he := SortProof.rigid (rankPerm n w) (rankPerm_opposite w) hneg
  have hw : w = 1 := (SortProof.faithful n) (he.trans (map_one _).symm)
  exact hne (inv_mul_eq_one.mp hw).symm
private theorem walls_self {n : ℕ} (u : Grp n) : separatingWalls u u = ∅ := by
  simp [separatingWalls,separates]
private theorem card_step {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    s.card ≤ (s ∆ {a}).card + 1 := by
  have hs : s ⊆ insert a (s ∆ {a}) := by intro b hb; by_cases h : b = a <;> simp_all [mem_symmDiff]
  exact (card_le_card hs).trans (Finset.card_insert_le _ _)
private theorem card_step_down {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∈ s) :
    (s ∆ {a}).card + 1 = s.card := by
  have he : s ∆ {a} = s.erase a := by
    ext b
    by_cases h : b=a <;> simp_all [mem_symmDiff,and_comm]
  rw [he,Finset.card_erase_add_one ha]
private theorem card_le_word {n : ℕ} (u : Grp n) (l : Word n) :
    (separatingWalls u (u*(csB n).wordProd l)).card ≤ l.length := by
  induction l generalizing u with
  | nil => simp [walls_self]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons,←mul_assoc]
    let v := u * simple i * (csB n).wordProd l
    have ha := card_step (crossedWall u i) (separatingWalls u v)
    rw [← walls_step] at ha
    exact ha.trans (Nat.succ_le_succ (ih _))
private theorem length_le_walls {n : ℕ} (u v : Grp n) :
    (csB n).length (u⁻¹*v) ≤ (separatingWalls u v).card := by
  by_cases he : u=v
  · subst v; simp
  obtain ⟨i,hi⟩ := exists_descent he
  let u' := u*simple i
  have hd : (separatingWalls u' v).card + 1 = (separatingWalls u v).card := by
    rw [show u' = _ from rfl, walls_step]; exact card_step_down hi
  have hrec := length_le_walls u' v
  have hmul := (csB n).length_mul_le (simple i) (u'⁻¹*v)
  have heq : simple i * (u'⁻¹*v) = u⁻¹*v := by
    simp only [u',mul_inv_rev,CoxeterSystem.inv_simple,mul_assoc,CoxeterSystem.simple_mul_simple_cancel_left]
  rw [heq,CoxeterSystem.length_simple] at hmul
  omega
termination_by (separatingWalls u v).card
decreasing_by change (separatingWalls u' v).card < _; omega
theorem length_inv_mul_eq_wall_card {n : ℕ} (u v : Grp n) :
    (csB n).length (u⁻¹*v) = (separatingWalls u v).card := by
  apply Nat.le_antisymm (length_le_walls _ _)
  obtain ⟨l,hl,hp⟩ := (csB n).exists_isReduced (u⁻¹*v)
  have he : u*(csB n).wordProd l = v := by rw [←hp]; simp
  have ht := card_le_word u l
  rwa [he, ← hl.eq, ←hp] at ht
end

open scoped symmDiff
theorem SortProof.right_cost {n} (g : Grp n) (i : Fin n) :
    (csB n).length (g*simple i)<(csB n).length g ↔
      rankPerm n g (hiRank i)<rankPerm n g (loRank i) := by
  simpa only [←length_inv_mul_eq_wall_card,mul_one,CoxeterSystem.length_inv] using SortProof.cost g i
noncomputable def inversions {n : ℕ} (w : Grp n) := separatingWalls 1 w
theorem length_eq_inversions {n : ℕ} (w : Grp n) : (csB n).length w = (inversions w).card := by
  simpa [inversions] using length_inv_mul_eq_wall_card 1 w
theorem separators_eq_symmDiff {n : ℕ} (u v : Grp n) :
    separatingWalls u v = inversions u ∆ inversions v := by
  ext z
  by_cases hz : ∃ x y, z=wall x y
  · obtain ⟨x,y,rfl⟩ := hz
    simp only [mem_symmDiff,inversions,mem_separatingWalls,separates]
    tauto
  · have hm (a b : Grp n) : z ∉ separatingWalls a b := by
      intro h
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp h
      exact hz ⟨x,y,rfl⟩
    simp [mem_symmDiff,hm,inversions]
private theorem addition_iff_subset {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card + (A ∆ B).card = B.card ↔ A ⊆ B := by
  rw [Finset.symmDiff_def,Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    constructor
    · intro h
      have he : (A \ B).card = 0 := by omega
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he)
    ·
      grind (splits := 3) only [Finset.sdiff_eq_empty_iff_subset.mpr, Finset.card_sdiff_add_card_eq_card]
  · apply disjoint_left.mpr
    intro a hA hB
    exact (mem_sdiff.mp hA).2 (mem_sdiff.mp hB).1
theorem weak_iff_inversions_subset {n : ℕ} (u v : Grp n) :
    (csB n).length u + (csB n).length (u⁻¹*v) = (csB n).length v ↔
      inversions u ⊆ inversions v := by
  rw [length_eq_inversions u,length_eq_inversions v,length_inv_mul_eq_wall_card,
    separators_eq_symmDiff,addition_iff_subset]
theorem mem_inversions_iff {n : ℕ} {x y : Rnk n} (hxy : x<y) (w : Grp n) :
    wall x y ∈ inversions w ↔ before w y x := by
  rw [inversions, mem_separatingWalls]
  have he : rankPerm n w⁻¹ x ≠ rankPerm n w⁻¹ y := (rankPerm n w⁻¹).injective.ne hxy.ne
  simp [separates,before,hxy,not_lt,le_iff_lt_or_eq,hxy.ne.symm]
theorem weak_iff_oneLine {n : ℕ} (u v : Grp n) :
    (csB n).length u + (csB n).length (u⁻¹*v) = (csB n).length v ↔
      ∀ x y : Rnk n, x<y → before u y x → before v y x := by
  rw [weak_iff_inversions_subset]
  constructor
  · intro h x y hxy hu
    exact (mem_inversions_iff hxy _).mp (h ((mem_inversions_iff hxy _).mpr hu))
  · intro h z hz
    obtain ⟨⟨x,y⟩,hsep,rfl⟩ := mem_image.mp hz
    have hz' : wall x y ∈ inversions u := hz
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (mem_inversions_iff hxy _).mpr (h _ _ hxy ((mem_inversions_iff hxy _).mp hz'))
    · have : separates 1 u x x := (mem_separatingWalls ..).mp hz'
      simp [separates,before] at this
    · rw [wall_swap] at hz' ⊢
      exact (mem_inversions_iff hyx _).mpr (h _ _ hyx ((mem_inversions_iff hyx _).mp hz'))
end TypeB

namespace Reading
section
open Polygon TypeB
def Symmetric {M u} (T : Triangulation M u) : Prop :=
  ∀ a b, (a,b) ∈ T.edges → (M-b,M-a) ∈ T.edges
abbrev SignedTri {n : ℕ} (ω : Word n) :=
  {T : Triangulation (2*n+1) (upper ω) // Symmetric T}
private theorem letterRank_offset {n : ℕ} (x : Letter n) :
    letterRank x = (rankEquiv n x).val+1 := by
  grind [letterRank, rankEquiv]
namespace AllArcs
abbrev HPoly {n : ℕ} (u : Coloring) := {T : Triangulation (2*n+1) u // Symmetric T}
section
variable {n : ℕ} {u : Coloring} (anti : Anti (2*n+1) u)
include anti
private theorem reflected_needs {T : @HPoly n u} {i j : ℕ}
    (h : Needs T.val i j) : Needs T.val (2*n+1-j) (2*n+1-i) := by

  obtain ⟨⟨a,b⟩,e,i',j'⟩ := h
  obtain ⟨ab,bm⟩ := T.val.valid _ e
  change a<b at ab
  change b≤2*n+1 at bm
  refine ⟨_,T.property a b e,?_,?_⟩
  · dsimp [starts,stops] at j' ⊢
    rw [anti j (by omega) (by omega)]
    rcases j' with ⟨eq|eq,_,_,col⟩|⟨lo,hi,col⟩ <;> simp [col] <;> omega
  · dsimp [starts,stops] at i' ⊢
    rw [anti i (by omega) (by omega)]
    rcases i' with ⟨eq|eq,_,_,col⟩|⟨lo,hi,col⟩ <;> simp [col] <;> omega
private theorem reflected_forced {T : @HPoly n u} {i j : ℕ}
    (h : Forced T.val i j) : Forced T.val (2*n+1-j) (2*n+1-i) := by
  induction h with
  | single h => exact .single (reflected_needs anti h)
  | tail _ h ih => exact (Relation.TransGen.single (reflected_needs anti h)).trans ih
private theorem reflected_canonical (T : @HPoly n u)
    {x y : ℕ} (hx : x ≤ 2*n+1) (hy : y ≤ 2*n+1) (h : canonical T.val x y) :
    canonical T.val (2*n+1-y) (2*n+1-x) := by
  rcases h with hf | ⟨hh,hn⟩
  · exact Or.inl (reflected_forced anti hf)
  · refine Or.inr ⟨by omega, fun f => hn ?_⟩
    simpa only [show 2*n+1-(2*n+1-x)=x by omega, show 2*n+1-(2*n+1-y)=y by omega] using reflected_forced anti f
end
section
variable {n : ℕ} {u : Coloring} (T : @HPoly n u)
include T
private noncomputable def rankMap (x : Rnk n) : Rnk n :=
  ⟨canonicalTime T.val (x.val+1)-1,by
    have h := x.isLt
    have hc := canonicalTime_bounds T.val (x := x.val+1) (by omega : 0 < x.val+1 ∧ x.val+1 < 2*n+1)
    omega⟩
private theorem rankMap_lt (x y : Rnk n) :
    rankMap T x < rankMap T y ↔ canonical T.val (x.val+1) (y.val+1) := by
  have hx := x.isLt
  have hy := y.isLt
  have bx := canonicalTime_bounds T.val (x := x.val+1) (by omega)
  have by' := canonicalTime_bounds T.val (x := y.val+1) (by omega)
  rw [← canonicalTime_lt_iff T.val (by omega) (by omega)]
  change canonicalTime T.val (x.val+1)-1 < canonicalTime T.val (y.val+1)-1 ↔ _
  omega
private noncomputable def rankOrder :
    Equiv.Perm (Rnk n) := by

  have inj : Injective (rankMap T) := by
    intro i j e
    have h := congrArg Fin.val e
    change canonicalTime T.val (i.val+1)-1=canonicalTime T.val (j.val+1)-1 at h
    have eq := canonicalTime_inj T.val (x:=i.val+1) (y:=j.val+1) (by grind) (by grind)
    have := canonicalTime_pos T.val (i.val+1)
    have := canonicalTime_pos T.val (j.val+1)
    exact Fin.ext (by omega)
  exact ofBijective _ ⟨inj,Finite.injective_iff_surjective.mp inj⟩
end
section
variable {n : ℕ} {u : Coloring} (anti : Anti (2*n+1) u) (T : @HPoly n u)
include anti T
private theorem rankOrder_opposite (x : Rnk n) :
    rankOrder T (oppositeRank x) = oppositeRank (rankOrder T x) := by
  let Q := rankOrder T
  have key (i j : Rnk n) (h : Q i < Q j) : Q (oppositeRank j) < Q (oppositeRank i) := by
    apply (rankMap_lt T _ _).mpr
    have hd := reflected_canonical anti T (x:=i.val+1) (y:=j.val+1)
      (by have := i.isLt; omega) (by have := j.isLt; omega) ((rankMap_lt T _ _).mp h)
    have off (k : Rnk n) : (oppositeRank k).val+1 = 2*n+1-(k.val+1) := by
      change (2*n-1-k.val)+1 = _
      have hk := k.isLt
      omega
    simpa only [off] using hd
  have mono : StrictMono (fun k : Rnk n => oppositeRank (Q (oppositeRank (Q.symm k)))) := by
    intro i j hij
    apply (oppositeRank_lt _ _).mpr
    apply key
    simpa using hij
  have he := congrFun mono.eq_id (Q x)
  change oppositeRank (Q (oppositeRank (Q.symm (Q x)))) = Q x at he
  rw [Q.symm_apply_apply] at he
  change Q (oppositeRank x) = oppositeRank (Q x)
  rw [← he,oppositeRank_opposite]
noncomputable def readTri : signedPermutations n :=
  (⟨(rankEquiv n).trans ((rankOrder T).trans (rankEquiv n).symm),by
    intro x
    apply (rankEquiv n).injective
    simp [rank_opposite,rankOrder_opposite anti]⟩ : signedPermutations n)⁻¹
theorem readTri_time {k : ℕ}
    (hk : 0 < k ∧ k < 2*n+1) : sweepTime (readTri anti T) k = canonicalTime T.val k := by
  let x := rankLetter k hk.1 hk.2
  have off : (rankEquiv n x).val+1 = k :=
    (letterRank_offset x).symm.trans (rank_letterRank ..)
  have hh := sweepTime_at_letter (readTri anti T) x
  rw [rank_letterRank] at hh
  rw [hh,letterRank_offset]
  change (rankEquiv n ((rankEquiv n).symm (rankOrder T (rankEquiv n x)))).val + 1 = _
  rw [Equiv.apply_symm_apply]
  change canonicalTime T.val ((rankEquiv n x).val+1)-1+1=_
  rw [off]
  have hh' := canonicalTime_bounds T.val hk
  omega
end
end AllArcs
theorem read_sweeps_all {n u} (anti : Anti (2*n+1) u) (T : AllArcs.HPoly (n:=n) u) :
    sweepTriangulation u (sweepTime (AllArcs.readTri anti T))
      (fun k a b=>(sweepTime_bounds _ k a b).1)
      (fun _ _ a b c d=>sweepTime_inj _ ⟨a,b⟩ ⟨c,d⟩) = T.val := by
  symm
  apply (sweep_fiber ..).mpr
  intro e he i j s t
  have := T.val.valid e he
  rw [AllArcs.readTri_time anti T (by unfold starts at s; unfold Valid at *; grind),
    AllArcs.readTri_time anti T (by unfold stops at t; unfold Valid at *; grind)]
  exact canonicalTime_lt T.val (by unfold starts at s; unfold Valid at *; grind) (Or.inl (.single ⟨e,he,s,t⟩))

noncomputable def readTri {n : ℕ} {ω : Word n} (T : SignedTri ω) : signedPermutations n :=
  AllArcs.readTri (fun _ a b => upper_opposite ω ⟨a,b⟩) T
theorem readTri_time {n : ℕ} {ω : Word n} (T : SignedTri ω) {k : ℕ}
    (hk : 0 < k ∧ k < 2*n+1) : sweepTime (readTri T) k = canonicalTime T.val k :=
  AllArcs.readTri_time (fun _ a b => upper_opposite ω ⟨a,b⟩) T hk
section
variable {n : ℕ} {ω : Word n} (T : SignedTri ω)
include n
theorem eta_readTri : eta ω (readTri T)=T.val := read_sweeps_all (fun _ a b=>upper_opposite ω ⟨a,b⟩) T
theorem readTri_avoids :
    Avoids (2*n+1) (upper ω) (sweepTime (readTri T)) := by
  intro a k b ha hk hb hM
  rw [readTri_time T (by omega : 0 < a ∧ a < 2*n+1),
    readTri_time T (by omega : 0 < k ∧ k < 2*n+1),
    readTri_time T (by omega : 0 < b ∧ b < 2*n+1)]
  exact canonicalTime_avoids T.val a k b ha hk hb hM
end
theorem sweepTime_rankPerm {n : ℕ} (w : Grp n) (k : Rnk n) :
    sweepTime (signedRepresentation n w) (k.val+1) = (rankPerm n w⁻¹ k).val+1 := by
  obtain ⟨x,rfl⟩ := (rankEquiv n).surjective k
  rw [← letterRank_offset, sweepTime_at_letter,rankPerm_rank,letterRank_offset]
  change (rankEquiv n ((representation n w)⁻¹ x)).val+1 = _
  rw [map_inv]
section
variable {n : ℕ} (ω : Word n)
theorem avoiding_le_of_eta_eq {v w : Grp n}
    (av : Avoids (2*n+1) (upper ω) (sweepTime (signedRepresentation n v)))
    (h : eta ω (signedRepresentation n v) = eta ω (signedRepresentation n w)) :
    (csB n).length v + (csB n).length (v⁻¹*w) = (csB n).length w := by
  apply (weak_iff_oneLine v w).mpr
  intro a b hab hi
  have pa := a.isLt;have pb := b.isLt
  have H := avoids_le av (congrArg Triangulation.edges h) (fun _ _ x y z k=>sweepTime_inj (signedRepresentation n w) ⟨x,y⟩ ⟨z,k⟩)
    (a:=a.val+1) (b:=b.val+1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (succ_lt_succ hab)
    (by rw [sweepTime_rankPerm,sweepTime_rankPerm];exact succ_lt_succ hi)
  rw [sweepTime_rankPerm,sweepTime_rankPerm] at H
  exact Nat.lt_of_succ_lt_succ H
theorem eta_injective_avoiding {p q : signedPermutations n}
    (hp : Avoids (2*n+1) (upper ω) (sweepTime p))
    (hq : Avoids (2*n+1) (upper ω) (sweepTime q))
    (he : eta ω p = eta ω q) : p = q := by
  obtain ⟨v,rfl⟩ := (coxeterSignedEquiv n).surjective p
  obtain ⟨w,rfl⟩ := (coxeterSignedEquiv n).surjective q
  have h₁ := avoiding_le_of_eta_eq (v:=v) (w:=w) ω hp he
  have h₂ := avoiding_le_of_eta_eq (v:=w) (w:=v) ω hq he.symm
  have hInv : (csB n).length (v⁻¹*w) = (csB n).length (w⁻¹*v) := by
    rw [← (csB n).length_inv (v⁻¹*w), mul_inv_rev, inv_inv]
  have identity := (csB n).length_eq_zero_iff.mp (show (csB n).length (v⁻¹*w) = 0 by omega)
  exact congrArg (coxeterSignedEquiv n) (inv_mul_eq_one.mp identity)
end
noncomputable def avoidingTriEquiv {n : ℕ} (ω : Word n) :
    {p : signedPermutations n // Avoids (2*n+1) (upper ω) (sweepTime p)} ≃ SignedTri ω where
  toFun p := ⟨eta ω p.val,fun _ _ => eta_centrally_symmetric ω p.val⟩
  invFun T := ⟨readTri T,readTri_avoids T⟩
  left_inv p := by
    apply Subtype.ext
    apply eta_injective_avoiding ω (readTri_avoids _) p.property
    exact eta_readTri _
  right_inv T := Subtype.ext (eta_readTri T)
end

open Polygon
def Inside (M x : ℕ) := 0 < x ∧ x < M
structure Clock (M : ℕ) where
  time : ℕ → ℕ
  positive : ∀ x, 0 < x → x < M → 0 < time x
  inj : ∀ i j, 0 < i → i < M → 0 < j → j < M → time i=time j → i=j
def Clock.tri {M} (v : Clock M) (u : Coloring) :=
  sweepTriangulation u v.time v.positive v.inj
structure Exchange {M} (v w : Clock M) (i j : ℕ) : Prop where
  before : v.time i + 1 = v.time j
  afterSwap : w.time j + 1 = w.time i
  lost : ∀ p q, Inside M p → Inside M q → v.time p < v.time q → ¬w.time p < w.time q → p=i ∧ q=j
  gained : ∀ p q, Inside M p → Inside M q → w.time p < w.time q → ¬v.time p < v.time q → p=j ∧ q=i
theorem Exchange.symm {M v w i j} (h : @Exchange M v w i j) : Exchange w v j i :=
  ⟨h.afterSwap,h.before,h.gained,h.lost⟩
private theorem event_inside {M a b x} {u : Coloring} (ab : a < b) (bm : b ≤ M)
    (ev : starts M u a b x ∨ stops M u a b x) : Inside M x ∧ a ≤ x ∧ x ≤ b := by
  unfold Inside starts stops at *
  omega
private theorem lost_events {M v w i j a b u} (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    starts M u a b i ∧ stops M u a b j := by
  have ab := ((v.tri u).valid _ old).1
  have bm := ((v.tri u).valid _ old).2
  change a < b at ab
  change b ≤ M at bm
  change (a,b) ∈ sweepEdges M u v.time at old
  change (a,b) ∉ sweepEdges M u w.time at missing
  rw [sweepEdges_iff_precedence w.positive w.inj ab bm] at missing
  push Not at missing
  obtain ⟨p,q,hp,hq,t⟩ := missing
  have ord := (sweepEdges_iff_precedence v.positive v.inj ab bm).mp old p q hp hq
  obtain ⟨rfl,rfl⟩ := ex.lost p q (event_inside ab bm (Or.inl hp)).1
    (event_inside ab bm (Or.inr hq)).1 ord (by omega)
  exact ⟨hp,hq⟩
private theorem event_times {M t a b i j u} {v : ℕ→ℕ}
    (atI : starts M u a b i) (atJ : stops M u a b j)
    (edge : pathEdge (active M u v t) a b) : v i≤t ∧ t<v j := by
  obtain ⟨ea,eb,none⟩ := edge
  unfold active at ea eb none
  unfold starts at atI;unfold stops at atJ
  rcases atI with ⟨_,_,_,_⟩|⟨_,_,_⟩ <;> rcases atJ with ⟨_,_,_,_⟩|⟨_,_,_⟩ <;> grind (splits := 24) only
private theorem lost_at {M v w i j a b u} (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    pathEdge (active M u v.time (v.time i)) a b ∧
    (a ≤ i ∧ i ≤ b) ∧ (a ≤ j ∧ j ≤ b) := by
  obtain ⟨st,sp⟩ := lost_events ex old missing
  obtain ⟨⟨ab,bm⟩,t,path⟩ := old
  have times := event_times (v:=v.time) st sp path
  have next := ex.before
  obtain rfl : t = v.time i := by omega
  exact ⟨path,(event_inside ab bm (Or.inl st)).2,(event_inside ab bm (Or.inr sp)).2⟩
private theorem overlap {P : ℕ → Prop} {i j a b c d : ℕ} (ne : i≠j)
    (p : pathEdge P a b) (q : pathEdge P c d)
    (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) (ki : c ≤ i ∧ i ≤ d) (kj : c ≤ j ∧ j ≤ d) :
    (a,b)=(c,d) := by
  have l : a=c := by
    rcases lt_trichotomy a c with h|h|h
    · exact False.elim (p.2.2 c h (by omega) q.1)
    · exact h
    · exact False.elim (q.2.2 a h (by omega) p.1)
  have r : b=d := by
    rcases lt_trichotomy b d with h|h|h
    · exact False.elim (q.2.2 b (by omega) h p.2.1)
    · exact h
    · exact False.elim (p.2.2 d (by omega) h q.2.1)
  exact Prod.ext l r
theorem lost_unique {M v w i j u} (ex : @Exchange M v w i j) (ne : i≠j) {e f : Chord}
    (he : e ∈ (v.tri u).edges) (me : e ∉ (w.tri u).edges)
    (hf : f ∈ (v.tri u).edges) (mf : f ∉ (w.tri u).edges) : e = f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  obtain ⟨pe,ie,je⟩ := lost_at ex he me
  obtain ⟨pf,if_,jf⟩ := lost_at ex hf mf
  exact overlap ne pe pf ie je if_ jf
private theorem lost_shape {M v w i j a b u} (ij : i < j) (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    (if u i then a=i else a < i) ∧ (if u j then j < b else b=j) := by
  obtain ⟨st,sp⟩ := lost_events ex old missing
  obtain ⟨_,il,jl⟩ := lost_at ex old missing
  cases hi : u i <;> cases hj : u j <;> simp [starts,stops,hi,hj] at st sp ⊢ <;> omega
private theorem gained_shape {M v w i j c d u} (ij : i < j) (ex : @Exchange M v w i j)
    (new_ : (c,d) ∈ (w.tri u).edges) (missing : (c,d) ∉ (v.tri u).edges) :
    (if u i then c < i else c=i) ∧ (if u j then d=j else j < d) := by
  obtain ⟨st,sp⟩ := lost_events ex.symm new_ missing
  obtain ⟨_,jl,il⟩ := lost_at ex.symm new_ missing
  cases hi : u i <;> cases hj : u j <;> simp [starts,stops,hi,hj] at st sp ⊢ <;> omega
theorem adjacent_flip {M v w i j u} (ij : i < j) (ex : @Exchange M v w i j) :
    v.tri u = w.tri u ∨ ∃ q : Quad M, q.i=i ∧ q.j=j ∧ Flip q (v.tri u) (w.tri u) ∧
      (if u i then (q.a,q.r u) ∈ (w.tri u).edges else (q.i,q.s u) ∈ (w.tri u).edges) := by
  by_cases eq : v.tri u = w.tri u
  · exact Or.inl eq
  right
  obtain ⟨⟨a,b⟩,old,mo⟩ := Triangulation.exists_lost eq
  obtain ⟨⟨c,d⟩,new_,mn⟩ := Triangulation.exists_lost (Ne.symm eq)
  have os := lost_shape ij ex old mo
  have ns := gained_shape ij ex new_ mn
  let l := min a c
  let r := max b d
  have lb : l < i := by cases hi : u i <;> simp [hi] at os ns <;> dsimp [l] <;> omega
  have ub : j < r := by cases hj : u j <;> simp [hj] at os ns <;> dsimp [r] <;> omega
  have om := ((v.tri u).valid _ old).2
  have nm := ((w.tri u).valid _ new_).2
  change b ≤ M at om
  change d ≤ M at nm
  let q : Quad M := ⟨l,i,j,r,lb,ij,ub,by dsimp [r]; omega⟩
  have forms : ((a,b) = (q.a,q.r u) ∧ (c,d) = (q.i,q.s u) ∧ u i=false) ∨
      ((a,b) = (q.i,q.s u) ∧ (c,d) = (q.a,q.r u) ∧ u i=true) := by
    cases hi : u i <;> cases hj : u j <;> simp [hi,hj] at os ns
    all_goals simp [Quad.r,Quad.s,q,l,r,hi,hj] <;> omega
  refine ⟨q,rfl,rfl,⟨?_,?_⟩,?_⟩
  ·
    grind only
  · intro e n₁ n₂
    constructor
    ·
      grind (splits := 3) only [lost_unique]
    · intro he
      by_contra h
      have nx := lost_unique ex.symm ij.ne.symm he h new_ mn
      rcases forms with f|f
      · exact n₂ (nx.trans f.2.1)
      · exact n₁ (nx.trans f.2.1)
  · rcases forms with ⟨_,h,k⟩|⟨_,h,k⟩ <;> simpa [k,h] using new_
def swapTick (k t : ℕ) := if t=k then k+1 else if t=k+1 then k else t
private theorem swapTick_twice (k t : ℕ) : swapTick k (swapTick k t) = t := by
  unfold swapTick; split_ifs <;> omega
def Clock.swap {M} (v : Clock M) (k : ℕ) (hk : 0 < k) : Clock M where
  time x := swapTick k (v.time x)
  positive x l h := by have := v.positive x l h; unfold swapTick; split_ifs <;> omega
  inj i j l h l' h' e := by
    have back := congrArg (swapTick k) e
    simp only [swapTick_twice] at back
    exact v.inj i j l h l' h' back
theorem exchange_swap {M} (v : Clock M) {i j : ℕ} (hi : Inside M i) (hj : Inside M j)
    (next : v.time i+1 = v.time j) :
    Exchange v (v.swap (v.time i) (v.positive i hi.1 hi.2)) i j := by
  constructor
  · exact next
  · simp [Clock.swap,swapTick,←next]
  · intro p q hp hq ord no
    change ¬ swapTick _ (v.time p) < swapTick _ (v.time q) at no
    unfold swapTick at no
    have h₁ : v.time p = v.time i := by split_ifs at no <;> omega
    have h₂ : v.time q = v.time j := by split_ifs at no <;> omega
    exact ⟨v.inj p i hp.1 hp.2 hi.1 hi.2 h₁,v.inj q j hq.1 hq.2 hj.1 hj.2 h₂⟩
  · intro p q hp hq ord no
    change swapTick _ (v.time p) < swapTick _ (v.time q) at ord
    unfold swapTick at ord
    have h₁ : v.time p = v.time j := by split_ifs at ord <;> omega
    have h₂ : v.time q = v.time i := by split_ifs at ord <;> omega
    exact ⟨v.inj p j hp.1 hp.2 hj.1 hj.2 h₁,v.inj q i hq.1 hq.2 hi.1 hi.2 h₂⟩
end Reading

namespace Polygon
section
variable {M} (q : Quad M) (u : Coloring)
include q u
def departing : Chord :=
  if u q.i then (q.i,q.s u) else (q.a,q.r u)
def arriving : Chord :=
  if u q.i then (q.a,q.r u) else (q.i,q.s u)
theorem departing_crosses_arriving :
    Crosses M u (departing q u) (arriving q u) := by
  cases h : u q.i <;> simp only [departing,arriving,h,if_true,if_false,reduceCtorEq]
  · exact q.cross u
  · exact alternates_comm (q.cross u)
end
def EdgeStep {M : ℕ} (u : Coloring) (q : Quad M) (E F : Set Chord) : Prop :=
  departing q u ∈ E ∧ arriving q u ∈ F ∧
    ∀ e, e ≠ departing q u → e ≠ arriving q u → (e ∈ E ↔ e ∈ F)
private theorem flipStep {M u} {T U : Triangulation M u} {q} (f : Flip q T U)
    (arr : arriving q u∈U.edges) : EdgeStep u q T.edges U.edges := by
  have no := fun ea eb => U.compatible _ ea _ eb (q.cross u)
  rcases f.exchange with ⟨a,b⟩|⟨a,b⟩ <;> cases k : u q.i <;>
    simp only [EdgeStep,departing,arriving,k,if_true,if_false,Bool.false_eq_true] at arr ⊢
  · exact ⟨a,b,f.outside⟩
  · exact False.elim (no arr b)
  · exact False.elim (no b arr)
  · exact ⟨a,b,fun e n m=>f.outside e m n⟩
private theorem flipOfStep {M u} {T U : Triangulation M u} {q} (s : EdgeStep u q T.edges U.edges) :
    Flip q T U := by
  cases k : u q.i <;> simp only [EdgeStep,departing,arriving,k,if_true,if_false,Bool.false_eq_true] at s
  · exact ⟨Or.inl ⟨s.1,s.2.1⟩,s.2.2⟩
  · exact ⟨Or.inr ⟨s.1,s.2.1⟩,fun e n m=>s.2.2 e m n⟩

def UpFlip {M u} (T U : Triangulation M u) : Prop :=
  ∃ q, Flip q T U ∧ arriving q u∈U.edges
abbrev UpPath {M u} := ReflTransGen (@UpFlip M u)
end Polygon
namespace Reading
open Polygon
theorem adjacent_swap_up {M u i j} {v w : Clock M} (ij : i<j) (ex : Exchange v w i j) :
    v.tri u=w.tri u ∨ UpFlip (v.tri u) (w.tri u) := by
  rcases adjacent_flip (u:=u) ij ex with ok|⟨q,rfl,_,f,new_⟩
  · exact Or.inl ok
  · exact Or.inr ⟨q,f,by cases flag : u q.i <;> simpa [arriving,flag] using new_⟩
end Reading

namespace Reading
open Polygon TypeB
namespace CutOrder
theorem forced_iff {M u} (T : Triangulation M u) {x y} (yi : Inside M y) (xi : Inside M x) (yx:y < x) :
    Forced T x y ↔ ∀ e∈T.edges,belowCut u e x=false → belowCut u e y=false := by
  constructor
  · intro f e he
    have step {a b} (n : Needs T a b) : belowCut u e a=false → belowCut u e b=false := by
      obtain ⟨⟨l,r⟩,d,st,sp⟩:=n
      exact cut_mono (T.valid _ d).1 (T.valid _ d).2 (T.valid _ he).1 (T.valid _ he).2 (T.compatible _ d _ he) st sp
    clear yi xi yx
    induction f with
    | single n => exact step n
    | tail _ n ih => exact (step n) ∘ ih
  · intro mono
    by_contra no
    have tm:=canonicalTime_lt T yi (Or.inr ⟨yx,no⟩)
    obtain ⟨e,he,h,k⟩:=witness_cut (u:=u) xi yi tm
    have mem:e∈T.edges:=by rw [canonicalTime_sweeps T];exact he
    rw [mono _ mem h] at k;contradiction
private def safe (u : Coloring) (x y a b : ℕ) := belowCut u (a,b) x=false → belowCut u (a,b) y=false
set_option maxHeartbeats 1200000 in
private theorem fresh {M u x y} (q : Quad M) (yx:y < x) :
    let R:=safe u x y
    R q.i (q.r u) → R q.a (q.s u) →
    (if u q.i then R q.a (q.r u) else R q.i (q.s u)) := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩:=q
  dsimp only
  cases hi:u i <;> cases hj:u j <;> simp [Quad.r,Quad.s,hi,hj,safe,belowCut]
  all_goals grind (splits := 48)

private theorem inner {M u x y} {T : Triangulation M u} (h : Forced T x y) : Inside M x ∧ Inside M y := by
  have step {x y} (n : Needs T x y) : Inside M x ∧ Inside M y := by
    obtain ⟨⟨a,b⟩,he,st,sp⟩:=n
    have hb := (T.valid _ he).2
    change b ≤ M at hb
    unfold starts at st;unfold stops at sp;unfold Inside;dsimp only at st sp;omega
  induction h with
  | single n=>exact step n
  | tail _ n ih=>exact ⟨ih.1,(step n).2⟩

end CutOrder
open CutOrder in
theorem upFlip_forced {M u} {T U : Triangulation M u} (f : UpFlip T U) {b a : ℕ}
    (hab : a < b) (h : Forced T b a) : Forced U b a := by
  obtain ⟨q,F,orient⟩:=f
  obtain ⟨bi,ai⟩:=inner h
  rw [forced_iff U ai bi hab]
  have src:=(forced_iff T ai bi hab).mp h
  apply F.carry src
  intro s t
  have H:=fresh (u:=u) q hab s t
  have o:=src _ (flipStep F orient).1
  cases c:u q.i <;> simp only [departing,c,Bool.false_eq_true,if_false,if_true] at H o
  · exact ⟨o,H⟩
  · exact ⟨H,o⟩
end Reading

section
variable {I G : Type*} [Group G] {M : CoxeterMatrix I} (cs : CoxeterSystem M G)
def weak (x y : G) : Prop := cs.length x + cs.length (x⁻¹ * y) = cs.length y
private theorem length_bound (x z : G) :
    cs.length z ≤ cs.length x + cs.length (x⁻¹ * z) := by
  simpa using cs.length_mul_le x (x⁻¹ * z)
theorem first_simple_step {x y : G} (h : weak cs x y) (ne : x ≠ y) :
    ∃ i : I, cs.length (x * cs.simple i) = cs.length x + 1 ∧
      weak cs x (x * cs.simple i) ∧ weak cs (x * cs.simple i) y := by
  have hne : x⁻¹ * y ≠ 1 := fun e => ne (inv_mul_eq_one.mp e)
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
  have desc := (cs.isLeftDescent_iff).mp hi
  have cancel : (x * cs.simple i)⁻¹ * y = cs.simple i * (x⁻¹ * y) := by
    simp [mul_assoc, cs.inv_simple]
  have hb := length_bound cs (x * cs.simple i) y
  rw [cancel] at hb
  have ha := cs.length_mul_le x (cs.simple i)
  rw [cs.length_simple] at ha
  unfold weak at h ⊢
  refine ⟨i, by omega, ?_, ?_⟩
  · simp only [inv_mul_cancel_left, cs.length_simple]
    omega
  · rw [cancel]
    omega
end

namespace Reading
open Polygon TypeB
noncomputable def signedClock {n : ℕ} (g : Grp n) : Clock (2*n+1) where
  time := sweepTime (coxeterSignedEquiv n g)
  positive x a b := (sweepTime_bounds _ x a b).1
  inj p q a b c d eq := sweepTime_inj _ ⟨a,b⟩ ⟨c,d⟩ eq
section
variable {n : ℕ} (g : Grp n)
theorem clock_rank (x : Rnk n) : (signedClock g).time (x.val+1) = (rankPerm n g⁻¹ x).val+1 := sweepTime_rankPerm g x
theorem clkValue (x : Rnk n) :
    (signedClock g).time ((rankPerm n g x).val+1) = x.val+1 := by simp [clock_rank]
private theorem clock_outer {x : ℕ} (h : ¬Inside (2*n+1) x) :
    (signedClock g).time x = 0 := by
  change sweepTime _ _ = _
  exact dif_neg h
end
private theorem clock_ext {M : ℕ} {v w : Clock M} (eq : ∀ x, v.time x = w.time x) : v=w := by
  cases v; cases w
  congr 1
  exact funext eq
theorem clock_simple {n : ℕ} (g : Grp n) (i : Fin n) :
    let k := i.val+1
    let l := 2*n-1-i.val
    signedClock (g*simple i) =
      if k=l then (signedClock g).swap k (by omega)
      else ((signedClock g).swap k (by omega)).swap l (by have := i.isLt; omega) := by
  dsimp only
  have hi := i.isLt
  split
  all_goals
    apply clock_ext
    intro x
    by_cases hx : Inside (2*n+1) x
    · obtain ⟨lo,high⟩ := hx
      let y : Rnk n := ⟨x-1,by omega⟩
      have eq : x=y.val+1 := by dsimp [y]; omega
      rw [eq,clock_rank,mul_inv_rev,(csB n).inv_simple,map_mul,mul_apply,simple_rank_val]
      simp only [Clock.swap,clock_rank,swapTick]
      split_ifs <;> omega
    · rw [clock_outer _ hx]
      simp only [Clock.swap,clock_outer g hx,swapTick]
      split_ifs <;> omega
theorem pos_before_simple {n} {g : Grp n} {i : Fin n}
    (asc : (csB n).length (g*simple i) = (csB n).length g + 1) :
    rankPerm n g (loRank i) < rankPerm n g (hiRank i) := by
  apply lt_of_le_of_ne _ ((rankPerm n g).injective.ne (Fin.ne_of_lt (lt_succ_self _)))
  exact le_of_not_gt (fun h=>by have := (SortProof.right_cost g i).mpr h;omega)
def ClockLE {M} (v w : Clock M) :=
  ∀ a b, Inside M a → Inside M b → a < b → v.time b < v.time a → w.time b < w.time a
theorem Exchange.ascends {M v w a b} (e : @Exchange M v w a b) (ab : a < b) : ClockLE v w := by
  intro x y hx hy xy f
  by_contra bad
  obtain ⟨rfl,rfl⟩ := e.lost _ _ hy hx f bad
  omega
theorem chord_convex {M} {v w z : Clock M} (u : Coloring) (h : ClockLE v w) (h' : ClockLE w z) :
    (v.tri u).edges ∩ (z.tri u).edges ⊆ (w.tri u).edges := by
  rintro ⟨a,b⟩ ⟨ev,ez⟩
  have ab : a < b := ((v.tri u).valid _ ev).1
  have bm : b≤M := ((v.tri u).valid _ ev).2
  have prec (v : Clock M) := sweepEdges_iff_precedence (u:=u) v.positive v.inj ab bm
  apply (prec w).mpr
  intro p q hp hq
  have vp := (prec v).mp ev p q hp hq
  have zp := (prec z).mp ez p q hp hq
  have pi : Inside M p := by unfold starts at hp; unfold Inside; omega
  have qi : Inside M q := by unfold stops at hq; unfold Inside; omega
  rcases lt_trichotomy p q with pq|rfl|qp
  · by_contra! no
    have ne := w.inj p q pi.1 pi.2 qi.1 qi.2
    have wq : w.time q < w.time p := lt_of_le_of_ne no (fun t => pq.ne (ne t.symm))
    exact zp.not_gt (h' _ _ pi qi pq wq)
  · exact False.elim (vp.ne rfl)
  · exact h _ _ qi pi qp vp
private theorem active_swap {M k t x} (v : Clock M) (u : Coloring) (hk : 0 < k) (diff : t≠k) :
    active M u (v.swap k hk).time t x ↔ active M u v.time t x := by
  have b : swapTick k (v.time x) ≤ t ↔ v.time x ≤ t := by unfold swapTick; split_ifs <;> omega
  simp only [active,Clock.swap,b]
theorem no_temporary {M k l} (v : Clock M) (u : Coloring) (hk : 0 < k) (hl : 0 < l) (ne : k≠l) :
    let w := v.swap k hk
    (w.tri u).edges ⊆ (v.tri u).edges ∪ ((w.swap l hl).tri u).edges := by
  dsimp only
  rintro ⟨a,b⟩ ⟨valid,t,ha,hb,mid⟩
  by_cases atK : t=k
  · have far : t≠l := by omega
    have pass := fun x => active_swap (x:=x) (v.swap k hk) u hl far
    exact Or.inr ⟨valid,t,(pass a).mpr ha,(pass b).mpr hb,fun x ax xb h => mid x ax xb ((pass x).mp h)⟩
  · have pass := fun x => active_swap (x:=x) v u hk atK
    exact Or.inl ⟨valid,t,(pass a).mp ha,(pass b).mp hb,fun x ax xb h => mid x ax xb ((pass x).mpr h)⟩
section
variable {n : ℕ} (g : Grp n) (i : Fin n) (u : Coloring) (asc : (csB n).length (g*simple i) = (csB n).length g + 1)
include asc
theorem signed_simple_independent :
    ∃ T, ((signedClock g).tri u = T ∨ UpFlip ((signedClock g).tri u) T) ∧
      (T = (signedClock (g*simple i)).tri u ∨ UpFlip T ((signedClock (g*simple i)).tri u)) ∧
      ((signedClock g).tri u).edges ∩ ((signedClock (g*simple i)).tri u).edges ⊆ T.edges ∧
      T.edges ⊆ ((signedClock g).tri u).edges ∪ ((signedClock (g*simple i)).tri u).edges := by
  let v := signedClock g
  let a := rankPerm n g (loRank i)
  let b := rankPerm n g (hiRank i)
  let k := i.val+1
  let l := 2*n-1-i.val
  have hi := i.isLt
  have lo : a.val < b.val := pos_before_simple asc
  have int (x : Rnk n) : Inside (2*n+1) (x.val+1) := ⟨by omega,by have := x.isLt; omega⟩
  have ta : v.time (a.val+1) = k := clkValue g (loRank i)
  have tb : v.time (b.val+1) = k+1 := clkValue g (hiRank i)
  have ex := exchange_swap v (int a) (int b) (show v.time (a.val+1)+1=v.time (b.val+1) by omega)
  let mid := v.swap k (by dsimp [k]; omega)
  have ex' : Exchange v mid (a.val+1) (b.val+1) := by simpa only [ta] using ex
  have f := adjacent_swap_up (u:=u) (by omega : a.val+1 < b.val+1) ex'
  have simple : signedClock (g*simple i) = if k=l then mid
      else mid.swap l (by dsimp [l]; omega) := clock_simple g i
  refine ⟨mid.tri u,f,?_⟩
  by_cases cent : k=l
  · simp only [simple, if_pos cent]
    exact ⟨Or.inl trivial, by intro e edge; exact edge.2, by intro e edge; exact Or.inr edge⟩
  · simp only [simple, if_neg cent]
    let c := oppositeRank b
    let d := oppositeRank a
    have cl : c.val < d.val := (oppositeRank_lt b a).mpr lo
    have ct : v.time (c.val+1) = l := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (hiRank i))).val+1) = l
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,hiRank]; omega
    have dt : v.time (d.val+1) = l+1 := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (loRank i))).val+1) = l+1
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,loRank]
    have kl : k+1<l := by dsimp [k,l] at *; omega
    have cm : mid.time (c.val+1) = l := by change swapTick k _ = l; rw [ct]; unfold swapTick; split_ifs <;> omega
    have dm : mid.time (d.val+1) = l+1 := by change swapTick k _ = l+1; rw [dt]; unfold swapTick; split_ifs <;> omega
    have e := exchange_swap mid (int c) (int d) (show mid.time (c.val+1)+1=mid.time (d.val+1) by omega)
    have endex : Exchange mid (mid.swap l (by omega)) (c.val+1) (d.val+1) := by simpa only [cm] using e
    exact ⟨adjacent_swap_up (u:=u) (by omega : c.val+1 < d.val+1) endex,
      chord_convex u (ex'.ascends (by omega)) (endex.ascends (by omega)),
      no_temporary (k:=k) (l:=l) v u (by dsimp [k]; omega) (by dsimp [l]; omega) cent⟩
end
end Reading

namespace TypeB
section
open scoped symmDiff
theorem left_descent_iff {n} (w : Grp n) (i : Fin n) :
    (csB n).length (simple i * w)<(csB n).length w ↔ before w (hiRank i) (loRank i) := by
  rw [←(csB n).length_inv (simple i*w),mul_inv_rev,CoxeterSystem.inv_simple,←(csB n).length_inv w]
  exact SortProof.right_cost w⁻¹ i
def preservesCut {n : ℕ} (i : Fin n) (w : Grp n) : Prop :=
  ∀ x : Rnk n, (rankPerm n w x).val ≤ i.val ↔ x.val ≤ i.val
section
variable {n : ℕ}
theorem preservesCut_mul (i : Fin n) {u v : Grp n}
    (hu : preservesCut i u) (hv : preservesCut i v) : preservesCut i (u*v) := by
  intro x; rw [map_mul,mul_apply,hu,hv]
theorem preservesCut_simple {i j : Fin n} (h : j ≠ i) :
    preservesCut i (simple j) := by
  intro x
  rw [simple_rank_val]
  have hi := i.isLt; have hj := j.isLt; have hx := x.isLt
  have he : j.val ≠ i.val := fun e => h (Fin.ext e)
  split_ifs <;> omega
theorem preservesCut_word (i : Fin n) (l : Word n) (h : i ∉ l) :
    preservesCut i ((csB n).wordProd l) := by
  induction l with
  | nil => intro x; simp
  | cons j l ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact preservesCut_mul i (preservesCut_simple (by grind)) (ih (by grind))
theorem cut_no_descent {i : Fin n} {w : Grp n} (h : preservesCut i w) :
    ¬before w (hiRank i) (loRank i) := by
  have hl : (rankPerm n w⁻¹ (loRank i)).val ≤ i.val := (h _).mp (by simp [loRank])
  have hh : ¬(rankPerm n w⁻¹ (hiRank i)).val ≤ i.val := by
    intro hm
    have := (h _).mpr hm
    simpa [hiRank] using this
  exact fun e => hh (le_trans (Nat.le_of_lt (Fin.lt_def.mp e)) hl)
end
end

def avoids {N : ℕ} (upper : Fin N → Prop) (time : Equiv.Perm (Fin N)) : Prop :=
  ∀ a b c, a < b → b < c → time c < time a →
    (upper b → time c < time b) ∧ (¬upper b → time b < time a)
theorem avoids_relabel {N : ℕ} (U V : Fin N → Prop) (p g : Equiv.Perm (Fin N))
    (hu : ∀ a b c, a<b → b<c → g a<g b → g b<g c → (U b ↔ V (g b)))
    (hs : ∀ a b, a<b → g b<g a →
      (0 < a.val → (U a ↔ p b<p a)) ∧ (b.val+1 < N → (U b ↔ p a<p b)))
    (hv : avoids V (p * g⁻¹)) : avoids U p := by
  intro a b c hab hbc hca
  rcases (g.injective.ne hab.ne).lt_or_gt with hab'|hba'
  · rcases (g.injective.ne hbc.ne).lt_or_gt with hbc'|hcb'
    · have h := hv (g a) (g b) (g c) hab' hbc'
      simp only [mul_apply,inv_def,Equiv.symm_apply_apply] at h
      exact ⟨fun hU => (h hca).1 ((hu _ _ _ hab hbc hab' hbc').mp hU),
        fun hn => (h hca).2 (fun hV => hn ((hu _ _ _ hab hbc hab' hbc').mpr hV))⟩
    ·
      grind (splits := 3) only [Fin.lt_def.mp, p.injective.ne]
  ·
    grind (splits := 3) only [Fin.lt_def.mp, c.isLt, p.injective.ne]
theorem avoids_separates_cut {N : ℕ} {U : Fin N → Prop} {p : Equiv.Perm (Fin N)}
    {l h : Fin N} (hadj : h.val=l.val+1) (hup : 0<l.val → U l)
    (hdown : h.val+1<N → ¬U h) (hp : avoids U p) (hpos : p l < p h)
    {a c : Fin N} (ha : a ≤ l) (hc : h ≤ c) : p a < p c := by
  have hlh : l<h := Fin.lt_def.mpr (by omega)
  have hac : a<c := lt_of_le_of_lt ha (lt_of_lt_of_le hlh hc)
  rcases (p.injective.ne hac.ne).lt_or_gt with h|hca
  · exact h
  exfalso
  have hcl : p c < p l := by
    rcases ha.lt_or_eq with hal|rfl
    · exact (hp a l c hal (lt_of_lt_of_le hlh hc) hca).1 (hup (by have := Fin.lt_def.mp hal; omega))
    · exact hca
  rcases hc.lt_or_eq with hhc|rfl
  · exact hpos.not_gt ((hp l h c hlh hhc hcl).2 (hdown (by have := Fin.lt_def.mp hhc; have := c.isLt; omega)))
  · exact hpos.not_gt hcl
private theorem cutImage {N : ℕ} (p : Equiv.Perm (Fin N)) (l : Fin N)
    (hs : ∀ x y, x ≤ l → l < y → p x < p y) : ∀ x, p x ≤ l ↔ x ≤ l := by
  let S := Finset.Iic l
  have hout (x : Fin N) (hx : l < x) : l < p x := by
    by_contra! hp
    have sub : S.image p ⊆ S := by
      grind
    have eq : S.image p = S := Finset.eq_of_subset_of_card_le sub
      (Finset.card_image_of_injective S p.injective).ge
    have mem : p x ∈ S.image p := by rw [eq]; exact mem_Iic.mpr hp
    obtain ⟨a,ha,hax⟩ := mem_image.mp mem
    exact hx.not_ge (p.injective hax ▸ mem_Iic.mp ha)
  have sub : S.image p.symm ⊆ S := by
    grind [Equiv.apply_symm_apply]
  have eq : S.image p.symm = S := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective S p.symm.injective).ge
  intro x
  constructor
  · intro h; exact le_of_not_gt fun e => (hout _ e).not_ge h
  · intro h
    obtain ⟨a,ha,hax⟩ := mem_image.mp (show x ∈ S.image p.symm by rw [eq]; exact mem_Iic.mpr h)
    rw [←hax,Equiv.apply_symm_apply]; exact mem_Iic.mp ha
theorem cut_of_avoids {n : ℕ} (w : Grp n) (i : Fin n) (U : Rnk n → Prop)
    (hu : 0 < i.val → U (loRank i)) (hd : (hiRank i).val+1<2*n → ¬U (hiRank i))
    (ha : avoids U (rankPerm n w⁻¹)) (hn : ¬before w (hiRank i) (loRank i)) :
    preservesCut i w := by
  have hne : rankPerm n w⁻¹ (loRank i) ≠ rankPerm n w⁻¹ (hiRank i) :=
    (rankPerm n w⁻¹).injective.ne (show loRank i < hiRank i from lt_succ_self _).ne
  have hp := lt_of_le_of_ne (le_of_not_gt hn) hne
  have h := cutImage (rankPerm n w⁻¹) (loRank i) (fun x y hx hy =>
    avoids_separates_cut (l := loRank i) (h := hiRank i) rfl hu hd ha hp hx
      (show (hiRank i).val ≤ y.val from Fin.lt_def.mp hy))
  intro x
  have he := h (rankPerm n w x)
  change rankPerm n w x ≤ loRank i ↔ x ≤ loRank i
  simpa only [map_inv,inv_def,Equiv.symm_apply_apply] using he.symm

def fullWord {n : ℕ} (ω : Word n) : Prop := ω.Nodup ∧ ∀ i, i∈ω
theorem full_rotate {n : ℕ} {i : Fin n} {t : Word n} (hf : fullWord (i::t)) :
    fullWord (t++[i]) := by
  rcases hf with ⟨hn,ha⟩
  exact ⟨by simp [List.nodup_append,List.disjoint_left] at hn ⊢; exact ⟨hn.2,fun x hx e => hn.1 (e ▸ hx)⟩,
    by intro j; simpa [or_comm] using ha j⟩
def edgeNumber (n k : ℕ) := min k (2*n-2-k)
def upperRank {n : ℕ} (ω : Word n) (x : Rnk n) : Prop :=
  (ω.map Fin.val).idxOf (edgeNumber n x.val) < (ω.map Fin.val).idxOf (edgeNumber n (x.val-1))
private noncomputable abbrev S {n : ℕ} (i : Fin n) := rankPerm n (simple i)
section
variable {n : ℕ} (i : Fin n)
include i
theorem reflected_pair (a b : Rnk n) (hab : a < b)
    (hr : S i b < S i a) :
    (a=loRank i ∧ b=hiRank i) ∨ (a=oppositeRank (hiRank i) ∧ b=oppositeRank (loRank i)) := by
  have h (z : Rnk n) := simple_rank_val i z
  change (S i b).val < (S i a).val at hr
  change a.val < b.val at hab
  rw [h,h] at hr
  simp only [← Fin.val_inj,loRank,hiRank,oppositeRank]
  have := a.isLt; have := b.isLt; have := i.isLt
  split_ifs at hr <;> omega
theorem simple_moves_pair {a b : Rnk n} (hab : a < b) (hr : S i b < S i a) :
    S i a = b ∧ S i b = a := by
  have hl : S i (loRank i) = hiRank i := by
    apply Fin.ext
    rw [simple_rank_val]
    simp [loRank,hiRank]
  have hh : S i (hiRank i) = loRank i := by
    rw [←hl,←mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]
    rfl
  rcases reflected_pair i a b hab hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hl,hh⟩
  · exact ⟨(rankPerm_opposite ..).trans (congrArg _ hh),(rankPerm_opposite ..).trans (congrArg _ hl)⟩
private theorem edge_sides (x : Rnk n) (h₀ : 0<x.val) (hN : x.val+1<2*n) :
    let r := edgeNumber n x.val
    let l := edgeNumber n (x.val-1)
    r<n ∧ l<n ∧ r ≠ l ∧ ((S i x).val > x.val ↔ r=i.val) ∧ ((S i x).val < x.val ↔ l=i.val) := by
  simp only [edgeNumber,simple_rank_val]
  have := i.isLt
  simp only [min_def]
  split_ifs <;> omega
end
section
variable {n : ℕ} {i : Fin n} {t : Word n} (hf : fullWord (i::t))
include hf i t
private theorem rotated_indices (k : ℕ) (hk : k<n) :
    (t.map Fin.val).idxOf k < t.length ↔ k≠i.val := by
  have hn : i∉t := (List.nodup_cons.mp hf.1).1
  have hall := hf.2 ⟨k,hk⟩
  rw [←List.length_map (f := Fin.val),List.idxOf_lt_length_iff]
  simp only [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩ h
    exact hn (Fin.ext h ▸ hj)
  · intro h
    exact ⟨⟨k,hk⟩,(List.mem_cons.mp hall).resolve_left (fun e => h (congrArg Fin.val e)),rfl⟩
private theorem priority {a b : ℕ} (ha : a<n) (hb : b<n) (hne : a≠b) :
    let base := t.map Fin.val
    let old := (i::t).map Fin.val
    let new := (t++[i]).map Fin.val
    (old.idxOf a < old.idxOf b ↔ if a=i.val then True else if b=i.val then False else base.idxOf a<base.idxOf b) ∧
    (new.idxOf a < new.idxOf b ↔ if a=i.val then False else if b=i.val then True else base.idxOf a<base.idxOf b) := by
  have ha' := rotated_indices hf a ha
  have hb' := rotated_indices hf b hb
  have hn : i.val ∉ t.map Fin.val := by
    intro hm
    have := List.idxOf_lt_length_of_mem hm
    simp only [List.length_map] at this
    exact (rotated_indices hf _ i.isLt).mp this rfl
  have mem (k : ℕ) (hk : k<n) (hki : k≠i.val) : k∈t.map Fin.val :=
    List.idxOf_lt_length_iff.mp (by simpa only [List.length_map] using (rotated_indices hf _ hk).mpr hki)
  by_cases he : a=i.val
  · subst a
    have hbi : b≠i.val := hne.symm
    have hh := hb'.mpr hbi
    simp [List.idxOf_cons_ne _ hne,List.idxOf_append_of_notMem hn,
      List.idxOf_append_of_mem (mem b hb hbi),hh.le]
  · by_cases he' : b=i.val
    ·
      simp_all [ha'.mpr, List.idxOf_cons_ne, Ne.symm, List.idxOf_append_of_notMem, List.idxOf_append_of_mem] <;> omega
    · simp [List.idxOf_cons_ne _ (Ne.symm he),List.idxOf_cons_ne _ (Ne.symm he'),
        List.idxOf_append_of_mem (mem a ha he),List.idxOf_append_of_mem (mem b hb he'),he,he']
theorem upper_rotation (x : Rnk n) (h₀ : 0 < x.val) (hN : x.val+1 < 2*n) :
    (S i x ≠ x → (upperRank (i::t) x ↔ x < S i x) ∧ (upperRank (t++[i]) x ↔ S i x < x)) ∧
    (S i x = x → (upperRank (i::t) x ↔ upperRank (t++[i]) x)) := by
  obtain ⟨hr,hl,hne,hu,hd⟩ := edge_sides i x h₀ hN
  obtain ⟨ho,hn⟩ := priority hf hr hl hne
  unfold upperRank
  rw [ho,hn]
  rcases lt_trichotomy x (S i x) with h|h|h
  · simp [hu.mp h,show edgeNumber n (x.val-1) ≠ i.val from fun e => (hd.mpr e).not_gt h,h,h.not_gt,h.ne.symm]
  · have h₁ : edgeNumber n x.val ≠ i.val := fun e => (hu.mpr e).ne (congrArg Fin.val h)
    have h₂ : edgeNumber n (x.val-1) ≠ i.val := fun e => (hd.mpr e).ne (congrArg Fin.val h.symm)
    simp only [if_neg h₁,if_neg h₂]
    exact ⟨fun he => (he h.symm).elim, fun _ => trivial⟩
  · simp [hd.mp h,show edgeNumber n x.val ≠ i.val from fun e => (hu.mpr e).not_gt h,h,h.not_gt,h.ne]
end

private noncomputable abbrev G {n : ℕ} (i : Fin n) := rankPerm n (simple i)
private theorem gi {n : ℕ} (i : Fin n) : (G i)⁻¹ = G i := by
  rw [←map_inv,CoxeterSystem.inv_simple]
private theorem gg {n : ℕ} (i : Fin n) (x : Rnk n) : G i (G i x) = x := by
  rw [←mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]
  rfl
section
variable {n : ℕ} {i : Fin n}
private theorem transfer_color {t : Word n} (hf : fullWord (i::t))
    (x : Rnk n) (z₁ : 0 < x.val) (z₂ : x.val+1 < 2*n)
    (s₁ : 0 < (G i x).val) (s₂ : (G i x).val+1 < 2*n) :
    upperRank (i::t) x ↔ upperRank (t++[i]) (G i x) := by
  by_cases he : G i x = x
  · rw [he]; exact (upper_rotation hf x z₁ z₂).2 he
  have he' : G i (G i x) ≠ G i x := (G i).injective.ne he
  rw [((upper_rotation hf x z₁ z₂).1 he).1,
      ((upper_rotation hf (G i x) s₁ s₂).1 he').2,gg]
private theorem swapped_time {w : Grp n}
    (h : before w (hiRank i) (loRank i)) (a b : Rnk n) (hab : a<b) (hg : G i b < G i a) :
    before w b a := by
  rcases reflected_pair i a b hab hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · simpa only [before,rankPerm_opposite,oppositeRank_lt] using! h
theorem avoids_take {t : Word n} (hf : fullWord (i::t)) (w : Grp n)
    (h : before w (hiRank i) (loRank i)) :
    avoids (upperRank (i::t)) (rankPerm n w⁻¹) ↔
    avoids (upperRank (t++[i])) (rankPerm n ((simple i*w)⁻¹)) := by
  let p := rankPerm n w⁻¹
  let g := G i
  let U := upperRank (i::t)
  let V := upperRank (t++[i])
  have h₁ (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hag : g a<g b) (hbg : g b<g c) :
      U b ↔ V (g b) := transfer_color hf b (by have := Fin.lt_def.mp hab; omega)
        (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)
        (by change 0 < (g b).val; have := Fin.lt_def.mp hag; omega)
        (by change (g b).val+1 < 2*n; have := Fin.lt_def.mp hbg; have := (g c).isLt; omega)
  have h₂ (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hag : g a<g b) (hbg : g b<g c) :
      V b ↔ U (g b) := by
    have := h₁ (g a) (g b) (g c) hag hbg
    simpa only [g,gg] using! (this (by simpa only [g,gg] using hab) (by simpa only [g,gg] using hbc)).symm
  have colors (a b : Rnk n) (ab : a<b) (rev : g b<g a) :
      ((0<a.val → (U a ↔ p b<p a)) ∧ (b.val+1<2*n → (U b ↔ p a<p b))) ∧
      ((0<a.val → (V a ↔ (p*g) b<(p*g) a)) ∧ (b.val+1<2*n → (V b ↔ (p*g) a<(p*g) b))) := by
    have fall : p b<p a := swapped_time h _ _ ab rev
    obtain ⟨ha,hb⟩ := simple_moves_pair i ab rev
    have A (z : 0<a.val) := (upper_rotation hf a z (by have := b.isLt;have := Fin.lt_def.mp ab;omega)).1 (ha.trans_ne ab.ne.symm)
    have B (z : b.val+1<2*n) := (upper_rotation hf b (by have := Fin.lt_def.mp ab;omega) z).1 (hb.trans_ne ab.ne)
    dsimp only [U,V,g,p] at *
    simp only [mul_apply,ha,hb] at A B ⊢
    grind
  rw [mul_inv_rev,CoxeterSystem.inv_simple,map_mul]
  change avoids U p ↔ avoids V (p*g)
  have hgi : g⁻¹=g := gi i
  constructor
  · intro hv
    apply avoids_relabel V U (p*g) g h₂ (fun a b ab hg=>(colors a b ab hg).2)
    simpa [mul_assoc] using hv
  · intro hv
    apply avoids_relabel U V p g h₁ (fun a b ab hg=>(colors a b ab hg).1)
    simpa only [hgi] using hv
private theorem cut_order {w : Grp n} (h : preservesCut i w)
    (a b : Rnk n) (ha : a.val ≤ i.val) (hb : i.val < b.val) : before w a b := by
  have h₁ := h (rankPerm n w⁻¹ a)
  have h₂ := h (rankPerm n w⁻¹ b)
  simp only [map_inv,inv_def,Equiv.apply_symm_apply] at h₁ h₂
  have hl := h₁.mp ha
  have ht := h₂.not.mp hb.not_ge
  change (rankPerm n w⁻¹ a).val < (rankPerm n w⁻¹ b).val
  rw [map_inv]
  exact Nat.lt_of_le_of_lt hl (Nat.lt_of_not_ge ht)
theorem avoids_skip {t : Word n} (hf : fullWord (i::t)) (w : Grp n)
    (hcut : preservesCut i w) : avoids (upperRank (i::t)) (rankPerm n w⁻¹) ↔
    avoids (upperRank (t++[i])) (rankPerm n w⁻¹) := by
  have fixed (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hca : before w c a) : G i b = b := by
    have block : ¬(a.val ≤ i.val ∧ i.val < c.val) := fun ⟨ha,hc⟩ => hca.not_gt (cut_order hcut _ _ ha hc)
    have hr : before w (oppositeRank a) (oppositeRank c) := by
      simpa only [before,rankPerm_opposite,oppositeRank_lt] using! hca
    have mirror : ¬((oppositeRank c).val ≤ i.val ∧ i.val < (oppositeRank a).val) :=
      fun ⟨hc,ha⟩ => hr.not_gt (cut_order hcut _ _ hc ha)
    change ¬(2*n-1-c.val ≤ i.val ∧ i.val < 2*n-1-a.val) at mirror
    have hab' := Fin.lt_def.mp hab; have hbc' := Fin.lt_def.mp hbc
    apply Fin.ext
    rw [simple_rank_val]
    split_ifs <;> omega
  have he (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hca : before w c a) :
      upperRank (i::t) b ↔ upperRank (t++[i]) b :=
    (upper_rotation hf b (by have := Fin.lt_def.mp hab; omega)
      (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)).2 (fixed _ _ _ hab hbc hca)
  constructor <;> intro hv a b c hab hbc hca
  · rw [←he _ _ _ hab hbc hca]; exact hv _ _ _ hab hbc hca
  · rw [he _ _ _ hab hbc hca]; exact hv _ _ _ hab hbc hca
end
end TypeB

namespace Coxeter
abbrev system := TypeB.csB
abbrev W := TypeB.Grp
def sortable {n : ℕ} (ω : Word n) (w : W n) : Prop :=
  ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B ⊆ A) ∧
    (system n).IsReduced (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) ∧
    (system n).wordProd (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) = w
end Coxeter

namespace TypeB
namespace Columns
variable {n : ℕ}
abbrev Height (n : ℕ) := Fin n→ℕ

def row (ω : Word n) (H : Height n) (z : ℕ) := ω.filter (fun i=>decide (z<H i))

def matrix (ω : Word n) (H : Height n) (z : ℕ) : ℕ → Word n
  | 0 => []
  | m+1 => row ω H z ++ matrix ω H (z+1) m

def bit (s : Fin n) (H : Height n) (z : ℕ) : Word n := if z<H s then [s] else []
abbrev shift (s : Fin n) (H : Height n) := Function.update H s (H s-1)

theorem slide (s : Fin n) (tail : Word n) (off : s∉tail) (H : Height n) (z m : ℕ) :
    bit s H z ++ matrix (tail++[s]) (shift s H) z m =
    matrix (s::tail) H z m ++ bit s H (z+m) := by
  induction m generalizing z with
  | zero => simp [matrix]
  | succ m ih =>
    have onTail : row tail (shift s H) z = row tail H z :=
      List.filter_congr (fun t ht=> by simp [shift,update_of_ne (fun he=>off (he ▸ ht) : t≠s)])
    have next : row [s] (shift s H) z=bit s H (z+1) := by
      by_cases q : z+1<H s
      · simp [row,shift,bit,q,show z<H s-1 by omega]
      · simp [row,shift,bit,q,show ¬z<H s-1 by omega]
    have head : row (s::tail) H z=bit s H z++row tail H z := by by_cases p : z<H s <;> simp [row,bit,p]
    have split : row (tail++[s]) (shift s H) z=row tail H z++bit s H (z+1) := by
      change (tail++[s]).filter _=_
      rw [List.filter_append];exact congrArg₂ (·++·) onTail next
    simp only [matrix,head,split,List.append_assoc,ih,show z+1+m=z+(m+1) by omega]

def count (K : List (Finset (Fin n))) : Height n := fun i=>(K.filter (fun A=>decide (i∈A))).length

theorem heights {K : List (Finset (Fin n))} (hK : K.Pairwise (fun A B=>B⊆A)) (ω : Word n) :
    matrix ω (count K) 0 K.length = K.flatMap (fun A => ω.filter (fun s=>decide (s∈A))) := by
  induction K with
  | nil => rfl
  | cons A K ih =>
    obtain ⟨incl,hn⟩ := List.pairwise_cons.mp hK
    have bound {s} (hs : s∉A) : count K s=0 := by
      simpa [count] using (fun B (hB:B∈K) h=>hs (incl B hB h) : ∀ B∈K, s∉B)
    have hb (s : Fin n) : (0<count (A::K) s) ↔ s∈A := by
      by_cases hs : s∈A
      · simp [count,hs]
      · have h := bound hs; unfold count at h ⊢; simp [hs,h]
    have next (z i) : z+1<count (A::K) i ↔ z<count K i := by
      by_cases hs : i∈A
      · simp [count,hs]
      · have := bound hs; unfold count at *;simp [hs,this]
    have rows (z m) : matrix ω (count (A::K)) (z+1) m=matrix ω (count K) z m := by
      induction m generalizing z with
      | zero => rfl
      | succ m t =>
        exact congrArg₂ (·++·) (List.filter_congr (fun i _=> by simp [next])) (t (z+1))
    exact congrArg₂ (·++·) (List.filter_congr (fun i _=> by simp [hb])) ((rows 0 K.length).trans (ih hn))

theorem witness (ω : Word n) (H : Height n) (b : ℕ) :
    ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B=>B⊆A) ∧
      K.flatMap (fun A => ω.filter (fun s=>decide (s∈A)))=matrix ω H 0 b := by
  let block (j : ℕ) := Finset.univ.filter (fun i=>j<H i)
  have pair : ((List.range' 0 b).map block).Pairwise (fun A B => B⊆A) := by
    apply List.pairwise_map.mpr ((List.pairwise_lt_range' 1).imp ?_)
    intro a b lt i m; simp [block] at m ⊢; omega
  refine ⟨_,pair,?_⟩
  clear pair
  generalize 0=z
  induction b generalizing z with
  | zero => rfl
  | succ b ih => simp [List.range'_succ,matrix,row,block,←ih (z+1)]
abbrev desc (w : Grp n) (s : Fin n) := before w (hiRank s) (loRank s)
abbrev good (ω : Word n) (w : Grp n) := avoids (upperRank ω) (rankPerm n w⁻¹)

theorem first {s : Fin n} {l} (h : (csB n).IsReduced (s::l)) : desc ((csB n).wordProd (s::l)) s := by
  have r : (csB n).IsReduced l := h.drop 1
  apply (left_descent_iff ..).mp
  rw [CoxeterSystem.wordProd_cons,CoxeterSystem.simple_mul_simple_cancel_left,r.eq,←CoxeterSystem.wordProd_cons,h.eq]
  simp

theorem cut_excludes {s : Fin n} {l} (r : (csB n).IsReduced l) (c : preservesCut s ((csB n).wordProd l)) : s∉l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ne : i≠s := by rintro rfl;exact (cut_no_descent c) (first r)
    have cut := preservesCut_mul s (preservesCut_simple ne) c
    rw [CoxeterSystem.wordProd_cons,CoxeterSystem.simple_mul_simple_cancel_left] at cut
    simpa [ne.symm] using ih (r.drop 1) cut

theorem height_zero {s : Fin n} {H : Height n} {ω b} (bound : H s≤b) (mem : s∈ω) :
    s∉matrix ω H 0 b ↔ H s=0 := by
  constructor
  · intro absent
    by_contra! pos
    obtain ⟨m,rfl⟩ : ∃ m,b=m+1 := ⟨b-1,by omega⟩
    exact absent (List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simpa using (Nat.zero_lt_of_ne_zero pos)⟩))
  · intro e
    have aux (z b) : s∉matrix ω H z b := by
      induction b generalizing z with
      | zero => simp [matrix]
      | succ b ih => simp [matrix,row,e,ih]
    exact aux 0 b

def WordFor (ω : Word n) (H : Height n) (b : ℕ) (w : Grp n) :=
  (∀ s,H s≤b) ∧ (csB n).IsReduced (matrix ω H 0 b) ∧ (csB n).wordProd (matrix ω H 0 b)=w

theorem certificate (ω : Word n) (w : Grp n) :
    Coxeter.sortable ω w ↔ ∃ H b, WordFor ω H b w := by
  constructor
  · rintro ⟨K,hn,hr,hp⟩
    refine ⟨count K,K.length,fun s=>(List.length_filter_le ..),?_⟩
    simpa [heights hn] using And.intro hr hp
  · rintro ⟨H,b,_,hr,hp⟩
    obtain ⟨K,hn,e⟩ := witness ω H b
    exact ⟨K,hn,e.symm ▸ hr,e.symm ▸ hp⟩

theorem pad {H : Height n} {ω} {z b} (bound : ∀ s,H s≤z+b) :
    matrix ω H z (b+1)=matrix ω H z b := by
  induction b generalizing z with
  | zero => simpa [matrix,row] using (fun i (_:i∈ω)=>not_lt_of_ge (bound i) : ∀ i∈ω, ¬z<H i)
  | succ b ih => exact congrArg (_++·) (ih (z:=z+1) (fun i=>by have := bound i;omega))

theorem strip {s : Fin n} {t H b} (off : s∉t) (bound : H s≤b) :
    matrix (s::t) H 0 b = bit s H 0 ++ matrix (t++[s]) (shift s H) 0 b := by
  simpa only [Nat.zero_add,bit,if_neg (not_lt_of_ge bound),List.append_nil] using (slide s t off H 0 b).symm

theorem remain {s : Fin n} (H : Height n) (w : Grp n) (b : ℕ) {t} (off : s∉t)
    (c : WordFor (s::t) H b w) :
    (H s>0 ↔ desc w s) ∧
    WordFor (t++[s]) (shift s H) b (if H s>0 then simple s*w else w) := by
  obtain ⟨bound,red,prod⟩ := c
  have bd (i) : shift s H i ≤ b := by by_cases e:i=s <;> simp [shift,e,update_of_ne] <;> first | exact bound _ | have := bound s;omega
  have a := strip off (bound s)
  by_cases pos : H s>0
  · simp [bit,pos] at a
    rw [a] at red prod
    have d := prod ▸ first red
    refine ⟨iff_of_true pos d,bd,?_,?_⟩
    · simpa [pos] using red.drop 1
    · rw [if_pos pos,←prod,CoxeterSystem.wordProd_cons,CoxeterSystem.simple_mul_simple_cancel_left]
  · have zero : H s=0 := by omega
    have miss := (height_zero (H:=H) (bound s) (List.mem_cons_self (a:=s) (l:=t))).mpr zero
    have neg := cut_no_descent (prod ▸ preservesCut_word s _ miss)
    simp [bit,pos] at a
    exact ⟨iff_of_false pos neg,bd,a ▸ red,by simpa [pos] using a ▸ prod⟩

theorem prepend {s : Fin n} {t w} (off : s∉t) (H : Height n) (b) (chooseS : Bool)
    (c : WordFor (t++[s]) H b (if chooseS then simple s*w else w))
    (step : if chooseS then desc w s else preservesCut s w) : Coxeter.sortable (s::t) w := by
  obtain ⟨bound,red,prod⟩ := c
  apply (certificate ..).mpr
  cases chooseS with
  | false =>
    have cut : preservesCut s ((csB n).wordProd (matrix (t++[s]) H 0 b)) := prod ▸ step
    have zero := (height_zero (bound s) (List.mem_append_right t (List.mem_singleton_self s))).mp (cut_excludes red cut)
    have fix : shift s H=H := by simp [shift,show H s-1=H s by omega,Function.update_eq_self]
    have a := strip (H:=H) off (bound s)
    simp [bit,zero,fix] at a
    exact ⟨H,b,bound,a.symm ▸ red,a.symm ▸ prod⟩
  | true =>
    change (csB n).wordProd _=simple s*w at prod
    let J := Function.update H s (H s+1)
    have bd (i) : J i≤b+1 := by by_cases e:i=s <;> simp [J,e,update_of_ne] <;> first | exact bound _ | have := bound i;omega
    have fix : shift s J=H := by simp [J,shift,Function.update_idem,Function.update_eq_self]
    have a := strip off (bd s)
    simp only [fix,bit,show 0<J s by simp [J],if_true,List.singleton_append,pad (z:=0) (by simpa using bound)] at a
    have prod' : (csB n).wordProd (matrix (s::t) J 0 (b+1))=w := by
      rw [a,CoxeterSystem.wordProd_cons,prod,CoxeterSystem.simple_mul_simple_cancel_left]
    refine ⟨J,b+1,bd,?_,prod'⟩
    change (csB n).length _=_
    rw [prod',a,List.length_cons,←red.eq,prod]
    have d := (left_descent_iff w s).mpr step
    have := (csB n).length_simple_mul w s
    simp only [simple] at *
    omega
private theorem cut_on_skip {n : ℕ} {i : Fin n} {t : Word n} (hf : fullWord (i::t))
    {w : Grp n} (ha : avoids (upperRank (i::t)) (rankPerm n w⁻¹))
    (hn : ¬before w (hiRank i) (loRank i)) : preservesCut i w := by
  have hlo : rankPerm n (simple i) (loRank i) = hiRank i := by
    apply Fin.ext; rw [simple_rank_val]; simp [loRank,hiRank]
  have hhi : rankPerm n (simple i) (hiRank i) = loRank i := by
    rw [←hlo,←mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]; rfl
  have hlt : loRank i < hiRank i := lt_succ_self _
  apply cut_of_avoids w i _ _ _ ha hn
  · intro h
    have hv := ((upper_rotation hf (loRank i) h (hiRank i).isLt).1 (hlo.trans_ne hlt.ne.symm)).1
    exact hv.mpr (hlo ▸ hlt)
  · intro h
    have hv := ((upper_rotation hf (hiRank i) (Nat.zero_lt_succ _) h).1 (hhi.trans_ne hlt.ne)).1
    exact fun he => hlt.not_gt (hhi ▸ hv.mp he)
abbrev Claim (ω : Word n) (w : Grp n) := Coxeter.sortable ω w ↔ good ω w

private theorem step {s : Fin n} {t : Word n} (hf : fullWord (s::t)) (w : Grp n)
    (b : Bool) (pos : b=true ↔ desc w s)
    (ih : Claim (t++[s]) (if b then simple s*w else w)) : Claim (s::t) w := by
  have off := (List.nodup_cons.mp hf.1).1
  constructor
  · intro H
    obtain ⟨F,c,W⟩ := (certificate ..).mp H
    obtain ⟨v,K⟩ := remain (s:=s) F w c off W
    cases b with
    | true =>
      have d := pos.mp rfl
      have g := ih.mp ((certificate ..).mpr ⟨_,_,by simpa [v.mpr d] using K⟩)
      exact (avoids_take hf w d).mpr g
    | false =>
      have nd : ¬desc w s := by simpa using pos.symm.not
      have z : F s=0 := by have := v.not.mpr nd;omega
      have cut := W.2.2 ▸ preservesCut_word s _ ((height_zero (W.1 s) List.mem_cons_self).mpr z)
      exact (avoids_skip hf w cut).mpr (ih.mp ((certificate ..).mpr ⟨_,_,by simpa [z] using K⟩))
  · intro G
    have f : if b then desc w s else preservesCut s w := by
      cases b with
      | true => exact pos.mp rfl
      | false => apply cut_on_skip hf G; intro d; exact Bool.noConfusion (pos.mpr d)
    have nxt : good (t++[s]) (if b then simple s*w else w) := by
      cases b with
      | false => exact (avoids_skip hf w f).mp G
      | true => exact (avoids_take hf w f).mp G
    obtain ⟨F,c,W⟩ := (certificate ..).mp (ih.mpr nxt)
    exact prepend off F c b W f

theorem from_columns (ω : Word n) (hf : fullWord ω) (w : Grp n) : Claim ω w := by
  induction k : (csB n).length w using Nat.strong_induction_on generalizing ω w with
  | h k ih =>
    by_cases one : w=1
    · subst w
      refine iff_of_true ⟨[],by simp,by simp [CoxeterSystem.IsReduced],by simp⟩ ?_
      intro a b c ab bc ca
      simp only [inv_one,map_one,Equiv.Perm.one_apply] at ca
      exact ((ab.trans bc).not_gt ca).elim
    obtain ⟨s,d⟩ := (csB n).exists_leftDescent_of_ne_one one
    have take {i : Fin n} {T : Word n} (v : fullWord (i::T)) (g : desc w i) : Claim (i::T) w :=
      step v w true (iff_of_true rfl g) (ih _ (k ▸ (left_descent_iff w i).mpr g) _ (full_rotate v) _ rfl)
    obtain ⟨L,R,eq⟩ := List.mem_iff_append.mp (hf.2 s)
    have run (L R : Word n) (v : fullWord (L++s::R)) : Claim (L++s::R) w := by
      induction L generalizing R with
      | nil => exact take v ((left_descent_iff w s).mp d)
      | cons i L lp =>
        by_cases g : desc w i
        · exact take v g
        · apply step v w false (iff_of_false Bool.false_ne_true g)
          have g : fullWord ((L++s::R)++[i]) := full_rotate v
          change Claim ((L++s::R)++[i]) w
          simpa only [List.append_assoc,List.cons_append] using lp (R++[i]) (by simpa only [List.append_assoc,List.cons_append] using g)
    exact eq.symm ▸ run L R (eq ▸ hf)
end Columns
theorem sortable_iff_avoids {n : ℕ} (ω : Word n) (hf : fullWord ω) (w : Grp n) :
    Coxeter.sortable ω w ↔ avoids (upperRank ω) (rankPerm n w⁻¹) := Columns.from_columns ω hf w
theorem fullWord_of_nodup_length {n : ℕ} {ω : Word n} (hn : ω.Nodup) (hl : ω.length=n) :
    fullWord ω := by
  have he : ω.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [List.toFinset_card_of_nodup hn,hl])
  exact ⟨hn, fun i => mem_toFinset.mp (by rw [he]; exact mem_univ i)⟩
end TypeB

namespace Reading
section
open TypeB
theorem upperRank_offset {n : ℕ} {ω : Word n} (hf : fullWord ω) (b : Rnk n)
    (hl : 0 < b.val) (hr : b.val+1 < 2*n) :
    upper ω (b.val+1) = true ↔ upperRank ω b := by
  let ids := ω.map Fin.val
  have mem (k : ℕ) (hk : k<n) : k∈ids := mem_map.mpr ⟨⟨k,hk⟩,hf.2 _,rfl⟩
  rw [upper,if_neg (by omega : ¬ (b.val+1=0 ∨ 2*n+1 ≤ b.val+1))]
  by_cases hb : b.val < n
  · rw [if_pos (by omega : b.val+1 ≤ n)]
    simp only [negUpper,decide_eq_true_eq,upperRank,edgeNumber,
      show min b.val (2*n-2-b.val) = b.val from min_eq_left (by omega),
      show min (b.val-1) (2*n-2-(b.val-1)) = b.val-1 from min_eq_left (by omega)]
    simp [show 1 < b.val+1 by omega]
  · rw [if_neg (by omega : ¬ b.val+1 ≤ n)]
    let k := 2*n-1-b.val
    have hk : k<n := by dsimp [k]; omega
    have hk0 : 0<k := by dsimp [k]; omega
    have hne : ids.idxOf k ≠ ids.idxOf (k-1) := fun h => (show k≠k-1 by omega) ((List.idxOf_inj (mem _ hk)).mp h)
    have h₁ : 2*n+1-(b.val+1) = k+1 := by dsimp [k]; omega
    have h₂ : edgeNumber n b.val = k-1 := by unfold edgeNumber k; omega
    have h₃ : edgeNumber n (b.val-1) = k := by unfold edgeNumber k; omega
    rw [h₁,upperRank,h₂,h₃]
    simp only [negUpper,Bool.not_eq_true',decide_eq_false_iff_not,
      show 1 < k+1 by omega,true_and,add_sub_cancel,Nat.add_sub_add_right]
    change ¬ids.idxOf k < ids.idxOf (k-1) ↔ ids.idxOf (k-1) < ids.idxOf k
    omega
theorem registered_sortable_iff_sweep {n : ℕ} (ω : Word n) (hf : fullWord ω) (w : Grp n) :
    Coxeter.sortable ω w ↔ Avoids (2*n+1) (upper ω) (sweepTime (signedRepresentation n w)) := by
  rw [sortable_iff_avoids ω hf w]
  let p := rankPerm n w⁻¹
  have coord (a b : Rnk n) :
      sweepTime (signedRepresentation n w) (a.val+1) < sweepTime (signedRepresentation n w) (b.val+1) ↔
      p a < p b := by rw [sweepTime_rankPerm,sweepTime_rankPerm]; exact Nat.succ_lt_succ_iff
  constructor
  · intro ha a b c ha₀ hab hbc hcN
    let A : Rnk n := ⟨a-1,by omega⟩
    let B : Rnk n := ⟨b-1,by omega⟩
    let C : Rnk n := ⟨c-1,by omega⟩
    have ea : A.val+1=a := by dsimp [A]; omega
    have eb : B.val+1=b := by dsimp [B]; omega
    have ec : C.val+1=c := by dsimp [C]; omega
    have H := ha A B C (by change a-1<b-1; omega) (by change b-1<c-1; omega)
    have color := upperRank_offset hf B (by dsimp [B]; omega) (by dsimp [B]; omega)
    rw [←ea,←eb,←ec,coord,coord,coord]
    intro h
    exact ⟨fun ht => (H h).1 (color.mp ht),fun hf => (H h).2 (fun hu => Bool.noConfusion (hf.symm.trans (color.mpr hu)))⟩
  · intro ha a b c hab hbc
    have H := ha (a.val+1) (b.val+1) (c.val+1) (by omega) (succ_lt_succ hab)
      (succ_lt_succ hbc) (by have := c.isLt; omega)
    rw [coord,coord,coord] at H
    have color := upperRank_offset hf b (by have := Fin.lt_def.mp hab; omega)
      (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)
    intro h
    exact ⟨fun hu => (H h).1 (color.mpr hu),fun hn => (H h).2 (Bool.eq_false_iff.mpr (fun ht => hn (color.mp ht)))⟩
noncomputable def sortableTriEquiv {n : ℕ} (ω : Word n) (hn : ω.Nodup) (hl : ω.length=n) :
    {w : Grp n // Coxeter.sortable ω w} ≃ SignedTri ω :=
  ((coxeterSignedEquiv n).toEquiv.subtypeEquiv (fun w =>
    registered_sortable_iff_sweep ω (fullWord_of_nodup_length hn hl) w)).trans (avoidingTriEquiv ω)
end

open Polygon TypeB
theorem path_forced {M u} {T U : Triangulation M u} (h : UpPath T U)
    {a b : ℕ} (hab : a < b) (hf : Forced T b a) : Forced U b a := by
  induction h with
  | refl => exact hf
  | tail _ f ih => exact upFlip_forced f hab ih
end Reading
namespace Local.FanClock
open Polygon Reading
noncomputable def clock {M u} (T : Triangulation M u) : Clock M :=
  ⟨canonicalTime T,fun _ lo hi=> (canonicalTime_bounds T ⟨lo,hi⟩).1,fun _ _ i j x y=>canonicalTime_inj T ⟨i,j⟩ ⟨x,y⟩⟩

theorem clock_sweeps {M u} (T : Triangulation M u) : (clock T).tri u=T := (canonicalTime_sweeps T).symm

theorem clock_mono {M u} {T U : Triangulation M u} (path : UpPath T U) :
    ClockLE (clock T) (clock U) := by
  intro x y hx hy xy pre
  have f := (canonicalTime_lt_iff T hy hx).mp pre
  exact canonicalTime_lt U hy (Or.inl (path_forced path xy (f.resolve_right (fun z => (not_lt_of_gt xy) z.1))))

end Local.FanClock
namespace Reading.ClockOrder
open A344228.Polygon
private def disagreements {M} (v w : Clock M) :=
  ((Finset.range M) ×ˢ (Finset.range M)).filter (fun z : ℕ×ℕ =>
    0<z.1 ∧ 0<z.2 ∧ v.time z.1<v.time z.2 ∧ w.time z.2<w.time z.1)

private theorem mem {M a b} {v w : Clock M} : (a,b) ∈ disagreements v w ↔
    Inside M a ∧ Inside M b ∧ v.time a<v.time b ∧ w.time b<w.time a := by
  simp [disagreements,Inside]; tauto
private theorem dense {M} (v : Clock M) (bound : ∀ x,Inside M x → v.time x<M)
    {t} (ht : Inside M t) : ∃ x,Inside M x ∧ v.time x=t := by
  let X := {x : ℕ // Inside M x}
  letI : Finite X := Finite.of_injective (fun x : X => (⟨x.val,x.property.2⟩ : Fin M))
    (fun x y eq=>Subtype.ext (congrArg Fin.val eq))
  let f (x : X) : X := ⟨v.time x,v.positive x x.property.1 x.property.2,bound _ x.property⟩
  have h : Injective f := fun x y eq=>Subtype.ext
    (v.inj _ _ x.property.1 x.property.2 y.property.1 y.property.2 (congrArg Subtype.val eq))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h (⟨t,ht⟩ : X)
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

private theorem seek {M} (v w : Clock M) (bound : ∀ x,Inside M x → v.time x<M)
    (a b : ℕ) (ha : Inside M a) (hb : Inside M b) (ab : v.time a<v.time b)
    (ba : w.time b<w.time a) :
    ∃ i j,Inside M i ∧ Inside M j ∧ v.time i+1=v.time j ∧ w.time j<w.time i := by
  by_cases next : v.time a+1=v.time b
  · exact ⟨a,b,ha,hb,next,ba⟩
  obtain ⟨c,hc,tc⟩ := dense v bound (t:=v.time a+1) ⟨by omega,by have := bound b hb;omega⟩
  by_cases sign : w.time c<w.time a
  · exact ⟨a,c,ha,hc,tc.symm,sign⟩
  exact seek v w bound c b hc hb (by omega) (by omega)
termination_by v.time b-v.time a
decreasing_by omega

theorem reach {M} (u : Coloring) (v w : Clock M)
    (bound : ∀ x,Inside M x → v.time x<M) (le : ClockLE v w) :
    UpPath (v.tri u) (w.tri u) := by
  by_cases non : (disagreements v w).Nonempty
  · obtain ⟨⟨a,b⟩,h⟩ := non
    obtain ⟨ha,hb,t,s⟩ := mem.mp h
    obtain ⟨i,j,hi,hj,ij,ji⟩ := seek v w bound a b ha hb t s
    let z := v.swap (v.time i) (v.positive i hi.1 hi.2)
    have e : Exchange v z i j := exchange_swap v hi hj ij
    have inc : i<j := by
      rcases lt_trichotomy i j with h|rfl|h
      · exact h
      · omega
      · have := le j i hj hi h (by omega); omega
    have zb (x) (hx : Inside M x) : z.time x<M := by
      have := bound x hx; have := bound j hj
      dsimp [z,Clock.swap,swapTick]; split_ifs <;> omega
    have zw : ClockLE z w := by
      intro x y hx hy xy inv
      by_cases prior : v.time y<v.time x
      · exact le _ _ hx hy xy prior
      obtain ⟨rfl,rfl⟩ := e.gained _ _ hy hx inv prior
      exact ji
    have sub : disagreements z w ⊂ disagreements v w := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
      · intro p hp
        rcases p with ⟨x,y⟩
        obtain ⟨hx,hy,zxy,wyx⟩ := mem.mp hp
        apply mem.mpr ⟨hx,hy,?_,wyx⟩
        by_contra old
        obtain ⟨rfl,rfl⟩ := e.gained _ _ hx hy zxy old
        omega
      · exact ⟨(i,j),mem.mpr ⟨hi,hj,by omega,ji⟩,fun h=>by have := (mem.mp h).2.2.1; have := e.afterSwap; omega⟩
    have rest := reach u z w zb zw
    rcases adjacent_swap_up (u:=u) inc e with eq|step
    · rwa [eq]
    · exact rest.head step
  · suffices eq : v.tri u = w.tri u by rw [eq]
    apply Triangulation.eq_of_subset
    rintro ⟨a,b⟩ edge
    have ok := (v.tri u).valid _ edge
    have ab : a<b := ok.1
    have bm : b≤M := ok.2
    have ord := (sweepEdges_iff_precedence (u:=u) v.positive v.inj ok.1 ok.2).mp edge
    apply (sweepEdges_iff_precedence w.positive w.inj ok.1 ok.2).mpr
    intro i j hi hj
    have ii : Inside M i := by unfold starts at hi; unfold Inside; omega
    have jj : Inside M j := by unfold stops at hj; unfold Inside; omega
    have lt := ord i j hi hj
    by_contra! bad
    have ne : w.time i≠w.time j := fun h=>lt.ne (congrArg v.time (w.inj _ _ ii.1 ii.2 jj.1 jj.2 h))
    exact non ⟨(i,j),mem.mpr ⟨ii,jj,lt,by omega⟩⟩
termination_by (disagreements v w).card
decreasing_by exact Finset.card_lt_card sub
end Reading.ClockOrder
namespace Reading
open Polygon
structure Change {M u} (S T : Triangulation M u) (old new_ : Chord) : Prop where
  old_s : old ∈ S.edges
  old_t : old ∉ T.edges
  new_s : new_ ∉ S.edges
  new_t : new_ ∈ T.edges
  rest : ∀ e, e≠old → e≠new_ → (e ∈ S.edges ↔ e ∈ T.edges)
def Labels {M} (u : Coloring) (q : Quad M) (old new_ : Chord) :=
  (old=(q.a,q.r u) ∧ new_=(q.i,q.s u)) ∨ (old=(q.i,q.s u) ∧ new_=(q.a,q.r u))
theorem flip_changes {M u} {q : Quad M} {S T : Triangulation M u} (f : Flip q S T) :
    ∃ o g, Change S T o g ∧ Labels u q o g := by
  have no (V : Triangulation M u) (he : (q.a,q.r u) ∈ V.edges) (hf : (q.i,q.s u) ∈ V.edges) :=
    V.compatible _ he _ hf (q.cross u)
  rcases f.exchange with ⟨h,g⟩|⟨h,g⟩
  · exact ⟨_,_,⟨h,fun v => no _ v g,no _ h,g,f.outside⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,⟨h,no _ g,fun v => no _ v h,g,fun e b a => f.outside e a b⟩,Or.inr ⟨rfl,rfl⟩⟩
section
variable {M u} {S T : Triangulation M u}
theorem changed_only {a b} (f : Change S T a b) {e}
    (old : e∈S.edges) (gone : e∉T.edges) : e=a := by
  by_contra ne
  exact gone ((f.rest e ne (fun h => f.new_s (h ▸ old))).mp old)
theorem gained_only {a b} (f : Change S T a b) {e}
    (absent : e∉S.edges) (now : e∈T.edges) : e=b := by
  by_contra ne
  exact absent ((f.rest e (fun h => f.old_t (h ▸ now)) ne).mpr now)
theorem change_iff_diff {o g : Chord} :
    Change S T o g ↔ (∀ e, (e∈S.edges ∧ e∉T.edges) ↔ e=o) ∧
      (∀ e, (e∈T.edges ∧ e∉S.edges) ↔ e=g) := by
  constructor
  · intro c
    exact ⟨fun _=>⟨fun z=>changed_only c z.1 z.2, fun e=>e ▸ ⟨c.old_s,c.old_t⟩⟩,
      fun _=>⟨fun z=>gained_only c z.2 z.1,fun e=>e ▸ ⟨c.new_t,c.new_s⟩⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨h,j⟩:=(a _).mpr rfl
    obtain ⟨k,l⟩:=(b _).mpr rfl
    exact ⟨h,j,l,k,fun e x y=>by grind only⟩
end
end Reading
namespace Polygon
section
open A344228.Local A344228.Reading
theorem chain_spokes (M lo n : ℕ) (sep : 2≤lo) (C : Finset Chord)
    (mem : ∀ a b,(a,b)∈C ↔ b=a+1 ∧ a<M ∨ a=0 ∧ lo≤b ∧ b<lo+n) : C.card=M+n := by
  let A := (Finset.range M).image (fun i : ℕ=>(i,i+1))
  let B := (Finset.range n).image (fun i : ℕ=>(0,i+lo))
  have eq : C=A ∪ B := by
    ext ⟨a,b⟩
    simp only [mem,A,B,mem_union,mem_image,mem_range,Prod.mk.injEq]
    constructor
    · rintro (⟨adj,am⟩|⟨az,al,an⟩)
      · exact Or.inl ⟨a,by omega,rfl,adj.symm⟩
      · exact Or.inr ⟨b-lo,by omega,by omega,by omega⟩
    · rintro (⟨i,hi,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩) <;> omega
  have dj : Disjoint A B := by
    rw [disjoint_left];rintro ⟨a,b⟩
    simp [A,B];omega
  rw [eq,Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ (fun _ _ e=>congrArg Prod.fst e),
    Finset.card_image_of_injective _ (fun _ _ e=>by have h:=congrArg Prod.snd e; simp at h;exact h)]
  simp
private theorem bottom_card (m : ℕ) (v : Clock (m+1)) (hv : v.time=id) :
    (code (v.tri lowerSide)).card=2*m+1 := by
  have fan (a b : ℕ) : (a,b)∈(v.tri lowerSide).edges ↔ a<b ∧ b≤ m+1 ∧ (a=0 ∨ b=a+1) := by
    change (a<b ∧ b≤ m+1) ∧ (∃ t, pathEdge (active (m+1) lowerSide v.time t) a b) ↔ _
    simp only [hv,pathEdge,active,Bool.false_eq_true,false_iff,not_le,id_eq]
    constructor
    · rintro ⟨⟨ab,bm⟩,t,ha,hb,no⟩
      have h:= no (a+1) (by omega)
      omega
    · rintro ⟨ab,bm,h | h⟩
      · exact ⟨⟨ab,bm⟩,b-1,by omega,by omega,fun _ _ _=>by omega⟩
      · exact ⟨⟨ab,bm⟩,0,by omega,by omega,fun _ _ _=>by omega⟩
  convert chain_spokes (m+1) 2 m (by decide) (code (v.tri lowerSide)) _ using 1
  · omega
  · intro a b
    rw [mem_code,fan];omega
theorem cyclic_edge_card (m : ℕ) (T : Half (m+1)) : (code T).card=2*m+1 := by
  let v : Clock (m+1) := ⟨id,fun _ h _=>h,fun _ _ _ _ _ _ e=>e⟩
  have h:=ClockOrder.reach lowerSide v (FanClock.clock T) (fun x h=>h.2)
    (fun a b _ _ ab ba=>False.elim (ab.asymm ba))
  rw [FanClock.clock_sweeps] at h
  induction h with
  | refl => exact bottom_card m _ rfl
  | tail _ f ih =>
    obtain ⟨q,f,_⟩:=f
    obtain ⟨a,b,h,_⟩:=flip_changes f
    obtain ⟨x,y⟩:=change_iff_diff.mp h
    have eq {S U : Half (m+1)} {e : Chord}
        (h : ∀ k,(k∈S.edges ∧ k∉U.edges) ↔ k=e) : code S \ code U={e} := by
      ext k; simpa only [mem_sdiff,mem_code,mem_singleton] using h k
    exact (Finset.card_sdiff_eq_card_sdiff_iff.mp (by rw [eq y,eq x];simp)).trans ih
open Local in
theorem unique_diameter {h : ℕ} (hh : 0 < h) (T : Triangulation (2*h-1) lowerSide)
    (hs : HalfTurnInvariant T) : ∃! x, x < h ∧ (x,x+h) ∈ T.edges := by
  have size (m : ℕ) (U : Half (m+1)) : (∑ _ ∈ code U, (1 : ZMod 2)) = 1 := by
    simp [cyclic_edge_card, show (2:ZMod 2)=0 by decide]
  have posSize (M : ℕ) (pos : 0<M) (U : Half M) : (∑ _ ∈ code U, (1 : ZMod 2)) = 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact size m U
  have oddSum := posSize (2*h-1) (by omega) T
  have ex : ∃ x, x<h ∧ (x,x+h)∈T.edges := by
    by_contra! none
    have zero : (∑ _ ∈ code T, (1 : ZMod 2)) = 0 := by
      apply Finset.sum_involution (g:=fun e _ => turnChord h e)
      · intro _ _; decide
      · intro e he _
        rcases e with ⟨a,b⟩
        have edge := (mem_code _ _).mp he
        have v := T.valid _ edge
        intro fixed
        have ⟨ah,eq⟩ := fixed_turn_diameter hh v.1 (by have := v.2; change b≤2*h-1 at this; omega) fixed
        exact none a ah (eq ▸ edge)
      · intro e he; exact (mem_code _ _).mpr (hs _ ((mem_code _ _).mp he))
      · intro e he; exact turn_double hh (T.valid _ ((mem_code _ _).mp he))
    exact one_ne_zero (oddSum.symm.trans zero)
  obtain ⟨x,hx,hxe⟩ := ex
  refine ⟨x,⟨hx,hxe⟩,?_⟩
  rintro y ⟨hy,hye⟩
  by_contra ne
  apply T.compatible _ hxe _ hye
  change Alternates x (x+h) y (y+h)
  unfold Alternates
  omega
end

section
open Reading
structure CellTri (M : ℕ) (u : Coloring) (V : ℕ → Prop) where
  edges : Set Chord
  valid : ∀ e ∈ edges, Valid M e ∧ V e.1 ∧ V e.2
  compatible : ∀ e ∈ edges, ∀ f ∈ edges, ¬Crosses M u e f
  maximal : ∀ e, Valid M e → V e.1 → V e.2 → (∀ f ∈ edges, ¬Crosses M u e f) → e ∈ edges
theorem CellTri.ext {M u V} {A B : CellTri M u V} (h : A.edges = B.edges) : A = B := by
  cases A; cases B; congr
theorem CellTri.eq_of_subset {M u V} {A B : CellTri M u V} (h : A.edges ⊆ B.edges) : A=B := by
  apply CellTri.ext
  refine Set.Subset.antisymm h (fun e he => ?_)
  obtain ⟨v,a,b⟩ := B.valid _ he
  exact A.maximal e v a b (fun f hf => B.compatible _ he _ (h hf))
def bank (M : ℕ) (u : Coloring) (d : Chord) (inner : Bool) (k : ℕ) : Prop :=
  let p := position M u d.1
  let q := position M u d.2
  let t := position M u k
  if inner then min p q ≤ t ∧ t ≤ max p q else t ≤ min p q ∨ max p q ≤ t
def onBank {M u d} (b : Bool) (e : Chord) := bank M u d b e.1 ∧ bank M u d b e.2
theorem bank_compatible {M u d e f} (he : @onBank M u d true e)
    (hf : @onBank M u d false f) : ¬Crosses M u e f := by
  grind [onBank, bank, Crosses, Alternates]
theorem bank_split {M u d e} (h : ¬Crosses M u d e) :
    @onBank M u d true e ∨ @onBank M u d false e := by
  unfold onBank bank
  simp only [if_true,if_false,reduceCtorEq]
  unfold Crosses Alternates at h
  omega
theorem cut_on_bank {M u} (d : Chord) (b : Bool) : @onBank M u d b d := by
  cases b <;> simp [onBank,bank]; omega
theorem cut_safe {M u} {d e : Chord} (b : Bool) (he : @onBank M u d b e) :
    ¬Crosses M u d e := by
  cases b
  · exact bank_compatible (cut_on_bank d true) he
  · exact fun h => bank_compatible he (cut_on_bank d false) (alternates_comm h)
private theorem common_bank_vertex {M u d k} (hd : Valid M d) (hm : k ≤ M) (hi : bank M u d true k)
    (ho : bank M u d false k) : k=d.1 ∨ k=d.2 := by
  unfold bank at hi ho
  simp only [if_true,if_false,reduceCtorEq] at hi ho
  have hd' : d.1 ≤ M := hd.1.le.trans hd.2
  have eq : position M u k = position M u d.1 ∨ position M u k = position M u d.2 := by omega
  have pos {y} (hy:y≤M) (p:position M u k=position M u y) : k=y := by
    unfold position at p; split_ifs at p <;> omega
  exact eq.imp (pos hd') (pos hd.2)
theorem bank_both_eq {M u} {d e : Chord} (hd : Valid M d) (he : Valid M e)
    (h₁ : @onBank M u d true e) (h₂ : @onBank M u d false e) : e = d := by
  have hA := common_bank_vertex hd (he.1.le.trans he.2) h₁.1 h₂.1
  have hB := common_bank_vertex hd he.2 h₁.2 h₂.2
  unfold Valid at *
  exact Prod.ext (by omega) (by omega)
def restrictCell {M u} (d : Chord) (b : Bool) (T : Triangulation M u) (hd : d ∈ T.edges) :
    CellTri M u (bank M u d b) where
  edges := {e | e ∈ T.edges ∧ @onBank M u d b e}
  valid e he := ⟨T.valid e he.1,he.2⟩
  compatible _ he _ hf := T.compatible _ he.1 _ hf.1
  maximal e hval h₁ h₂ safe := by
    refine ⟨T.maximal _ hval (fun f hf => ?_),h₁,h₂⟩
    have hsep := bank_split (T.compatible d hd f hf)
    cases b
    · exact hsep.elim (fun h => fun e' => bank_compatible h ⟨h₁,h₂⟩ (alternates_comm e'))
        (fun h => safe _ ⟨hf,h⟩)
    · exact hsep.elim (fun h => safe _ ⟨hf,h⟩) (fun h => bank_compatible ⟨h₁,h₂⟩ h)
theorem common_chord_directed {M u} {T V U : Triangulation M u}
    (p : UpPath T V) (q : UpPath V U)
    {d : Chord} (ht : d ∈ T.edges) (hu : d ∈ U.edges) : d ∈ V.edges := by
  have h := chord_convex u (Local.FanClock.clock_mono p) (Local.FanClock.clock_mono q)
  simp only [Local.FanClock.clock_sweeps] at h
  exact h ⟨ht,hu⟩
theorem upFlip_iff_edgeStep {M u} (T U : Triangulation M u) :
    UpFlip T U ↔ ∃ q : Quad M, EdgeStep u q T.edges U.edges :=
  ⟨fun ⟨q,f,arr⟩=>⟨q,flipStep f arr⟩,fun ⟨q,s⟩=>⟨q,flipOfStep s,s.2.1⟩⟩
def CellUp {M u V} (A B : CellTri M u V) : Prop := ∃ q : Quad M, EdgeStep u q A.edges B.edges
abbrev CellPath {M u V} := ReflTransGen (@CellUp M u V)
theorem on_some_bank {M u d e} {T : Triangulation M u}
    (hd : d ∈ T.edges) (he : e ∈ T.edges) (b : Bool) : @onBank M u d b e ∨ @onBank M u d (!b) e := by
  have H := bank_split (T.compatible _ hd _ he)
  cases b with
  | false => exact H.symm
  | true => exact H
theorem opp_sides {M u d e f} (b : Bool) (he : @onBank M u d b e)
    (hf : @onBank M u d (!b) f) : ¬Crosses M u e f := by
  cases b with
  | true => exact bank_compatible he hf
  | false => exact fun h => bank_compatible hf he (alternates_comm h)
end

structure CellCoordinates (M : ℕ) (V : ℕ → Prop) (m : ℕ) where
  label : ℕ → ℕ
  index : ℕ → ℕ
  valid : ∀ i, i ≤ m → label i ≤ M ∧ V (label i)
  bound : ∀ x, x ≤ M → V x → index x ≤ m
  leftInv : ∀ i, i ≤ m → index (label i)=i
  rightInv : ∀ x, x ≤ M → V x → label (index x)=x
  monotone : ∀ i j, i < j → j ≤ m → label i < label j
namespace CellCoordinates
noncomputable def vertices (M : ℕ) (V : ℕ → Prop) : Finset ℕ := by
  classical exact (Finset.range (M+1)).filter V
@[simp] theorem mem_vertices {M V x} : x∈vertices M V ↔ x ≤ M ∧ V x := by
  classical simp [vertices]
noncomputable def ofVertices {M V m} (hc : (vertices M V).card=m+1) : CellCoordinates M V m := by
  let E := (vertices M V).orderIsoOfFin hc
  let l (i : ℕ) := if hi : i ≤ m then (E ⟨i,by omega⟩).val else 0
  let k (x : ℕ) := if hx : x∈vertices M V then (E.symm ⟨x,hx⟩).val else 0
  refine ⟨l,k,?_,?_,?_,?_,?_⟩
  · intro i hi
    simp only [l,dif_pos hi]
    exact mem_vertices.mp (E ⟨i,by omega⟩).property
  · intro x xm xv
    have mem := mem_vertices.mpr ⟨xm,xv⟩
    simp only [k,dif_pos mem]
    exact Nat.le_of_lt_succ (E.symm ⟨x,mem⟩).isLt
  · intro i hi
    simp only [l,dif_pos hi,k,dif_pos (E ⟨i,by omega⟩).property,Subtype.coe_eta,E.symm_apply_apply]
  · intro x xm xv
    have mem := mem_vertices.mpr ⟨xm,xv⟩
    have hb := Nat.le_of_lt_succ (E.symm ⟨x,mem⟩).isLt
    simp only [k,dif_pos mem,l,dif_pos hb,Fin.eta,E.apply_symm_apply]
  · intro i j ij jm
    simp only [l,dif_pos jm,dif_pos (ij.le.trans jm)]
    exact E.strictMono (show (⟨i,by omega⟩ : Fin (m+1)) < ⟨j,by omega⟩ from ij)
theorem label_lt_iff {M V m} (C : CellCoordinates M V m) {i j} (im : i ≤ m) (jm : j ≤ m) :
    C.label i < C.label j ↔ i < j := by
  refine ⟨fun h => ?_,fun lt => C.monotone i j lt jm⟩
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact lt
  · omega
  · have := C.monotone j i lt im; omega
theorem index_lt {M V m} (C : CellCoordinates M V m) {x y} (xy : x < y) (ym : y ≤ M) (vx : V x) (vy : V y) :
    C.index x < C.index y := by
  apply (C.label_lt_iff (C.bound x (xy.le.trans ym) vx) (C.bound y ym vy)).mp
  rwa [C.rightInv _ (xy.le.trans ym) vx,C.rightInv _ ym vy]
def mapPair (f : ℕ→ℕ) (d : Chord) : Chord := (f d.1,f d.2)
section
variable {M V m} (C : CellCoordinates M V m)
include C
theorem valid_label {d} (vd : Valid m d) :
    Valid M (mapPair C.label d) ∧ V (C.label d.1) ∧ V (C.label d.2) :=
  ⟨⟨C.monotone _ _ vd.1 vd.2,(C.valid _ vd.2).1⟩,
    (C.valid _ (vd.1.le.trans vd.2)).2,(C.valid _ vd.2).2⟩
theorem valid_index {e} (ve : Valid M e) (v₁ : V e.1) (v₂ : V e.2) :
    Valid m (mapPair C.index e) :=
  ⟨C.index_lt ve.1 ve.2 v₁ v₂,C.bound _ ve.2 v₂⟩
theorem unmap {d} (vd : Valid m d) :
    mapPair C.index (mapPair C.label d) = d :=
  Prod.ext (C.leftInv _ (vd.1.le.trans vd.2)) (C.leftInv _ vd.2)
theorem remap {e} (ve : Valid M e) (v₁ : V e.1) (v₂ : V e.2) :
    mapPair C.label (mapPair C.index e)=e :=
  Prod.ext (C.rightInv _ (ve.1.le.trans ve.2) v₁) (C.rightInv _ ve.2 v₂)
private theorem pos_lt (u : Coloring) {i j} (im : i ≤ m) (jm : j ≤ m) :
    position M u (C.label i) < position M u (C.label j) ↔
      position m (u ∘ C.label) i < position m (u ∘ C.label) j := by
  have li := (C.valid _ im).1
  have lj := (C.valid _ jm).1
  have ij := C.label_lt_iff im jm
  have ji := C.label_lt_iff jm im
  dsimp [position,Function.comp_def]
  split_ifs  <;> omega
theorem map_cross_iff (u : Coloring) {d e}
    (vd : Valid m d) (ve : Valid m e) :
    Crosses M u (mapPair C.label d) (mapPair C.label e) ↔ Crosses m (u ∘ C.label) d e := by
  have d₁ := vd.1.le.trans vd.2
  have e₁ := ve.1.le.trans ve.2
  simp only [Crosses,mapPair,Alternates,C.pos_lt u d₁ ve.2,C.pos_lt u ve.2 d₁,
    C.pos_lt u d₁ e₁,C.pos_lt u e₁ d₁,C.pos_lt u vd.2 e₁,C.pos_lt u e₁ vd.2,
    C.pos_lt u vd.2 ve.2,C.pos_lt u ve.2 vd.2]
def restrict {u} (A : CellTri M u V) :
    Triangulation m (u ∘ C.label) where
  edges := {e | Valid m e ∧ mapPair C.label e ∈ A.edges}
  valid _ h := h.1
  compatible _ hd _ he := fun cr => A.compatible _ hd.2 _ he.2 ((C.map_cross_iff u hd.1 he.1).mpr cr)
  maximal e v safe := by
    refine ⟨v,A.maximal _ (C.valid_label v).1 (C.valid_label v).2.1 (C.valid_label v).2.2 ?_⟩
    intro f hf cr
    obtain ⟨vf,v₁,v₂⟩ := A.valid f hf
    have w := C.valid_index vf v₁ v₂
    apply safe _ ⟨w, by rwa [C.remap vf v₁ v₂]⟩
    exact (C.map_cross_iff u v w).mp (by rwa [C.remap vf v₁ v₂])
def extend {u} (T : Triangulation m (u ∘ C.label)) :
    CellTri M u V where
  edges := mapPair C.label '' T.edges
  valid := by rintro _ ⟨e,h,rfl⟩; exact C.valid_label (T.valid e h)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact (C.map_cross_iff u (T.valid e he) (T.valid f hf)).not.mpr (T.compatible _ he _ hf)
  maximal e v v₁ v₂ safe := by
    have w := C.valid_index v v₁ v₂
    refine ⟨_,T.maximal _ w ?_,C.remap v v₁ v₂⟩
    intro f hf cr
    have disj := safe _ ⟨f,hf,rfl⟩
    apply disj
    rw [← C.remap v v₁ v₂]
    exact (C.map_cross_iff u w (T.valid f hf)).mpr cr
def equiv (u : Coloring) :
    CellTri M u V ≃ Triangulation m (u ∘ C.label) where
  toFun := C.restrict
  invFun := C.extend
  left_inv A := by
    apply CellTri.eq_of_subset
    rintro _ ⟨d,⟨_,h⟩,rfl⟩
    exact h
  right_inv T := by
    symm
    apply Triangulation.eq_of_subset
    exact fun e he => ⟨T.valid _ he,e,he,rfl⟩
def mapQuad (q : Quad m) : Quad M where
  a := C.label q.a
  i := C.label q.i
  j := C.label q.j
  c := C.label q.c
  ai := C.monotone _ _ q.ai ((q.ij.le.trans q.jc.le).trans q.bound)
  ij := C.monotone _ _ q.ij (q.jc.le.trans q.bound)
  jc := C.monotone _ _ q.jc q.bound
  bound := (C.valid _ q.bound).1
end
private theorem changed_valid {m u} (q : Quad m) :
    Valid m (departing q u) ∧ Valid m (arriving q u) := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  dsimp [departing,arriving,Quad.r,Quad.s]
  split_ifs <;> dsimp [Valid] <;> omega
private theorem changed_map {M V m} (C : CellCoordinates M V m) (q : Quad m) (u : Coloring) :
    mapPair C.label (departing q (u ∘ C.label))=departing (C.mapQuad q) u ∧
      mapPair C.label (arriving q (u ∘ C.label))=arriving (C.mapQuad q) u := by
  grind [departing, arriving, mapQuad, Quad.r, Quad.s, mapPair]
private theorem map_inj {M V m} (C : CellCoordinates M V m) {e d} (ve : Valid m e) (vd : Valid m d)
    (same : mapPair C.label e=mapPair C.label d) : e=d := by
  have r := congrArg (mapPair C.index) same
  rwa [C.unmap ve,C.unmap vd] at r
theorem edgeStep_iff {M V m u} (C : CellCoordinates M V m) (q : Quad m) (A B : CellTri M u V) :
    EdgeStep u (C.mapQuad q) A.edges B.edges ↔
      EdgeStep (u ∘ C.label) q (C.restrict A).edges (C.restrict B).edges := by
  obtain ⟨dep,arr⟩ := C.changed_map q u
  obtain ⟨vdep,varr⟩ := changed_valid (u:=u ∘ C.label) q
  unfold EdgeStep
  rw [←dep,←arr]
  constructor
  · rintro ⟨hd,ha,out⟩
    refine ⟨⟨vdep,hd⟩,⟨varr,ha⟩,?_⟩
    intro e h₁ h₂
    change (Valid m e ∧ _) ↔ Valid m e ∧ _
    apply and_congr_right
    intro v
    exact out _ (fun eq => h₁ (C.map_inj v vdep eq)) (fun eq => h₂ (C.map_inj v varr eq))
  · rintro ⟨hd,ha,out⟩
    refine ⟨hd.2,ha.2,?_⟩
    intro e h₁ h₂
    by_cases good : Valid M e ∧ V e.1 ∧ V e.2
    · obtain ⟨v,v₁,v₂⟩ := good
      have w := C.valid_index v v₁ v₂
      have eq := C.remap v v₁ v₂
      have restore {d} (h : e≠mapPair C.label d) : mapPair C.index e≠d :=
        fun he => h (eq.symm.trans (congrArg (mapPair C.label) he))
      have shared := out _ (restore h₁) (restore h₂)
      change (Valid m _ ∧ _ ∈ A.edges) ↔ Valid m _ ∧ _ ∈ B.edges at shared
      simpa only [w,true_and,eq] using shared
    · exact ⟨fun he => False.elim (good (A.valid _ he)), fun he => False.elim (good (B.valid _ he))⟩
section
variable {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V)
include C A B
private theorem recover_quad
    {q : Quad M} (move : EdgeStep u q A.edges B.edges) : ∃ t : Quad m, C.mapQuad t=q := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  have dep := (A.valid _ move.1).2
  have arr := (B.valid _ move.2.1).2
  dsimp [departing,arriving,Quad.r,Quad.s] at dep arr
  have all : V a ∧ V i ∧ V j ∧ V c := by
    split_ifs at dep arr <;> exact ⟨by tauto,by tauto,by tauto,by tauto⟩
  obtain ⟨va,vi,vj,vc⟩ := all
  have jm := jc.le.trans cm
  have im := ij.le.trans jm
  have am := ai.le.trans im
  let t : Quad m := ⟨C.index a,C.index i,C.index j,C.index c,
    C.index_lt ai im va vi,C.index_lt ij jm vi vj,C.index_lt jc cm vj vc,C.bound _ cm vc⟩
  exact ⟨t,by simp [t,mapQuad,C.rightInv _ am va,C.rightInv _ im vi,C.rightInv _ jm vj,C.rightInv _ cm vc]⟩
theorem cellUp_iff :
    CellUp A B ↔ UpFlip (C.restrict A) (C.restrict B) := by
  rw [upFlip_iff_edgeStep]
  constructor
  · rintro ⟨q,step⟩
    obtain ⟨t,eq⟩ := C.recover_quad A B step
    exact ⟨t,(C.edgeStep_iff t A B).mp (eq ▸ step)⟩
  · rintro ⟨t,step⟩
    exact ⟨C.mapQuad t,(C.edgeStep_iff t A B).mpr step⟩
theorem path_iff :
    CellPath A B ↔ UpPath (C.restrict A) (C.restrict B) := by
  constructor
  · exact ReflTransGen.lift C.restrict (fun X Y => (C.cellUp_iff X Y).mp) A B
  · intro path
    let E := C.equiv u
    have lift (S T : Triangulation m (u ∘ C.label)) (st : UpFlip S T) : CellUp (E.symm S) (E.symm T) := by
      apply (C.cellUp_iff _ _).mpr
      change UpFlip (E (E.symm S)) (E (E.symm T))
      simpa using st
    have h := ReflTransGen.lift E.symm lift (E A) (E B) path
    change CellPath (E.symm (E A)) (E.symm (E B)) at h
    simpa using h
end
end CellCoordinates

def region {ι : Type*} (M : ℕ) (u : Coloring) (D : ι→Chord) (s : ι→Bool) (x : ℕ) : Prop :=
  ∀ i, bank M u (D i) (s i) x
structure Marks (ι : Type*) (M : ℕ) (u : Coloring) where
  chord : ι→Chord
  valid : ∀ i, Valid M (chord i)
  compatible : ∀ i j, ¬ Crosses M u (chord i) (chord j)
namespace Marks
section
variable {ι M u} (D : Marks ι M u)
include D
abbrev Face := {T : Triangulation M u // ∀ i, D.chord i ∈ T.edges}
abbrev Piece (s : ι→Bool) := CellTri M u (region M u D.chord s)
private theorem sides {e} (safe : ∀ i, ¬Crosses M u (D.chord i) e) :
    ∃ s : ι→Bool, ∀ i, @onBank M u (D.chord i) (s i) e := by
  refine ⟨fun i => if @onBank M u (D.chord i) true e then true else false,?_⟩
  intro i
  dsimp only
  split
  · assumption
  · exact (bank_split (safe i)).resolve_left (by assumption)
theorem separate {e f : Chord} {s t : ι→Bool} (ne : s≠t)
    (es : ∀ i, @onBank M u (D.chord i) (s i) e) (ft : ∀ i, @onBank M u (D.chord i) (t i) f) :
    ¬Crosses M u e f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have op : t i=!(s i) := by cases a:s i <;> cases b:t i <;> simp_all
  exact opp_sides (s i) (es i) (op ▸ ft i)
def restrict (T : D.Face) (s : ι→Bool) : D.Piece s where
  edges := { e | e∈T.val.edges ∧ ∀ i, @onBank M u (D.chord i) (s i) e }
  valid e he := ⟨T.val.valid e he.1,fun i => (he.2 i).1,fun i => (he.2 i).2⟩
  compatible e he f hf := T.val.compatible e he.1 f hf.1
  maximal e v v₁ v₂ safe := by
    refine ⟨T.val.maximal _ v ?_,fun i => ⟨v₁ i,v₂ i⟩⟩
    intro f hf
    obtain ⟨t,ht⟩ := D.sides (fun i => T.val.compatible _ (T.property i) _ hf)
    by_cases eq : s=t
    · exact safe f ⟨hf,eq ▸ ht⟩
    · exact D.separate eq (fun i => ⟨v₁ i,v₂ i⟩) ht
theorem marked_in {s : ι→Bool} (X : D.Piece s) (j : ι)
    (fits : ∀ i, @onBank M u (D.chord i) (s i) (D.chord j)) : D.chord j∈X.edges := by
  apply X.maximal _ (D.valid j) (fun i => (fits i).1) (fun i => (fits i).2)
  intro e he
  obtain ⟨_,v₁,v₂⟩ := X.valid e he
  exact cut_safe (s j) ⟨v₁ j,v₂ j⟩
def join (X : ∀ s, D.Piece s) : D.Face := by
  let T : Triangulation M u := {
    edges := {e | ∃ s, e∈(X s).edges}
    valid := by rintro e ⟨s,he⟩; exact ((X s).valid _ he).1
    compatible := by
      rintro e ⟨s,he⟩ f ⟨t,hf⟩
      by_cases eq : s=t
      · subst t; exact (X s).compatible _ he _ hf
      · obtain ⟨_,es₁,es₂⟩ := (X s).valid _ he
        obtain ⟨_,ft₁,ft₂⟩ := (X t).valid _ hf
        exact D.separate eq (fun i => ⟨es₁ i,es₂ i⟩) (fun i => ⟨ft₁ i,ft₂ i⟩)
    maximal := by
      intro e v safe
      have no (i : ι) : ¬Crosses M u (D.chord i) e := by
        obtain ⟨s,hs⟩ := D.sides (fun j => D.compatible j i)
        exact fun h => safe _ ⟨s,D.marked_in _ _ hs⟩ (alternates_comm h)
      obtain ⟨s,hs⟩ := D.sides no
      exact ⟨s,(X s).maximal _ v (fun i => (hs i).1) (fun i => (hs i).2)
        (fun f hf => safe _ ⟨s,hf⟩)⟩ }
  refine ⟨T,fun i => ?_⟩
  obtain ⟨s,hs⟩ := D.sides (fun j => D.compatible j i)
  exact ⟨s,D.marked_in _ _ hs⟩
def equiv : D.Face ≃ (∀ s, D.Piece s) where
  toFun := D.restrict
  invFun := D.join
  left_inv T := by
    apply Subtype.ext
    apply Triangulation.eq_of_subset
    rintro e ⟨s,h,_⟩
    exact h
  right_inv X := by
    funext s
    symm
    apply CellTri.eq_of_subset
    intro e he
    obtain ⟨_,ha,hb⟩ := (X s).valid _ he
    exact ⟨⟨s,he⟩,fun i => ⟨ha i,hb i⟩⟩
end
def OneStep {ι : Type*} {β : ι→Type*} (r : ∀ i, β i→β i→Prop) (X Y : ∀ i, β i) :=
  ∃ i, r i (X i) (Y i) ∧ ∀ j, j≠i → X j=Y j
theorem named_step {ι M u} (D : Marks ι M u) (T U : D.Face) {q : Quad M} (raw : EdgeStep u q T.val.edges U.val.edges) :
    ∃ s, EdgeStep u q (D.restrict T s).edges (D.restrict U s).edges ∧ ∀ t,t≠s→D.restrict T t=D.restrict U t := by
  obtain ⟨dep,arr,out⟩:=raw
  obtain ⟨s,es⟩ := D.sides (fun i => T.val.compatible _ (T.property i) _ dep)
  obtain ⟨t,ft⟩ := D.sides (fun i => U.val.compatible _ (U.property i) _ arr)
  have same : s=t := by
    by_contra no
    exact D.separate no es ft (departing_crosses_arriving q u)
  subst t
  refine ⟨s,⟨⟨dep,es⟩,⟨arr,ft⟩,fun e h₁ h₂ => and_congr_left fun _ => out e h₁ h₂⟩,?_⟩
  intro t ne
  apply CellTri.ext
  ext e
  apply and_congr_left
  intro inT
  apply out
  · intro eq
    exact D.separate ne (eq ▸ inT) ft (departing_crosses_arriving q u)
  · intro eq
    exact D.separate ne (eq ▸ inT) es (alternates_comm (departing_crosses_arriving q u))
theorem flip_iff {ι M u} (D : Marks ι M u) (T U : D.Face) :
    UpFlip T.val U.val ↔ OneStep (fun _ => CellUp) (D.equiv T) (D.equiv U) := by
  constructor
  · intro f
    obtain ⟨q,raw⟩:=(upFlip_iff_edgeStep _ _).mp f
    obtain ⟨s,z,rest⟩:=D.named_step T U raw
    exact ⟨s,⟨q,z⟩,rest⟩
  · rintro ⟨s,⟨q,dep,arr,out⟩,fix⟩
    apply (upFlip_iff_edgeStep _ _).mpr
    refine ⟨q,dep.1,arr.1,?_⟩
    intro e h₁ h₂
    have mem (A : D.Face) : e∈A.val.edges ↔ ∃ t, e∈(D.equiv A t).edges := by
      constructor
      · intro he
        obtain ⟨t,ht⟩ := D.sides (fun i => A.val.compatible _ (A.property i) _ he)
        exact ⟨t,he,ht⟩
      · rintro ⟨t,ht⟩; exact ht.1
    rw [mem T,mem U]
    apply exists_congr
    intro t
    by_cases ts : t=s
    · subst t; exact out e h₁ h₂
    · rw [fix t ts]
theorem product_path {ι : Type*} [Finite ι] {β : ι→Type*} (r : ∀ i, β i→β i→Prop)
    (X Y : ∀ i, β i) :
    ReflTransGen (OneStep r) X Y ↔ ∀ i, ReflTransGen (r i) (X i) (Y i) := by
  constructor
  · intro p j
    induction p with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨i,s,h⟩:=edge
      by_cases e:j=i
      · subst j;exact ih.tail s
      · exact h j e ▸ ih
  · intro p
    let _:=ofFinite ι
    have fill (S : Finset ι) : ReflTransGen (OneStep r) X (S.piecewise Y X) := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.piecewise_empty] using (ReflTransGen.refl (r:=OneStep r) (a:=X))
      | @insert i S hi ih =>
        let f:=Function.update (S.piecewise Y X) i
        have step (v w : β i) (h : r i v w) : OneStep r (f v) (f w) :=
          ⟨i,by simpa [f] using h,fun j n=>by simp [f,update_of_ne n]⟩
        have q:=ReflTransGen.lift f step _ _ (p i)
        change ReflTransGen (OneStep r) (f (X i)) (f (Y i)) at q
        rw [show f (X i)=S.piecewise Y X by simp [f,Finset.update_piecewise_of_notMem _ _ _ hi]] at q
        rw [Finset.piecewise_insert];exact ih.trans q
    simpa using fill Finset.univ
theorem path_iff {ι M u} [Finite ι] (D : Marks ι M u) (T U : D.Face) :
    UpPath T.val U.val ↔
      ∀ s, CellPath (D.restrict T s) (D.restrict U s) := by
  constructor
  · intro path
    let A := T.val
    let B := U.val
    have take {S V : Triangulation M u} (iS : ∀ i, D.chord i∈S.edges)
        (iV : ∀ i, D.chord i∈V.edges) (p : UpPath S V) :
        ReflTransGen (OneStep (fun _ => CellUp)) (D.equiv ⟨S,iS⟩) (D.equiv ⟨V,iV⟩) := by
      induction p with
      | refl => exact .refl
      | @tail W Z tail st ih =>
        have iW := fun i => common_chord_directed tail (.single st) (iS i) (iV i)
        exact (ih iW).tail ((D.flip_iff ⟨W,iW⟩ ⟨Z,iV⟩).mp st)
    exact (product_path _ _ _).mp (take T.property U.property path)
  · intro coords
    have path := (product_path (fun _ => CellUp) (D.equiv T) (D.equiv U)).mpr coords
    let F (z : ∀ s, D.Piece s) := (D.equiv.symm z).val
    have st (z w : ∀ s, D.Piece s) (p : OneStep (fun _ => CellUp) z w) : UpFlip (F z) (F w) := by
      apply (D.flip_iff (D.equiv.symm z) (D.equiv.symm w)).mpr
      simpa using p
    have p := ReflTransGen.lift F st _ _ path
    change UpPath (D.equiv.symm (D.equiv T)).val (D.equiv.symm (D.equiv U)).val at p
    simpa using p
end Marks
private def changeCell {M u} {V W : ℕ→Prop} (eq : V=W) (A : CellTri M u V) : CellTri M u W := eq ▸ A
private theorem changeCell_edges {M u} {V W : ℕ→Prop} (eq : V=W) (A : CellTri M u V) :
    (changeCell eq A).edges=A.edges := by cases eq; rfl
private theorem restrict_eq {M u d b} {T U : Triangulation M u} {dt : d∈T.edges} {du : d∈U.edges}
    (eq : restrictCell d b T dt=restrictCell d b U du) {e} (onSide : @onBank M u d b e) :
    e∈T.edges ↔ e∈U.edges := by
  have same := Set.ext_iff.mp (congrArg CellTri.edges eq) e
  simpa only [restrictCell,Set.mem_setOf_eq,and_iff_left onSide] using same
noncomputable def cutEquiv {M u} (d : Chord) (hd : Valid M d) :
    {T : Triangulation M u // d∈T.edges} ≃
      CellTri M u (bank M u d true) × CellTri M u (bank M u d false) := by
  let g (T : {T : Triangulation M u // d∈T.edges}) :=
    (restrictCell d true T.val T.property, restrictCell d false T.val T.property)
  refine ofBijective g ⟨?_,?_⟩
  · intro X Y eq
    apply Subtype.ext
    apply Triangulation.eq_of_subset
    intro e he
    rcases bank_split (X.val.compatible _ X.property _ he) with t|f
    · exact (restrict_eq (dt:=X.property) (du:=Y.property) (congrArg Prod.fst eq) t).mp he
    · exact (restrict_eq (dt:=X.property) (du:=Y.property) (congrArg Prod.snd eq) f).mp he
  · rintro ⟨A,B⟩
    let D : Marks Unit M u := ⟨fun _=>d,fun _=>hd,fun _ _=>by unfold Crosses Alternates;omega⟩
    let pieces (b : Bool) : CellTri M u (bank M u d b) := match b with | true=>A | false=>B
    have sides (s : Unit→Bool) : bank M u d (s ())=region M u D.chord s := by
      funext z; exact propext ⟨fun h i=>by cases i;exact h,fun h=>h ()⟩
    let F (s : Unit→Bool) : D.Piece s := changeCell (sides s) (pieces (s ()))
    let X := D.equiv.symm F
    have side (b : Bool) : restrictCell d b X.val (X.property ()) = pieces b := by
      have eq := congrArg CellTri.edges (congrFun (D.equiv.apply_symm_apply F) (fun _=>b))
      rw [show (F fun _=>b).edges=(pieces b).edges from changeCell_edges _ _] at eq
      apply CellTri.eq_of_subset
      intro e he
      exact eq ▸ (show e∈(D.equiv X (fun _=>b)).edges from ⟨he.1,fun _=>he.2⟩)
    exact ⟨⟨X.val,X.property ()⟩,Prod.ext (side true) (side false)⟩
private theorem same_cell_path {M u V W} {A B : CellTri M u V} {C E : CellTri M u W}
    (v:V=W) (a:A.edges=C.edges) (b:B.edges=E.edges) :
    CellPath A B ↔ CellPath C E := by
  subst W
  rw [CellTri.ext a,CellTri.ext b]

theorem cut_order {M u d} {T U : Triangulation M u} (ht : d∈T.edges) (hu : d∈U.edges) :
    UpPath T U ↔
    CellPath (restrictCell d true T ht) (restrictCell d true U hu) ∧
    CellPath (restrictCell d false T ht) (restrictCell d false U hu) := by
  let D : Marks Unit M u := ⟨fun _=>d,fun _=>T.valid _ ht,fun _ _=>T.compatible _ ht _ ht⟩
  let X : D.Face := ⟨T,fun _=>ht⟩
  let Y : D.Face := ⟨U,fun _=>hu⟩
  have side (s:Unit→Bool) :
      CellPath (D.restrict X s) (D.restrict Y s) ↔
      CellPath (restrictCell d (s ()) T ht) (restrictCell d (s ()) U hu) := by
    apply same_cell_path
    · funext z; exact propext ⟨fun h=>h (),fun h i=>by cases i;exact h⟩
    all_goals ext e;exact and_congr_right fun _=>⟨fun h=>h (),fun h i=>by cases i;exact h⟩
  refine (D.path_iff X Y).trans ⟨fun all=>⟨(side fun _=>true).mp (all _),(side fun _=>false).mp (all _)⟩,?_⟩
  rintro ⟨a,b⟩ s
  apply (side s).mpr
  cases e:s () <;> simpa [e] using (by first | exact a | exact b : _)
end Polygon

def centralFaces (n k : ℕ) := (2*n-k).choose n
def ordinaryFaces (n k : ℕ) := (n+1)*(2*n-k).choose (n+1)

theorem face_weight (n k : ℕ) (hk : k≤n) :
    ordinaryFaces n k + k*centralFaces n k = n * (2*n-k).choose n := by
  have h := Nat.choose_succ_right_eq (2*n-k) n
  rw [show 2*n-k-n=n-k by omega] at h
  unfold ordinaryFaces centralFaces
  nlinarith only [h,congrArg (fun z : ℕ => z*(2*n-k).choose n) (Nat.sub_add_cancel hk)]

def linearIntervalPairs {α : Type*} (r : α → α → Prop) : Set (α × α) :=
  {p | r p.1 p.2 ∧ ∀ x y, r p.1 x → r x p.2 → r p.1 y → r y p.2 → r x y ∨ r y x}
theorem sortable_interval_ncard {α : Type*} (sortable : α → Prop) (weakLE : α → α → Prop) :
    {p : α × α | sortable p.1 ∧ sortable p.2 ∧ weakLE p.1 p.2 ∧
      ∀ z₁ z₂, sortable z₁ → sortable z₂ → weakLE p.1 z₁ → weakLE z₁ p.2 →
        weakLE p.1 z₂ → weakLE z₂ p.2 → weakLE z₁ z₂ ∨ weakLE z₂ z₁}.ncard =
    (linearIntervalPairs (fun x y : Subtype sortable => weakLE x.val y.val)).ncard := by
  apply Set.ncard_congr'
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨⟨x, y⟩, hx, hy, hxy, chain⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, fun a b => chain a b a.property b.property⟩
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, chain⟩
    exact ⟨(x, y), hx, hy, hxy, fun a b ha hb => chain ⟨a, ha⟩ ⟨b, hb⟩⟩
  · rintro ⟨⟨x, y⟩, hx, hy, hxy, chain⟩
    rfl
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, chain⟩
    rfl
theorem linear_interval_equiv {α β : Type*} {r : α→α→Prop} {s : β→β→Prop}
    (E : α≃β) (pres : ∀ x y, r x y ↔ s (E x) (E y)) (X Y : α) :
    (X,Y)∈linearIntervalPairs r ↔ (E X,E Y)∈linearIntervalPairs s := by
  apply and_congr (pres X Y)
  exact E.forall_congr fun _ => E.forall_congr fun _ => by simp only [←pres]
theorem linear_interval_ncard_congr {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : α ≃ β) (he : ∀ x y, r x y ↔ s (e x) (e y)) :
    (linearIntervalPairs r).ncard = (linearIntervalPairs s).ncard := by
  apply Set.ncard_congr'
  exact (e.prodCongr e).subtypeEquiv fun p => linear_interval_equiv e he p.1 p.2

namespace Reading
open Polygon TypeB
def geometricOrder {n : ℕ} {ω : Word n} (T U : SignedTri ω) : Prop :=
  UpPath T.val U.val
noncomputable def geometricCount {n : ℕ} (ω : Word n) : ℕ :=
  (linearIntervalPairs (@geometricOrder n ω)).ncard
end Reading

namespace Polygon

def reflectLabel (M k x : ℕ) := if x≤k then k-x else M+1+k-x
theorem reflect_bound {M k x} (hk : k≤M) (hx : x≤M) : reflectLabel M k x ≤ M := by
  unfold reflectLabel; split <;> omega
theorem reflect_twice {M k x} (hk : k≤M) (hx : x≤M) :
    reflectLabel M k (reflectLabel M k x) = x := by
  unfold reflectLabel; split_ifs <;> omega
theorem sorted_alt (a b x y : ℕ) :
    Alternates (min a b) (max a b) (min x y) (max x y) ↔ Alternates a b x y := by
  exact positioned_sorted (M:=0) (u:=fun _ => false)
set_option maxHeartbeats 4000000 in
private theorem alt_reflect_one {M k a b x y : ℕ} (hk : k≤M) (ha : a≤M) (hb : b≤M)
    (hx : x≤M) (hy : y≤M) (h : Alternates a b x y) :
    Alternates (reflectLabel M k a) (reflectLabel M k b) (reflectLabel M k x) (reflectLabel M k y) := by
  unfold reflectLabel Alternates at *
  split_ifs <;> rcases h with h|h|h|h|h|h|h|h <;> omega
abbrev reflectEdge (M k : ℕ) := imageChord (reflectLabel M k)
theorem reflect_valid {M k} (hk : k≤M) {e : Chord} (hv : Valid M e) : Valid M (reflectEdge M k e) := by
  exact image_valid_of_inverse _ _ hv (fun _ => reflect_bound hk) (fun _ => reflect_twice hk)
theorem reflectEdge_twice {M k} (hk : k≤M) {e : Chord} (v : Valid M e) :
    reflectEdge M k (reflectEdge M k e) = e := by
  exact image_undo _ _ v (fun _ => reflect_twice hk)
theorem reflected_cross {M k} (hk : k≤M) {e f : Chord} (ve : Valid M e) (vf : Valid M f) :
    Crosses M lowerSide e f → Crosses M lowerSide (reflectEdge M k e) (reflectEdge M k f) := by
  intro hc
  exact (sorted_alt _ _ _ _).mpr (alt_reflect_one hk (le_trans ve.1.le ve.2) ve.2 (le_trans vf.1.le vf.2) vf.2 hc)
def reflected {M} (k : ℕ) (hk : k≤M) (T : Half M) : Half M := by
  apply T.relabel (reflectEdge M k) (reflect_valid hk) (fun v => ⟨_,reflect_valid hk v,reflectEdge_twice hk v⟩)
  intro e f ve vf
  refine ⟨fun h => ?_,reflected_cross hk ve vf⟩
  simpa only [reflectEdge_twice hk ve,reflectEdge_twice hk vf] using
    reflected_cross hk (reflect_valid hk ve) (reflect_valid hk vf) h
theorem reflected_involutive {M} (k : ℕ) (hk : k≤M) (T : Half M) :
    reflected k hk (reflected k hk T) = T := by
  apply Triangulation.eq_of_subset
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  rwa [reflectEdge_twice hk (T.valid _ hf)]
theorem halfTurn_reflect {h k x} (hh : 0<h) (hk : k<2*h) (hx : x<2*h) :
    halfTurn h (reflectLabel (2*h-1) k x) = reflectLabel (2*h-1) k (halfTurn h x) := by
  unfold halfTurn reflectLabel; split_ifs <;> omega
theorem comm_turn_reflect {h k} (hh : 0<h) (hk : k≤2*h-1) {e : Chord} (v : Valid (2*h-1) e) :
    reflectEdge (2*h-1) k (turnChord h e) = turnChord h (reflectEdge (2*h-1) k e) := by
  obtain ⟨a,b⟩ := e
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
  rw [image_ordered,image_ordered,halfTurn_reflect hh (by omega) (by omega : a<2*h),
    halfTurn_reflect hh (by omega) (by omega : b<2*h)]
theorem reflected_symmetric {h k : ℕ} (hh : 0<h) (hk : k≤2*h-1) (T : Half (2*h-1))
    (hs : HalfTurnInvariant T) : HalfTurnInvariant (reflected k hk T) := by
  rintro _ ⟨e,mem,rfl⟩
  exact ⟨_,hs _ mem,comm_turn_reflect hh hk (T.valid _ mem)⟩

abbrev Index (h j b : ℕ) := 2≤b ∧ (b≤j ∨ b=h)
def branchSide (h j k a b : ℕ) := a<b ∧ b≤h ∧
  ((a=0 ∧ b=1) ∨ (2≤a ∧ (b=a+1 ∨ (b=h ∧ j≤a))) ∨
    (Index h j b ∧ ((a=0 ∧ k≤b) ∨ (a=1 ∧ b≤k))))
def branchHalf {h j : ℕ} (jl : 2≤j) (jh : j<h) (k : ℕ) (key : Index h j k) : Half h where
  edges := {e | branchSide h j k e.1 e.2}
  valid e mem := ⟨mem.1,mem.2.1⟩
  compatible := by
    rintro ⟨a,b⟩ he ⟨c,d⟩ hf
    change branchSide h j k a b at he
    change branchSide h j k c d at hf
    rw [sorted_cross he.1 hf.1]
    unfold branchSide Index at *
    omega
  maximal := by
    rintro ⟨a,b⟩ ⟨lt,bh⟩ safe
    change a<b at lt
    change b≤h at bh
    change branchSide h j k a b
    have test (x y : ℕ) (s : branchSide h j k x y) :=
      (sorted_cross (M:=h) lt s.1).not.mp (safe (x,y) s)
    have k0 := test 0 k (by unfold branchSide Index at *; omega)
    have k1 := test 1 k (by unfold branchSide Index at *; omega)
    have arm := test j h (by unfold branchSide; omega)
    by_cases far : 2≤a
    · refine ⟨lt,bh,Or.inr (Or.inl ⟨far,?_⟩)⟩
      by_contra! bad
      by_cases aj : a+1≤j
      · by_cases ak : k≤a+1
        · have := test 0 (a+1) (by unfold branchSide Index; omega)
          omega
        · have := test 1 (a+1) (by unfold branchSide Index; omega)
          omega
      · have := test (a+1) h (by unfold branchSide; omega)
        omega
    · unfold branchSide Index at *
      omega
def leftLift {h j} (lo : 2≤j) (hi : j<h) (k : ℕ) (link : Index h j k) : Half (2*h-1) :=
  glueHalf (by omega) (branchHalf lo hi k link)
private theorem mirror_lo {h j : ℕ} (hi : j<h) : 2≤h+1-j := by omega
private theorem mirror_hi {h j : ℕ} (lo : 2≤j) (hi : j<h) : h+1-j<h := by omega
def rightLift {h j} (lo : 2≤j) (hi : j<h) (k : ℕ) (link : 2≤k ∧ (k≤h+1-j ∨ k=h)) : Half (2*h-1) :=
  reflected (h+1) (by omega) (leftLift (mirror_lo hi) (mirror_hi lo hi) k link)
section
variable {h j k} (lo : 2≤j) (hi : j<h)
include lo hi
theorem leftLift_symmetric (lk : 2≤k ∧ (k≤j ∨ k=h)) :
    HalfTurnInvariant (leftLift lo hi k lk) := glue_symmetric _ _
theorem leftLift_diameter (lk : 2≤k ∧ (k≤j ∨ k=h)) :
    (0,h) ∈ (leftLift lo hi k lk).edges := Or.inl (outerEdge (by omega) _)
theorem rightLift_symmetric (lk : 2≤k ∧ (k≤h+1-j ∨ k=h)) :
    HalfTurnInvariant (rightLift lo hi k lk) := reflected_symmetric (by omega) _ _ (leftLift_symmetric _ _ _)
end
theorem reflect_d1 {h : ℕ} (hh : 2≤h) :
    reflectEdge (2*h-1) (h+1) (1,h+1) = (0,h) := by
  simp [reflectEdge,imageChord,reflectLabel]

def Lose {M} (T U : Half M) (e : Chord) := e∈T.edges ∧ e∉U.edges
def OneOrbit {h} (T U : Half (2*h-1)) :=
  ∃ e, Lose T U e ∧ ∀ g, Lose T U g → g=e ∨ g=turnChord h e
def OrbitAdjacent {h} (T U : Half (2*h-1)) := OneOrbit T U ∧ OneOrbit U T
theorem oneOrbit_pair {h} (hh : 0<h) {T U : Half (2*h-1)} (one : OneOrbit T U)
    {e f} (hle : Lose T U e) (hlf : Lose T U f) : f=e ∨ f=turnChord h e := by
  obtain ⟨w,hw,all⟩ := one
  rcases all e hle with rfl|rfl <;> rcases all f hlf with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (turn_double hh (T.valid _ hw.1)).symm
  · exact Or.inl rfl
theorem lose_glued {h} (hh : 0<h) (T U : Half h) (f : Chord) :
    Lose (glueHalf hh T) (glueHalf hh U) f ↔
      ∃ e, Lose T U e ∧ (f=e ∨ f=oppHalf h e) := by
  constructor
  · rintro ⟨he,hn⟩
    rcases he with e|⟨x,hx,rfl⟩
    · exact ⟨_,⟨e,fun mem => hn (Or.inl mem)⟩,Or.inl rfl⟩
    · exact ⟨_,⟨hx,fun mem => hn (Or.inr ⟨_,mem,rfl⟩)⟩,Or.inr rfl⟩
  · rintro ⟨⟨a,b⟩,⟨he,hn⟩,rfl|rfl⟩
    · exact ⟨Or.inl he,fun z => hn ((mem_glue_lower hh U (T.valid _ he).2).mp z)⟩
    · refine ⟨Or.inr ⟨_,he,rfl⟩,?_⟩
      intro mem
      have z := glue_symmetric hh U _ mem
      rw [oppHalf_twice (T.valid _ he).1 (T.valid _ he).2] at z
      exact hn ((mem_glue_lower hh U (T.valid _ he).2).mp z)
theorem branch_change {h j k l a b} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l) :
    Lose (branchHalf lo hi k hk) (branchHalf lo hi l hl) (a,b) ↔
      Index h j b ∧ ((a=0 ∧ k≤b ∧ b<l) ∨ (a=1 ∧ b≤k ∧ l<b)) := by
  change (branchSide h j k a b ∧ ¬branchSide h j l a b) ↔ _
  unfold branchSide Index at *
  omega
theorem left_lose {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
    (f : Chord) :
    Lose (leftLift lo hi k hk) (leftLift lo hi l hl) f ↔
      ∃ a b, (Index h j b ∧ ((a=0 ∧ k≤b ∧ b<l) ∨ (a=1 ∧ b≤k ∧ l<b))) ∧
        (f=(a,b) ∨ f=oppHalf h (a,b)) := by
  unfold leftLift
  rw [lose_glued]
  constructor
  · rintro ⟨⟨a,b⟩,he,eq⟩
    exact ⟨a,b,(branch_change lo hi hk hl).mp he,eq⟩
  · rintro ⟨a,b,he,eq⟩
    exact ⟨(a,b),(branch_change lo hi hk hl).mpr he,eq⟩
section
variable {h j k l : ℕ} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
include lo hi hk hl
theorem spoke_loss (ne : k≠l) :
    Lose (leftLift lo hi k hk) (leftLift lo hi l hl) (if k<l then 0 else 1,k) := by
  apply (left_lose lo hi hk hl _).mpr
  refine ⟨_,k,⟨hk,?_⟩,Or.inl rfl⟩
  split <;> omega
private theorem single_loss (ne : k≠l) (near : ∀ b, Index h j b → ¬(k<b ∧ b<l) ∧ ¬(l<b ∧ b<k)) :
    OneOrbit (leftLift lo hi k hk) (leftLift lo hi l hl) := by
  let p := if k<l then 0 else 1
  refine ⟨(p,k),spoke_loss lo hi hk hl ne,?_⟩
  intro f lost
  obtain ⟨a,b,⟨hb,ab⟩,alt⟩ := (left_lose lo hi hk hl _).mp lost
  have := near b hb
  have aeq : a=p := by unfold p;split <;> omega
  have beq : b=k := by omega
  have ap : p<k := by have := hk.1;unfold p;split <;> omega
  have kh : k≤h := by rcases hk.2 with k'|k' <;> omega
  simpa only [aeq,beq,turnChord,show imageChord (halfTurn h) (p,k)=oppHalf h (p,k) from oppHalf_turn ap kh] using alt
end
section
variable {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
include lo hi hk hl
theorem left_consecutive
    (kl : k<l) :
    (∀ m, Index h j m → ¬(k < m ∧ m < l)) → OrbitAdjacent (leftLift lo hi k hk) (leftLift lo hi l hl) := by
  intro near
  exact ⟨single_loss lo hi hk hl kl.ne (fun b hb=>⟨near b hb,by omega⟩),
    single_loss lo hi hl hk kl.ne' (fun b hb=>⟨by omega,near b hb⟩)⟩
end
theorem rightLift_diameter {h j k} (lo : 2≤j) (hi : j<h) (lk : Index h (h+1-j) k) :
    (1,h+1) ∈ (rightLift lo hi k lk).edges := by
  have eq := reflectEdge_twice (k:=h+1) (by omega : h+1≤2*h-1)
    (show Valid (2*h-1) (1,h+1) from ⟨by change 1<h+1;omega,by change h+1≤2*h-1;omega⟩)
  rw [reflect_d1 (by omega)] at eq
  exact ⟨_,leftLift_diameter _ _ _,eq⟩
private theorem crossing_diameters {h} (hh : 2≤h) :
    Crosses (2*h-1) lowerSide (0,h) (1,h+1) :=
  (sorted_cross (by omega : 0<h) (by omega : 1<h+1)).mpr (by omega)
def indexAt (h j t : ℕ) := if t+2 ≤ j then t+2 else h
theorem indexAt_ok {h j} (lo : 2≤j) (hi : j<h) (t : Fin j) : Index h j (indexAt h j t) := by
  unfold Index indexAt; split <;> omega
theorem indexAt_onto {h j k} (lo : 2≤j) (hi : j<h) (hk : Index h j k) :
    ∃ t : Fin j,indexAt h j t=k := by
  rcases hk with ⟨_,small|top⟩
  · exact ⟨⟨k-2,by omega⟩,by simp only [indexAt];split <;> omega⟩
  · exact ⟨⟨j-1,by omega⟩,by simp only [indexAt];split <;> omega⟩

theorem mem_reflected_edge {M k} (hk : k≤M) (T : Half M) {e : Chord} (v : Valid M e) :
    reflectEdge M k e ∈ (reflected k hk T).edges ↔ e∈T.edges := by
  constructor
  · rintro ⟨g,hg,eq⟩
    have z := congrArg (reflectEdge M k) eq
    rw [reflectEdge_twice hk (T.valid _ hg),reflectEdge_twice hk v] at z
    rwa [←z]
  · exact fun h => ⟨_,h,rfl⟩
theorem reflected_orbit {h k} (hh : 0<h) (hk : k≤2*h-1) {T U : Half (2*h-1)}
    (one : OneOrbit T U) : OneOrbit (reflected k hk T) (reflected k hk U) := by
  obtain ⟨e,he,look⟩ := one
  refine ⟨reflectEdge _ k e,⟨⟨_,he.1,rfl⟩,fun hit => he.2 ((mem_reflected_edge hk U (T.valid _ he.1)).mp hit)⟩,?_⟩
  rintro _ ⟨⟨f,hf,rfl⟩,no⟩
  rcases look f ⟨hf,fun hit => no ⟨_,hit,rfl⟩⟩ with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (comm_turn_reflect hh hk (T.valid _ he.1))
theorem right_consecutive {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h (h+1-j) k) (hl : Index h (h+1-j) l)
    (kl : k<l) (near : ∀ m, Index h (h+1-j) m → ¬(k < m ∧ m < l)) :
    OrbitAdjacent (rightLift lo hi k hk) (rightLift lo hi l hl) := by
  obtain ⟨f,g⟩ := left_consecutive (mirror_lo hi) (mirror_hi lo hi) hk hl kl near
  exact ⟨reflected_orbit (by omega) _ f,reflected_orbit (by omega) _ g⟩
theorem cyclic_boundary {M a b} (ab : a<b) (bh : b≤M) :
    Boundary M lowerSide (a,b) ↔ b=a+1 ∨ a=0 ∧ b=M := by
  rw [rimPattern _ ab bh]
  constructor
  · rintro ⟨s,l,r,g⟩
    by_cases h : b=a+1
    · exact Or.inl h
    have col := g (a+1) (by omega) (by omega)
    have lo : ¬0<a := fun ha => col (l ha)
    have hi : ¬b<M := fun hb => col (r hb)
    omega
  · rintro (rfl|⟨rfl,rfl⟩)
    · exact ⟨false,by simp,by simp,by omega⟩
    · exact ⟨true,by simp,by simp,by simp⟩
section
variable {h j k a b} (lo : 2≤j) (hi : j<h)
include lo hi
theorem branch_mem (hk : Index h j k) :
    (a,b)∈(branchHalf lo hi k hk).edges ↔ a<b ∧ b≤h ∧
      ((a=0 ∧ b=1) ∨ (2≤a ∧ (b=a+1 ∨ (b=h ∧ j≤a))) ∨
        (Index h j b ∧ ((a=0 ∧ k≤b) ∨ (a=1 ∧ b≤k)))) := Iff.rfl
theorem left_lower (hk : Index h j k) (bh : b≤h) :
    (a,b)∈(leftLift lo hi k hk).edges ↔ (a,b)∈(branchHalf lo hi k hk).edges :=
  mem_glue_lower _ _ bh
theorem right_lower (hk : Index h (h+1-j) k)
    (az : 1≤a) (ab : a<b) (bh : b≤h) :
    (a,b)∈(rightLift lo hi k hk).edges ↔
      (h+1-b,h+1-a)∈(branchHalf (mirror_lo hi) (mirror_hi lo hi) k hk).edges := by
  have v : Valid (2*h-1) (a,b) := ⟨ab,by change b≤2*h-1; omega⟩
  have eq : reflectEdge (2*h-1) (h+1) (a,b)=(h+1-b,h+1-a) := by
    simp [reflectEdge,imageChord,reflectLabel,show a≤h+1 by omega,show b≤h+1 by omega,
      min_eq_right (Nat.sub_le_sub_left ab.le _),max_eq_left (Nat.sub_le_sub_left ab.le _)]
  have reform := mem_reflected_edge (by omega : h+1≤2*h-1)
    (leftLift (mirror_lo hi) (mirror_hi lo hi) k hk)
    (reflect_valid (by omega : h+1≤2*h-1) v)
  rw [reflectEdge_twice (by omega) v,eq] at reform
  exact reform.trans (left_lower _ _ _ (by omega))
end
private theorem top_fan_member {h j} (lo : 2≤j) (hi : j<h) {e}
    (he : e∈(leftLift lo hi h ⟨by omega,Or.inr rfl⟩).edges) :
    e=(0,h) ∨ e∈(rightLift lo hi h ⟨by omega,Or.inr rfl⟩).edges := by
  let R := rightLift lo hi h ⟨by omega,Or.inr rfl⟩
  have lower {a b} (e : (a,b)∈(branchHalf lo hi h ⟨by omega,Or.inr rfl⟩).edges) :
      (a,b)=(0,h) ∨ (a,b)∈R.edges := by
    rw [branch_mem] at e
    by_cases az : a=0
    · subst a
      rcases (show b=h ∨ b=1 by unfold Index at e; omega) with rfl|rfl
      · exact Or.inl rfl
      · apply Or.inr
        apply R.maximal _ ⟨by decide,by change 1≤2*h-1; omega⟩
        rintro ⟨c,k⟩ he
        rw [sorted_cross (by decide : 0<1) (R.valid _ he).1]
        omega
    · apply Or.inr
      rw [show R=rightLift lo hi h _ from rfl,right_lower _ _ _ (by omega) e.1 e.2.1,branch_mem]
      unfold Index at *
      omega
  rcases he with he|⟨⟨a,b⟩,he,rfl⟩
  · rcases e with ⟨a,b⟩; exact lower he
  · rcases lower he with eq|member
    · cases eq; exact Or.inl (by simp [oppHalf])
    · have v := (branchHalf lo hi h ⟨by omega,Or.inr rfl⟩).valid _ he
      have turned := rightLift_symmetric lo hi ⟨by omega,Or.inr rfl⟩ _ member
      exact Or.inr ((oppHalf_turn v.1 v.2) ▸ turned)
private theorem top_fans_adjacent {h j} (lo : 2≤j) (hi : j<h) :
    OrbitAdjacent (leftLift lo hi h ⟨by omega,Or.inr rfl⟩)
      (rightLift lo hi h ⟨by omega,Or.inr rfl⟩) := by
  let L := leftLift lo hi h ⟨by omega,Or.inr rfl⟩
  let R := rightLift lo hi h ⟨by omega,Or.inr rfl⟩
  have hd : (0,h)∈L.edges := leftLift_diameter _ _ _
  have hr : (1,h+1)∈R.edges := rightLift_diameter _ _ _
  have hit := crossing_diameters (h:=h) (by omega)
  constructor
  · refine ⟨(0,h),⟨hd,fun z=>R.compatible _ z _ hr hit⟩,?_⟩
    exact fun e ⟨mem,no⟩ => Or.inl ((top_fan_member lo hi mem).resolve_right no)
  · refine ⟨(1,h+1),⟨hr,fun z=>L.compatible _ hd _ z hit⟩,?_⟩
    rintro e ⟨⟨g,mem,rfl⟩,no⟩
    rcases top_fan_member (mirror_lo hi) (mirror_hi lo hi) mem with rfl|other
    · exact Or.inl (by simp [reflectEdge,imageChord,reflectLabel,show 0≤h+1 by omega])
    · exfalso
      apply no
      unfold rightLift at other
      simp only [show h+1-(h+1-j)=j by omega] at other
      obtain ⟨c,inL,rfl⟩ := other
      simpa only [reflectEdge_twice (by omega : h+1≤2*h-1) (L.valid _ inL)] using inL
theorem spanning_halves_iff {h} (hh : 2≤h) (T : Half h) (U : Half (2*h-1))
    (hs : HalfTurnInvariant U) :
    Spanning (glueHalf (by omega) T) U ↔
      ∀ a b, (a,b)∈T.edges → (a,b)∈U.edges → b=a+1 := by
  constructor
  · intro sp a b he hu
    have v := T.valid _ he
    have hb := v.2; change b≤h at hb
    have bd := sp _ (Or.inl he) hu
    have e := (cyclic_boundary v.1 (by omega)).mp bd
    omega
  · rintro all _ (he|⟨⟨a,b⟩,he,rfl⟩) hu
    · rename_i e
      obtain ⟨a,b⟩ := e
      have v := T.valid _ he
      have hb := v.2; change b≤h at hb
      exact (cyclic_boundary v.1 (by omega)).mpr (Or.inl (all _ _ he hu))
    · have v := T.valid _ he
      have z := hs _ hu
      rw [oppHalf_twice v.1 v.2] at z
      have step := all a b he z
      have hb := v.2; change b≤h at hb
      have val := oppHalf_valid v.1 v.2
      apply (cyclic_boundary val.1 val.2).mpr
      dsimp [oppHalf]
      split <;> dsimp <;> omega
set_option maxHeartbeats 800000 in
theorem spanning_lifts_iff {h j k l} (lo : 2≤j) (hi : j<h)
    (hk : Index h j k) (hl : Index h (h+1-j) l) :
    Spanning (leftLift lo hi k hk) (rightLift lo hi l hl) ↔
      (k=2 ∨ j=2) ∧ (l=2 ∨ h+1-j=2) ∧ (k≠h ∨ l≠h) := by
  change Spanning (glueHalf _ (branchHalf lo hi k hk)) _ ↔ _
  rw [spanning_halves_iff (by omega) _ _ (rightLift_symmetric lo hi hl)]
  have jl : 2≤h+1-j := by omega
  have jh : h+1-j<h := by omega
  have kl := hk.1
  have ll := hl.1
  constructor
  · intro all
    have witness {a b} (pos : 1≤a) (ab : a<b) (bh : b≤h)
        (x : (a,b)∈(branchHalf lo hi k hk).edges)
        (y : (h+1-b,h+1-a)∈(branchHalf jl jh l hl).edges) :=
      all _ _ x ((right_lower lo hi hl pos ab bh).mpr y)
    refine ⟨?_,?_,?_⟩ <;> by_contra! bad
    · have z := witness (a:=1) (b:=3) (by omega) (by omega) (by omega)
      apply (show 3≠1+1 by decide)
      apply z <;> rw [branch_mem] <;> unfold Index <;> omega
    · have z := witness (a:=h-2) (b:=h) (by omega) (by omega) (by omega)
      apply (show h≠h-2+1 by omega)
      apply z <;> rw [branch_mem] <;> unfold Index <;> omega
    · have z := witness (a:=1) (b:=h) (by omega) (by omega) (by omega)
      apply (show h≠1+1 by omega)
      apply z <;> rw [branch_mem] <;> unfold Index <;> omega
  · rintro ⟨left,right,central⟩ a b he hu
    have raw := (branch_mem lo hi hk).mp he
    by_cases za : a=0
    · have no := (rightLift lo hi l hl).compatible _ hu _ (rightLift_diameter lo hi hl)
      rw [sorted_cross raw.1 (by omega : 1<h+1)] at no
      omega
    · have opp := (branch_mem jl jh hl).mp ((right_lower lo hi hl (by omega) raw.1 raw.2.1).mp hu)
      unfold Index at *
      omega

def pathLift {h j} (lo : 2≤j) (hi : j<h) (t : ℕ) (ht : t≤h) : Half (2*h-1) :=
  if z : t<j then leftLift lo hi _ (indexAt_ok lo hi ⟨t,z⟩)
  else rightLift lo hi _ (indexAt_ok (mirror_lo hi) (mirror_hi lo hi) ⟨h-t,by omega⟩)
private theorem indexAt_strict {h j a b} (hi : j<h) (ab : a<b) (bj : b<j) :
    indexAt h j a < indexAt h j b := by unfold indexAt; split_ifs <;> omega
theorem successive_adjacent {h j t} (lo : 2≤j) (hi : j<h) (sh : t+1≤h) :
    OrbitAdjacent (pathLift lo hi t (by omega)) (pathLift lo hi (t+1) sh) := by
  unfold pathLift
  split <;> split
  · apply left_consecutive _ _ _ _ (indexAt_strict hi (by omega : t<t+1) (by omega))
    unfold Index indexAt
    split_ifs <;> omega
  · have a : indexAt h j t=h := by unfold indexAt; split <;> omega
    have b : indexAt h (h+1-j) (h-(t+1))=h := by unfold indexAt; split <;> omega
    convert top_fans_adjacent lo hi using 1 <;> congr 2
  · omega
  · rw [show ∀ (T U : Half (2*h-1)), OrbitAdjacent T U ↔ OrbitAdjacent U T from fun _ _ => and_comm]
    apply right_consecutive _ _ _ _ (indexAt_strict (j:=h+1-j) (by omega) (by omega : h-(t+1)<h-t) (by omega))
    unfold Index indexAt
    split_ifs <;> omega
theorem same_branch_no_span {M} {T U : Half M} {e : Chord} (te : e∈T.edges) (ue : e∈U.edges)
    (non : ¬Boundary M lowerSide e) : ¬Spanning T U := fun sp => non (sp _ te ue)
theorem path_spanning_iff {h j t s} (lo : 2≤j) (hi : j<h) (ts : t<s) (sh : s≤h) :
    Spanning (pathLift lo hi t (by omega)) (pathLift lo hi s sh) ↔
      (t=0 ∧ s=h) ∨ (j=2 ∧ t=1 ∧ s=h) ∨ (j=h-1 ∧ t=0 ∧ s=h-1) := by
  have nod0 : ¬Boundary (2*h-1) lowerSide (0,h) := by rw [cyclic_boundary (by omega) (by omega)]; omega
  have nod1 : ¬Boundary (2*h-1) lowerSide (1,h+1) := by rw [cyclic_boundary (by omega) (by omega)]; omega
  unfold pathLift
  split <;> split
  · rw [iff_false_left (same_branch_no_span (leftLift_diameter _ _ _) (leftLift_diameter _ _ _) nod0)]
    omega
  · rw [spanning_lifts_iff]
    dsimp [indexAt]
    split_ifs <;> omega
  · omega
  · rw [iff_false_left (same_branch_no_span (rightLift_diameter _ _ _) (rightLift_diameter _ _ _) nod1)]
    omega

namespace Ordinary
structure Numbering (N : ℕ) where
  rank : ℕ → ℕ
  upper : Coloring
  bound : ∀ x, x<N → rank x<N
  inj : ∀ x y, x<N → y<N → rank x=rank y → x=y
  onto : ∀ r, r<N → ∃ x, x<N ∧ rank x=r
  cross_iff : ∀ {a b x y}, a<N → b<N → x<N → y<N → (Alternates a b x y ↔
    Crosses (N-1) upper (rank a,rank b) (rank x,rank y))
noncomputable def Numbering.unrank {N} (P : Numbering N) (r : ℕ) :=
  if hr : r<N then Classical.choose (P.onto r hr) else 0
theorem Numbering.unrank_spec {N} (P : Numbering N) {r} (hr : r<N) :
    P.unrank r<N ∧ P.rank (P.unrank r)=r := by
  grind [Numbering.unrank]
theorem Numbering.unrank_rank {N} (P : Numbering N) {t} (ht : t<N) : P.unrank (P.rank t)=t :=
  P.inj _ _ (P.unrank_spec (P.bound t ht)).1 ht (P.unrank_spec (P.bound t ht)).2
end Ordinary
structure RankedPolygon (h : ℕ) extends Ordinary.Numbering (2*h) where
  antipodal : ∀ x, x<h → rank (x+h)=2*h-1-rank x
theorem RankedPolygon.low_high {h} (P : RankedPolygon h) {a b x y}
    (aa : a<2*h) (bb : b<2*h) (xx : x<2*h) (yy : y<2*h)
    (ax : P.rank a<P.rank x) (ay : P.rank a<P.rank y)
    (bx : P.rank b<P.rank x) (by' : P.rank b<P.rank y) : ¬Alternates a b x y := by
  rw [P.cross_iff aa bb xx yy]
  have := P.bound x xx;have := P.bound y yy
  unfold Crosses Alternates position
  dsimp only
  split_ifs <;> omega
theorem pivot_halves {h} (hh : 3≤h) (P : RankedPolygon h)
    (start : P.rank 0 < P.rank 1) (first : P.rank 1 < h) :
    (∀ x, 2≤x → x≤h+1 → P.rank 1 < P.rank x) ∧
      (1<P.rank 1 → P.rank (2*h-1) < P.rank 1) := by
  have op0 := P.antipodal 0 (by omega);have op1 := P.antipodal 1 (by omega)
  simp only [Nat.zero_add] at op0;rw [add_comm 1 h] at op1
  have separate {x t} (one : 1<x) (xt : x<t) (th : t<2*h) (rx : P.rank x<P.rank 1)
      (rt : P.rank 0<P.rank t) (rxt : P.rank x<P.rank t) : False :=
    P.low_high (a:=0) (b:=x) (x:=1) (y:=t) (by omega) (by omega) (by omega) th
      start rt rx rxt (Or.inl ⟨by omega,one,xt⟩)
  constructor
  · intro x xl xh
    have neq : P.rank x≠P.rank 1 := fun e=>(show x≠1 by omega) (P.inj _ _ (by omega) (by omega) e)
    by_contra no
    exact separate (x:=x) (t:=h) (by omega) (by
      by_contra k;rcases (show x=h ∨ x=h+1 by omega) with rfl|rfl <;> omega)
      (by omega) (by omega) (by omega) (by omega)
  · intro p
    let v := if P.rank 0=0 then 1 else 0
    have small : v<P.rank 1 ∧ v≠P.rank 0 := by dsimp [v];split <;> omega
    obtain ⟨t,th,eq⟩ := P.onto v (by omega)
    by_contra no
    have low : 1<t := by
      by_contra k;rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> omega
    exact separate (x:=t) (t:=2*h-1) low (by
      by_contra k
      obtain rfl : t=2*h-1 := by omega
      omega)
      (by omega : 2*h-1<2*h) (by omega) (by omega) (by omega)
def otherEnds (h j t : ℕ) : Chord :=
  if t+1<j then (indexAt h j t,indexAt h j (t+1))
  else if t<j then (h,h+1)
  else (2*h+1-indexAt h (h+1-j) (h-t),2*h+1-indexAt h (h+1-j) (h-(t+1)))
theorem other_bounds {h j t} (lo : 2≤j) (hi : j<h) (th : t<h) :
    2≤(otherEnds h j t).1 ∧ (otherEnds h j t).1 < (otherEnds h j t).2 ∧ (otherEnds h j t).2 < 2*h := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
theorem other_forward {h j t} (lo : 2≤j) (hi : j<h) (tj : t<j) :
    (otherEnds h j t).2 ≤ h+1 := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
theorem other_last {h j} (lo : 2≤j) (hi : j<h) : (otherEnds h j (h-1)).2=2*h-1 := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
theorem ranked_steps {h j a b} (lo : 2≤j) (hi : j<h) (P : RankedPolygon h)
    (st : P.rank 0<P.rank 1) (sm : P.rank 1<h)
    (geom : (a=0 ∧ b=h) ∨ (j=2 ∧ a=1 ∧ b=h) ∨ (j=h-1 ∧ a=0 ∧ b=h-1))
    (rank : P.rank 1=1 ∨ b<h) {z} (zb : z<b) :
    P.rank 1<P.rank (otherEnds h j z).1 ∧ P.rank 1<P.rank (otherEnds h j z).2 := by
  have bnd := other_bounds lo hi (by omega : z<h)
  rcases rank with one|short
  · have claim (x) (xl : 2≤x) (xh : x<2*h) : P.rank 1<P.rank x := by
      have avoid {k} (k1 : k≤1) : P.rank x≠P.rank k :=
        fun eq => (show x≠k by omega) (P.inj _ _ xh (by omega) eq)
      have := avoid (show 0≤1 by decide);have := avoid le_rfl
      omega
    exact ⟨claim _ bnd.1 (by omega),claim _ (by omega) bnd.2.2⟩
  · have low := (pivot_halves (by omega) P st sm).1
    have top := other_forward lo hi (by omega : z<j)
    exact ⟨low _ bnd.1 (by omega),low _ (by omega) top⟩

theorem lose_reflected {M k} (hk : k≤M) {T U : Half M} {e} (lost : Lose T U e) :
    Lose (reflected k hk T) (reflected k hk U) (reflectEdge M k e) :=
  ⟨⟨_,lost.1,rfl⟩,fun g => lost.2 ((mem_reflected_edge hk U (T.valid _ lost.1)).mp g)⟩
theorem lose_antipode {h} (hh : 0<h) {T U : Half (2*h-1)} (st : HalfTurnInvariant T)
    (su : HalfTurnInvariant U) {e} (lost : Lose T U e) : Lose T U (turnChord h e) := by
  refine ⟨st _ lost.1,?_⟩
  intro present
  have before := su _ present
  change turnChord h (turnChord h e) ∈ U.edges at before
  rw [turn_double hh (T.valid _ lost.1)] at before
  exact lost.2 before
theorem reflect_turn_spoke {h k a : ℕ} (low : 2≤k) (high : k≤h) (one : a≤1) :
    turnChord h (reflectEdge (2*h-1) (h+1) (a,k)) = (1-a,2*h+1-k) := by
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered]
  dsimp [reflectLabel,halfTurn,orderedChord]
  split_ifs <;> ext <;> dsimp <;> omega
theorem path_exchanges {h j z} (lo : 2≤j) (hi : j<h) (zh : z<h) :
    let ab := otherEnds h j z
    let T := pathLift lo hi z (by omega)
    let U := pathLift lo hi (z+1) (by omega)
    Lose T U (0,ab.1) ∧ Lose U T (1,ab.2) := by
  dsimp only
  by_cases pre : z+1<j
  · have zz : z<j := by omega
    let k := indexAt h j z
    let l := indexAt h j (z+1)
    have hk : Index h j k := indexAt_ok lo hi ⟨z,zz⟩
    have hl : Index h j l := indexAt_ok lo hi ⟨z+1,pre⟩
    have kl : k<l := indexAt_strict hi (by omega) pre
    simp only [pathLift,otherEnds,dif_pos zz,dif_pos pre,if_pos pre]
    exact ⟨by simpa [kl] using spoke_loss lo hi hk hl kl.ne,
      by simpa [kl.not_gt] using spoke_loss lo hi hl hk kl.ne'⟩
  by_cases central : z<j
  · simp only [pathLift,otherEnds,dif_pos central,dif_neg pre,if_pos central,if_neg pre]
    have cross := crossing_diameters (h:=h) (by omega)
    exact ⟨⟨leftLift_diameter _ _ _,fun mem => (rightLift lo hi _ _).compatible _ mem _
      (rightLift_diameter _ _ _) cross⟩,⟨rightLift_diameter _ _ _,fun mem =>
      (leftLift lo hi _ _).compatible _ (leftLift_diameter _ _ _) _ mem cross⟩⟩
  · let r := h+1-j
    have rl : 2≤r := by dsimp [r]; omega
    have rh : r<h := by dsimp [r]; omega
    let k := indexAt h r (h-z)
    let l := indexAt h r (h-(z+1))
    have hk : Index h r k := indexAt_ok rl rh ⟨h-z,by dsimp [r];omega⟩
    have hl : Index h r l := indexAt_ok rl rh ⟨h-(z+1),by dsimp [r];omega⟩
    have lk : l<k := indexAt_strict rh (by omega) (by dsimp [r];omega)
    have old := spoke_loss rl rh hk hl lk.ne'
    have new := spoke_loss rl rh hl hk lk.ne
    simp only [if_neg lk.not_gt,if_pos lk] at old new
    have oldR : Lose (rightLift lo hi k hk) (rightLift lo hi l hl) _ := lose_reflected (by omega) old
    have newR : Lose (rightLift lo hi l hl) (rightLift lo hi k hk) _ := lose_reflected (by omega) new
    have sold := lose_antipode (by omega) (rightLift_symmetric _ _ hk) (rightLift_symmetric _ _ hl) oldR
    have snew := lose_antipode (by omega) (rightLift_symmetric _ _ hl) (rightLift_symmetric _ _ hk) newR
    have kb : k≤h := by rcases hk.2 with q|q <;> omega
    have lb : l≤h := by rcases hl.2 with q|q <;> omega
    rw [reflect_turn_spoke hk.1 kb (by decide : 1≤1)] at sold
    rw [reflect_turn_spoke hl.1 lb (by decide : 0≤1)] at snew
    simp only [pathLift,otherEnds,dif_neg central,dif_neg pre,if_neg central,if_neg pre]
    exact ⟨sold,snew⟩

def avoidsSplits (h x : ℕ) : Prop := x≠0 ∧ x≠1 ∧ x≠h ∧ x≠h+1
def onlySplitSpokes {h} (T : Half (2*h-1)) : Prop :=
  ∀ a b, (a,b)∈T.edges → avoidsSplits h a → avoidsSplits h b → Boundary (2*h-1) lowerSide (a,b)
theorem split_diameter {h} (hh : 3≤h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (sp : onlySplitSpokes T) : (0,h)∈T.edges ∨ (1,h+1)∈T.edges := by
  obtain ⟨x,⟨xh,d⟩,_⟩ := unique_diameter (by omega) T hs
  by_cases x0 : x=0
  · subst x; exact Or.inl (by simpa using d)
  by_cases x1 : x=1
  · subst x; exact Or.inr (by simpa [Nat.add_comm] using d)
  have no := sp _ _ d (by unfold avoidsSplits; omega) (by unfold avoidsSplits; omega)
  rw [cyclic_boundary (by omega) (by omega)] at no
  omega

theorem chord_valid_iff {M a b} : Valid M (orderedChord a b) ↔ a≠b ∧ a≤M ∧ b≤M := by
  dsimp [Valid,orderedChord]; omega
section
variable {h : ℕ} (hh : 0<h) (P : RankedPolygon h)
include hh
theorem image_valid_rank {e : Chord} (v : Valid (2*h-1) e) :
    Valid (2*h-1) (imageChord P.rank e) := by
  apply image_valid_of_inverse P.rank P.unrank v
  · intro x hx; have := P.bound x (by omega); omega
  · exact fun _ hx => P.unrank_rank (by omega)
theorem image_valid_unrank {e : Chord} (v : Valid (2*h-1) e) :
    Valid (2*h-1) (imageChord P.unrank e) := by
  apply image_valid_of_inverse P.unrank P.rank v
  · intro x hx; have := (P.unrank_spec (by omega : x<2*h)).1; omega
  · exact fun x hx => (P.unrank_spec (by omega : x<2*h)).2
theorem unrank_rank_chord {e} (v : Valid (2*h-1) e) :
    imageChord P.unrank (imageChord P.rank e)=e := by
  exact image_undo _ _ v (fun _ hx => P.unrank_rank (by omega))
theorem rank_unrank_chord {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (imageChord P.unrank e)=e := by
  exact image_undo _ _ v (fun x hx => (P.unrank_spec (by omega : x<2*h)).2)
theorem rank_chord_cross {e f} (ve : Valid (2*h-1) e) (vf : Valid (2*h-1) f) :
    Crosses (2*h-1) lowerSide e f ↔ Crosses (2*h-1) P.upper (imageChord P.rank e) (imageChord P.rank f) := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  obtain ⟨ab,bh⟩ := ve; obtain ⟨xy,yh⟩ := vf
  change a<b at ab; change b≤2*h-1 at bh
  change x<y at xy; change y≤2*h-1 at yh
  exact (P.cross_iff (a:=a) (b:=b) (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)).trans positioned_sorted.symm
noncomputable def pullTri
    (T : Triangulation (2*h-1) P.upper) : Half (2*h-1) where
  edges := {e | Valid (2*h-1) e ∧ imageChord P.rank e∈T.edges}
  valid _ he := he.1
  compatible _ he _ hf := fun bad => T.compatible _ he.2 _ hf.2 ((rank_chord_cross hh P he.1 hf.1).mp bad)
  maximal := by
    intro e v ok
    refine ⟨v,T.maximal _ (image_valid_rank hh P v) ?_⟩
    intro f hf cross
    have fv := T.valid _ hf
    have uv := image_valid_unrank hh P fv
    have eq := rank_unrank_chord hh P fv
    apply ok _ ⟨uv,by rwa [eq]⟩
    apply (rank_chord_cross hh P v uv).mpr
    rwa [eq]
noncomputable def pushTri (T : Half (2*h-1)) :
    Triangulation (2*h-1) P.upper :=
  T.relabel (imageChord P.rank) (image_valid_rank hh P)
    (fun v => ⟨_,image_valid_unrank hh P v,rank_unrank_chord hh P v⟩)
    (fun ve vf => (rank_chord_cross hh P ve vf).symm)
theorem pull_push (T : Half (2*h-1)) :
    pullTri hh P (pushTri hh P T) = T := by
  symm
  apply Triangulation.eq_of_subset
  exact fun e he => ⟨T.valid _ he,e,he,rfl⟩
theorem push_pull (T : Triangulation (2*h-1) P.upper) :
    pushTri hh P (pullTri hh P T) = T := by
  apply Triangulation.eq_of_subset
  rintro _ ⟨f,hf,rfl⟩
  exact hf.2
theorem pull_boundary_iff {e} (v : Valid (2*h-1) e) :
    Boundary (2*h-1) lowerSide e ↔ Boundary (2*h-1) P.upper (imageChord P.rank e) := by
  constructor
  · intro g
    refine ⟨image_valid_rank hh P v,?_⟩
    intro f vf crosses
    have inv := image_valid_unrank hh P vf
    apply g.2 _ inv
    apply (rank_chord_cross hh P v inv).mpr
    rwa [rank_unrank_chord hh P vf]
  · intro g
    exact ⟨v,fun f vf hc => g.2 _ (image_valid_rank hh P vf) ((rank_chord_cross hh P v vf).mp hc)⟩
end
def HorizontalSymmetric {M u} (T : Triangulation M u) := ∀ e∈T.edges, imageChord (fun x => M-x) e ∈ T.edges
theorem RankedPolygon.opposite {h} (P : RankedPolygon h) {x} (hx : x<2*h) :
    P.rank (halfTurn h x)=2*h-1-P.rank x := by
  by_cases small : x<h
  · simpa [halfTurn,small] using P.antipodal x small
  · have eq := P.antipodal (x-h) (by omega)
    rw [show x-h+h=x by omega] at eq
    have bound := P.bound (x-h) (by omega)
    simp only [halfTurn,if_neg small]
    omega
theorem pull_symmetric {h} (hh : 0<h) (P : RankedPolygon h)
    (T : Triangulation (2*h-1) P.upper) (symm : HorizontalSymmetric T) : HalfTurnInvariant (pullTri hh P T) := by
  rintro ⟨a,b⟩ ⟨v,he⟩
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  have av : a<2*h := by omega
  have bv : b<2*h := by omega
  have valid : Valid (2*h-1) (turnChord h (a,b)) := by
    apply chord_valid_iff.mpr
    dsimp [halfTurn]
    split_ifs <;> omega
  refine ⟨valid,?_⟩
  have new := symm _ he
  change imageChord _ (orderedChord _ _) ∈ _ at new ⊢
  rw [image_ordered] at new ⊢
  change orderedChord (P.rank (halfTurn h a)) (P.rank (halfTurn h b)) ∈ T.edges
  rw [P.opposite av,P.opposite bv]
  exact new

section
open Reading
namespace Ordinary
private def atPosition (N : ℕ) (u : Coloring) (i : Fin N) := position (N-1) u i
private theorem at_inj {N u} : Injective (atPosition N u) := by
  intro i j eq
  have := i.isLt; have := j.isLt
  apply Fin.ext
  unfold atPosition position at eq; split_ifs at eq <;> omega
section
variable {N} (u : Coloring)
include u
private noncomputable def sorted : Fin N ≃o {z // z∈Finset.univ.image (atPosition N u)} :=
  (Finset.univ.image (atPosition N u)).orderIsoOfFin (by simp [Finset.card_image_of_injective _ at_inj])
private noncomputable def value : Fin N ≃ {z // z∈Finset.univ.image (atPosition N u)} :=
  ofBijective (fun i => ⟨atPosition N u i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => at_inj (congrArg Subtype.val e),by
      intro z; obtain ⟨i,_,eq⟩ := mem_image.mp z.2; exact ⟨i,Subtype.ext eq⟩⟩
private noncomputable def enumerate : Fin N ≃ Fin N := (sorted u).toEquiv.trans (value u).symm
private theorem enum_order (a b : Fin N) :
    a<b ↔ atPosition N u (enumerate u a)<atPosition N u (enumerate u b) := by
  have ident (x : Fin N) : atPosition N u (enumerate u x)=(sorted u x).val :=
    congrArg Subtype.val ((value u).apply_symm_apply (sorted u x))
  rw [ident,ident]
  exact (sorted u).lt_iff_lt.symm
end
end Ordinary
structure BoundaryCoordinates (M : ℕ) (u : Coloring) where
  rank : ℕ→ℕ
  unrank : ℕ→ℕ
  bound : ∀ x, x≤M → rank x≤M
  ubound : ∀ x, x≤M → unrank x≤M
  right : ∀ x, x≤M → rank (unrank x)=x
  left : ∀ x, x≤M → unrank (rank x)=x
  lt_iff : ∀ x y, x≤M → y≤M → (rank x < rank y ↔ position M u x < position M u y)
noncomputable def boundaryCoordinates (M : ℕ) (u : Coloring) : BoundaryCoordinates M u := by
  let p := @Ordinary.enumerate (M+1) u
  let f (q : Equiv.Perm (Fin (M+1))) (x : ℕ) := if h : x≤M then (q ⟨x,by omega⟩).val else 0
  have bd (q) (x : ℕ) (hx : x≤M) : f q x≤M := by simp only [f,dif_pos hx]; exact Nat.le_of_lt_succ (q _).isLt
  have back (q) (x : ℕ) (hx : x≤M) : f q.symm (f q x)=x := by
    dsimp only [f]; rw [dif_pos hx,dif_pos (Nat.le_of_lt_succ (q _).isLt)]; simp
  refine ⟨f p.symm,f p,bd p.symm,bd p,back p,back p.symm,?_⟩
  intro x y hx hy
  let a : Fin (M+1) := ⟨x,by omega⟩
  let b : Fin (M+1) := ⟨y,by omega⟩
  have h := Ordinary.enum_order u (p.symm a) (p.symm b)
  change p.symm a < p.symm b ↔ Ordinary.atPosition _ u (p (p.symm a)) < Ordinary.atPosition _ u (p (p.symm b)) at h
  simpa [f,hx,hy,Ordinary.atPosition,a,b] using h
structure OppositeArcs (h : ℕ) (u : Coloring) : Prop where
  zero : u 0 = false
  last : u (2*h-1) = false
  opposite : ∀ x, 0<x → x<2*h-1 → u (2*h-1-x)=!(u x)
private noncomputable def lowerLabel (h : ℕ) (u : Coloring) (i : ℕ) :=
  position (h-1) u ((boundaryCoordinates (h-1) u).unrank i)
private theorem lowerOrder {h u i j} (ij : i<j) (jh : j<h) :
    lowerLabel h u i<lowerLabel h u j := by
  let P := boundaryCoordinates (h-1) u
  exact (P.lt_iff _ _ (P.ubound i (by omega)) (P.ubound j (by omega))).mp
    (by rwa [P.right i (by omega),P.right j (by omega)])
private theorem lower_on {h u i} (arc : OppositeArcs h u) (hi : i<h) :
    let x := lowerLabel h u i
    x<2*h-1 ∧ u x=false ∧ (x=0 ∨ u (2*h-1-x)=true) := by
  let t := (boundaryCoordinates (h-1) u).unrank i
  have tb : t≤h-1 := (boundaryCoordinates _ _).ubound i (by omega)
  change let x := position (h-1) u t; x<2*h-1 ∧ u x=false ∧ (x=0 ∨ u (2*h-1-x)=true)
  by_cases tz : t=0
  · simp [tz,position,arc.zero];omega
  have z := arc.opposite t (by omega) (by omega)
  cases et : u t <;> simp only [position,et,Bool.false_eq_true,if_true,if_false]
  · simp [et,z];omega
  · rw [show 2*(h-1)+1=2*h-1 by omega]
    simp [z,et,show 2*h-1-(2*h-1-t)=t by omega];omega
noncomputable def boundaryLabel (h : ℕ) (u : Coloring) (i : ℕ) :=
  if i<h then lowerLabel h u i else 2*h-1-lowerLabel h u (i-h)
private theorem half_bound {h u} (arc : OppositeArcs h u) {i} (hi : i<2*h) : boundaryLabel h u i<2*h := by
  unfold boundaryLabel
  split
  · have := (lower_on arc (by assumption)).1;omega
  · omega
private theorem half_onto {h u r} (hr : r<2*h) : ∃ i, i<2*h ∧ boundaryLabel h u i=r := by
  let P := boundaryCoordinates (h-1) u
  let x := min r (2*h-1-r)
  have xb : x≤h-1 := by dsimp [x];omega
  let i := P.rank x
  have ih : i<h := by have := P.bound x xb; dsimp only [i];omega
  have e : lowerLabel h u i=position (h-1) u x := congrArg _ (P.left x xb)
  have z : lowerLabel h u i=r ∨ 2*h-1-lowerLabel h u i=r := by
    rw [e];unfold position;dsimp only [x];split <;> omega
  rcases z with eq|eq
  · exact ⟨i,by omega,by simpa [boundaryLabel,ih]⟩
  · exact ⟨i+h,by omega,by simpa [boundaryLabel,show ¬i+h<h by omega]⟩
section
variable {h u} (arc : OppositeArcs h u)
include arc
theorem boundary_position_strict {i j} (ij : i<j) (jh : j<2*h) :
    position (2*h-1) u (boundaryLabel h u i) < position (2*h-1) u (boundaryLabel h u j) := by
  have v (k) (hk : k<2*h) :
      position (2*h-1) u (boundaryLabel h u k)=if k<h then lowerLabel h u k else
        if lowerLabel h u (k-h)=0 then 2*h-1 else 2*h+lowerLabel h u (k-h) := by
    unfold boundaryLabel
    split
    · simp [position,(lower_on arc (by assumption)).2.1]
    · obtain ⟨sm,_,up⟩ := lower_on arc (by omega : k-h<h)
      by_cases z : lowerLabel h u (k-h)=0
      · simp [z,position,arc.last]
      · simp [z,position,up.resolve_left z];omega
  rw [v i (by omega),v j jh]
  by_cases a : i<h <;> by_cases b : j<h <;> simp only [a,b,if_true,if_false]
  · exact lowerOrder ij b
  · have := (lower_on arc a).1;split <;> omega
  · omega
  · have := lowerOrder (u:=u) (by omega : i-h<j-h) (by omega : j-h<h);split_ifs <;> omega
private theorem ordered_boundary :
    StrictMonoOn (fun i=>position (2*h-1) u (boundaryLabel h u i)) (Set.Iio (2*h)) :=
  fun _ _ _ jh ij=>boundary_position_strict arc ij jh
noncomputable def rankedBoundary : RankedPolygon h where
  rank := boundaryLabel h u
  upper := u
  bound _ := half_bound arc
  inj _ _ ah bh eq := (ordered_boundary arc).injOn ah bh (congrArg _ eq)
  onto _ := half_onto
  cross_iff := by
    intro a b x y ha hb hx hy
    let f z := position (2*h-1) u (boundaryLabel h u z)
    have ord {i j} (ih : i<2*h) (jh : j<2*h) : f i<f j ↔ i<j := (ordered_boundary arc).lt_iff_lt ih jh
    change Alternates a b x y ↔ Alternates (f a) (f b) (f x) (f y)
    simp only [Alternates,ord ha hb,ord ha hx,ord ha hy,ord hb ha,ord hb hx,ord hb hy,
      ord hx ha,ord hx hb,ord hx hy,ord hy ha,ord hy hb,ord hy hx]
  antipodal i hi := by simp [boundaryLabel,hi,show ¬i+h<h by omega]
end
section
variable {h} (P : RankedPolygon h)
include P
private def reindex (f : ℕ → ℕ)
    (bounded : ∀ i, i<2*h → f i<2*h)
    (inj : ∀ i j, i<2*h → j<2*h → f i=f j → i=j)
    (onto : ∀ i, i<2*h → ∃ j, j<2*h ∧ f j=i)
    (alternates : ∀ a b x y, a<2*h→b<2*h→x<2*h→y<2*h→
      (Alternates a b x y ↔ Alternates (f a) (f b) (f x) (f y)))
    (commute : ∀ i, i<h → f (i+h)=halfTurn h (f i)) : RankedPolygon h where
  rank i := P.rank (f i)
  upper := P.upper
  bound i hi := P.bound _ (bounded i hi)
  inj i j hi hj eq := inj i j hi hj (P.inj _ _ (bounded i hi) (bounded j hj) eq)
  onto r hr := by
    obtain ⟨i,hi,eq⟩ := P.onto r hr
    obtain ⟨j,hj,eq'⟩ := onto i hi
    exact ⟨j,hj,eq' ▸ eq⟩
  cross_iff {a b x y} ha hb hx hy := (alternates a b x y ha hb hx hy).trans
    (P.cross_iff (bounded _ ha) (bounded _ hb) (bounded _ hx) (bounded _ hy))
  antipodal i hi := (congrArg P.rank (commute _ hi)).trans (P.opposite (bounded i (by omega)))
def RankedPolygon.shifted (s : ℕ) (hs : s≤2*h) : RankedPolygon h :=
  reindex P (Cyclic.shift (2*h) s)
    (by intro i hi; unfold Cyclic.shift; split <;> omega)
    (by intro i j hi hj eq; unfold Cyclic.shift at eq; split_ifs at eq <;> omega)
    (by intro i hi; refine ⟨Cyclic.shift (2*h) (2*h-s) i,?_,?_⟩ <;>
        unfold Cyclic.shift <;> split_ifs <;> omega)
    (by
      intro a b x y ha hb hx hy
      exact (Cyclic.rot_cross hs ha hb hx hy).symm.trans (positioned_sorted (u:=fun _=>false)))
    (by intro i hi; unfold Cyclic.shift halfTurn; split_ifs <;> omega)
def RankedPolygon.reversed : RankedPolygon h :=
  reindex P (fun i => 2*h-1-i)
    (by intro i hi; omega)
    (by intro i j hi hj eq; omega)
    (by intro i hi; exact ⟨2*h-1-i,by omega,by omega⟩)
    (by have rev {a b x y : ℕ} (ha : a<2*h) (hb : b<2*h) (hx : x<2*h) (hy : y<2*h)
          (p : Alternates a b x y) : Alternates (2*h-1-a) (2*h-1-b) (2*h-1-x) (2*h-1-y) := by
          unfold Alternates at *; rcases p with g|g|g|g|g|g|g|g <;> omega
        intro a b x y ha hb hx hy
        refine ⟨rev ha hb hx hy,fun p=>?_⟩
        have back (x) (hx : x<2*h) : 2*h-1-(2*h-1-x)=x := by omega
        simpa only [back _ ha,back _ hb,back _ hx,back _ hy] using
          rev (by omega) (by omega) (by omega) (by omega) p)
    (by intro i hi; unfold halfTurn; split <;> omega)
end
private def prevIndex (N t : ℕ) := if t=0 then N-1 else t-1
section
variable {h} (P : RankedPolygon h) {t : ℕ} (ht : t<2*h)
include P ht
private def shiftPivot : RankedPolygon h :=
  P.shifted (prevIndex (2*h) t) (by unfold prevIndex; split <;> omega)
private theorem shiftPivot_zero :
    (shiftPivot P ht).rank 0 = P.rank (prevIndex (2*h) t) := by
  change P.rank (Cyclic.shift _ _ 0) = _
  congr 1
  unfold Cyclic.shift prevIndex
  split_ifs <;> omega
private theorem shiftPivot_one :
    (shiftPivot P ht).rank 1 = P.rank t := by
  change P.rank (Cyclic.shift _ _ 1) = _
  congr 1
  unfold Cyclic.shift prevIndex
  split_ifs <;> omega
end
theorem exists_ranked_pivot {h u} (arc : OppositeArcs h u) {p : ℕ} (hp : 0<p) (ph : p<h) :
    ∃ P : RankedPolygon h, P.upper=u ∧ P.rank 1=p ∧ P.rank 0<P.rank 1 := by
  let B := rankedBoundary arc
  obtain ⟨i,ih,eq⟩ := B.onto p (by omega)
  have grow {a b} (ab : a<b) (bh : b<2*h) :
      position (2*h-1) u (B.rank a)<position (2*h-1) u (B.rank b) := boundary_position_strict arc ab bh
  have zero : B.rank 0=0 := by
    obtain ⟨j,jh,ej⟩ := B.onto 0 (by omega)
    by_contra ne
    have jp : 0<j := by grind
    have le := grow jp jh
    simp [ej,position,arc.zero] at le
  have before {a} (ai : a < i) (dec : u p=false) : B.rank a<p := by
    have w := grow ai ih
    have am := B.bound a (by omega)
    simp only [eq,position,dec,Bool.false_eq_true,if_false,if_true] at w
    split at w <;> omega
  have after {a} (ia : i<a) (ah : a<2*h) (dec : u p=true) : B.rank a<p := by
    have w := grow ia ah
    have am := B.bound a ah
    simp only [eq,position,dec,Bool.false_eq_true,if_false,if_true] at w
    split at w <;> omega
  cases dec : u p with
  | false =>
    refine ⟨shiftPivot B ih,rfl,(shiftPivot_one _ _).trans eq,?_⟩
    rw [shiftPivot_zero,shiftPivot_one,eq]
    apply before (dec := dec)
    have : i≠0 := by grind
    simp [prevIndex,this]; omega
  | true =>
    let t := 2*h-1-i
    have th : t<2*h := by dsimp [t]; omega
    have pivot : B.reversed.rank t=p := by
      change B.rank (2*h-1-t)=p
      rwa [show 2*h-1-t=i by dsimp [t];omega]
    refine ⟨shiftPivot B.reversed th,rfl,(shiftPivot_one _ _).trans pivot,?_⟩
    rw [shiftPivot_zero,shiftPivot_one,pivot]
    change B.rank (2*h-1-prevIndex (2*h) t)<p
    by_cases tz : t=0
    · simpa [prevIndex,tz,zero] using hp
    · apply after (dec := dec) <;> simp only [prevIndex,if_neg tz] <;> dsimp [t] at * <;> omega
theorem reading_arcs {n} (ω : Word n) : OppositeArcs (n+1) (upper ω) := by
  have size : 2*(n+1)-1=2*n+1 := by omega
  refine ⟨by simp [upper],by simp [size,upper],?_⟩
  intro x lo hi
  rw [size] at hi ⊢
  exact upper_opposite ω ⟨lo,hi⟩
end

theorem rank_away {h} (hh : 3≤h) (P : RankedPolygon h) {x} (xh : x<2*h) (a : avoidsSplits h x) :
    Away (2*h-1) (P.rank 0) (P.rank 1) (P.rank x) := by
  have h0 := P.antipodal 0 (by omega)
  have h1 := P.antipodal 1 (by omega)
  simp only [Nat.zero_add] at h0
  rw [Nat.add_comm 1 h] at h1
  rw [Away,←h0,←h1]
  exact ⟨fun eq => a.1 (P.inj _ _ xh (by omega) eq),fun eq => a.2.1 (P.inj _ _ xh (by omega) eq),
    fun eq => a.2.2.1 (P.inj _ _ xh (by omega) eq),fun eq => a.2.2.2 (P.inj _ _ xh (by omega) eq)⟩
theorem pull_only_split {h} (hh : 3≤h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper)
    (stand : ∀ e∈T.edges, Away (2*h-1) (P.rank 0) (P.rank 1) e.1 →
      Away (2*h-1) (P.rank 0) (P.rank 1) e.2 → Boundary (2*h-1) P.upper e) :
    onlySplitSpokes (pullTri (by omega) P T) := by
  rintro a b ⟨v,edge⟩ f g
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  have fa := rank_away hh P (by omega) f
  have fb := rank_away hh P (by omega) g
  apply (pull_boundary_iff (by omega) P v).mpr
  apply stand _ edge
  · change Away _ _ _ (min (P.rank a) (P.rank b))
    rcases le_total (P.rank a) (P.rank b) with le|ge
    · rwa [min_eq_left le]
    · rwa [min_eq_right ge]
  · change Away _ _ _ (max (P.rank a) (P.rank b))
    rcases le_total (P.rank a) (P.rank b) with le|ge
    · rwa [max_eq_right le]
    · rwa [max_eq_left ge]

theorem rank_turn {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (turnChord h e) = imageChord (fun x => 2*h-1-x) (imageChord P.rank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
  rw [image_ordered,image_ordered,P.opposite (by omega : a<2*h),P.opposite (by omega : b<2*h)]
theorem push_symmetric {h} (hh : 0<h) (P : RankedPolygon h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T) :
    HorizontalSymmetric (pushTri hh P T) := by
  rintro _ ⟨e,he,rfl⟩
  exact ⟨_,hs _ he,rank_turn hh P (T.valid _ he)⟩
end Polygon

namespace Reading
open Polygon
theorem symmetric_iff_horizontal {M u} (T : Triangulation M u) : Symmetric T ↔ HorizontalSymmetric T := by
  constructor
  · rintro sym ⟨a,b⟩ e
    have v := T.valid _ e
    change a<b ∧ b≤M at v
    have ed : imageChord (fun x => M-x) (a,b) = (M-b,M-a) :=
      Prod.ext (min_eq_right (by dsimp; omega)) (max_eq_left (by dsimp; omega))
    exact ed ▸ sym a b e
  · intro sym a b e
    have v := T.valid _ e
    change a<b ∧ b≤M at v
    have ed : imageChord (fun x => M-x) (a,b) = (M-b,M-a) :=
      Prod.ext (min_eq_right (by dsimp; omega)) (max_eq_left (by dsimp; omega))
    exact ed ▸ sym (a,b) e
end Reading

namespace Polygon
def Removed {M u} (T U : Triangulation M u) (e : Chord) := e∈T.edges ∧ e∉U.edges
end Polygon

namespace Reading
section
open Polygon TypeB
def mirror (M : ℕ) (e : Chord) : Chord := (M-e.2,M-e.1)
theorem mirror_back {M} {e : Chord} (he : Valid M e) : mirror M (mirror M e) = e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bm⟩ := he
  change a < b at ab
  change b≤M at bm
  apply Prod.ext <;> dsimp [mirror] <;> omega
theorem mirror_valid {M} {e : Chord} (he : Valid M e) : Valid M (mirror M e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bm⟩ := he
  change a < b at ab
  change b≤M at bm
  constructor <;> dsimp [mirror] <;> omega
theorem symm_mem {M u} {T : Triangulation M u} (sym : Symmetric T) {e : Chord}
    (h : Valid M e) : mirror M e ∈ T.edges ↔ e ∈ T.edges := by
  constructor
  · intro he
    have back := sym _ _ he
    change mirror M (mirror M e) ∈ T.edges at back
    rwa [mirror_back h] at back
  · exact sym _ _
theorem distinct_fixed_cross {M u} (anti : Anti M u) {d e : Chord} (vd : Valid M d)
    (ve : Valid M e) (fd : mirror M d=d) (fe : mirror M e=e) (ne : d≠e) : Crosses M u d e := by
  have cross {a c : ℕ} (ac : a<c) (cz : c<M-c) : Crosses M u (a,M-a) (c,M-c) := by
    let q : Quad M := ⟨a,c,M-c,M-a,ac,cz,by omega,by omega⟩
    apply (quadrilateral_crossings u q).2.2.mpr
    change u c ≠ u (M-c)
    rw [anti c (by omega) (by omega)]
    cases u c <;> decide
  obtain ⟨a,b⟩ := d; obtain ⟨c,z⟩ := e
  have eb : M-a=b := congrArg Prod.snd fd
  have ez : M-c=z := congrArg Prod.snd fe
  subst b; subst z
  rcases lt_trichotomy a c with ac|rfl|ac
  · exact cross ac ve.1
  · exact (ne rfl).elim
  · exact alternates_comm (cross ac vd.1)
theorem fixed_unique {M u} {T : Triangulation M u} (anti : Anti M u)
    {e f : Chord} (he : e ∈ T.edges) (hf : f ∈ T.edges)
    (me : mirror M e=e) (mf : mirror M f=f) : e=f :=
  by_contra fun ne=>T.compatible _ he _ hf (distinct_fixed_cross anti (T.valid _ he) (T.valid _ hf) me mf ne)
theorem change_flip {M u} {q : Quad M} {S T : Triangulation M u} {o g}
    (h : Change S T o g) (tags : Labels u q o g) : Flip q S T := by
  rcases tags with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Or.inl ⟨h.old_s,h.new_t⟩,h.rest⟩
  · exact ⟨Or.inr ⟨h.old_s,h.new_t⟩,fun e a b => h.rest e b a⟩
private theorem labels_mirror {M u} (anti : Anti M u) {q : Quad M} {a b}
    (p : Labels u q a b) : Labels u q.opposite (mirror M a) (mirror M b) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have hi := anti q.i (by omega) (by omega)
  have hj := anti q.j (by omega) (by omega)
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases ei : u q.i <;> cases ej : u q.j <;> simp [Labels,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
theorem paired_change {M u} {S W T : Triangulation M u} {o g x y : Chord}
    (b : Change S W o g) (c : Change W T x y) (no:o≠y) (ng:g≠x) :
    (∀ e, (e∈S.edges ∧ e∉T.edges) ↔ e=o ∨ e=x) ∧
      (∀ e, (e∈T.edges ∧ e∉S.edges) ↔ e=g ∨ e=y) := by
  have h:=change_iff_diff.mp b
  have k:=change_iff_diff.mp c
  constructor <;> intro e <;> grind only
private theorem change_partner {M u} {S T : Triangulation M u} (ss : Symmetric S) (st : Symmetric T) (anti : Anti M u)
    {a b} (h : ∀ e,(e∈S.edges ∧ e∉T.edges) ↔ e=a ∨ e=b) : mirror M a=b := by
  have perm {e} (z:e=a ∨ e=b) : mirror M e=a ∨ mirror M e=b := by
    obtain ⟨s,t⟩ := (h _).mpr z
    have v:=S.valid _ s
    exact (h _).mp ⟨(symm_mem ss v).mpr s,(symm_mem st v).not.mpr t⟩
  have sa:=((h _).mpr (Or.inl rfl)).1
  have sb:=((h _).mpr (Or.inr rfl)).1
  rcases perm (Or.inl rfl) with f|x
  · rcases perm (Or.inr rfl) with t|g
    · exact (congrArg (mirror M) t.symm).trans (mirror_back (S.valid _ sb))
    · exact f.trans (fixed_unique anti sa sb f g)
  · exact x

theorem pair_independent_flips {M u} (anti : Anti M u) {S W T : Triangulation M u}
    (ss : Symmetric S) (st : Symmetric T) (pers : S.edges ∩ T.edges ⊆ W.edges)
    (nt : W.edges ⊆ S.edges ∪ T.edges) {q r : Quad M} (first : Flip q S W) (second : Flip r W T) :
    Flip q.opposite W T := by
  obtain ⟨a,b,f,lab⟩:=flip_changes first
  obtain ⟨c,d,g,_⟩:=flip_changes second
  have ad : a≠d := fun e=>f.old_t (pers ⟨f.old_s,e ▸ g.new_t⟩)
  have bc : b≠c := fun e=>(nt f.new_t).elim f.new_s (e ▸ g.old_t)
  obtain ⟨o,n⟩:=paired_change f g ad bc
  apply change_flip g
  simpa only [change_partner ss st anti o,change_partner st ss anti n] using labels_mirror anti lab

end

open Polygon TypeB
def OrbitRise {M u} (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧
    (UpFlip S T ∨ ∃ (q : Quad M) (W : Triangulation M u), Flip q S W ∧ Flip q.opposite W T ∧
      UpFlip S W ∧ UpFlip W T)
theorem orbit_to_path {M u} {S T : Triangulation M u} (step : OrbitRise S T) :
    UpPath S T := by
  rcases step.2.2 with one|⟨q,W,_,_,first,second⟩
  · exact .single one
  · exact (ReflTransGen.single first).tail second
namespace AllArcs
theorem clock_symmetric {n : ℕ} {u : Coloring} (anti : Anti (2*n+1) u) (g : Grp n) :
    Symmetric ((signedClock g).tri u) :=
  fun _ _ he => symmetric_sweep_edge anti (coxeterSignedEquiv n g) he
private theorem singleOrbit {M u} {A B : Triangulation M u} (a : Symmetric A) (b : Symmetric B) (e : UpFlip A B) : OrbitRise A B := ⟨a,b,Or.inl e⟩
theorem signed_simple_orbit {n : ℕ} (g : Grp n) (i : Fin n) {u : Coloring} (anti : Anti (2*n+1) u)
    (asc : (csB n).length (g*simple i) = (csB n).length g + 1) :
    (signedClock g).tri u = (signedClock (g*simple i)).tri u ∨
    OrbitRise ((signedClock g).tri u) ((signedClock (g*simple i)).tri u) := by
  obtain ⟨T,first,second,persist,cover⟩ := signed_simple_independent g i u asc
  have s := clock_symmetric anti g
  have t := clock_symmetric anti (g*simple i)
  rcases first with same|f
  · rw [same]
    exact second.imp_right (singleOrbit (by simpa only [same] using s) t)
  rcases second with same|e
  · rw [←same]
    exact Or.inr (singleOrbit s (by simpa only [same] using t) f)
  obtain ⟨q,flip₁,up₁⟩ := f
  obtain ⟨r,flip₂,up₂⟩ := e
  have opposite := pair_independent_flips anti s t persist cover flip₁ flip₂
  exact Or.inr ⟨s,t,Or.inr ⟨q,T,flip₁,opposite,⟨q,flip₁,up₁⟩,⟨r,flip₂,up₂⟩⟩⟩
theorem weak_orbit_path {n : ℕ} (g h : Grp n) {u : Coloring} (anti : Anti (2*n+1) u) (gh : weak (csB n) g h) :
    ReflTransGen OrbitRise ((signedClock g).tri u) ((signedClock h).tri u) := by
  by_cases eq : g=h
  · subst h; exact .refl
  obtain ⟨i,asc,_,tail⟩ := first_simple_step (csB n) gh eq
  have rest := weak_orbit_path _ h anti tail
  rcases signed_simple_orbit g i anti asc with same|step
  · exact same ▸ rest
  · exact (ReflTransGen.single step).trans rest
termination_by (csB n).length h - (csB n).length g
decreasing_by unfold weak at tail; omega
end AllArcs
theorem read_comparison {n u} (anti : Anti (2*n+1) u) (T : AllArcs.HPoly (n:=n) u)
    {g : Grp n} (h : AllArcs.readTri anti T = signedRepresentation n g) (a b : Rnk n) (ab : a<b) :
    before g b a ↔ Forced T.val (b.val+1) (a.val+1) := by
  have inside (i : Rnk n) : 0 < i.val+1 ∧ i.val+1 < 2*n+1 := by have := i.isLt; omega
  have times (i : Rnk n) := (AllArcs.readTri_time anti T (inside i)).symm
  simp only [h,sweepTime_rankPerm] at times
  have cmp := canonicalTime_lt_iff T.val (inside b) (inside a)
  rw [times,times,Nat.succ_lt_succ_iff] at cmp
  exact cmp.trans ⟨fun s=>s.resolve_right (by have := succ_lt_succ ab; omega),Or.inl⟩

theorem registered_weak_iff_up_path {n} (ω : Word n) (hf : fullWord ω) {v w : Grp n}
    (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) :
    weak (csB n) v w ↔ UpPath
      (eta ω (signedRepresentation n v)) (eta ω (signedRepresentation n w)) := by
  let anti : Anti (2*n+1) (upper ω) := fun _ a b=>upper_opposite ω ⟨a,b⟩
  have cmp {g : Grp n} (hs : Coxeter.sortable ω g) :=
    let T : SignedTri ω := ⟨eta ω (signedRepresentation n g),fun _ _ => eta_centrally_symmetric ω _⟩
    read_comparison anti T (g:=g) (eta_injective_avoiding ω (readTri_avoids T)
      ((registered_sortable_iff_sweep ω hf g).mp hs) (eta_readTri T))
  constructor
  · intro h
    exact (AllArcs.weak_orbit_path v w anti h).lift' id (fun _ _ e=>orbit_to_path e)
  · intro h
    exact (weak_iff_oneLine v w).mpr (fun a b ab hb => (cmp hw a b ab).mpr
      (path_forced h (succ_lt_succ ab) ((cmp hv a b ab).mp hb)))
theorem registered_geometric_ncard (n : ℕ) (ω : Word n) (hn : ω.Nodup) (hl : ω.length = n) :
    let cs := (csB n)
    let weakLE : Grp n → Grp n → Prop :=
      fun u w => cs.length u + cs.length (u⁻¹ * w) = cs.length w
    let sortable : Grp n → Prop := fun w =>
      ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B ⊆ A) ∧
        cs.IsReduced (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) ∧
        cs.wordProd (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) = w
    {p : Grp n × Grp n |
      sortable p.1 ∧ sortable p.2 ∧ weakLE p.1 p.2 ∧
      ∀ z₁ z₂, sortable z₁ → sortable z₂ → weakLE p.1 z₁ → weakLE z₁ p.2 →
        weakLE p.1 z₂ → weakLE z₂ p.2 → weakLE z₁ z₂ ∨ weakLE z₂ z₁}.ncard = geometricCount ω := by
  apply (sortable_interval_ncard (Coxeter.sortable ω) (weak (csB n))).trans
  exact linear_interval_ncard_congr (sortableTriEquiv ω hn hl)
    (fun x y => registered_weak_iff_up_path ω (fullWord_of_nodup_length hn hl) x.property y.property)
end Reading

namespace Polygon
open Reading
private def closedSide (a b : ℕ) (s : Bool) (x : ℕ) : Prop :=
  if s then min a b ≤ x ∧ x ≤ max a b else x ≤ min a b ∨ max a b ≤ x
private theorem closedSide_swap (a b x : ℕ) (s : Bool) :
    closedSide a b s x ↔ closedSide b a s x := by simp [closedSide,min_comm,max_comm]
private theorem closedSide_turned {h a b x : ℕ} (ha : a<2*h) (hb : b<2*h) (hx : x<2*h) (s : Bool) :
    closedSide (halfTurn h a) (halfTurn h b)
      (if (a<h ↔ b<h) then s else !s) (halfTurn h x) ↔ closedSide a b s x := by
  by_cases al : a<h <;> by_cases bl : b<h <;> by_cases xl : x<h <;> cases s <;>
    simp [halfTurn,closedSide,al,bl,xl] <;> omega
private theorem bank_rank {h u} (arc : OppositeArcs h u) {a b x : ℕ}
    (ha : a<2*h) (hb : b<2*h) (hx : x<2*h) (s : Bool) :
    let B := rankedBoundary arc
    bank (2*h-1) u (B.rank a,B.rank b) s (B.rank x) ↔ closedSide a b s x := by
  let f j := position (2*h-1) u (boundaryLabel h u j)
  have leq {i j} (hi : i<2*h) (hj : j<2*h) : f i≤f j ↔ i≤j := (ordered_boundary arc).le_iff_le hi hj
  change closedSide (f a) (f b) s (f x) ↔ closedSide a b s x
  have i := leq ha hx
  have j := leq hb hx
  have k := leq hx ha
  have l := leq hx hb
  cases s <;> simp only [closedSide,if_true,if_false,reduceCtorEq] <;> omega
noncomputable def turnSide {h u} (arc : OppositeArcs h u) (e : Chord) (s : Bool) :=
  let B := rankedBoundary arc
  if (B.unrank e.1<h ↔ B.unrank e.2<h) then s else !s
theorem bank_turn {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {e : Chord} (ve : Valid (2*h-1) e) {x : ℕ} (hx : x<2*h) (s : Bool) :
    bank (2*h-1) u (mirror (2*h-1) e) (turnSide arc e s) (2*h-1-x) ↔
      bank (2*h-1) u e s x := by
  let B := rankedBoundary arc
  have va := ve.1.le.trans ve.2
  have vb := ve.2
  have ⟨ha,ea⟩ := B.unrank_spec (by omega : e.1<2*h)
  have ⟨hb,eb⟩ := B.unrank_spec (by omega : e.2<2*h)
  have ⟨hz,ez⟩ := B.unrank_spec hx
  have hturn {i} (hi : i<2*h) : halfTurn h i<2*h := by unfold halfTurn; split <;> omega
  let a := B.unrank e.1
  let b := B.unrank e.2
  let z := B.unrank x
  have key := closedSide_turned ha hb hz s
  let t := turnSide arc e s
  have L := bank_rank arc (hturn hb) (hturn ha) (hturn hz) t
  have R := bank_rank arc ha hb hz s
  change bank _ u (B.rank (halfTurn h b),B.rank (halfTurn h a)) t (B.rank (halfTurn h z)) ↔ _ at L
  change bank _ u (B.rank a,B.rank b) s (B.rank z) ↔ _ at R
  rw [B.opposite hb,B.opposite ha,B.opposite hz,eb,ea,ez] at L
  rw [ea,eb,ez] at R
  exact L.trans ((closedSide_swap _ _ _ _).trans (key.trans R.symm))
theorem RankedPolygon.unrank_opposite {h} (B : RankedPolygon h) {x} (hx : x<2*h) :
    B.unrank (2*h-1-x)=halfTurn h (B.unrank x) := by
  obtain ⟨hi,eq⟩ := B.unrank_spec hx
  have bound : halfTurn h (B.unrank x)<2*h := by unfold halfTurn; split <;> omega
  rw [←eq,B.unrank_rank hi,←B.opposite hi,B.unrank_rank bound]
namespace MarkedCentral
def diameterChord (h : ℕ) (i : Fin h) : Chord := (i.val,2*h-1-i.val)
theorem name_diameter {h} {d : Chord} (vd : Valid (2*h-1) d) (fd : mirror (2*h-1) d=d) :
    ∃! i : Fin h, diameterChord h i=d := by
  obtain ⟨a,b⟩ := d
  have ab := vd.1
  change a < b at ab
  have e : 2*h-1-a=b := congrArg Prod.snd fd
  let i : Fin h := ⟨a,by omega⟩
  exact ⟨i,Prod.ext rfl e,fun j eq => Fin.ext (congrArg Prod.fst eq)⟩
theorem turn_diameter {h u} (arc : OppositeArcs h u) (i : Fin h) (b : Bool) :
    turnSide arc (diameterChord h i) b = !b := by
  let P := rankedBoundary arc
  have ih := i.isLt
  have bh := (P.unrank_spec (by omega : i.val<2*h)).1
  change (if P.unrank i.val<h ↔ P.unrank (2*h-1-i.val)<h then b else !b) = !b
  rw [P.unrank_opposite (by omega)]
  apply if_neg
  unfold halfTurn
  split <;> omega
end MarkedCentral
end Polygon

namespace Local
section
open Polygon
instance {M u e f} : Decidable (Crosses M u e f) := by unfold Crosses Alternates; infer_instance
def rim (M : ℕ) (u : Coloring) : Finset Chord :=
  (chordList M).toFinset.filter (fun e => (chordList M).all fun f => !(decide (Crosses M u e f)))
theorem mem_rim {M u} (e : Chord) : e ∈ rim M u ↔ Boundary M u e := by
  simp [rim,Boundary,mem_chordList]
def reflected (M : ℕ) (e : Chord) : Chord := (M-e.2,M-e.1)
def orbit (M : ℕ) (central : Bool) (e : Chord) : Finset Chord :=
  if central then {e,reflected M e} else {e}
def real (M : ℕ) (u : Coloring) (central : Bool) (E : Finset Chord) : Prop :=
  (∀ e∈E, e∈chordList M) ∧ (∀ e∈E, ∀ f∈E, ¬Crosses M u e f) ∧
    (∀ e∈chordList M, e∈E ∨ ∃ f∈E, Crosses M u e f) ∧
    (∀ e∈E, orbit M central e ⊆ E)
instance {M u c E} : Decidable (real M u c E) := by unfold real; infer_instance
def model {M u c E} (h : real M u c E) : Triangulation M u where
  edges := E
  valid e he := (mem_chordList e).mp (h.1 _ he)
  compatible := h.2.1
  maximal e ve safe := (h.2.2.1 _ ((mem_chordList e).mpr ve)).resolve_right fun ⟨f,hf,hc⟩ => safe _ hf hc
def invariant {M u} (c : Bool) (T : Triangulation M u) : Prop :=
  c = true → ∀ e∈T.edges, reflected M e ∈ T.edges
theorem code_injective {M u} : Injective (@code M u) := by
  intro a b h
  have he : a.edges=b.edges := by ext e; simp only [←mem_code,h]
  cases a; cases b; congr
end

open Polygon
section
variable {M} (u : Coloring) (q : Quad M)
include u q
def old : Chord :=
  if u q.i then (q.i,q.s u) else (q.a,q.r u)
def new : Chord :=
  if u q.i then (q.a,q.r u) else (q.i,q.s u)
theorem old_cross_new : Crosses M u (old u q) (new u q) := departing_crosses_arriving q u
end
private def edgePriority (u : Coloring) (i : ℕ) : ℤ := if u i then -(i : ℤ) else i
private theorem old_lt_new {M u} (q : Quad M) :
    edgePriority u (old u q).1 < edgePriority u (new u q).1 := by
  have ai := q.ai
  cases fi : u q.i <;> cases fa : u q.a <;> simp [edgePriority,old,new,fi,fa] <;> omega
def ExchangeAt {M u} (central : Bool) (q : Quad M) (T U : Triangulation M u) : Prop :=
  (∀ e, (e∈T.edges ∧ e∉U.edges) ↔ e∈orbit M central (old u q)) ∧
  (∀ e, (e∈U.edges ∧ e∉T.edges) ↔ e∈orbit M central (new u q))
theorem exchange_named {M u} (q : Quad M) (T U : Triangulation M u) :
    EdgeStep u q T.edges U.edges ↔ ExchangeAt false q T U := by
  have cr:= old_cross_new u q
  simp only [ExchangeAt,orbit,Bool.false_eq_true,if_false,mem_singleton,←Reading.change_iff_diff]
  change (old u q∈T.edges ∧ new u q∈U.edges ∧ _) ↔ _
  refine ⟨fun ⟨a,b,f⟩=>⟨a,fun m=>U.compatible _ m _ b cr,fun m=>T.compatible _ a _ m cr,b,f⟩,
    fun h=>⟨h.old_s,h.new_t,h.rest⟩⟩
theorem ordinary_iff {M u} (T U : Triangulation M u) :
    UpFlip T U ↔ ∃ q : Quad M,ExchangeAt false q T U := by
  rw [upFlip_iff_edgeStep]
  exact exists_congr fun q=>exchange_named q T U

def encodedAt {M} (u : Coloring) (c : Bool) (q : Quad M) (E F : Finset Chord) : Prop :=
  E \ F = orbit M c (old u q) ∧ F \ E = orbit M c (new u q)
theorem exchange_iff_code {M u} (c : Bool) (q : Quad M) (T U : Triangulation M u) :
    ExchangeAt c q T U ↔ encodedAt u c q (code T) (code U) := by
  simp only [ExchangeAt,encodedAt,Finset.ext_iff,mem_sdiff,mem_code]
def quadList (M : ℕ) : List (Quad M) := (List.range (M+1)).flatMap fun a =>
  (List.range (M+1)).flatMap fun i => (List.range (M+1)).flatMap fun j =>
    (List.range (M+1)).filterMap fun c =>
      if h : a < i ∧ i < j ∧ j < c ∧ c ≤ M then some ⟨a,i,j,c,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ else none
@[simp] theorem mem_quadList {M} (q : Quad M) : q ∈ quadList M := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  simp only [quadList,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨a,by omega,i,by omega,j,by omega,c,by omega,?_⟩
  simp [ai,ij,jc,cm]
def pivots {M} (c : Bool) (q : Quad M) : Finset ℕ :=
  {q.i, if c then M-q.j else M+1+q.j}
end Local

namespace Reading
section
open Polygon Local
theorem position_inj {M : ℕ} {u : Coloring} {x y} (hx : x≤M) (hy : y≤M)
    (eq : position M u x = position M u y) : x=y := by
  unfold position at eq; split_ifs at eq <;> omega
theorem triangle_barrier {a b c x y : ℕ} (h : Alternates a c x y)
    (l : ¬Alternates a b x y) (r : ¬Alternates b c x y) : b=x ∨ b=y := by
  grind [Alternates]
def sidesPresent {M u} (T : Triangulation M u) (o g : Chord) :=
  ∀ x, (x=o.1 ∨ x=o.2) → ∀ y, (y=g.1 ∨ y=g.2) → orderedChord x y∈T.edges
theorem diagonal_choice {M u} (T : Triangulation M u) {o g : Chord}
    (vo : Valid M o) (vg : Valid M g) (sides : sidesPresent T o g) : o∈T.edges ∨ g∈T.edges := by
  by_cases mem : o∈T.edges
  · exact Or.inl mem
  right
  by_contra no
  obtain ⟨e,he,cross⟩ : ∃ e∈T.edges, Crosses M u o e := by
    by_contra! none; exact mem (T.maximal _ vo none)
  have ve := T.valid _ he
  have eq : orderedChord e.1 e.2 = e := Prod.ext (min_eq_left ve.1.le) (max_eq_right ve.1.le)
  have hit (y : ℕ) (hy : y=g.1 ∨ y=g.2) : y=e.1 ∨ y=e.2 := by
    have safe (x : ℕ) (hx : x=o.1 ∨ x=o.2) : ¬Crosses M u (x,y) e := by
      intro c
      exact T.compatible _ (sides x hx y hy) _ he (eq ▸ positioned_sorted.mpr c)
    have vs : y≤M := hy.elim (fun h => h ▸ vg.1.le.trans vg.2) (fun h => h ▸ vg.2)
    have h := triangle_barrier cross (safe _ (Or.inl rfl)) (fun h => safe _ (Or.inr rfl) (alternates_swap₁ h))
    exact h.imp (position_inj vs (ve.1.le.trans ve.2)) (position_inj vs ve.2)
  have h₁ := hit _ (Or.inl rfl)
  have h₂ := hit _ (Or.inr rfl)
  have ident : g=e := Prod.ext (by have := vg.1; have := ve.1; omega) (by have := vg.1; have := ve.1; omega)
  exact no (ident ▸ he)
theorem op_labels {M u} (anti : Anti M u) (q : Quad M) :
    old u q.opposite = mirror M (old u q) ∧ new u q.opposite = mirror M (new u q) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have hi := anti q.i (by omega) (by omega)
  have hj := anti q.j (by omega) (by omega)
  cases ei : u q.i <;> cases ej : u q.j <;> simp [old,new,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
theorem forward_change {M u} {S T : Triangulation M u} {q : Quad M}
    (f : Flip q S T) (up : UpFlip S T) : Change S T (old u q) (new u q) := by
  obtain ⟨r,h⟩:=(ordinary_iff _ _).mp up
  simp only [ExchangeAt,orbit,Bool.false_eq_true,if_false,mem_singleton,←change_iff_diff] at h
  obtain ⟨o,g,ch,labels⟩:=flip_changes f
  have co:=changed_only h ch.old_s ch.old_t
  have cg:=gained_only h ch.new_s ch.new_t
  have lt:=old_lt_new (u:=u) r
  rw [←co,←cg] at lt
  have cmp:=old_lt_new (u:=u) q
  rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases uq:u q.i <;> simp [old,new,uq] at cmp ⊢ <;>
    first | exact ch | exact (lt_asymm lt cmp).elim

theorem same_orbit {M} {e d : Chord} : e∈orbit M true d ↔ e=d ∨ e=mirror M d := by
  simp [orbit,mirror,Local.reflected]
theorem flip_frame {M u} {S T : Triangulation M u} {q : Quad M} (f : Flip q S T) {o g}
    (tags : Labels u q o g) : sidesPresent S o g := by
  have side (x y) (hx : x=q.a ∨ x=q.r u) (hy : y=q.i ∨ y=q.s u) : orderedChord x y∈S.edges := by
    have b:=q.bounds u
    have ai:=q.ai;have ij:=q.ij;have jc:=q.jc;have cm:=q.bound
    have dif : q.r u≠q.s u := by unfold Quad.r Quad.s;split_ifs <;> omega
    have valid : Valid M (orderedChord x y) := by rw [chord_valid_iff];rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega
    apply (f.commonSide valid hx hy ?_).1
    rcases le_total x y with h|h
    · exact Or.inl (Prod.ext (min_eq_left h) (max_eq_right h))
    · exact Or.inr (Prod.ext (min_eq_right h) (max_eq_left h))
  rcases tags with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun x hx y hy=>side x y hx hy
  · intro y hy x hx;simpa [orderedChord,min_comm,max_comm] using side x y hx hy

private theorem forward_labels {M} (u : Coloring) (q : Quad M) : Labels u q (old u q) (new u q) := by
  cases e:u q.i <;> simp [Labels,old,new,e]
private theorem mirror_frame {M u} {T : Triangulation M u} (symm : Symmetric T) {o g}
    (vo : Valid M o) (vg : Valid M g) (s : sidesPresent T (mirror M o) (mirror M g)) : sidesPresent T o g := by
  intro x hx y hy
  have hit {e : Chord} {z} (h : z=e.1 ∨ z=e.2) : M-z=(mirror M e).1 ∨ M-z=(mirror M e).2 :=
    h.symm.imp (congrArg _) (congrArg _)
  have h:=s _ (hit hx) _ (hit hy)
  have back := (symm_mem symm (T.valid _ h)).mpr h
  have bx : x≤M := hx.elim (fun e=>e ▸ vo.1.le.trans vo.2) (fun e=>e ▸ vo.2)
  have by' : y≤M := hy.elim (fun e=>e ▸ vg.1.le.trans vg.2) (fun e=>e ▸ vg.2)
  have eq : mirror M (orderedChord (M-x) (M-y))=orderedChord x y := by
    apply Prod.ext <;> dsimp [mirror,orderedChord] <;> omega
  exact eq ▸ back
theorem orbitRise_changes {M u} (anti : Anti M u) {S T : Triangulation M u} (step : OrbitRise S T) :
    ∃ q : Quad M, (sidesPresent S (old u q) (new u q) ∧ sidesPresent T (old u q) (new u q)) ∧ ExchangeAt true q S T := by
  obtain ⟨ss,st,up|⟨q,W,f₁,f₂,u₁,u₂⟩⟩ := step
  · obtain ⟨q,f,ori⟩ := up
    have ch := forward_change f ⟨q,f,ori⟩
    have sat {A B : Triangulation M u} (sa : Symmetric A) (sb : Symmetric B) {x}
        (d : ∀ e,(e∈A.edges ∧ e∉B.edges) ↔ e=x) (e) :
        (e∈A.edges ∧ e∉B.edges) ↔ e∈Local.orbit M true x := by
      obtain ⟨a,b⟩ := (d x).mpr rfl
      have v:=A.valid _ a
      rw [d,same_orbit,(d _).mp ⟨(symm_mem sa v).mpr a,(symm_mem sb v).not.mpr b⟩,or_self]
    exact ⟨q,⟨flip_frame f (forward_labels _ _),flip_frame f.symm (forward_labels _ _)⟩,sat ss st (change_iff_diff.mp ch).1,sat st ss (change_iff_diff.mp ch).2⟩
  · have a := forward_change f₁ u₁
    have b := forward_change f₂ u₂
    rw [(op_labels anti q).1,(op_labels anti q).2] at b
    have ng : new u q≠mirror M (old u q) := fun e=>a.new_s (e ▸ (symm_mem ss (S.valid _ a.old_s)).mpr a.old_s)
    have no : old u q≠mirror M (new u q) := fun e=>ng (((congrArg (mirror M) e).trans (mirror_back (W.valid _ a.new_t))).symm)
    obtain ⟨o,g⟩:=paired_change a b no ng
    have m:=flip_frame f₂.symm (forward_labels _ _)
    rw [(op_labels anti q).1,(op_labels anti q).2] at m
    exact ⟨q,⟨flip_frame f₁ (forward_labels _ _),mirror_frame st (S.valid _ a.old_s) (W.valid _ a.new_t) m⟩,fun e=>(o e).trans same_orbit.symm,fun e=>(g e).trans same_orbit.symm⟩

theorem orbit_face_two {M u} {S T V : Triangulation M u}
    (anti : Anti M u) (step : OrbitRise S T) (symV : Symmetric V)
    (shared : S.edges ∩ T.edges ⊆ V.edges) : V=S ∨ V=T := by
  obtain ⟨q,⟨a,b⟩,ex⟩ := orbitRise_changes anti step
  let o := old u q
  let g := new u q
  have lo : o∈S.edges ∧ o∉T.edges := (ex.1 o).mpr (same_orbit.mpr (Or.inl rfl))
  have ga : g∈T.edges ∧ g∉S.edges := (ex.2 g).mpr (same_orbit.mpr (Or.inl rfl))
  have vo := S.valid _ lo.1
  have vg := T.valid _ ga.1
  have cover : sidesPresent V o g := fun x hx y hy=>shared ⟨a _ hx _ hy,b _ hx _ hy⟩
  rcases diagonal_choice V vo vg cover with ho|hg
  · left; symm; apply Triangulation.eq_of_subset
    intro e es
    by_cases et : e∈T.edges
    · exact shared ⟨es,et⟩
    · rcases same_orbit.mp ((ex.1 e).mp ⟨es,et⟩) with rfl|rfl
      · exact ho
      · exact (symm_mem symV vo).mpr ho
  · right; symm; apply Triangulation.eq_of_subset
    intro e et
    by_cases es : e∈S.edges
    · exact shared ⟨es,et⟩
    · rcases same_orbit.mp ((ex.2 e).mp ⟨et,es⟩) with rfl|rfl
      · exact hg
      · exact (symm_mem symV vg).mpr hg
end

open Polygon Local
theorem signed_diameter {h u} (arc : OppositeArcs h u) (hh : 0<h)
    (S : Triangulation (2*h-1) u) (sym : Symmetric S) :
    ∃ d∈S.edges, mirror (2*h-1) d=d := by
  let P := rankedBoundary arc
  let C := pullTri hh P S
  have hs := pull_symmetric hh P S ((symmetric_iff_horizontal S).mp sym)
  obtain ⟨x,⟨xh,dx⟩,_⟩ := unique_diameter hh C hs
  let d := imageChord P.rank (x,x+h)
  have mem : d∈S.edges := dx.2
  refine ⟨d,mem,?_⟩
  have op := P.antipodal x xh
  have bound := P.bound x (by omega)
  change mirror _ (orderedChord (P.rank x) (P.rank (x+h))) = orderedChord (P.rank x) (P.rank (x+h))
  rw [op]
  apply Prod.ext <;> dsimp [orderedChord,mirror] <;> omega
theorem mirror_bank {h u} (hh : 0<h) (arc : OppositeArcs h u) {d e}
    (vd : Valid (2*h-1) d) (ve : Valid (2*h-1) e) (fd : mirror (2*h-1) d=d) (b : Bool) :
    @onBank (2*h-1) u d (!b) (mirror (2*h-1) e) ↔ @onBank (2*h-1) u d b e := by
  obtain ⟨i,di,_⟩ := MarkedCentral.name_diameter vd fd
  have turn : turnSide arc d b = !b := di ▸ MarkedCentral.turn_diameter arc i b
  have side (a) (ha:a<2*h) := bank_turn hh arc vd ha b
  simp only [fd,turn] at side
  have v1 := ve.1
  have v2 := ve.2
  change (bank _ u d (!b) (2*h-1-e.2) ∧ bank _ u d (!b) (2*h-1-e.1)) ↔ _
  exact (and_congr (side _ (by omega)) (side _ (by omega))).trans and_comm
theorem fixedMate {h u} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u}
    (ht : Symmetric T) {q} (ex : ExchangeAt true q S T) (fixed : mirror (2*h-1) (old u q)=old u q) :
    mirror (2*h-1) (new u q)=new u q := by
  obtain ⟨d,dt,fd⟩:=signed_diameter arc hh T ht
  have os:=(ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
  have ds : d∉S.edges := fun e=>os.2 ((fixed_unique arc.opposite e os.1 fd fixed) ▸ dt)
  have alt:=same_orbit.mp ((ex.2 _).mp ⟨dt,ds⟩)
  have v:=T.valid _ (((ex.2 _).mpr (same_orbit.mpr (Or.inl rfl))).1)
  grind only [mirror_back]
private theorem mix_halves {M u} {S T : Triangulation M u} {d} (ds : d∈S.edges) (dt : d∈T.edges) (b : Bool) :
    ∃ W : Triangulation M u, d∈W.edges ∧
      (∀ e, @onBank M u d b e → (e∈W.edges ↔ e∈T.edges)) ∧
      (∀ e, @onBank M u d (!b) e → (e∈W.edges ↔ e∈S.edges)) := by
  let D := S.valid _ ds
  have aux (X Y : Triangulation M u) (dx : d∈X.edges) (dy : d∈Y.edges) :
      ∃ W : Triangulation M u, d∈W.edges ∧
        (∀ e, @onBank M u d true e → (e∈W.edges ↔ e∈X.edges)) ∧
        (∀ e, @onBank M u d false e → (e∈W.edges ↔ e∈Y.edges)) := by
    let A := restrictCell d true X dx
    let B := restrictCell d false Y dy
    let E := cutEquiv (u:=u) d D
    let W := E.symm (A,B)
    have lr := E.apply_symm_apply (A,B)
    exact ⟨W.val,W.property,
      fun _ h => restrict_eq (dt:=W.property) (du:=dx) (congrArg Prod.fst lr) h,
      fun _ h => restrict_eq (dt:=W.property) (du:=dy) (congrArg Prod.snd lr) h⟩
  cases b
  · obtain ⟨w,dw,s,t⟩ := aux S T ds dt
    exact ⟨w,dw,t,s⟩
  · exact aux T S dt ds
private theorem change_up {M u} {S T : Triangulation M u} {q : Quad M}
    (ch : Change S T (old u q) (new u q)) : Flip q S T ∧ UpFlip S T := by
  have lab : Labels u q (old u q) (new u q) := by cases h : u q.i <;> simp [Labels,old,new,h]
  exact ⟨change_flip ch lab,(upFlip_iff_edgeStep _ _).mpr ⟨q,ch.old_s,ch.new_t,ch.rest⟩⟩
def NamedRise {M u} (q : Quad M) (S T : Triangulation M u) : Prop :=
  (Flip q S T ∧ UpFlip S T) ∨
  ∃ W, Flip q S W ∧ Flip q.opposite W T ∧ UpFlip S W ∧ UpFlip W T
section
variable {h u} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u} (hs : Symmetric S) (ht : Symmetric T)
include hh arc hs ht
theorem exchange_named {q}
    (ex : ExchangeAt true q S T) : NamedRise q S T := by
  let M := 2*h-1
  let o := old u q
  let g := new u q
  have anti : Anti M u := arc.opposite
  have lost (e) : (e∈S.edges ∧ e∉T.edges) ↔ e=o ∨ e=mirror M o := (ex.1 e).trans same_orbit
  have gain (e) : (e∈T.edges ∧ e∉S.edges) ↔ e=g ∨ e=mirror M g := (ex.2 e).trans same_orbit
  have os := (lost o).mpr (Or.inl rfl)
  have gt := (gain g).mpr (Or.inl rfl)
  have mo := (lost _).mpr (Or.inr rfl)
  have mg := (gain _).mpr (Or.inr rfl)
  have vo := S.valid _ os.1
  have vg := T.valid _ gt.1
  have mvo := S.valid _ mo.1
  have mvg := T.valid _ mg.1
  by_cases fixed : mirror M o=o
  · have fg:=fixedMate hh arc ht ex fixed
    apply Or.inl; apply change_up
    exact ⟨os.1,os.2,gt.2,gt.1,fun e eo eg => by
      constructor
      · intro s; by_contra no
        exact ((lost e).mp ⟨s,no⟩).elim eo (fun z => eo (z.trans fixed))
      · intro t; by_contra no
        exact ((gain e).mp ⟨t,no⟩).elim eg (fun z => eg (z.trans fg))⟩
  · obtain ⟨d,ds,fd⟩ := signed_diameter arc hh S hs
    have dt : d∈T.edges := by
      by_contra no
      rcases (lost d).mp ⟨ds,no⟩ with e|e
      · exact fixed (e ▸ fd)
      · have k := congrArg (mirror M) e
        rw [fd,mirror_back vo] at k
        exact fixed (e.symm.trans k)
    have vd := S.valid _ ds
    have cr : Crosses M u o g := old_cross_new u q
    obtain ⟨b,bo⟩ : ∃ b, @onBank M u d b o := by
      rcases bank_split (S.compatible _ ds _ os.1) with a|a
      · exact ⟨true,a⟩
      · exact ⟨false,a⟩
    have bg := (on_some_bank dt gt.1 b).resolve_right (fun z => opp_sides b bo z cr)
    have bmo := (mirror_bank hh arc vd vo fd b).mpr bo
    have bmg := (mirror_bank hh arc vd vg fd b).mpr bg
    obtain ⟨W,dw,wb,wb'⟩ := mix_halves ds dt b
    have sub (e) (neO : e≠o) (neG : e≠g) : e∈S.edges ↔ e∈W.edges := by
      constructor
      · intro s
        rcases on_some_bank ds s b with a|a
        ·
          grind only
        · exact (wb' e a).mpr s
      · intro w
        rcases on_some_bank dw w b with a|a
        ·
          grind only
        · exact (wb' e a).mp w
    have sub' (e) (neO : e≠mirror M o) (neG : e≠mirror M g) : e∈W.edges ↔ e∈T.edges := by
      grind
    have p : Change S W o g := ⟨os.1,(wb _ bo).not.mpr os.2,gt.2,(wb _ bg).mpr gt.1,sub⟩
    have t : Change W T (mirror M o) (mirror M g) :=
      ⟨(wb' _ bmo).mpr mo.1,mo.2,(wb' _ bmg).not.mpr mg.2,mg.1,sub'⟩
    have tags := op_labels anti q
    rw [←tags.1,←tags.2] at t
    exact Or.inr ⟨W,(change_up p).1,(change_up t).1,(change_up p).2,(change_up t).2⟩
theorem exchange_rise :
    OrbitRise S T ↔ ∃ q, ExchangeAt true q S T := by
  constructor
  · intro step
    obtain ⟨q,_,ex⟩ := orbitRise_changes arc.opposite step
    exact ⟨q,ex⟩
  · rintro ⟨q,ex⟩
    refine ⟨hs,ht,?_⟩
    rcases exchange_named hh arc hs ht ex with one|two
    · exact Or.inl one.2
    · exact Or.inr ⟨q,two⟩
end
end Reading

namespace Polygon
section
open Reading Local
section
variable {h} (hh : 0<h) (P : RankedPolygon h)
include hh P
theorem pushed_removed {T U : Half (2*h-1)} {e} (loss : Lose T U e) :
    Removed (pushTri hh P T) (pushTri hh P U) (imageChord P.rank e) := by
  refine ⟨⟨_,loss.1,rfl⟩,?_⟩
  intro mem
  have now : e∈(pullTri hh P (pushTri hh P U)).edges := ⟨T.valid _ loss.1,mem⟩
  rw [pull_push] at now
  exact loss.2 now
theorem rank_turn_mirror {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (turnChord h e) = mirror (2*h-1) (imageChord P.rank e) := by
  rw [rank_turn hh P v]
  have sorted := (image_valid_rank hh P v).1
  generalize imageChord P.rank e=c at sorted ⊢
  obtain ⟨a,b⟩ := c
  change a<b at sorted
  exact Prod.ext (min_eq_right (Nat.sub_le_sub_left sorted.le _)) (max_eq_left (Nat.sub_le_sub_left sorted.le _))
theorem pushed_removed_orbit {T U : Half (2*h-1)} (one : OneOrbit T U)
    (st : HalfTurnInvariant T) (su : HalfTurnInvariant U) {e} (loss : Lose T U e) (g : Chord) :
    Removed (pushTri hh P T) (pushTri hh P U) g ↔ g∈orbit (2*h-1) true (imageChord P.rank e) := by
  rw [same_orbit]
  constructor
  · rintro ⟨⟨f,hf,rfl⟩,no⟩
    rcases oneOrbit_pair hh one loss (show Lose T U f from ⟨hf,fun h => no ⟨_,h,rfl⟩⟩) with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (rank_turn_mirror hh P (T.valid _ loss.1))
  · rintro (rfl|rfl)
    · exact pushed_removed hh P loss
    · rw [←rank_turn_mirror hh P (T.valid _ loss.1)]
      exact pushed_removed hh P (lose_antipode hh st su loss)
end
theorem pathLift_symmetric {h j z} (lo : 2≤j) (hi : j<h) (zh : z≤h) :
    HalfTurnInvariant (pathLift lo hi z zh) := by
  grind [pathLift, leftLift_symmetric, rightLift_symmetric]
def HPivotStep {M} (u : Coloring) (p : ℕ) (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧ ∃ q, q.i=p ∧ ExchangeAt true q S T
theorem HPivotStep.anchored {h u p} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u}
    (step : HPivotStep u p S T) : Anchored p S T := by
  obtain ⟨hs,ht,q,qi,ex⟩ := step
  refine ⟨q,qi,?_⟩
  rcases exchange_named hh arc hs ht ex with one|⟨W,x,y,_,_⟩
  · exact .single one.1
  · exact .paired x y
theorem step_quad {M a p x y} (u : Coloring) (ap : a<p) (px : p<x) (py : p<y) (xm : x≤M) (ym : y≤M)
    (cross : Crosses M u (a,x) (p,y)) :
    ∃ q : Quad M, q.i=p ∧ (u p=false → old u q=(a,x) ∧ new u q=(p,y)) ∧
      (u p=true → old u q=(p,y) ∧ new u q=(a,x)) := by
  rcases lt_trichotomy x y with xy|same|yx
  · let q : Quad M := ⟨a,p,x,y,ap,px,xy,ym⟩
    have bank : u p=u x := (quadrilateral_crossings u q).2.1.mp cross
    refine ⟨q,rfl,?_,?_⟩ <;> intro flag <;> simp [old,new,Quad.r,Quad.s,q,bank,flag] <;> simp_all
  · subst y; unfold Crosses Alternates at cross; simp at cross; omega
  · let q : Quad M := ⟨a,p,y,x,ap,py,yx,xm⟩
    have bank : u p≠u y := (quadrilateral_crossings u q).2.2.mp cross
    refine ⟨q,rfl,?_,?_⟩ <;> intro flag <;> simp [old,new,Quad.r,Quad.s,q,bank,flag] <;> simp_all
theorem canonical_pivot_step {h j z} (lo : 2≤j) (hi : j<h) (zh : z<h) (P : RankedPolygon h)
    (start : P.rank 0<P.rank 1) (ax : P.rank 1<P.rank (otherEnds h j z).1)
    (ay : P.rank 1<P.rank (otherEnds h j z).2) :
    let S := pushTri (by omega) P (pathLift lo hi z (by omega))
    let T := pushTri (by omega) P (pathLift lo hi (z+1) (by omega))
    if P.upper (P.rank 1) then HPivotStep P.upper (P.rank 1) T S else HPivotStep P.upper (P.rank 1) S T := by
  dsimp only
  let a := (otherEnds h j z).1
  let b := (otherEnds h j z).2
  have bounds := other_bounds lo hi zh
  change 2≤a ∧ a<b ∧ b<2*h at bounds
  have cross := (P.cross_iff (a:=0) (b:=a) (x:=1) (y:=b) (by omega) (by omega) (by omega) (by omega)).mp (Or.inl ⟨by omega,by omega,by omega⟩)
  change P.rank 1<P.rank a at ax
  change P.rank 1<P.rank b at ay
  have xM := P.bound a (by omega)
  have yM := P.bound b (by omega)
  obtain ⟨q,qi,down,up⟩ := step_quad P.upper start ax ay (by omega) (by omega) cross
  let L := pathLift lo hi z (by omega)
  let R := pathLift lo hi (z+1) (by omega)
  have sl : HalfTurnInvariant L := pathLift_symmetric _ _ _
  have sr : HalfTurnInvariant R := pathLift_symmetric _ _ _
  have hL := (symmetric_iff_horizontal _).mpr (push_symmetric (by omega) P L sl)
  have hR := (symmetric_iff_horizontal _).mpr (push_symmetric (by omega) P R sr)
  have adj : OrbitAdjacent L R := successive_adjacent lo hi (by omega)
  have hit := path_exchanges lo hi zh
  have oldg (g) := pushed_removed_orbit (by omega) P adj.1 sl sr hit.1 g
  have newg (g) := pushed_removed_orbit (by omega) P adj.2 sr sl hit.2 g
  have e : imageChord P.rank (0,a)=(P.rank 0,P.rank a) := by
    have le := (lt_trans start ax).le
    exact Prod.ext (min_eq_left le) (max_eq_right le)
  have f : imageChord P.rank (1,b)=(P.rank 1,P.rank b) :=
    Prod.ext (min_eq_left ay.le) (max_eq_right ay.le)
  cases flag : P.upper (P.rank 1) with
  | false =>
    refine ⟨hL,hR,q,qi,?_,?_⟩
    · intro g; rw [(down flag).1,←e]; exact oldg g
    · intro g; rw [(down flag).2,←f]; exact newg g
  | true =>
    refine ⟨hR,hL,q,qi,?_,?_⟩
    · intro g; rw [(up flag).1,←f]; exact newg g
    · intro g; rw [(up flag).2,←e]; exact oldg g
end

end Polygon

namespace Polygon.Ordinary

theorem first_edge {M} (hm : 1≤M) (u : Coloring) : Boundary M u (0,1) := by
  exact (rimPattern u (by decide) hm).mpr ⟨u 1,by simp,by simp,by omega⟩

open Reading Local
def DualArcs (M : ℕ) (u v : Coloring) := ∀ x≤M, v (M-x)=!(u x)
def dualArc (M : ℕ) (u : Coloring) (x : ℕ) := !(u (M-x))
theorem dual_arcs (M) (u) : DualArcs M u (dualArc M u) := by
  intro x xm; simp [dualArc,show M-(M-x)=x by omega]
private theorem dual_position {M u v} (arc : DualArcs M u v) {x} (xm : x≤M) :
    position M v (M-x)=Cyclic.shift (2*M+2) (M+1) (position M u x) := by
  unfold position Cyclic.shift
  rw [arc x xm]
  cases u x <;> simp <;> split <;> omega
theorem dual_cross {M u v} (arc : DualArcs M u v) {e f} (ve : Valid M e) (vf : Valid M f) :
    Crosses M v (mirror M e) (mirror M f) ↔ Crosses M u e f := by
  obtain ⟨a,b⟩ := e;obtain ⟨x,y⟩ := f
  obtain ⟨ab,bm⟩ := ve; obtain ⟨xy,ym⟩ := vf
  change a<b at ab;change b≤M at bm;change x<y at xy;change y≤M at ym
  have pos (r : ℕ) (rm : r≤M) : position M u r<2*M+2 := by unfold position;split <;> omega
  have shift := (Cyclic.rot_cross (s:=M+1) (by omega) (pos a (by omega)) (pos b bm)
    (pos x (by omega)) (pos y ym)).symm.trans positioned_sorted
  change Alternates (position M v (M-b)) (position M v (M-a)) (position M v (M-y)) (position M v (M-x)) ↔ _
  rw [dual_position arc bm,dual_position arc (by omega : a≤M),dual_position arc ym,dual_position arc (by omega : x≤M)]
  exact ⟨fun z=>shift.mpr (alternates_swap₁ (alternates_swap₂ z)),fun z=>alternates_swap₁ (alternates_swap₂ (shift.mp z))⟩
end Polygon.Ordinary

namespace Local
open Polygon
def bits : List ℕ → ℕ
  | [] => 0
  | i::r => 2^i ||| bits r
@[simp] theorem bits_test (r : List ℕ) (i : ℕ) : (bits r).testBit i = true ↔ i∈r := by
  induction r with
  | nil => simp [bits]
  | cons a r ih =>
    simp only [bits,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
abbrev State := Finset Chord

structure Rule where
  lost : State
  gained : State
  label : ℕ
deriving Inhabited

def rule {M} (u : Coloring) (c : Bool) (q : Quad M) : Rule :=
  ⟨orbit M c (old u q),orbit M c (new u q),2^q.i ||| 2^(if c then M-q.j else M+1+q.j)⟩

def rules (M : ℕ) (u) (c) := (quadList M).map (rule u c)
theorem rule_label {M u c} (q : Quad M) (k : ℕ) : (rule u c q).label.testBit k = true ↔ k ∈ pivots c q := by
  grind [rule, pivots]
end Local

namespace Reading
open Polygon Local
private theorem mixed_impossible_or_fixed {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T : Triangulation (2*h-1) u} (ss : Symmetric S) (st : Symmetric T) {q : Quad (2*h-1)}
    (e : ExchangeAt true q S T) :
    (mirror (2*h-1) (old u q)=old u q ∧ mirror (2*h-1) (new u q)=new u q) ∨
      ¬Crosses (2*h-1) u (mirror (2*h-1) (old u q)) (new u q) := by
  rcases exchange_named hh arc ss st e with ⟨flip,up⟩|⟨W,f,g,first,second⟩
  · left
    have one := forward_change flip up
    have o := (e.1 _).mpr (same_orbit.mpr (Or.inr rfl))
    have n := (e.2 _).mpr (same_orbit.mpr (Or.inr rfl))
    exact ⟨changed_only one o.1 o.2,gained_only one n.2 n.1⟩
  · have a := forward_change f first
    have b := forward_change g second
    rw [(op_labels arc.opposite q).1,(op_labels arc.opposite q).2] at b
    exact Or.inr (W.compatible _ b.old_s _ a.new_t)
private theorem pivot_read {M} (u : Coloring) (q : Quad M) : pivots true q=
    {max (old u q).1 (new u q).1,M-min (old u q).2 (new u q).2} := by
  have lo:=q.ai.le;have hi:=q.jc.le
  cases a:u q.i <;> cases b:u q.j <;> simp [old,new,Quad.r,Quad.s,pivots,a,b,lo,hi]
private theorem opposite_pivots {M} (q : Quad M) : pivots true q.opposite=pivots true q := by
  have a:=q.ij;have b:=q.jc;have c:=q.bound
  ext p;simp [pivots,Quad.opposite,show M-(M-q.i)=q.i by omega,or_comm]
theorem pivot_from_changes {h u} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u}
    (ss : Symmetric S) (st : Symmetric T) {q r : Quad (2*h-1)} (a : ExchangeAt true q S T) (loss : Removed S T (old u r)) (gain : Removed T S (new u r)) :
    pivots true r=pivots true q := by
  have o:=same_orbit.mp ((a.1 _).mp loss)
  have n:=same_orbit.mp ((a.2 _).mp gain)
  have v:=T.valid _ (((a.2 _).mpr (same_orbit.mpr (Or.inl rfl))).1)
  have cross:=old_cross_new u r
  have rev:=old_cross_new u r.opposite
  rw [(op_labels arc.opposite r).1,(op_labels arc.opposite r).2] at rev
  have mate:=mirror_back v
  have mm:=mixed_impossible_or_fixed hh arc ss st a
  have ok {t : Quad (2*h-1)} (x : old u r=old u t) (y : new u r=new u t) :
      pivots true r=pivots true t := by rw [pivot_read u r,pivot_read u t,x,y]
  have both:=op_labels arc.opposite q
  have z:=opposite_pivots q
  rcases o with e|e <;> rcases n with f|f
  · exact ok e f
  · exact ok e (by grind only)
  · exact ok (by grind only) f
  · exact (ok (e.trans both.1.symm) (f.trans both.2.symm)).trans z
end Reading

namespace Polygon
section
open Reading Local
theorem spanning_push {h} (hh : 0<h) (P : RankedPolygon h) (T U : Half (2*h-1)) :
    Spanning (pushTri hh P T) (pushTri hh P U) ↔ Spanning T U := by
  constructor
  · intro sp e he hf
    exact (pull_boundary_iff hh P (T.valid _ he)).mpr (sp _ ⟨e,he,rfl⟩ ⟨e,hf,rfl⟩)
  · rintro sp _ ⟨e,he,rfl⟩ hu
    have mem : e∈(pullTri hh P (pushTri hh P U)).edges := ⟨T.valid _ he,hu⟩
    rw [pull_push] at mem
    exact (pull_boundary_iff hh P (T.valid _ he)).mp (sp _ he mem)
noncomputable abbrev hState {h j} (P : RankedPolygon h) (lo : 2≤j) (hi : j<h) (i : ℕ) (ih : i≤h) :=
  pushTri (by omega) P (pathLift lo hi i ih)
end

section
open Reading Local
theorem exchange_opposite {M u} (anti : Anti M u) {q : Quad M} {S T : Triangulation M u}
    (ex : ExchangeAt true q S T) : ExchangeAt true q.opposite S T := by
  have orient := op_labels anti q
  have a := (ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
  have b := (ex.2 _).mpr (same_orbit.mpr (Or.inl rfl))
  constructor <;> intro e
  · rw [ex.1,orient.1,same_orbit,same_orbit,mirror_back (S.valid _ a.1),or_comm]
  · rw [ex.2,orient.2,same_orbit,same_orbit,mirror_back (T.valid _ b.1),or_comm]
def FoldedPivotStep {M} (u : Coloring) (p : ℕ) (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧ ∃ q, p∈pivots true q ∧ ExchangeAt true q S T
theorem folded_step_iff {M u p} (anti : Anti M u) {S T : Triangulation M u} :
    FoldedPivotStep u p S T ↔ HPivotStep u p S T := by
  constructor
  · rintro ⟨hs,ht,q,pivot,ex⟩
    simp only [pivots,if_true,mem_insert,mem_singleton] at pivot
    rcases pivot with h|h
    · exact ⟨hs,ht,q,h.symm,ex⟩
    · exact ⟨hs,ht,q.opposite,h.symm,exchange_opposite anti ex⟩
  · rintro ⟨hs,ht,q,rfl,ex⟩
    exact ⟨hs,ht,q,by simp [pivots],ex⟩
end

open Reading Local
theorem polygon_finite (M : ℕ) (u : Coloring) : Finite (Triangulation M u) := by
  let f (T : Triangulation M u) : Set (Fin (M+1) × Fin (M+1)) := {z | (z.1.val,z.2.val)∈T.edges}
  apply Finite.of_injective f
  intro S T eq
  apply Triangulation.eq_of_subset
  rintro ⟨a,b⟩ he
  have v := S.valid _ he
  let x : Fin (M+1) := ⟨a,Nat.lt_succ_of_le (v.1.le.trans v.2)⟩
  let y : Fin (M+1) := ⟨b,Nat.lt_succ_of_le v.2⟩
  have h : (x,y)∈f S := he
  rwa [eq] at h

end Polygon

namespace Local
section
abbrev Step := ℕ × ℕ

section
open Polygon
def graphRow (R : List Rule) (V : List State) (E : State) : List Step :=
  let candidates := R.filter fun q=>decide (q.lost⊆E)
  ((List.range V.length).flatMap fun j =>
    let F := V.getD j ∅
    let d := E \ F
    let a := F \ E
    candidates.filterMap fun q=>if q.lost=d ∧ q.gained=a then some (j,q.label) else none).eraseDups

theorem mem_graphRow {R V E j label} : (j,label)∈graphRow R V E ↔
    j<V.length ∧ ∃ q∈R, E \ (V.getD j ∅)=q.lost ∧ (V.getD j ∅) \ E=q.gained ∧ q.label=label := by
  simp only [graphRow,List.mem_eraseDups,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    List.mem_filter]
  constructor
  · rintro ⟨k,hk,q,⟨hq,_⟩,h⟩
    split at h
    ·
      grind only
    · cases h
  · rintro ⟨hj,q,hq,h₁,h₂,rfl⟩
    exact ⟨j,hj,q,⟨hq,by simpa only [decide_eq_true_eq,←h₁] using Finset.sdiff_subset⟩,by rw [if_pos ⟨h₁.symm,h₂.symm⟩]⟩
def pivotSize (m : ℕ) : ℕ := if m=0 then 0 else if m &&& (m-1)=0 then 1 else 2
def pairs (n : ℕ) := (List.range n).product (List.range n)
end

section
open Polygon
def localModel (M : ℕ) (u : Coloring) (c : Bool) := { T : Triangulation M u // invariant c T }
def fromReal {M u c E} (h : real M u c E) : localModel M u c :=
  ⟨model h,by
    rintro rfl e he
    exact h.2.2.2 e he (by simp [orbit])⟩
@[simp] theorem code_fromReal {M u c E} (h : real M u c E) : code (fromReal h).val=E := by
  ext e
  exact mem_code (model h) e
def Complete (V : List State) (M : ℕ) (u : Coloring) (c : Bool) : Prop :=
  V.Nodup ∧ ∀ k, k∈V ↔ ∃ T : localModel M u c, k=code T.val

theorem complete_iff {M u c V} (h : Complete V M u c) (k : State) :
    k∈V ↔ ∃ T : localModel M u c, k=code T.val := h.2 k
theorem state_inj {M u c} : Injective (fun T : localModel M u c => code T.val) :=
  fun _ _ h=>Subtype.ext (code_injective h)
noncomputable def modelsEquiv {M u c V} (h : Complete V M u c) : localModel M u c ≃ Fin V.length :=
  (Equiv.ofInjective _ (state_inj (M:=M) (u:=u) (c:=c))).trans
    ((Equiv.subtypeEquivRight (fun k => by simpa [Set.mem_range,eq_comm] using (h.2 k).symm)).trans (List.Nodup.getEquiv V h.1).symm)
end

open Polygon
theorem index_value {M u c V} (h : Complete V M u c) (T : localModel M u c) :
    V.getD (modelsEquiv h T).val ∅ = code T.val := by
  let k := code T.val
  have hk := (complete_iff h k).mpr ⟨T,rfl⟩
  change V.getD (V.idxOf k) ∅=k
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hk)]
  apply List.idxOf_get
theorem spans_iff {M u} (T U : Triangulation M u) : Spanning T U ↔ code T ∩ code U = rim M u := by
  rw [Finset.ext_iff]; simp only [mem_inter,mem_code,mem_rim]
  have inside (A : Triangulation M u) {e} (h : Boundary M u e) := A.maximal e h.1 (fun f m=>h.2 _ (A.valid f m))
  exact ⟨fun h e=>⟨fun ⟨a,b⟩=>h e a b,fun m=>⟨inside T m,inside U m⟩⟩,fun h e a b=>(h e).mp ⟨a,b⟩⟩
theorem pivotSize_one {m} : pivotSize m=1 ↔ ∃! i, m.testBit i=true := by
  have h : pivotSize m=1 ↔ m.isPowerOfTwo := by
    rw [←Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
    unfold pivotSize
    split_ifs <;> simp_all
  rw [h]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by simp [Nat.testBit_two_pow],by intro j hj; exact (of_decide_eq_true (Nat.testBit_two_pow ▸ hj)).symm⟩
  · rintro ⟨k,hk,uniq⟩
    refine ⟨k,Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hi => by simp [(uniq i hi)],fun z => by simpa [of_decide_eq_true z] using hk⟩
end

open Polygon
def GEdge {M u c} (T U : localModel M u c) := ∃ q, ExchangeAt c q T.val U.val
end Local

namespace Polygon
open Reading
theorem turnSide_twice {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {e : Chord} (ve : Valid (2*h-1) e) (s : Bool) :
    turnSide arc (mirror (2*h-1) e) (turnSide arc e s)=s := by
  let B := rankedBoundary arc
  have va := ve.1.le.trans ve.2
  have vb := ve.2
  change (if B.unrank (2*h-1-e.2)<h ↔ B.unrank (2*h-1-e.1)<h then _ else _)=_
  rw [B.unrank_opposite (by omega),B.unrank_opposite (by omega)]
  have cmp {i : ℕ} (hi : i<2*h) : halfTurn h i<h ↔ ¬i<h := by unfold halfTurn; split <;> omega
  simp only [cmp (B.unrank_spec (by omega : e.2<2*h)).1,cmp (B.unrank_spec (by omega : e.1<2*h)).1]
  unfold turnSide
  change (if _ then (if B.unrank e.1<h ↔ B.unrank e.2<h then s else !s)
    else !(if B.unrank e.1<h ↔ B.unrank e.2<h then s else !s))=s
  split_ifs <;> simp_all
  omega
structure ArcChange (M : ℕ) (u v : Coloring) : Prop where
  inside : ∀ i, 0 < i → i < M → u i=v i
namespace ArcChange
theorem cross_iff {M u v} (D : ArcChange M u v) {e f : Chord} (ve : Valid M e) (vf : Valid M f) :
    Crosses M u e f ↔ Crosses M v e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  rw [crossingPattern u ve.1 ve.2 vf.1 vf.2,crossingPattern v ve.1 ve.2 vf.1 vf.2]
  change a<b ∧ b≤M at ve
  change x<y ∧ y≤M at vf
  apply or_congr <;> apply and_congr_right <;> intro h <;> apply and_congr_right <;> intro k <;>
    apply or_congr <;> apply and_congr_right <;> intro q <;> simp (disch := omega) only [D.inside]
end ArcChange
theorem mirror_cross {h u} (hh : 0<h) (arc : OppositeArcs h u) {e f : Chord}
    (ve : Valid (2*h-1) e) (vf : Valid (2*h-1) f) :
    Crosses (2*h-1) u (mirror (2*h-1) e) (mirror (2*h-1) f) ↔ Crosses (2*h-1) u e f := by
  have D : ArcChange (2*h-1) u (Ordinary.dualArc (2*h-1) u) :=
    ⟨fun i a b => by simp [Ordinary.dualArc,arc.opposite i a b]⟩
  exact (D.cross_iff (mirror_valid ve) (mirror_valid vf)).trans (Ordinary.dual_cross (Ordinary.dual_arcs _ _) ve vf)
structure SignedMarks {ι M u} (D : Marks ι M u) where
  conjugate : ι→ι
  invol : ∀ i, conjugate (conjugate i)=i
  chord_conj : ∀ i, D.chord (conjugate i) = mirror M (D.chord i)
  focus : ι→Bool := fun _ => false
namespace SignedMarks
section
variable {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D)
include S
noncomputable def sector
    (arc : OppositeArcs h u) (s : ι→Bool) (i : ι) : Bool :=
  turnSide arc (D.chord (S.conjugate i)) (s (S.conjugate i))
theorem sector_invol (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) : S.sector arc (S.sector arc s)=s := by
  grind [sector, S.invol, S.chord_conj, turnSide_twice, D.valid]
theorem region_iff (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) {x} (xh : x<2*h) :
    region (2*h-1) u D.chord (S.sector arc s) (2*h-1-x) ↔ region (2*h-1) u D.chord s x := by
  constructor
  · intro H i
    have tr := (bank_turn hh arc (D.valid i) xh (s i)).mp
    exact tr (by simpa only [sector,S.invol,S.chord_conj] using H (S.conjugate i))
  · intro H i
    have z := (bank_turn hh arc (D.valid (S.conjugate i)) xh (s (S.conjugate i))).mpr (H _)
    rw [← S.chord_conj,S.invol] at z
    exact z
def Coherent (arc : OppositeArcs h u)
    (X : ∀ s, D.Piece s) : Prop :=
  ∀ s e, e∈(X s).edges → mirror (2*h-1) e∈(X (S.sector arc s)).edges
end
section
variable {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include S hh arc
theorem coherent_iff (T : D.Face) : S.Coherent arc (D.equiv T) ↔ Symmetric T.val := by
  constructor
  · intro H a b edge
    have back := congrArg (fun U : D.Face => U.val.edges) (D.equiv.symm_apply_apply T)
    have inJoin : (a,b)∈(D.join (D.equiv T)).val.edges := by rw [←back] at edge; exact edge
    obtain ⟨s,he⟩ := inJoin
    exact (H s (a,b) he).1
  · intro H s e he
    have ev := T.val.valid e he.1
    have aa := ev.1.le.trans ev.2
    have bb := ev.2
    have va := (S.region_iff hh arc s (by omega : e.1<2*h)).mpr (fun i => (he.2 i).1)
    have vb := (S.region_iff hh arc s (by omega : e.2<2*h)).mpr (fun i => (he.2 i).2)
    exact ⟨H _ _ he.1,fun i => ⟨vb i,va i⟩⟩
noncomputable def fixedEquiv : {T : D.Face // Symmetric T.val} ≃ {X : ∀ s, D.Piece s // S.Coherent arc X} :=
  D.equiv.subtypeEquiv (fun T => (S.coherent_iff hh arc T).symm)
def mirrorPiece {s : ι→Bool} (A : D.Piece s) : D.Piece (S.sector arc s) where
  edges := mirror (2*h-1) '' A.edges
  valid := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨v,va,vb⟩ := A.valid _ he
    have a := v.1.le.trans v.2
    have b := v.2
    exact ⟨mirror_valid v,(S.region_iff hh arc s (by omega : e.2<2*h)).mpr vb,
      (S.region_iff hh arc s (by omega : e.1<2*h)).mpr va⟩
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact (mirror_cross hh arc (A.valid _ he).1 (A.valid _ hf).1).not.mpr (A.compatible _ he _ hf)
  maximal e v va vb safe := by
    have a := v.1.le.trans v.2
    have b := v.2
    have back (x : ℕ) (xh : x<2*h) (inCell : region (2*h-1) u D.chord (S.sector arc s) x) :
        region (2*h-1) u D.chord s (2*h-1-x) := by
      have z := (S.region_iff hh arc (S.sector arc s) xh).mpr inCell
      rwa [S.sector_invol hh arc] at z
    refine ⟨_,A.maximal (mirror _ e) (mirror_valid v) (back _ (by omega) vb) (back _ (by omega) va) ?_,mirror_back v⟩
    intro f hf c
    have moved := (mirror_cross hh arc (mirror_valid v) (A.valid _ hf).1).mpr c
    rw [mirror_back v] at moved
    exact safe _ ⟨f,hf,rfl⟩ moved
theorem coherent_pieces (X : ∀ s, D.Piece s) :
    S.Coherent arc X ↔ ∀ s, S.mirrorPiece hh arc (X s) = X (S.sector arc s) := by
  constructor
  · intro C s
    apply CellTri.ext
    ext e
    constructor
    · rintro ⟨f,hf,rfl⟩; exact C s f hf
    · intro he
      have v := ((X (S.sector arc s)).valid _ he).1
      have b := C (S.sector arc s) e he
      rw [S.sector_invol hh arc] at b
      exact ⟨_,b,mirror_back v⟩
  · rintro H s e he
    rw [← H s]
    exact ⟨e,he,rfl⟩
end
end SignedMarks
end Polygon

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u}
private theorem oriented_turn (arc : OppositeArcs h u) (q : Quad (2*h-1)) :
    departing q.opposite u = mirror (2*h-1) (departing q u) ∧
      arriving q.opposite u = mirror (2*h-1) (arriving q u) := op_labels arc.opposite q
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) {s : ι→Bool}
private theorem mirror_mem (A : D.Piece s) {e : Chord} (v : Valid (2*h-1) e) :
    e∈(S.mirrorPiece hh arc A).edges ↔ mirror (2*h-1) e∈A.edges := by
  constructor
  · rintro ⟨f,hf,rfl⟩; rwa [mirror_back (A.valid _ hf).1]
  · intro he; exact ⟨_,he,mirror_back v⟩
theorem mirrorPiece_up (A B : D.Piece s) (step : CellUp A B) :
    CellUp (S.mirrorPiece hh arc A) (S.mirrorPiece hh arc B) := by
  obtain ⟨q,dep,arr,out⟩ := step
  obtain ⟨de,ar⟩ := oriented_turn arc q
  refine ⟨q.opposite,by rw [de]; exact ⟨_,dep,rfl⟩,by rw [ar]; exact ⟨_,arr,rfl⟩,?_⟩
  intro e h₁ h₂
  by_cases v : Valid (2*h-1) e
  · rw [S.mirror_mem hh arc A v,S.mirror_mem hh arc B v]
    apply out
    · intro eq; exact h₁ ((mirror_back v).symm.trans ((congrArg (mirror _) eq).trans de.symm))
    · intro eq; exact h₂ ((mirror_back v).symm.trans ((congrArg (mirror _) eq).trans ar.symm))
  · exact ⟨fun he => False.elim (v ((S.mirrorPiece hh arc A).valid _ he).1),
      fun he => False.elim (v ((S.mirrorPiece hh arc B).valid _ he).1)⟩
theorem mirrorPiece_path {A B : D.Piece s} (p : CellPath A B) :
    CellPath (S.mirrorPiece hh arc A) (S.mirrorPiece hh arc B) :=
  ReflTransGen.lift (S.mirrorPiece hh arc) (S.mirrorPiece_up hh arc) A B p
end
variable [Finite ι]
private noncomputable def sectorKey (focus : ι→Bool) : (ι→Bool) ↪ ℕ := by
  let _ := ofFinite (ι→Bool)
  let f := (Fintype.equivFin (ι→Bool)).toEmbedding.trans Fin.valEmbedding
  exact f.trans (Equiv.swap (f focus) 0).toEmbedding
section
variable (S : SignedMarks D) (arc : OppositeArcs h u)
include S arc
def Primary (s : ι→Bool) : Prop :=
  sectorKey S.focus s ≤ sectorKey S.focus (S.sector arc s)
theorem focus_primary : S.Primary arc S.focus := by
  simp [Primary,sectorKey]
abbrev Representatives := {s : ι→Bool // S.Primary arc s}
def Factor (r : S.Representatives arc) :=
  {A : D.Piece r.val // S.sector arc r.val=r.val → ∀ e, e∈A.edges → mirror (2*h-1) e∈A.edges}
end
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include hh
private theorem primary_other 
    {s} (no : ¬S.Primary arc s) : S.Primary arc (S.sector arc s) := by
  unfold Primary at *
  rw [S.sector_invol hh arc]
  omega
private theorem equal_of_primary 
    {s} (one : S.Primary arc s) (two : S.Primary arc (S.sector arc s)) : S.sector arc s=s := by
  grind [Primary, S.sector_invol]
end
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include S hh arc
private def oppositeTo
    {s t : ι→Bool} (eq : S.sector arc s=t) (A : D.Piece s) : D.Piece t :=
  eq ▸ S.mirrorPiece hh arc A
omit [Finite ι] in
private theorem oppositeTo_edges
    {s t : ι→Bool} (eq : S.sector arc s=t) (A : D.Piece s) :
    (S.oppositeTo hh arc eq A).edges=mirror (2*h-1) '' A.edges := by cases eq; rfl
private noncomputable def fill
    (Y : ∀ r, S.Factor arc r) (s : ι→Bool) : D.Piece s := by
  exact if hs : S.Primary arc s then (Y ⟨s,hs⟩).val else
    S.oppositeTo hh arc (S.sector_invol hh arc s) (Y ⟨_,S.primary_other hh arc hs⟩).val
end
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (Y : ∀ r, S.Factor arc r)
private theorem fill_direct {s : ι→Bool} (hs : S.Primary arc s) :
    S.fill hh arc Y s = (Y ⟨s,hs⟩).val := by simp [fill,hs]
private theorem fill_other {s : ι→Bool} (hs : ¬S.Primary arc s) :
    (S.fill hh arc Y s).edges = mirror (2*h-1) '' (Y ⟨_,S.primary_other hh arc hs⟩).val.edges := by
  simp [fill,hs,oppositeTo_edges]
private theorem fill_coherent : S.Coherent arc (S.fill hh arc Y) := by
  intro s e he
  by_cases hs : S.Primary arc s
  · rw [S.fill_direct hh arc Y hs] at he
    by_cases ht : S.Primary arc (S.sector arc s)
    · have fix := S.equal_of_primary hh arc hs ht
      rw [fix,S.fill_direct hh arc Y hs]
      exact (Y ⟨s,hs⟩).property fix _ he
    · rw [S.fill_other hh arc Y ht]
      have eq : (⟨_,S.primary_other hh arc ht⟩ : S.Representatives arc)=⟨s,hs⟩ :=
        Subtype.ext (S.sector_invol hh arc s)
      rw [eq]
      exact ⟨e,he,rfl⟩
  · rw [S.fill_other hh arc Y hs] at he
    obtain ⟨f,hf,rfl⟩ := he
    rw [S.fill_direct hh arc Y (S.primary_other hh arc hs),mirror_back ((Y _).val.valid _ hf).1]
    exact hf
end
private def select (S : SignedMarks D) (arc : OppositeArcs h u)
    (X : {X : ∀ s, D.Piece s // S.Coherent arc X}) (r : S.Representatives arc) : S.Factor arc r :=
  ⟨X.val r.val,fun eq e he => Eq.mp (congrArg (fun s => mirror (2*h-1) e ∈ (X.val s).edges) eq) (X.property r.val e he)⟩
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include S hh arc
noncomputable def orbitEquiv :
    {T : D.Face // Symmetric T.val} ≃ (∀ r, S.Factor arc r) := by
  apply (S.fixedEquiv hh arc).trans
  refine ⟨S.select arc,fun Y => ⟨S.fill hh arc Y,S.fill_coherent hh arc Y⟩,?_,?_⟩
  · intro X
    apply Subtype.ext
    funext s
    by_cases hs : S.Primary arc s
    · exact S.fill_direct hh arc _ hs
    · apply CellTri.ext
      rw [S.fill_other hh arc _ hs]
      have eq := (S.coherent_pieces hh arc X.val).mp X.property (S.sector arc s)
      have edges := congrArg CellTri.edges eq
      change mirror (2*h-1) '' (X.val (S.sector arc s)).edges = (X.val (S.sector arc (S.sector arc s))).edges at edges
      rwa [S.sector_invol hh arc] at edges
  · intro Y
    funext r
    apply Subtype.ext
    exact S.fill_direct hh arc Y r.property
theorem orbit_path
    (T U : {T : D.Face // Symmetric T.val}) :
    UpPath T.val.val U.val.val ↔ ∀ r,
      CellPath ((S.orbitEquiv hh arc T r).val) ((S.orbitEquiv hh arc U r).val) := by
  rw [D.path_iff]
  constructor
  · exact fun p r => p r.val
  · intro p s
    by_cases hs : S.Primary arc s
    · exact p ⟨s,hs⟩
    · let t := S.sector arc s
      have main : CellPath (D.restrict T.val t) (D.restrict U.val t) :=
        p ⟨t,S.primary_other hh arc hs⟩
      have lifted := S.mirrorPiece_path hh arc main
      have moved (A : {T : D.Face // Symmetric T.val}) :
          S.mirrorPiece hh arc (D.restrict A.val t) = D.restrict A.val (S.sector arc t) :=
        (S.coherent_pieces hh arc (D.equiv A.val)).mp ((S.coherent_iff hh arc A.val).mpr A.property) t
      rw [moved T,moved U] at lifted
      exact Eq.mp (congrArg (fun z => CellPath (D.restrict T.val z) (D.restrict U.val z))
        (S.sector_invol hh arc s)) lifted
end
end Polygon.SignedMarks

namespace Polygon
open Reading
theorem upPath_antisymm {M u} {T U : Triangulation M u} (a : UpPath T U)
    (b : UpPath U T) : T=U :=
  Triangulation.eq_of_subset (fun _ he=>common_chord_directed a b he he)
namespace CellCoordinates
theorem vertices_of_distinct {M u V} {A B:CellTri M u V} (diff:A≠B) :
    ∃ n,(vertices M V).card=n+1 := by
  let k:=(vertices M V).card
  suffices k≠0 from ⟨k-1,by omega⟩
  intro e
  have empty (T:CellTri M u V) (a) (mem:a∈T.edges):False := by
    obtain ⟨v,_,right⟩:=T.valid a mem
    exact (Finset.card_pos.mpr ⟨a.2,mem_vertices.mpr ⟨v.2,right⟩⟩).ne' e
  exact diff (CellTri.ext (by ext a;exact iff_of_false (empty _ a) (empty _ a)))
end CellCoordinates
theorem cellPath_antisymm {M u V} {A B : CellTri M u V}
    (p : CellPath A B) (q : CellPath B A) : A=B := by
  by_contra ne
  obtain ⟨n,size⟩:=CellCoordinates.vertices_of_distinct ne
  let C:=CellCoordinates.ofVertices size
  exact ne ((C.equiv u).injective (upPath_antisymm ((C.path_iff A B).mp p) ((C.path_iff B A).mp q)))
end Polygon
theorem product_linear_iff {ι : Type*} {β : ι→Type*} (r : ∀ i, β i→β i→Prop)
    (refl : ∀ i x, r i x x) (anti : ∀ i {x y}, r i x y → r i y x → x=y) (X Y : ∀ i, β i) :
    (X,Y)∈linearIntervalPairs (fun A B => ∀ i, r i (A i) (B i)) ↔
      (∀ i, (X i,Y i)∈linearIntervalPairs (r i)) ∧ Set.Subsingleton {i | X i≠Y i} := by
  constructor
  · rintro ⟨xy,chain⟩
    have between {i} {v : β i} (a : r i (X i) v) (b : r i v (Y i)) :
        (∀ j, r j (X j) (Function.update X i v j)) ∧ (∀ j, r j (Function.update X i v j) (Y j)) := by
      constructor <;> intro j <;> by_cases e:j=i <;> subst_vars <;> simp_all [update_of_ne]
    constructor
    · intro i
      refine ⟨xy i,?_⟩
      intro v w xv vy xw wy
      rcases chain _ _ (between xv vy).1 (between xv vy).2 (between xw wy).1 (between xw wy).2 with h|h
      · exact Or.inl (by simpa using h i)
      · exact Or.inr (by simpa using h i)
    · intro i hi j hj
      change X i≠Y i at hi
      change X j≠Y j at hj
      by_contra diff
      have pi := between (xy i) (refl i (Y i))
      have pj := between (xy j) (refl j (Y j))
      rcases chain _ _ pi.1 pi.2 pj.1 pj.2 with a|b
      · exact hi (anti i (xy i) (by simpa [update_of_ne diff] using a i))
      · exact hj (anti j (xy j) (by simpa [update_of_ne (Ne.symm diff)] using b j))
  · rintro ⟨localChain,unique⟩
    refine ⟨fun i=>(localChain i).1,?_⟩
    intro F G xf fy xg gy
    by_contra! bad
    obtain ⟨i,hi⟩:=bad.1;obtain ⟨j,hj⟩:=bad.2
    have diff {i} {a b : β i} (xa : r i (X i) a) (ay : r i a (Y i)) (xb : r i (X i) b) (ab : ¬r i a b) : X i≠Y i := by
      intro e;exact ab ((anti i xa (e ▸ ay)) ▸ xb)
    obtain rfl : i=j := unique (diff (xf i) (fy i) (xg i) hi) (diff (xg j) (gy j) (xf j) hj)
    exact ((localChain i).2 _ _ (xf i) (fy i) (xg i) (gy i)).elim hi hj
namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
abbrev Whole (M : ℕ) (u : Coloring) := {T : Triangulation M u // Symmetric T}
abbrev InFace (D : Marks ι (2*h-1) u) := {T : D.Face // Symmetric T.val}
def ambient {M u} (T U : Whole M u) : Prop := UpPath T.val U.val
def wholeOfFace (T : InFace D) : Whole (2*h-1) u := ⟨T.val.val,T.property⟩
omit [Finite ι] in
theorem common_face_linear (T U : InFace D) :
    (wholeOfFace T,wholeOfFace U)∈linearIntervalPairs ambient ↔
      (T,U)∈linearIntervalPairs (fun A B : InFace D => ambient (wholeOfFace A) (wholeOfFace B)) := by
  constructor
  · rintro ⟨a,chain⟩
    exact ⟨a,fun x y => chain (wholeOfFace x) (wholeOfFace y)⟩
  · rintro ⟨a,chain⟩
    refine ⟨a,?_⟩
    intro x y tx xu ty yu
    let lift (V : Whole (2*h-1) u) (p : ambient (wholeOfFace T) V) (q : ambient V (wholeOfFace U)) :
        InFace D := ⟨⟨V.val,fun i => common_chord_directed p q (T.val.property i) (U.val.property i)⟩,V.property⟩
    exact chain (lift x tx xu) (lift y ty yu) tx xu ty yu
def factorOrder (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc)
    (X Y : S.Factor arc r) := CellPath X.val Y.val
theorem chain_iff (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (T U : InFace D) :
    let E := S.orbitEquiv hh arc
    (wholeOfFace T,wholeOfFace U)∈linearIntervalPairs ambient ↔
    (∀ r, (E T r,E U r)∈linearIntervalPairs (S.factorOrder arc r)) ∧
      Set.Subsingleton {r | E T r≠E U r} := by
  dsimp only
  rw [common_face_linear T U]
  exact (linear_interval_equiv (r:=fun A B : InFace D => ambient (wholeOfFace A) (wholeOfFace B))
      (s:=fun (X Y : ∀ r : S.Representatives arc, S.Factor arc r) => ∀ r, S.factorOrder arc r (X r) (Y r)) (S.orbitEquiv hh arc) (S.orbit_path hh arc) T U).trans
    (product_linear_iff (S.factorOrder arc) (fun _ _ => .refl)
      (fun _ _ _ a b => Subtype.ext (cellPath_antisymm a b)) _ _)
end Polygon.SignedMarks

namespace Polygon
section
open Reading
abbrev Common {M u} (T U : Triangulation M u) := {e : Chord // e∈T.edges ∧ e∈U.edges}
instance {M u} (T U : Triangulation M u) : Finite (Common T U) := by
  let f (e : Common T U) : Fin (M+1) × Fin (M+1) :=
    let v := T.valid _ e.property.1
    (⟨e.val.1,Nat.lt_succ_of_le (v.1.le.trans v.2)⟩,⟨e.val.2,Nat.lt_succ_of_le v.2⟩)
  apply Finite.of_injective f
  intro e d eq
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) eq) (congrArg (fun z => z.2.val) eq))
section
variable {M u} (T U : Triangulation M u)
include T U
def commonMarks : Marks (Common T U) M u where
  chord := Subtype.val
  valid i := T.valid i.val i.property.1
  compatible i j := T.compatible i.val i.property.1 j.val j.property.1
def commonLeft : (commonMarks T U).Face := ⟨T,fun i => i.property.1⟩
def commonRight : (commonMarks T U).Face := ⟨U,fun i => i.property.2⟩
theorem common_spanning (s : Common T U→Bool) {m : ℕ}
    (C : CellCoordinates M (region M u (commonMarks T U).chord s) m) :
    Spanning (C.restrict ((commonMarks T U).restrict (commonLeft T U) s))
      (C.restrict ((commonMarks T U).restrict (commonRight T U) s)) := by
  rintro e ⟨ve,te,_⟩ ⟨_,ue,_⟩
  let i : Common T U := ⟨CellCoordinates.mapPair C.label e,te,ue⟩
  refine ⟨ve,?_⟩
  intro d vd cross
  have both := C.valid_label vd
  have impossible := cut_safe (d:=(commonMarks T U).chord i) (s i)
    (e:=CellCoordinates.mapPair C.label d) ⟨both.2.1 i,both.2.2 i⟩
  exact impossible ((C.map_cross_iff u ve vd).mpr cross)
end
section
variable {M u} (T U : SignedMarks.Whole M u)
include T U
def commonSymmetry : SignedMarks (commonMarks T.val U.val) where
  conjugate i := ⟨mirror M i.val,T.property _ _ i.property.1,U.property _ _ i.property.2⟩
  invol i := Subtype.ext (mirror_back (T.val.valid _ i.property.1))
  chord_conj _ := rfl
def commonSignedLeft :
    {W : (commonMarks T.val U.val).Face // Symmetric W.val} := ⟨commonLeft T.val U.val,T.property⟩
def commonSignedRight :
    {W : (commonMarks T.val U.val).Face // Symmetric W.val} := ⟨commonRight T.val U.val,U.property⟩
end
end

section
open Reading
namespace ArcChange
section
variable {M u v} (D : ArcChange M u v)
include D
def move (T : Triangulation M u) : Triangulation M v where
  edges := T.edges
  valid := T.valid
  compatible e he f hf := (D.cross_iff (T.valid e he) (T.valid f hf)).not.mp (T.compatible _ he _ hf)
  maximal e ve safe := T.maximal e ve (fun _ hf => (D.cross_iff ve (T.valid _ hf)).not.mpr (safe _ hf))
def equiv : Triangulation M u ≃ Triangulation M v where
  toFun := D.move
  invFun := (⟨fun i lo hi => (D.inside i lo hi).symm⟩ : ArcChange M v u).move
  left_inv _ := rfl
  right_inv _ := rfl
theorem flip_iff (T U : Triangulation M u) :
    UpFlip T U ↔ UpFlip (D.move T) (D.move U) := by
  rw [upFlip_iff_edgeStep,upFlip_iff_edgeStep]
  apply exists_congr
  intro q
  have a := q.ai; have i := q.ij; have j := q.jc; have c := q.bound
  have hi := D.inside q.i (by omega) (by omega)
  have hj := D.inside q.j (by omega) (by omega)
  simp only [EdgeStep,departing,arriving,Quad.r,Quad.s,hi,hj,move]
theorem path_iff (T U : Triangulation M u) :
    UpPath T U ↔ UpPath (D.move T) (D.move U) := by
  constructor
  · exact ReflTransGen.lift D.move (fun X Y => (D.flip_iff X Y).mp) T U
  · let B : ArcChange M v u := ⟨fun i lo hi => (D.inside i lo hi).symm⟩
    exact ReflTransGen.lift B.move (fun X Y => (B.flip_iff X Y).mp) (D.move T) (D.move U)
end
end ArcChange
namespace CellCoordinates
theorem opposite_label {M V m} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) {i : ℕ} (hi : i  ≤  m) :
    C.label (m-i)=M-C.label i := by
  let f (k : Fin (m+1)) : Fin (m+1) :=
    let t := C.valid (m-k.val) (sub_le ..)
    ⟨C.index (M-C.label (m-k)),Nat.lt_succ_of_le (C.bound _ (sub_le ..) (stable _ t.1 t.2))⟩
  have mono : StrictMono f := by
    intro j k jk
    have jh := j.isLt
    have kh := k.isLt
    have ord : j.val < k.val := jk
    have g := C.monotone (m-k.val) (m-j.val) (by omega) (sub_le ..)
    have h₁ := C.valid (m-k.val) (sub_le ..)
    have h₂ := C.valid (m-j.val) (sub_le ..)
    exact C.index_lt (by omega : M-C.label (m-j.val) < M-C.label (m-k.val)) (sub_le ..)
      (stable _ h₂.1 h₂.2) (stable _ h₁.1 h₁.2)
  have key := congrArg Fin.val (congrFun mono.eq_id ⟨i,Nat.lt_succ_of_le hi⟩)
  change C.index (M-C.label (m-i))=i at key
  have hv := C.valid (m-i) (sub_le ..)
  have hi' := C.valid i hi
  have restore := C.rightInv (M-C.label (m-i)) (sub_le ..) (stable _ hv.1 hv.2)
  rw [key] at restore
  omega
theorem central_size {h V m} (hh : 0 < h) (C : CellCoordinates (2*h-1) V m)
    (stable : ∀ x, x ≤ 2*h-1 → V x → V (2*h-1-x)) : ∃ k>0, m=2*k-1 := by
  have opp := C.opposite_label stable (i:=m/2) (by omega)
  have valid := (C.valid (m/2) (by omega)).1
  by_cases even : m%2=0
  · rw [show m-m/2=m/2 by omega] at opp
    omega
  · exact ⟨(m+1)/2,by omega,by omega⟩
def normalizeArc (m : ℕ) (v : Coloring) (i : ℕ) : Bool :=
  if i=0 ∨ m ≤ i then false else v i
theorem normalize_change (m : ℕ) (v : Coloring) : ArcChange m v (normalizeArc m v) :=
  ⟨fun i lo hi => by simp [normalizeArc,show ¬(i=0 ∨ m ≤ i) by omega]⟩
theorem induced_arcs {h V k u} (arc : OppositeArcs h u) (C : CellCoordinates (2*h-1) V (2*k-1))
    (stable : ∀ x, x ≤ 2*h-1 → V x → V (2*h-1-x)) :
    OppositeArcs k (normalizeArc (2*k-1) (u ∘ C.label)) := by
  refine ⟨by simp [normalizeArc],by simp [normalizeArc],?_⟩
  intro x lo hi
  have lower := C.monotone 0 x lo hi.le
  have upper := C.monotone x (2*k-1) hi le_rfl
  have bound := (C.valid (2*k-1) le_rfl).1
  have flip := arc.opposite (C.label x) (by omega) (by omega)
  have both := C.opposite_label stable hi.le
  simp only [normalizeArc,if_neg (show ¬(x=0 ∨ 2*k-1 ≤ x) by omega),
    if_neg (show ¬(2*k-1-x=0 ∨ 2*k-1 ≤ 2*k-1-x) by omega),Function.comp_apply,both,flip]
theorem mapPair_opposite {M V m} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) {e} (ve : Valid m e) :
    mapPair C.label (mirror m e)=mirror M (mapPair C.label e) :=
  Prod.ext (C.opposite_label stable ve.2) (C.opposite_label stable (ve.1.le.trans ve.2))
theorem symmetric_iff {M V m u} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) (A : CellTri M u V) :
    (∀ e, e∈A.edges → mirror M e∈A.edges) ↔ Symmetric (C.restrict A) := by
  constructor
  · rintro sym a b ⟨ve,he⟩
    refine ⟨mirror_valid ve,?_⟩
    change mapPair C.label (mirror m (a,b))∈A.edges
    rw [C.mapPair_opposite stable ve]
    exact sym _ he
  · intro sym e he
    obtain ⟨v,v₁,v₂⟩ := A.valid _ he
    let f := mapPair C.index e
    have vf := C.valid_index v v₁ v₂
    have back := C.remap v v₁ v₂
    have mem : f∈(C.restrict A).edges := ⟨vf,by rwa [back]⟩
    have out := (sym f.1 f.2 mem).2
    change mapPair C.label (mirror m f) ∈ A.edges at out
    rwa [C.mapPair_opposite stable vf,back] at out
end CellCoordinates
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u}
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include hh
theorem fixed_stable {s : ι→Bool}
    (eq : S.sector arc s=s) {x : ℕ} (xm : x≤2*h-1) (v : region (2*h-1) u D.chord s x) :
    region (2*h-1) u D.chord s (2*h-1-x) := by
  have r := (S.region_iff hh arc s (by omega : x<2*h)).mpr v
  rwa [eq] at r
end
variable [Finite ι]
section
variable (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) (ne : S.sector arc r.val≠r.val) {m : ℕ} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
include S arc r ne C
noncomputable def ordinaryFactorEquiv :
    S.Factor arc r ≃ Triangulation m (CellCoordinates.normalizeArc m (u ∘ C.label)) := by
  apply Equiv.trans _ ((C.equiv u).trans (CellCoordinates.normalize_change m (u ∘ C.label)).equiv)
  exact ⟨Subtype.val,fun A => ⟨A,fun h => (ne h).elim⟩,fun _ => rfl,fun _ => rfl⟩
theorem ordinary_factor_path (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ UpPath (S.ordinaryFactorEquiv arc r ne C A)
      (S.ordinaryFactorEquiv arc r ne C B) :=
  (C.path_iff A.val B.val).trans ((CellCoordinates.normalize_change m (u ∘ C.label)).path_iff _ _)
end
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (r : S.Representatives arc) (fix : S.sector arc r.val=r.val) {m : ℕ} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
include S hh arc r fix C
noncomputable def centralFactorEquiv :
    S.Factor arc r ≃ Whole m (CellCoordinates.normalizeArc m (u ∘ C.label)) := by
  let ch := CellCoordinates.normalize_change m (u ∘ C.label)
  apply ((C.equiv u).trans ch.equiv).subtypeEquiv
  intro A
  have vert := C.symmetric_iff (fun _ => S.fixed_stable hh arc fix) A
  exact ⟨fun good => vert.mp (good fix),fun good _ => vert.mpr good⟩
theorem central_factor_path (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ ambient (S.centralFactorEquiv hh arc r fix C A)
      (S.centralFactorEquiv hh arc r fix C B) :=
  (C.path_iff A.val B.val).trans ((CellCoordinates.normalize_change m (u ∘ C.label)).path_iff _ _)
end
end SignedMarks
end

section
open Local Reading
namespace BoundaryCoordinates
variable {M : ℕ} {u : Coloring} (P : BoundaryCoordinates M u)
section
variable {e} (v : Valid M e)
include v
theorem rv : Valid M (imageChord P.rank e) := image_valid_of_inverse _ _ v P.bound P.left
theorem uv : Valid M (imageChord P.unrank e) := image_valid_of_inverse _ _ v P.ubound P.right
theorem back : imageChord P.unrank (imageChord P.rank e)=e := image_undo _ _ v P.left
theorem fwd : imageChord P.rank (imageChord P.unrank e)=e := image_undo _ _ v P.right
end
theorem cross {e f} (ve : Valid M e) (vf : Valid M f) :
    Crosses M lowerSide (imageChord P.rank e) (imageChord P.rank f) ↔ Crosses M u e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  change Alternates (min _ _) (max _ _) (min _ _) (max _ _) ↔ _
  rw [sorted_alt]
  have aM := ve.1.le.trans ve.2; have bM := ve.2
  have xM := vf.1.le.trans vf.2; have yM := vf.2
  change a≤M at aM; change b≤M at bM; change x≤M at xM; change y≤M at yM
  simp only [Crosses,Alternates,P.lt_iff _ _ aM xM,P.lt_iff _ _ aM yM,P.lt_iff _ _ bM xM,P.lt_iff _ _ bM yM,
    P.lt_iff _ _ xM aM,P.lt_iff _ _ yM aM,P.lt_iff _ _ xM bM,P.lt_iff _ _ yM bM]
def cyclic (T : Triangulation M u) : Half M :=
  T.relabel (imageChord P.rank) (fun v => P.rv v) (fun v => ⟨_,P.uv v,P.fwd v⟩)
    (fun ve vf => P.cross ve vf)
theorem boundary_iff {e} (v : Valid M e) :
    Boundary M u e ↔ Boundary M lowerSide (imageChord P.rank e) := by
  refine ⟨fun b => ⟨P.rv v,?_⟩,fun b => ⟨v,?_⟩⟩
  · intro f vf; rw [←P.fwd vf]
    exact (P.cross v (P.uv vf)).not.mpr (b.2 _ (P.uv vf))
  · intro f vf; exact (P.cross v vf).not.mp (b.2 _ (P.rv vf))
theorem card_eq (T : Triangulation M u) :
    (code (P.cyclic T)).card=(code T).card := by
  have e : code (P.cyclic T)=(code T).image (imageChord P.rank) := by
    ext f; simp only [mem_code,mem_image]
    rfl
  rw [e,Finset.card_image_of_injOn]
  intro a m b k eq
  have aa := P.back (T.valid a ((mem_code T _).mp m))
  have bb := P.back (T.valid b ((mem_code T _).mp k))
  exact aa.symm.trans ((congrArg _ eq).trans bb)
include P in
theorem rim_eq : (rim M lowerSide).card=(rim M u).card := by
  have e : rim M lowerSide=(rim M u).image (imageChord P.rank) := by
    ext f; simp only [mem_image,mem_rim]
    constructor
    · intro b; exact ⟨_,(P.boundary_iff (P.uv b.1)).mpr ((P.fwd b.1).symm ▸ b),P.fwd b.1⟩
    · rintro ⟨e,b,rfl⟩; exact (P.boundary_iff b.1).mp b
  rw [e,Finset.card_image_of_injOn]
  intro a m b k eq
  have aa := P.back ((mem_rim a).mp m).1
  have bb := P.back ((mem_rim b).mp k).1
  exact aa.symm.trans ((congrArg _ eq).trans bb)
end BoundaryCoordinates
theorem decorated_card {m u} (T : Triangulation (m+1) u) : (code T).card=2*m+1 :=
  (BoundaryCoordinates.card_eq (boundaryCoordinates _ _) T).symm.trans (cyclic_edge_card _ _)
theorem rim_card {M : ℕ} (u : Coloring) (hm : 2≤M) : (rim M u).card=M+1 := by
  rw [←BoundaryCoordinates.rim_eq (boundaryCoordinates M u)]
  apply chain_spokes M M 1 hm
  intro a b
  rw [mem_rim]
  constructor
  · intro h
    have j := (cyclic_boundary h.1.1 h.1.2).mp h
    have v:=h.1; change a<b ∧ b≤M at v;omega
  · intro h
    exact (cyclic_boundary (by omega) (by omega)).mpr (by omega)
theorem rim_in_code {M u} (T : Triangulation M u) : rim M u ⊆ code T := by
  intro e he
  obtain ⟨v,b⟩ := (mem_rim e).mp he
  exact (mem_code T e).mpr (T.maximal e v (fun f hf=>b f (T.valid f hf)))
theorem internal_card (k : ℕ) (u : Coloring) (T : Triangulation (k+2) u) :
    (code T \ rim (k+2) u).card=k := by
  rw [Finset.card_sdiff_of_subset (rim_in_code T),decorated_card,rim_card _ (by omega)]
  omega
end

section
open Reading Local
theorem loss_triangle (A B C : Finset Chord) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro e h; rcases mem_sdiff.mp h with ⟨a,c⟩
    by_cases b : e∈B
    · exact Finset.mem_union_right _ (mem_sdiff.mpr ⟨b,c⟩)
    · exact Finset.mem_union_left _ (mem_sdiff.mpr ⟨a,b⟩)
  exact (card_le_card sub).trans (Finset.card_union_le ..)
theorem path_loss {α : Type*} (E : α→Finset Chord) (p : ℕ→α) (m cap : ℕ)
    (hs : ∀ i < m, (E (p i) \ E (p (i+1))).card≤cap) :
    (E (p 0) \ E (p m)).card ≤ cap*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have pre := ih (fun i hi => hs i (by omega))
    exact (loss_triangle _ (E (p m)) _).trans (by rw [Nat.mul_succ]; exact Nat.add_le_add pre (hs _ (by omega)))
theorem signed_loss {M u} {S T : Triangulation M u} (a : Anti M u) (f : OrbitRise S T) :
    (code S \ code T).card≤2 := by
  obtain ⟨q,_,ex⟩ := orbitRise_changes a f
  have eq := ((exchange_iff_code true q S T).mp ex).1
  rw [eq]; exact Finset.card_le_two
end

open Reading Local
end Polygon

namespace Reading.AllArcs
open TypeB Polygon
section
variable {n : ℕ} {u : Coloring} (anti : Anti (2*n+1) u)
include anti
private theorem realize (T : @HPoly n u) :
    ∃ g : Grp n, (signedClock g).tri u=T.val ∧
      ∀ (a b : Rnk n), a<b → (before g b a ↔ Forced T.val (b.val+1) (a.val+1)) := by
  obtain ⟨g,eg⟩ := (coxeterSignedEquiv n).surjective (AllArcs.readTri anti T)
  refine ⟨g,?_, read_comparison anti T eg.symm⟩
  simpa only [signedClock,Clock.tri,eg] using read_sweeps_all anti T

theorem ofAnti 
    {T U : Triangulation (2*n+1) u} (symT : Symmetric T) (symU : Symmetric U) :
    UpPath T U ↔ ReflTransGen OrbitRise T U := by
  constructor
  · intro path
    obtain ⟨g,gs,gi⟩ := realize anti ⟨T,symT⟩
    obtain ⟨w,ws,wi⟩ := realize anti ⟨U,symU⟩
    have weak : weak (csB n) g w := (weak_iff_oneLine g w).mpr (by
      intro a b ab hinv
      exact (wi a b ab).mpr (path_forced path (succ_lt_succ ab) ((gi a b ab).mp hinv)))
    simpa only [gs,ws] using weak_orbit_path g w anti weak
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact (ih step.1).trans (orbit_to_path step)
end
theorem ambient_orbit_iff {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {T U : Triangulation (2*h-1) u} (symT : Symmetric T) (symU : Symmetric U) :
    UpPath T U ↔ ReflTransGen OrbitRise T U := by
  have transfer {M : ℕ} (same : M=2*(h-1)+1) (anti : Anti M u)
      {A B : Triangulation M u} (a : Symmetric A) (b : Symmetric B) :
      UpPath A B ↔ ReflTransGen OrbitRise A B := by
    subst M; exact ofAnti anti a b
  exact transfer (by omega) arc.opposite symT symU
end Reading.AllArcs

namespace Polygon
open Reading
abbrev ordinaryPO (M : ℕ) (u : Coloring) : PartialOrder (Triangulation M u) where
  le := UpPath
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ := upPath_antisymm
abbrev symmetricPO (M : ℕ) (u : Coloring) : PartialOrder (SignedMarks.Whole M u) where
  le := SignedMarks.ambient
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ l r := Subtype.ext (upPath_antisymm l r)
theorem ordinary_face_two {M u} {S T V : Triangulation M u} {q : Quad M} (f : Flip q S T)
    (shared : S.edges∩T.edges⊆V.edges) : V=S ∨ V=T := by
  obtain ⟨o,g,ch,tags⟩:=flip_changes f
  have present : sidesPresent V o g := fun x hx y hy=>shared ⟨flip_frame f tags x hx y hy,flip_frame f.symm tags x hx y hy⟩
  rcases diagonal_choice V (S.valid _ ch.old_s) (T.valid _ ch.new_t) present with a|b
  · left;symm;apply Triangulation.eq_of_subset
    intro e es
    by_cases et:e∈T.edges
    · exact shared ⟨es,et⟩
    · exact changed_only ch es et ▸ a
  · right;symm;apply Triangulation.eq_of_subset
    intro e et
    by_cases es:e∈S.edges
    · exact shared ⟨es,et⟩
    · exact gained_only ch es et ▸ b

private theorem cover_step {α : Type*} [PartialOrder α] (r : α→α→Prop) {x y : α}
    (first : x<y → ∃ z, r x z ∧ z≤y) (strict : ∀ z, r x z→x<z)
    (short : r x y → ∀ z, x<z → z<y → False) : x ⋖ y ↔ r x y := by
  refine ⟨fun c=>?_,fun st=>⟨strict _ st,fun {_}=>short st _⟩⟩
  obtain ⟨z,s,le⟩:=first c.1
  obtain rfl : z=y := by by_contra ne;exact c.2 (strict _ s) (lt_of_le_of_ne le ne)
  exact s
theorem ordinary_cover_iff {M u} (S T : Triangulation M u) :
    letI := ordinaryPO M u
    S ⋖ T ↔ UpFlip S T := by
  letI := ordinaryPO M u
  apply cover_step UpFlip
  · intro h;exact h.le.cases_head.resolve_left h.ne
  · intro Z f
    apply lt_of_le_of_ne (ReflTransGen.single f)
    rintro rfl
    obtain ⟨q,g,_⟩:=f;obtain ⟨_,_,c,_⟩:=flip_changes g
    exact c.old_t c.old_s
  · rintro ⟨q,f,_⟩ V sv vt
    exact (ordinary_face_two f (fun _ h=>common_chord_directed sv.le vt.le h.1 h.2)).elim (fun e=>sv.ne e.symm) vt.ne
theorem symmetric_cover_iff {h u} (hh : 0<h) (arc : OppositeArcs h u) (S T : SignedMarks.Whole (2*h-1) u) :
    letI := symmetricPO (2*h-1) u
    S ⋖ T ↔ OrbitRise S.val T.val := by
  letI := symmetricPO (2*h-1) u
  apply cover_step (fun A B : SignedMarks.Whole (2*h-1) u=>OrbitRise A.val B.val)
  · intro lt
    have path:=(AllArcs.ambient_orbit_iff hh arc S.property T.property).mp lt.le
    obtain ⟨W,st,rest⟩:=path.cases_head.resolve_left (fun e=>lt.ne (Subtype.ext e))
    exact ⟨⟨W,st.2.1⟩,st,(AllArcs.ambient_orbit_iff hh arc st.2.1 T.property).mpr rest⟩
  · intro Z st
    apply lt_of_le_of_ne (show S≤Z from orbit_to_path st)
    rintro rfl
    obtain ⟨q,ex⟩:=(exchange_rise hh arc S.property S.property).mp st
    have bad:=(ex.1 _).mpr (same_orbit.mpr (Or.inl rfl));exact bad.2 bad.1
  · intro st V sv vt
    exact (orbit_face_two arc.opposite st V.property (fun _ b=>common_chord_directed sv.le vt.le b.1 b.2)).elim
      (fun e=>sv.ne (Subtype.ext e.symm)) (fun e=>vt.ne (Subtype.ext e))
end Polygon

namespace Polygon.MarkedCounts
section
open Local CellCoordinates
def internalChords (n : ℕ) (u : Coloring) : Finset Chord :=
  (chordList (n+2)).toFinset \ rim (n+2) u
abbrev CyclicDiagonal (n : ℕ) :=
  {d : Chord // d.1+2 ≤ d.2 ∧ d.2 ≤ n+2 ∧ d.2-d.1 ≤ n+1}
private theorem cyclic_internal {n} (d : Chord) (v : Valid (n+2) d) :
    ¬ Boundary (n+2) lowerSide d ↔
      d.1+2 ≤ d.2 ∧ d.2 ≤ n+2 ∧ d.2-d.1 ≤ n+1 := by
  rcases d with ⟨x,y⟩
  change x<y ∧ y≤n+2 at v
  rw [cyclic_boundary v.1 v.2]
  dsimp
  omega
private theorem internal_iff {n u} (d : Chord) :
    d ∈ internalChords n u ↔ Valid (n+2) d ∧ ¬ Boundary (n+2) u d := by
  simp only [internalChords,mem_sdiff,mem_toFinset,mem_chordList,mem_rim]
def chordPositionEquiv {n u} (P : BoundaryCoordinates (n+2) u) :
    ↥(internalChords n u) ≃ CyclicDiagonal n where
  toFun d := by
    have h := (internal_iff _).mp d.property
    exact ⟨imageChord P.rank d.val,(cyclic_internal _ (P.rv h.1)).mp ((P.boundary_iff h.1).not.mp h.2)⟩
  invFun e := by
    have v : Valid (n+2) e.val := ⟨by have := e.property.1; omega,e.property.2.1⟩
    have v' := P.uv v
    refine ⟨imageChord P.unrank e.val,(internal_iff _).mpr ⟨v',?_⟩⟩
    intro bd
    have bad := (P.boundary_iff v').mp bd
    rw [P.fwd v] at bad
    exact (cyclic_internal _ v).mpr e.property bad
  left_inv d := Subtype.ext (P.back ((internal_iff _).mp d.property).1)
  right_inv e := Subtype.ext (P.fwd (show Valid (n+2) e.val from
    ⟨by have := e.property.1; omega,e.property.2.1⟩))
def activeRank {n} (d : CyclicDiagonal n) (b : Bool) : Fin n :=
  if b then ⟨d.val.2-d.val.1-2,by have := d.property; omega⟩
  else ⟨n+1-(d.val.2-d.val.1),by have := d.property; omega⟩
def arcStart {n} (d : CyclicDiagonal n) (b : Bool) : Fin (n+3) :=
  if b then ⟨d.val.1,by have := d.property; omega⟩
  else ⟨d.val.2,by have := d.property; omega⟩
def arcOfStart {n} (z : Fin n × Fin (n+3)) : CyclicDiagonal n × Bool :=
  let j := z.2.val + z.1.val + 2
  if h : j < n+3 then
    (⟨(z.2.val,j),by have := z.1.isLt; dsimp [j] at *; omega⟩,true)
  else
    (⟨(j-(n+3),z.2.val),by have := z.1.isLt; have := z.2.isLt; dsimp [j] at *; omega⟩,false)
def sideSizeEquiv (n : ℕ) :
    CyclicDiagonal n × Bool ≃ Fin n × Fin (n+3) where
  toFun z := (activeRank z.1 z.2,arcStart z.1 z.2)
  invFun := arcOfStart
  left_inv z := by
    rcases z with ⟨⟨⟨x,y⟩,h⟩,b⟩
    change x+2≤y ∧ y≤n+2 ∧ y-x≤n+1 at h
    have wrap : y+(n+1-(y-x))+2=x+(n+3) := by omega
    have direct : x+(y-x-2)+2=y := by omega
    cases b
    · simp only [activeRank,arcStart,arcOfStart,Bool.false_eq_true,if_false,wrap,
        dif_neg (show ¬x+(n+3)<n+3 by omega),Nat.add_sub_cancel_right]
    · simp only [activeRank,arcStart,arcOfStart,if_true,direct,dif_pos (show y<n+3 by omega)]
  right_inv z := by
    rcases z with ⟨⟨a,ha⟩,⟨s,hs⟩⟩
    unfold arcOfStart
    dsimp only
    split_ifs <;> simp only [activeRank,arcStart,Bool.false_eq_true,if_false,if_true,
      Prod.mk.injEq,Fin.mk.injEq,true_and,and_true] <;> omega
def ordinaryOrientedCuts {n u} (P : BoundaryCoordinates (n+2) u) :
    ↥(internalChords n u) × Bool ≃ Fin n × Fin (n+3) :=
  ((chordPositionEquiv P).prodCongr (Equiv.refl Bool)).trans (sideSizeEquiv n)
theorem opposite_rank {n} (d : CyclicDiagonal n) (b : Bool) :
    (activeRank d (!b)).val = n-1-(activeRank d b).val := by
  have h := d.property
  cases b <;> simp only [activeRank,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;> omega
end
section
open Local CellCoordinates
def cyclicBank (n : ℕ) (d : Chord) (b : Bool) :=
  if b then Finset.Icc d.1 d.2 else Finset.Icc 0 d.1 ∪ Finset.Icc d.2 (n+2)
private theorem rank_bank {n u} (P : BoundaryCoordinates (n+2) u) {d}
    (v : Valid (n+2) d) (b : Bool) {x} (hx : x≤n+2) :
    bank (n+2) u d b x ↔ P.rank x ∈ cyclicBank n (imageChord P.rank d) b := by
  have ord (i j : ℕ) (hi : i≤n+2) (hj : j≤n+2) :
      position (n+2) u i ≤ position (n+2) u j ↔ P.rank i ≤ P.rank j := by
    simpa only [not_lt] using ((P.lt_iff j i hj hi).not.symm)
  have l := v.1.le.trans v.2
  have r := v.2
  have xr := P.bound x hx
  cases b <;> simp [bank,cyclicBank,imageChord,min_le_iff,le_max_iff,le_min_iff,max_le_iff,
    ord d.1 x l hx,ord d.2 x r hx,ord x d.1 hx l,ord x d.2 hx r,xr]
private theorem cyclic_bank_bound {n d b x} (v : Valid (n+2) d)
    (m : x ∈ cyclicBank n d b) : x≤n+2 := by
  have := v.1; have := v.2
  cases b <;> simp only [cyclicBank,Bool.false_eq_true,if_false,if_true,
    mem_union,mem_Icc] at m <;> omega
theorem bank_image {n u} (P : BoundaryCoordinates (n+2) u) {d}
    (v : Valid (n+2) d) (b : Bool) :
    (vertices (n+2) (bank (n+2) u d b)).image P.rank =
      cyclicBank n (imageChord P.rank d) b := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨yb,bd⟩ := mem_vertices.mp hy
    exact (rank_bank P v b yb).mp bd
  · intro h
    have xb := cyclic_bank_bound (P.rv v) h
    have yb := P.ubound x xb
    have eq := P.right x xb
    exact mem_image.mpr ⟨_,mem_vertices.mpr ⟨yb,(rank_bank P v b yb).mpr (eq.symm ▸ h)⟩,eq⟩
theorem cyclic_bank_card {n} (d : CyclicDiagonal n) (b : Bool) :
    (cyclicBank n d.val b).card = (activeRank d b).val+3 := by
  have g := d.property
  have disj : Disjoint (Finset.Icc 0 d.val.1) (Finset.Icc d.val.2 (n+2)) := by
    rw [disjoint_left]
    intro x l r
    have h₁ := (mem_Icc.mp l).2
    have h₂ := (mem_Icc.mp r).1
    omega
  cases b <;> simp only [cyclicBank,activeRank,Bool.false_eq_true,if_false,if_true,
    Finset.card_union_of_disjoint disj,Nat.card_Icc] <;> omega
section
variable {n u} (P : BoundaryCoordinates (n+2) u) (d : ↥(internalChords n u)) (b : Bool)
include P d b
theorem bank_size :
    (vertices (n+2) (bank (n+2) u d.val b)).card =
      (activeRank (chordPositionEquiv P d) b).val+3 := by
  have v := ((internal_iff _).mp d.property).1
  have injCard : ((vertices (n+2) (bank (n+2) u d.val b)).image P.rank).card =
      (vertices (n+2) (bank (n+2) u d.val b)).card :=
    Finset.card_image_of_injOn (fun x hx y hy eq =>
      (P.left x (mem_vertices.mp hx).1).symm.trans
        ((congrArg P.unrank eq).trans (P.left y (mem_vertices.mp hy).1)))
  rw [←injCard,bank_image P v b]
  exact cyclic_bank_card (chordPositionEquiv P d) b
noncomputable def bankCoordinates :
    CellCoordinates (n+2) (bank (n+2) u d.val b) ((activeRank (chordPositionEquiv P d) b).val+2) :=
  ofVertices (bank_size P d b)
end
end

section
open Local
private abbrev Face {n u} (d : ↥(internalChords n u)) :=
  {T : Triangulation (n+2) u // d.val ∈ T.edges}
private theorem inside {n u} (d : ↥(internalChords n u)) :
    Valid (n+2) d.val ∧ d.val ∉ rim (n+2) u := by
  have p := mem_sdiff.mp d.property
  exact ⟨(mem_chordList _).mp (mem_toFinset.mp p.1),p.2⟩
theorem weighted_cut{A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {m}
    (index : A × B ≃ C × Fin m) (weight : C → ℕ) :
    (∑ a, ∑ b, weight (index (a,b)).1) = m * ∑ c, weight c := by
  rw [←Fintype.sum_prod_type (f:=fun p : A × B => weight (index p).1),
    index.sum_comp (fun p : C × Fin m => weight p.1),Fintype.sum_prod_type,mul_sum]
  simp
section
variable {n u} (P : BoundaryCoordinates (n+2) u) (d : ↥(internalChords n u)) (b : Bool)
include P d b
private abbrev sideRank := activeRank (chordPositionEquiv P d) b
private noncomputable abbrev sideDec := u ∘ (bankCoordinates P d b).label
private abbrev Bank :=
  Triangulation ((sideRank P d b).val+2) (sideDec P d b)
private noncomputable def splitPolygon : Face d ≃ Bank P d b × Bank P d (!b) := by
  let E := cutEquiv (u:=u) d.val (inside d).1
  cases b with
  | true => exact E.trans (((bankCoordinates P d true).equiv u).prodCongr ((bankCoordinates P d false).equiv u))
  | false =>
    exact (E.trans (Equiv.prodComm _ _)).trans
      (((bankCoordinates P d false).equiv u).prodCongr ((bankCoordinates P d true).equiv u))
end
theorem marked_catalan (n : ℕ) :
    2*n*catalan (n+1) = (n+3)*∑ i : Fin n, catalan (i.val+1)*catalan (n-i.val) := by
  have split : catalan (n+2) = catalan (n+1)+catalan (n+1)+
      ∑ i : Fin n, catalan (i.val+1)*catalan (n-i.val) := by
    rw [catalan_succ (n+1),Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp [Fin.val_last,Fin.val_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have h:=Nat.succ_mul_centralBinom_succ (n+1)
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at h
  have eq : (n+3)*catalan (n+2)=2*(2*n+3)*catalan (n+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<n+2)
    convert h using 1 <;> ring
  rw [split] at eq
  linarith
private theorem count_incidence {α β : Type*} [Finite α] (D : Finset β) (S : α→Finset β)
    (P : ↥D→α→Prop) (sub : ∀ x, S x⊆D) (mem : ∀ d x, P d x ↔ d.val∈S x)
    (k : ℕ) (size : ∀ x, (S x).card=k) :
    (∑ d : ↥D, Nat.card {x // P d x})=k*Nat.card α := by
  let E : ((x : α) × ↥(S x)) ≃ ((d : ↥D) × {x // P d x}) :=
    { toFun := fun ⟨x,e⟩=>⟨⟨e.val,sub x e.property⟩,⟨x,(mem _ _).mpr e.property⟩⟩
      invFun := fun ⟨d,x⟩=>⟨x.val,⟨d.val,(mem _ _).mp x.property⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  letI := ofFinite α
  have e := (card_congr E).symm
  rw [card_sigma,card_sigma] at e
  simpa [Nat.card_eq_fintype_card,size,Nat.mul_comm] using e
private theorem marks_sub {n u} (T : Triangulation (n+2) u) : code T \ rim (n+2) u⊆internalChords n u := by
  intro e h
  obtain ⟨ed,nr⟩:=mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨mem_toFinset.mpr ((mem_chordList _).mpr (T.valid _ ((mem_code T _).mp ed))),nr⟩
private theorem tri_marks (n : ℕ) (u : Coloring) :
    n*Nat.card (Triangulation (n+2) u)=∑ d : ↥(internalChords n u), Nat.card {T : Triangulation (n+2) u // d.val∈T.edges} := by
  let _ := polygon_finite (n+2) u
  symm
  apply count_incidence _ _ _ marks_sub _ _ (internal_card n u)
  intro d T
  simp [mem_code,(mem_sdiff.mp d.property).2]
theorem small_polygon_card {M} (u : Coloring) (hm : M≤2) : Nat.card (Triangulation M u)=1 := by
  let _ : Nonempty (Triangulation M u) := ⟨Reading.sweepTriangulation u id (fun _ h _=>h) (fun _ _ _ _ _ _ e=>e)⟩
  let _ : Subsingleton (Triangulation M u) := ⟨fun T U=>Triangulation.eq_of_subset (by
    rintro ⟨a,b⟩ h
    obtain ⟨ab,bm⟩:=T.valid _ h
    apply U.maximal _ ⟨ab,bm⟩
    rintro ⟨x,y⟩ e
    obtain ⟨xy,ym⟩:=U.valid _ e
    rw [crossingPattern u ab bm xy ym]
    change b≤M at bm; change y≤M at ym;omega)⟩
  exact Nat.card_unique
theorem marked_polygon_count (n : ℕ) (u : Coloring) : Nat.card (Triangulation (n+2) u)=catalan (n+1) := by
  letI : ∀ m v, Finite (Triangulation m v) := polygon_finite
  induction n using Nat.caseStrongRecOn generalizing u with
  | zero => rw [Nat.zero_add,Nat.zero_add,catalan_one];exact small_polygon_card u (by decide : 2≤2)
  | ind m ih =>
    let n := m+1
    let P := boundaryCoordinates (n+2) u
    let f (a : Fin n) := catalan (a.val+1)*catalan (n-a.val)
    have fib (d : ↥(internalChords n u)) (b : Bool) : Nat.card (Face d)=f (sideRank P d b) := by
      rw [card_congr (splitPolygon P d b),Nat.card_prod]
      rw [ih _ (by have := (sideRank P d b).isLt;omega),ih _ (by have := (sideRank P d (!b)).isLt;omega)]
      simp only [f,sideRank,opposite_rank]
      congr 2
      have := (activeRank (chordPositionEquiv P d) b).isLt
      omega
    have e := weighted_cut (ordinaryOrientedCuts P) f
    change (∑ d : ↥(internalChords n u), ∑ b : Bool, f (sideRank P d b))=_ at e
    simp_rw [←fib] at e
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,←mul_sum,←tri_marks] at e
    have cat := marked_catalan n
    change 2*n*catalan (n+1)=(n+3)*∑ a : Fin n, f a at cat
    exact Nat.eq_of_mul_eq_mul_left (by dsimp [n];omega : 0<2*n) (by simpa [Nat.mul_assoc] using e.trans cat.symm)
end
end Polygon.MarkedCounts
namespace Polygon
theorem polygon_count (n : ℕ) (u : Coloring) : Nat.card (Triangulation (n+1) u)=catalan n := by
  cases n with
  | zero => rw [Nat.zero_add,catalan_zero];exact MarkedCounts.small_polygon_card u (by decide : 1≤2)
  | succ n => exact MarkedCounts.marked_polygon_count n u
end Polygon
namespace Local
section
open Polygon
def lastRank (r : ℕ) (central : Bool) := if central then 2*r+1 else r+2
def decoration (r : ℕ) (central : Bool) (d : ℕ) (i : ℕ) :=
  let mask := if central then bits ((List.range r).map fun j =>
    if d.testBit j then j+1 else 2*r-j) else 2*d
  mask.testBit i
end
section
private def polygonSets (M : ℕ) (c : Bool) (verts : List ℕ) : List State :=
  let edge := fun a b=>orbit M c (min a b,max a b)
  let rec tris : ℕ → List ℕ → List State
    | 0, _ => [∅]
    | _+1, [] => [∅]
    | n+1, x::xs =>
      if xs.length < 2 then [∅] else
        let y := xs.getLastD 0
        (List.range (xs.length-1)).flatMap fun k =>
          let z := xs.getD k 0
          let sides := edge x z ∪ edge z y ∪ edge x y
          let right := tris n (xs.drop k)
          (tris n (x::xs.take (k+1))).flatMap fun l =>
            right.map fun h=>l∪h∪sides
  tris verts.length verts

private def auditVertices (r : ℕ) (c : Bool) (u : Coloring) : List State :=
  let M := lastRank r c
  let interior := (List.range (M-1)).map (·+1)
  let circle := [0] ++ interior.filter (fun x=>!u x) ++ [M] ++ (interior.filter u).reverse
  let V := if c then
    (List.range (r+1)).flatMap fun i=>polygonSets M c ((circle.drop i).take (r+2))
    else polygonSets M c circle
  let y : ℕ→ℤ := fun j => if u j then (j*(M-j) : ℕ) else -((j*(M-j) : ℕ) : ℤ)
  let ranked := V.map fun E=>(E,E.sum fun e=>((y e.2-y e.1)*2520) / (e.2-e.1 : ℤ))
  let rec insert (p : State × ℤ) : List (State × ℤ) → List (State × ℤ)
    | [] => [p]
    | q::qs => if p.2≤q.2 then p::q::qs else q::insert p qs
  (ranked.foldr insert []).map Prod.fst

open Polygon Reading
theorem of_card {V : List State} {M u c} (nd : V.Nodup)
    (checked : ∀ k ∈ V, real M u c k)
    (size : Nat.card (localModel M u c)=V.length) : Complete V M u c := by
  let f (i : Fin V.length) : localModel M u c := fromReal (checked V[i] (List.getElem_mem _))
  have read (i : Fin V.length) : code (f i).val = V[i] := code_fromReal _
  have inj : Injective f := fun i j eq =>
    Fin.ext (nd.getElem_inj_iff.mp ((read i).symm.trans ((congrArg (fun T : localModel M u c => code T.val) eq).trans (read j))))
  letI := polygon_finite M u
  haveI : Finite (localModel M u c) := by unfold localModel; infer_instance
  letI := ofFinite (localModel M u c)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simpa [Nat.card_eq_fintype_card] using size.symm⟩).2
  refine ⟨nd,fun k=>⟨fun hk=>?_,?_⟩⟩
  · obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp hk
    exact ⟨f ⟨i,hi⟩,hit.symm.trans (read ⟨i,hi⟩).symm⟩
  · rintro ⟨T,rfl⟩
    obtain ⟨i,rfl⟩ := onto T
    rw [read]; exact List.getElem_mem _

def count (r : ℕ) (c : Bool) := if c then (2*r).choose r else catalan (r+1)
def ArcTest (r : ℕ) (u : Coloring) : Prop :=
  u 0=false ∧ u (2*r+1)=false ∧ ∀ i : Fin (2*r+1), (0 < i.val) → u (2*r+1-i.val) = !(u i.val)
instance {r u} : Decidable (ArcTest r u) := by unfold ArcTest; infer_instance

def ordinaryModel {M u} : localModel M u false ≃ Triangulation M u :=
  ⟨Subtype.val,fun x => ⟨x,by intro h; contradiction⟩,fun _ => rfl,fun _ => rfl⟩
end

def decorationCount (r : ℕ) (central : Bool) := if central then 2^r else 2^(r+1)

section
open Polygon
def SameInterior (M : ℕ) (u v : Coloring) := ∀ k, 0<k → k<M → u k=v k
theorem crosses_same_interior {M u v} (same : SameInterior M u v) {e f : Chord}
    (ve : Valid M e) (vf : Valid M f) : Crosses M u e f ↔ Crosses M v e f := by
  exact ArcChange.cross_iff ⟨same⟩ ve vf
theorem Complete.move {M u v c V} (h : Complete V M u c) (same : SameInterior M u v) :
    Complete V M v c := by
  have lift {a b : Coloring} (D : ArcChange M a b) {k} (w : ∃ T : localModel M a c, k=code T.val) :
      ∃ T : localModel M b c,k=code T.val := by
    obtain ⟨T,rfl⟩ := w
    refine ⟨⟨D.move T.val,T.property⟩,?_⟩
    ext e; simp only [mem_code]; rfl
  exact ⟨h.1,fun k=>(h.2 k).trans ⟨lift ⟨same⟩,lift ⟨fun x l r=>(same x l r).symm⟩⟩⟩
theorem rules_congr {M u v c} (same : SameInterior M u v) : rules M u c=rules M v c := by
  unfold rules
  apply List.map_congr_left
  intro q _
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  simp [rule,old,new,Quad.r,Quad.s,same q.i (by omega) (by omega),same q.j (by omega) (by omega)]
theorem rim_congr {M u v} (same : SameInterior M u v) : rim M u=rim M v := by
  ext e
  rw [mem_rim,mem_rim]
  apply and_congr_right
  intro ve
  exact forall_congr' fun f => forall_congr' fun vf => (crosses_same_interior same ve vf).not
private def readBits (k : ℕ) (u : Coloring) : Fin (2^k) :=
  ⟨bits ((List.range k).filter fun j => u (j+1)) % 2^k,Nat.mod_lt _ (by positivity)⟩
private theorem readBits_at {k} (u : Coloring) {j} (hj : j<k) : (readBits k u).val.testBit j=u (j+1) := by
  apply Bool.eq_iff_iff.mpr
  simp [readBits,Nat.testBit_mod_two_pow,hj]
end

section
open Polygon Reading
def modelOrder {M u c} (x y : localModel M u c) := UpPath x.val y.val
abbrev modelPO (M : ℕ) (u : Coloring) (c : Bool) : PartialOrder (localModel M u c) := by
  letI := ordinaryPO M u
  exact PartialOrder.lift (fun x : localModel M u c => x.val) Subtype.val_injective
private theorem cover_transfer {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α≃β)
    (le : ∀ x y, x≤y ↔ e x ≤ e y) (x y : α) : x ⋖ y ↔ e x ⋖ e y := by
  exact (apply_covBy_apply_iff (⟨e,fun {a b} => (le a b).symm⟩ : α ≃o β)).symm
def centralModel {M u} : localModel M u true ≃ SignedMarks.Whole M u :=
  Equiv.subtypeEquivRight fun T => ⟨fun h a b ab => h rfl (a,b) ab,
    fun h _ e m => h e.1 e.2 m⟩
private theorem cover_ordinary {M u} (X Y : localModel M u false) :
    letI := modelPO M u false
    GEdge X Y ↔ X ⋖ Y := by
  letI := modelPO M u false
  letI := ordinaryPO M u
  exact (ordinary_iff X.val Y.val).symm.trans ((ordinary_cover_iff X.val Y.val).symm.trans
    (cover_transfer ordinaryModel (fun _ _ => Iff.rfl) X Y).symm)
private theorem cover_central {h u} (hh : 0<h) (arc : OppositeArcs h u) (X Y : localModel (2*h-1) u true) :
    letI := modelPO (2*h-1) u true
    GEdge X Y ↔ X ⋖ Y := by
  letI := modelPO (2*h-1) u true
  letI := symmetricPO (2*h-1) u
  let E := centralModel (M:=2*h-1) (u:=u)
  exact (exchange_rise hh arc (E X).property (E Y).property).symm.trans
    ((symmetric_cover_iff hh arc (E X) (E Y)).symm.trans (cover_transfer E (fun _ _ => Iff.rfl) X Y).symm)
theorem named_of_cover {M u c} (central : c=true → ∃ z>0, M=2*z-1 ∧ OppositeArcs z u)
    (X Y : localModel M u c) : letI := modelPO M u c; X ⋖ Y → GEdge X Y := by
  cases c with
  | false => exact (cover_ordinary X Y).mpr
  | true =>
    obtain ⟨z,hz,rfl,arcs⟩ := central rfl
    exact (cover_central hz arcs X Y).mpr
theorem cover_coordinates {M u c} [Finite (localModel M u c)]
    (cov : letI := modelPO M u c; ∀ x y : localModel M u c, GEdge x y ↔ x ⋖ y)
    {X Y : localModel M u c} (ne : X≠Y) (ord : modelOrder X Y) :
    ∃ (m : ℕ) (F : ℕ→localModel M u c) (Q : ℕ→Quad M), F 0=X ∧ F m=Y ∧
      ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val := by
  letI := modelPO M u c
  letI := LocallyFiniteOrder.ofFiniteIcc (fun a b : localModel M u c=>Set.toFinite (Set.Icc a b))
  have chain := lt_iff_transGen_covBy.mp ((show X≤Y from ord).lt_of_ne ne)
  clear ne ord
  induction chain using Relation.TransGen.head_induction_on with
  | @single A e =>
    obtain ⟨q,step⟩ := (cov _ _).mpr e
    refine ⟨1,fun i=>if i=0 then A else Y,fun _=>q,by simp,by simp,?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    simpa using step
  | @head A B edge _ ih =>
    obtain ⟨q,step⟩ := (cov _ _).mpr edge
    obtain ⟨m,F,Q,f0,fm,steps⟩ := ih
    refine ⟨m+1,(fun i=>Nat.casesOn i A F),
      (fun i=>Nat.casesOn i q Q),rfl,fm,?_⟩
    intro i hi
    cases i with
    | zero => change ExchangeAt c q A.val (F 0).val; rwa [f0]
    | succ i => exact steps i (by omega)

end

open Polygon Reading
def IndexedStep {M u c} (p : ℕ) (X Y : localModel M u c) :=
  ∃ q, p∈pivots c q ∧ ExchangeAt c q X.val Y.val
end Local

namespace Polygon
open Reading Local
section
variable {u} (arc : OppositeArcs 2 u)
include arc
private theorem square_banks : u 1≠u 2 := by
  have eq := arc.opposite 1 (by decide) (by decide)
  change u 2=!(u 1) at eq;rw [eq];cases u 1 <;> decide
private theorem square_fixed_or_boundary {e} (v : Valid 3 e) :
    mirror 3 e=e ∨ Boundary 3 u e := by
  obtain ⟨a,b⟩ := e
  by_cases fixed : mirror 3 (a,b)=(a,b)
  · exact Or.inl fixed
  right;refine ⟨v,?_⟩
  rintro ⟨x,y⟩ vf cross
  have ab : a<b := v.1;have bm : b≤3 := v.2
  have xy : x<y := vf.1;have ym : y≤3 := vf.2
  have different {i j k l} (c : Crosses 3 u (i,j) (k,l)) : i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
    unfold Crosses Alternates at c
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> dsimp at c <;> omega
  have distinct := different cross
  let q : Quad 3 := ⟨0,1,2,3,by decide,by decide,by decide,by decide⟩
  obtain ⟨no,eq,_⟩ := quadrilateral_crossings u q
  change ¬Crosses 3 u (0,1) (2,3) at no
  change Crosses 3 u (0,2) (1,3) ↔ u 1=u 2 at eq
  have no' : ¬Crosses 3 u (0,2) (1,3) := fun h=>square_banks arc (eq.mp h)
  have cases : ((a=0 ∧ b=1 ∧ x=2 ∧ y=3) ∨ (a=2 ∧ b=3 ∧ x=0 ∧ y=1)) ∨
      ((a=0 ∧ b=2 ∧ x=1 ∧ y=3) ∨ (a=1 ∧ b=3 ∧ x=0 ∧ y=2)) ∨ ((a=0 ∧ b=3) ∨ (a=1 ∧ b=2)) := by omega
  rcases cases with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact no cross
  · exact no (alternates_comm cross)
  · exact no' cross
  · exact no' (alternates_comm cross)
  · exact fixed rfl
  · exact fixed rfl
theorem square_symmetric (T : Triangulation 3 u) : Symmetric T := by
  intro a b he
  change mirror 3 (a,b)∈T.edges
  have fv := mirror_valid (T.valid _ he)
  rcases square_fixed_or_boundary arc fv with f|bd
  · rw [mirror_back (T.valid _ he)] at f; rwa [←f]
  · exact T.maximal _ fv (fun f hf=>bd.2 _ (T.valid _ hf))
end
end Polygon

namespace Local
open Polygon Reading
theorem model_finite (M : ℕ) (u : Coloring) (c : Bool) : Finite (localModel M u c) := by
  letI := polygon_finite M u
  unfold localModel;infer_instance
end Local

namespace Polygon
section
open Reading
end

open Local Reading
theorem CellCoordinates.maps_labels {M V m} (C : CellCoordinates M V m) (q : Quad m) (u : Coloring) :
    CellCoordinates.mapPair C.label (old (u ∘ C.label) q)=old u (C.mapQuad q) ∧
    CellCoordinates.mapPair C.label (new (u ∘ C.label) q)=new u (C.mapQuad q) := by
  dsimp [old,new,CellCoordinates.mapQuad,Quad.r,Quad.s,CellCoordinates.mapPair,Function.comp_def]
  split_ifs <;> exact ⟨rfl,rfl⟩
theorem restricted_removed {ι M u} {D : Marks ι M u} {s : ι→Bool} {m}
    (C : CellCoordinates M (region M u D.chord s) m) (X Y : D.Face) {e}
    (loss : Removed (C.restrict (D.restrict X s)) (C.restrict (D.restrict Y s)) e) :
    Removed X.val Y.val (CellCoordinates.mapPair C.label e) :=
  ⟨loss.1.2.1,fun present=>loss.2 ⟨loss.1.1,present,loss.1.2.2⟩⟩
theorem quad_from_changes {ι h m u} {D : Marks ι (2*h-1) u} {s : ι→Bool}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord s) m)
    (hh : 0<h) (arc : OppositeArcs h u) {X Y : D.Face} {q : Quad m} {r : Quad (2*h-1)} {c : Bool}
    (sx : Symmetric X.val) (sy : Symmetric Y.val) (ex : ExchangeAt true r X.val Y.val)
    (localEx : ExchangeAt c q (C.restrict (D.restrict X s)) (C.restrict (D.restrict Y s))) :
    pivots true r=pivots true (C.mapQuad q) := by
  have self (e : Chord) : e∈orbit m c e := by cases c <;> simp [orbit]
  have lost := restricted_removed C X Y ((localEx.1 _).mpr (self (old (u ∘ C.label) q)))
  have gained := restricted_removed C Y X ((localEx.2 _).mpr (self (new (u ∘ C.label) q)))
  rw [(C.maps_labels q u).1] at lost
  rw [(C.maps_labels q u).2] at gained
  exact (pivot_from_changes hh arc sx sy ex lost gained).symm
end Polygon

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
abbrev factorPO (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) :
    PartialOrder (S.Factor arc r) where
  le := S.factorOrder arc r
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ l r := Subtype.ext (cellPath_antisymm l r)
abbrev facePO (D : Marks ι (2*h-1) u) : PartialOrder (InFace D) := by
  letI := symmetricPO (2*h-1) u
  exact PartialOrder.lift wholeOfFace (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun W : Whole (2*h-1) u => W.val) eq)))
section
variable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
include S hh arc
noncomputable def faceOrderIso :
    letI := facePO D
    letI := S.factorPO arc
    InFace D ≃o (∀ r, S.Factor arc r) := by
  letI := facePO D
  letI := S.factorPO arc
  exact ⟨S.orbitEquiv hh arc,by intro x y; exact (S.orbit_path hh arc x y).symm⟩
theorem cover_coordinate
    (X Y : InFace D) (edge : OrbitRise X.val.val Y.val.val) :
    letI := S.factorPO arc
    ∃ r, S.orbitEquiv hh arc X r ⋖ S.orbitEquiv hh arc Y r ∧
      ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t := by
  letI := symmetricPO (2*h-1) u
  letI := facePO D
  letI := S.factorPO arc
  have main : wholeOfFace X ⋖ wholeOfFace Y := (symmetric_cover_iff hh arc _ _).mpr edge
  have face : X ⋖ Y := ⟨main.lt,fun Z xz zy => main.2 xz zy⟩
  exact Pi.covBy_iff.mp ((apply_covBy_apply_iff (S.faceOrderIso hh arc)).mpr face)
end
end Polygon.SignedMarks

namespace Polygon

section
open Reading Local
theorem ArcChange.quad_labels {m u v} (c : ArcChange m u v) (q : Quad m) :
    old u q=old v q ∧ new u q=new v q := by
  have a := q.ai;have i := q.ij;have j := q.jc;have t := q.bound
  simp only [old,new,Quad.r,Quad.s,c.inside q.i (by omega) (by omega),c.inside q.j (by omega) (by omega),and_self]
theorem ArcChange.named_iff {m u v} (D : ArcChange m u v) {q : Quad m} {c}
    (X Y : Triangulation m u) :
    ExchangeAt c q (D.move X) (D.move Y) ↔ ExchangeAt c q X Y := by
  have z := D.quad_labels q
  unfold ExchangeAt
  rw [z.1,z.2]
  rfl
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
noncomputable def centralFlag (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) : Bool := by
  exact decide (S.sector arc r.val=r.val)
end SignedMarks
end

open Reading Local
section
variable {α : Type*} {R : α→α→Prop}
theorem range_path {p : ℕ→α} {m} (step : ∀ i < m, R (p i) (p (i+1)))
    {i j} (ij : i ≤ j) (jm : j ≤ m) : ReflTransGen R (p i) (p j) := by
  induction j,ij using Nat.le_induction with
  | base => exact .refl
  | succ j h ih => exact (ih (by omega)).tail (step j (by omega))
theorem range_trans [Std.Refl R] [IsTrans α R] {p : ℕ→α} {m i j}
    (step : ∀ z < m,R (p z) (p (z+1))) (ij : i ≤ j) (jm : j ≤ m) : R (p i) (p j) := by
  simpa only [Relation.reflTransGen_eq_self] using range_path step ij jm
end
theorem orbit_range {M u m i j} {p : ℕ→Triangulation M u} (step : ∀ z < m,OrbitRise (p z) (p (z+1)))
    (ij : i ≤ j) (jm : j ≤ m) : UpPath (p i) (p j) :=
  range_trans (fun z hz=>orbit_to_path (step z hz)) ij jm
theorem changing_index {ι : Type*} {β : ι→Type*} [∀ r,PartialOrder (β r)] {m}
    (F : ℕ → (r : ι) → β r) (pos : 0 < m) {P : ℕ→ι→Prop}
    (step : ∀ i < m,∃ r,P i r ∧ F i r < F (i+1) r)
    (mono : ∀ i j,i ≤ j→j ≤ m→∀ r,F i r ≤ F j r)
    (unique : ∀ ⦃a⦄,F 0 a≠F m a→∀ ⦃b⦄,F 0 b≠F m b→a=b) :
    ∃ r,(∀ i < m,P i r) ∧ F 0 r≠F m r ∧ ∀ t,t ≠ r→F 0 t=F m t := by
  have active {i r} (hi:i < m) (h:F i r < F (i+1) r) : F 0 r≠F m r :=
    fun eq=>h.not_ge ((mono (i+1) m (by omega) le_rfl r).trans (eq ▸ mono 0 i (by omega) hi.le r))
  obtain ⟨r,_,rise⟩:=step 0 pos
  have moved:=active pos rise
  refine ⟨r,fun i hi=>?_,moved,fun t ne=>Classical.byContradiction (fun d=>ne (unique d moved))⟩
  obtain ⟨t,ok,rise⟩:=step i hi
  exact unique (active hi rise) moved ▸ ok
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
theorem window_coordinate (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u)
    {m} (nonempty : 0 < m) (p : ℕ→InFace D)
    (walk : ∀ i < m, OrbitRise (p i).val.val (p (i+1)).val.val)
    (lin : (wholeOfFace (p 0),wholeOfFace (p m))∈linearIntervalPairs ambient) :
    letI := S.factorPO arc
    let E := S.orbitEquiv hh arc
    ∃ r, (E (p 0) r,E (p m) r)∈linearIntervalPairs (S.factorOrder arc r) ∧
      (∀ i < m, E (p i) r ⋖ E (p (i+1)) r) ∧ E (p 0) r≠E (p m) r ∧ ∀ t,t≠r→E (p 0) t=E (p m) t := by
  letI := S.factorPO arc
  let E := S.orbitEquiv hh arc
  have cmp (i j : ℕ) (ij : i ≤ j) (jm : j ≤ m) (r) : E (p i) r ≤ E (p j) r := by
    exact (S.orbit_path hh arc _ _).mp (orbit_range (p:=fun i=>(p i).val.val) walk ij jm) r
  obtain ⟨lines,unique⟩ := (S.chain_iff hh arc _ _).mp lin
  have step i (hi:i < m) := S.cover_coordinate hh arc _ _ (walk i hi)
  obtain ⟨r,steps,ne,rest⟩:=changing_index (fun i=>E (p i)) nonempty (P:=fun i r=>E (p i) r ⋖ E (p (i+1)) r)
    (fun i hi=>by obtain ⟨t,c,_⟩:=step i hi;exact ⟨t,c,c.lt⟩) cmp unique
  exact ⟨r,lines r,steps,ne,rest⟩
end SignedMarks
section
variable {h u} {p : ℕ→SignedMarks.Whole (2*h-1) u} {m} (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val)
include walk
noncomputable def windowFace (i : ℕ) :
    SignedMarks.InFace (commonMarks (p 0).val (p m).val) := by
  let j := min i m
  have left := orbit_range (p:=fun i=>(p i).val) walk (show 0 ≤ j by omega) (show j ≤ m from Nat.min_le_right ..)
  have right := orbit_range (p:=fun i=>(p i).val) walk (show j ≤ m from Nat.min_le_right ..) le_rfl
  exact ⟨⟨(p j).val,fun c => common_chord_directed left right c.property.1 c.property.2⟩,(p j).property⟩
theorem windowFace_val {i} (im : i ≤ m) :
    (windowFace walk i).val.val=(p i).val := by
  change (p (min i m)).val=(p i).val; rw [min_eq_left im]
end
theorem active_window {h u} (hh : 0 < h) (arc : OppositeArcs h u) {m} (hm : 0 < m)
    {p : ℕ→SignedMarks.Whole (2*h-1) u} (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val)
    (lin : (p 0,p m)∈linearIntervalPairs SignedMarks.ambient) :
    let S := commonSymmetry (p 0) (p m)
    letI := S.factorPO arc
    let E := S.orbitEquiv hh arc
    ∃ r, (E (windowFace walk 0) r,E (windowFace walk m) r)∈linearIntervalPairs (S.factorOrder arc r) ∧
      (∀ i < m, E (windowFace walk i) r ⋖ E (windowFace walk (i+1)) r) ∧
        E (windowFace walk 0) r≠E (windowFace walk m) r ∧
        ∀ t,t≠r→E (windowFace walk 0) t=E (windowFace walk m) t := by
  let S := commonSymmetry (p 0) (p m)
  apply S.window_coordinate hh arc hm (windowFace walk)
  · intro i hi; rw [windowFace_val walk (by omega : i ≤ m),windowFace_val walk (by omega : i+1 ≤ m)]; exact walk i hi
  · have l : SignedMarks.wholeOfFace (windowFace walk 0)=p 0 := Subtype.ext (windowFace_val walk (by omega))
    have r : SignedMarks.wholeOfFace (windowFace walk m)=p m := Subtype.ext (windowFace_val walk le_rfl)
    rwa [l,r]
end Polygon

namespace Local
open Polygon Reading
section
variable {M u c} {F : ℕ→localModel M u c} {Q : ℕ→Quad M}
private theorem at_least_four
    (e : ∀ i < 2, ExchangeAt c (Q i) (F i).val (F (i+1)).val) : 3 < M := by
  by_contra! small
  have eq : Q 0=Q 1 := by
    let x := Q 0; let y := Q 1
    have a := x.ai; have b := x.ij; have d := x.jc; have f := x.bound
    have g := y.ai; have j := y.ij; have l := y.jc; have z := y.bound
    have ext {q r : Quad M} (a : q.a=r.a) (i : q.i=r.i) (j : q.j=r.j) (c : q.c=r.c) : q=r := by
      cases q; cases r; dsimp at *; congr
    exact ext (q:=x) (r:=y) (by omega) (by omega) (by omega) (by omega)
  have first := e 0 (by decide)
  have second := e 1 (by decide)
  rw [←eq] at second
  have mem : old u (Q 0)∈orbit M c (old u (Q 0)) := by cases c <;> simp [orbit]
  exact ((first.1 _).mpr mem).2 ((second.1 _).mpr mem).1
theorem size_of_two_steps {m} (hm : 2 ≤ m)
    (e : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val) : 4 ≤ M :=
  at_least_four (fun i hi => e i (by omega))
end
end Local
namespace Polygon.SignedMarks
open Local Reading
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
noncomputable def factorView (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m c} (fc : c=true ↔ S.sector arc r.val=r.val)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    S.Factor arc r ≃ localModel m (CellCoordinates.normalizeArc m (u ∘ C.label)) c := by
  cases c with
  | false => exact (S.ordinaryFactorEquiv arc r (fun eq => Bool.noConfusion (fc.mpr eq)) C).trans ordinaryModel.symm
  | true => exact (S.centralFactorEquiv hh arc r (fc.mp rfl) C).trans centralModel.symm
section
variable (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u) (r : S.Representatives arc)
section
variable {m c} (fc : c=true ↔ S.sector arc r.val=r.val) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
include fc C
theorem factorView_edges (A : S.Factor arc r) :
    (S.factorView hh arc r fc C A).val.edges=(C.restrict A.val).edges := by cases c <;> rfl
theorem factorView_path (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ modelOrder (S.factorView hh arc r fc C A) (S.factorView hh arc r fc C B) := by
  cases c
  · exact S.ordinary_factor_path arc r (fun eq => Bool.noConfusion (fc.mpr eq)) C A B
  · exact S.central_factor_path hh arc r (fc.mp rfl) C A B
end
end
end Polygon.SignedMarks

namespace Local

open Polygon
theorem represented_decoration (r : ℕ) (c : Bool) (u : Coloring)
    (hs : c=true → ∀ k, 0<k → k<2*r+1 → u (2*r+1-k)=!(u k)) :
    ∃ d : Fin (decorationCount r c), SameInterior (lastRank r c) (decoration r c d.val) u := by
  cases c
  · let d := readBits (r+1) u
    refine ⟨d,?_⟩
    intro k lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    change (2*d.val).testBit (j+1)=u (j+1)
    have jr : j<r+1 := by change j+1<r+2 at hi; omega
    rw [show 2*d.val=2^1*d.val by simp]
    rw [Nat.testBit_two_pow_mul]
    simpa using readBits_at u jr
  · let d := readBits r u
    refine ⟨d,?_⟩
    intro k lo hi
    change k<2*r+1 at hi
    apply Bool.eq_iff_iff.mpr
    simp only [decoration,if_true,bits_test,mem_map,List.mem_range]
    have toggle (j) (hj : j<r) : d.val.testBit j=u (j+1) := readBits_at u hj
    constructor
    · rintro ⟨j,hj,eq⟩
      rw [toggle j hj] at eq
      split at eq
      · rename_i flag; exact eq ▸ flag
      · rename_i flag
        have anti := hs rfl (j+1) (by omega) (by omega)
        rw [show 2*r+1-(j+1)=k by omega] at anti
        simp [anti,Bool.eq_false_iff.mpr flag]
    · intro up
      by_cases small : k≤r
      · refine ⟨k-1,by omega,?_⟩
        rw [toggle _ (by omega),show k-1+1=k by omega,up,if_pos rfl]
      · let j := 2*r-k
        have jr : j<r := by dsimp [j]; omega
        refine ⟨j,jr,?_⟩
        have eq : j+1=2*r+1-k := by dsimp [j]; omega
        rw [toggle j jr,eq,hs rfl k lo hi,up]; simp [j]; omega
end Local

namespace Polygon.SignedMarks
open Reading Local
variable {ι : Type*} {h : ℕ} {u : Coloring} {D : Marks ι (2*h-1) u} [Finite ι]
section
variable (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc)
theorem coordinates_of_change 
    {A B : S.Factor arc r} (ne : A≠B) :
    ∃ m, (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card=m+1 :=
  CellCoordinates.vertices_of_distinct (A:=A.val) (B:=B.val) (ne ∘ Subtype.ext)
end
end Polygon.SignedMarks

namespace Local
open Reading Polygon
theorem arc_spans {M u v} (a : ArcChange M u v) (T U : Triangulation M u) :
    Spanning T U → Spanning (a.move T) (a.move U) := by
  intro sp e he fe
  obtain ⟨ve,b⟩ := sp e he fe
  exact ⟨ve,fun d vd => ((a.cross_iff ve vd).not).mp (b d vd)⟩
end Local

namespace Polygon
open Reading Local
end Polygon

namespace Polygon.Ordinary

open Local Reading
theorem not_self_spanning {M u} (hm : 3≤M) (S : Triangulation M u) : ¬Spanning S S := by
  intro span
  let q : Quad M := ⟨0,1,2,3,by decide,by decide,by decide,hm⟩
  have all (e) (v : Valid M e) := S.maximal e v (fun f hf cross => (span _ hf hf).2 _ v (alternates_comm cross))
  have b := q.bounds u
  exact S.compatible _ (all (q.a,q.r u) ⟨b.1.trans b.2.1,b.2.2.2.1⟩)
    _ (all (q.i,q.s u) ⟨b.2.2.1,b.2.2.2.2⟩) (q.cross u)
end Polygon.Ordinary

namespace Polygon.AmbientStar
open A344228.Local A344228.Reading A344228.Polygon.Cyclic
end Polygon.AmbientStar

namespace Local
open Polygon Reading
def ProperSpans (M : ℕ) (u : Coloring) (c : Bool) : Set (localModel M u c × localModel M u c) :=
  {z | z.1≠z.2 ∧ z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val}
end Local

namespace Polygon
section
open Reading
variable {h : ℕ} {u : Coloring}
theorem SignedMarks.primary_or {ι} [Finite ι] {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) : S.Primary arc s ∨ S.Primary arc (S.sector arc s) := by
  unfold SignedMarks.Primary; rw [S.sector_invol hh arc]; exact le_total ..
end

open Reading
noncomputable def cyclicVertices {h} (P : RankedPolygon h) (V : ℕ→Prop) : Finset ℕ := by
  exact (Finset.range (2*h)).filter (fun x => V (P.rank x))
theorem mem_cyclicVertices {h} (P : RankedPolygon h) (V : ℕ→Prop) (x : ℕ) :
    x∈cyclicVertices P V ↔ x<2*h ∧ V (P.rank x) := by simp [cyclicVertices]
theorem cyclicVertices_card {h} (hh : 0<h) (P : RankedPolygon h) (V : ℕ→Prop) :
    (cyclicVertices P V).card=(CellCoordinates.vertices (2*h-1) V).card := by
  apply Finset.card_bij (fun x _=>P.rank x)
  · intro x hx; obtain ⟨lim,v⟩:=(mem_cyclicVertices P V x).mp hx
    exact CellCoordinates.mem_vertices.mpr ⟨by have := P.bound x lim; omega,v⟩
  · intro x hx y hy; exact P.inj _ _ ((mem_cyclicVertices _ _ _).mp hx).1 ((mem_cyclicVertices _ _ _).mp hy).1
  · intro y hy; obtain ⟨lim,v⟩:=CellCoordinates.mem_vertices.mp hy
    obtain ⟨x,b,eq⟩:=P.onto y (by omega)
    exact ⟨x,(mem_cyclicVertices _ _ _).mpr ⟨b,eq ▸ v⟩,eq⟩
end Polygon

namespace Polygon.MarkedCentral
section
open Reading
def NoSharedDiameter {M u} (X Y : SignedMarks.Whole M u) : Prop :=
  ∀ d ∈ X.val.edges, mirror M d = d → d ∉ Y.val.edges
theorem diameter_valid {h} (i : Fin h) : Valid (2*h-1) (diameterChord h i) := by
  have bound := i.isLt
  constructor <;> dsimp [diameterChord] <;> omega
theorem diameter_fixed {h} (i : Fin h) : mirror (2*h-1) (diameterChord h i) = diameterChord h i := by
  have bound := i.isLt
  apply Prod.ext <;> dsimp [diameterChord,mirror] <;> omega
def oneMark (M : ℕ) (u : Coloring) (d : Chord) (v : Valid M d) : Marks Unit M u where
  chord _ := d
  valid _ := v
  compatible _ _ := by unfold Crosses Alternates; omega
def signedOne {M u d} (v : Valid M d) (fix : mirror M d=d) : SignedMarks (oneMark M u d v) where
  focus := fun _ => true
  conjugate := id
  invol _ := rfl
  chord_conj _ := fix.symm
theorem diameter_face_order {h u} (arc : OppositeArcs h u) (i : Fin h) :
    let D := oneMark (2*h-1) u (diameterChord h i) (diameter_valid i)
    ∃ E : SignedMarks.InFace D ≃ D.Piece (fun _=>true),
      (∀ X, E X = D.restrict X.val (fun _=>true)) ∧
      ∀ X Y, SignedMarks.ambient (SignedMarks.wholeOfFace X) (SignedMarks.wholeOfFace Y) ↔
        CellPath (E X) (E Y) := by
  let D := oneMark (2*h-1) u (diameterChord h i) (diameter_valid i)
  let S := signedOne (u:=u) (diameter_valid i) (diameter_fixed i)
  have hh : 0<h := by have := i.isLt; omega
  have flip (s : Unit → Bool) (z : Unit) : S.sector arc s z = !(s z) := turn_diameter arc i (s z)
  have pair (s t : Unit → Bool) (ne : s ≠ t) : S.sector arc s = t := by
    grind only
  let r : S.Representatives arc := ⟨fun _ => true,S.focus_primary arc⟩
  have only (t : S.Representatives arc) : t=r := by
    apply Subtype.ext
    by_contra ne
    have eq := pair _ _ ne
    have fix := S.equal_of_primary hh arc t.property (eq ▸ r.property)
    exact ne (fix.symm.trans eq)
  have nonfixed (eq : S.sector arc r.val=r.val) : False := by
    have b := congrFun eq ()
    rw [flip] at b
    contradiction
  letI : Unique (S.Representatives arc) := ⟨⟨r⟩,only⟩
  let V : S.Factor arc r ≃ D.Piece r.val :=
    ⟨Subtype.val,fun A => ⟨A,fun f => (nonfixed f).elim⟩,fun _ => rfl,fun _ => rfl⟩
  let E := ((S.orbitEquiv hh arc).trans (Equiv.piUnique (S.Factor arc))).trans V
  refine ⟨E,fun _ => rfl,?_⟩
  intro X Y
  refine (S.orbit_path hh arc X Y).trans ?_
  constructor
  · exact fun all => all r
  · intro p t
    obtain rfl := only t
    exact p
end
open Reading
section
variable {h u} (arc : OppositeArcs h u)
include arc
noncomputable def arcChord (a : Fin h) (l : ℕ) : Chord :=
  let P := rankedBoundary arc
  orderedChord (P.rank a.val) (P.rank (a.val+l))
theorem arc_bank (a : Fin h) {l} (hi : l≤h)
    (b : Bool) {x : ℕ} (hx : x<2*h) :
    let P := (rankedBoundary arc).shifted a.val (by have := a.isLt; omega)
    bank (2*h-1) u (arcChord arc a l) b (P.rank x) ↔
      (if b then x≤l else x=0 ∨ l≤x) := by
  let B := rankedBoundary arc
  let z := Cyclic.shift (2*h) a.val x
  have ah := a.isLt
  have zb : z<2*h := by dsimp [z,Cyclic.shift]; split <;> omega
  have desc := bank_rank arc (by omega : a.val<2*h) (by omega : a.val+l<2*h) zb b
  have ordered (j k y : ℕ) :
      bank (2*h-1) u (orderedChord j k) b y ↔ bank (2*h-1) u (j,k) b y := by
    rcases le_total j k with le|le
    · simp [orderedChord,min_eq_left le,max_eq_right le]
    · simp [orderedChord,min_eq_right le,max_eq_left le,bank,min_comm,max_comm]
  refine (ordered _ _ _).trans (desc.trans ?_)
  cases b <;> simp only [closedSide,Bool.false_eq_true,if_true,if_false,
    min_eq_left (Nat.le_add_right _ _), max_eq_right (Nat.le_add_right _ _)] <;>
    dsimp [z,Cyclic.shift] <;> split_ifs <;> omega
private theorem arc_diameter (i : Fin h) :
    ∃ a : Fin h,arcChord arc a h=diameterChord h i := by
  let P := rankedBoundary arc
  have hi := i.isLt
  obtain ⟨x,xb,eq⟩ := P.onto i.val (by omega)
  let a : Fin h := ⟨if x<h then x else x-h,by split <;> omega⟩
  have j : x=a.val ∨ x=a.val+h := by dsimp [a];split_ifs <;> omega
  have m := P.antipodal a.val a.isLt
  refine ⟨a,?_⟩
  change orderedChord (P.rank a.val) (P.rank (a.val+h))=(i.val,2*h-1-i.val)
  rw [m]
  rcases j with e|e <;> rw [e] at eq
  · simp [eq,orderedChord,min_eq_left (by omega : i.val≤2*h-1-i.val),max_eq_right (by omega : i.val≤2*h-1-i.val)]
  · rw [m] at eq
    have bd := P.bound a.val (by omega)
    apply Prod.ext <;> dsimp [orderedChord] <;> omega
theorem half_vertices (i : Fin h) :
    (CellCoordinates.vertices (2*h-1) (region (2*h-1) u
      (fun _ : Unit => diameterChord h i) (fun _ => true))).card=h+1 := by
  obtain ⟨a,eq⟩:=arc_diameter arc i
  have hh := a.isLt
  let B := (rankedBoundary arc).shifted a.val (by omega)
  let V := region (2*h-1) u (fun _ : Unit => diameterChord h i) (fun _=>true)
  change (CellCoordinates.vertices (2*h-1) V).card=_
  rw [←cyclicVertices_card (by omega) B V]
  have set : cyclicVertices B V=Finset.Icc 0 h := by
    ext x
    rw [mem_cyclicVertices,mem_Icc]
    constructor
    · rintro ⟨b,inside⟩
      exact ⟨zero_le _,(arc_bank arc a le_rfl true b).mp (eq ▸ inside ())⟩
    · rintro ⟨_,le⟩
      have b : x<2*h := by omega
      exact ⟨b,fun _=>eq ▸ (arc_bank arc a le_rfl true b).mpr le⟩
  rw [set,Nat.card_Icc]; omega
theorem lost_has_one_side (i : Fin h)
    {X Y : SignedMarks.Whole (2*h-1) u} (dx : diameterChord h i ∈ X.val.edges)
    (dy : diameterChord h i ∈ Y.val.edges) {e : Chord} (xe : e ∈ X.val.edges) (ye : e ∉ Y.val.edges)
    (b : Bool) :
    @onBank (2*h-1) u (diameterChord h i) b (mirror (2*h-1) e) ↔
      ¬ @onBank (2*h-1) u (diameterChord h i) b e := by
  let M := 2*h-1
  let d := diameterChord h i
  have hh : 0<h := by have := i.isLt; omega
  have ev := X.val.valid _ xe
  have alt := bank_split (X.val.compatible _ dx _ xe)
  have notBoth (p : @onBank M u d true e) (q : @onBank M u d false e) : False :=
    ye ((bank_both_eq (diameter_valid i) ev p q).symm ▸ dy)
  have turn := mirror_bank hh arc (diameter_valid i) ev (diameter_fixed i)
  cases b
  · exact (turn true).trans ⟨fun p q => notBoth p q,fun neg => alt.resolve_right neg⟩
  · exact (turn false).trans ⟨fun p q => notBoth q p,fun neg => alt.resolve_left neg⟩
end
end Polygon.MarkedCentral

namespace MarkedCut
def PairOrder {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (x y : α × β) :=
  r x.1 y.1 ∧ s x.2 y.2
theorem binary_chain_iff {α β : Type*} (r : α → α → Prop) (s : β → β → Prop)
    (rr : ∀ a, r a a) (ss : ∀ b, s b b)
    (ra : ∀ {a b}, r a b → r b a → a=b) (sa : ∀ {a b}, s a b → s b a → a=b)
    (X Y : α × β) :
    (X,Y) ∈ linearIntervalPairs (PairOrder r s) ↔
    (((X.1,Y.1) ∈ linearIntervalPairs r ∧ X.2=Y.2) ∨
     (X.1=Y.1 ∧ (X.2,Y.2) ∈ linearIntervalPairs s)) := by
  rcases X with ⟨a,b⟩
  rcases Y with ⟨c,d⟩
  simp only [linearIntervalPairs, Set.mem_setOf_eq, Prod.forall, PairOrder]
  constructor
  ·
    grind only
  · rintro (⟨⟨ac,cmp⟩,rfl⟩|⟨rfl,bd,cmp⟩) <;> constructor
    · exact ⟨ac,ss _⟩
    · rintro x z y t ⟨ax,bz⟩ ⟨xc,zb⟩ ⟨ay,bt⟩ ⟨yc,tb⟩
      grind [cmp x y ax xc ay yc,sa bz zb,sa bt tb]
    · exact ⟨rr _,bd⟩
    · rintro z x t y ⟨az,bx⟩ ⟨za,xd⟩ ⟨at',by'⟩ ⟨ta,yd⟩
      grind [cmp x y bx xd by' yd,ra az za,ra at' ta]
end MarkedCut
namespace Polygon
open MarkedCut
theorem marked_cut_chain_iff {M u d} (T U : Triangulation M u)
    (t : d ∈ T.edges) (v : d ∈ U.edges) :
    (T,U) ∈ linearIntervalPairs (UpPath) ↔
    (((restrictCell d true T t,restrictCell d true U v) ∈ linearIntervalPairs
      (CellPath) ∧ restrictCell d false T t = restrictCell d false U v) ∨
     (restrictCell d true T t = restrictCell d true U v ∧
       (restrictCell d false T t,restrictCell d false U v) ∈ linearIntervalPairs
        (CellPath))) := by
  let F := {V : Triangulation M u // d ∈ V.edges}
  let r (X Y : F) := UpPath X.val Y.val
  let X : F := ⟨T,t⟩
  let Y : F := ⟨U,v⟩
  have face : (T,U) ∈ linearIntervalPairs (UpPath) ↔
      (X,Y) ∈ linearIntervalPairs r := by
    constructor
    · intro h; exact ⟨h.1,fun p q => h.2 p.val q.val⟩
    · rintro ⟨path,chain⟩
      refine ⟨path,?_⟩
      intro p q tp pu tq qu
      exact chain ⟨p,common_chord_directed tp pu t v⟩ ⟨q,common_chord_directed tq qu t v⟩ tp pu tq qu
  let E := cutEquiv (u:=u) d (T.valid _ t)
  let l := @ReflTransGen (CellTri M u (bank M u d true)) CellUp
  let s := @ReflTransGen (CellTri M u (bank M u d false)) CellUp
  exact face.trans ((linear_interval_equiv (r:=r) (s:=PairOrder l s) E
    (fun x y => cut_order x.property y.property) X Y).trans
    (binary_chain_iff l s (fun _ => .refl) (fun _ => .refl)
      (fun p q => cellPath_antisymm p q) (fun p q => cellPath_antisymm p q) (E X) (E Y)))
end Polygon

namespace Polygon.MarkedCounts
open Local Polygon.CellCoordinates
noncomputable def commonInternal {n u} (T U : Triangulation (n+2) u) : Finset Chord :=
  (code T \ rim (n+2) u) ∩ code U
theorem commonInternal_card {n u} (T U : Triangulation (n+2) u) :
    (commonInternal T U).card = n - (code T \ code U).card := by
  have erase : (code T \ rim (n+2) u) \ code U = code T \ code U := by
    ext e; simp only [mem_sdiff]; have := @rim_in_code _ _ U e; tauto
  have add := Finset.card_sdiff_add_card_inter (code T \ rim (n+2) u) (code U)
  rw [erase,internal_card] at add
  unfold commonInternal
  omega
abbrev OrdinaryAt (n k : ℕ) (u : Coloring) :=
  {p : Triangulation (n+2) u × Triangulation (n+2) u //
    p ∈ linearIntervalPairs (UpPath) ∧
      (code p.1 \ code p.2).card = k}
abbrev AtChord (n k : ℕ) (u : Coloring) (d : Chord) :=
  {p : OrdinaryAt n k u // d ∈ commonInternal p.val.1 p.val.2}
theorem ordinary_incidence (n k : ℕ) (u : Coloring) :
    (∑ d : ↥(internalChords n u), Nat.card (AtChord n k u d.val))=(n-k)*Nat.card (OrdinaryAt n k u) := by
  let _ := polygon_finite (n+2) u
  apply count_incidence _ (fun p : OrdinaryAt n k u=>commonInternal p.val.1 p.val.2) _ _ (fun _ _=>Iff.rfl)
  · intro p;rw [commonInternal_card,p.property.2]
  · intro p;exact Finset.Subset.trans Finset.inter_subset_left (marks_sub _)
theorem lost_on_active_bank {M u d} (T U : Triangulation M u)
    (t : d ∈ T.edges) (v : d ∈ U.edges) (b : Bool)
    (fixed : restrictCell d (!b) T t = restrictCell d (!b) U v) :
    T.edges \ U.edges = (restrictCell d b T t).edges \ (restrictCell d b U v).edges := by
  ext e
  constructor
  · rintro ⟨inT,outU⟩
    rcases on_some_bank t inT b with left | right
    · exact ⟨⟨inT,left⟩,fun h => outU h.1⟩
    · have other : e ∈ (restrictCell d (!b) T t).edges := ⟨inT,right⟩
      rw [fixed] at other
      exact (outU other.1).elim
  · rintro ⟨⟨inT,side⟩,outU⟩
    exact ⟨inT,fun eU => outU ⟨eU,side⟩⟩
def lossCoordinateEquiv {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V) :
    ↥(A.edges \ B.edges) ≃ ↥((C.restrict A).edges \ (C.restrict B).edges) where
  toFun z := by
    have h := A.valid z.val z.property.1
    have undo := C.remap h.1 h.2.1 h.2.2
    refine ⟨mapPair C.index z.val,⟨C.valid_index h.1 h.2.1 h.2.2,?_⟩,?_⟩
    · simpa only [undo] using z.property.1
    · intro e
      exact z.property.2 (undo ▸ e.2)
  invFun z := ⟨mapPair C.label z.val,z.property.1.2,
    fun h => z.property.2 ⟨z.property.1.1,h⟩⟩
  left_inv z := by
    obtain ⟨v,vl,vr⟩ := A.valid z.val z.property.1
    exact Subtype.ext (C.remap v vl vr)
  right_inv z := Subtype.ext (C.unmap z.property.1.1)
theorem codeLoss_card {M u} (T U : Triangulation M u) :
    Nat.card ↥(T.edges \ U.edges) = (code T \ code U).card := by
  have e : T.edges \ U.edges = ((code T \ code U : Finset Chord) : Set Chord) := by
    ext d
    simp only [Set.mem_diff,Finset.mem_coe,mem_sdiff,mem_code]
  rw [e,Nat.card_coe_set_eq,Set.ncard_coe_finset]
theorem cell_loss {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V) :
    Nat.card ↥(A.edges \ B.edges) = (code (C.restrict A) \ code (C.restrict B)).card :=
  (card_congr (lossCoordinateEquiv C A B)).trans (codeLoss_card _ _)
theorem support_preserved_by_cut {M u d m} (T U : Triangulation M u)
    (t : d ∈ T.edges) (v : d ∈ U.edges) (b : Bool)
    (C : CellCoordinates M (bank M u d b) m)
    (fixed : restrictCell d (!b) T t = restrictCell d (!b) U v) :
    (code T \ code U).card =
      (code (C.restrict (restrictCell d b T t)) \ code (C.restrict (restrictCell d b U v))).card := by
  rw [←codeLoss_card,lost_on_active_bank T U t v b fixed]
  exact cell_loss C _ _
section
variable {M u d k} (T U : Triangulation M u) (t : d ∈ T.edges) (v : d ∈ U.edges)
include T U t v
theorem normalized_active_iff (m : Bool → ℕ)
    (C : ∀ b, CellCoordinates M (bank M u d b) (m b)) :
    ((T,U) ∈ linearIntervalPairs (UpPath) ∧
      (code T \ code U).card = k) ↔
    ∃ b : Bool, restrictCell d (!b) T t = restrictCell d (!b) U v ∧
      ((C b).restrict (restrictCell d b T t),(C b).restrict (restrictCell d b U v)) ∈
        linearIntervalPairs (UpPath) ∧
      (code ((C b).restrict (restrictCell d b T t)) \
        code ((C b).restrict (restrictCell d b U v))).card = k := by
  have line (b : Bool) :
      (restrictCell d b T t,restrictCell d b U v) ∈
        linearIntervalPairs (CellPath) ↔
      ((C b).restrict (restrictCell d b T t),(C b).restrict (restrictCell d b U v)) ∈
        linearIntervalPairs (UpPath) :=
    linear_interval_equiv ((C b).equiv u) (fun x y => (C b).path_iff x y) _ _
  constructor
  · rintro ⟨chain,rank⟩
    rcases (marked_cut_chain_iff T U t v).mp chain with ⟨l,f⟩ | ⟨f,l⟩
    · exact ⟨true,f,(line true).mp l,(support_preserved_by_cut T U t v true (C true) f).symm.trans rank⟩
    · exact ⟨false,f,(line false).mp l,(support_preserved_by_cut T U t v false (C false) f).symm.trans rank⟩
  · rintro ⟨b,f,l,rank⟩
    refine ⟨(marked_cut_chain_iff T U t v).mpr ?_,(support_preserved_by_cut T U t v b (C b) f).trans rank⟩
    cases b with
    | false => exact Or.inr ⟨f,(line false).mpr l⟩
    | true => exact Or.inl ⟨(line true).mpr l,f⟩
theorem fixed_opposite_unique (rank : (code T \ code U).card = k)
    (hk : 0 < k) {b c : Bool}
    (fb : restrictCell d (!b) T t = restrictCell d (!b) U v)
    (fc : restrictCell d (!c) T t = restrictCell d (!c) U v) : b = c := by
  have neq : T ≠ U := by
    rintro rfl
    simp at rank
    omega
  have impossible (l : restrictCell d true T t = restrictCell d true U v)
      (r : restrictCell d false T t = restrictCell d false U v) : False := by
    let E := cutEquiv (u:=u) d (T.valid _ t)
    have e : E ⟨T,t⟩ = E ⟨U,v⟩ := Prod.ext l r
    exact neq (congrArg Subtype.val (E.injective e))
  cases b <;> cases c
  · rfl
  · exact (impossible fb fc).elim
  · exact (impossible fc fb).elim
  · rfl
end
end Polygon.MarkedCounts

namespace Polygon.MarkedCentral
section
open Reading Local Polygon.MarkedCounts
noncomputable def splitIntoHalves {α : Type*} (swap : α → α)
    (sq : ∀ a, swap (swap a)=a) (pick : α → Prop)
    (other : ∀ a, pick (swap a) ↔ ¬ pick a) :
    α ≃ Bool × Subtype pick := by
  exact {
    toFun := fun a => if h : pick a then (false,⟨a,h⟩) else (true,⟨swap a,(other a).mpr h⟩)
    invFun := fun z => if z.1 then swap z.2.val else z.2.val
    left_inv := by intro a; by_cases h : pick a <;> simp [h,sq]
    right_inv := by
      rintro ⟨b,⟨a,h⟩⟩
      have neg : ¬pick (swap a) := fun m => ((other a).mp m) h
      cases b <;> simp [h,neg,sq] }
theorem diameter_loss {h u} (arc : OppositeArcs h u) (i : Fin h)
    (s : Unit → Bool) :
    let D := oneMark (2*h-1) u (diameterChord h i) (diameter_valid i)
    ∀ X Y : SignedMarks.InFace D,
      (code X.val.val \ code Y.val.val).card =
        2 * Nat.card ↥((D.restrict X.val s).edges \ (D.restrict Y.val s).edges) := by
  let D := oneMark (2*h-1) u (diameterChord h i) (diameter_valid i)
  dsimp only
  intro X Y
  let L := X.val.val.edges \ Y.val.val.edges
  let pick (a : ↥L) := @onBank (2*h-1) u (diameterChord h i) (s ()) a.val
  let swap (a : ↥L) : ↥L := ⟨mirror (2*h-1) a.val,
    X.property _ _ a.property.1,fun bad => a.property.2
      (mirror_back (X.val.val.valid _ a.property.1) ▸ Y.property _ _ bad)⟩
  have sq (a : ↥L) : swap (swap a)=a := Subtype.ext (mirror_back (X.val.val.valid _ a.property.1))
  have other (a : ↥L) : pick (swap a) ↔ ¬pick a :=
    lost_has_one_side arc i (X:=SignedMarks.wholeOfFace X) (Y:=SignedMarks.wholeOfFace Y)
      (X.val.property ()) (Y.val.property ()) a.property.1 a.property.2 (s ())
  let A := D.restrict X.val s
  let B := D.restrict Y.val s
  let f : Subtype pick ≃ ↥(A.edges \ B.edges) := {
    toFun := fun a => ⟨a.val.val,⟨a.val.property.1,fun t => by cases t; exact a.property⟩,
      fun m => a.val.property.2 m.1⟩
    invFun := fun a => ⟨⟨a.val,a.property.1.1,fun bad => a.property.2 ⟨bad,a.property.1.2⟩⟩,
      a.property.1.2 ()⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [←codeLoss_card]
  have eq := card_congr (splitIntoHalves swap sq pick other)
  rw [Nat.card_prod,card_congr f] at eq
  simpa using eq
abbrev DiameterFace {h : ℕ} (u : Coloring) (i : Fin h) :=
  SignedMarks.InFace (oneMark (2*h-1) u (diameterChord h i) (diameter_valid i))
abbrev FaceAt {h : ℕ} (u : Coloring) (i : Fin h) (k : ℕ) :=
  {p : DiameterFace u i × DiameterFace u i //
    (SignedMarks.wholeOfFace p.1,SignedMarks.wholeOfFace p.2) ∈ linearIntervalPairs SignedMarks.ambient ∧
      (code p.1.val.val \ code p.2.val.val).card=2*k}
abbrev CommonDiameterAt (h : ℕ) (u : Coloring) (k : ℕ) :=
  {p : SignedMarks.Whole (2*h-1) u × SignedMarks.Whole (2*h-1) u //
    (∃ i : Fin h, diameterChord h i ∈ p.1.val.edges ∧ diameterChord h i ∈ p.2.val.edges) ∧
    p ∈ linearIntervalPairs SignedMarks.ambient ∧ (code p.1.val \ code p.2.val).card=2*k}
theorem face_at_ordinary {n u} (arc : OppositeArcs (n+2) u) (i : Fin (n+2)) (k : ℕ) :
    ∃ v : Coloring, Nonempty (FaceAt u i k ≃ OrdinaryAt n k v) := by
  obtain ⟨F,proj,ord⟩ := diameter_face_order arc i
  let C := CellCoordinates.ofVertices (half_vertices arc i)
  let E := F.trans (C.equiv u)
  have ord' (X Y : DiameterFace u i) :
      SignedMarks.ambient (SignedMarks.wholeOfFace X) (SignedMarks.wholeOfFace Y) ↔
        UpPath (E X) (E Y) := (ord X Y).trans (C.path_iff _ _)
  have loss (X Y : DiameterFace u i) :
      (code X.val.val \ code Y.val.val).card = 2 * (code (E X) \ code (E Y)).card := by
    change _ = 2 * (code (C.restrict (F X)) \ code (C.restrict (F Y))).card
    rw [proj,proj]
    exact (diameter_loss arc i (fun _=>true) X Y).trans (congrArg (2*·) (cell_loss C _ _))
  refine ⟨_,⟨(E.prodCongr E).subtypeEquiv (fun p => ?_)⟩⟩
  change (_ ∧ (code p.1.val.val \ code p.2.val.val).card=2*k) ↔
    ((E p.1,E p.2) ∈ linearIntervalPairs (UpPath) ∧
      (code (E p.1) \ code (E p.2)).card=k)
  rw [SignedMarks.common_face_linear, linear_interval_equiv E ord',loss]
  constructor <;> rintro ⟨l,e⟩ <;> exact ⟨l,by omega⟩
theorem unique_name {h u} (arc : OppositeArcs h u) (T : Triangulation (2*h-1) u)
    {i j : Fin h} (ei : diameterChord h i ∈ T.edges) (ej : diameterChord h j ∈ T.edges) : i=j :=
  Fin.ext (congrArg Prod.fst (fixed_unique arc.opposite ei ej (diameter_fixed i) (diameter_fixed j)))
theorem physical_count {n u} (arc : OppositeArcs (n+1) u) :
    Nat.card (SignedMarks.Whole (2*(n+1)-1) u)=(2*n).choose n := by
  let X := SignedMarks.Whole (2*(n+1)-1) u
  let φ (z : Σ i : Fin (n+1),DiameterFace u i) : X := SignedMarks.wholeOfFace z.2
  have bij : Bijective φ := by
    constructor
    · rintro ⟨i,S⟩ ⟨j,T⟩ eq
      have st : S.val.val=T.val.val := congrArg Subtype.val eq
      have same := unique_name arc S.val.val (S.val.property ()) (i:=i) (j:=j)
        (show diameterChord _ j ∈ S.val.val.edges by rw [st]; exact T.val.property ())
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext st))
    · intro T
      obtain ⟨d,hd,fix⟩ := signed_diameter arc (by omega) T.val T.property
      obtain ⟨i,rfl,_⟩ := name_diameter (T.val.valid _ hd) fix
      exact ⟨⟨i,⟨⟨T.val,fun _=>hd⟩,T.property⟩⟩,rfl⟩
  have card (i : Fin (n+1)) : Nat.card (DiameterFace u i)=catalan n := by
    obtain ⟨F,_,_⟩ := diameter_face_order arc i
    let C := CellCoordinates.ofVertices (half_vertices arc i)
    exact (card_congr (F.trans (C.equiv u))).trans (polygon_count n _)
  letI : Finite (Triangulation (2*(n+1)-1) u) := polygon_finite ..
  rw [←card_congr (ofBijective φ bij),card_sigma]
  simp only [card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    catalan_eq_centralBinom_div]
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
noncomputable def diameterSumEquiv {h u} (arc : OppositeArcs h u) (k : ℕ) :
    (Σ i : Fin h, FaceAt u i k) ≃ CommonDiameterAt h u k := by
  let forget (t : Σ i : Fin h, FaceAt u i k) : CommonDiameterAt h u k :=
    ⟨(SignedMarks.wholeOfFace t.2.val.1,SignedMarks.wholeOfFace t.2.val.2),
      ⟨t.1,t.2.val.1.val.property (),t.2.val.2.val.property ()⟩,t.2.property⟩
  apply ofBijective forget
  constructor
  · rintro ⟨i,⟨⟨X,Y⟩,P⟩⟩ ⟨j,⟨⟨U,V⟩,Q⟩⟩ eq
    have ex : X.val.val=U.val.val := congrArg (fun p : CommonDiameterAt h u k => p.val.1.val) eq
    have ey : Y.val.val=V.val.val := congrArg (fun p : CommonDiameterAt h u k => p.val.2.val) eq
    have uj : diameterChord h j ∈ X.val.val.edges := by rw [ex]; exact U.val.property ()
    have names := unique_name arc X.val.val (X.val.property ()) uj
    subst j
    have mx : X=U := Subtype.ext (Subtype.ext ex)
    have my : Y=V := Subtype.ext (Subtype.ext ey)
    cases mx
    cases my
    rfl
  · rintro ⟨⟨T,U⟩,⟨i,ht,hu⟩,p⟩
    let X : DiameterFace u i := ⟨⟨T.val,fun _ => ht⟩,T.property⟩
    let Y : DiameterFace u i := ⟨⟨U.val,fun _ => hu⟩,U.property⟩
    exact ⟨⟨i,⟨(X,Y),p⟩⟩,rfl⟩
theorem common_diameter_card {n u} (arc : OppositeArcs (n+2) u) (k a : ℕ)
    (ordinary : ∀ v, Nat.card (OrdinaryAt n k v)=a) :
    Nat.card (CommonDiameterAt (n+2) u k)=(n+2)*a := by
  letI := polygon_finite (2*(n+2)-1) u
  have per (i : Fin (n+2)) : Nat.card (FaceAt u i k)=a := by
    obtain ⟨v,⟨E⟩⟩ := face_at_ordinary arc i k
    exact (card_congr E).trans (ordinary v)
  rw [←card_congr (diameterSumEquiv arc k),card_sigma]
  simp_rw [per]
  simp
end

open Reading Local Polygon.MarkedCounts
noncomputable def sharedInternal {M u} (T U : Triangulation M u) : Finset Chord :=
  (code T \ rim M u) ∩ code U
theorem shared_count {M u} (hm : 2 ≤ M) (T U : Triangulation M u) :
    (sharedInternal T U).card=M-2-(code T \ code U).card := by
  obtain ⟨t,rfl⟩ : ∃ t, M=t+2 := ⟨M-2,by omega⟩
  simpa only [sharedInternal,commonInternal,add_sub_cancel] using commonInternal_card T U
theorem mem_shared {M u} (T U : Triangulation M u) (e : Chord) :
    e ∈ sharedInternal T U ↔ (e ∈ T.edges ∧ ¬Boundary M u e) ∧ e ∈ U.edges := by
  simp [sharedInternal,mem_code,mem_rim]
theorem boundary_mirror_iff {h u} (hh : 0<h) (arc : OppositeArcs h u) {e}
    (v : Valid (2*h-1) e) :
    Boundary (2*h-1) u (mirror (2*h-1) e) ↔ Boundary (2*h-1) u e := by
  have turn {e : Chord} (b : Boundary (2*h-1) u e) : Boundary (2*h-1) u (mirror (2*h-1) e) := by
    refine ⟨mirror_valid b.1,?_⟩
    intro f vf cf
    have q := (mirror_cross hh arc b.1 (mirror_valid vf)).mp
    rw [mirror_back vf] at q
    exact b.2 _ (mirror_valid vf) (q cf)
  exact ⟨fun b => mirror_back v ▸ turn b,turn⟩
theorem arc_valid {h u} (arc : OppositeArcs h u) (a : Fin h) {l} (lo : 0<l) (hi : l<h) :
    Valid (2*h-1) (arcChord arc a l) := by
  let P := rankedBoundary arc
  have aa := a.isLt
  have p : a.val<2*h := by omega
  have q : a.val+l<2*h := by omega
  change Valid _ (orderedChord (P.rank a.val) (P.rank (a.val+l)))
  exact chord_valid_iff.mpr ⟨fun eq => (by omega : a.val≠a.val+l) (P.inj _ _ p q eq),
    by have := P.bound _ p; omega, by have := P.bound _ q; omega⟩
abbrev Gap (h : ℕ) := {l : ℕ // 2≤l ∧ l<h}
private abbrev Name (h : ℕ) := Gap h × Fin h
private def shortKey (h : ℕ) (e : Chord) : ℕ × ℕ :=
  let forward := e.2-e.1<h
  let start := if forward then e.1 else e.2
  (if forward then e.2-e.1 else 2*h-(e.2-e.1),
   if start<h then start else start-h)
private def raw (h l a : ℕ) : Chord := (a,a+l)
private theorem raw_props {h l a} (aa : a<h) (lo : 2≤l) (hi : l<h) :
    Valid (2*h-1) (raw h l a) ∧ Valid (2*h-1) (turnChord h (raw h l a)) ∧
    shortKey h (raw h l a)=(l,a) ∧ shortKey h (turnChord h (raw h l a))=(l,a) ∧
    turnChord h (raw h l a)≠raw h l a := by
  by_cases low : a+l<h
  · have ord : a+h≤a+l+h := by omega
    have gap : a+l+h-(a+h)=l := by omega
    simp [raw,shortKey,Valid,aa,hi,gap,turnChord,imageChord,halfTurn,low,min_eq_left ord,max_eq_right ord]; omega
  · have ord : a+l-h≤a+h := by omega
    have gap : a+h-(a+l-h)=2*h-l := by omega
    simp [raw,shortKey,Valid,aa,hi,gap,turnChord,imageChord,halfTurn,low,min_eq_right ord,max_eq_left ord,show ¬2*h-l<h by omega]; omega
private theorem raw_internal {h l a} (aa : a<h) (lo : 2≤l) (hi : l<h) :
    ¬Boundary (2*h-1) lowerSide (raw h l a) := by
  have v := (raw_props aa lo hi).1
  rw [cyclic_boundary v.1 v.2]
  dsimp [raw]; omega
private theorem raw_decode {h} {x y : ℕ} (xy : x<y) (yb : y<2*h)
    (inside : ¬(y=x+1 ∨ x=0 ∧ y=2*h-1)) (nd : y≠x+h) :
    let t := shortKey h (x,y)
    2≤t.1 ∧ t.1<h ∧ t.2<h ∧
      ((x,y)=raw h t.1 t.2 ∨ (x,y)=turnChord h (raw h t.1 t.2)) := by
  simp only [raw,turnChord,imageChord,halfTurn,shortKey,Prod.mk.injEq]
  split_ifs
  all_goals omega
section
variable {h u} (arc : OppositeArcs h u)
include arc
private noncomputable def physicalKey (d : Chord) : ℕ × ℕ :=
  shortKey h (imageChord (rankedBoundary arc).unrank d)
private def represents (d : Chord) (g : Name h) :=
  d=arcChord arc g.2 g.1.val ∨ d=mirror (2*h-1) (arcChord arc g.2 g.1.val)
private theorem named_key (g : Name h) {d} (match_ : represents arc d g) :
    physicalKey arc d=(g.1.val,g.2.val) := by
  let P := rankedBoundary arc
  let e := raw h g.1.val g.2.val
  obtain ⟨v,w,key,turn,_⟩ := raw_props g.2.isLt g.1.property.1 g.1.property.2
  have hh : 0<h := by have := g.2.isLt; omega
  have top : imageChord P.rank e=arcChord arc g.2 g.1.val := rfl
  rcases match_ with eq|eq
  · rw [eq,←top]
    exact (congrArg (shortKey h) (unrank_rank_chord hh P v)).trans key
  · rw [eq,←top,←rank_turn_mirror hh P v]
    exact (congrArg (shortKey h) (unrank_rank_chord hh P w)).trans turn
private theorem names_unique {d} {g f : Name h}
    (a : represents arc d g) (b : represents arc d f) : g=f := by
  have eq := (named_key arc g a).symm.trans (named_key arc f b)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
end
private theorem get_name {h u d} (hh : 0<h) (arc : OppositeArcs h u) (v : Valid (2*h-1) d)
    (inside : ¬Boundary (2*h-1) u d) (nd : mirror (2*h-1) d≠d) :
    ∃ g : Name h, represents arc d g := by
  let P := rankedBoundary arc
  let e := imageChord P.unrank d
  have w : Valid (2*h-1) e := image_valid_unrank hh P v
  have back : imageChord P.rank e=d := rank_unrank_chord hh P v
  have bad : ¬Boundary (2*h-1) lowerSide e :=
    fun bd => inside (back ▸ (pull_boundary_iff hh P w).mp bd)
  have fixed : turnChord h e≠e := by
    intro eq
    apply nd
    rw [←back,←rank_turn_mirror hh P w,eq]
  obtain ⟨x,y⟩ := e
  have xy := w.1
  have yb := w.2
  change x<y at xy
  change y≤2*h-1 at yb
  have noGap : y≠x+h := by
    intro eq
    apply fixed
    change (min (halfTurn h x) (halfTurn h y),max (halfTurn h x) (halfTurn h y))=(x,y)
    simp only [halfTurn,Prod.mk.injEq]; split_ifs <;> omega
  have edges := raw_decode xy (by omega) (fun bd => bad ((cyclic_boundary xy yb).mpr bd)) noGap
  let t := shortKey h (x,y)
  let g : Name h := (⟨t.1,edges.1,edges.2.1⟩,⟨t.2,edges.2.2.1⟩)
  have rv := (raw_props g.2.isLt g.1.property.1 g.1.property.2).1
  have top : imageChord P.rank (raw h t.1 t.2)=arcChord arc g.2 g.1.val := rfl
  refine ⟨g,?_⟩
  rcases edges.2.2.2 with a|a
  · exact Or.inl (back.symm.trans ((congrArg (imageChord P.rank) a).trans top))
  · exact Or.inr (back.symm.trans ((congrArg (imageChord P.rank) a).trans
      ((rank_turn_mirror hh P rv).trans (congrArg (mirror (2*h-1)) top))))
private theorem named_internal {h u} (arc : OppositeArcs h u) (g : Name h) :
    ¬Boundary (2*h-1) u (arcChord arc g.2 g.1.val) := by
  have hh : 0<h := by have := g.2.isLt; omega
  have b := raw_internal g.2.isLt g.1.property.1 g.1.property.2
  exact (pull_boundary_iff hh (rankedBoundary arc) (raw_props g.2.isLt g.1.property.1 g.1.property.2).1).not.mp b
private def reverseGap (h : ℕ) : Gap h ≃ Fin (h-2) where
  toFun g := ⟨h-g.val-1,by have := g.property; omega⟩
  invFun i := ⟨h-1-i.val,by have := i.isLt; omega⟩
  left_inv g := Subtype.ext (by have := g.property; dsimp; omega)
  right_inv i := Fin.ext (by have := i.isLt; dsimp; omega)
private noncomputable instance (h : ℕ) : Fintype (Gap h) := Fintype.ofEquiv (Fin (h-2)) (reverseGap h).symm
abbrev CommonMarks {h u} (arc : OppositeArcs h u) (X Y : SignedMarks.Whole (2*h-1) u) :=
  {g : Name h // arcChord arc g.2 g.1.val ∈ X.val.edges ∧ arcChord arc g.2 g.1.val ∈ Y.val.edges}
theorem common_orbit_count {h u} (hh : 2≤h) (arc : OppositeArcs h u)
    (X Y : SignedMarks.Whole (2*h-1) u) (no : NoSharedDiameter X Y) :
    (sharedInternal X.val Y.val).card=2*Nat.card (CommonMarks arc X Y) := by
  let M := 2*h-1
  let F := sharedInternal X.val Y.val
  let d (g : Name h) := arcChord arc g.2 g.1.val
  have turn {e} (m : e∈F) : mirror M e∈F := by
    obtain ⟨⟨x,b⟩,y⟩ := (mem_shared _ _ _).mp m
    exact (mem_shared _ _ _).mpr ⟨⟨X.property _ _ x,fun z=>b ((boundary_mirror_iff (by omega) arc (X.val.valid _ x)).mp z)⟩,Y.property _ _ y⟩
  have mem (g : CommonMarks arc X Y) : d g.val∈F :=
    (mem_shared _ _ _).mpr ⟨⟨g.property.1,named_internal arc g.val⟩,g.property.2⟩
  let choose : Bool × CommonMarks arc X Y → ↥F := fun z =>
    if z.1 then ⟨mirror M (d z.2.val),turn (mem z.2)⟩ else ⟨d z.2.val,mem z.2⟩
  have rep (b : Bool) (g : CommonMarks arc X Y) : represents arc (choose (b,g)).val g.val := by
    cases b <;> simp [choose,represents,d,M]
  have bij : Bijective choose := by
    constructor
    · rintro ⟨i,g⟩ ⟨j,t⟩ eq
      have match_ := rep i g
      rw [eq] at match_
      have same : g=t := Subtype.ext (names_unique arc match_ (rep j t))
      subst t
      have edge := congrArg Subtype.val eq
      have nf := no _ g.property.1
      cases i <;> cases j <;> first | rfl | exact (nf edge g.property.2).elim | exact (nf edge.symm g.property.2).elim
    · intro e
      obtain ⟨⟨x,ins⟩,y⟩ := (mem_shared _ _ _).mp e.property
      obtain ⟨g,eq|eq⟩ := get_name (by omega) arc (X.val.valid _ x) ins (fun f=>no _ x f y)
      · exact ⟨(false,⟨g,eq ▸ x,eq ▸ y⟩),Subtype.ext eq.symm⟩
      · have rev := turn e.property
        rw [eq,mirror_back (arc_valid arc g.2 (by have := g.1.property.1; omega) g.1.property.2)] at rev
        have p := (mem_shared _ _ _).mp rev
        exact ⟨(true,⟨g,p.1.1,p.2⟩),Subtype.ext eq.symm⟩
  simpa [F,Nat.card_prod] using card_congr (ofBijective choose bij).symm
abbrev CentralAt (h : ℕ) (u : Coloring) (k : ℕ) :=
  {p : SignedMarks.Whole (2*h-1) u × SignedMarks.Whole (2*h-1) u //
    NoSharedDiameter p.1 p.2 ∧ p ∈ linearIntervalPairs SignedMarks.ambient ∧
      (code p.1.val \ code p.2.val).card=2*k-1}
theorem marked_central_card {h u} (hh : 2 ≤ h) (arc : OppositeArcs h u) {k}
    (hk : 0<k) :
    Nat.card ((p : CentralAt h u k) × CommonMarks arc p.val.1 p.val.2) =
      (h-1-k)*Nat.card (CentralAt h u k) := by
  letI := polygon_finite (2*h-1) u
  letI := ofFinite (CentralAt h u k)
  have each (p : CentralAt h u k) : Nat.card (CommonMarks arc p.val.1 p.val.2)=h-1-k := by
    have both := common_orbit_count hh arc p.val.1 p.val.2 p.property.1
    rw [shared_count (by omega),p.property.2.2] at both
    omega
  rw [card_sigma]
  simp_rw [each]
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]
end Polygon.MarkedCentral
namespace Reading
open A344228.Polygon
theorem geometric_card {n} (ω : Word n) : Nat.card (SignedTri ω) = (2*n).choose n := by
  have c := MarkedCentral.physical_count (reading_arcs ω)
  rwa [show 2*(n+1)-1=2*n+1 by omega] at c
end Reading
namespace Local
open A344228.Polygon
theorem size_model (r : ℕ) (c : Bool) (u : Coloring) (h : c=true → ArcTest r u) :
    Nat.card (localModel (lastRank r c) u c)=count r c := by
  cases c
  · exact (card_congr ordinaryModel).trans (MarkedCounts.marked_polygon_count r u)
  · obtain ⟨l,rt,op⟩ := h rfl
    have dim : 2*(r+1)-1 = 2*r+1 := by omega
    have arc : OppositeArcs (r+1) u := ⟨l,dim ▸ rt,fun i lo hi=>by rw [dim] at hi ⊢; exact op ⟨i,hi⟩ lo⟩
    have v := MarkedCentral.physical_count arc
    rw [dim] at v
    exact (card_congr centralModel).trans v
end Local

namespace MarkedChord
section
open PowerSeries
def ballot (p m : ℕ) := (2*m+p).choose m
private noncomputable def origin : ℕ⟦X⟧ := catalanSeries + derivative ℕ catalanSeries * X
private theorem origin_coeff (m : ℕ) : coeff m origin = ballot 0 m := by
  have weighted (S : ℕ⟦X⟧) : coeff m (derivative ℕ S * X) = coeff m S * m := by
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_mul_X,coeff_derivative]; simp
  rw [origin,map_add,weighted,catalanSeries_coeff]
  change catalan m + catalan m * m = (2*m+0).choose m
  rw [Nat.add_zero]
  change catalan m + catalan m * m = Nat.centralBinom m
  rw [←succ_mul_catalan_eq_centralBinom]
  ring
section
variable (p m : ℕ)
private theorem coeff_ballot : coeff m (origin * catalanSeries ^ p) = ballot p m := by
  induction m generalizing p with
  | zero => simp [ballot,coeff_zero_eq_constantCoeff_apply,origin]
  | succ m ih =>
    induction p with
    | zero => simpa only [pow_zero,mul_one] using origin_coeff (m+1)
    | succ p ip =>
      have split : origin * catalanSeries^(p+1) =
          origin*catalanSeries^p + (origin*catalanSeries^(p+2))*X := by
        calc
          _ = (origin*catalanSeries^p) * (catalanSeries^2*X+1) := by
            rw [catalanSeries_sq_mul_X_add_one,pow_succ]; ring
          _ = _ := by ring
      rw [split,map_add,coeff_succ_mul_X,ip,ih]
      unfold ballot
      rw [show 2*(m+1)+(p+1)=(2*m+(p+2))+1 by omega,
        show 2*(m+1)+p=2*m+(p+2) by omega,
        Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega
theorem ballot_cut :
    ∑ i ∈ Finset.range (m+1), ballot p i * catalan (m+1-i) = (2*(m+1)+p).choose m := by
  have conv : ballot (p+1) (m+1) =
      ∑ i ∈ Finset.range (m+1+1), ballot p i * catalan (m+1-i) := by
    rw [←coeff_ballot,pow_succ,←mul_assoc,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f:=fun i j => coeff i (origin*catalanSeries^p) * coeff j catalanSeries)]
    apply sum_congr rfl
    intro i _
    rw [coeff_ballot,catalanSeries_coeff]
  rw [Finset.sum_range_succ,Nat.sub_self,catalan_zero,mul_one] at conv
  change (2*(m+1)+(p+1)).choose (m+1) = _ + (2*(m+1)+p).choose (m+1) at conv
  rw [show 2*(m+1)+(p+1)=(2*(m+1)+p)+1 by omega,Nat.choose_succ_succ] at conv
  simp only [Nat.succ_eq_add_one] at conv
  omega
theorem ballot_marked :
    (m+1) * ballot p (m+1) = (m+p+2) *
      ∑ i ∈ Finset.range (m+1), ballot p i * catalan (m+1-i) := by
  rw [ballot_cut]
  have e := Nat.choose_succ_right_eq (2*(m+1)+p) m
  rw [show 2*(m+1)+p-m=m+p+2 by omega] at e
  simpa only [ballot,Nat.mul_comm] using e
end
end

def ordinaryBase (k : ℕ) := if k=1 then 1 else 2
def centralBase (k : ℕ) := ordinaryBase k * k + (if k=2 then 1 else 0)
theorem central_ballot {n k : ℕ} (hk : k ≤ n) :
    ballot k (n-k) = centralFaces n k := by
  unfold ballot centralFaces
  rw [show 2*(n-k)+k=2*n-k by omega]
  exact Nat.choose_symm_of_eq_add (by omega : 2*n-k=(n-k)+n)
theorem shared_ballot {n k : ℕ} (hk : k ≤ n) :
    (if k<n then (n+1)*ballot (k+2) (n-1-k) else 0) = ordinaryFaces n k := by
  unfold ballot ordinaryFaces
  by_cases small : k<n
  · rw [if_pos small,show 2*(n-1-k)+(k+2)=2*n-k by omega]
    congr 1
    exact Nat.choose_symm_of_eq_add (by omega : 2*n-k=(n-1-k)+(n+1))
  · rw [if_neg small,Nat.choose_eq_zero_of_lt (by omega : 2*n-k<n+1),Nat.mul_zero]
theorem total_of_layers (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ)
    (layers : ∀ k, 1 ≤ k → k ≤ n → f k =
      ordinaryBase k * (if k<n then (n+1)*ballot (k+2) (n-1-k) else 0) +
      centralBase k * ballot k (n-k)) :
    (2*n).choose n + (∑ j ∈ Finset.range n, f (j+1)) =
      (2*n).choose n*(2*n+1)/2 + n*(2*n-2).choose n + (n-1)*(2*n-2).choose (n+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  let first := (2*m+1).choose (m+1)
  let near := (2*m+2).choose (m+2)
  let term (j : ℕ) := (2*m+1-j).choose (m+1)
  have sum : ∑ j ∈ Finset.range (m+1), term j = near := by
    rw [←Finset.sum_range_reflect]
    convert Nat.sum_range_add_choose m (m+1) using 1
    · apply sum_congr rfl
      intro j hj
      dsimp [term]
      congr 1
      have := mem_range.mp hj
      omega
    · dsimp [near]; congr 1 <;> omega
  have weights (j) (hj : j∈Finset.range (m+1)) :
      f (j+1)+(if j=0 then (m+1)*first else 0) =
      2*(m+1)*term j+(if j=1 then centralFaces (m+1) 2 else 0) := by
    have le : j+1 ≤ m+1 := mem_range.mp hj
    rw [layers _ (by omega) le,shared_ballot le,central_ballot le]
    have h := face_weight (m+1) (j+1) le
    rw [show 2*(m+1)-(j+1)=2*m+1-j by omega] at h
    rcases j with _|(_|j) <;> simp [centralBase,ordinaryBase,first,term] at h ⊢ <;> nlinarith only [h]
  have total := sum_congr rfl weights
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)),←mul_sum,sum] at total
  have fix : (if 1∈Finset.range (m+1) then centralFaces (m+1) 2 else 0)=centralFaces (m+1) 2 := by
    cases m <;> simp [centralFaces]
  rw [fix] at total
  have center : (2*m+2).choose (m+1)=2*first := by
    rw [Nat.choose_succ_succ, Nat.choose_symm_of_eq_add (show 2*m+1=m+(m+1) by omega)]
    exact (two_mul _).symm
  have row : near = first + ((2*m).choose (m+1)+(2*m).choose (m+2)) := by
    change (2*m+1+1).choose ((m+1)+1)=_
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ (2*m) (m+1)]
  have ratio := Nat.choose_succ_right_eq (2*m+2) (m+1)
  change near*(m+2)=_ at ratio
  rw [center,show 2*m+2-(m+1)=m+1 by omega] at ratio
  simp only [centralFaces,show 2*(m+1)=2*m+2 by omega,add_sub_cancel] at total
  simp only [show 2*(m+1)=2*m+2 by omega,add_sub_cancel,center,
    Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  nlinarith only [total,ratio,row,congrArg (m*·) row]
end MarkedChord

namespace Polygon.MarkedCentral
section
open Reading Local Polygon.MarkedCounts MarkedChord
private abbrev W (n : ℕ) (u : Coloring) := SignedMarks.Whole (2*(n+1)-1) u
private abbrev Chains (n : ℕ) (u : Coloring) :=
  {p : W n u × W n u // p ∈ linearIntervalPairs SignedMarks.ambient}
private abbrev Parts (n : ℕ) (u : Coloring) :=
  W n u ⊕ ((j : Fin n) ×
    (CommonDiameterAt (n+1) u (j.val+1) ⊕ CentralAt (n+1) u (j.val+1)))
theorem loss_le_rank {M u} (hm : 2 ≤ M) (X Y : Triangulation M u) :
    (code X \ code Y).card ≤ M-2 := by
  obtain ⟨r,rfl⟩ : ∃ r, M=r+2 := ⟨M-2,by omega⟩
  simpa only [internal_card,add_sub_cancel] using
    (card_le_card (Finset.sdiff_subset_sdiff_right (u:=code X) (rim_in_code Y)))
theorem loss_zero_eq {M u} {X Y : Triangulation M u} (zero : (code X \ code Y).card=0) : X=Y := by
  have sub : code X ⊆ code Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)
  exact Triangulation.eq_of_subset (fun e he=>(mem_code _ e).mp (sub ((mem_code _ e).mpr he)))
section
variable {n u} (hn : 0<n) (arc : OppositeArcs (n+1) u) (X Y : W n u)
include hn arc X Y
private theorem classify (ne : X≠Y) :
    ∃ j : Fin n, ((∃ i : Fin (n+1), diameterChord (n+1) i ∈ X.val.edges ∧
          diameterChord (n+1) i ∈ Y.val.edges) ∧
        (code X.val \ code Y.val).card=2*(j.val+1)) ∨
      (NoSharedDiameter X Y ∧ (code X.val \ code Y.val).card=2*(j.val+1)-1) := by
  let L := (code X.val \ code Y.val).card
  have positive : 0<L := Nat.pos_of_ne_zero (fun zero => ne (Subtype.ext (loss_zero_eq zero)))
  have bound : L ≤ 2*(n+1)-1-2 := loss_le_rank (by omega) X.val Y.val
  by_cases co : ∃ i : Fin (n+1), diameterChord (n+1) i ∈ X.val.edges ∧ diameterChord (n+1) i ∈ Y.val.edges
  · obtain ⟨i,t,v⟩ := co
    let A : DiameterFace u i := ⟨⟨X.val,fun _ => t⟩,X.property⟩
    let B : DiameterFace u i := ⟨⟨Y.val,fun _ => v⟩,Y.property⟩
    have even := diameter_loss arc i (fun _=>false) A B
    change L = 2 * _ at even
    refine ⟨⟨L/2-1,by omega⟩,Or.inl ⟨⟨i,t,v⟩,?_⟩⟩
    change L=2*(L/2-1+1)
    omega
  · have no : NoSharedDiameter X Y := by
      intro d dx fixed dy
      obtain ⟨i,r,_⟩ := name_diameter (X.val.valid _ dx) fixed
      exact co ⟨i,by simpa only [r] using dx,by simpa only [r] using dy⟩
    have parity := common_orbit_count (by omega) arc X Y no
    rw [shared_count (by omega)] at parity
    change 2*(n+1)-1-2-L = 2*_ at parity
    refine ⟨⟨L/2,by omega⟩,Or.inr ⟨no,?_⟩⟩
    change L=2*(L/2+1)-1
    omega
theorem no_shared_full
    (e : (code X.val \ code Y.val).card=2*n-1) : NoSharedDiameter X Y := by
  have ne : X≠Y := by rintro rfl;rw [Finset.sdiff_self,Finset.card_empty] at e;omega
  obtain ⟨j,hit|hit⟩ := classify hn arc X Y ne
  · have := hit.2;omega
  · exact hit.1
end
private def forgetLayer {n u} : Parts n u → Chains n u
  | .inl X => ⟨(X,X),.refl,fun _ _ _ ax xb _ => Or.inl (ReflTransGen.trans ax xb)⟩
  | .inr ⟨_,.inl p⟩ => ⟨p.val,p.property.2.1⟩
  | .inr ⟨_,.inr p⟩ => ⟨p.val,p.property.2.1⟩
private noncomputable def layerEquiv {n u} (hn : 0<n) (arc : OppositeArcs (n+1) u) :
    Parts n u ≃ Chains n u := by
  apply ofBijective forgetLayer
  constructor
  · intro q t eq
    have same := congrArg Subtype.val eq
    have ranks := congrArg (fun p : Chains n u=>(code p.val.1.val \ code p.val.2.val).card) eq
    rcases q with X|⟨i,a|a⟩ <;> rcases t with Y|⟨j,b|b⟩ <;> dsimp [forgetLayer] at ranks
    · exact congrArg Sum.inl (congrArg Prod.fst same)
    all_goals try rw [a.property.2.2] at ranks
    all_goals try rw [b.property.2.2] at ranks
    all_goals try simp only [Finset.sdiff_self,Finset.card_empty] at ranks
    all_goals try omega
    all_goals
      have eq : i=j := Fin.ext (by omega)
      subst j
      have ab : a=b := Subtype.ext same
      cases ab; rfl
  · rintro ⟨⟨X,Y⟩,lin⟩
    by_cases eq : X=Y
    · subst Y; exact ⟨Sum.inl X,rfl⟩
    obtain ⟨j,common|apart⟩ := classify hn arc X Y eq
    · exact ⟨Sum.inr ⟨j,Sum.inl ⟨(X,Y),common.1,lin,common.2⟩⟩,rfl⟩
    · exact ⟨Sum.inr ⟨j,Sum.inr ⟨(X,Y),apart.1,lin,apart.2⟩⟩,rfl⟩
theorem geometric_layers {n : ℕ} (hn : 0<n) (ω : Word n) :
    geometricCount ω = (2*n).choose n +
      ∑ j ∈ Finset.range n, (Nat.card (CommonDiameterAt (n+1) (upper ω) (j+1)) +
        Nat.card (CentralAt (n+1) (upper ω) (j+1))) := by
  let u := upper ω
  have dim : 2*(n+1)-1=2*n+1 := by omega
  have chainCount : geometricCount ω=Nat.card (Chains n u) := by
    unfold geometricCount Chains W
    rw [←Nat.card_coe_set_eq,dim] <;> rfl
  have diag : Nat.card (W n u)=(2*n).choose n := by
    unfold W; rw [dim]; exact geometric_card ω
  letI := polygon_finite (2*(n+1)-1) u
  haveI : ∀ j : Fin n, Finite (CommonDiameterAt (n+1) u (j.val+1) ⊕ CentralAt (n+1) u (j.val+1)) :=
    fun _ => inferInstance
  rw [chainCount,←card_congr (layerEquiv hn (reading_arcs ω))]
  unfold Parts
  rw [Nat.card_sum,diag,card_sigma]
  simp_rw [Nat.card_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => Nat.card (CommonDiameterAt (n+1) u (j+1)) +
    Nat.card (CentralAt (n+1) u (j+1))) n]
end

open Reading Local Polygon.MarkedCounts MarkedChord
theorem full_loss_iff {M u} (hm : 2 ≤ M) (X Y : Triangulation M u) :
    (code X \ code Y).card=M-2 ↔ Spanning X Y := by
  have bound := loss_le_rank hm X Y
  have count := shared_count hm X Y
  rw [show (code X \ code Y).card=M-2 ↔ (sharedInternal X Y).card=0 by omega,
    Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp only [mem_shared,Spanning]
  grind only
theorem physical_full {M u c} (hm : 2<M) (p : localModel M u c × localModel M u c) :
    p∈ProperSpans M u c ↔ p∈linearIntervalPairs modelOrder ∧ (code p.1.val \ code p.2.val).card=M-2 := by
  change (_ ∧ _ ∧ Spanning _ _) ↔ _
  rw [←full_loss_iff hm.le]
  constructor
  · exact And.right
  · rintro ⟨l,e⟩
    refine ⟨fun same=>?_,l,e⟩
    rw [same,Finset.sdiff_self,Finset.card_empty] at e
    omega
theorem ordinary_base_of_spans {k u} (hk : 0<k)
    (base : (ProperSpans (k+2) u false).ncard=ordinaryBase k) :
    Nat.card (OrdinaryAt k k u)=ordinaryBase k := by
  let E := @ordinaryModel (k+2) u
  have corr : ↥(ProperSpans (k+2) u false) ≃ OrdinaryAt k k u :=
    (E.prodCongr E).subtypeEquiv (fun p => by
      rw [physical_full (by omega)]
      exact and_congr (linear_interval_equiv (r:=modelOrder) (s:=UpPath)
        E (fun _ _=>Iff.rfl) p.1 p.2) (by change _ = k+2-2 ↔ (code p.1.val \ code p.2.val).card=k; simp only [add_sub_cancel]))
  rw [←Nat.card_coe_set_eq] at base
  exact (card_congr corr).symm.trans base
theorem central_base_of_spans {k u} (hk : 0<k) (arc : OppositeArcs (k+1) u)
    (base : (ProperSpans (2*k+1) u true).ncard=centralBase k) :
    Nat.card (CentralAt (k+1) u k)=centralBase k := by
  let M := 2*(k+1)-1
  let E := @centralModel M u
  have size : M-2=2*k-1 := by dsimp [M]; omega
  have corr : ↥(ProperSpans M u true) ≃ CentralAt (k+1) u k :=
    (E.prodCongr E).subtypeEquiv (fun p => by
      rw [physical_full (by dsimp [M];omega),size]
      have transfer := linear_interval_equiv (r:=modelOrder) (s:=SignedMarks.ambient)
        E (fun _ _=>Iff.rfl) p.1 p.2
      change _ ↔ NoSharedDiameter (E p.1) (E p.2) ∧ _ ∧ _
      constructor
      · rintro ⟨l,e⟩
        exact ⟨no_shared_full hk arc (E p.1) (E p.2) e,transfer.mp l,e⟩
      · rintro ⟨_,l,e⟩; exact ⟨transfer.mpr l,e⟩)
  have same : M=2*k+1 := by dsimp [M]; omega
  have initial : Nat.card ↥(ProperSpans M u true)=centralBase k := by
    rw [Nat.card_coe_set_eq,same]
    exact base
  exact (card_congr corr).symm.trans initial
end Polygon.MarkedCentral

namespace Local.SampleOrder
open Polygon Reading
def signature (M : ℕ) (u : Coloring) (E : State) : Finset (ℕ×ℕ) :=
  ((Finset.range M) ×ˢ (Finset.range M)).filter fun p =>
    0<p.1 ∧ p.1<p.2 ∧ ∀ e∈E,belowCut u e p.2=false → belowCut u e p.1=false

def orderBits (M : ℕ) (u : Coloring) (V : List State) : List (List Bool) :=
  let L:=V.map (signature M u)
  L.map fun s=> L.map fun t=> decide (s⊆t)

def bounded (A : List (List Bool)) (i j : ℕ) := (A.getD i []).getD j false

def intervalList (A : List (List Bool)) (s t : ℕ) := (List.range A.length).filter fun i=>
  bounded A s i && bounded A i t

def proper (V : List State) (b : State) (A : List (List Bool)) (s t : ℕ) : Bool :=
  s != t && decide (V.getD s ∅ ∩ V.getD t ∅=b) && bounded A s t &&
    let I:=intervalList A s t
    I.all fun x=> I.all fun y=> bounded A x y || bounded A y x

def potential (top : ℕ) (rows : List (List Step)) (I : List ℕ) (v : ℕ) : ℕ×ℕ :=
  let steps:=I.flatMap fun x=> (rows.getD x []).filter fun e=>I.contains e.1 && decide (e.1≤v)
  (I.idxOf v,steps.foldl (fun m e=>m &&& e.2) top)

def testPair (r : ℕ) (c : Bool) (A : List (List Bool)) (rows : List (List Step))
    (s t : ℕ) : Bool :=
  let I:=intervalList A s t
  let top:=bits (List.range (2*lastRank r c+2))
  let P:=potential top rows I
  P s == (0,top) && (pivotSize (P t).2 == 1 || (c && r==2 && (P t).1==3)) &&
    I.all fun x=> (rows.getD x []).all fun e=> !I.contains e.1 ||
      P e.1 == ((P x).1+1,(P x).2 &&& e.2)

def goodPairs (V : List State) (b : State) (A : List (List Bool)) :=
  (pairs V.length).filter fun p=>proper V b A p.1 p.2

def inspected (r : ℕ) (c : Bool) (u : Coloring) (V : List State) : Bool :=
  let M:=lastRank r c
  let A:=orderBits M u V
  let rows:=V.map (graphRow (rules M u c) V)
  let K:=goodPairs V (rim M u) A
  K.all (fun p=>testPair r c A rows p.1 p.2) && (!(c && r==2) || K.length==5)

structure Ticket (r : ℕ) (c : Bool) (u : Coloring) where
  V : List State
  full : Complete V (lastRank r c) u c
  checks : inspected r c u V=true

def condition (r : ℕ) (c : Bool) (d : ℕ) : Prop :=
  let u:=decoration r c d
  let V:=auditVertices r c u
  V.Nodup ∧ (∀ k∈V, real (lastRank r c) u c k) ∧ V.length=count r c ∧
    (c=true → ArcTest r u) ∧ inspected r c u V=true

instance (r c d) : Decidable (condition r c d) := by unfold condition;dsimp only;infer_instance

def make {r c d} (h : condition r c d) : Ticket r c (decoration r c d) :=
  ⟨_,of_card h.1 h.2.1 ((size_model _ _ _ h.2.2.2.1).trans h.2.2.1.symm),h.2.2.2.2⟩
theorem signature_congr {M u v E} (valid : ∀ e∈E, Valid M e) (same : SameInterior M u v) :
    signature M u E = signature M v E := by
  have bb {e : Chord} (hv : Valid M e) {k} (lo:0<k) (hi:k<M) : belowCut u e k=belowCut v e k := by
    have h1 : e.1<e.2 := hv.1
    have h2 : e.2≤M := hv.2
    unfold belowCut
    split <;> first | apply same <;> omega | skip
    split <;> first | apply same <;> omega | rw [same k lo hi]
  ext ⟨a,b⟩
  simp only [signature,mem_filter,Finset.mem_product,mem_range]
  constructor <;> rintro ⟨⟨ha,hb⟩,lo,ab,h⟩ <;> refine ⟨⟨ha,hb⟩,lo,ab,fun e he=>?_⟩
  · rw [← bb (valid e he) lo ha,← bb (valid e he) (by omega : 0<b) hb]
    exact h e he
  · rw [bb (valid e he) lo ha,bb (valid e he) (by omega : 0<b) hb]
    exact h e he

def Ticket.move {r c u v} (t : Ticket r c u) (same : SameInterior (lastRank r c) u v) : Ticket r c v := by
  have mats : orderBits (lastRank r c) u t.V=orderBits (lastRank r c) v t.V := by
    have sameList : t.V.map (signature (lastRank r c) u)=t.V.map (signature (lastRank r c) v) := by
      apply List.map_congr_left
      intro E he
      obtain ⟨Z,rfl⟩:=(t.full.2 E).mp he
      exact signature_congr (fun e m=>Z.val.valid e ((mem_code _ _).mp m)) same
    simp only [orderBits,sameList]
  refine ⟨t.V,t.full.move same,?_⟩
  simpa only [inspected,←mats,←rim_congr same,←rules_congr (c:=c) same] using t.checks
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a2 (d : Fin 8) : Ticket 2 false (decoration 2 false d.val) :=
  make (by fin_cases d <;> decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a3 (d : Fin 16) : Ticket 3 false (decoration 3 false d.val) :=
  make (by fin_cases d <;> decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b2 (d : Fin 4) : Ticket 2 true (decoration 2 true d.val) :=
  make (by fin_cases d <;> decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def b3 (d : Fin 8) : Ticket 3 true (decoration 3 true d.val) :=
  make (by fin_cases d <;> decide +kernel)
theorem sig_bit {M u} (T : Triangulation M u) (a b : ℕ) :
    (a,b) ∈ signature M u (code T) ↔
    Inside M a ∧ Inside M b ∧ a<b ∧ (FanClock.clock T).time b < (FanClock.clock T).time a := by
  rw [signature,mem_filter,Finset.mem_product]
  simp only [mem_range,mem_code]
  have cmp (ha : Inside M a) (hb : Inside M b) (ab : a<b) :
      (FanClock.clock T).time b < (FanClock.clock T).time a ↔
        ∀ e∈T.edges,belowCut u e b=false → belowCut u e a=false := by
    exact ((canonicalTime_lt_iff T hb ha).trans (by simp [canonical, ab.not_gt])).trans
      (CutOrder.forced_iff T ha hb ab)
  unfold Inside at *
  constructor
  · rintro ⟨⟨am,bm⟩,a0,ab,eh⟩
    exact ⟨⟨a0,am⟩,⟨by omega,bm⟩,ab,(cmp ⟨a0,am⟩ ⟨by omega,bm⟩ ab).mpr eh⟩
  · rintro ⟨ha,hb,ab,h⟩
    exact ⟨⟨ha.2,hb.2⟩,ha.1,ab,(cmp ha hb ab).mp h⟩

theorem order_sig {M u c} (X Y : localModel M u c) :
    modelOrder X Y ↔ signature M u (code X.val) ⊆ signature M u (code Y.val) := by
  have ord : modelOrder X Y ↔ ClockLE (FanClock.clock X.val) (FanClock.clock Y.val) :=
    by
      refine ⟨FanClock.clock_mono,fun le => ?_⟩
      simpa only [modelOrder,FanClock.clock_sweeps] using ClockOrder.reach u (FanClock.clock X.val) (FanClock.clock Y.val) (fun a ha=>(canonicalTime_bounds X.val ha).2) le
  rw [ord]
  constructor
  · intro le p hp
    obtain ⟨ha,hb,ab,inv⟩ := (sig_bit _ p.1 p.2).mp hp
    exact (sig_bit _ p.1 p.2).mpr ⟨ha,hb,ab,le _ _ ha hb ab inv⟩
  · intro inc a b ha hb ab inv
    exact ((sig_bit _ a b).mp (inc ((sig_bit _ a b).mpr ⟨ha,hb,ab,inv⟩))).2.2.2

section
variable {M u c V} (h : Complete V M u c)
include h
theorem bound_order (X Y : localModel M u c) :
    bounded (orderBits M u V) (modelsEquiv h X).val (modelsEquiv h Y).val =true ↔ modelOrder X Y := by
  have get (Z : localModel M u c) : V[(modelsEquiv h Z).val] = code Z.val :=
    (List.getD_eq_getElem _ _ (modelsEquiv h Z).isLt).symm.trans (index_value h Z)
  simp [bounded,orderBits,List.getD_eq_getElem, (modelsEquiv h X).isLt,(modelsEquiv h Y).isLt,get,order_sig]

theorem in_interval (X Y Z : localModel M u c) :
    (modelsEquiv h Z).val∈intervalList (orderBits M u V) (modelsEquiv h X).val (modelsEquiv h Y).val ↔
      modelOrder X Z ∧ modelOrder Z Y := by
  simp [intervalList,orderBits,List.mem_filter,←bound_order h, (modelsEquiv h Z).isLt,bounded]

theorem proper_geom (X Y : localModel M u c) :
    proper V (rim M u) (orderBits M u V) (modelsEquiv h X).val (modelsEquiv h Y).val =true ↔
      (X,Y)∈ProperSpans M u c := by
  let E:=modelsEquiv h
  let A:=orderBits M u V
  let I:=intervalList A (E X).val (E Y).val
  have within {i} (hi:i∈I) : i<V.length := by simpa [I,intervalList,A,orderBits] using (List.mem_filter.mp hi).1
  have cover (i) (hi:i∈I) : ∃ Z : localModel M u c,(E Z).val=i := ⟨E.symm ⟨i,within hi⟩,by simp⟩
  have n : (E X).val≠(E Y).val ↔ X≠Y := not_congr ⟨fun z=>E.injective (Fin.ext z),fun z=>z ▸ rfl⟩
  simp only [proper,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,index_value h,←spans_iff,bound_order h]
  change (((E X).val≠(E Y).val ∧ _) ∧ _) ∧ (∀ a∈I,∀ b∈I,_) ↔ _
  rw [n]
  constructor
  · rintro ⟨⟨⟨ne,sp⟩,xy⟩,lin⟩
    refine ⟨ne,⟨xy,fun A B xa ay xb by' => ?_⟩,sp⟩
    exact (lin _ ((in_interval h X Y A).mpr ⟨xa,ay⟩) _ ((in_interval h X Y B).mpr ⟨xb,by'⟩)).imp
      (bound_order h A B).mp (bound_order h B A).mp
  · rintro ⟨ne,⟨xy,lin⟩,sp⟩
    refine ⟨⟨⟨ne,sp⟩,xy⟩,?_⟩
    intro i hi j hj
    obtain ⟨S,rfl⟩:=cover i hi
    obtain ⟨T,rfl⟩:=cover j hj
    obtain ⟨xs,sy⟩:=(in_interval h X Y S).mp hi
    obtain ⟨xt,ty⟩:=(in_interval h X Y T).mp hj
    exact (lin S T xs sy xt ty).imp (bound_order h S T).mpr (bound_order h T S).mpr
theorem pair_mem (X Y :localModel M u c) :
    ((modelsEquiv h X).val,(modelsEquiv h Y).val)∈goodPairs V (rim M u) (orderBits M u V) ↔ (X,Y)∈ProperSpans M u c := by
  simp [goodPairs,pairs,proper_geom h,(modelsEquiv h X).isLt,(modelsEquiv h Y).isLt]

end
theorem five {u} (t : Ticket 2 true u) : (ProperSpans 5 u true).ncard=5 := by
  let E:=modelsEquiv t.full
  let S:=goodPairs t.V (rim 5 u) (orderBits 5 u t.V)
  have n : S.Nodup := (List.nodup_range.product List.nodup_range).filter _
  let f (z : ProperSpans 5 u true) : {p // p∈S} :=
    ⟨((E z.val.1).val,(E z.val.2).val),(pair_mem t.full _ _).mpr z.property⟩
  have inj : Injective f := by
    intro a b h
    obtain ⟨x,y⟩:=Prod.mk.inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (E.injective (Fin.ext x)) (E.injective (Fin.ext y)))
  have sur : Function.Surjective f := by
    rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨hi,hj⟩ : i<t.V.length ∧ j<t.V.length := by simpa [S,goodPairs,pairs] using (List.mem_filter.mp h).1
    let x:=E.symm ⟨i,hi⟩
    let y:=E.symm ⟨j,hj⟩
    have hit : ((E x).val,(E y).val)=(i,j) := by simp [x,y]
    exact ⟨⟨(x,y),(pair_mem t.full _ _).mp (hit ▸ h)⟩,Subtype.ext hit⟩
  change Nat.card ↥(ProperSpans 5 u true)=_
  rw [card_congr (ofBijective f ⟨inj,sur⟩),←card_congr (List.Nodup.getEquiv S n),Nat.card_fin]
  have cond:=t.checks
  simp only [inspected,Bool.and_eq_true] at cond
  simpa [S,lastRank] using cond.2
theorem row_hit {M u c V} (full : Complete V M u c) (S T : localModel M u c) (q : Quad M)
    (ex : ExchangeAt c q S.val T.val) :
    ((modelsEquiv full T).val,(rule u c q).label)∈
      (V.map (graphRow (rules M u c) V)).getD (modelsEquiv full S).val [] := by
  let E:=modelsEquiv full
  have get : V[(E S).val]=code S.val := (List.getD_eq_getElem _ _ (E S).isLt).symm.trans (index_value full S)
  change ((E T).val,_)∈(V.map (graphRow (rules M u c) V)).getD (E S).val []
  rw [List.getD_eq_getElem _ _ (by simpa using (E S).isLt : (E S).val < (V.map (graphRow (rules M u c) V)).length),List.getElem_map,get,mem_graphRow,index_value full T]
  obtain ⟨ho,hn⟩:=(exchange_iff_code c q S.val T.val).mp ex
  exact ⟨(E T).isLt,rule u c q,mem_map.mpr ⟨q,mem_quadList q,rfl⟩,ho,hn,rfl⟩

private theorem step_order {k c u} (anti : c=true → OppositeArcs (k+1) u)
    {S T : localModel (lastRank k c) u c} {q} (ex : ExchangeAt c q S.val T.val) : modelOrder S T := by
  cases c with
  | false => exact .single ((ordinary_iff _ _).mpr ⟨q,ex⟩)
  | true =>
    have solve {j} (h:j=2*(k+1)-1) {X Y:localModel j u true} {l} (e:ExchangeAt true l X.val Y.val) : modelOrder X Y := by
      subst j
      exact orbit_to_path ((exchange_rise (by omega) (anti rfl) (centralModel X).property (centralModel Y).property).mpr ⟨l,e⟩)
    exact solve (by change 2*k+1=_;omega) ex

theorem verify {k c u m} (t : Ticket k c u) (anti : c=true → OppositeArcs (k+1) u) (pos : 0 < m)
    (F : ℕ→localModel (lastRank k c) u c) (Q : ℕ→Quad (lastRank k c))
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (ok : (F 0,F m)∈ProperSpans (lastRank k c) u c) :
    (∃! p,∀ i < m,p∈pivots c (Q i)) ∨ (c=true ∧ k=2 ∧ m=3) := by
  let M:=lastRank k c
  let A:=orderBits M u t.V
  let rows:=t.V.map (graphRow (rules M u c) t.V)
  let f i := (modelsEquiv t.full (F i)).val
  let I:=intervalList A (f 0) (f m)
  let top:=bits (List.range (2*M+2))
  let P:=potential top rows I
  have val:=t.checks
  simp only [inspected,Bool.and_eq_true,List.all_eq_true] at val
  have test : testPair k c A rows (f 0) (f m)=true :=
    val.1 _ ((pair_mem t.full _ _).mpr ok)
  simp only [testPair,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,Bool.not_eq_true',
    beq_iff_eq] at test
  obtain ⟨⟨init,done_⟩,step⟩ := test
  have mono (i j) (ij:i≤j) (jm:j ≤ m) : modelOrder (F i) (F j) := by
    induction j,ij using Nat.le_induction with
    | base => exact .refl
    | succ j h ih => exact (ih (by omega)).trans (step_order anti (ex j (by omega)))
  have inn (i) (hi:i ≤ m) : f i∈I := (in_interval t.full _ _ _).mpr ⟨mono _ _ (by omega) hi,mono _ _ hi le_rfl⟩
  have jump (i) (hi:i < m) : P (f (i+1))=((P (f i)).1+1,(P (f i)).2 &&& (rule u c (Q i)).label) := by
    have z := step _ (inn i hi.le) _ (row_hit t.full _ _ _ (ex i hi))
    exact z.resolve_left (by simpa using inn (i+1) (by omega))
  have inv (i) (hi:i ≤ m) : (P (f i)).1=i ∧ ∀ p,(P (f i)).2.testBit p=true ↔
      top.testBit p=true ∧ ∀ j < i,p∈pivots c (Q j) := by
    induction i with
    | zero => simp [show P (f 0)=(0,top) from init]
    | succ i ih =>
      obtain ⟨depth,mask⟩:=ih (by omega)
      rw [jump i (by omega)]
      simp only [depth,true_and,Nat.testBit_land,Bool.and_eq_true,mask,rule_label]
      intro p
      constructor
      · rintro ⟨⟨bound,previous⟩,last⟩
        refine ⟨bound,fun j hj=>?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
        · exact previous j h
        · exact last
      · rintro ⟨bound,all⟩
        exact ⟨⟨bound,fun j h=>all j (by omega)⟩,all i (by omega)⟩
  obtain ⟨depth,mask⟩:=inv m le_rfl
  rcases done_ with one|rare
  · left
    apply (existsUnique_congr (fun p => ?_)).mp (pivotSize_one.mp one)
    rw [mask]
    refine ⟨And.right,fun all=>⟨?_,all⟩⟩
    have hp:=all 0 pos
    have i:= (Q 0).ij; have j:=(Q 0).jc; have b:=(Q 0).bound
    simp only [pivots,mem_insert,mem_singleton] at hp
    rw [bits_test,List.mem_range]
    change p < 2 * lastRank k c +2
    split at hp <;> omega
  · exact Or.inr ⟨rare.1.1,rare.1.2,depth ▸ rare.2⟩
theorem ticket (r : ℕ) (hr : 2 ≤ r ∧ r≤3) (c : Bool) (u : Coloring)
    (hs : c=true → ∀ k, 0 < k → k < 2*r+1 → u (2*r+1-k)=!(u k)) : Nonempty (Ticket r c u) := by
  have tables (z : Bool) (d : Fin (decorationCount r z)) : Ticket r z (decoration r z d.val) := by
    by_cases two : r=2
    · subst r; cases z
      · exact a2 d
      · exact b2 d
    · have three : r=3 := by omega
      subst r; cases z
      · exact a3 d
      · exact b3 d
  obtain ⟨d,same⟩ := represented_decoration r c u hs
  exact ⟨(tables c d).move same⟩
end Local.SampleOrder

namespace Local.CentralSmall
open Polygon Reading
theorem local_check {M k c u m} (size : M=lastRank k c) (rk : 2≤k ∧ k≤3)
    (anti : c=true → OppositeArcs (k+1) u) (pos : 0 < m)
    (F : ℕ→localModel M u c) (Q : ℕ→Quad M)
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (ne : F 0≠F m) (sp : Spanning (F 0).val (F m).val)
    (lin : (F 0,F m)∈linearIntervalPairs modelOrder) :
    (∃! p,∀ i < m,p∈pivots c (Q i)) ∨ (c=true ∧ k=2 ∧ m=3) := by
  subst M
  obtain ⟨A⟩ := SampleOrder.ticket k rk c u (fun flag => by
    simpa only [show 2*(k+1)-1=2*k+1 by omega] using (anti flag).opposite)
  exact SampleOrder.verify A anti pos F Q ex ⟨ne,lin,sp⟩
end Local.CentralSmall

namespace Local.OrdinarySmall
open Polygon Reading
private theorem pivot_range {M u c m p} {F : ℕ→localModel M u c} {Q : ℕ→Quad M}
    (step : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (tag : ∀ i < m, p∈pivots c (Q i)) : ReflTransGen (IndexedStep p) (F 0) (F m) :=
  range_path (fun i hi=>⟨Q i,tag i hi,step i hi⟩) (zero_le _) le_rfl
section
variable {α : Type*} (P : ℕ→α→Prop)
include α
theorem glue_windows {m width : ℕ} (wide : 3≤width) (fits : width ≤ m)
    (parts : ∀ a b, a+b ≤ m → (b=2 ∨ b=width) → ∃! p,∀ i<b,P (a+i) p) :
    ∃! p,∀ i < m,P i p := by
  have grow (k) (lo : width≤k) (hi : k ≤ m) : ∃! p,∀ i<k,P i p := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases first : k+1=width
      · simpa [first] using parts 0 width (by omega) (Or.inr rfl)
      obtain ⟨p,pref,unique⟩ := ih (by omega) (by omega)
      let a := k+1-width
      have top : a+width=k+1 := by dsimp [a]; omega
      obtain ⟨q,tail,_⟩ := parts a width (by omega) (Or.inr rfl)
      obtain ⟨t,_,force⟩ := parts a 2 (by omega) (Or.inl rfl)
      have equal := (force q (fun i h => tail i (by omega))).trans
        (force p (fun i h => pref (a+i) (by omega))).symm
      refine ⟨p,?_,fun z hz => unique z (fun i h => hz i (by omega))⟩
      intro i hi
      by_cases front : i<k
      · exact pref i front
      · simpa only [equal,show a+(width-1)=i by omega] using tail (width-1) (by omega)
  exact grow m fits le_rfl

end
end Local.OrdinarySmall

namespace Polygon.MarkedCentral

section
open Reading
section
variable {h u} (arc : OppositeArcs h u)
include arc
theorem arc_compatible (a : Fin h) {l} (hi : l<h) :
    ¬Crosses (2*h-1) u (arcChord arc a l) (mirror (2*h-1) (arcChord arc a l)) := by
  let P := rankedBoundary arc
  have aa := a.isLt
  have q : a.val+l<2*h := by omega
  have r : a.val<2*h := by omega
  have bnd {x} (v : x<2*h) : halfTurn h x<2*h := by unfold halfTurn; split <;> omega
  have mir : mirror (2*h-1) (arcChord arc a l)=
      orderedChord (P.rank (halfTurn h a.val)) (P.rank (halfTurn h (a.val+l))) := by
    rw [P.opposite r,P.opposite q]
    apply Prod.ext <;> dsimp [mirror,arcChord,orderedChord,P] <;> omega
  rw [mir]
  intro cross
  have raw := (P.cross_iff r q (bnd r) (bnd q)).mpr (positioned_sorted.mp cross)
  unfold halfTurn Alternates at raw
  split_ifs at raw <;> omega
noncomputable def doubleMark (a : Fin h) {l} (lo : 0<l) (hi : l<h) :
    Marks Bool (2*h-1) u where
  chord b := if b then mirror (2*h-1) (arcChord arc a l) else arcChord arc a l
  valid b := by cases b; exact arc_valid arc a lo hi; exact mirror_valid (arc_valid arc a lo hi)
  compatible b c := by
    cases b <;> cases c <;> simp only [if_false,if_true,reduceCtorEq]
    · unfold Crosses Alternates; omega
    · exact arc_compatible arc a hi
    · exact fun p => arc_compatible arc a hi (alternates_comm p)
    · unfold Crosses Alternates; omega
noncomputable def doubleCode (d : Chord) (b c : Bool) (j : Bool) : Bool :=
  if j then turnSide arc d c else b
end
section
variable {h u} (arc : OppositeArcs h u) (a : Fin h) {l} (lo : 0<l) (hi : l<h)
include arc a lo hi
noncomputable def signedDouble :
    SignedMarks (doubleMark arc a lo hi) where
  focus := doubleCode arc (arcChord arc a l) true false
  conjugate := Bool.not
  invol b := by cases b <;> rfl
  chord_conj b := by cases b; rfl; exact (mirror_back (arc_valid arc a lo hi)).symm
theorem double_turn
    (b c : Bool) :
    let S := signedDouble arc a lo hi
    let name := doubleCode arc (arcChord arc a l)
    S.sector arc (name b c)=name c b := by
  funext j
  cases j
  · exact turnSide_twice (by have := a.isLt; omega) arc (arc_valid arc a lo hi) c
  · rfl
theorem double_region
    (b c : Bool) {x} (hx : x<2*h) :
    let P := (rankedBoundary arc).shifted a.val (by have := a.isLt; omega)
    let D := doubleMark arc a lo hi
    region (2*h-1) u D.chord (doubleCode arc (arcChord arc a l) b c) (P.rank x) ↔
      (if b then x≤l else x=0 ∨ l≤x) ∧
      (if c then h≤x ∧ x≤h+l else x≤h ∨ h+l≤x) := by
  let P := (rankedBoundary arc).shifted a.val (by have := a.isLt; omega)
  let d := arcChord arc a l
  have hh : 0<h := by omega
  have ht : halfTurn h x<2*h := by unfold halfTurn; split <;> omega
  have inv : halfTurn h (halfTurn h x)=x := by unfold halfTurn; split_ifs <;> omega
  have second := bank_turn hh arc (arc_valid arc a lo hi) (P.bound _ ht) c
  rw [←P.opposite ht,inv] at second
  have q := (second.trans (arc_bank arc a hi.le c ht))
  have mate : bank (2*h-1) u (mirror (2*h-1) d) (turnSide arc d c) (P.rank x) ↔
      (if c then h≤x ∧ x≤h+l else x≤h ∨ h+l≤x) := by
    apply q.trans
    cases c <;> simp only [if_false,if_true,reduceCtorEq] <;> unfold halfTurn <;> split_ifs <;> omega
  constructor
  · intro mem
    exact ⟨(arc_bank arc a hi.le b hx).mp (mem false),mate.mp (mem true)⟩
  · rintro ⟨z,w⟩ j
    cases j
    · exact (arc_bank arc a hi.le b hx).mpr z
    · exact mate.mpr w
theorem double_sizes
    (b c : Bool) :
    let D := doubleMark arc a lo hi
    let s := doubleCode arc (arcChord arc a l) b c
    (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord s)).card =
      if b then (if c then 0 else l+1) else (if c then l+1 else 2*(h-l+1)) := by
  let P := (rankedBoundary arc).shifted a.val (by have := a.isLt; omega)
  let D := doubleMark arc a lo hi
  let s := doubleCode arc (arcChord arc a l) b c
  let V := region (2*h-1) u D.chord s
  change (CellCoordinates.vertices (2*h-1) V).card = _
  rw [←cyclicVertices_card (by omega : 0<h) P V]
  have mem (x) : x∈cyclicVertices P V ↔ x<2*h ∧ (if b then x≤l else x=0 ∨ l≤x) ∧
      (if c then h≤x ∧ x≤h+l else x≤h ∨ h+l≤x) := by
    rw [mem_cyclicVertices]
    exact and_congr_right (fun hx => double_region arc a lo hi b c hx)
  cases b <;> cases c <;> simp only [if_false,if_true,reduceCtorEq] at mem ⊢
  · let L := Finset.Ioo 0 l
    let R := Finset.Ioo h (h+l)
    have eq : cyclicVertices P V=Finset.range (2*h) \ (L∪R) := by
      ext x; rw [mem]; simp only [L,R,mem_sdiff,mem_range,mem_union,mem_Ioo]; omega
    have sub : L∪R⊆Finset.range (2*h) := by
      intro x; simp only [L,R,mem_union,mem_Ioo,mem_range]; omega
    have sep : Disjoint L R := disjoint_left.mpr (fun x hx rx=>by
      have a := (mem_Ioo.mp hx).2; have b := (mem_Ioo.mp rx).1; omega)
    rw [eq,Finset.card_sdiff_of_subset sub,Finset.card_union_of_disjoint sep,Finset.card_range]
    simp only [L,R,Nat.card_Ioo]; omega
  · have eq : cyclicVertices P V=Finset.Icc h (h+l) := by
      ext x; rw [mem,mem_Icc]; omega
    rw [eq,Nat.card_Icc]; omega
  · have eq : cyclicVertices P V=Finset.Icc 0 l := by
      ext x; rw [mem,mem_Icc]; omega
    rw [eq,Nat.card_Icc]; omega
  · have eq : cyclicVertices P V=∅ := by
      ext x; rw [mem]; simp only [Finset.notMem_empty,iff_false]; omega
    simp [eq]
end
theorem doubleCode_surj {h u} (arc : OppositeArcs h u) {d}
    (hh : 0<h) (v : Valid (2*h-1) d) (s : Bool → Bool) :
    ∃ b c, s=doubleCode arc d b c := by
  refine ⟨s false,turnSide arc (mirror (2*h-1) d) (s true),?_⟩
  funext j
  cases j
  · rfl
  · have key := turnSide_twice hh arc (mirror_valid v) (s true)
    rw [mirror_back v] at key
    exact key.symm
end

open Reading Local Polygon.MarkedCounts
def pairCondition {M u} (k : ℕ) (X Y : SignedMarks.Whole M u) : Prop :=
  NoSharedDiameter X Y ∧ (X,Y)∈linearIntervalPairs SignedMarks.ambient ∧
  (code X.val \ code Y.val).card=2*k-1
variable {ι : Type*} [Finite ι] {h u} {D : Marks ι (2*h-1) u}
section
variable {S : SignedMarks D} (hh : 0<h) (arc : OppositeArcs h u) (X Y : SignedMarks.InFace D) (r : S.Representatives arc) (fix : S.sector arc r.val=r.val)
include fix S hh arc X Y
theorem loss_in_fixed (same : ∀ t,t≠r→S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t) :
    X.val.val.edges \ Y.val.val.edges = (D.restrict X.val r.val).edges \ (D.restrict Y.val r.val).edges := by
  have keeps (q : S.Representatives arc) (ne : q.val≠r.val) {e} (he : e∈(D.restrict X.val q.val).edges) : e∈Y.val.val.edges := by
    have eq : D.restrict X.val q.val=D.restrict Y.val q.val := congrArg Subtype.val (same q (ne ∘ congrArg Subtype.val))
    rw [eq] at he;exact he.1
  ext e
  constructor
  · rintro ⟨xe,ye⟩
    obtain ⟨s,he⟩ : ∃ s, e∈(D.restrict X.val s).edges :=
      (congrArg (fun Z:D.Face=>e∈Z.val.edges) (D.equiv.symm_apply_apply X.val)).mpr xe
    by_cases eq : s=r.val
    · exact ⟨eq ▸ he,fun m=>ye m.1⟩
    exfalso
    apply ye
    rcases S.primary_or hh arc s with p|p
    · exact keeps ⟨s,p⟩ eq he
    · apply (symm_mem Y.property (X.val.val.valid _ xe)).mp
      apply keeps ⟨_,p⟩ (fun z=>eq (by simpa only [S.sector_invol hh arc,fix] using congrArg (S.sector arc) z))
      exact (S.coherent_iff hh arc X.val).mpr X.property s e he
  · rintro ⟨⟨xe,b⟩,ye⟩; exact ⟨xe,fun m=>ye ⟨m,b⟩⟩
theorem central_support 
    (same : ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t)
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    let E := S.centralFactorEquiv hh arc r fix C
    let F := S.orbitEquiv hh arc
    (code X.val.val \ code Y.val.val).card = (code (E (F X r)).val \ code (E (F Y r)).val).card := by
  dsimp only
  rw [←codeLoss_card,←codeLoss_card,loss_in_fixed hh arc X Y r fix same]
  exact card_congr (lossCoordinateEquiv C _ _)
section
variable {j} (hj : 0<j) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (2*j-1))
include hj C
theorem central_diameter_iff :
    let E := S.centralFactorEquiv hh arc r fix C
    let F := S.orbitEquiv hh arc
    NoSharedDiameter (SignedMarks.wholeOfFace X) (SignedMarks.wholeOfFace Y) ↔
      NoSharedDiameter (E (F X r)) (E (F Y r)) := by
  let E := S.centralFactorEquiv hh arc r fix C
  let F := S.orbitEquiv hh arc
  let stable (x : ℕ) (xm : x≤2*h-1) (m : region (2*h-1) u D.chord r.val x) :
      region (2*h-1) u D.chord r.val (2*h-1-x) := S.fixed_stable hh arc fix xm m
  have valid {Z : SignedMarks.InFace D} {d} (z : d∈(E (F Z r)).val.edges) : Valid (2*j-1) d :=
    (E (F Z r)).val.valid _ z
  have up {Z : SignedMarks.InFace D} {d} (z : d∈(E (F Z r)).val.edges) :
      CellCoordinates.mapPair C.label d ∈ Z.val.val.edges := by
    change Valid (2*j-1) d ∧ _ ∈ (D.restrict Z.val r.val).edges at z
    exact z.2.1
  have turn {d} (v : Valid (2*j-1) d) (m : mirror (2*j-1) d=d) :
      mirror (2*h-1) (CellCoordinates.mapPair C.label d)=CellCoordinates.mapPair C.label d := by
    rw [←C.mapPair_opposite stable v,m]
  constructor
  · intro no d dx fd dy
    exact no _ (up dx) (turn (valid dx) fd) (up dy)
  · intro no d dx fd dy
    obtain ⟨e,ex,fe⟩ := signed_diameter (C.induced_arcs arc stable) hj (E (F X r)).val (E (F X r)).property
    have eq := fixed_unique arc.opposite (up ex) dx (turn (valid ex) fe) fd
    exact no e ex fe ⟨valid ex,eq.symm ▸ dy,ex.2.2⟩
theorem centre_active
    (k : ℕ) :
    let F := S.orbitEquiv hh arc
    let E := S.centralFactorEquiv hh arc r fix C
    pairCondition k (SignedMarks.wholeOfFace X) (SignedMarks.wholeOfFace Y) ↔
      pairCondition k (E (F X r)) (E (F Y r)) ∧ ∀ t, t≠r → F X t=F Y t := by
  let F := S.orbitEquiv hh arc
  let E := S.centralFactorEquiv hh arc r fix C
  have no := central_diameter_iff hh arc X Y r fix hj C
  have line := linear_interval_equiv E (S.central_factor_path hh arc r fix C) (F X r) (F Y r)
  have chain := S.chain_iff hh arc X Y
  constructor
  · rintro ⟨n,l,s⟩
    have neq : F X r≠F Y r := by
      intro e
      obtain ⟨d,m,f⟩ := signed_diameter (C.induced_arcs arc (fun _=>S.fixed_stable hh arc fix)) hj (E (F X r)).val (E (F X r)).property
      exact no.mp n d m f (e ▸ m)
    have L := chain.mp l
    have rest t (ne : t≠r) : F X t=F Y t := by by_contra d; exact ne (L.2 d neq)
    exact ⟨⟨no.mp n,line.mp (L.1 r),(central_support hh arc X Y r fix rest C).symm.trans s⟩,rest⟩
  · rintro ⟨⟨n,l,s⟩,rest⟩
    refine ⟨no.mpr n,chain.mpr ⟨fun t => ?_,?_⟩,(central_support hh arc X Y r fix rest C).trans s⟩
    · by_cases e : t=r
      · subst t; exact line.mpr l
      change (F X t,F Y t)∈linearIntervalPairs _
      rw [rest t e]
      exact ⟨.refl,fun _ _ _ a b _=>Or.inl (a.trans b)⟩
    · intro a da b db
      have atR t (d : F X t≠F Y t) : t=r := by by_contra e; exact d (rest t e)
      exact (atR a da).trans (atR b db).symm
end
end
end Polygon.MarkedCentral

namespace Polygon.CentralSmall
open A344228.Reading A344228.Local
private theorem locked {τ : Type*} (z : τ) (a b A B : τ→ℕ) {p} (hp : p=a z)
    (sep : ∀ i j,a i≠b j) (left : ∀ i j,A i=A j ↔ a i=a j)
    (right : ∀ i j,B i=B j ↔ b i=b j) (mem : ∀ i,p=a i ∨ p=b i)
    (unique : ∀ q,(∀ i,q=a i ∨ q=b i)→q=p) : ∃! v,∀ i,v=A i ∨ v=B i := by
  have tag (i) := (mem i).resolve_right (fun h=>sep z i (hp.symm.trans h))
  have f (i) := (left z i).mpr (hp.symm.trans (tag i))
  refine ⟨A z,fun i=>Or.inl (f i),?_⟩
  intro v hv
  by_contra ne
  have other (i) := (hv i).resolve_left (fun h=>ne (h.trans (f i).symm))
  exact sep z z (hp.symm.trans (unique (b z) (fun i=>Or.inr ((right z i).mp ((other z).symm.trans (other i))))).symm)
theorem roleTransfer {τ : Type*} (z : τ) {a b A B : τ→ℕ}
    (sep : ∀ i j,a i≠b j) (left : ∀ i j,A i=A j ↔ a i=a j)
    (right : ∀ i j,B i=B j ↔ b i=b j) (local_ : ∃! p,∀ i,p=a i ∨ p=b i) :
    ∃! v,∀ i,v=A i ∨ v=B i := by
  obtain ⟨p,mem,uniq⟩:=local_
  rcases mem z with h|h
  · exact locked z a b A B h sep left right mem uniq
  · simpa only [or_comm] using locked z b a B A h (fun i j=>(sep j i).symm) right left
      (fun i=>(mem i).symm) (fun q h=>uniq q (fun i=>(h i).symm))

theorem lift_common_pivot {ι τ : Type*} [Finite ι] {h u m} {D : Marks ι (2*h-1) u}
    (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (Q : τ→Quad m) (z : τ) (local_ : ∃! p,∀ i,p∈pivots (S.centralFlag arc r) (Q i)) :
    ∃! v,∀ i,v∈pivots true (C.mapQuad (Q i)) := by
  have j i := (Q i).jc.le.trans (Q i).bound
  have l i := (Q i).ij.le.trans (j i)
  have inj {x y} (hx:x ≤ m) (hy:y ≤ m) (e:C.label x=C.label y) : x=y :=
    (C.leftInv x hx).symm.trans ((congrArg C.index e).trans (C.leftInv y hy))
  by_cases fixed:S.sector arc r.val=r.val
  · have opposite i := C.opposite_label (fun x hx=>S.fixed_stable hh arc fixed hx) (j i)
    simp only [pivots,SignedMarks.centralFlag,fixed,if_true,mem_insert,mem_singleton,CellCoordinates.mapQuad,←opposite] at local_ ⊢
    obtain ⟨p,good,only⟩:=local_
    refine ⟨C.label p,fun i=>(good i).imp (congrArg C.label) (congrArg C.label),?_⟩
    intro y ys
    have dec i : C.index y=(Q i).i ∨ C.index y=m-(Q i).j := by
      rcases ys i with e|e
      · exact Or.inl (e ▸ C.leftInv _ (l i))
      · exact Or.inr (e ▸ C.leftInv _ (sub_le ..))
    have eq:=only _ dec
    rw [←eq]
    rcases ys z with e|e <;> rw [e,C.leftInv _ (by first | exact l z | exact sub_le ..)]
  · simp only [pivots,SignedMarks.centralFlag,fixed,if_false,Bool.false_eq_true,if_true,mem_insert,mem_singleton,CellCoordinates.mapQuad] at local_ ⊢
    apply roleTransfer z (a:=fun i=>(Q i).i) (b:=fun i=>m+1+(Q i).j) (fun i k=>by have := l i;omega) _ _ local_
    · intro i k
      exact ⟨inj (l i) (l k),congrArg C.label⟩
    · intro i k
      have v:=(C.valid _ (j i)).1
      have w:=(C.valid _ (j k)).1
      constructor
      · intro e
        have t:=inj (j i) (j k) (by omega)
        omega
      · intro e
        rw [show (Q i).j=(Q k).j by omega]
end Polygon.CentralSmall

namespace Polygon.DoubleOrdinary
open A344228.Local A344228.Reading A344228.Polygon.MarkedCentral

private theorem local_window {M u m} (length : 2≤ m) (short : m≤3) (p : ℕ→Triangulation M u) (b : ℕ→Quad M)
    (ex : ∀ i < m, ExchangeAt false (b i) (p i) (p (i+1)))
    (lin : (p 0,p m)∈linearIntervalPairs (UpPath)) : ∃! v, ∀ i < m, v∈pivots false (b i) := by
  have pos : 0 < m := by omega
  have walk i (hi : i < m) := (ordinary_iff _ _).mpr ⟨b i,ex i hi⟩
  let D := commonMarks (p 0) (p m)
  let w (i : ℕ) : D.Face := ⟨p (min i m),fun j => common_chord_directed
    (range_path walk (show 0 ≤ min i m by omega) (Nat.min_le_right ..))
    (range_path walk (Nat.min_le_right ..) le_rfl) j.property.1 j.property.2⟩
  have val i (hi : i ≤ m) : (w i).val=p i := congrArg p (min_eq_left hi)
  have first : w 0=commonLeft (p 0) (p m) := Subtype.ext (val _ (by omega))
  have last : w m=commonRight (p 0) (p m) := Subtype.ext (val _ le_rfl)
  let f i := D.equiv (w i)
  have lface : (w 0,w m)∈linearIntervalPairs (fun x y : D.Face => UpPath x.val y.val) := by
    refine ⟨?_,?_⟩
    · dsimp only; rw [val 0 (by omega),val m le_rfl]; exact lin.1
    · intro x y; dsimp only; rw [val 0 (by omega),val m le_rfl]; exact lin.2 x.val y.val
  have ll := (linear_interval_equiv (s:=fun a b : ∀ t, D.Piece t => ∀ t, CellPath (a t) (b t)) D.equiv (D.path_iff) _ _).mp lface
  have lines := (product_linear_iff (fun s (A B : D.Piece s) => CellPath A B)
    (fun _ _ => .refl) (fun _ _ _ a b => cellPath_antisymm a b) (f 0) (f m)).mp ll
  letI : ∀ s,PartialOrder (D.Piece s) := fun _=>{le:=CellPath,le_refl:=fun _=>.refl,le_trans:=fun _ _ _=>ReflTransGen.trans,le_antisymm:=fun _ _=>cellPath_antisymm}
  have mono i j (ij:i ≤ j) (jm:j ≤ m) := (D.path_iff (w i) (w j)).mp
    (show UpPath (w i).val (w j).val by rw [val _ (ij.trans jm),val _ jm];exact range_path walk ij jm)
  let G i s := EdgeStep u (b i) (f i s).edges (f (i+1) s).edges
  have step i (hi:i < m) : ∃ s,G i s ∧ f i s<f (i+1) s := by
    have e: EdgeStep u (b i) (w i).val.edges (w (i+1)).val.edges := by
      rw [val _ hi.le,val _ (by omega)];exact (Local.exchange_named _ _ _).mpr (ex i hi)
    obtain ⟨s,z,_⟩:=D.named_step _ _ e
    refine ⟨s,z,lt_of_le_of_ne (.single ⟨b i,z⟩) (fun eq=>?_)⟩
    exact (f (i+1) s).compatible _ (eq ▸ z.1) _ z.2.1 (departing_crosses_arriving (b i) u)
  obtain ⟨s,move,diff,_⟩:=changing_index f pos step mono lines.2
  obtain ⟨N,card⟩:=CellCoordinates.vertices_of_distinct diff
  let C := CellCoordinates.ofVertices (m:=N) card
  let v := u ∘ C.label
  let E := (C.equiv u).trans ordinaryModel.symm
  let F (i) := E (f i s)
  have loc i (hi:i < m):∃ t:Quad N,C.mapQuad t=b i := C.recover_quad (f i s) (f (i+1) s) (move i hi)
  let Q i := if hi : i < m then (loc i hi).choose else (loc 0 pos).choose
  have quad i (hi:i < m) : C.mapQuad (Q i)=b i := by simpa [Q,hi] using (loc i hi).choose_spec
  have spec i (hi:i < m) : ExchangeAt false (Q i) (F i).val (F (i+1)).val :=
    (Local.exchange_named _ _ _).mp ((C.edgeStep_iff _ _ _).mp (quad i hi ▸ move i hi))
  have ne : F 0≠F m := fun e => diff (E.injective e)
  have sp : Spanning (F 0).val (F m).val := by
    dsimp only [F,E,f,Equiv.trans_apply]; rw [first,last]; exact common_spanning _ _ _ C
  have line : (F 0,F m)∈linearIntervalPairs modelOrder :=
    (linear_interval_equiv E (fun A B => C.path_iff A B) _ _).mp (lines.1 s)
  have big := size_of_two_steps (by omega : 2 ≤ m) spec
  let k := N-2
  have ks : N=k+2 := by dsimp [k]; omega
  have cap:=path_loss (fun T:localModel N v false=>code T.val) F m 1 (fun i hi=>by
    have eq:=((exchange_iff_code false (Q i) _ _).mp (spec i hi)).1
    rw [eq];simp [orbit])
  have rk:2≤k ∧ k≤3:=by
    have full:=(full_loss_iff (by omega : 2≤N) (F 0).val (F m).val).mpr sp
    dsimp [k] at *;omega
  have only := (Local.CentralSmall.local_check (k:=k) (by simpa [lastRank] using ks : N=lastRank k false)
    rk (by simp) pos F Q spec ne sp line).resolve_right (by simp)
  have inj {a b} (ha:a≤N) (hb:b≤N) : C.label a=C.label b ↔ a=b :=
    ⟨fun eq=>(C.leftInv _ ha).symm.trans ((congrArg C.index eq).trans (C.leftInv _ hb)),congrArg C.label⟩
  apply (show (∃! v,∀ i:Fin m,v∈pivots false (b i)) → _ from fun out=>by simpa [Fin.forall_iff] using out)
  have tiny : ∃! p,∀ i:Fin m,p∈pivots false (Q i):=by simpa [Fin.forall_iff] using only
  simp_rw [fun i:Fin m=>(quad i i.isLt).symm]
  simp only [pivots,if_false,Bool.false_eq_true,mem_insert,mem_singleton,CellCoordinates.mapQuad] at tiny ⊢
  have j (i:Fin m):=(Q i).jc.le.trans (Q i).bound
  have l (i:Fin m):=(Q i).ij.le.trans (j i)
  exact CentralSmall.roleTransfer ⟨0,pos⟩ (fun i k=>by have :=l i;omega)
    (fun i k=>inj (l i) (l k)) (fun i k=>by simpa using inj (j i) (j k)) tiny

theorem ordinary_all_windows {M u m} (two:2≤ m) (p:ℕ→Triangulation M u) (b:ℕ→Quad M)
    (ex:∀ i< m, ExchangeAt false (b i) (p i) (p (i+1)))
    (lin:(p 0,p m)∈linearIntervalPairs (UpPath)) :
    ∃! v,∀ i< m,v∈pivots false (b i) := by
  by_cases fits:3≤ m
  · apply Local.OrdinarySmall.glue_windows (fun i v=>v∈pivots false (b i)) (width:=3) (by decide) fits
    intro a k high len
    have step i (im:i< m):UpFlip (p i) (p (i+1)) :=(ordinary_iff _ _).mpr ⟨b i,ex i im⟩
    have reach {i j} (ij:i≤j) (jm:j≤ m):UpPath (p i) (p j) :=range_path step ij jm
    apply local_window (by omega) (by omega) (fun j=>p (a+j)) (fun j=>b (a+j)) (fun i hi=>ex _ (by omega))
    simp only [Nat.add_zero]
    refine ⟨reach (by omega) high,?_⟩
    intro A B xa ay xb by'
    exact lin.2 A B ((reach (zero_le a) (by omega)).trans xa) (ay.trans (reach high le_rfl))
      ((reach (zero_le a) (by omega)).trans xb) (by'.trans (reach high le_rfl))
  · exact local_window two (by omega) p b ex lin

end Polygon.DoubleOrdinary

namespace Polygon.CentralSmall
section
open Reading Local
private theorem ordinary_window_if {N u c m} (hc:c=false) (two:2≤ m) (F:ℕ→localModel N u c) (Q:ℕ→Quad N)
    (ex:∀ i< m,ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (line:(F 0,F m)∈linearIntervalPairs modelOrder) : ∃! p,∀ i< m,p∈pivots c (Q i) := by
  subst c
  exact DoubleOrdinary.ordinary_all_windows two (fun i=>(F i).val) Q ex ⟨line.1,fun x y=>line.2 (ordinaryModel.symm x) (ordinaryModel.symm y)⟩
theorem signed_window_reduced {h u m} (hh : 0<h) (arc : OppositeArcs h u) (two : 2 ≤ m)
    (p : ℕ→SignedMarks.Whole (2*h-1) u) (b : ℕ→Quad (2*h-1))
    (ex : ∀ i < m, ExchangeAt true (b i) (p i).val (p (i+1)).val)
    (lin : (p 0,p m)∈linearIntervalPairs SignedMarks.ambient)
    (budget : m≤3 ∨ (code (p 0).val \ code (p m).val).card≤5) :
    (∃! v, ∀ i < m, v∈pivots true (b i)) ∨
      (m=3 ∧ (code (p 0).val \ code (p m).val).card≤3) := by
  have pos : 0 < m := by omega
  let D := commonMarks (p 0).val (p m).val
  let S := commonSymmetry (p 0) (p m)
  letI := S.factorPO arc
  have walk i (hi : i < m) := (exchange_rise hh arc (p i).property (p (i+1)).property).mpr ⟨b i,ex i hi⟩
  let w := windowFace walk
  let E := S.orbitEquiv hh arc
  obtain ⟨r,line,steps,active,same⟩ := active_window hh arc pos walk lin
  let f i := E (w i) r
  change (f 0,f m)∈linearIntervalPairs (S.factorOrder arc r) at line
  change ∀ i < m, f i ⋖ f (i+1) at steps
  obtain ⟨M,card⟩ := S.coordinates_of_change arc r (steps 0 pos).ne
  let C := CellCoordinates.ofVertices (m:=M) card
  let c := S.centralFlag arc r
  have fc : c=true ↔ S.sector arc r.val=r.val := by simp [c,SignedMarks.centralFlag]
  let v := CellCoordinates.normalizeArc M (u ∘ C.label)
  let F (i) : localModel M v c := S.factorView hh arc r fc C (f i)
  let V := CellCoordinates.normalize_change M (u ∘ C.label)
  have val (i) : (F i).val=V.move (C.restrict (f i).val) :=
    Triangulation.eq_of_subset (le_of_eq (S.factorView_edges hh arc r fc C (f i)))
  have central (flag : c=true) : ∃ z>0, M=2*z-1 ∧ OppositeArcs z v := by
    have stable (x) (b : x≤2*h-1) := S.fixed_stable hh arc (fc.mp flag) (x:=x) b
    obtain ⟨z,hz,size⟩ := C.central_size hh stable
    refine ⟨z,hz,size,?_⟩
    exact (show ∀ (m') (C' : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m'),
        m'=2*z-1 → OppositeArcs z (CellCoordinates.normalizeArc m' (u ∘ C'.label)) from
      fun m' C' e => by subst m';exact C'.induced_arcs arc stable) M C size
  letI := modelPO M v c
  let iso : S.Factor arc r ≃o localModel M v c :=
    ⟨S.factorView hh arc r fc C,fun {i j}=>(S.factorView_path hh arc r fc C i j).symm⟩
  have loc i (hi : i < m) : GEdge (F i) (F (i+1)) :=
    named_of_cover central _ _ ((apply_covBy_apply_iff iso).mpr (steps i hi))
  let Q i := if hi : i < m then (loc i hi).choose else (loc 0 pos).choose
  have ex' i (hi : i < m) : ExchangeAt c (Q i) (F i).val (F (i+1)).val := by
    simpa only [Q,dif_pos hi] using (loc i hi).choose_spec
  have spec i (hi : i < m) : ExchangeAt c (Q i) (C.restrict (f i).val) (C.restrict (f (i+1)).val) :=
    (V.named_iff _ _).mp (by simpa only [val] using ex' i hi)
  have big := size_of_two_steps two ex'
  have first : w 0=commonSignedLeft (p 0) (p m) := Subtype.ext (Subtype.ext (windowFace_val walk (by omega)))
  have last : w m=commonSignedRight (p 0) (p m) := Subtype.ext (Subtype.ext (windowFace_val walk le_rfl))
  have sp : Spanning (F 0).val (F m).val := by
    rw [val,val]; apply arc_spans V
    dsimp only [f]; rw [first,last]; exact common_spanning _ _ _ C
  have l' : (F 0,F m)∈linearIntervalPairs modelOrder :=
    (linear_interval_equiv _ (S.factorView_path hh arc r fc C) _ _).mp line
  have ne : F 0≠F m := fun z=>active ((S.factorView hh arc r fc C).injective z)
  have loss : (code (p 0).val \ code (p m).val).card ≤ 6 := by
    rcases budget with short|small
    · have cap := path_loss (fun x : SignedMarks.Whole (2*h-1) u => code x.val) p m 2
        (fun i hi=>signed_loss arc.opposite (walk i hi))
      omega
    · omega
  have result : (∃! v, ∀ i < m,v∈pivots c (Q i)) ∨
      (m=3 ∧ (code (p 0).val \ code (p m).val).card≤3) := by
    by_cases flag:c=true
    swap
    · have neg:c=false:=Bool.eq_false_iff.mpr flag
      apply Or.inl
      exact ordinary_window_if neg two F Q ex' l'
    have fix:=fc.mp flag
    have transfer := MarkedCentral.central_support hh arc (w 0) (w m) r fix same C
    change (code (w 0).val.val \ code (w m).val.val).card =
      (code (V.move (C.restrict (f 0).val)) \ code (V.move (C.restrict (f m).val))).card at transfer
    rw [windowFace_val walk (by omega : 0≤ m),windowFace_val walk le_rfl,←val,←val] at transfer
    rw [(MarkedCentral.full_loss_iff (by omega : 2≤M) (F 0).val (F m).val).mpr sp] at transfer
    obtain ⟨z,zp,sz,arcs⟩:=central flag
    let k:=z-1
    have size:M=lastRank k c := by simp [lastRank,flag,k];omega
    have ranks:2≤k ∧ k≤3:=by dsimp [k];omega
    have anti:c=true → OppositeArcs (k+1) v := fun _=>by simpa only [show k+1=z by dsimp [k];omega] using arcs
    rcases Local.CentralSmall.local_check size ranks anti pos F Q ex' ne sp l' with ok|⟨_,rk,len⟩
    · exact Or.inl ok
    · exact Or.inr ⟨len,by dsimp [k] at rk;omega⟩
  rcases result with solved|exc
  swap
  · exact Or.inr exc
  left
  have eqp (i : Fin m) : pivots true (b i)=pivots true (C.mapQuad (Q i)) := by
    have exw : ExchangeAt true (b i) (w i).val.val (w ((i:ℕ)+1)).val.val := by
      rw [windowFace_val walk i.isLt.le,windowFace_val walk (by omega : (i:ℕ)+1 ≤ m)]; exact ex i i.isLt
    exact quad_from_changes C hh arc (w i).property (w (i+1 : ℕ)).property exw (spec i i.isLt)
  have small : ∃! p,∀ i : Fin m,p∈pivots c (Q i) := by simpa [Fin.forall_iff] using solved
  have moved:=lift_common_pivot S hh arc r C (fun i : Fin m=>Q i) ⟨0,pos⟩ small
  simp_rw [←eqp] at moved
  simpa [Fin.forall_iff] using moved

end

open Local Reading
theorem signed_chain_windows {h u m} (hh : 0<h) (arc : OppositeArcs h u) (two : 2 ≤ m)
    (X : ℕ→SignedMarks.Whole (2*h-1) u) (Q : ℕ→Quad (2*h-1))
    (steps : ∀ i < m,ExchangeAt true (Q i) (X i).val (X (i+1)).val)
    (lin : (X 0,X m)∈linearIntervalPairs SignedMarks.ambient) :
    (∃! p,∀ i < m,p∈pivots true (Q i)) ∨
      (m=3 ∧ (code (X 0).val \ code (X m).val).card≤3) := by
  let E i := code (X i).val
  let label i p := p∈pivots true (Q i)
  have rise i (hi : i < m) := (exchange_rise hh arc (X i).property (X (i+1)).property).mpr ⟨Q i,steps i hi⟩
  have path i j (ij : i ≤ j) (jm : j ≤ m) : SignedMarks.ambient (X i) (X j) :=
    orbit_range (p:=fun i=>(X i).val) rise ij jm
  have segment (a k) (bound : a+k ≤ m) : (X a,X (a+k))∈linearIntervalPairs SignedMarks.ambient := by
    refine ⟨path a _ (by omega) bound,?_⟩
    intro U V au ub av vb
    exact lin.2 U V ((path 0 a (by omega) (by omega)).trans au) (ub.trans (path _ m bound le_rfl))
      ((path 0 a (by omega) (by omega)).trans av) (vb.trans (path _ m bound le_rfl))
  have localWindow (a k) (lo : 2≤k) (bound : a+k ≤ m)
      (budget : k≤3 ∨ (E a \ E (a+k)).card≤5) :
      (∃! p,∀ i<k,label (a+i) p) ∨ (k=3 ∧ (E a \ E (a+k)).card≤3) := by
    let part i := X (a+i)
    let quads i := Q (a+i)
    have ex i (hi : i<k) : ExchangeAt true (quads i) (part i).val (part (i+1)).val :=
      steps (a+i) (by omega)
    have l : (part 0,part k)∈linearIntervalPairs SignedMarks.ambient := by simpa [part] using segment a k bound
    simpa only [part,quads,label,E,Nat.add_zero] using
      signed_window_reduced hh arc lo part quads ex l (by simpa only [part,E,Nat.add_zero] using budget)
  by_cases few : m≤3
  · simpa only [label,E,Nat.zero_add] using localWindow 0 m two (by omega) (Or.inl few)
  have pairs (a) (lim : a+2 ≤ m) : ∃! p,∀ i<2,label (a+i) p := by
    rcases localWindow a 2 (by decide) lim (Or.inl (by decide)) with good|bad
    · exact good
    · omega
  have gluing (a) (lim : a+4 ≤ m)
      (first : ∃! p,∀ i<3,label (a+i) p)
      (last : ∃! p,∀ i<3,label ((a+1)+i) p) : ∃! p,∀ i<4,label (a+i) p := by
    obtain ⟨p,left,one⟩ := first
    obtain ⟨q,right,_⟩ := last
    obtain ⟨t,_,force⟩ := pairs (a+1) (by omega)
    have same : p=q := (force p (fun i hi => by simpa [Nat.add_assoc,Nat.add_comm 1 i] using left (i+1) (by omega))).trans
      (force q (fun i hi => right i (by omega))).symm
    refine ⟨p,?_,fun t ht=>one t (fun i hi=>ht i (by omega))⟩
    intro i hi
    by_cases early : i<3
    · exact left i early
    · have e : (a+1)+2=a+i := by omega
      simpa only [←same,e] using right 2 (by decide)
  have fours (a) (lim : a+4 ≤ m) : ∃! p,∀ i<4,label (a+i) p := by
    have cap (small : (E a \ E (a+4)).card≤5) : ∃! p,∀ i<4,label (a+i) p := by
      rcases localWindow a 4 (by decide) lim (Or.inr small) with chosen|bad
      · exact chosen
      · omega
    rcases localWindow a 3 (by decide) (by omega) (Or.inl (by decide)) with left|three
    · rcases localWindow (a+1) 3 (by decide) (by omega) (Or.inl (by decide)) with right|three
      · exact gluing a lim left right
      · have s := signed_loss arc.opposite (rise a (by omega))
        change (E a \ E (a+1)).card≤2 at s
        have mid := three.2
        rw [show (a+1)+3=a+4 by omega] at mid
        have total := loss_triangle (E a) (E (a+1)) (E (a+4))
        exact cap (by omega)
    · have s := signed_loss arc.opposite (rise (a+3) (by omega))
      change (E (a+3) \ E (a+4)).card≤2 at s
      have total := loss_triangle (E a) (E (a+3)) (E (a+4))
      have loss := three.2
      exact cap (by omega)
  left
  apply Local.OrdinarySmall.glue_windows label (width:=4) (by decide) (by omega)
  intro a k lim what
  rcases what with rfl|rfl
  · exact pairs a lim
  · exact fours a lim
end Polygon.CentralSmall

namespace Polygon.DoubleOrdinary
open Reading Local
theorem edge_top {M} (hm : 1≤M) (u : Coloring) : Boundary M u (M-1,M) := by
  exact (rimPattern u (by omega) le_rfl).mpr ⟨u (M-1),by simp,by simp,by omega⟩

open Ordinary
end Polygon.DoubleOrdinary

namespace Local.OrdinarySmall
open Polygon Reading
theorem ordinary_pivot {M u} {X Y : localModel M u false} (ne : X≠Y)
    (linear : (X,Y)∈linearIntervalPairs modelOrder) : ∃ p,ReflTransGen (IndexedStep p) X Y := by
  letI := model_finite M u false
  obtain ⟨m,F,Q,src,dst,steps⟩ := cover_coordinates cover_ordinary ne linear.1
  rw [←src,←dst] at linear ⊢
  by_cases few : m<2
  · refine ⟨(Q 0).i,pivot_range steps ?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    simp [pivots]
  have l : ((F 0).val,(F m).val)∈linearIntervalPairs (UpPath) :=
    ⟨linear.1,fun A B=>linear.2 (ordinaryModel.symm A) (ordinaryModel.symm B)⟩
  exact (DoubleOrdinary.ordinary_all_windows (by omega) (fun i=>(F i).val) Q steps l).exists.imp (fun _=>pivot_range steps)
end Local.OrdinarySmall

namespace Local.FanEnds
section
open Polygon Reading
def IsFan {M u} (T : Triangulation M u) (v : ℕ) :=
  ∀ e∈T.edges, ¬Boundary M u e → e.1=v ∨ e.2=v
theorem fan_member {M u v} {T : Triangulation M u} (fan : IsFan T v) {e : Chord}
    (valid : Valid M e) (incident : e.1=v ∨ e.2=v) : e∈T.edges := by
  apply T.maximal _ valid
  intro f hf cross
  by_cases boundary : Boundary M u f
  · exact boundary.2 e valid (alternates_comm cross)
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  have matchEnds := fan (c,d) hf boundary
  change a=v ∨ b=v at incident
  change c=v ∨ d=v at matchEnds
  unfold Crosses Alternates at cross
  rcases incident with rfl|rfl <;> rcases matchEnds with equal|equal <;> simp_all <;> omega
theorem fan_unique {M u v} {T U : Triangulation M u} (t : IsFan T v) (w : IsFan U v) : T=U := by
  apply Triangulation.eq_of_subset
  intro e he
  by_cases b : Boundary M u e
  · exact U.maximal e b.1 (fun f hf => b.2 f (U.valid f hf))
  exact fan_member w (T.valid e he) (t e he b)
private theorem upper_neighbour {M p a b : ℕ} {u : Coloring} (hp : 0<p)
    (ha : Boundary M u (p,a)) (hb : Boundary M u (p,b)) : a=b := by
  obtain ⟨s,ls,rs,gs⟩ := (rimPattern u ha.1.1 ha.1.2).mp ha
  obtain ⟨t,lt,rt,gt⟩ := (rimPattern u hb.1.1 hb.1.2).mp hb
  have av : p<a ∧ a≤M := ha.1; have bv : p<b ∧ b≤M := hb.1
  have := gs b; have := gt a; have := ls hp; have := lt hp
  grind
private def tagged {M u} (T : Triangulation M u) (f : Chord→Prop) :=
  ∀ e∈T.edges, ¬ Boundary M u e → f e
section
variable {M u p} (T : Triangulation M u) (pos : 0<p) (hi : p<M)
include T pos hi
private theorem lower_extreme
    (all : tagged T (fun e => e.1=p)) : p=1 := by
  have fan : IsFan T p := fun e he nb=>Or.inl (all e he nb)
  have side (a) (lo : a<p) : Boundary M u (a,p) := by
    by_contra nb
    have edge := fan_member fan (e:=(a,p)) ⟨lo,hi.le⟩ (Or.inr rfl)
    exact lo.ne (all _ edge nb)
  by_contra ne
  have bad := boundary_lower_unique hi (side 0 pos) (side 1 (by omega))
  omega
private theorem upper_extreme
    (all : tagged T (fun e => e.2=p)) : p=M-1 := by
  have fan : IsFan T p := fun e he nb=>Or.inr (all e he nb)
  have side (a) (lo : p<a) (bound : a≤M) : Boundary M u (p,a) := by
    by_contra nb
    have edge := fan_member fan (e:=(p,a)) ⟨lo,bound⟩ (Or.inl rfl)
    exact lo.ne' (all _ edge nb)
  by_contra ne
  have bad := upper_neighbour pos (side M hi le_rfl) (side (M-1) (by omega) (by omega))
  omega
end
private theorem tag_ends {M u p} {X Y : localModel M u false} {out input : Chord→Prop}
    (tag : ∀ q : Quad M, p∈pivots false q → out (old u q) ∧ input (new u q))
    (path : ReflTransGen (IndexedStep p) X Y) (span : Spanning X.val Y.val) :
    tagged X.val out ∧ tagged Y.val input := by
  have lift {A B : localModel M u false} (s : ReflTransGen (IndexedStep p) A B) (e : Chord) :
      (¬out e → e∈A.val.edges → e∈B.val.edges) ∧ (¬input e → e∈B.val.edges → e∈A.val.edges) := by
    induction s with
    | refl => exact ⟨fun _ h=>h,fun _ h=>h⟩
    | tail _ st ih =>
      obtain ⟨q,pin,f⟩:=st
      have lost:=(f.1 e).mp;have gained:=(f.2 e).mp;have both:=tag q pin
      simp only [orbit,Bool.false_eq_true,if_false,mem_singleton] at lost gained
      grind only
  constructor <;> intro e h nb
  · by_contra no;exact nb (span e h ((lift path e).1 no h))
  · by_contra no;exact nb (span e ((lift path e).2 no h) h)
def EitherFanPair {M u} (X Y : Triangulation M u) : Prop :=
  (if u 1 then IsFan X 1 ∧ IsFan Y 0 else IsFan X 0 ∧ IsFan Y 1) ∨
  (if u (M-1) then IsFan X M ∧ IsFan Y (M-1) else IsFan X (M-1) ∧ IsFan Y M)
theorem endpoints_of_pivot {M u p} {X Y : localModel M u false}
    (path : ReflTransGen (IndexedStep p) X Y) (span : Spanning X.val Y.val)
    (ne : X≠Y) : EitherFanPair X.val Y.val := by
  obtain ⟨_,⟨q,h,_⟩,_⟩ := path.cases_head.resolve_left ne
  have tags (t : Quad M) (m : p∈pivots false t) : p=t.i ∨ p=M+1+t.j := by simpa [pivots] using m
  have orient (s : Bool) (f g : Chord→Prop)
      (law : ∀ t : Quad M, p∈pivots false t → if s then g (old u t) ∧ f (new u t) else f (old u t) ∧ g (new u t)) :
      tagged (if s then Y.val else X.val) f ∧ tagged (if s then X.val else Y.val) g := by
    cases s
    · exact tag_ends law path span
    · exact (tag_ends law path span).symm
  have ai:=q.ai;have ij:=q.ij;have jc:=q.jc;have cm:=q.bound
  rcases tags q h with e|e
  · left
    obtain ⟨A,B⟩:=orient (u p) (fun d=>d.1<p) (fun d=>d.1=p) (fun t m=>by
      have := tags t m;have := t.ai;have := t.ij;have := t.jc;have := t.bound
      have v : t.i=p := by omega
      cases f:u p <;> simp [old,new,v,f] <;> omega)
    have k:=lower_extreme _ (by omega) (by omega) B
    rw [k] at A B
    have L : IsFan _ 0 := fun d h nb=>Or.inl (by have := A d h nb;omega)
    have R : IsFan _ 1 := fun d h nb=>Or.inl (B d h nb)
    cases f:u 1 <;> simp_all
  · right
    let j:=q.j
    obtain ⟨A,B⟩:=orient (u j) (fun d=>d.2=j) (fun d=>j<d.2) (fun t m=>by
      have := tags t m;have := t.ij;have := t.jc;have := t.bound
      have v : t.j=j := by dsimp [j];omega
      cases b:u t.i <;> cases f:u j <;> simp [old,new,Quad.r,Quad.s,v,b,f] <;> omega)
    have k:=upper_extreme _ (by dsimp [j];omega) (by dsimp [j];omega) A
    have L : IsFan _ j := fun d h nb=>Or.inr (A d h nb)
    let Z:=if u j then X.val else Y.val
    have R : IsFan Z M := fun d h nb=>Or.inr (by have := B d h nb;have := (Z.valid _ h).2;omega)
    rw [←k];cases f:u j <;> simp_all [Z]
theorem proper_in_fans {M u} {X Y : localModel M u false}
    (ne : X≠Y) (line : (X,Y)∈linearIntervalPairs modelOrder) (span : Spanning X.val Y.val) :
    EitherFanPair X.val Y.val := by
  obtain ⟨p,path⟩ := OrdinarySmall.ordinary_pivot ne line
  exact endpoints_of_pivot path span ne
end

open Polygon Reading
abbrev OnSide {M u} (flag : Bool) (p q : ℕ) (X Y : localModel M u false) : Prop :=
  if flag then IsFan X.val p ∧ IsFan Y.val q else IsFan X.val q ∧ IsFan Y.val p
private theorem same_side {M u p q} {flag : Bool} {A B C D : localModel M u false}
    (left : OnSide flag p q A B) (right : OnSide flag p q C D) : (A,B)=(C,D) := by
  cases flag <;> simp only [OnSide, Bool.false_eq_true, if_false, if_true] at left right <;>
    exact Prod.ext (Subtype.ext (fan_unique left.1 right.1)) (Subtype.ext (fan_unique left.2 right.2))
private theorem distinct_poles {M u p q} (large : 4≤M) (lt : p<q) {T : Triangulation M u}
    (left : IsFan T p) (right : IsFan T q) : False := by
  obtain ⟨k,rfl⟩ : ∃ k, M=k+2 := ⟨M-2,by omega⟩
  have sub : code T \ rim (k+2) u ⊆ ({(p,q)} : Finset Chord) := by
    rintro ⟨a,b⟩ hit
    obtain ⟨ec,nb⟩ := mem_sdiff.mp hit
    have edge := (mem_code T (a,b)).mp ec
    have internal := fun bd => nb ((mem_rim (a,b)).mpr bd)
    have l := left (a,b) edge internal
    have r := right (a,b) edge internal
    have valid : a<b := (T.valid _ edge).1
    change a=p ∨ b=p at l
    change a=q ∨ b=q at r
    apply mem_singleton.mpr
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have bound := card_le_card sub
  rw [internal_card,Finset.card_singleton] at bound
  omega
private theorem different_sides {M u} (large : 4≤M) {A B C D : localModel M u false}
    (left : OnSide (u 1) 1 0 A B) (right : OnSide (u (M-1)) M (M-1) C D) : (A,B)≠(C,D) := by
  rintro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  cases l : u 1 <;> cases r : u (M-1) <;>
    simp only [OnSide,l,r,Bool.false_eq_true,if_false,if_true] at left right <;>
    exact distinct_poles large (by omega) left.1 right.1
private theorem unique_at_three {u} {A B C D : localModel 3 u false}
    (ne : A≠B) (ab : (A,B)∈linearIntervalPairs modelOrder)
    (nd : C≠D) (cd : (C,D)∈linearIntervalPairs modelOrder) : (A,B)=(C,D) := by
  letI := modelPO 3 u false
  letI := model_finite 3 u false
  have size : Nat.card (localModel 3 u false)=2 :=
    (card_congr ordinaryModel).trans ((MarkedCounts.marked_polygon_count 1 u).trans catalan_two)
  have side (z : localModel 3 u false) : z=A ∨ z=B :=
    or_iff_not_imp_left.mpr (fun h=>((Nat.card_eq_two_iff' A).mp size).unique h ne.symm)
  rcases side C with ca|cb <;> rcases side D with da|db
  · exact (nd (ca.trans da.symm)).elim
  · exact Prod.ext ca.symm db.symm
  · have back : B≤A := by rw [cb,da] at cd; exact cd.1
    exact (ne (le_antisymm (show A≤B from ab.1) back)).elim
  · exact (nd (cb.trans db.symm)).elim
theorem fan_count {M} (hm : 3≤M) (u : Coloring)
    (left : ∃ X Y : localModel M u false, X≠Y ∧ (X,Y)∈linearIntervalPairs modelOrder ∧
      Spanning X.val Y.val ∧ OnSide (u 1) 1 0 X Y)
    (right : ∃ X Y : localModel M u false, X≠Y ∧ (X,Y)∈linearIntervalPairs modelOrder ∧
      Spanning X.val Y.val ∧ OnSide (u (M-1)) M (M-1) X Y) :
    ({z : localModel M u false × localModel M u false |
      z.1≠z.2 ∧ z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val}).ncard
      = if M=3 then 1 else 2 := by
  obtain ⟨A,B,nd,ab,sp,l⟩ := left
  obtain ⟨C,D,ne,cd,sq,r⟩ := right
  have equals : {z : localModel M u false × localModel M u false |
      z.1≠z.2 ∧ z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val} = {(A,B),(C,D)} := by
    ext ⟨X,Y⟩
    simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨xy,lin,span⟩
      rcases proper_in_fans xy lin span with low|high
      · exact Or.inl (same_side low l)
      · exact Or.inr (same_side high r)
    ·
      grind only
  rw [equals]
  by_cases small : M=3
  · subst M
    rw [unique_at_three nd ab ne cd]
    simp
  · rw [if_neg small,Set.ncard_pair (different_sides (by omega) l r)]
end Local.FanEnds

namespace Local.FanClock
section
open A344228.Polygon Reading FanEnds

def star {M : ℕ} (u : Coloring) (p : ℕ) (b : p≤M) : Triangulation M u where
  edges := {e | Valid M e ∧ (e.1=p ∨ e.2=p ∨ Boundary M u e)}
  valid _ h := h.1
  compatible := by
    rintro ⟨a,c⟩ ⟨v,pa|pc|bd⟩ ⟨x,y⟩ ⟨w,px|py|be⟩ cr
    all_goals first | exact bd.2 _ w cr | exact be.2 _ v (alternates_comm cr) | skip
    all_goals dsimp at *;subst_vars;unfold Crosses Alternates at cr;dsimp at cr;omega
  maximal := by
    rintro ⟨a,c⟩ v safe
    refine ⟨v,?_⟩
    by_cases pa : a=p
    · exact Or.inl pa
    by_cases pc : c=p
    · exact Or.inr (Or.inl pc)
    refine Or.inr (Or.inr ⟨v,?_⟩)
    rintro ⟨x,y⟩ w cr
    have no (x : ℕ) (bx : x≤M) : ¬Crosses M u (a,c) (p,x) := by
      rcases lt_trichotomy p x with h|rfl|h
      · exact safe (p,x) ⟨⟨h,bx⟩,Or.inl rfl⟩
      · simp [Crosses,Alternates] <;> omega
      · exact fun s=>safe (x,p) ⟨⟨h,b⟩,Or.inr (Or.inl rfl)⟩ (alternates_swap₂ s)
    have hit:=Reading.triangle_barrier (alternates_comm cr)
      (fun h=>no x (w.1.le.trans w.2) (alternates_swap₂ (alternates_comm h)))
      (fun h=>no y w.2 (alternates_comm h))
    exact hit.elim (fun e=>pa (Reading.position_inj (v.1.le.trans v.2) b e.symm)) (fun e=>pc (Reading.position_inj v.2 b e.symm))
theorem isStar {M u p} (b : p≤M) : IsFan (star u p b) p :=
  fun _ m nb=>m.2.elim Or.inl (fun s=>Or.inr (s.resolve_right nb))

theorem star_span {M u a p} (aM : a≤M) (pM : p≤M) (bd : Boundary M u (a,p)) :
    Spanning (star u a aM) (star u p pM) := by
  rintro ⟨x,y⟩ ⟨v,A⟩ ⟨_,P⟩
  rcases A with Eq|Eq|bd <;> first | exact bd | rcases P with Ep|Ep|bd <;> first | exact bd | skip
  all_goals have xy := v.1;have ap := bd.1.1;dsimp at Eq Ep xy ap;subst_vars;first | exact bd | omega

theorem edgeLess {M u} (T : Triangulation M u) (p : ℕ) (fan : IsFan T p) {a b i j : ℕ}
    (v : Valid M (a,b)) (tip : a=p ∨ b=p) (l : starts M u a b i) (r : stops M u a b j) : Forced T i j :=
  .single ⟨(a,b),fan_member fan v tip,l,r⟩

end

open A344228.Polygon A344228.Reading FanEnds

private theorem readFlag {M u} (T : Triangulation M u) {x y} (hx : Inside M x) (hy : Inside M y)
    (b : Bool) (c : if b then Forced T y x else Forced T x y) :
    ((clock T).time y<(clock T).time x ↔ b=true) := by
  change canonicalTime T y<canonicalTime T x ↔ _
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,iff_false,iff_true] at c ⊢
  · have := canonicalTime_lt T hx (Or.inl c);omega
  · exact canonicalTime_lt T hy (Or.inl c)

def ordered {α : Type*} (b : Bool) (A B : α) : α×α := if b then (B,A) else (A,B)

def consistent {M u} (p : ℕ) (T : Triangulation M u × Triangulation M u) : Prop :=
  ClockLE (clock T.1) (clock T.2) ∧ ∀ x y, Inside M x → Inside M y → x<y → x≠p → y≠p →
     ((clock T.1).time y < (clock T.1).time x ↔ (clock T.2).time y < (clock T.2).time x)

private theorem end_compare {M u p x y} {T : Triangulation M u} (F : IsFan T p) (pm:p ≤ M)
    (xi:Inside M x) (yi:Inside M y) (xy:x < y) (out:p ≤ x ∨ y ≤ p) :
    (clock T).time y < (clock T).time x ↔
      p < x ∧ u x=true ∨ p=x ∧ u x=false ∨ y < p ∧ u y=false ∨ p=y ∧ u y=true := by
  let H:=p < x ∧ u x=true ∨ p=x ∧ u x=false ∨ y < p ∧ u y=false ∨ p=y ∧ u y=true
  change _ ↔ H
  rw [←decide_eq_true_eq (p:=H)]
  apply readFlag T xi yi
  have E:=@edgeLess M u T p F
  obtain ⟨x0,xM⟩:=xi;obtain ⟨y0,yM⟩:=yi
  split <;> rename_i c
  all_goals simp only [decide_eq_true_eq,H] at c
  all_goals
    rcases out with a|a <;> rcases a.eq_or_lt with e|e <;> by_cases bx:u x=true <;> by_cases by':u y=true <;>
      first
      | exfalso;grind
      | apply E (a:=p) (b:=y) ⟨by omega,by omega⟩ (Or.inl rfl) <;> simp only [starts,stops] <;> grind
      | apply E (a:=p) (b:=M) ⟨by omega,le_rfl⟩ (Or.inl rfl) <;> simp only [starts,stops] <;> grind
      | apply E (a:=x) (b:=p) ⟨by omega,pm⟩ (Or.inr rfl) <;> simp only [starts,stops] <;> grind
      | apply E (a:=0) (b:=p) ⟨by omega,pm⟩ (Or.inr rfl) <;> simp only [starts,stops] <;> grind

theorem both_data {M} (u : Coloring) (side : Bool) (hm:3 ≤ M)
    {L R : Triangulation M u} (l:IsFan L (if side then M-1 else 0)) (r:IsFan R (if side then M else 1)) :
    let p:=if side then M-1 else 1
    consistent p (ordered (u p) L R) := by
  cases side <;> simp only [Bool.false_eq_true,if_true,if_false] at l r ⊢
  all_goals
    unfold consistent ordered
    split <;> rename_i f <;> constructor <;> intro x y xi yi xy
    all_goals
      have x0:=xi.1;have xM:=xi.2;have yM:=yi.2
      have a:=end_compare l (by omega) xi yi xy (by omega)
      have b:=end_compare r (by omega) xi yi xy (by omega)
      dsimp only
      grind
end Local.FanClock

namespace Reading
open A344228.Polygon
namespace Insert
variable {M : ℕ}

private theorem backwards {v w : Clock M} (h : ClockLE v w) {a b} (ha : Inside M a)
    (hb : Inside M b) (ab : a<b) (later : w.time a<w.time b) : v.time a<v.time b := by
  by_contra! bad
  rcases bad.eq_or_lt with tie|rev
  · exact ab.ne (v.inj _ _ ha.1 ha.2 hb.1 hb.2 tie.symm)
  · exact later.asymm (h a b ha hb ab rev)

private theorem witness {v w : Clock M} (bad : ¬ClockLE v w) :
    ∃ a b, Inside M a ∧ Inside M b ∧ a<b ∧ v.time b<v.time a ∧ w.time a<w.time b := by
  unfold ClockLE at bad
  push Not at bad
  obtain ⟨a,b,ha,hb,ab,one,two⟩ := bad
  exact ⟨a,b,ha,hb,ab,one,two.lt_of_ne (fun eq => ab.ne (w.inj _ _ ha.1 ha.2 hb.1 hb.2 eq))⟩

def Reverses {M} (v : Clock M) := ∀ a b, Inside M a → Inside M b →
  v.time a<v.time b → v.time (M-b)<v.time (M-a)

theorem joint_between {M p q} {lo hi x y : Clock M} (anti : Inside M q → q=M-p ∧ Inside M p)
    (off : ∀ a b, Inside M a → Inside M b → a<b → a≠p → b≠p → a≠q → b≠q →
      (lo.time b<lo.time a ↔ hi.time b<hi.time a))
    (sl : Inside M q → Reverses lo) (sh : Inside M q → Reverses hi)
    (sx : Inside M q → Reverses x) (sy : Inside M q → Reverses y)
    (lx : ClockLE lo x) (xh : ClockLE x hi) (ly : ClockLE lo y) (yh : ClockLE y hi) :
    ClockLE x y ∨ ClockLE y x := by
  have bounds {i} (h : Inside M i) : Inside M (M-i) := by unfold Inside at *; omega
  have hc {v w : Clock M} (lv : ClockLE lo v) (wh : ClockLE w hi)
      {i j} (iH : Inside M i) (jH : Inside M j) (lt : i<j)
      (vij : v.time i<v.time j) (wji : w.time j<w.time i) :
      i=p ∨ j=p ∨ i=q ∨ j=q := by
    by_contra! miss
    have back := (off _ _ iH jH lt miss.1 miss.2.1 miss.2.2.1 miss.2.2.2).mpr (wh _ _ iH jH lt wji)
    exact vij.asymm (lv _ _ iH jH lt back)
  have mark {v w : Clock M} (sv : Inside M q → Reverses v) (sw : Inside M q → Reverses w)
      (lw : ClockLE lo w) (vh : ClockLE v hi) (bad : ¬ClockLE v w) :
      ∃ a b, Inside M a ∧ Inside M b ∧ a<b ∧ v.time b<v.time a ∧ w.time a<w.time b ∧ (a=p ∨ b=p) := by
    obtain ⟨a,b,ha,hb,ab,vba,wab⟩ := witness bad
    rcases hc lw vh ha hb ab wab vba with h|h|h|h
    · exact ⟨a,b,ha,hb,ab,vba,wab,Or.inl h⟩
    · exact ⟨a,b,ha,hb,ab,vba,wab,Or.inr h⟩
    all_goals
      have qi : Inside M q := by first | exact h ▸ ha | exact h ▸ hb
      obtain ⟨rfl,hp⟩ := anti qi
      refine ⟨M-b,M-a,bounds hb,bounds ha,by have := hb.2; omega,
        sv qi _ _ hb ha vba,sw qi _ _ ha hb wab,?_⟩
      have := hp.2
      omega
  have impossible {v w : Clock M} (lv : ClockLE lo v) (vh : ClockLE v hi)
      (lw : ClockLE lo w) (wh : ClockLE w hi) {i j} (iH : Inside M i) (jH : Inside M j)
      (ip : i≠p) (jp : j≠p) (ir : i≠q) (jr : j≠q)
      (vw : v.time i<v.time j) (wv : w.time j<w.time i) : False := by
    rcases lt_trichotomy i j with ij|rfl|ji
    · rcases hc lv wh iH jH ij vw wv with h|h|h|h <;> contradiction
    · exact vw.false
    · rcases hc lw vh jH iH ji wv vw with h|h|h|h <;> contradiction
  have split {v w : Clock M} (sv : Inside M q → Reverses v) (sw : Inside M q → Reverses w)
      (lv : ClockLE lo v) (vh : ClockLE v hi) (lw : ClockLE lo w) (wh : ClockLE w hi)
      {i j} (iH : Inside M i) (jH : Inside M j) (ip : i≠p) (jp : j≠p)
      (vi : v.time i<v.time p) (vj : v.time p<v.time j) (wj : w.time j<w.time p) (wi : w.time p<w.time i) : False := by
    by_cases ir : i=q
    · subst i
      obtain ⟨rfl,hp⟩ := anti iH
      have jr : j≠M-p := (vi.trans vj).ne.symm ∘ congrArg v.time
      have := hp.2; have := jH.2
      exact impossible lv vh lw wh (bounds jH) jH (by omega) jp (by omega) jr
        ((sv iH _ _ hp jH vj).trans (vi.trans vj)) ((wj.trans wi).trans (sw iH _ _ jH hp wj))
    by_cases jr : j=q
    · subst j
      obtain ⟨rfl,hp⟩ := anti jH
      have := hp.2; have := iH.2
      exact impossible lv vh lw wh iH (bounds iH) ip (by omega) ir (by omega)
        ((vi.trans vj).trans (sv jH _ _ iH hp vi)) ((sw jH _ _ hp iH wi).trans (wj.trans wi))
    exact impossible lv vh lw wh iH jH ip jp ir jr (vi.trans vj) (wj.trans wi)
  by_contra! bad
  obtain ⟨a,b,ha,hb,ab,xb,ya,one⟩ := mark sx sy ly xh bad.1
  obtain ⟨c,d,hc',hd,cd,yd,xc,two⟩ := mark sy sx lx yh bad.2
  have low1 := backwards ly ha hb ab ya
  have low2 := backwards lx hc' hd cd xc
  have high1 := xh _ _ ha hb ab xb
  have high2 := yh _ _ hc' hd cd yd
  have refl (z : Clock M) : ClockLE z z := fun _ _ _ _ _ f => f
  have order : ClockLE lo hi := fun a b ha hb ab f => xh _ _ ha hb ab (lx a b ha hb ab f)
  rcases one with ap|bp <;> rcases two with cp|dp
  · subst a; subst c
    exact split sx sy lx xh ly yh hb hd ab.ne' cd.ne' xb xc yd ya
  · subst a; subst d
    exact split sl sh (refl lo) order order (refl hi) hc' hb cd.ne ab.ne' low2 low1 high1 high2
  · subst b; subst c
    exact split sl sh (refl lo) order order (refl hi) ha hd ab.ne cd.ne' low1 low2 high2 high1
  · subst b; subst d
    exact split sx sy lx xh ly yh hc' ha cd.ne ab.ne xc xb ya yd

theorem interval {lo hi : Clock M} {p : ℕ}
    (off : ∀ a b, Inside M a → Inside M b → a<b → a≠p → b≠p →
      (lo.time b<lo.time a ↔ hi.time b<hi.time a))
    (order : ClockLE lo hi) :
    (lo,hi)∈linearIntervalPairs ClockLE := by
  refine ⟨order,?_⟩
  intro x y lx xh ly yh
  have no (z : Inside M 0) : False := (Nat.lt_irrefl 0 z.1).elim
  exact joint_between (q:=0) (fun z=>(no z).elim)
    (fun a b ha hb ab ap bp _ _=>off a b ha hb ab ap bp)
    (fun z=>(no z).elim) (fun z=>(no z).elim) (fun z=>(no z).elim) (fun z=>(no z).elim) lx xh ly yh
end Insert
end Reading

namespace Local.FanClock
open A344228.Polygon A344228.Reading FanEnds

theorem project_linear {M u p} {T U : Triangulation M u} (data : consistent p (T,U))
    :

    (T,U)∈linearIntervalPairs (UpPath) := by
  have project (A B : Triangulation M u) (le : ClockLE (clock A) (clock B)) : UpPath A B := by
    simpa only [clock_sweeps] using ClockOrder.reach u (clock A) (clock B) (fun x hx=>(canonicalTime_bounds A hx).2) le
  have inter := Insert.interval data.2 data.1
  refine ⟨project T U data.1,?_⟩
  intro A B ta au tb bu
  exact (inter.2 (clock A) (clock B) (clock_mono ta) (clock_mono au) (clock_mono tb) (clock_mono bu)).imp
    (project A B) (project B A)

theorem witnessed {M} (hm : 3≤M) (u : Coloring) (side : Bool)
    :
    let a := if side then M-1 else 0
    let b := if side then M else 1
    ∃ X Y : localModel M u false, X≠Y ∧ (X,Y)∈linearIntervalPairs modelOrder ∧ Spanning X.val Y.val ∧
      (if u (if side then M-1 else 1) then IsFan X.val b ∧ IsFan Y.val a
       else IsFan X.val a ∧ IsFan Y.val b) := by
  let a := if side then M-1 else 0
  let b := if side then M else 1
  let p := if side then M-1 else 1
  let A : Triangulation M u := star u a (by dsimp [a];split <;> omega)
  let B : Triangulation M u := star u b (by dsimp [b];split <;> omega)
  let C := ordered (u p) A B
  have fanA : IsFan A a := isStar _
  have fanB : IsFan B b := isStar _
  have bd : Boundary M u (a,b) := by
    cases side
    · exact Ordinary.first_edge (by omega) u
    · exact DoubleOrdinary.edge_top (by omega) u
  have sAB : Spanning A B := star_span _ _ bd
  have cst : consistent p C := both_data u side hm fanA fanB
  have path := project_linear (T:=C.1) (U:=C.2) cst
  have sc : Spanning C.1 C.2 := by
    dsimp only [C,ordered];split
    · exact fun e x y => sAB e y x
    · exact sAB
  have distinct : C.1≠C.2 := fun eq => Ordinary.not_self_spanning hm _ (eq ▸ sc)
  refine ⟨ordinaryModel.symm C.1,ordinaryModel.symm C.2,fun e=>distinct (ordinaryModel.symm.injective e),
    ⟨path.1,fun X Y=>path.2 X.val Y.val⟩,sc,?_⟩
  change if u p then IsFan C.1 b ∧ IsFan C.2 a else IsFan C.1 a ∧ IsFan C.2 b
  cases e : u p <;> simp [C,ordered,e,fanA,fanB]
end Local.FanClock

namespace Local.FanEnds
open Polygon Reading
theorem proper_span_count {r : ℕ} (hr : 0 < r) (u : Coloring) :
    ({z : localModel (r+2) u false × localModel (r+2) u false |
      z.1≠z.2 ∧ z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val}).ncard
        = if r=1 then 1 else 2 := by
  simpa only [show r+2=3 ↔ r=1 by omega] using
    fan_count (M:=r+2) (by omega) u (FanClock.witnessed (by omega) u false) (FanClock.witnessed (by omega) u true)
end Local.FanEnds

namespace Polygon.MarkedCentral
open Local Polygon.MarkedCounts MarkedChord
theorem ordinary_initial {k u} (hk : 0<k) : Nat.card (OrdinaryAt k k u)=ordinaryBase k :=
  ordinary_base_of_spans hk (FanEnds.proper_span_count hk u)
open Reading
theorem square_base {u} (arc : OppositeArcs 2 u) :
    (ProperSpans 3 u true).ncard=1 := by
  let E : localModel 3 u true ≃ localModel 3 u false := Equiv.subtypeEquivRight
    (fun T => by
      constructor
      · intro _ h; cases h
      · intro _ _ e he
        exact square_symmetric arc T e.1 e.2 he)
  let I : ↥(ProperSpans 3 u true) ≃ ↥(ProperSpans 3 u false) :=
    (E.prodCongr E).subtypeEquiv (fun z => by
      change (z.1≠z.2 ∧ (z.1,z.2)∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val) ↔
        (E z.1≠E z.2 ∧ (E z.1,E z.2)∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val)
      rw [E.injective.ne_iff,←linear_interval_equiv (r:=modelOrder) (s:=modelOrder) E
        (fun _ _ => Iff.rfl) z.1 z.2])
  rw [←Nat.card_coe_set_eq,card_congr I,Nat.card_coe_set_eq]
  exact FanEnds.proper_span_count (r:=1) (by decide) u
end Polygon.MarkedCentral

namespace Local.CentralSmall
open Polygon Reading
theorem central_pivot_or_small {r u} (hr : 2≤r) (arc : OppositeArcs (r+1) u)
    {X Y : localModel (2*(r+1)-1) u true} (ne : X≠Y)
    (sp : Spanning X.val Y.val) (lin : (X,Y)∈linearIntervalPairs modelOrder) :
    (∃ p,ReflTransGen (IndexedStep p) X Y) ∨ r=2 := by
  letI := model_finite (2*(r+1)-1) u true
  obtain ⟨m,F,Q,first,last,steps⟩ := cover_coordinates (cover_central (by omega) arc) ne lin.1
  rw [←first,←last] at sp lin ⊢
  by_cases few : m<2
  · left;refine ⟨(Q 0).i,OrdinarySmall.pivot_range steps ?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    simp [pivots]
  let G i := centralModel (F i)
  have line : (G 0,G m)∈linearIntervalPairs SignedMarks.ambient :=
    (linear_interval_equiv (r:=modelOrder) (s:=SignedMarks.ambient) centralModel (fun _ _=>Iff.rfl) _ _).mp lin
  rcases Polygon.CentralSmall.signed_chain_windows (by omega) arc (by omega) G Q steps line with common|small
  · exact Or.inl (common.exists.imp fun _=>OrdinarySmall.pivot_range steps)
  · have total := small.2
    change (code (F 0).val \ code (F m).val).card≤3 at total
    rw [(MarkedCentral.full_loss_iff (by omega) _ _).mpr sp] at total
    exact Or.inr (by omega)
end Local.CentralSmall

namespace Polygon.DirectCore
section
open A344228.Reading A344228.Local
theorem left_chart {h} (hh : 3≤h) (U : Half (2*h-1)) (inv : HalfTurnInvariant U)
    (sp : onlySplitSpokes U) (dia : (0,h)∈U.edges) :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h) (k : ℕ) (hk : Index h j k), U=leftLift jl jh k hk := by
  let T := cutHalf (by omega : 0<h) U dia
  have edge {a b} (hb : b≤h) (succ : b=a+1) : (a,b)∈T.edges := by
    apply T.maximal _ ⟨by change a<b;omega,hb⟩
    rintro ⟨x,y⟩ m
    rw [sorted_cross (by omega : a<b) (T.valid _ m).1]; omega
  let suitable (x : ℕ) := 2≤x ∧ (x,h)∈T.edges
  have has : ∃ x,suitable x := ⟨h-1,by omega,edge le_rfl (by omega)⟩
  let j := Nat.find has
  obtain ⟨jl,arm⟩ := Nat.find_spec has
  have jh : j<h := (T.valid _ arm).1
  have internal {a b} (mem : (a,b)∈T.edges) (ha : 2≤a) (bh : b<h) : b=a+1 := by
    have ab : a<b := (T.valid _ mem).1
    have bound := sp _ _ (by simpa using mem.2) (by dsimp [avoidsSplits];omega) (by dsimp [avoidsSplits];omega)
    have := (cyclic_boundary ab (by omega)).mp bound
    omega
  let spoke k := 2≤k ∧ (0,k)∈T.edges
  have existsSpoke : ∃ k,spoke k := ⟨h,by omega,outerEdge (by omega) T⟩
  let k := Nat.find existsSpoke
  obtain ⟨kl,left⟩ := Nat.find_spec existsSpoke
  have tag {b} (link : 2≤b ∧ ((0,b)∈T.edges ∨ (1,b)∈T.edges)) : Index h j b := by
    refine ⟨link.1,?_⟩
    rcases link.2 with e|e <;> have bh := (T.valid _ e).2 <;>
      have no := (sorted_cross (T.valid _ e).1 jh).not.mp (T.compatible _ e _ arm) <;>
      dsimp only at bh <;> omega
  have hk := tag ⟨kl,Or.inl left⟩
  refine ⟨j,jl,jh,k,hk,?_⟩
  have eq : T=branchHalf jl jh k hk := by
    apply Triangulation.eq_of_subset
    rintro ⟨a,b⟩ e
    have ab : a<b := (T.valid _ e).1
    have bh : b≤h := (T.valid _ e).2
    apply (branch_mem jl jh hk).mpr
    refine ⟨ab,bh,?_⟩
    by_cases b1 : b=1
    · exact Or.inl ⟨by omega,b1⟩
    have b2 : 2≤b := by omega
    by_cases a0 : a=0
    · subst a
      exact Or.inr (Or.inr ⟨tag ⟨b2,Or.inl e⟩,Or.inl ⟨rfl,Nat.find_min' existsSpoke ⟨b2,e⟩⟩⟩)
    by_cases a1 : a=1
    · subst a
      have no := (sorted_cross (by omega : 0<k) (by omega : 1<b)).not.mp (T.compatible _ left _ e)
      exact Or.inr (Or.inr ⟨tag ⟨b2,Or.inr e⟩,Or.inr ⟨rfl,by omega⟩⟩)
    have ha : 2≤a := by omega
    refine Or.inr (Or.inl ⟨ha,?_⟩)
    rcases bh.eq_or_lt with rfl|bl
    · exact Or.inr ⟨rfl,Nat.find_min' has ⟨ha,e⟩⟩
    · exact Or.inl (internal e ha bl)
  exact (glue_cut (by omega) U dia inv).symm.trans (congrArg (glueHalf (by omega : 0<h)) eq)
end
abbrev Linked {h} (T : Half (2*h-1)) (b : ℕ) := (0,b)∈T.edges ∨ (1,b)∈T.edges
theorem fan_link {h j t b} (lo : 2≤j) (hi : j<h) (th : t≤h) (bl : 2≤b) (bh : b<h) :
    Linked (pathLift lo hi t th) b ↔ b≤j := by
  unfold pathLift
  split
  · exact (show Linked (leftLift _ _ _ _) b ↔ _ by
      unfold Linked
      rw [left_lower _ _ _ bh.le,left_lower _ _ _ bh.le,branch_mem,branch_mem]
      unfold Index; omega)
  · rename_i no
    let k := indexAt h (h+1-j) (h-t)
    have hk : Index h (h+1-j) k := indexAt_ok (by omega) (by omega) ⟨h-t,by omega⟩
    let R := rightLift lo hi k hk
    have zero : (0,b)∉R.edges := fun e => R.compatible _ e _ (rightLift_diameter _ _ _)
      ((sorted_cross (by omega : 0<b) (by omega : 1<h+1)).mpr (by omega))
    change ((0,b)∈R.edges ∨ (1,b)∈R.edges) ↔ _
    rw [or_iff_right zero]
    change (1,b)∈(rightLift lo hi k hk).edges ↔ _
    rw [right_lower lo hi hk le_rfl (by omega) bh.le,branch_mem]
    unfold Index;omega
theorem index_from_links {h j k a b} (jl : 2≤j) (jh : j<h) (kl : 2≤k) (kh : k<h)
    (ah : a≤h) (bh : b≤h) (equal : ∀ x,2≤x → x<h →
      (Linked (pathLift jl jh a ah) x ↔ Linked (pathLift kl kh b bh) x)) : j=k := by
  have ord (x) (lo : 2≤x) (hi : x<h) : x≤j ↔ x≤k :=
    ((fan_link jl jh ah lo hi).symm.trans (equal x lo hi)).trans (fan_link kl kh bh lo hi)
  exact le_antisymm ((ord j jl jh).mp le_rfl) ((ord k kl kh).mpr le_rfl)
section
open A344228.Reading
private theorem reflected_spokes {h} (hh : 3≤h) (U : Half (2*h-1)) (sp : onlySplitSpokes U) :
    onlySplitSpokes (reflected (h+1) (by omega) U) := by
  rintro a b ⟨⟨x,y⟩,mem,eq⟩ away₁ away₂
  let k := h+1
  let M := 2*h-1
  have valid := U.valid _ mem
  have xy : x<y := valid.1
  have yM : y≤M := valid.2
  have perm (v) (vh : v≤M) : avoidsSplits h (reflectLabel M k v) ↔ avoidsSplits h v := by
    dsimp [reflectLabel,avoidsSplits,M,k] at *; split_ifs <;> omega
  have ⟨ax,ay⟩ : avoidsSplits h x ∧ avoidsSplits h y := by
    let f := reflectLabel M k
    change (min (f x) (f y),max (f x) (f y))=(a,b) at eq
    rcases le_total (f x) (f y) with z|z
    · rw [min_eq_left z,max_eq_right z,Prod.mk.injEq] at eq
      exact ⟨(perm x (by omega)).mp (show avoidsSplits h (f x) by rwa [eq.1]),(perm y yM).mp (show avoidsSplits h (f y) by rwa [eq.2])⟩
    · rw [min_eq_right z,max_eq_left z,Prod.mk.injEq] at eq
      exact ⟨(perm x (by omega)).mp (show avoidsSplits h (f x) by rwa [eq.2]),(perm y yM).mp (show avoidsSplits h (f y) by rwa [eq.1])⟩
  have bd := sp x y mem ax ay
  rw [←eq]
  have bound : k≤M := by dsimp [M,k];omega
  refine ⟨reflect_valid bound valid,?_⟩
  intro g vg cross
  have back := reflected_cross bound (reflect_valid bound valid) vg cross
  rw [reflectEdge_twice bound valid] at back
  exact bd.2 _ (reflect_valid bound vg) back
section
variable {h} (hh : 3≤h) (U : Half (2*h-1)) (inv : HalfTurnInvariant U) (sp : onlySplitSpokes U)
include hh U inv sp
private theorem on_left (dia : (0,h)∈U.edges) :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h) (t : ℕ) (tj : t<j), pathLift jl jh t (by omega)=U := by
  obtain ⟨j,jl,jh,k,hk,rfl⟩ := left_chart hh U inv sp dia
  obtain ⟨a,rfl⟩ := indexAt_onto jl jh hk
  exact ⟨j,jl,jh,a.val,a.isLt,by simp only [pathLift,dif_pos a.isLt]⟩
theorem supported_state :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h) (t : ℕ) (th : t≤h), pathLift jl jh t th=U := by
  rcases split_diameter hh U inv sp with dia|dia
  · obtain ⟨j,jl,jh,t,tj,eq⟩ := on_left hh U inv sp dia
    exact ⟨j,jl,jh,t,by omega,eq⟩
  · let R := reflected (h+1) (by omega) U
    have d : (0,h)∈R.edges := ⟨_,dia,reflect_d1 (by omega)⟩
    obtain ⟨j,jl,jh,t,tj,eq⟩ := on_left hh R (reflected_symmetric (by omega) _ _ inv) (reflected_spokes hh U sp) d
    have back := congrArg (reflected (h+1) (by omega : h+1≤2*h-1)) eq
    change reflected _ _ _=reflected _ _ (reflected _ _ U) at back
    rw [reflected_involutive] at back
    refine ⟨h+1-j,by omega,by omega,h-t,by omega,?_⟩
    simpa only [pathLift,dif_pos tj,dif_neg (by omega : ¬h-t<h+1-j),rightLift,
      show h+1-(h+1-j)=j by omega,show h-(h-t)=t by omega] using back
end
end
open A344228.Reading

def near {M u} (T : Triangulation M u) (a p x : ℕ) : Prop :=
  orderedChord a x∈T.edges ∨ orderedChord p x∈T.edges

section
variable {M u} {q : Quad M} {T U : Triangulation M u}
private theorem flip_near (f : Flip q T U) (x : ℕ) :
    near T q.a q.i x ↔ near U q.a q.i x := by
  obtain ⟨ap,pr,ps,rb,sb⟩ := q.bounds u
  by_cases xr : x=q.r u
  · subst x
    have t := f.rails.1
    simp only [near,orderedChord,min_eq_left pr.le,max_eq_right pr.le,t.1,t.2,or_true]
  by_cases xs : x=q.s u
  · subst x
    have le := ap.le.trans ps.le
    have t := f.rails.2
    simp only [near,orderedChord,min_eq_left le,max_eq_right le,t.1,t.2,true_or]
  have read (b) (lb : b≤q.i) := f.outside (orderedChord b x)
    (by simp [orderedChord,Prod.mk.injEq];omega) (by simp [orderedChord,Prod.mk.injEq];omega)
  exact or_congr (read _ ap.le) (read _ le_rfl)

private theorem mirror_keep (f : Flip q.opposite T U)
    {e : Chord} (ha : e.2≠M-q.a) (hp : e.2≠M-q.i) : e∈T.edges ↔ e∈U.edges := by
  apply f.outside <;> rintro rfl <;> simp only [Quad.r,Quad.s,Quad.opposite] at ha hp <;> by_cases eq : u (M-q.j)=u (M-q.i) <;> simp_all

end
def agrees {M u} (a p : ℕ) (T U : Triangulation M u) :=
  (∀ e : Chord, Away M a p e.1 → Away M a p e.2 → (e∈T.edges ↔ e∈U.edges)) ∧
    ∀ x, Away M a p x → (near T a p x ↔ near U a p x)

private theorem step_agrees {M u} {q : Quad M} {T U : Triangulation M u} (f : OrbitFlip q T U) (low : q.i<M-q.i) :
    agrees q.a q.i T U := by
  have a := q.ai
  have lower {V W : Triangulation M u} (s : Flip q V W) (e : Chord) (h : Away M q.a q.i e.1) :=
    s.outside e (fun eq=>h.1 (congrArg Prod.fst eq)) (fun eq=>h.2.1 (congrArg Prod.fst eq))
  cases f with
  | single s => exact ⟨fun e h _=>lower s e h,fun x _=>flip_near s x⟩
  | paired s t =>
    refine ⟨fun e l r=>(lower s e l).trans (mirror_keep t r.2.2.1 r.2.2.2),?_⟩
    intro x h
    obtain ⟨_,_,A,P⟩ := h
    have upper (b) (hb : b≤q.i) : orderedChord b x∈_ ↔ _ :=
      mirror_keep t (by change max b x≠M-q.a;omega) (by change max b x≠M-q.i;omega)
    exact (flip_near s x).trans (or_congr (upper _ a.le) (upper _ le_rfl))

private theorem path_agrees {M u a p} {S V : Triangulation M u} (lo : p<M-p) (bd : Boundary M u (a,p))
    (span : Spanning S V) {T} (st : ReflTransGen (Anchored p) S T) (tv : ReflTransGen (Anchored p) T V) :
    agrees a p S T := by
  induction st with
  | refl => exact ⟨fun _ _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩
  | tail st last ih =>
    obtain ⟨q,rfl,f⟩ := last
    have e := boundary_at_step lo st f rfl tv span
    obtain rfl := boundary_lower_unique (by omega : q.i<M) e bd
    have prev := ih ((ReflTransGen.single ⟨q,rfl,f⟩).trans tv)
    have next := step_agrees f lo
    exact ⟨fun e l r=>(prev.1 e l r).trans (next.1 e l r),fun x h=>(prev.2 x h).trans (next.2 x h)⟩

private theorem read_pulled {h} (hh : 3≤h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper)
    {b : ℕ} (lo : 2≤b) (hi : b<h) :
    Linked (pullTri (by omega) P T) b ↔ near T (P.rank 0) (P.rank 1) (P.rank b) := by
  have read (a) (ha : a<b) : (a,b)∈(pullTri (by omega) P T).edges ↔ orderedChord (P.rank a) (P.rank b)∈T.edges :=
    and_iff_right (show Valid (2*h-1) (a,b) from ⟨ha,by change b≤2*h-1;omega⟩)
  exact or_congr (read 0 (by omega)) (read 1 (by omega))

open A344228.Reading
theorem fixed_positions {h} (hh : 3≤h) (P : RankedPolygon h) (start : P.rank 0<P.rank 1) (low : P.rank 1<h)
    {S V : Triangulation (2*h-1) P.upper} (path : Relation.TransGen (Anchored (P.rank 1)) S V)
    (sp : Spanning S V) (sym : HorizontalSymmetric S) :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h), ∀ {T}, HorizontalSymmetric T →
      ReflTransGen (Anchored (P.rank 1)) S T → ReflTransGen (Anchored (P.rank 1)) T V →
        ∃ t, ∃ ht : t≤h, pushTri (by omega) P (pathLift jl jh t ht)=T := by
  have cv : Valid (2*h-1) (0,1) := ⟨by decide,by change 1≤2*h-1;omega⟩
  have cb := (pull_boundary_iff (by omega) P cv).mp ((cyclic_boundary cv.1 cv.2).mpr (Or.inl rfl))
  change Boundary _ _ (min (P.rank 0) (P.rank 1),max (P.rank 0) (P.rank 1)) at cb
  rw [min_eq_left start.le,max_eq_right start.le] at cb
  have obs {T} (st : ReflTransGen (Anchored (P.rank 1)) S T) (tv : ReflTransGen (Anchored (P.rank 1)) T V) :=
    path_agrees (by omega) cb sp st tv
  have whole := obs path.to_reflTransGen .refl
  have chart {T} (inv : HorizontalSymmetric T) (st : ReflTransGen (Anchored (P.rank 1)) S T)
      (tv : ReflTransGen (Anchored (P.rank 1)) T V) :=
    supported_state hh (pullTri (by omega) P T) (pull_symmetric (by omega) P T inv)
      (pull_only_split hh P T (fun e he l r => by
        have ed := ((obs st tv).1 e l r).mpr he
        exact sp e ed ((whole.1 e l r).mp ed)))
  obtain ⟨j,jl,jh,t,th,origin⟩ := chart sym .refl path.to_reflTransGen
  refine ⟨j,jl,jh,?_⟩
  intro T inv st tv
  obtain ⟨k,kl,kh,s,sh,here⟩ := chart inv st tv
  obtain rfl : j=k := index_from_links jl jh kl kh th sh (fun b bl bh=>by
    rw [origin,here,read_pulled hh P S bl bh,read_pulled hh P T bl bh]
    exact (obs st tv).2 _ (rank_away hh P (by omega) (by dsimp [avoidsSplits];omega)))
  exact ⟨s,sh,by rw [here,push_pull]⟩

end Polygon.DirectCore

namespace Polygon
open A344228.Reading
private theorem rank_one_at_last {h j} (hh : 3≤h) (P : RankedPolygon h) (st : P.rank 0<P.rank 1)
    (sm : P.rank 1<h) (lo : 2≤j) (hi : j<h) {X Y : Triangulation (2*h-1) P.upper}
    (path : ReflTransGen (Anchored (P.rank 1)) X Y) (span : Spanning X Y)
    (last : X=hState P lo hi h le_rfl ∨ Y=hState P lo hi h le_rfl) : P.rank 1=1 := by
  by_contra notOne
  let e : Chord := (1,2*h-1)
  let c := imageChord P.rank e
  have lastRank := (pivot_halves hh P st sm).2 (by omega)
  have le : c.2≤P.rank 1 := max_le le_rfl lastRank.le
  have edge := (path_exchanges lo hi (by omega : h-1<h)).2.1
  have physical : e∈(pathLift lo hi h le_rfl).edges := by
    simpa only [other_last lo hi,show h-1+1=h by omega,e] using edge
  have mapped : c∈(hState P lo hi h le_rfl).edges := ⟨e,physical,rfl⟩
  have fixed := path_preserve (by omega : P.rank 1<2*h-1-P.rank 1) path le
  have member : c∈X.edges := last.elim (fun eq=>eq ▸ mapped) (fun eq=>fixed.mpr (eq ▸ mapped))
  have bd := (pull_boundary_iff (by omega) P ((pathLift lo hi h le_rfl).valid _ physical)).mpr
    (span c member (fixed.mp member))
  have bad := (cyclic_boundary (by omega : 1<2*h-1) le_rfl).mp bd
  omega
end Polygon
namespace Polygon.EndpointModel
open A344228.Reading A344228.Local
structure Shape (h p : ℕ) where
  j : ℕ
  a : ℕ
  b : ℕ
  lo : 2≤j
  hi : j<h
  lt : a<b
  bh : b≤h
  geometry : (a=0 ∧ b=h) ∨ (j=2 ∧ a=1 ∧ b=h) ∨ (j=h-1 ∧ a=0 ∧ b=h-1)
  rank_ok : p=1 ∨ b<h
private theorem shape_ext {h p} {v w : Shape h p} (j : v.j=w.j) (a : v.a=w.a) (b : v.b=w.b) : v=w := by
  cases v;cases w;cases j;cases a;cases b;rfl
def fullEquiv {h} (hh : 3≤h) : Fin h ≃ Shape h 1 where
  toFun i := if main : i.val<h-2 then
    ⟨i+2,0,h,by omega,by omega,by omega,le_rfl,Or.inl ⟨rfl,rfl⟩,Or.inl rfl⟩
    else if i.val=h-2 then ⟨2,1,h,by omega,by omega,by omega,le_rfl,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),Or.inl rfl⟩
    else ⟨h-1,0,h-1,by omega,by omega,by omega,by omega,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),Or.inl rfl⟩
  invFun w := ⟨if w.a=1 then h-2 else if w.b=h then w.j-2 else h-1,by have := w.hi;split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext;have := i.isLt;dsimp only;split_ifs <;> dsimp at * <;> omega
  right_inv w := by
    obtain ⟨j,a,b,lo,hi,lt,bh,geom,rank⟩ := w
    apply shape_ext <;> dsimp <;> split_ifs <;> dsimp at * <;> omega
theorem shape_size {h p} (hh : 3≤h) : Nat.card (Shape h p)=if p=1 then h else 1 := by
  split_ifs with label
  · subst p; exact (card_congr (fullEquiv hh).symm).trans (Nat.card_fin _)
  · let w : Shape h p := ⟨h-1,0,h-1,by omega,by omega,by omega,by omega,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),Or.inr (by omega)⟩
    have only (v : Shape h p) : v=w := by
      have := v.geometry; have := v.rank_ok
      apply shape_ext <;> dsimp [w] <;> omega
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (only a).trans (only b).symm⟩,⟨w⟩⟩
abbrev Model {h} (P : RankedPolygon h) := localModel (2*h-1) P.upper true
noncomputable def state {h j} (P : RankedPolygon h) (lo : 2≤j) (hi : j<h) (i : ℕ) : Model P :=
  let q := min i h
  let T := hState P lo hi q (min_le_right _ _)
  centralModel.symm ⟨T,(symmetric_iff_horizontal _).mpr (push_symmetric _ _ _ (pathLift_symmetric lo hi _))⟩
theorem state_eq {h j i} (P : RankedPolygon h) (lo : 2≤j) (hi : j<h) (ih : i≤h) :
    (state P lo hi i).val=hState P lo hi i ih := by simp only [state,centralModel,min_eq_left ih]; rfl
def dirPair {α} (flag : Bool) (a b : α) : α×α := if flag then (b,a) else (a,b)
noncomputable def directed {h} (P : RankedPolygon h) (w : Shape h (P.rank 1)) : Model P × Model P :=
  dirPair (P.upper (P.rank 1)) (state P w.lo w.hi w.a) (state P w.lo w.hi w.b)
def Marked {M} (u : Coloring) (p : ℕ) : Set (localModel M u true × localModel M u true) :=
  {z | z∈ProperSpans M u true ∧ ReflTransGen (IndexedStep p) z.1 z.2}
end Polygon.EndpointModel

namespace Reading.AllArcs
open A344228.Polygon
open A344228.Reading.Insert

theorem reverses_of_clock {n u} (anti : Anti (2*n+1) u) (T : AllArcs.HPoly (n:=n) u)
    (v : Clock (2*n+1)) (time : ∀ i, Inside (2*n+1) i → v.time i=canonicalTime T.val i) :
    Reverses v := by
  intro a b ha hb ab
  have inner {i} (hi : Inside (2*n+1) i) : Inside (2*n+1) (2*n+1-i) := by unfold Inside at *; omega
  rw [time a ha,time b hb] at ab
  rw [time _ (inner hb),time _ (inner ha)]
  exact canonicalTime_lt _ (inner hb) (reflected_canonical anti T ha.2.le hb.2.le ((canonicalTime_lt_iff _ ha hb).mp ab))

end Reading.AllArcs

namespace Local.FanClock
open A344228.Polygon A344228.Reading

theorem signed_project {h u p} (hh : 0<h) (arc : OppositeArcs h u) (hp : Inside (2*h-1) p)
    {X Y : localModel (2*h-1) u true} (xy : modelOrder X Y)
    (off : ∀ a b, Inside (2*h-1) a → Inside (2*h-1) b → a<b → a≠p → b≠p →
      a≠2*h-1-p → b≠2*h-1-p → (Forced X.val b a ↔ Forced Y.val b a)) :
    (X,Y)∈linearIntervalPairs modelOrder := by
  have rev (Z : localModel (2*h-1) u true) : Insert.Reverses (clock Z.val) := by
    obtain ⟨n,rfl⟩ : ∃ n,h=n+1 := ⟨h-1,by omega⟩
    exact AllArcs.reverses_of_clock arc.opposite ⟨Z.val,(centralModel Z).property⟩ (clock Z.val) (fun _ _=>rfl)
  have cmp (T : Triangulation (2*h-1) u) {a b} (ha : Inside (2*h-1) a) (hb : Inside (2*h-1) b) (ab : a<b) :
      (clock T).time b < (clock T).time a ↔ Forced T b a := by
    exact (canonicalTime_lt_iff T hb ha).trans (by simp [canonical, ab.not_gt])
  have project (A B : localModel (2*h-1) u true) (le : ClockLE (clock A.val) (clock B.val)) : modelOrder A B := by
    simpa only [modelOrder,clock_sweeps] using ClockOrder.reach u (clock A.val) (clock B.val)
      (fun x hx=>(canonicalTime_bounds A.val hx).2) le
  refine ⟨xy,?_⟩
  intro A B xa ay xb by'
  have rank a b ha hb ab ap bp ar br :=
    (cmp X.val ha hb ab).trans ((off a b ha hb ab ap bp ar br).trans (cmp Y.val ha hb ab).symm)
  exact (Insert.joint_between (fun _=>⟨rfl,hp⟩) rank
    (fun _=>rev X) (fun _=>rev Y) (fun _=>rev A) (fun _=>rev B) (clock_mono xa)
    (clock_mono ay) (clock_mono xb) (clock_mono by')).imp (project A B) (project B A)

end Local.FanClock

namespace Reading.CutOrder
open A344228.Polygon

private theorem slide {M u l r z} (w:Boundary M u (l,r)) (zi:Inside M z) :
    (∀ t,r<t → t≤M → z≠r → belowCut u (l,t) z=belowCut u (r,t) z) ∧
    (∀ t,t<l → z≠l → belowCut u (t,l) z=belowCut u (t,r) z) := by
  obtain ⟨s,L,R,G⟩:=(rimPattern u w.1.1 w.1.2).mp w
  have lr:l<r:=w.1.1
  obtain ⟨_,_⟩:=zi
  have := G z
  constructor <;> intros <;> dsimp [belowCut] <;> split_ifs <;> first | rfl | (cases s <;> cases hz:u z <;> grind)
theorem cut_wall {M u} {S T : Triangulation M u} {q : Quad M} (f : Flip q S T) {x y}
    (xi:Inside M x) (yi:Inside M y)
    (wall : (Boundary M u (q.a,q.i) ∧ x≠q.i ∧ y≠q.i) ∨ (Boundary M u (q.j,q.c) ∧ x≠q.j ∧ y≠q.j)) :
    (∀ e∈S.edges, belowCut u e x=false → belowCut u e y=false) ↔
      (∀ e∈T.edges, belowCut u e x=false → belowCut u e y=false) := by
  let R (e:Chord):=belowCut u e x=false → belowCut u e y=false
  suffices lift : R (q.i,q.r u) → R (q.a,q.s u) → R (q.a,q.r u) ∧ R (q.i,q.s u) from
    ⟨fun p=>f.carry p lift,fun p=>f.symm.carry p lift⟩
  intro A B;dsimp only [R] at *
  have d:=q.bounds u
  rcases wall with ⟨w,a,b⟩|⟨w,a,b⟩
  · have sub {t z} (it:q.i<t) (tm:t≤M) (zi:Inside M z) (ne:z≠q.i):=
      (slide w zi).1 t it tm ne
    simpa only [sub d.2.1 d.2.2.2.1 xi a,sub d.2.1 d.2.2.2.1 yi b,
      sub d.2.2.1 d.2.2.2.2 xi a,sub d.2.2.1 d.2.2.2.2 yi b] using And.intro A B
  · have sub {t z} (tj:t<q.j) (zi:Inside M z) (ne:z≠q.j) :
        belowCut u (t,q.r u) z=belowCut u (t,q.s u) z := by
      unfold Quad.r Quad.s;split
      · exact (slide w zi).2 t tj ne
      · exact ((slide w zi).2 t tj ne).symm
    simpa only [sub (q.ai.trans q.ij) xi a,sub (q.ai.trans q.ij) yi b,sub q.ij xi a,sub q.ij yi b] using And.intro B A
theorem forced_wall_path {h u} (hh : 0<h) (arc : OppositeArcs h u) {p} (hp : p<2*h-1-p)
    {S T : Triangulation (2*h-1) u} (path : ReflTransGen (Anchored p) S T) (sp : Spanning S T)
    {x y} (xi : Inside (2*h-1) x) (yi : Inside (2*h-1) y) (yx : y<x)
    (xp : x≠p) (yp : y≠p) (xr : x≠2*h-1-p) (yr : y≠2*h-1-p) : Forced S x y ↔ Forced T x y := by
  let cuts (V : Triangulation (2*h-1) u) := ∀ e∈V.edges, belowCut u e x=false → belowCut u e y=false
  have part {V} (pre : ReflTransGen (Anchored p) S V) (post : ReflTransGen (Anchored p) V T) :
      cuts S ↔ cuts V := by
    induction pre with
    | refl => rfl
    | tail pre step ih =>
      obtain ⟨q,qi,f⟩ := step
      have wall := boundary_at_step hp pre f qi post sp
      rw [←qi] at wall
      apply (ih ((ReflTransGen.single ⟨q,qi,f⟩).trans post)).trans
      have low {A B} (g : Flip q A B) := cut_wall g xi yi (Or.inl ⟨wall,qi ▸ xp,qi ▸ yp⟩)
      cases f with
      | single g => exact low g
      | paired g k =>
        have bd := (MarkedCentral.boundary_mirror_iff hh arc wall.1).mpr wall
        exact (low g).trans (cut_wall k xi yi (Or.inr ⟨bd,by simpa [Quad.opposite,qi] using xr,
          by simpa [Quad.opposite,qi] using yr⟩))
  exact (forced_iff _ yi xi yx).trans ((part path .refl).trans (forced_iff _ yi xi yx).symm)

end Reading.CutOrder

namespace Polygon.EndpointModel
section
open A344228.Reading A344228.Local
theorem tagged_anchored {h u p} (hh : 0<h) (arc : OppositeArcs h u) {X Y : localModel (2*h-1) u true}
    (path : ReflTransGen (IndexedStep p) X Y) : ReflTransGen (Anchored p) X.val Y.val := by
  induction path with
  | refl => exact .refl
  | @tail T U _ edge ih =>
    obtain ⟨q,pin,ex⟩ := edge
    exact ih.tail (((folded_step_iff arc.opposite).mp
      ⟨(centralModel T).property,(centralModel U).property,q,pin,ex⟩).anchored hh arc)
theorem encode {h} (hh : 3≤h) (P : RankedPolygon h) (arc : OppositeArcs h P.upper)
    (st : P.rank 0<P.rank 1) (sm : P.rank 1<h) (w : Shape h (P.rank 1)) :
    directed P w∈Marked P.upper (P.rank 1) := by
  let f := state P w.lo w.hi
  let p := P.rank 1
  have ab := w.lt;have bh := w.bh
  have step {z} (zb : z<w.b) := canonical_pivot_step w.lo w.hi (by omega : z<h) P st
    (ranked_steps w.lo w.hi P st sm w.geometry w.rank_ok zb).1
    (ranked_steps w.lo w.hi P st sm w.geometry w.rank_ok zb).2
  have edge {X Y : Model P} (hit : HPivotStep P.upper p X.val Y.val) : IndexedStep p X Y :=
    ((folded_step_iff arc.opposite).mpr hit).2.2
  let pair := directed P w
  have path : ReflTransGen (IndexedStep p) pair.1 pair.2 := by
    let R (X Y : Model P) := if P.upper p then IndexedStep p Y X else IndexedStep p X Y
    have run {z} (hz : z<w.b) : R (f z) (f (z+1)) := by
      have link := step hz
      cases flag : P.upper (P.rank 1) <;> simp only [p,R,flag,Bool.false_eq_true,if_false,if_true] <;>
        apply edge <;> simpa only [flag,Bool.false_eq_true,if_false,if_true,f,
          state_eq P _ _ (by omega : z≤h),state_eq P _ _ (by omega : z+1≤h)] using link
    have reach := range_path (p:=f) (m:=w.b) (R:=R) (fun _=>run) ab.le le_rfl
    cases flag : P.upper (P.rank 1) <;> simp only [pair,directed,dirPair,flag,Bool.false_eq_true,if_false,if_true]
    · simpa only [R,p,flag,Bool.false_eq_true,if_false] using reach
    · exact Relation.reflTransGen_swap.mp (by simpa only [R,p,flag,if_true] using reach)
  have span : Spanning pair.1.val pair.2.val := by
    have geom := (spanning_push (by omega) P _ _).mpr ((path_spanning_iff w.lo w.hi ab bh).mpr w.geometry)
    cases flag : P.upper (P.rank 1) <;> simp [pair,directed,dirPair,flag,state_eq P _ _ (ab.le.trans bh),state_eq P _ _ bh]
    · exact geom
    · exact fun e a b=>geom e b a
  have xy : modelOrder pair.1 pair.2 := by
    apply path.lift' (fun X=>X.val)
    intro X Y ⟨q,_,ex⟩
    exact orbit_to_path ((exchange_rise (by omega) arc (centralModel X).property
      (centralModel Y).property).mpr ⟨q,ex⟩)
  refine ⟨⟨fun eq=>Ordinary.not_self_spanning (by omega) _ (eq ▸ span),
    FanClock.signed_project (h:=h) (p:=p) (by omega) arc ⟨by dsimp [p];omega,by dsimp [p];omega⟩ xy ?_,span⟩,path⟩
  intro a b ha hb r ap bp ar br
  exact CutOrder.forced_wall_path (by omega) arc (by dsimp [p];omega) (tagged_anchored (by omega) arc path)
    span hb ha r bp ap br ar
end
section
open A344228.Reading A344228.Local
theorem decode {h} (hh : 3≤h) (P : RankedPolygon h) (arc : OppositeArcs h P.upper)
    (st : P.rank 0<P.rank 1) (sm : P.rank 1<h) {z : Model P × Model P}
    (mem : z∈Marked P.upper (P.rank 1)) : ∃ w, directed P w=z := by
  letI := modelPO (2*h-1) P.upper true
  obtain ⟨X,Y⟩ := z
  obtain ⟨⟨ne,lin,span⟩,tag⟩ := mem
  have path := tagged_anchored (by omega) arc tag
  have strict : TransGen (Anchored (P.rank 1)) X.val Y.val := by
    rcases path.cases_head with same|⟨Z,first,more⟩
    · exact (ne (Subtype.ext same)).elim
    · exact .head' first more
  have sym (T : Model P) := (symmetric_iff_horizontal T.val).mp (centralModel T).property
  obtain ⟨j,jl,jh,nodes⟩ := DirectCore.fixed_positions hh P st sm strict span (sym X)
  obtain ⟨a,ah,xa⟩ := nodes (sym X) .refl path
  obtain ⟨b,bh,yb⟩ := nodes (sym Y) path .refl
  have equal {k} (kh : k≤h) (T : Model P) (eq : hState P jl jh k kh=T.val) : T=state P jl jh k :=
    Subtype.ext (eq.symm.trans (state_eq P _ _ kh).symm)
  have first := equal ah X xa
  have last := equal bh Y yb
  have build (a b) (ab : a<b) (bh : b≤h)
      (atEnds : (X=state P jl jh a ∧ Y=state P jl jh b) ∨ (Y=state P jl jh a ∧ X=state P jl jh b)) :
      ∃ v, directed P v=(X,Y) := by
    have ends : (X.val=hState P jl jh a (ab.le.trans bh) ∧ Y.val=hState P jl jh b bh) ∨
        (Y.val=hState P jl jh a (ab.le.trans bh) ∧ X.val=hState P jl jh b bh) := by
      rcases atEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [state_eq P _ _ (ab.le.trans bh),state_eq P _ _ bh]
    let v : Shape h (P.rank 1) := ⟨j,a,b,jl,jh,ab,bh,by
      apply (path_spanning_iff jl jh ab bh).mp
      apply (spanning_push (by omega) P _ _).mp
      change Spanning (hState P jl jh a _) (hState P jl jh b _)
      rcases ends with ⟨x,y⟩|⟨y,x⟩ <;> rw [←x,←y]
      · exact span
      · exact fun e h k=>span e k h,by
      by_cases last : b=h
      · subst b;exact Or.inl (rank_one_at_last hh P st sm jl jh path span
          (ends.elim (fun z=>Or.inr z.2) (fun z=>Or.inl z.2)))
      · exact Or.inr (by omega)⟩
    have xy : directed P v=(X,Y) ∨ directed P v=(Y,X) := by
      rcases atEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases flag : P.upper (P.rank 1) <;> simp [directed,dirPair,v,flag]
    refine ⟨v,xy.elim id (fun rev=>?_)⟩
    have back := (encode hh P arc st sm v).1.2.1
    rw [rev] at back
    exact (ne (le_antisymm (show X≤Y from lin.1) (show Y≤X from back.1))).elim
  rcases lt_trichotomy a b with ab|same|ba
  · exact build a b ab bh (Or.inl ⟨first,last⟩)
  · subst b;exact (ne (first.trans last.symm)).elim
  · exact build b a ba ah (Or.inr ⟨last,first⟩)
theorem inject {h} (P : RankedPolygon h) : Function.Injective (directed P) := by
  have point {j k a b} (jl : 2≤j) (jh : j<h) (kl : 2≤k) (kh : k<h) (ah : a≤h) (bh : b≤h)
      (ab : a≤b+1) (ba : b≤a+1) (eq : state P jl jh a=state P kl kh b) : j=k ∧ a=b := by
    have v := congrArg (fun X : Model P => pullTri (by omega : 0<h) P X.val) eq
    simp only [state_eq P _ _ ah,state_eq P _ _ bh,hState,pull_push] at v
    obtain rfl := DirectCore.index_from_links jl jh kl kh ah bh (fun _ _ _=>v ▸ Iff.rfl)
    refine ⟨rfl,?_⟩
    have near {t} (th : t<h) : pathLift jl jh t (by omega)≠pathLift jl jh (t+1) (by omega) :=
      fun same=> (path_exchanges jl jh th).1.2 (same ▸ (path_exchanges jl jh th).1.1)
    by_contra ne
    rcases (show b=a+1 ∨ a=b+1 by omega) with rfl|rfl
    · exact near (by omega) v
    · exact near (by omega) v.symm
  intro x y eq
  have sides : state P x.lo x.hi x.a=state P y.lo y.hi y.a ∧
      state P x.lo x.hi x.b=state P y.lo y.hi y.b := by
    cases flag : P.upper (P.rank 1) <;> simpa [directed,dirPair,flag,and_comm] using eq
  have := x.geometry;have := y.geometry
  obtain ⟨j,a⟩ := point _ _ _ _ (x.lt.le.trans x.bh) (y.lt.le.trans y.bh) (by omega) (by omega) sides.1
  have b := (point _ _ _ _ x.bh y.bh (by omega) (by omega) sides.2).2
  cases x;cases y;dsimp at *;simp_all
theorem marked_size {h} (hh : 3≤h) (P : RankedPolygon h) (arc : OppositeArcs h P.upper)
    (st : P.rank 0<P.rank 1) (sm : P.rank 1<h) :
    (Marked (M:=2*h-1) P.upper (P.rank 1)).ncard=if P.rank 1=1 then h else 1 := by
  let E := ofBijective (fun w => (⟨directed P w,encode hh P arc st sm w⟩ : ↥(Marked P.upper (P.rank 1))))
    ⟨fun _ _ eq=>inject P (congrArg Subtype.val eq),fun z=>by
      obtain ⟨w,eq⟩ := decode hh P arc st sm z.property
      exact ⟨w,Subtype.ext eq⟩⟩
  exact (card_congr E.symm).trans (shape_size hh)
end
open A344228.Reading A344228.Local
private theorem fixed_orbit {M} {e f : Chord} (v : Valid M f) (h : e∈orbit M true f)
    (he : mirror M e=e) : e=f := by
  rcases same_orbit.mp h with eq|rfl
  · exact eq
  · exact (mirror_back v).symm.trans he |>.symm

theorem marked_pivot_only {n u} (hn : 2≤n) (arc : OppositeArcs (n+1) u)
    {z : localModel (2*(n+1)-1) u true × _} {p} (mem : z∈Marked u p) :
    0<p ∧ p≤n ∧ ∀ q, z∈Marked u q → q=p := by
  obtain ⟨X,Y⟩ := z
  let M := 2*(n+1)-1
  let A := localModel M u true
  have dia (T : A) := signed_diameter arc (by omega) T.val (centralModel T).property
  let d (T : A) := (dia T).choose
  have spec (T : A) : d T∈T.val.edges ∧ mirror M (d T)=d T := (dia T).choose_spec
  have bound (T : A) : (d T).1≤n := by
    obtain ⟨i,eq,_⟩ := MarkedCentral.name_diameter (T.val.valid _ (spec T).1) (spec T).2
    rw [←eq];exact Nat.le_of_lt_succ i.isLt
  let change (r : ℕ) (T U : A) := if u r then (d T).1=r ∧ (d U).1<r else (d T).1<r ∧ (d U).1=r
  have lost {T U : A} {e} (ne : d T≠d U)
      (ex : ∀ g,(g∈T.val.edges ∧ g∉U.val.edges) ↔ g∈orbit M true e) : d T=e := by
    have no : d T∉U.val.edges := fun dx=>ne (fixed_unique arc.opposite dx (spec U).1 (spec T).2 (spec U).2)
    exact fixed_orbit (T.val.valid _ ((ex _).mpr (same_orbit.mpr (Or.inl rfl))).1)
      ((ex _).mp ⟨(spec T).1,no⟩) (spec T).2
  have trace {T U : A} {r} (path : ReflTransGen (IndexedStep r) T U) :
      d T=d U ∨ change r T U := by
    induction path using ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head T V edge _ later =>
      by_cases tv : d T=d V
      · simpa only [change,tv] using later
      obtain ⟨q,pin,ex⟩ := edge
      obtain ⟨_,_,q,rfl,hit⟩ := (folded_step_iff arc.opposite).mp
        (show FoldedPivotStep u _ T.val V.val from ⟨(centralModel T).property,(centralModel V).property,q,pin,ex⟩)
      have eq := lost tv hit.1;have eq' := lost (Ne.symm tv) hit.2
      have ai := q.ai
      have ch : change q.i T V := by
        unfold change;rw [eq,eq'];cases flag : u q.i <;> simp [old,new,flag,ai]
      rcases later with same|next
      · right;simpa only [change,←same] using ch
      unfold change at ch next
      split at ch <;> simp_all
  have diff : d X≠d Y := by
    have full := (MarkedCentral.full_loss_iff (by omega : 2≤M) X.val Y.val).mpr mem.1.2.2
    intro same
    apply MarkedCentral.no_shared_full (by omega) arc (centralModel X) (centralModel Y) ?_
      (d X) (spec X).1 (spec X).2 (same ▸ (spec Y).1)
    change (code X.val \ code Y.val).card=2*n-1
    dsimp [M] at full;omega
  have key {r} (tag : (X,Y)∈Marked u r) : 0<r ∧ r=max (d X).1 (d Y).1 := by
    have ch := (trace tag.2).resolve_left diff
    dsimp only [change,Prod.fst,Prod.snd] at ch
    split at ch <;> omega
  have := bound X;have := bound Y
  have id := key mem
  exact ⟨id.1,by omega,fun q tag=>(key tag).2.trans id.2.symm⟩
theorem total {n u} (hn : 3≤n) (arc : OppositeArcs (n+1) u) :
    (ProperSpans (2*(n+1)-1) u true).ncard=2*n := by
  letI := model_finite (2*(n+1)-1) u true
  let erase (z : Σ i : Fin n, ↥(Marked (M:=2*(n+1)-1) u (i.val+1))) : ↥(ProperSpans (2*(n+1)-1) u true) :=
    ⟨z.2.val,z.2.property.1⟩
  have bij : Bijective erase := by
    constructor
    · rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ eq
      obtain rfl : x=y := congrArg Subtype.val eq
      have name := (marked_pivot_only (by omega) arc hx).2.2 _ hy
      obtain rfl : i=j := Fin.ext (by omega)
      rfl
    · rintro ⟨⟨X,Y⟩,ne,line,span⟩
      obtain mask|small := CentralSmall.central_pivot_or_small (by omega) arc ne span line
      · obtain ⟨p,tags⟩ := mask
        have hz : (X,Y)∈Marked u p := ⟨⟨ne,line,span⟩,tags⟩
        obtain ⟨pos,bd,_⟩ := marked_pivot_only (by omega) arc hz
        exact ⟨⟨⟨p-1,by omega⟩,⟨(X,Y),by simpa only [show p-1+1=p by omega] using hz⟩⟩,rfl⟩
      · omega
  have term (i : ℕ) (hi : i<n) : (Marked (M:=2*(n+1)-1) u (i+1)).ncard=if i=0 then n+1 else 1 := by
    obtain ⟨P,bank,tag,st⟩ := exists_ranked_pivot arc (by omega : 0 < i+1) (by omega : i+1 < n+1)
    have ac : OppositeArcs (n+1) P.upper := by rwa [bank]
    have count := marked_size (by omega) P ac st (by rw [tag];omega)
    rw [bank,tag] at count
    simpa using count
  change Nat.card ↥(ProperSpans (2*(n+1)-1) u true)=2*n
  rw [←card_congr (ofBijective erase bij),card_sigma]
  change (∑ i : Fin n, (Marked (M:=2*(n+1)-1) u (i.val+1)).ncard)=2*n
  rw [Fin.sum_univ_eq_sum_range (fun i=>(Marked (M:=2*(n+1)-1) u (i+1)).ncard) n,
    sum_congr rfl (fun i hi=>term i (mem_range.mp hi))]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  rw [Finset.sum_range_succ']
  simp; omega
end Polygon.EndpointModel

namespace Polygon.MarkedCentral
section
open Reading Local Polygon.MarkedCounts MarkedChord
private theorem hexagon_spans {u} (arc : OppositeArcs 3 u) :
    (ProperSpans 5 u true).ncard=5 := by
  obtain ⟨t⟩ := SampleOrder.ticket 2 ⟨by decide,by decide⟩ true u (fun _ => arc.opposite)
  exact SampleOrder.five t
private theorem high_spans {k u} (hk : 3≤k) (arc : OppositeArcs (k+1) u) :
    (ProperSpans (2*k+1) u true).ncard=2*k := by
  rw [←show 2*(k+1)-1=2*k+1 by omega]
  exact EndpointModel.total hk arc
theorem central_initial {k u} (hk : 0<k) (arc : OppositeArcs (k+1) u) :
    Nat.card (CentralAt (k+1) u k)=centralBase k := by
  apply central_base_of_spans hk arc
  change (ProperSpans (2*k+1) u true).ncard=centralBase k
  by_cases one : k=1
  · subst k
    exact square_base arc
  by_cases two : k=2
  · subst k; exact hexagon_spans arc
  rw [high_spans (by omega) arc]
  simp [centralBase,ordinaryBase,one,two]
end

open Reading Local Polygon.MarkedCounts MarkedChord
theorem ordinary_above {r k} (h : r<k) (u : Coloring) : Nat.card (OrdinaryAt r k u)=0 := by
  letI : IsEmpty (OrdinaryAt r k u) := ⟨fun p => by
    have b := loss_le_rank (by omega : 2 ≤ r+2) p.val.1 p.val.2
    have e := p.property.2
    omega⟩
  simp
end Polygon.MarkedCentral

namespace Polygon.MarkedCounts
section
open Local
private abbrev Good {M u} (k : ℕ) (X Y : Triangulation M u) :=
  (X,Y) ∈ linearIntervalPairs (UpPath) ∧ (code X \ code Y).card=k
private def namedFace {n u k} (d : ↥(internalChords n u)) :
    AtChord n k u d.val ≃ {z : Face d × Face d // Good k z.1.val z.2.val} where
  toFun p := by
    have present := mem_inter.mp p.property
    exact ⟨(⟨p.val.val.1,(mem_code _ _).mp (mem_sdiff.mp present.1).1⟩,
      ⟨p.val.val.2,(mem_code _ _).mp present.2⟩),p.val.property⟩
  invFun p := ⟨⟨(p.val.1.val,p.val.2.val),p.property⟩,mem_inter.mpr
    ⟨mem_sdiff.mpr ⟨(mem_code _ _).mpr p.val.1.property,(inside d).2⟩,
      (mem_code _ _).mpr p.val.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def pairedExtras {α β : Type*} (P : α → α → Prop) :
    {p : (α × β) × (α × β) // P p.1.1 p.2.1 ∧ p.1.2=p.2.2} ≃
      {p : α × α // P p.1 p.2} × β where
  toFun p := (⟨(p.val.1.1,p.val.2.1),p.property.1⟩,p.val.1.2)
  invFun z := ⟨((z.1.val.1,z.2),(z.1.val.2,z.2)),z.1.property,rfl⟩
  left_inv := by rintro ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,p,e⟩; cases e; rfl
  right_inv _ := rfl
private noncomputable def splitCases {X I : Type*} (g : X → Prop) (q : I → X → Prop)
    (ex : ∀ x, g x ↔ ∃ i, q i x) (uniq : ∀ {x i j}, q i x → q j x → i=j) :
    {x // g x} ≃ ((i : I) × {x // q i x}) := by
  let f (z : (i : I) × {x // q i x}) : {x // g x} := ⟨z.2.val,(ex _).mpr ⟨z.1,z.2.property⟩⟩
  refine (ofBijective f ⟨?_,?_⟩).symm
  · rintro ⟨i,⟨x,p⟩⟩ ⟨j,⟨y,r⟩⟩ eq
    have same : x=y := congrArg Subtype.val eq
    subst y
    cases uniq p r
    rfl
  · rintro ⟨x,h⟩
    obtain ⟨i,hi⟩ := (ex x).mp h
    exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
private def stationary {X A B : Type*} (E : X ≃ A × B) (q : A → A → Prop) :
    {z : X × X // (E z.1).2 = (E z.2).2 ∧ q (E z.1).1 (E z.2).1} ≃
      {z : A × A // q z.1 z.2} × B :=

  ((E.prodCongr E).subtypeEquiv (fun _ => and_comm)).trans (pairedExtras q)
private theorem split_val {n u} (P : BoundaryCoordinates (n+2) u) (d : ↥(internalChords n u))
    (b : Bool) (X : Face d) :
    splitPolygon P d b X =
      ((bankCoordinates P d b).restrict (restrictCell d.val b X.val X.property),
       (bankCoordinates P d (!b)).restrict (restrictCell d.val (!b) X.val X.property)) := by
  cases b <;> rfl
noncomputable def ordinaryCutFibre {n k u} (hk : 0<k) (P : BoundaryCoordinates (n+2) u)
    (d : ↥(internalChords n u)) :
    AtChord n k u d.val ≃ (b : Bool) ×
      (OrdinaryAt (sideRank P d b).val k (sideDec P d b) × Bank P d (!b)) := by
  let C := bankCoordinates P d
  let E := splitPolygon P d
  let g (z : Face d × Face d) := Good k z.1.val z.2.val
  let q (b : Bool) (z : Face d × Face d) :=
    (E b z.1).2 = (E b z.2).2 ∧ Good k (E b z.1).1 (E b z.2).1
  have raw (b : Bool) (z : Face d × Face d) : q b z ↔
      restrictCell d.val (!b) z.1.val z.1.property = restrictCell d.val (!b) z.2.val z.2.property ∧
        Good k ((C b).restrict (restrictCell d.val b z.1.val z.1.property))
          ((C b).restrict (restrictCell d.val b z.2.val z.2.property)) := by
    dsimp only [q,E]
    rw [split_val,split_val]
    change ((C (!b)).equiv u _ = (C (!b)).equiv u _ ∧ _) ↔ _
    exact and_congr_left (fun _ => ((C (!b)).equiv u).injective.eq_iff)
  have ex (z : Face d × Face d) : g z ↔ ∃ b, q b z := by
    exact (normalized_active_iff z.1.val z.2.val z.1.property z.2.property
      (fun b => (sideRank P d b).val+2) C).trans (exists_congr (fun b => (raw b z).symm))
  have uniq {z : Face d × Face d} {b c : Bool} (s : q b z) (t : q c z) : b=c := by
    have h := (ex z).mpr ⟨b,s⟩
    exact fixed_opposite_unique z.1.val z.2.val z.1.property z.2.property h.2 hk
      ((raw b z).mp s).1 ((raw c z).mp t).1
  exact (namedFace d).trans ((splitCases g q ex (fun a b => uniq a b)).trans
    (Equiv.sigmaCongrRight (fun b => stationary (E b) (Good k))))
end
open Local
theorem ordinary_marked_recurrence {n k : ℕ} (hk : 0<k) (u : Coloring) (A : ℕ→ℕ)
    (ih : ∀ a : Fin n, ∀ v : Coloring, Nat.card (OrdinaryAt a.val k v) = A a.val) :
    (n-k) * Nat.card (OrdinaryAt n k u) =
      (n+3) * ∑ a : Fin n, A a.val * catalan (n-a.val) := by
  let P := boundaryCoordinates (n+2) u
  let f (a : Fin n) := A a.val * catalan (n-a.val)
  letI : ∀ m v, Finite (Triangulation m v) := polygon_finite
  have fib (d : ↥(internalChords n u)) :
      Nat.card (AtChord n k u d.val) = ∑ b : Bool, f (sideRank P d b) := by
    rw [card_congr (ordinaryCutFibre hk P d),card_sigma]
    apply sum_congr rfl
    intro b _
    change Nat.card (OrdinaryAt (sideRank P d b).val k (sideDec P d b) ×
        Triangulation ((sideRank P d (!b)).val+2) (sideDec P d (!b))) = _
    rw [Nat.card_prod,ih,marked_polygon_count]
    change A _ * catalan ((activeRank (chordPositionEquiv P d) (!b)).val+1) = _
    rw [opposite_rank]
    dsimp only [f,sideRank]; congr 2
    have := (activeRank (chordPositionEquiv P d) b).isLt; omega
  calc
    _ = ∑ d : ↥(internalChords n u), Nat.card (AtChord n k u d.val) := (ordinary_incidence n k u).symm
    _ = ∑ d : ↥(internalChords n u), ∑ b : Bool, f (sideRank P d b) := sum_congr rfl (fun d _ => fib d)
    _ = _ := weighted_cut (ordinaryOrientedCuts P) f
end Polygon.MarkedCounts

namespace Polygon.MarkedCentral
section
open MarkedCounts MarkedChord
def clipped(q : ℕ) (f : ℕ → ℕ) (a : ℕ) := if q≤a then f (a-q) else 0

theorem clipped_sum {n q m : ℕ} (hn : n = q+m) (f : ℕ → ℕ) :
    (∑ a : Fin n, clipped q f a * catalan (n-a)) =
      ∑ i ∈ Finset.range m, f i * catalan (m-i) := by
  subst n
  rw [Fin.sum_univ_eq_sum_range (fun i => clipped q f i * catalan (q+m-i)) _,Finset.sum_range_add]
  have left : ∑ i ∈ Finset.range q, clipped q f i*catalan (q+m-i)=0 := by
    exact Finset.sum_eq_zero (fun i hi => by simp [clipped,not_le.mpr (mem_range.mp hi)])
  rw [left,zero_add]
  apply sum_congr rfl
  intro i hi
  simp [clipped,show q+m-(q+i)=m-i by omega]
theorem histogram {B : ℕ→Type*} (q s base : ℕ) (F : (r : ℕ)→B r→ℕ)
    (below : ∀ r, r<q → ∀ b,F r b=0) (initial : ∀ b,F q b=base)
    (cut : ∀ r, q<r → ∀ b (H : ℕ→ℕ), (∀ i : Fin r, ∀ v,F i v=H i) →
      (r-q)*F r b=(r+s+1)*∑ i : Fin r,H i*catalan (r-i)) (r) (b : B r) :
    F r b=clipped q (fun i=>base*ballot (q+s) i) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases lo : r<q
    · simp [clipped,not_le.mpr lo,below r lo b]
    obtain rfl|hi := eq_or_lt_of_le (Nat.le_of_not_lt lo)
    · simp [clipped,ballot,initial]
    obtain ⟨m,rfl⟩ : ∃ m,r=q+(m+1) := ⟨r-q-1,by omega⟩
    let G i:=base*ballot (q+s) i
    have step:=cut _ hi b (clipped q G) (fun i=>ih i i.isLt)
    rw [clipped_sum rfl] at step
    have factor : (∑ i ∈ Finset.range (m+1), G i*catalan (m+1-i))=
        base * ∑ i ∈ Finset.range (m+1),ballot (q+s) i*catalan (m+1-i) := by simp [G,Nat.mul_assoc,mul_sum]
    rw [factor,show q+(m+1)+s+1=m+(q+s)+2 by omega,Nat.mul_left_comm,←ballot_marked] at step
    simp only [clipped,show q≤q+(m+1) by omega,if_pos,Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left,Nat.mul_left_comm] at step
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+1) step
end

section
open Reading Local Polygon.MarkedCounts
noncomputable def splitAt {I : Type*} (F : I → Type*) (r : I) :
    (∀ t, F t) ≃ F r × ((t : {i : I // i≠r}) → F t.val) := by
  exact Equiv.piSplitAt r F
section
variable {h u} (arc : OppositeArcs h u) (a : Fin h) {l} (lo : 0<l) (hi : l<h)
include arc a lo hi
abbrev DoubleAt (k : ℕ) :=
  let D := doubleMark arc a lo hi
  {p : SignedMarks.InFace D × SignedMarks.InFace D //
    pairCondition k (SignedMarks.wholeOfFace p.1) (SignedMarks.wholeOfFace p.2)}
noncomputable def centralRepresentative : (signedDouble arc a lo hi).Representatives arc :=
  ⟨doubleCode arc (arcChord arc a l) false false,by unfold SignedMarks.Primary; rw [double_turn]⟩
noncomputable def coreCoords :
    CellCoordinates (2*h-1) (region (2*h-1) u (doubleMark arc a lo hi).chord
      (centralRepresentative arc a lo hi).val) (2*(h-l+1)-1) :=
  CellCoordinates.ofVertices (by
    have z := double_sizes arc a lo hi false false
    simp only [if_false,reduceCtorEq] at z
    change _=2*(h-l+1)-1+1
    rw [show 2*(h-l+1)-1+1=2*(h-l+1) by omega]
    exact z)
abbrev Extras :=
  let S := signedDouble arc a lo hi
  let r := centralRepresentative arc a lo hi
  (t : {q : S.Representatives arc // q≠r}) → S.Factor arc t.val
noncomputable def centralCutEquiv (k : ℕ) :
    let C := coreCoords arc a lo hi
    let v := CellCoordinates.normalizeArc (2*(h-l+1)-1) (u ∘ C.label)
    DoubleAt arc a lo hi k ≃ CentralAt (h-l+1) v k × Extras arc a lo hi := by
  let D := doubleMark arc a lo hi
  let S := signedDouble arc a lo hi
  let r := centralRepresentative arc a lo hi
  have hh : 0<h := by omega
  have fix : S.sector arc r.val=r.val := double_turn arc a lo hi false false
  let C := coreCoords arc a lo hi
  let F := S.orbitEquiv hh arc
  let E := S.centralFactorEquiv hh arc r fix C
  let W := F.trans ((splitAt (S.Factor arc) r).trans (E.prodCongr (Equiv.refl (Extras arc a lo hi))))
  have pres (X Y : SignedMarks.InFace D) := centre_active hh arc X Y r fix (by omega : 0<h-l+1) C k
  have stationary (X Y : SignedMarks.InFace D) : (W X).2=(W Y).2 ↔ ∀ t, t≠r → F X t=F Y t :=
    ⟨fun e t ne=>congrFun e ⟨t,ne⟩,fun f=>funext fun t=>f t.val t.property⟩
  exact ((W.prodCongr W).subtypeEquiv (fun p=>(pres p.1 p.2).trans
    (and_congr_right fun _=>(stationary p.1 p.2).symm))).trans (MarkedCounts.pairedExtras (pairCondition k))
end
end

section
open Reading Local
private noncomputable def ignoreSingletons {I : Type*} (F : I → Type*) (r : I)
    (others : ∀ i, i≠r → Unique (F i)) : (∀ i, F i) ≃ F r := by
  letI : ∀ i : {t : I // t≠r}, Unique (F i.val) := fun i => others i.val i.property
  exact (Equiv.piSplitAt r F).trans (Equiv.prodUnique _ _)
private noncomputable def emptyFactor {ι h u} [Finite ι] {D : Marks ι (2*h-1) u}
    (S : SignedMarks D) (arc : OppositeArcs h u) (t : S.Representatives arc)
    (none : (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord t.val)).card=0) :
    Unique (S.Factor arc t) := by
  have no {x} (lim : x≤2*h-1) (inside : region (2*h-1) u D.chord t.val x) : False := by
    have pos := Finset.card_pos.mpr ⟨x,CellCoordinates.mem_vertices.mpr ⟨lim,inside⟩⟩
    omega
  let A : D.Piece t.val :=
    { edges := ∅
      valid := by simp
      compatible := by simp
      maximal := fun _ v _ y _ => (no v.2 y).elim }
  exact { default := ⟨A,by simp [A]⟩, uniq := fun B => Subtype.ext (CellTri.ext
    (Set.eq_empty_iff_forall_notMem.mpr (fun e he => no (B.val.valid e he).1.2 (B.val.valid e he).2.2))) }
section
variable {h u} (arc : OppositeArcs h u) (a : Fin h) {l} (lo : 0<l) (hi : l<h)
include arc a lo hi
theorem cap_equiv : ∃ v, Nonempty (Extras arc a lo hi ≃ Triangulation l v) := by
  let S := signedDouble arc a lo hi
  let name := doubleCode arc (arcChord arc a l)
  let r := centralRepresentative arc a lo hi
  let t : S.Representatives arc := ⟨name true false,S.focus_primary arc⟩
  have hh : 0<h := by omega
  have tr (b c : Bool) : S.sector arc (name b c)=name c b := double_turn arc a lo hi b c
  have mixed : name false true ≠ name true false := fun e => Bool.false_ne_true (congrFun e false)
  have nonfix : S.sector arc t.val≠t.val := by change S.sector arc (name true false)≠_; rw [tr]; exact mixed
  let I := {q : S.Representatives arc // q≠r}
  let cap : I := ⟨t,fun e=> Bool.false_ne_true (congrFun (congrArg Subtype.val e) false).symm⟩
  have empty (w : I) (dif : w≠cap) : w.val.val=name true true := by
    obtain ⟨b,c,e⟩ := doubleCode_surj arc hh (arc_valid arc a lo hi) w.val.val
    change w.val.val = name b c at e
    cases b <;> cases c
    · exact (w.property (Subtype.ext e)).elim
    · have m : S.Primary arc (S.sector arc t.val) := by
        change S.Primary arc (S.sector arc (name true false))
        rw [tr,←e]; exact w.val.property
      exact (nonfix (S.equal_of_primary hh arc t.property m)).elim
    · exact (dif (Subtype.ext (Subtype.ext e))).elim
    · exact e
  let E := ignoreSingletons (fun w : I=>S.Factor arc w.val) cap (fun w dif=>
    emptyFactor S arc w.val (by rw [empty w dif]; exact double_sizes arc a lo hi true true))
  let C := CellCoordinates.ofVertices (double_sizes arc a lo hi true false)
  exact ⟨_,⟨E.trans (S.ordinaryFactorEquiv arc t nonfix C)⟩⟩
theorem cap_count : Nat.card (Extras arc a lo hi)=catalan (l-1) := by
  obtain ⟨v,⟨E⟩⟩ := cap_equiv arc a lo hi
  rw [card_congr E]
  simpa only [Nat.sub_add_cancel lo] using polygon_count (l-1) v
theorem marked_core_count (k : ℕ) :
    let C := coreCoords arc a lo hi
    let v := CellCoordinates.normalizeArc (2*(h-l+1)-1) (u ∘ C.label)
    OppositeArcs (h-l+1) v ∧ Nat.card (DoubleAt arc a lo hi k)=
      Nat.card (CentralAt (h-l+1) v k)*catalan (l-1) := by
  let C := coreCoords arc a lo hi
  let S := signedDouble arc a lo hi
  have fix := double_turn arc a lo hi false false
  refine ⟨C.induced_arcs arc (fun _ => S.fixed_stable (by omega) arc fix),?_⟩
  rw [card_congr (centralCutEquiv arc a lo hi k),Nat.card_prod,cap_count]
end
end

section
open Reading Local
noncomputable def orbitMarkIndex {h u} (arc : OppositeArcs h u) (k : ℕ) :
    ((p : CentralAt h u k) × CommonMarks arc p.val.1 p.val.2) ≃
      ((g : Gap h) × (a : Fin h) × DoubleAt arc a (by have := g.property.1; omega) g.property.2 k) := by
  let encode (g : Name h) (p : CentralAt h u k) (inFace : arcChord arc g.2 g.1.val ∈ p.val.1.val.edges ∧ arcChord arc g.2 g.1.val ∈ p.val.2.val.edges) :
      DoubleAt arc g.2 (by have := g.1.property.1; omega) g.1.property.2 k := by
    let D := doubleMark arc g.2 (by have := g.1.property.1; omega : 0<g.1.val) g.1.property.2
    have inside (T : SignedMarks.Whole (2*h-1) u) (mem : arcChord arc g.2 g.1.val ∈ T.val.edges) :
        ∀ j, D.chord j ∈ T.val.edges := by
      intro j; cases j
      · exact mem
      · exact T.property _ _ mem
    let X : SignedMarks.InFace D := ⟨⟨p.val.1.val,inside _ inFace.1⟩,p.val.1.property⟩
    let Y : SignedMarks.InFace D := ⟨⟨p.val.2.val,inside _ inFace.2⟩,p.val.2.property⟩
    exact ⟨(X,Y),p.property⟩
  exact {
    toFun := fun z => ⟨z.2.val.1,z.2.val.2,encode z.2.val z.1 z.2.property⟩
    invFun := fun z =>
      let d := z.2.2
      let p : CentralAt h u k := ⟨(SignedMarks.wholeOfFace d.val.1,SignedMarks.wholeOfFace d.val.2),d.property⟩
      ⟨p,⟨(z.1,z.2.1),d.val.1.val.property false,d.val.2.val.property false⟩⟩
    left_inv := by rintro ⟨p,⟨⟨g,a⟩,h⟩⟩; rfl
    right_inv := by rintro ⟨g,a,d⟩; rfl }
end

open Reading Local Polygon.MarkedCounts MarkedChord
theorem central_marked {h u k} (hh : 2≤h) (hk : 0<k) (arc : OppositeArcs h u)
    (H : ℕ→ℕ)
    (ih : ∀ i : Fin (h-2), ∀ v, OppositeArcs (i.val+2) v → Nat.card (CentralAt (i.val+2) v k)=H i.val) :
    (h-1-k)*Nat.card (CentralAt h u k)=
      h * ∑ i : Fin (h-2), H i.val*catalan (h-2-i.val) := by
  letI : ∀ M v, Finite (Triangulation M v) := polygon_finite
  let summand (i : Fin (h-2)) := H i.val*catalan (h-2-i.val)
  have each (g : Gap h) (a : Fin h) :
      Nat.card (DoubleAt arc a (by have := g.property.1; omega : 0<g.val) g.property.2 k) =
        summand (reverseGap h g) := by
    have lo := g.property.1; have hi := g.property.2
    have gp : 0<g.val := by omega
    let C := coreCoords arc a gp hi
    let v := CellCoordinates.normalizeArc (2*(h-g.val+1)-1) (u ∘ C.label)
    have succ : (reverseGap h g).val+2=h-g.val+1 := by dsimp [reverseGap]; omega
    obtain ⟨ar,count⟩ := marked_core_count arc a gp hi k
    have child := ih (reverseGap h g) v
    rw [succ] at child
    rw [count,child ar]
    dsimp [summand,reverseGap]
    rw [show h-2-(h-g.val-1)=g.val-1 by omega]
  calc
    _ = Nat.card ((p : CentralAt h u k) × CommonMarks arc p.val.1 p.val.2) := (marked_central_card hh arc hk).symm
    _ = _ := card_congr (orbitMarkIndex arc k)
    _ = ∑ g : Gap h, ∑ a : Fin h, summand (reverseGap h g) := by simp_rw [card_sigma,each]
    _ = _ := weighted_cut ((reverseGap h).prodCongr (Equiv.refl (Fin h))) summand
private theorem central_above {r k} (hr : 0 < r) (small : r<k) (u : Coloring) :
    Nat.card (CentralAt (r+1) u k)=0 := by
  letI : IsEmpty (CentralAt (r+1) u k) := ⟨fun p => by
    have b := loss_le_rank (by omega : 2≤2*(r+1)-1) p.val.1.val p.val.2.val
    have e := p.property.2.2
    omega⟩
  simp only [Nat.card_of_isEmpty]
theorem direct_count {n : ℕ} (hn : 0<n) (ω : Word n) :
    geometricCount ω = (2*n).choose n*(2*n+1)/2 + n*(2*n-2).choose n +
      (n-1)*(2*n-2).choose (n+1) := by
  obtain ⟨r,rfl⟩ : ∃ r,n=r+1 := ⟨n-1,by omega⟩
  rw [geometric_layers hn ω]
  apply total_of_layers (r+1) (by omega) (fun k=>Nat.card (CommonDiameterAt (r+2) (upper ω) k)+
    Nat.card (CentralAt (r+2) (upper ω) k))
  rintro (_|k) hk le
  · omega
  · let G i:=ordinaryBase (k+1)*ballot (k+1+2) i
    have ordinary (v : Coloring) : Nat.card (OrdinaryAt r (k+1) v)=clipped (k+1) G r :=
      histogram (B:=fun _=>Coloring) (k+1) 2 (ordinaryBase (k+1)) (fun n x=>Nat.card (OrdinaryAt n (k+1) x))
        (fun i hi x=>ordinary_above hi x) (fun _=>ordinary_initial (by omega))
        (fun n _ x A ih=>ordinary_marked_recurrence (by omega) x A ih) r v
    have shared:=common_diameter_card (n:=r) (reading_arcs ω) (k+1) _ ordinary
    let B i := {v : Coloring // OppositeArcs (i+2) v}
    let F (i : ℕ) (v : B i) := Nat.card (CentralAt (i+2) v.val (k+1))
    have step i (h : k < i) (v:B i) (A:ℕ→ℕ) (lower : ∀ j:Fin i,∀ b,F j b=A j) :
        (i-k)*F i v=(i+1+1)*∑ j : Fin i,A j*catalan (i-j) := by
      have a:=central_marked (h:=i+2) (k:=k+1) (by omega) (by omega) v.property A
      rw [show i+2-2=i by omega,show i+2-1-(k+1)=i-k by omega] at a
      exact a (fun j w ww=>lower j ⟨w,ww⟩)
    have H:=histogram k 1 (centralBase (k+1)) F (fun i hi v=>central_above (r:=i+1) (by omega) (by omega) v.val)
      (fun v=>central_initial (by omega) v.property) step r ⟨upper ω,reading_arcs ω⟩
    change Nat.card (CentralAt (r+2) (upper ω) (k+1))=_ at H
    simp only [shared,H,clipped,if_pos (by omega:k≤r),G]
    by_cases fit : k+1≤r <;> simp [fit,show (k+1<r+1) ↔ k+1≤r by omega,
      show r+1-1=r by omega,show r+1-(k+1)=r-k by omega] <;> ring
end Polygon.MarkedCentral

end A344228

theorem OMA.solution : type_of% @OMA.S_oeis_a344228.main := by
  intro n hn ω nd hl
  exact (A344228.Reading.registered_geometric_ncard n ω nd hl).trans
    (A344228.Polygon.MarkedCentral.direct_count hn ω)
