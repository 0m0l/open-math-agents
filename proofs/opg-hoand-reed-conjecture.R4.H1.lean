import OMAReductions.R_opg_hoand_reed_conjecture_R4
import Mathlib

/-!
# The two-cycle case of the Hoàng–Reed conjecture

A vertex set is viable if it is nonempty and every vertex has an outgoing
neighbor in the set. Each viable set contains a directed cycle. The proof
contracts an arc whose endpoints have no common predecessor. If no such arc
enters a chosen vertex, its in-neighborhood already supplies a viable set.
After contraction, two lifted cycles may use the same arc. A forward walk
from its tail avoiding its head repairs the overlap. The contraction follows
Thomassen’s argument for two cycles, using the weaker required bound of at
most one common vertex.

Credit: @drobison00
Original R1.H1 proof: https://github.com/lefttosolve2/open-math-agents/pull/162020
Adapted for @zxcipo753’s R4.H1 (#286055). The same cycle witnesses work
with the extra lower bound on the order of the digraph.
-/

namespace OMA.HoangReedTwo
open OMA.S_opg_hoand_reed_conjecture Function Set
variable {V : Type} {G : Digraph V}

private def Viable (G : Digraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, ∃ w ∈ S, G.Adj v w

private def Pair (G : Digraph V) : Prop :=
  ∃ A B : Set V, Viable G A ∧ Viable G B ∧ (A ∩ B).Subsingleton

private theorem orbit {W : Type} [Finite W] [Nonempty W] (f : W → W) (hf : ∀ v, f v ≠ v) :
    ∃ (n : ℕ) (c : Fin n → W), 2 ≤ n ∧ Injective c ∧
      ∀ i, c (finRotate n i) = f (c i) := by
  classical
  let a := Classical.arbitrary W
  obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp
    (not_injective_infinite_finite (fun n : ℕ => f^[n] a))
  have per {i j : ℕ} (hlt : i < j) (h : f^[i] a = f^[j] a) :
      f^[i] a ∈ periodicPts f := by
    apply mk_mem_periodicPts (n := j-i) (by omega)
    unfold IsPeriodicPt IsFixedPt
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← h]
  have ex : ∃ b, b ∈ periodicPts f := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact ⟨_, per hij heq⟩
    · exact ⟨_, per hij heq.symm⟩
  obtain ⟨b,hb⟩ := ex
  let n := minimalPeriod f b
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hb
  have hn2 : 2 ≤ n := by
    by_contra! small
    have one : minimalPeriod f b = 1 := by change n = 1; omega
    have h := iterate_minimalPeriod (f := f) (x := b)
    rw [one, iterate_one] at h
    exact hf b h
  refine ⟨n, fun i => f^[i.val] b, hn2, fun i j h => Fin.ext
    (iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt |>.mp h), ?_⟩
  intro i
  have hi : (finRotate n i).val = (i.val+1)%n := by
    rw [finRotate_apply, Fin.val_add]
    simp [Nat.mod_eq_of_lt (by omega : 1<n)]
  dsimp only
  rw [hi, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem viable_cycle [Finite V] (loop : ∀ v, ¬G.Adj v v) {S : Set V} (hs : Viable G S) :
    ∃ (n : ℕ) (c : Fin n → V), IsDirectedCycle G c ∧ range c ⊆ S := by
  classical
  let _ : Nonempty S := hs.1.to_subtype
  have step (u : S) : ∃ v : S, G.Adj u.val v.val := by
    obtain ⟨w,hw,he⟩ := hs.2 u u.property
    exact ⟨⟨w,hw⟩,he⟩
  choose f hf using step
  have fn (u : S) : f u ≠ u := by
    intro h
    have e := hf u
    rw [h] at e
    exact loop u e
  obtain ⟨n,c,hn,hc,hsucc⟩ := orbit f fn
  refine ⟨n, fun i => (c i).val, ⟨hn, Subtype.val_injective.comp hc, fun i => ?_⟩, ?_⟩
  · dsimp only
    rw [hsucc]; exact hf _
  · rintro _ ⟨i,rfl⟩; exact (c i).property

private theorem cycle_viable {n : ℕ} {c : Fin n → V} (hc : IsDirectedCycle G c) :
    Viable G (range c) := by
  refine ⟨⟨_,⟨⟨0,by have := hc.1; omega⟩,rfl⟩⟩, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨finRotate n i,rfl⟩,hc.2.2 i⟩

private theorem two_neighbors [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, 2 ≤ outdegree G v)
    (v : V) : ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  have h := (Finset.one_lt_card).mp (deg v)
  obtain ⟨a,ha,b,hb,hab⟩ := h
  exact ⟨a,b,hab,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩

private theorem avoid [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, 2 ≤ outdegree G v)
    (x v : V) : ∃ w, w ≠ x ∧ G.Adj v w := by
  obtain ⟨a,b,hab,ha,hb⟩ := two_neighbors deg v
  by_cases e : a=x
  · exact ⟨b,e ▸ hab.symm,hb⟩
  · exact ⟨a,e,ha⟩

private theorem of_digon [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, 2 ≤ outdegree G v)
    {x y : V} (ne : x ≠ y) (hxy : G.Adj x y) (hyx : G.Adj y x) : Pair G := by
  classical
  refine ⟨{x,y}, {v | v ≠ x}, ⟨⟨x,by simp⟩,?_⟩, ⟨⟨y,ne.symm⟩,?_⟩, ?_⟩
  · intro v hv
    rcases (show v=x ∨ v=y by simpa using hv) with rfl | rfl
    · exact ⟨y,by simp,hxy⟩
    · exact ⟨x,by simp,hyx⟩
  · exact fun v _ => avoid deg x v
  · intro a ha b hb
    have ha' : a=y := (show a=x ∨ a=y by simpa using ha.1).resolve_left ha.2
    have hb' : b=y := (show b=x ∨ b=y by simpa using hb.1).resolve_left hb.2
    exact ha'.trans hb'.symm
private theorem of_common [Finite V] [Nonempty V] (loop : ∀ v, ¬G.Adj v v)
    (succ : ∀ v, ∃ w, G.Adj v w) {A : Set V} (ha : Viable G A)
    (x : V) (hx : ∀ v ∈ A, G.Adj v x) : Pair G := by
  classical
  choose g hg using succ
  let f (v : V) := if v ∈ A then x else g v
  have edge (v : V) : G.Adj v (f v) := by
    dsimp [f]; split
    · exact hx _ ‹_›
    · exact hg _
  obtain ⟨n,c,hn,hc,next⟩ := orbit f fun v h => loop v (by simpa only [h] using edge v)
  have cyc : IsDirectedCycle G c := ⟨hn,hc,fun i => by rw [next]; exact edge _⟩
  refine ⟨A,range c,ha,cycle_viable cyc,?_⟩
  rintro a ⟨aa,i,rfl⟩ b ⟨bb,j,rfl⟩
  have e : c (finRotate n i) = c (finRotate n j) := by rw [next,next]; simp [f,aa,bb]
  exact congrArg c ((finRotate n).injective (hc e))

private theorem find_arc [Finite V] (loop : ∀ v, ¬G.Adj v v) (x : V)
    (ex : ∃ y, G.Adj y x) :
    (∃ y, G.Adj y x ∧ ∀ z, G.Adj z y → ¬ G.Adj z x) ∨
    ∃ A : Set V, Viable G A ∧ ∀ v ∈ A, G.Adj v x := by
  classical
  by_cases good : ∃ y, G.Adj y x ∧ ∀ z, G.Adj z y → ¬G.Adj z x
  · exact Or.inl good
  right
  let W := {v : V // G.Adj v x}
  let _ : Nonempty W := ⟨⟨ex.choose,ex.choose_spec⟩⟩
  have pred (u : W) : ∃ w : W, G.Adj w.val u.val := by
    by_contra! no
    exact good ⟨u,u.property,fun z hz hy => no ⟨z,hy⟩ hz⟩
  choose f hf using pred
  obtain ⟨n,c,hn,hc,next⟩ := orbit f fun u h => loop u (by simpa only [h] using hf u)
  let a (i : Fin n) : V := (c i).val
  refine ⟨range a,⟨⟨_,⟨⟨0,by omega⟩,rfl⟩⟩,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (finRotate n).surjective i
    refine ⟨_,⟨j,rfl⟩,?_⟩
    dsimp only [a]
    rw [next]
    exact hf _
  · rintro _ ⟨i,rfl⟩; exact (c i).property

private def contract (G : Digraph V) (x y : V) : Digraph {v : V // v ≠ y} :=
  ⟨fun u v => G.Adj u.val v.val ∨ (v.val=x ∧ G.Adj u.val y)⟩

private theorem contract_degree [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, 2 ≤ outdegree G v)
    {x y : V} (ne : x ≠ y) (no : ∀ z, G.Adj z y → ¬G.Adj z x)
    [DecidablePred (fun v => v ≠ y)] [DecidableRel (contract G x y).Adj] :
    ∀ v, 2 ≤ outdegree (contract G x y) v := by
  classical
  intro v
  let move (w : V) : {u : V // u ≠ y} := if h : w=y then ⟨x,ne⟩ else ⟨w,h⟩
  have edge (w : V) (hw : G.Adj v w) : (contract G x y).Adj v (move w) := by
    by_cases eq : w=y
    · subst w; exact Or.inr ⟨by simp [move],hw⟩
    · exact Or.inl (by simpa [move,eq] using hw)
  obtain ⟨a,b,ab,ha,hb⟩ := two_neighbors deg v.val
  apply Finset.one_lt_card.mpr
  refine ⟨move a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge _ ha⟩,
    move b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge _ hb⟩,?_⟩
  intro eq
  have val := congrArg Subtype.val eq
  by_cases ay : a=y <;> by_cases by' : b=y
  · exact ab (ay.trans by'.symm)
  · simp [move,ay,by'] at val
    exact no v (ay ▸ ha) (val ▸ hb)
  · simp [move,ay,by'] at val
    exact no v (by' ▸ hb) (val ▸ ha)
  · exact ab (by simpa [move,ay,by'] using val)

private theorem hoang_first_hit {V : Type} (R : V → V → Prop) (A B : Set V) (x y : V)
    (hyA : y ∈ A) (hyB : y ∈ B) (hxA : x ∉ A) (hxB : x ∉ B)
    (overlap : ∀ v, v ∈ A → v ∈ B → v = y)
    (sa : ∀ v ∈ A, v ≠ y → ∃ w ∈ A, R v w)
    (sb : ∀ v ∈ B, v ≠ y → ∃ w ∈ B, R v w)
    (avoid : ∀ v, ∃ w, w ≠ x ∧ R v w) :
    ∃ U : Set V, U.Nonempty ∧ (∀ v ∈ U, ∃ w ∈ U, R v w) ∧ x ∉ U ∧
      ((∀ v ∈ U, v ∈ A → v = y) ∨ (∀ v ∈ U, v ∈ B → v = y)) := by
  classical
  choose f hf using avoid
  let walk : ℕ → V := fun n => f^[n] y
  have start : walk 0 = y := rfl
  have step (n : ℕ) : walk (n + 1) = f (walk n) := Function.iterate_succ_apply' _ _ _
  have edge (n : ℕ) : R (walk n) (walk (n + 1)) := by
    rw [step]
    exact (hf _).2
  have avoids (n : ℕ) : walk n ≠ x := by
    cases n with
    | zero => exact fun e => hxA (e ▸ hyA)
    | succ n => rw [step]; exact (hf _).1
  let hit (n : ℕ) := walk n ≠ y ∧ (walk n ∈ A ∨ walk n ∈ B)
  by_cases found : ∃ n, hit n
  · let n := Nat.find found
    obtain ⟨different, side⟩ := Nat.find_spec found
    have positive : 0 < n := by
      by_contra! hn
      have : n = 0 := by omega
      exact different (show walk n = y by rw [this, start])
    have earlier (i : ℕ) (hi : i < n) : ¬ hit i := Nat.find_min found hi
    have make (S T : Set V) (startS : y ∈ S) (endS : walk n ∈ S) (avoidS : x ∉ S)
        (stay : ∀ v ∈ S, v ≠ y → ∃ w ∈ S, R v w)
        (common : ∀ v ∈ S, v ∈ T → v = y)
        (prior : ∀ i < n, walk i ∈ T → walk i = y) :
        ∃ U : Set V, U.Nonempty ∧ (∀ v ∈ U, ∃ w ∈ U, R v w) ∧ x ∉ U ∧
          ∀ v ∈ U, v ∈ T → v = y := by
      let U : Set V := {v | v ∈ S ∨ ∃ i < n, walk i = v}
      have next_mem (i : ℕ) (hi : i < n) : walk (i + 1) ∈ U := by
        by_cases h : i + 1 < n
        · exact Or.inr ⟨_, h, rfl⟩
        · exact Or.inl (by rwa [show i + 1 = n by omega])
      refine ⟨U, ⟨y, Or.inl startS⟩, ?_, ?_, ?_⟩
      · intro v hv
        rcases hv with inS | ⟨i, hi, rfl⟩
        · by_cases isY : v = y
          · subst v
            exact ⟨_, next_mem 0 positive, edge 0⟩
          · obtain ⟨w, hw, he⟩ := stay v inS isY
            exact ⟨w, Or.inl hw, he⟩
        · exact ⟨_, next_mem i hi, edge i⟩
      · rintro (inS | ⟨i, _, e⟩)
        · exact avoidS inS
        · exact avoids i e
      · rintro v (inS | ⟨i, hi, rfl⟩) inT
        · exact common v inS inT
        · exact prior i hi inT
    rcases side with ha | hb
    · obtain ⟨U, hU, hs, hx, hB⟩ := make A B hyA ha hxA sa overlap (by
        intro i hi h
        by_contra ne
        exact earlier i hi ⟨ne, Or.inr h⟩)
      exact ⟨U, hU, hs, hx, Or.inr hB⟩
    · obtain ⟨U, hU, hs, hx, hA⟩ := make B A hyB hb hxB sb
        (fun v hv hw => overlap v hw hv) (by
          intro i hi h
          by_contra ne
          exact earlier i hi ⟨ne, Or.inl h⟩)
      exact ⟨U, hU, hs, hx, Or.inl hA⟩
  · refine ⟨Set.range walk, ⟨_, 0, rfl⟩, ?_, ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i + 1, rfl⟩, edge i⟩
    · rintro ⟨i, e⟩
      exact avoids i e
    · rintro _ ⟨i, rfl⟩ hA
      by_contra ne
      exact found ⟨i, ne, Or.inl hA⟩
private theorem patch_cycle {x y : V} {n : ℕ} {c : Fin n → {v : V // v ≠ y}}
    (hc : IsDirectedCycle (contract G x y) c) :
    let d := fun i => (c i).val
    let S := range d
    Viable G S ∨ (x ∈ S ∧ ∀ v ∈ S, ∃ w ∈ insert y (S \ {x}), G.Adj v w) := by
  classical
  intro d S
  by_cases all : ∀ i, G.Adj (d i) (d (finRotate n i))
  · left
    exact cycle_viable ⟨hc.1,Subtype.val_injective.comp hc.2.1,all⟩
  right
  push Not at all
  obtain ⟨i,hi⟩ := all
  have e0 : d (finRotate n i) = x ∧ G.Adj (d i) y := (hc.2.2 i).resolve_left hi
  refine ⟨⟨finRotate n i,e0.1⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases ends : d (finRotate n j) = x
  · have eq : i=j := (finRotate n).injective (hc.2.1 (Subtype.ext (e0.1.trans ends.symm)))
    subst j
    exact ⟨y,Set.mem_insert y _,e0.2⟩
  · refine ⟨d (finRotate n j),Set.mem_insert_of_mem _ ⟨⟨_,rfl⟩,ends⟩,?_⟩
    exact (hc.2.2 j).resolve_right fun e => ends e.1

private def Cut (x y : V) (S : Set V) := insert y (S \ {x})
private def Patches (G : Digraph V) (x y : V) (S : Set V) : Prop :=
  x ∈ S ∧ ∀ v ∈ S, ∃ w ∈ Cut x y S, G.Adj v w

private theorem cut_subset (x y : V) (S : Set V) : Cut x y S ⊆ insert y S := by
  intro w hw
  rcases Set.mem_insert_iff.mp hw with e | m
  · exact Set.mem_insert_iff.mpr (Or.inl e)
  · exact Set.mem_insert_of_mem _ m.1

private theorem lift_patch {x y : V} {S : Set V} (hyx : G.Adj y x)
    (p : Patches G x y S) : Viable G (insert y S) := by
  refine ⟨⟨y,Set.mem_insert _ _⟩,?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact ⟨x,Set.mem_insert_of_mem _ p.1,hyx⟩
  · obtain ⟨w,hw,e⟩ := p.2 v hv
    exact ⟨w,cut_subset x y S hw,e⟩

private theorem lift_both {x y : V} (ne : x ≠ y) (hyx : G.Adj y x)
    (avoids : ∀ v, ∃ w, w ≠ x ∧ G.Adj v w) {S T : Set V}
    (s : Patches G x y S) (t : Patches G x y T) (dis : (S ∩ T).Subsingleton) : Pair G := by
  let A := Cut x y S
  let B := Cut x y T
  have notx (U : Set V) : x ∉ Cut x y U := by simp [Cut,ne]
  have apart (v : V) (a : v ∈ A) (b : v ∈ B) : v=y := by
    by_contra h
    have aa := (Set.mem_insert_iff.mp a).resolve_left h
    have bb := (Set.mem_insert_iff.mp b).resolve_left h
    exact aa.2 (dis ⟨aa.1,bb.1⟩ ⟨s.1,t.1⟩)
  have stays (U : Set V) (p : Patches G x y U) (v : V) (m : v ∈ Cut x y U) (h : v ≠ y) :=
    p.2 v (((Set.mem_insert_iff.mp m).resolve_left h).1)
  obtain ⟨U,hu,step,nx,side⟩ := hoang_first_hit G.Adj A B x y (Set.mem_insert _ _)
    (Set.mem_insert _ _) (notx S) (notx T) apart (stays S s) (stays T t) avoids
  have pair_of (D : Set V) (dp : Patches G x y D)
      (sep : ∀ v ∈ U, v ∈ Cut x y D → v=y) : Pair G := by
    refine ⟨U,insert y D,⟨hu,step⟩,lift_patch hyx dp,?_⟩
    have eqy (v : V) (m : v ∈ U ∩ insert y D) : v=y := by
      rcases Set.mem_insert_iff.mp m.2 with h | hd
      · exact h
      · exact sep v m.1 (Set.mem_insert_of_mem _ ⟨hd,fun eq => nx (eq ▸ m.1)⟩)
    exact fun a ma b mb => (eqy a ma).trans (eqy b mb).symm
  exact side.elim (pair_of S s) (pair_of T t)

private theorem lift_pair [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, 2 ≤ outdegree G v)
    {x y : V} (ne : x ≠ y) (hyx : G.Adj y x)
    (loop : ∀ v, ¬(contract G x y).Adj v v) (pair : Pair (contract G x y)) : Pair G := by
  classical
  obtain ⟨S,T,sv,tv,dis⟩ := pair
  obtain ⟨n,c,hc,subc⟩ := viable_cycle loop sv
  obtain ⟨m,d,hd,subd⟩ := viable_cycle loop tv
  let A := range fun i => (c i).val
  let B := range fun j => (d j).val
  have ay : y ∉ A := by rintro ⟨i,hi⟩; exact (c i).property hi
  have by' : y ∉ B := by rintro ⟨i,hi⟩; exact (d i).property hi
  have ab : (A ∩ B).Subsingleton := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := ha.1
    obtain ⟨j,hj⟩ := ha.2
    obtain ⟨k,rfl⟩ := hb.1
    obtain ⟨l,hl⟩ := hb.2
    have hci : c i ∈ S ∩ T := ⟨subc ⟨i,rfl⟩, subd ⟨j,Subtype.ext hj⟩⟩
    have hck : c k ∈ S ∩ T := ⟨subc ⟨k,rfl⟩, subd ⟨l,Subtype.ext hl⟩⟩
    exact congrArg Subtype.val (dis hci hck)
  have skip {D E : Set V} (avoidY : y ∉ D) (sub : (D ∩ E).Subsingleton) :
      (D ∩ insert y E).Subsingleton := by
    apply sub.anti
    intro v hv
    exact ⟨hv.1,(Set.mem_insert_iff.mp hv.2).resolve_left fun eq => avoidY (eq ▸ hv.1)⟩
  rcases patch_cycle hc with ga | ba <;> rcases patch_cycle hd with gb | bb
  · exact ⟨A,B,ga,gb,ab⟩
  · exact ⟨A,insert y B,ga,lift_patch hyx bb,skip ay ab⟩
  · exact ⟨B,insert y A,gb,lift_patch hyx ba,skip by' (Set.inter_comm A B ▸ ab)⟩
  · exact lift_both ne hyx (fun v => avoid deg x v) ba bb ab
private theorem pair_by_order (N : ℕ) : ∀ (W : Type) [Fintype W] [Nonempty W]
    (D : Digraph W) [DecidableRel D.Adj], Fintype.card W = N →
    (∀ v, ¬D.Adj v v) → (∀ v, 2 ≤ outdegree D v) → Pair D := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro W _ _ D _ size loop deg
    by_cases digon : ∃ x y, D.Adj x y ∧ D.Adj y x
    · obtain ⟨x,y,xy,yx⟩ := digon
      exact of_digon deg (x:=x) (y:=y) (fun eq => loop y (by simpa only [eq] using xy)) xy yx
    have succ (v : W) : ∃ w, D.Adj v w := by
      obtain ⟨a,_,_,ha,_⟩ := two_neighbors deg v
      exact ⟨a,ha⟩
    let v : W := Classical.arbitrary W
    obtain ⟨x,vx⟩ := succ v
    rcases find_arc loop x ⟨v,vx⟩ with ⟨y,yx,no⟩ | ⟨A,ha,all⟩
    · have ne : x ≠ y := fun eq => loop y (eq ▸ yx)
      let W' := {z : W // z ≠ y}
      let _ : Nonempty W' := ⟨⟨x,ne⟩⟩
      let E := contract D x y
      have el (u : W') : ¬ E.Adj u u := by
        rintro (hh | ⟨ux,uy⟩)
        · exact loop _ hh
        · exact digon ⟨x,y,ux ▸ uy,yx⟩
      have smaller : Fintype.card W' < N := by
        rw [← size]
        exact Fintype.card_subtype_lt (x:=y) (not_not.mpr rfl)
      have hp := ih (Fintype.card W') smaller W' E rfl el (contract_degree deg ne no)
      exact lift_pair deg ne yx el hp
    · exact of_common loop succ ha x all
private theorem pair_out [Finite V] (loop : ∀ v, ¬G.Adj v v) (pair : Pair G) :
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  classical
  obtain ⟨A, B, hA, hB, common⟩ := pair
  obtain ⟨m, a, ha, aA⟩ := viable_cycle loop hA
  obtain ⟨n, b, hb, bB⟩ := viable_cycle loop hB
  let len : Fin 2 → ℕ := ![m, n]
  let C : (j : Fin 2) → Fin (len j) → V :=
    Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))
  refine ⟨len, C, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ha
    · exact hb
  · intro j
    apply (Set.ncard_le_one_iff (Set.toFinite _)).2
    intro u v hu hv
    have inside {w : V} (hw : w ∈ Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)) :
        w ∈ A ∩ B := by
      obtain ⟨i, hij⟩ := Set.mem_iUnion.mp hw.2
      obtain ⟨ij, hi⟩ := Set.mem_iUnion.mp hij
      have i0 : i = 0 := by apply Fin.ext; omega
      have j1 : j = 1 := by apply Fin.ext; omega
      subst i
      subst j
      exact ⟨aA hi, bB hw.1⟩
    exact common (inside hu) (inside hv)

end OMA.HoangReedTwo

open OMA.HoangReedTwo in
theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R4.H1 := by
  intro V _ _ G _ _card loop deg
  exact pair_out loop (pair_by_order (Fintype.card V) V G rfl loop deg)
