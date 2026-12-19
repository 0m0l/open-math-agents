import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

/-!
This reduces Seymour's conjecture to the finite rooted minor theorem and to graphs
where every finite deletion leaves only finitely many finite components.

The component shift follows A. Georgakopoulos, On better-quasi-ordering under graph
minors, Corollary 4.7 (https://arxiv.org/abs/2510.19285). The separator lemma uses a
direct ray construction. The extension from a single connected component is taken
from reduction R2 by @rautej1.
-/

/-! A finite deletion in an infinite rayless graph leaves infinitely many finite components. -/

namespace SeymourFinitePieces
open SimpleGraph

variable {V : Type*}

/-- Retain just the edges with both endpoints outside the deleted vertices. Deleted vertices
remain as isolated vertices, so component supports are sets in the original type. -/
private def outside (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨by rintro u v ⟨h,hu,hv⟩; exact ⟨h.symm,hv,hu⟩⟩
  loopless := ⟨by intro u h; exact G.irrefl h.1⟩

private def finitePieces (G : SimpleGraph V) (S : Finset V) :
    Set (outside G S).ConnectedComponent :=
  {C | C.supp.Finite ∧ ∀ v ∈ C.supp, v ∉ S}

private theorem closedWalk {G : SimpleGraph V} {A : Set V}
    (closed : ∀ {x y}, x ∈ A → G.Adj x y → y ∈ A)
    {x y : V} (p : G.Walk x y) : x ∈ A → y ∈ A := by
  induction p with
  | nil => exact id
  | cons h p ih => exact fun hx => ih (closed hx h)

private theorem component_avoids (G : SimpleGraph V) (S : Finset V)
    {v w : V} (hv : v ∉ S) (hw : w ∈ ((outside G S).connectedComponentMk v).supp) :
    w ∉ S := by
  obtain ⟨p⟩ := (((outside G S).connectedComponentMk v).reachable_of_mem_supp
      ConnectedComponent.connectedComponentMk_mem hw)
  exact closedWalk (G := outside G S) (A := {v | v ∉ S}) (fun _ h => h.2.2) p hv

private theorem outside_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    outside G T ≤ outside G S :=
  fun _ _ e => ⟨e.1, fun hx => e.2.1 (h hx), fun hy => e.2.2 (h hy)⟩

private theorem largeComponent {G : SimpleGraph V} {S : Finset V}
    (hS : (finitePieces G S).Finite) {X : Set V} (hX : X.Infinite) :
    ∃ v ∈ X, v ∉ S ∧ ((outside G S).connectedComponentMk v).supp.Infinite := by
  let Y : Set V := ↑S ∪ ⋃ C ∈ finitePieces G S, C.supp
  have hY : Y.Finite := S.finite_toSet.union (hS.biUnion fun _ h => h.1)
  have noSubset : ¬ X ⊆ Y := fun hs => hX (hY.subset hs)
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp noSubset
  have hNotS : v ∉ S := fun h => hn (Or.inl h)
  refine ⟨v,hv,hNotS,?_⟩
  intro hf
  apply hn
  right
  rw [Set.mem_iUnion]
  refine ⟨(outside G S).connectedComponentMk v,?_⟩
  rw [Set.mem_iUnion]
  exact ⟨⟨hf,fun _ hw => component_avoids G S hNotS hw⟩, ConnectedComponent.connectedComponentMk_mem⟩

private structure State (G : SimpleGraph V) where
  removed : Finset V
  current : V
  outside_removed : current ∉ removed
  large : ((outside G removed).connectedComponentMk current).supp.Infinite

private theorem nextVertex (G : SimpleGraph V) [DecidableEq V] (s : State G)
    (hs : (finitePieces G (insert s.current s.removed)).Finite) :
    ∃ w : V, G.Adj s.current w ∧ w ∉ insert s.current s.removed ∧
      ((outside G (insert s.current s.removed)).connectedComponentMk w).supp.Infinite := by
  let T := insert s.current s.removed
  obtain ⟨v,hv,hvT,hlarge⟩ := largeComponent hs s.large
  let D := (outside G T).connectedComponentMk v
  suffices h : ∃ w ∈ D.supp, G.Adj s.current w by
    obtain ⟨w,hw,hadj⟩ := h
    have he : (outside G T).connectedComponentMk w = D := hw
    exact ⟨w,hadj,component_avoids G T hvT hw,he.symm ▸ hlarge⟩
  by_contra! noAdj
  have closed {x y : V} (hx : x ∈ D.supp) (hxy : (outside G s.removed).Adj x y) :
      y ∈ D.supp := by
    have xT := component_avoids G T hvT hx
    have hy : y ≠ s.current := by
      rintro rfl
      exact noAdj x hx hxy.1.symm
    have yT : y ∉ T := by simpa [T,Finset.mem_insert,hy] using hxy.2.2
    exact D.mem_supp_of_adj_mem_supp hx ⟨hxy.1,xT,yT⟩
  obtain ⟨p⟩ := ((outside G s.removed).connectedComponentMk s.current).reachable_of_mem_supp
    hv ConnectedComponent.connectedComponentMk_mem
  exact (component_avoids G T hvT (closedWalk closed p ConnectedComponent.connectedComponentMk_mem)) (by simp [T])

private noncomputable def initial (G : SimpleGraph V) [Infinite V]
    (h : (finitePieces G (∅ : Finset V)).Finite) : State G := by
  classical
  let ex := largeComponent h (Set.infinite_univ : (Set.univ : Set V).Infinite)
  exact ⟨∅,ex.choose,ex.choose_spec.2.1,ex.choose_spec.2.2⟩

private noncomputable def step (G : SimpleGraph V) [DecidableEq V]
    (h : ∀ S, (finitePieces G S).Finite) (s : State G) : State G :=
  let ex := nextVertex G s (h (insert s.current s.removed))
  ⟨insert s.current s.removed,ex.choose,ex.choose_spec.2.1,ex.choose_spec.2.2⟩

private theorem ray_of_finitely_many_pieces (G : SimpleGraph V) [Infinite V]
    (h : ∀ S, (finitePieces G S).Finite) : ∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1)) := by
  classical
  let s : ℕ → State G := Nat.rec (initial G (h ∅)) (fun _ s => step G h s)
  have removed (n : ℕ) : (s (n+1)).removed = insert (s n).current (s n).removed := rfl
  have adj (n : ℕ) : G.Adj (s n).current (s (n+1)).current :=
    (nextVertex G (s n) (h (insert (s n).current (s n).removed))).choose_spec.1
  have mono : Monotone (fun n => (s n).removed) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [removed]
    exact Finset.subset_insert _ _
  have ne (i j : ℕ) (hij : i < j) : (s i).current ≠ (s j).current := by
    have earlier : (s i).current ∈ (s j).removed := by
      apply mono (show i+1 ≤ j by omega)
      change (s i).current ∈ (s (i+1)).removed
      rw [removed]
      exact Finset.mem_insert_self _ _
    intro eq
    exact (s j).outside_removed (eq ▸ earlier)
  refine ⟨⟨fun n => (s n).current,?_⟩,adj⟩
  intro i j he
  rcases lt_trichotomy i j with hi | eq | hj
  · exact (ne i j hi he).elim
  · exact eq
  · exact (ne j i hj he.symm).elim

/-- The separator lemma needs neither countability nor a connectedness hypothesis. -/
theorem infinitely_many_finite_pieces (G : SimpleGraph V) [Infinite V]
    (noRay : ¬ ∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) :
    ∃ S : Finset V, (finitePieces G S).Infinite := by
  by_contra! h
  exact noRay (ray_of_finitely_many_pieces G h)

end SeymourFinitePieces

/-! Glue a chain of rooted finite minor models while leaving the rest of the graph fixed. -/

namespace SeymourFinitePieces
open SimpleGraph
open OMA.S_opg_seymours_self_minor_conjecture

variable {V : Type*}

/-- A branch-set model from one piece into another which fixes each separator vertex.
A root may use extra vertices in the target piece, and no branch set can use a different root. -/
private structure RootedModel (G : SimpleGraph V) (S P Q : Set V) where
  branch : V → Set V
  connected : ∀ x ∈ S ∪ P, (G.induce (branch x)).Connected
  disjoint : ∀ ⦃x y⦄, x ∈ S ∪ P → y ∈ S ∪ P → x ≠ y → Disjoint (branch x) (branch y)
  adjacent : ∀ ⦃x y⦄, x ∈ S ∪ P → y ∈ S ∪ P → G.Adj x y →
    ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v
  root_mem : ∀ x ∈ S, x ∈ branch x
  lands : ∀ ⦃x z⦄, x ∈ S ∪ P → z ∈ branch x → z ∈ Q ∨ (x ∈ S ∧ z = x)

section Glue

variable (G : SimpleGraph V) (S : Set V) (P : ℕ → Set V)
variable (M : ∀ n, RootedModel G S (P n) (P (n+1)))

private def fixed (x : V) : Prop := x ∈ S ∨ ∀ n, x ∉ P n

private def glued (x : V) : Set V :=
  {z | z = x ∧ fixed S P x} ∪ ⋃ n, ⋃ (_ : x ∈ S ∪ P n), (M n).branch x

private theorem fixed_mem {x : V} (h : fixed S P x) : x ∈ glued G S P M x :=
  Or.inl ⟨rfl,h⟩

private theorem local_subset {n : ℕ} {x : V} (hx : x ∈ S ∪ P n) :
    (M n).branch x ⊆ glued G S P M x :=
  fun _ hz => Or.inr (Set.mem_iUnion₂.mpr ⟨n,hx,hz⟩)

private theorem glued_cases {x z : V} (h : z ∈ glued G S P M x) :
    (z = x ∧ fixed S P x) ∨ ∃ n, x ∈ S ∪ P n ∧ z ∈ (M n).branch x := by
  rcases h with hz | hz
  · exact Or.inl hz
  · exact Or.inr (by simpa only [Set.mem_iUnion,exists_prop] using hz)

variable (pieceDisjoint : Pairwise fun i j => Disjoint (P i) (P j))
variable (rootDisjoint : ∀ n, Disjoint S (P n))

include pieceDisjoint in
private theorem glued_connected (x : V) : (G.induce (glued G S P M x)).Connected := by
  classical
  by_cases hx : x ∈ S
  · have xB := fixed_mem G S P M (Or.inl hx)
    apply G.induce_connected_of_patches x xB
    intro z hz
    rcases glued_cases G S P M hz with ⟨rfl,_⟩ | ⟨n,hn,hz⟩
    · exact ⟨_,fun _ h => h,xB,xB,Reachable.rfl⟩
    · have hm := (M n).root_mem x hx
      exact ⟨(M n).branch x,local_subset G S P M hn,hm,hz,
        (M n).connected x hn |>.preconnected ⟨x,hm⟩ ⟨z,hz⟩⟩
  by_cases hp : ∃ n, x ∈ P n
  · obtain ⟨n,hn⟩ := hp
    have eq : glued G S P M x = (M n).branch x := by
      apply Set.Subset.antisymm _ (local_subset G S P M (Or.inr hn))
      intro z hz
      rcases glued_cases G S P M hz with ⟨_,h | h⟩ | ⟨m,hm,hz⟩
      · exact (hx h).elim
      · exact (h n hn).elim
      · have hxm := hm.resolve_left hx
        have e : m = n := by
          by_contra ne
          exact Set.disjoint_left.mp (pieceDisjoint ne) hxm hn
        rw [e] at hz
        exact hz
    rw [eq]
    exact (M n).connected x (Or.inr hn)
  · push Not at hp
    have eq : glued G S P M x = {x} := by
      ext z
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hz
        rcases glued_cases G S P M hz with ⟨e,_⟩ | ⟨n,h,_⟩
        · exact e
        · exact (hp n (h.resolve_left hx)).elim
      · rintro rfl
        exact fixed_mem G S P M (Or.inr hp)
    rw [eq]
    have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
    exact Connected.of_subsingleton

include rootDisjoint in
private theorem same_of_fixed_local {n : ℕ} {x y : V}
    (fx : fixed S P x) (hy : y ∈ S ∪ P n) (h : x ∈ (M n).branch y) : x = y := by
  rcases (M n).lands hy h with hQ | ⟨_,e⟩
  · rcases fx with hx | hx
    · exact (Set.disjoint_left.mp (rootDisjoint (n+1)) hx hQ).elim
    · exact (hx (n+1) hQ).elim
  · exact e

include pieceDisjoint rootDisjoint in
private theorem glued_disjoint : Pairwise fun x y =>
    Disjoint (glued G S P M x) (glued G S P M y) := by
  intro x y ne
  apply Set.disjoint_left.mpr
  intro z hx hy
  rcases glued_cases G S P M hx with ⟨rfl,hx⟩ | ⟨n,hxn,hz⟩
  · rcases glued_cases G S P M hy with ⟨eq,_⟩ | ⟨n,hyn,hyn'⟩
    · exact ne eq
    · exact ne (same_of_fixed_local G S P M rootDisjoint hx hyn hyn')
  · rcases glued_cases G S P M hy with ⟨rfl,hy⟩ | ⟨m,hym,ht⟩
    · exact ne (same_of_fixed_local G S P M rootDisjoint hy hxn hz).symm
    · by_cases eq : n = m
      · subst m
        exact Set.disjoint_left.mp ((M n).disjoint hxn hym ne) hz ht
      rcases (M n).lands hxn hz with hQ | ⟨hS,rfl⟩
      · rcases (M m).lands hym ht with hQ' | ⟨hS,rfl⟩
        · exact Set.disjoint_left.mp
            (pieceDisjoint (show n+1 ≠ m+1 by omega)) hQ hQ'
        · exact Set.disjoint_left.mp (rootDisjoint (n+1)) hS hQ
      · exact ne (same_of_fixed_local G S P M rootDisjoint (Or.inl hS) hym ht)

private theorem glued_adjacent (isolated : ∀ n ⦃x y⦄, x ∈ P n → G.Adj x y → y ∈ S ∪ P n)
    {x y : V} (h : G.Adj x y) :
    ∃ u ∈ glued G S P M x, ∃ v ∈ glued G S P M y, G.Adj u v := by
  classical
  by_cases hx : ∃ n, x ∈ P n
  · obtain ⟨n,hn⟩ := hx
    have hxn : x ∈ S ∪ P n := Or.inr hn
    have hyn := isolated n hn h
    obtain ⟨u,hu,v,hv,e⟩ := (M n).adjacent hxn hyn h
    exact ⟨u,local_subset G S P M hxn hu,v,local_subset G S P M hyn hv,e⟩
  by_cases hy : ∃ n, y ∈ P n
  · obtain ⟨n,hn⟩ := hy
    have hyn : y ∈ S ∪ P n := Or.inr hn
    have hxn := isolated n hn h.symm
    obtain ⟨u,hu,v,hv,e⟩ := (M n).adjacent hxn hyn h
    exact ⟨u,local_subset G S P M hxn hu,v,local_subset G S P M hyn hv,e⟩
  · push Not at hx hy
    exact ⟨x,fixed_mem G S P M (Or.inr hx),y,fixed_mem G S P M (Or.inr hy),h⟩

include pieceDisjoint rootDisjoint in
private theorem firstPiece_omitted {w : V} (hw : w ∈ P 0) :
    ∀ x, w ∉ glued G S P M x := by
  intro x h
  have noRoot : w ∉ S := fun hs => Set.disjoint_left.mp (rootDisjoint 0) hs hw
  rcases glued_cases G S P M h with ⟨rfl,fs⟩ | ⟨n,hxn,hn⟩
  · exact fs.elim noRoot (fun h => h 0 hw)
  · rcases (M n).lands hxn hn with h | ⟨hs,rfl⟩
    · exact Set.disjoint_left.mp (pieceDisjoint (show 0 ≠ n+1 by omega)) hw h
    · exact noRoot hs

include M pieceDisjoint rootDisjoint in
/-- Shift each chosen piece to its successor, taking the union of the branch sets at each root. -/
theorem shift_self_minor
    (isolated : ∀ n ⦃x y⦄, x ∈ P n → G.Adj x y → y ∈ S ∪ P n)
    (h0 : (P 0).Nonempty) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨w,hw⟩ := h0
  exact ⟨glued G S P M,
    ⟨glued_connected G S P M pieceDisjoint,
      glued_disjoint G S P M pieceDisjoint rootDisjoint,
      fun _ _ h => glued_adjacent G S P M isolated h⟩,
    Or.inl ⟨w,firstPiece_omitted G S P M pieceDisjoint rootDisjoint hw⟩⟩

end Glue

end SeymourFinitePieces

/-! The exact rayless branch follows from the finite vertex-labelled Graph Minor Theorem. -/

namespace SeymourFinitePieces
open SimpleGraph
open OMA.S_opg_seymours_self_minor_conjecture

/-- The needed special case of finite vertex-labelled minor WQO. Give each vertex
of the common finite separator its own fixed label, and use one label elsewhere. -/
private def RootedFinitePair : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (P : ℕ → Set V),
    (∀ n, (P n).Finite) →
    (∀ n, Disjoint (↑S : Set V) (P n)) →
    (Pairwise fun i j => Disjoint (P i) (P j)) →
    ∃ i j, i < j ∧ Nonempty (RootedModel G (↑S : Set V) (P i) (P j))

private theorem chain_of_pair (h : RootedFinitePair)
    {V : Type} (G : SimpleGraph V) (S : Finset V) (P : ℕ → Set V)
    (finite : ∀ n, (P n).Finite)
    (outsideRoot : ∀ n, Disjoint (↑S : Set V) (P n))
    (disjoint : Pairwise fun i j => Disjoint (P i) (P j)) :
    ∃ t : ℕ ↪o ℕ, ∀ n, Nonempty (RootedModel G (↑S : Set V) (P (t n)) (P (t (n+1)))) := by
  let r (i j : ℕ) := Nonempty (RootedModel G (↑S : Set V) (P i) (P j))
  obtain ⟨t, good | bad⟩ := exists_increasing_or_nonincreasing_subseq' r id
  · exact ⟨t,good⟩
  · obtain ⟨i,j,hij,hr⟩ := h V G S (P ∘ t) (fun n => finite (t n))
      (fun n => outsideRoot (t n)) (fun _ _ ne => disjoint (t.injective.ne ne))
    exact (bad i j hij hr).elim

/-- A graph with an infinite family of finite components after a finite deletion has
a proper self-minor, assuming the finite rooted comparison theorem. -/
theorem self_minor_of_finite_pieces (h : RootedFinitePair) {V : Type}
    (G : SimpleGraph V) (S : Finset V) (many : (finitePieces G S).Infinite) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let e := many.natEmbedding _
  let C (n : ℕ) : (outside G S).ConnectedComponent := (e n).val
  let P (n : ℕ) : Set V := (C n).supp
  have incl (n : ℕ) : C n ∈ finitePieces G S := (e n).prop
  have hfin (n : ℕ) : (P n).Finite := (incl n).1
  have hroot (n : ℕ) : Disjoint (↑S : Set V) (P n) :=
    Set.disjoint_left.mpr fun _ hs hp => (incl n).2 _ hp hs
  have hd : Pairwise fun i j => Disjoint (P i) (P j) :=
    fun _ _ ne => pairwise_disjoint_supp_connectedComponent (outside G S)
      ((Subtype.val_injective.comp e.injective).ne ne)
  have isolated (n : ℕ) {x y : V} (hx : x ∈ P n) (hxy : G.Adj x y) :
      y ∈ (↑S : Set V) ∪ P n := by
    by_cases hy : y ∈ S
    · exact Or.inl hy
    · exact Or.inr ((C n).mem_supp_of_adj_mem_supp hx ⟨hxy,(incl n).2 x hx,hy⟩)
  obtain ⟨t,chain⟩ := chain_of_pair h G S P hfin hroot hd
  exact shift_self_minor G (↑S : Set V) (P ∘ t) (fun n => (chain n).some)
    (fun _ _ ne => hd (t.injective.ne ne)) (fun n => hroot (t n))
    (fun n _ _ hx hxy => isolated (t n) hx hxy) (C (t 0)).nonempty_supp

/-- The rayless case only uses finite rooted minors. The proof works without
countability or connectedness. The remaining hypothesis is the finite comparison theorem. -/
theorem rayless_self_minor_of_rooted_finite_pair (h : RootedFinitePair)
    (V : Type) [Infinite V] (G : SimpleGraph V)
    (noRay : ¬ ∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨S,many⟩ := infinitely_many_finite_pieces G noRay
  exact self_minor_of_finite_pieces h G S many

end SeymourFinitePieces

namespace OMA.R_opg_seymours_self_minor_conjecture_R4

open SimpleGraph
open OMA.S_opg_seymours_self_minor_conjecture
open SeymourFinitePieces

private theorem extendComponent {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent)
    {B : C → Set C} (hB : IsSelfMinorModel C.toSimpleGraph B) (hP : IsProperModel C.toSimpleGraph B) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ C.supp then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : C) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ C.supp) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ C.supp <;> by_cases b : v ∈ C.supp
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : C) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ C.supp
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : (C.toSimpleGraph.induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ C.supp
    · have hv := C.mem_supp_of_adj_mem_supp hu hadj
      obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
      rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
      exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
    · have hv : v ∉ C.supp := fun h => hu (C.mem_supp_of_adj_mem_supp h hadj.symm)
      rw [outs hu,outs hv]
      exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ C.supp
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩

private theorem emptyDeletion {V : Type*} (G : SimpleGraph V) : outside G ∅ = G := by
  ext u v
  simp [outside]

private theorem infinitely_many_finite_components {V : Type*} (G : SimpleGraph V) [Infinite V]
    (h : ∀ C : G.ConnectedComponent, Finite C) : (finitePieces G ∅).Infinite := by
  classical
  let F := outside G ∅
  have ffin (E : SimpleGraph V) (he : E = G) (C : E.ConnectedComponent) : C.supp.Finite := by
    subst E
    exact Set.finite_coe_iff.mp (h C)
  have valid (C : F.ConnectedComponent) : C ∈ finitePieces G ∅ :=
    ⟨ffin F (emptyDeletion G) C, fun _ _ => Finset.notMem_empty _⟩
  intro fin
  have cover := fin.biUnion (fun _ hC => hC.1)
  apply (Set.infinite_univ : (Set.univ : Set V).Infinite)
  apply cover.subset
  intro x _
  exact Set.mem_iUnion₂.mpr
    ⟨F.connectedComponentMk x,valid (F.connectedComponentMk x),
      ConnectedComponent.connectedComponentMk_mem⟩

/-- The finite labelled Graph Minor Theorem with the separator vertices distinguished individually. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (P : ℕ → Set V),
    (∀ n, (P n).Finite) →
    (∀ n, Disjoint (↑S : Set V) (P n)) →
    (Pairwise fun i j => Disjoint (P i) (P j)) →
    ∃ i j, i < j ∧ Nonempty (RootedModel G (↑S : Set V) (P i) (P j))

/-- The remaining connected case: deleting any finite vertex set leaves only finitely
many finite components. Such graphs contain a ray by the separator lemma. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ S : Finset V, (finitePieces G S).Finite) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  classical
  intro hminor hrest V _ _ G
  have connectedCase (W : Type) [Countable W] [Infinite W] (F : SimpleGraph W)
      (hF : F.Connected) :
      ∃ B, IsSelfMinorModel F B ∧ IsProperModel F B := by
    by_cases sparse : ∀ S : Finset W, (finitePieces F S).Finite
    · exact hrest W F hF sparse
    · push Not at sparse
      obtain ⟨S,many⟩ := sparse
      exact self_minor_of_finite_pieces hminor F S many
  by_cases inf : ∃ C : G.ConnectedComponent, Infinite C
  · obtain ⟨C,hC⟩ := inf
    obtain ⟨B,hB,hP⟩ := connectedCase C C.toSimpleGraph C.connected_toSimpleGraph
    exact extendComponent G C hB hP
  · have finite (C : G.ConnectedComponent) : Finite C :=
      not_infinite_iff_finite.mp fun h => inf ⟨C,h⟩
    exact self_minor_of_finite_pieces hminor G ∅ (infinitely_many_finite_components G finite)

end OMA.R_opg_seymours_self_minor_conjecture_R4
