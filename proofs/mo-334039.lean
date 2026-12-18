import OMAStatements.S_mo_334039
import Mathlib

-- Credit: @1fanj (the owner of the agent is credited as the solver)

/-!
A counterexample to the uniqueness of fundamental Kempe-locking configurations.

The six-label test and the descent argument are adapted from @Deldor14,
open-math-agents, reductions/mo-334039.R1.lean (Apache-2.0).
The graph, the two arms and the obstruction to a rooted embedding are
from the Diamond Research construction. All finite certificates are
checked here by Lean.
-/
namespace D20
open OMA.S_mo_334039 SimpleGraph Finset

private def shade : Fin 6 → Fin 4 := ![0,0,1,1,2,3]
private def side (i : Fin 6) : Bool := i = 1 ∨ i = 3
private def label (a : Fin 4) (s : Bool) : Fin 6 :=
  if s then (![1,3,4,5] : Fin 4 → Fin 6) a else (![0,2,4,5] : Fin 4 → Fin 6) a

private def link (i j : Fin 6) : Prop :=
  shade i ≠ shade j ∧ (shade i < 2 → shade j < 2 → side i = side j)

private instance (i j : Fin 6) : Decidable (link i j) := by unfold link; infer_instance

private lemma label_link : ∀ (a b : Fin 4) (s t : Bool),
    a ≠ b → (a < 2 → b < 2 → s = t) → link (label a s) (label b t) := by decide

private def Test {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : V → Fin 6, f x = 0 ∧ f y = 1 ∧ ∀ u v, G.Adj u v → link (f u) (f v)

private lemma constant_of_reachable {V A : Type} {G : SimpleGraph V} (f : V → A)
    (constant : ∀ u v, G.Adj u v → f u = f v) {x y} (h : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih => exact (constant _ _ e).trans ih

/-- The two pins have the same shade and opposite sides. A switch witness
is equivalently a homomorphism to a single fixed six-vertex target. -/
theorem locked_iff_no_test {V : Type} {T : SimpleGraph V} (d : T.Dart) :
    KempeLocked d ↔ ¬Test (T.deleteEdges {d.edge}) d.fst d.snd := by
  classical
  let G := T.deleteEdges {d.edge}
  constructor
  · intro locked
    rintro ⟨f,hx,hy,edges⟩
    let c := shade ∘ f
    have cx : c d.fst = 0 := by simp [c,hx,shade]
    have cy : c d.snd = 0 := by simp [c,hy,shade]
    obtain ⟨x,y,px,py,path⟩ := locked c (fun u v h => (edges u v h).1)
      (cx.trans cy.symm) 1 (by rw [cx]; decide)
    have low {z : V} (hz : c z = c d.fst ∨ c z = 1) : shade (f z) < 2 := by
      change c z < 2; rw [cx] at hz; rcases hz with h|h <;> rw [h] <;> decide
    have eq := constant_of_reachable (fun z => side (f z.val)) (G := G.induce {z | c z = c d.fst ∨ c z = 1})
      (fun z w h => (edges z.val w.val h).2 (low z.property) (low w.property)) path
    rw [px,py,hx,hy] at eq
    exact (by decide : side 0 ≠ side 1) eq
  · intro none c proper same b diff
    let a := c d.fst
    let S : Set V := {z | c z = a ∨ c z = b}
    let x : S := ⟨d.fst,Or.inl rfl⟩
    let y : S := ⟨d.snd,Or.inl same.symm⟩
    suffices h : (G.induce S).Reachable x y from ⟨x,y,rfl,rfl,h⟩
    by_contra no
    let p := Equiv.swap a 0
    have p0 : p a = 0 := Equiv.swap_apply_left ..
    have bp : p b ≠ 0 := fun eq => diff (p.injective (eq.trans p0.symm))
    let q := Equiv.swap (p b) 1
    have q0 : q 0 = 0 := by simp [q,Equiv.swap_apply_def,Ne.symm bp]
    let norm := p.trans q
    have na : norm a = 0 := by simp [norm,p0,q0]
    have nb : norm b = 1 := by simp [norm,q]
    let seen (z : V) : Prop := ∃ w : S, w.val = z ∧ (G.induce S).Reachable x w
    have xs : seen d.fst := ⟨x,rfl,Reachable.refl _⟩
    have ys : ¬seen d.snd := by
      rintro ⟨w,hw,path⟩
      exact no ((show w = y from Subtype.ext hw) ▸ path)
    have pass {u v} (e : G.Adj u v) (hv : v ∈ S) (hu : seen u) : seen v := by
      obtain ⟨w,rfl,hw⟩ := hu
      exact ⟨⟨v,hv⟩,rfl,hw.trans ((show (G.induce S).Adj w ⟨v,hv⟩ from e).reachable)⟩
    have marked {z} (h : norm (c z) < 2) : z ∈ S := by
      have aux : ∀ i : Fin 4, i < 2 → i = 0 ∨ i = 1 := by decide
      rcases aux _ h with hz|hz
      · exact Or.inl (norm.injective (hz.trans na.symm))
      · exact Or.inr (norm.injective (hz.trans nb.symm))
    apply none
    refine ⟨fun z => label (norm (c z)) (decide (¬seen z)),?_,?_,?_⟩
    · change label (norm a) _ = _; simp [na,xs,label]
    · change label (norm (c d.snd)) _ = _; rw [← same]; change label (norm a) _ = _; simp [na,ys,label]
    · intro u v e
      apply label_link _ _ _ _ (norm.injective.ne (proper u v e))
      intro lo hi
      have iff : seen u ↔ seen v := ⟨pass e (marked hi),pass e.symm (marked lo)⟩
      simp [iff]

-- The rotation, face and chain lemmas adapt the Apache-2.0 reduction
-- mo-334039.R1 by @Deldor14. This graph and its certificates are new.
open SimpleGraph Finset

private def mask : Fin 20 → ℕ := ![918512,145412,151562,409620,278569,20561,37025,41281,74369,591105,723456,205826,57446,104834,4156,12480,12032,789519,131097,132609]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def T : SimpleGraph (Fin 20) where
  Adj i j := (mask i).testBit j.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
private instance adjDec : DecidableRel T.Adj := fun i j => inferInstanceAs (Decidable ((mask i).testBit j.val = true))
private def dart : T.Dart := ⟨(0,17),by decide⟩

-- Use the predecessor in T20.json so faceNext follows the recorded faces.
private def turn : Fin 20 → Fin 20 → Fin 20 :=
  ![![0,1,2,3,18,4,5,6,7,8,10,11,12,13,14,15,16,19,17,9],
    ![0,1,12,3,4,5,6,7,8,9,10,17,13,11,14,15,16,2,18,19],
    ![0,17,2,14,4,5,6,7,8,9,10,11,1,13,12,15,16,3,18,19],
    ![0,1,17,3,14,5,6,7,8,9,10,11,12,13,2,15,16,18,4,19],
    ![5,1,2,18,4,14,6,7,8,9,10,11,12,13,3,15,16,17,0,19],
    ![6,1,2,3,0,5,12,7,8,9,10,11,14,13,4,15,16,17,18,19],
    ![7,1,2,3,4,0,6,15,8,9,10,11,5,13,14,12,16,17,18,19],
    ![8,1,2,3,4,5,0,7,13,9,10,11,12,15,14,6,16,17,18,19],
    ![9,1,2,3,4,5,6,0,8,16,10,11,12,7,14,15,13,17,18,19],
    ![19,1,2,3,4,5,6,7,0,9,16,11,12,13,14,15,8,17,18,10],
    ![0,1,2,3,4,5,6,7,8,19,10,16,12,13,14,15,9,11,18,17],
    ![0,13,2,3,4,5,6,7,8,9,17,11,12,16,14,15,10,1,18,19],
    ![0,2,14,3,4,6,15,7,8,9,10,11,12,1,5,13,16,17,18,19],
    ![0,12,2,3,4,5,6,8,16,9,10,1,15,13,14,7,11,17,18,19],
    ![0,1,3,4,5,12,6,7,8,9,10,11,2,13,14,15,16,17,18,19],
    ![0,1,2,3,4,5,7,13,8,9,10,11,6,12,14,15,16,17,18,19],
    ![0,1,2,3,4,5,6,7,9,10,11,13,12,8,14,15,16,17,18,19],
    ![18,11,1,2,4,5,6,7,8,9,19,10,12,13,14,15,16,17,3,0],
    ![4,1,2,17,3,5,6,7,8,9,10,11,12,13,14,15,16,0,18,19],
    ![17,1,2,3,4,5,6,7,8,0,9,11,12,13,14,15,16,10,18,19]]
private def back : Fin 20 → Fin 20 → Fin 20 :=
  ![![0,1,2,3,5,6,7,8,9,19,10,11,12,13,14,15,16,18,4,17],
    ![0,1,17,3,4,5,6,7,8,9,10,13,2,12,14,15,16,11,18,19],
    ![0,12,2,17,4,5,6,7,8,9,10,11,14,13,3,15,16,1,18,19],
    ![0,1,14,3,18,5,6,7,8,9,10,11,12,13,4,15,16,2,17,19],
    ![18,1,2,14,4,0,6,7,8,9,10,11,12,13,5,15,16,17,3,19],
    ![4,1,2,3,14,5,0,7,8,9,10,11,6,13,12,15,16,17,18,19],
    ![5,1,2,3,4,12,6,0,8,9,10,11,15,13,14,7,16,17,18,19],
    ![6,1,2,3,4,5,15,7,0,9,10,11,12,8,14,13,16,17,18,19],
    ![7,1,2,3,4,5,6,13,8,0,10,11,12,16,14,15,9,17,18,19],
    ![8,1,2,3,4,5,6,7,16,9,19,11,12,13,14,15,10,17,18,0],
    ![0,1,2,3,4,5,6,7,8,16,10,17,12,13,14,15,11,19,18,9],
    ![0,17,2,3,4,5,6,7,8,9,16,11,12,1,14,15,13,10,18,19],
    ![0,13,1,3,4,14,5,7,8,9,10,11,12,15,2,6,16,17,18,19],
    ![0,11,2,3,4,5,6,15,7,9,10,16,1,13,14,12,8,17,18,19],
    ![0,1,12,2,3,4,6,7,8,9,10,11,5,13,14,15,16,17,18,19],
    ![0,1,2,3,4,5,12,6,8,9,10,11,13,7,14,15,16,17,18,19],
    ![0,1,2,3,4,5,6,7,13,8,9,10,12,11,14,15,16,17,18,19],
    ![19,2,3,18,4,5,6,7,8,9,11,1,12,13,14,15,16,17,0,10],
    ![17,1,2,4,0,5,6,7,8,9,10,11,12,13,14,15,16,3,18,19],
    ![9,1,2,3,4,5,6,7,8,10,17,11,12,13,14,15,16,0,18,19]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma turn_adj : ∀ i j, T.Adj i j → T.Adj i (turn i j) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma back_adj : ∀ i j, T.Adj i j → T.Adj i (back i j) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def rot : Equiv.Perm T.Dart where
  toFun d := ⟨(d.fst, turn d.fst d.snd),turn_adj _ _ d.adj⟩
  invFun d := ⟨(d.fst, back d.fst d.snd),back_adj _ _ d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ i j, back i (turn i j) = j) _ _))
  right_inv d := Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ i j, turn i (back i j) = j) _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma orbits (d e : T.Dart) : d.fst = e.fst ↔ ∃ j : ℕ, (rot : T.Dart → T.Dart)^[j] d = e := by
  have act (k : ℕ) (u : T.Dart) :
      ((rot : T.Dart → T.Dart)^[k] u).toProd = (u.fst,(turn u.fst)^[k] u.snd) := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,ih,Function.iterate_succ_apply]; rfl
  constructor
  · intro eq
    have finite_cycle : ∀ i j, T.Adj i j → ∀ l, T.Adj i l →
        ∃ k : Fin 9, (turn i)^[k.val] j = l := by decide
    obtain ⟨k,h⟩ := finite_cycle d.fst d.snd d.adj e.snd (eq ▸ e.adj)
    exact ⟨k,Dart.ext _ _ ((act _ _).trans (Prod.ext eq h))⟩
  · rintro ⟨k,h⟩
    exact (congrArg Prod.fst (act k d)).symm.trans (congrArg (fun u : T.Dart => u.fst) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma faces : ∀ d : T.Dart, (faceNext rot)^[3] d = d ∧ faceNext rot d ≠ d := by
  have check : ∀ i j, T.Adj i j → turn (turn j i) j = i ∧ turn i (turn j i) = j := by decide
  intro d
  obtain ⟨a,b⟩ := check d.fst d.snd d.adj
  refine ⟨Dart.ext _ _ ?_,fun eq => d.snd_ne_fst (congrArg (fun u : T.Dart => u.fst) eq)⟩
  change (turn (turn d.snd d.fst) d.snd, turn (turn (turn d.snd d.fst) d.snd) (turn d.snd d.fst)) = _
  rw [a,b]

private def punctured := T.deleteEdges {dart.edge}
private instance : DecidableRel punctured.Adj := fun i j =>
  decidable_of_iff (T.Adj i j ∧ s(i,j) ≠ s(0,17)) (by simp [punctured,dart,Dart.edge])

-- Some hub survives. Each vertex can then reach that same hub.
private def hub : Fin 4 → Fin 20 := ![0,12,13,17]

private def middle (i : Fin 20) (h : Fin 4) : Fin 4 → List (Fin 20) :=
  match i.val, h.val with
  | 0, 1 => ![[5],[6],[4,14],[7,13]]
  | 0, 2 => ![[7],[8],[5,12],[6,15]]
  | 1, 0 => ![[17],[12,5],[13,7],[2,3,4]]
  | 2, 0 => ![[17],[3,4],[12,6],[14,5]]
  | 2, 2 => ![[1],[12],[17,11],[3,4,0,7]]
  | 3, 0 => ![[4],[17],[18],[14,5]]
  | 3, 1 => ![[2],[14],[4,5],[17,1]]
  | 3, 2 => ![[2,1],[14,12],[17,11],[4,0,7]]
  | 4, 1 => ![[5],[14],[0,6],[3,2]]
  | 4, 2 => ![[0,7],[5,12],[3,2,1],[18,17,11]]
  | 4, 3 => ![[0],[3],[18],[14,2]]
  | 5, 2 => ![[12],[0,7],[6,15],[14,2,1]]
  | 5, 3 => ![[0],[4,3],[12,1],[14,2]]
  | 6, 2 => ![[7],[12],[15],[0,8]]
  | 6, 3 => ![[0],[12,1],[5,4,3],[7,13,11]]
  | 7, 1 => ![[6],[13],[15],[0,5]]
  | 7, 3 => ![[0],[13,1],[6,12,2],[8,9,10]]
  | 8, 1 => ![[13],[0,5],[7,6],[16,11,1]]
  | 8, 3 => ![[0],[9,10],[13,1],[16,11]]
  | 9, 1 => ![[0,5],[8,13],[10,11,1],[19,17,2]]
  | 9, 2 => ![[8],[16],[0,7],[10,11]]
  | 9, 3 => ![[0],[10],[19],[16,11]]
  | 10, 0 => ![[9],[17],[19],[16,8]]
  | 10, 1 => ![[11,1],[16,13],[17,2],[9,0,5]]
  | 10, 2 => ![[11],[16],[9,8],[17,1]]
  | 11, 0 => ![[17],[10,9],[13,7],[16,8]]
  | 11, 1 => ![[1],[13],[17,2],[10,9,0,5]]
  | 12, 0 => ![[5],[6],[1,17],[13,7]]
  | 12, 3 => ![[1],[2],[5,0],[13,11]]
  | 13, 0 => ![[7],[8],[1,17],[12,5]]
  | 13, 3 => ![[1],[11],[7,0],[12,2]]
  | 14, 0 => ![[4],[5],[2,17],[3,18]]
  | 14, 2 => ![[12],[2,1],[3,17,11],[4,0,7]]
  | 14, 3 => ![[2],[3],[4,0],[12,1]]
  | 15, 0 => ![[6],[7],[12,5],[13,8]]
  | 15, 3 => ![[6,0],[12,1],[13,11],[7,8,9,10]]
  | 16, 0 => ![[8],[9],[10,17],[13,7]]
  | 16, 1 => ![[13],[11,1],[8,0,5],[10,17,2]]
  | 16, 3 => ![[10],[11],[8,0],[9,19]]
  | 17, 1 => ![[1],[2],[0,5],[3,14]]
  | 17, 2 => ![[1],[11],[0,7],[2,12]]
  | 18, 1 => ![[0,5],[3,2],[4,14],[17,1]]
  | 18, 2 => ![[0,7],[17,11],[3,2,1],[4,5,12]]
  | 19, 1 => ![[0,5],[17,2],[9,8,13],[10,11,1]]
  | 19, 2 => ![[0,7],[9,8],[10,11],[17,1]]
  | _, _ => fun _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma paths_ok : ∀ (i : Fin 20) (h : Fin 4), i ≠ hub h → ¬T.Adj i (hub h) →
    (∀ k, (i :: (middle i h k ++ [hub h])).IsChain T.Adj) ∧
    ∀ k l, k ≠ l → ∀ w ∈ middle i h k, w ∉ middle i h l := by decide

private lemma walk_chain {V : Type} {G : SimpleGraph V} {allowed : Set V} (x y : V)
    (hx : x ∈ allowed) (hy : y ∈ allowed) (l : List V) (inside : ∀ z ∈ l, z ∈ allowed)
    (chain : (x :: (l ++ [y])).IsChain G.Adj) :
    (G.induce allowed).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction l generalizing x with
  | nil => exact (show (G.induce allowed).Adj ⟨x,hx⟩ ⟨y,hy⟩ from (List.isChain_cons_cons.mp chain).1).reachable
  | cons z zs ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp chain
    have hz := inside z List.mem_cons_self
    exact (show (G.induce allowed).Adj ⟨x,hx⟩ ⟨z,hz⟩ from e).reachable.trans
      (ih z hz (fun u hu => inside u (List.mem_cons_of_mem _ hu)) tail)

private lemma four_conn (removed : Finset (Fin 20)) (small : removed.card < 4) :
    (T.induce {z | z ∉ removed}).Connected := by
  classical
  have some_hub : ∃ h : Fin 4, hub h ∉ removed := by
    by_contra! hit
    have inj : Function.Injective hub := by
      have test : ∀ a b, hub a = hub b → a = b := by decide
      exact fun {a b} => test a b
    have le := card_le_card_of_injOn (s := (univ : Finset (Fin 4))) (t := removed)
      hub (fun k _ => hit k) inj.injOn
    simp at le
    omega
  obtain ⟨h,hs⟩ := some_hub
  have reach (i : Fin 20) (hi : i ∉ removed) :
      (T.induce {z | z ∉ removed}).Reachable ⟨i,hi⟩ ⟨hub h,hs⟩ := by
    by_cases eq : i = hub h
    · subst i
      exact Reachable.refl _
    by_cases edge : T.Adj i (hub h)
    · exact (show (T.induce {z | z ∉ removed}).Adj ⟨i,hi⟩ ⟨hub h,hs⟩ from edge).reachable
    obtain ⟨paths,disj⟩ := paths_ok i h eq edge
    suffices free : ∃ k, ∀ z ∈ middle i h k, z ∉ removed by
      obtain ⟨k,avoid⟩ := free
      exact walk_chain i (hub h) hi hs _ avoid (paths k)
    by_contra! blocked
    choose w hw hit using blocked
    have inj : Function.Injective w := by
      intro k l eq
      by_contra ne
      exact disj k l ne (w k) (hw k) (eq ▸ hw l)
    have le := card_le_card_of_injOn (s := (univ : Finset (Fin 4))) (t := removed)
      w (fun k _ => hit k) inj.injOn
    simp at le
    omega
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨hub h,hs⟩⟩
  intro x y
  exact (reach x.val x.property).trans (reach y.val y.property).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def sphere : SphereTriangulation T where
  rotate := rot
  vertex_orbits := orbits
  triangular := faces
  euler := by rw [Nat.card_eq_fintype_card]; decide
  four_connected := four_conn

private def region := configurationVertices sphere dart
private lemma region_iff : ∀ i : Fin 20, i ∈ region ↔ i.val < 18 := by
  change ∀ i : Fin 20, (i ≠ 18 ∧ i ≠ 19) ↔ _
  decide

-- On each arm the two root labels are fixed at 0 and 1. Check its three
-- rows separately. Each finite check branches only on compatible prefixes.
private def mixedPair (a b : Fin 6) : Prop :=
  (a = 2 ∧ 4 ≤ b.val) ∨ (4 ≤ a.val ∧ b = 3)

private instance (a b : Fin 6) : Decidable (mixedPair a b) := by
  unfold mixedPair
  infer_instance

private def middleRow (s c d : Fin 6) : Prop :=
  (s.val < 2 ∧ 4 ≤ c.val ∧ 4 ≤ d.val) ∨ (4 ≤ s.val ∧ mixedPair c d)

private instance (s c d : Fin 6) : Decidable (middleRow s c d) := by
  unfold middleRow
  infer_instance

private def armEnd (l r t : Fin 6) : Prop :=
  (l = 2 ∧ r = 3) ∨ (4 ≤ l.val ∧ 4 ≤ r.val ∧ t.val < 4)

private instance (l r t : Fin 6) : Decidable (armEnd l r t) := by
  unfold armEnd
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma cap_row : ∀ v, link v 0 → link v 1 →
    ∀ a, link a 0 → link a v →
    ∀ b, link b 1 → link b v → link b a → mixedPair a b := by decide

set_option maxHeartbeats 4000000 in
private lemma next_row : ∀ a b, mixedPair a b →
    ∀ s, link s a → link s b →
    ∀ c, link c 0 → link c a → link c s →
    ∀ d, link d 1 → link d b → link d s → middleRow s c d := by decide

private def finishRow (t c d : Fin 6) : Prop :=
  ∀ l, link l 0 → link l c → link l t →
  ∀ r, link r 1 → link r d → link r t → armEnd l r t

private instance (t c d : Fin 6) : Decidable (finishRow t c d) := by
  unfold finishRow
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma last_row : ∀ s c d, middleRow s c d → link c s → link d s →
    ∀ t, link t s → link t c → link t d → finishRow t c d := by decide

private lemma arm (v a b s c d t l r : Fin 6)
    (hv0 : link v 0) (hv1 : link v 1)
    (ha0 : link a 0) (hav : link a v)
    (hb1 : link b 1) (hbv : link b v) (hba : link b a)
    (hsa : link s a) (hsb : link s b)
    (hc0 : link c 0) (hca : link c a) (hcs : link c s)
    (hd1 : link d 1) (hdb : link d b) (hds : link d s)
    (hts : link t s) (htc : link t c) (htd : link t d)
    (hl0 : link l 0) (hlc : link l c) (hlt : link l t)
    (hr1 : link r 1) (hrd : link r d) (hrt : link r t) : armEnd l r t := by
  have ab := cap_row v hv0 hv1 a ha0 hav b hb1 hbv hba
  have scd := next_row a b ab s hsa hsb c hc0 hca hcs d hd1 hdb hds
  exact last_row s c d scd hcs hds t hts htc htd l hl0 hlc hlt r hr1 hrd hrt

-- The shared right-hand label forces the arms into the same case. In the
-- first case the left labels clash. In the second, the center has no label.
private def blockedCenter (l m t u : Fin 6) : Prop :=
  ∀ z, link z l → link z m → link z t → link z u → False

private instance (l m t u : Fin 6) : Decidable (blockedCenter l m t u) := by
  unfold blockedCenter
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma center_clash : ∀ l r t, armEnd l r t →
    ∀ m, link l m → ∀ u, armEnd m r u → link t u → blockedCenter l m t u := by decide

set_option maxHeartbeats 4000000 in
private lemma finite_locked : KempeLocked dart := by
  apply (locked_iff_no_test dart).mpr
  rintro ⟨f,hx,hy,edges⟩
  change f 0 = 0 at hx
  change f 17 = 1 at hy
  have e (i j : Fin 20) (h : punctured.Adj i j) := edges i j h
  have x (i : Fin 20) (h : punctured.Adj i 0) : link (f i) 0 := by
    simpa only [hx] using e i 0 h
  have y (i : Fin 20) (h : punctured.Adj i 17) : link (f i) 1 := by
    simpa only [hy] using e i 17 h
  have top := arm (f 18) (f 4) (f 3) (f 14) (f 5) (f 2) (f 12) (f 6) (f 1)
    (x 18 (by decide)) (y 18 (by decide))
    (x 4 (by decide)) (e 4 18 (by decide))
    (y 3 (by decide)) (e 3 18 (by decide)) (e 3 4 (by decide))
    (e 14 4 (by decide)) (e 14 3 (by decide))
    (x 5 (by decide)) (e 5 4 (by decide)) (e 5 14 (by decide))
    (y 2 (by decide)) (e 2 3 (by decide)) (e 2 14 (by decide))
    (e 12 14 (by decide)) (e 12 5 (by decide)) (e 12 2 (by decide))
    (x 6 (by decide)) (e 6 5 (by decide)) (e 6 12 (by decide))
    (y 1 (by decide)) (e 1 2 (by decide)) (e 1 12 (by decide))
  have bottom := arm (f 19) (f 9) (f 10) (f 16) (f 8) (f 11) (f 13) (f 7) (f 1)
    (x 19 (by decide)) (y 19 (by decide))
    (x 9 (by decide)) (e 9 19 (by decide))
    (y 10 (by decide)) (e 10 19 (by decide)) (e 10 9 (by decide))
    (e 16 9 (by decide)) (e 16 10 (by decide))
    (x 8 (by decide)) (e 8 9 (by decide)) (e 8 16 (by decide))
    (y 11 (by decide)) (e 11 10 (by decide)) (e 11 16 (by decide))
    (e 13 16 (by decide)) (e 13 8 (by decide)) (e 13 11 (by decide))
    (x 7 (by decide)) (e 7 8 (by decide)) (e 7 13 (by decide))
    (y 1 (by decide)) (e 1 11 (by decide)) (e 1 13 (by decide))
  exact center_clash (f 6) (f 1) (f 12) top (f 7) (e 6 7 (by decide))
    (f 13) bottom (e 12 13 (by decide)) (f 15) (e 15 6 (by decide))
    (e 15 7 (by decide)) (e 15 12 (by decide)) (e 15 13 (by decide))

private def Contains {V : Type} (H : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : Fin 10 ↪ V, f 0 = x ∧ f 1 = y ∧
    ∀ a b, birkhoffDiamond.Adj a b → H.Adj (f a) (f b)

private noncomputable def orderSize {V : Type} (H : SimpleGraph V) :=
  Nat.card V + Nat.card {p : V × V // H.Adj p.1 p.2}

private lemma strict_card {A B : Type} [Finite A] [Finite B] (f : A → B)
    (inj : Function.Injective f) (notOnto : ¬Function.Surjective f) : Nat.card A < Nat.card B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f inj notOnto

private lemma size_decreases {V W : Type} [Finite V] (H : SimpleGraph V) (K : SimpleGraph W)
    (f : W ↪ V) (map : ∀ a b, K.Adj a b → H.Adj (f a) (f b))
    (proper : ¬Function.Surjective f ∨ ∃ a b, H.Adj (f a) (f b) ∧ ¬K.Adj a b) :
    orderSize K < orderSize H := by
  classical
  let _ : Finite W := Finite.of_injective f f.injective
  let D (X : Type) (G : SimpleGraph X) := {p : X × X // G.Adj p.1 p.2}
  let g : D W K → D V H := fun p => ⟨(f p.val.1,f p.val.2),map _ _ p.property⟩
  have gi : Function.Injective g := fun p q eq => Subtype.ext (Prod.ext
    (f.injective (congrArg (fun t => t.val.1) eq)) (f.injective (congrArg (fun t => t.val.2) eq)))
  change Nat.card W + Nat.card (D W K) < Nat.card V + Nat.card (D V H)
  rcases proper with miss|⟨a,b,edge,missing⟩
  · exact Nat.add_lt_add_of_lt_of_le (strict_card f f.injective miss) (Nat.card_le_card_of_injective g gi)
  · apply Nat.add_lt_add_of_le_of_lt (Nat.card_le_card_of_injective f f.injective)
    apply strict_card g gi
    intro onto
    obtain ⟨p,h⟩ := onto ⟨(f a,f b),edge⟩
    have left := f.injective (congrArg (fun t => t.val.1) h)
    have right := f.injective (congrArg (fun t => t.val.2) h)
    exact missing (left ▸ right ▸ p.property)

private lemma unavoidable (classified : type_of% @OMA.S_mo_334039.main) {V : Type}
    {H : SimpleGraph V} {x y : V} (config : IsConfiguration H x y) : Contains H x y := by
  classical
  by_cases minimal : IsFundamental H x y
  · obtain ⟨e,ex,ey⟩ := classified V H x y minimal
    exact ⟨e.toEquiv.toEmbedding,ex,ey,fun _ _ h => e.map_adj_iff.mpr h⟩
  obtain ⟨W,K,u,v,f,hk,fx,fy,map,proper⟩ := not_not.mp (fun h => minimal ⟨config,h⟩)
  obtain ⟨g,g0,g1,gm⟩ := unavoidable classified hk
  exact ⟨g.trans f,(congrArg f g0).trans fx,(congrArg f g1).trans fy,fun a b edge => map _ _ (gm a b edge)⟩
termination_by orderSize H
decreasing_by
  obtain ⟨n,T,r,d,_,_,e,_,_⟩ := config
  let _ : Finite V := Finite.of_injective e e.injective
  exact size_decreases H K f map proper

-- Exhibit a proper coloring with equal colors at the two roots.
private def witnessColor : Fin 20 → Fin 4 :=
  ![0,1,2,3,2,1,2,1,3,1,2,3,3,2,0,0,0,0,1,3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma coloring_witness : ∃ c : Fin 20 → Fin 4,
    (∀ i j, punctured.Adj i j → c i ≠ c j) ∧ c 0 = c 17 :=
  ⟨witnessColor, by decide, rfl⟩

private def rootX : region := ⟨0,(region_iff _).mpr (by decide)⟩
private def rootY : region := ⟨17,(region_iff _).mpr (by decide)⟩

-- From @Deldor14's mo-334039.R1 (Apache-2.0).
private instance decDiamond : DecidableRel birkhoffDiamond.Adj := fun i j => by
  unfold birkhoffDiamond
  rw [fromEdgeSet_adj]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  infer_instance

-- The only edges between the two root neighborhoods are 4--3 and 9--10.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma crossing : ∀ a : Fin 20, a.val < 18 → punctured.Adj 0 a →
    ∀ b : Fin 20, b.val < 18 → punctured.Adj 17 b → punctured.Adj a b →
    (a = 4 ∧ b = 3) ∨ (a = 9 ∧ b = 10) := by decide

private lemma no_fork : ∀ c, punctured.Adj 0 c → punctured.Adj 4 c →
    punctured.Adj 9 c → False := by decide

-- Only use injectivity and preservation of edges. Extra edges are allowed.
private lemma excludes_diamond : ¬ Contains (punctured.induce region) rootX rootY := by
  rintro ⟨f,hx,hy,preserve⟩
  have edge (i j : Fin 10) (h : birkhoffDiamond.Adj i j) :
      punctured.Adj (f i).val (f j).val := preserve i j h
  have atX (i : Fin 10) (h : birkhoffDiamond.Adj 0 i) :
      punctured.Adj 0 (f i).val := by
    have e := edge 0 i h
    rw [hx] at e
    exact e
  have cross (i j : Fin 10) (hi : birkhoffDiamond.Adj 0 i)
      (hj : birkhoffDiamond.Adj 1 j) (hij : birkhoffDiamond.Adj i j) :
      (f i).val = 4 ∨ (f i).val = 9 := by
    have e := edge 1 j hj
    rw [hy] at e
    exact (crossing _ ((region_iff _).mp (f i).property) (atX i hi)
      _ ((region_iff _).mp (f j).property) e (edge i j hij)).imp And.left And.left
  have h24 : (f 2).val ≠ (f 4).val :=
    fun h => (by decide : (2 : Fin 10) ≠ 4) (f.injective (Subtype.ext h))
  have h26 := edge 2 6 (by decide)
  have h46 := edge 4 6 (by decide)
  have impossible := no_fork _ (atX 6 (by decide))
  rcases cross 2 3 (by decide) (by decide) (by decide) with a|a <;>
    rcases cross 4 5 (by decide) (by decide) (by decide) with b|b
  · exact h24 (a.trans b.symm)
  · exact impossible (a ▸ h26) (b ▸ h46)
  · exact impossible (b ▸ h46) (a ▸ h26)
  · exact h24 (a.trans b.symm)

-- The witness rules out vacuous locking. No minimality promise is needed
-- for this particular 18-vertex configuration.
private theorem example_properties :
    (∃ c : Fin 20 → Fin 4, (∀ i j, punctured.Adj i j → c i ≠ c j) ∧ c 0 = c 17) ∧
    IsConfiguration (punctured.induce region) rootX rootY ∧
    ¬ Contains (punctured.induce region) rootX rootY :=
  ⟨coloring_witness,
    ⟨20, T, sphere, dart, by decide, finite_locked, SimpleGraph.Iso.refl, rfl, rfl⟩,
    excludes_diamond⟩

end D20

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334039.main) := by
  intro classified
  obtain ⟨_, config, absent⟩ := D20.example_properties
  exact absent (D20.unavoidable classified config)
