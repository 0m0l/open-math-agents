import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

/-!
# Strong edge-colouring for maximum degree two and three

Greedy colouring settles degree two and reduces degree three to connected
cubic graphs. For these, colour the edges outside a shortest cycle first.
Rim edges retain six colours and spokes retain four. The short-cycle
arguments use Hall's theorem and finite polynomial certificates. On long
cycles the coefficient calculation uses a cyclic transfer matrix.

References: Horák, Qing and Trotter, *Induced matchings in cubic graphs*
(1993), and Lužar, Mačajová, Soták and Švecová, *List strong and list
normal edge-coloring of (sub)cubic graphs*, arXiv:2410.01049.
-/

section
open OMA.S_opg_strong_edge_colouring_conjecture

namespace StrongEdgeWork

variable {V : Type*}

/-- Distinct edges conflict when two endpoints coincide or are adjacent. -/
def Conflict (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  e ≠ f ∧ ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

theorem conflict_symm (G : SimpleGraph V) {e f : Sym2 V} (h : Conflict G e f) :
    Conflict G f e := by
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := h
  exact ⟨hne.symm, y, hy, x, hx, hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- Finite greedy colouring for a symmetric relation with bounded induced minimum degree. -/
theorem colourFinite {A : Type*} (R : A → A → Prop) [DecidableRel R] (S : Finset A)
    (k : ℕ) (hsymm : ∀ {x y}, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hsmall : ∀ T ⊆ S, T.Nonempty → ∃ e ∈ T, (T.filter (R e)).card ≤ k) :
    ∃ c : A → Fin (k+1), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨e, he, hd⟩ := hsmall S (by rfl) hn
    obtain ⟨c, hc⟩ := ih (S.erase e) (Finset.erase_ssubset he)
      (fun T hT => hsmall T (hT.trans (Finset.erase_subset _ _)))
    have hlt : ((S.filter (R e)).image c).card < (Finset.univ : Finset (Fin (k+1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans hd)
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have fresh (x : A) (hx : x ∈ S) (hr : R e x) : c x ≠ b := by
      intro h
      exact hb (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hr⟩, h⟩)
    refine ⟨fun x => if x = e then b else c x, ?_⟩
    intro x hx y hy hr
    by_cases hx' : x = e <;> by_cases hy' : y = e
    · subst x; subst y; exact (hirr e hr).elim
    · subst x; simpa [hy'] using (fresh y hy hr).symm
    · subst y; simpa [hx'] using fresh x hx (hsymm hr)
    · simpa [hx', hy'] using hc x (Finset.mem_erase.mpr ⟨hx', hx⟩)
        y (Finset.mem_erase.mpr ⟨hy', hy⟩) hr

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def side [DecidableEq V] (a b : V) : Finset (Sym2 V) :=
  ((G.neighborFinset a).erase b).biUnion (fun w => G.incidenceFinset w)

theorem side_card [DecidableEq V] {a b : V} (hab : G.Adj a b) :
    (side G a b).card ≤ (G.degree a - 1) * G.maxDegree := by
  simpa [side, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hab)] using
    Finset.card_biUnion_le_card_mul ((G.neighborFinset a).erase b) (fun w => G.incidenceFinset w)
      G.maxDegree (fun w _ => (G.card_incidenceFinset_eq_degree w).trans_le (G.degree_le_maxDegree w))

theorem side_of_incident [DecidableEq V] {a b : V} {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (ha : a ∈ f) (hne : s(a,b) ≠ f) : f ∈ side G a b := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ha
  have haw : G.Adj a w := hf
  exact Finset.mem_biUnion.mpr ⟨w,
    Finset.mem_erase.mpr ⟨fun h => hne (h ▸ rfl), (G.mem_neighborFinset _ _).mpr haw⟩,
    (G.mem_incidenceFinset _ _).mpr ⟨hf, Sym2.mem_mk_right _ _⟩⟩

theorem mem_sides [DecidableEq V] {a b : V} {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (hne : s(a,b) ≠ f) {y : V} (hy : y ∈ f) (hay : a = y ∨ G.Adj a y) :
    f ∈ side G a b ∪ side G b a := by
  rcases hay with rfl | hay
  · exact Finset.mem_union_left _ (side_of_incident G hf hy hne)
  by_cases hyb : y = b
  · subst y
    exact Finset.mem_union_right _ (side_of_incident G hf hy (Sym2.eq_swap.trans_ne hne))
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y,
    Finset.mem_erase.mpr ⟨hyb, (G.mem_neighborFinset _ _).mpr hay⟩,
    (G.mem_incidenceFinset _ _).mpr ⟨hf, hy⟩⟩)

/-- The bound counts edges even if several of them have the same colour. -/
theorem conflict_card [DecidableEq V] [DecidableRel (Conflict G)] {a b : V} (hab : G.Adj a b)
    (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) :
    (T.filter (Conflict G s(a,b))).card ≤ ((G.degree a - 1) + (G.degree b - 1)) * G.maxDegree := by
  have hsub : T.filter (Conflict G s(a,b)) ⊆ side G a b ∪ side G b a := by
    intro f hf
    obtain ⟨hf, hne, x, hx, y, hy, hxy⟩ := Finset.mem_filter.mp hf
    have hfe := G.mem_edgeFinset.mp (hT hf)
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact mem_sides G hfe hne hy hxy
    · rw [Finset.union_comm]
      exact mem_sides G hfe (Sym2.eq_swap.trans_ne hne) hy hxy
  rw [Nat.add_mul]
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add (side_card G hab) (side_card G hab.symm)

theorem degreeTwo (hΔ : G.maxDegree ≤ 2) :
    ∃ c : G.edgeSet → Fin 5, IsStrongEdgeColouring G c := by
  classical
  have hsmall (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) (hn : T.Nonempty) :
      ∃ e ∈ T, (T.filter (Conflict G e)).card ≤ 4 := by
    obtain ⟨e, he⟩ := hn
    refine ⟨e, he, ?_⟩
    induction e using Sym2.inductionOn with | _ a b
    have hab : G.Adj a b := G.mem_edgeFinset.mp (hT he)
    apply (conflict_card G hab T hT).trans
    have ha := (G.degree_le_maxDegree a).trans hΔ
    have hb := (G.degree_le_maxDegree b).trans hΔ
    exact (Nat.mul_le_mul (show (G.degree a - 1) + (G.degree b - 1) ≤ 2 by omega) hΔ)
  obtain ⟨c, hc⟩ := colourFinite (Conflict G) G.edgeFinset 4 (conflict_symm G)
    (fun _ h => h.1 rfl) hsmall
  refine ⟨fun e => c e.1, ?_⟩
  intro e f hne heq x hx y hy
  have nh : ¬ (x = y ∨ G.Adj x y) := fun h =>
    hc e.1 (G.mem_edgeFinset.mpr e.2) f.1 (G.mem_edgeFinset.mpr f.2)
      ⟨fun h => hne (Subtype.ext h), x, hx, y, hy, h⟩ heq
  exact not_or.mp nh

end StrongEdgeWork
end

section
open OMA.S_opg_strong_edge_colouring_conjecture

namespace StrongEdgeWork

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonempty induced subgraph of the conflict graph with minimum degree ten
can only meet components in which every vertex is cubic, and meets every vertex there. -/
theorem core_reachable [DecidableEq V] [DecidableRel (Conflict G)] (hΔ : G.maxDegree ≤ 3)
    (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset)
    (hcore : ∀ e ∈ T, 10 ≤ (T.filter (Conflict G e)).card)
    {u v : V} (hu : ∃ e ∈ T, u ∈ e) (huv : G.Reachable u v) :
    (∃ e ∈ T, v ∈ e) ∧ G.degree v = 3 := by
  classical
  let U (x : V) : Prop := ∃ e ∈ T, x ∈ e
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ U x ∧ U y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have dH (x : V) : H.degree x ≤ 3 :=
    (SimpleGraph.degree_le_of_le hHG).trans ((G.degree_le_maxDegree x).trans hΔ)
  have hmax := H.maxDegree_le_of_forall_degree_le 3 dH
  have hTH : T ⊆ H.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with | _ a b
    exact H.mem_edgeFinset.mpr
      (show H.Adj a b from ⟨G.mem_edgeFinset.mp (hT he),
        ⟨_, he, Sym2.mem_mk_left _ _⟩, ⟨_, he, Sym2.mem_mk_right _ _⟩⟩)
  have lower (x : V) (hx : U x) : 3 ≤ H.degree x := by
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    have hxy : H.Adj x y := H.mem_edgeFinset.mp (hTH he)
    have hsub : T.filter (Conflict G s(x,y)) ⊆ T.filter (Conflict H s(x,y)) := by
      intro f hf
      obtain ⟨hf, hne, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hf, hne, a, ha, b, hb, hab.imp_right ?_⟩
      intro hab
      exact ⟨hab, ⟨_, he, ha⟩, ⟨_, hf, hb⟩⟩
    have hbound := (hcore _ he).trans ((Finset.card_le_card hsub).trans (conflict_card H hxy T hTH))
    by_contra! hlow
    have hsum : (H.degree x - 1) + (H.degree y - 1) ≤ 3 := by have := dH y; omega
    have := Nat.mul_le_mul hsum hmax
    omega
  have close (x : V) (hx : U x) {y : V} (hxy : G.Adj x y) : U y := by
    have hsub : H.neighborFinset x ⊆ G.neighborFinset x := fun y hy =>
      (G.mem_neighborFinset _ _).mpr (hHG ((H.mem_neighborFinset _ _).mp hy))
    have heq := Finset.eq_of_subset_of_card_le hsub (show G.degree x ≤ H.degree x from
      ((G.degree_le_maxDegree x).trans hΔ).trans (lower x hx))
    have hy : y ∈ H.neighborFinset x := heq ▸ (G.mem_neighborFinset _ _).mpr hxy
    exact ((H.mem_neighborFinset _ _).mp hy).2.2
  have hv : U v := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => exact hu
    | tail _ h ih => exact close _ ih h
  exact ⟨hv, Nat.le_antisymm ((G.degree_le_maxDegree v).trans hΔ)
    ((lower v hv).trans (SimpleGraph.degree_le_of_le hHG))⟩

/-- A finite subcubic graph is strongly ten-edge-colourable if each connected component
contains a vertex of degree at most two. -/
theorem subcubicOfDeficient (hΔ : G.maxDegree ≤ 3)
    (hd : ∀ u : V, ∃ v : V, G.Reachable u v ∧ G.degree v ≤ 2) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  have hsmall (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) (hn : T.Nonempty) :
      ∃ e ∈ T, (T.filter (Conflict G e)).card ≤ 9 := by
    by_contra! hcore
    obtain ⟨e, he⟩ := hn
    induction e using Sym2.inductionOn with | _ a b
    obtain ⟨v, hv, hv'⟩ := hd a
    have h3 := (core_reachable G hΔ T hT hcore ⟨_, he, Sym2.mem_mk_left _ _⟩ hv).2
    omega
  obtain ⟨c, hc⟩ := colourFinite (Conflict G) G.edgeFinset 9 (conflict_symm G)
    (fun _ h => h.1 rfl) hsmall
  refine ⟨fun e => c e.1, ?_⟩
  intro e f hne heq x hx y hy
  apply not_or.mp
  intro h
  exact hc e.1 (G.mem_edgeFinset.mpr e.2) f.1 (G.mem_edgeFinset.mpr f.2)
    ⟨fun h => hne (Subtype.ext h), x, hx, y, hy, h⟩ heq

end StrongEdgeWork
end

section
open OMA.S_opg_strong_edge_colouring_conjecture

namespace StrongEdgeWork

variable {V : Type*} (G : SimpleGraph V)

/-- Glue strong edge colourings of components, reusing the same palette. -/
theorem ofComponents {m : ℕ} (hc : ∀ C : G.ConnectedComponent,
    ∃ c : C.toSimpleGraph.edgeSet → Fin m, IsStrongEdgeColouring C.toSimpleGraph c) :
    ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c := by
  classical
  choose cc good using hc
  let incl (C : G.ConnectedComponent) := C.toSimpleGraph_hom.mapEdgeSet
  have covers (e : G.edgeSet) : ∃ C, ∃ f, incl C f = e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with | _ a b
    let C := G.connectedComponentMk a
    have hab : G.Adj a b := he
    let x : C := ⟨a, rfl⟩
    let y : C := ⟨b, C.mem_supp_of_adj_mem_supp (show a ∈ C from rfl) hab⟩
    exact ⟨C, ⟨s(x,y), show C.toSimpleGraph.Adj x y from hab⟩, rfl⟩
  choose owner lift lift_spec using covers
  have good' (C D : G.ConnectedComponent) (e : C.toSimpleGraph.edgeSet)
      (f : D.toSimpleGraph.edgeSet) (hef : incl C e ≠ incl D f) (hcol : cc C e = cc D f)
      (x : V) (hx : x ∈ (incl C e).1) (y : V) (hy : y ∈ (incl D f).1) :
      x ≠ y ∧ ¬G.Adj x y := by
    obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.mp hy
    by_cases hCD : C = D
    · subst D
      have h := good C e f (fun h => hef (congrArg (incl C) h)) hcol x' hx' y' hy'
      exact ⟨fun h' => h.1 (Subtype.ext h'), h.2⟩
    · have hC : G.connectedComponentMk x'.val = C := x'.2
      have hD : G.connectedComponentMk y'.val = D := y'.2
      refine ⟨fun h => hCD (hC.symm.trans ((congrArg G.connectedComponentMk h).trans hD)), ?_⟩
      intro h
      exact hCD (hC.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).trans hD))
  refine ⟨fun e => cc (owner e) (lift e), ?_⟩
  intro e f hne hcol x hx y hy
  exact good' (owner e) (owner f) (lift e) (lift f) (by rwa [lift_spec, lift_spec])
    hcol x (by rwa [lift_spec]) y (by rwa [lift_spec])

variable [Fintype V] [DecidableRel G.Adj]

theorem component_degree (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj]
    (v : C) : C.toSimpleGraph.degree v = G.degree v := by
  classical
  have hsub : G.neighborSet v.val ⊆ C.supp := fun y hy => C.mem_supp_of_adj_mem_supp v.2 hy
  convert! SimpleGraph.degree_induce_of_neighborSet_subset hsub using 2

/-- It suffices to strongly colour connected cubic graphs. -/
theorem subcubicOfCubic (hΔ : G.maxDegree ≤ 3)
    (hcubic : ∀ C : G.ConnectedComponent, (∀ v : C, G.degree v.val = 3) →
      ∃ c : C.toSimpleGraph.edgeSet → Fin 10, IsStrongEdgeColouring C.toSimpleGraph c) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  apply ofComponents G
  intro C
  by_cases hC : ∀ v : C, G.degree v.val = 3
  · exact hcubic C hC
  push Not at hC
  obtain ⟨v, hv⟩ := hC
  have hbound (x : C) : C.toSimpleGraph.degree x ≤ 3 := by
    rw [component_degree]
    exact (G.degree_le_maxDegree x.val).trans hΔ
  apply subcubicOfDeficient C.toSimpleGraph (C.toSimpleGraph.maxDegree_le_of_forall_degree_le 3 hbound)
  intro x
  refine ⟨v, C.connected_toSimpleGraph x v, ?_⟩
  have := hbound v
  rw [component_degree] at *
  omega

end StrongEdgeWork
end

section
namespace StrongEdgeWork
open OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An edge on a triangle has at most nine conflicting edges in a subcubic graph. -/
theorem triangle_bound [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) :
    (T.filter (Conflict G s(a,b))).card ≤ 9 := by
  let A := (G.neighborFinset a).erase b
  let B := (G.neighborFinset b).erase a
  have ha : A.card ≤ 2 := by
    have := (G.degree_le_maxDegree a).trans hΔ
    simp [A, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hab)]
    omega
  have hb : B.card ≤ 2 := by
    have := (G.degree_le_maxDegree b).trans hΔ
    simp [B, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hab.symm)]
    omega
  have hc : c ∈ A ∩ B := by simp [A, B, hca.ne, hca.symm, hbc]
  have hinter : 1 ≤ (A ∩ B).card := Finset.one_le_card.mpr ⟨c,hc⟩
  have hu : (A ∪ B).card ≤ 3 := by
    have := Finset.card_union_add_card_inter A B
    omega
  have hsubset : T.filter (Conflict G s(a,b)) ⊆
      (A ∪ B).biUnion (fun x => G.incidenceFinset x) := by
    intro f hf
    obtain ⟨ht, hne, x, hx, y, hy, hxy⟩ := Finset.mem_filter.mp hf
    have he := G.mem_edgeFinset.mp (hT ht)
    have hs : f ∈ side G a b ∪ side G b a := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact mem_sides G he hne hy hxy
      · rw [Finset.union_comm]
        exact mem_sides G he (Sym2.eq_swap.trans_ne hne) hy hxy
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨z,hz,hf⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_union_left _ hz,hf⟩
    · obtain ⟨z,hz,hf⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_union_right _ hz,hf⟩
  exact (Finset.card_le_card hsubset).trans <|
    (Finset.card_biUnion_le_card_mul _ _ 3 (fun z _ =>
      (G.card_incidenceFinset_eq_degree z).le.trans ((G.degree_le_maxDegree z).trans hΔ))).trans
      (Nat.mul_le_mul_right 3 hu)

/-- A set with at least ten conflicting neighbours per edge misses every vertex of a triangle. -/
theorem triangle_missed [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset)
    (hcore : ∀ e ∈ T, 10 ≤ (T.filter (Conflict G e)).card) :
    ∀ e ∈ T, a ∉ e := by
  have ex {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
      s(x,y) ∉ T := fun h => by
    have := hcore _ h
    have := triangle_bound G hΔ hxy hyz hzx T hT
    omega
  intro e he hae
  obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp hae
  have had : G.Adj a d := G.mem_edgeFinset.mp (hT he)
  have hnab := ex hab hbc hca
  have hnbc := ex hbc hca hab
  have hnca := ex hca hab hbc
  let F : Finset (Sym2 V) := {s(a,b),s(b,c),s(c,a)}
  have nF : ∀ f ∈ F, f ∉ T := by simpa [F] using And.intro hnab (And.intro hnbc hnca)
  have hcF : F.card = 3 := by
    simp [F, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm]
  have hsub : F ⊆ G.edgeFinset.filter (Conflict G s(a,d)) := by
    intro f hf
    have hne : s(a,d) ≠ f := fun h => nF _ hf (h ▸ he)
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hab,
        hne,a,Sym2.mem_mk_left _ _,a,Sym2.mem_mk_left _ _,Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hbc,
        hne,a,Sym2.mem_mk_left _ _,b,Sym2.mem_mk_left _ _,Or.inr hab⟩
    · exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hca,
        hne,a,Sym2.mem_mk_left _ _,a,Sym2.mem_mk_right _ _,Or.inl rfl⟩
  let P := T.filter (Conflict G s(a,d))
  let U := G.edgeFinset.filter (Conflict G s(a,d))
  have hcard : (P ∪ F).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset_filter _ hT) hsub)
  have hd : Disjoint P F := Finset.disjoint_left.mpr fun f hp hf =>
    nF f hf (Finset.mem_filter.mp hp).1
  rw [Finset.card_union_of_disjoint hd, hcF] at hcard
  have ha := (G.degree_le_maxDegree a).trans hΔ
  have hd' := (G.degree_le_maxDegree d).trans hΔ
  have hU : U.card ≤ 12 := (conflict_card G had G.edgeFinset (by rfl)).trans
    (Nat.mul_le_mul (by omega : (G.degree a - 1) + (G.degree d - 1) ≤ 4) hΔ)
  have hP : 10 ≤ P.card := hcore _ he
  omega

/-- A triangle anywhere in a connected subcubic graph suffices for greedy ten-colouring. -/
theorem subcubicOfTriangle (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ colour : G.edgeSet → Fin 10, IsStrongEdgeColouring G colour := by
  classical
  have hsmall (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) (hn : T.Nonempty) :
      ∃ e ∈ T, (T.filter (Conflict G e)).card ≤ 9 := by
    by_contra! hcore
    obtain ⟨e,he⟩ := hn
    induction e using Sym2.inductionOn with | _ u v
    obtain ⟨f,hf,ha⟩ := (core_reachable G hΔ T hT hcore
      ⟨_,he,Sym2.mem_mk_left _ _⟩ (hconn u a)).1
    exact triangle_missed G hΔ hab hbc hca T hT hcore f hf ha
  obtain ⟨colour,hcolour⟩ := colourFinite (Conflict G) G.edgeFinset 9 (conflict_symm G)
    (fun _ h => h.1 rfl) hsmall
  refine ⟨fun e => colour e.val, ?_⟩
  intro e f hne heq x hx y hy
  apply not_or.mp
  intro h
  exact hcolour _ (G.mem_edgeFinset.mpr e.property) _ (G.mem_edgeFinset.mpr f.property)
    ⟨fun hef => hne (Subtype.ext hef),x,hx,y,hy,h⟩ heq

end StrongEdgeWork
end

section
open OMA.S_opg_strong_edge_colouring_conjecture

namespace StrongEdgeWork

/-- The remaining case of H1 is connected, cubic and triangle-free. -/
theorem h1_of_triangleFreeCubic
    (hcubic : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v = 3) →
      (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
      ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c) :
    OMA.R_opg_strong_edge_colouring_conjecture_R1.H1 := by
  classical
  intro V _ G _ hlo hhi
  rcases (show G.maxDegree = 2 ∨ G.maxDegree = 3 by omega) with h | h
  · obtain ⟨c, hc⟩ := degreeTwo G h.le
    exact ⟨5,c,hc, fun _ => by rw [h]; decide, fun ho => (by rw [h] at ho; exact (show ¬ Odd 2 by decide) ho : False).elim⟩
  · have hcol : ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
      apply subcubicOfCubic G hhi
      intro C hdeg
      have hreg (v : C) : C.toSimpleGraph.degree v = 3 := (component_degree G C v).trans (hdeg v)
      by_cases ht : ∀ a b c, C.toSimpleGraph.Adj a b → C.toSimpleGraph.Adj b c → ¬ C.toSimpleGraph.Adj c a
      · exact hcubic _ _ C.connected_toSimpleGraph hreg ht
      push Not at ht
      obtain ⟨a,b,c,hab,hbc,hca⟩ := ht
      exact subcubicOfTriangle _ (C.toSimpleGraph.maxDegree_le_of_forall_degree_le 3 (fun v => (hreg v).le))
        C.connected_toSimpleGraph.preconnected hab hbc hca
    obtain ⟨c,hc⟩ := hcol
    exact ⟨10,c,hc,fun _ => by rw [h]; decide,fun _ => by rw [h]; decide⟩

end StrongEdgeWork
end

section
namespace StrongEdgeWork

open OMA.S_opg_strong_edge_colouring_conjecture

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Greedily colour any family of edges avoiding one vertex of a connected subcubic graph,
retaining all conflicts of the original graph. -/
theorem colourOutside [DecidableEq V] (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected)
    (O : Finset (Sym2 V)) (hO : O ⊆ G.edgeFinset) {v : V} (hv : ∀ e ∈ O, v ∉ e) :
    ∃ c : Sym2 V → Fin 10, ∀ e ∈ O, ∀ f ∈ O, Conflict G e f → c e ≠ c f := by
  classical
  apply colourFinite (Conflict G) O 9 (conflict_symm G) (fun _ h => h.1 rfl)
  intro T hT hne
  by_contra! hcore
  obtain ⟨e,he⟩ := hne
  induction e using Sym2.inductionOn with | _ a b
  obtain ⟨f,hf,hvf⟩ := (core_reachable G hΔ T (hT.trans hO) hcore
    ⟨_,he,Sym2.mem_mk_left _ _⟩ (hconn a v)).1
  exact hv f (hT hf) hvf

/-- The incident outside edges at a vertex adjacent to the deleted set number at most two. -/
theorem boundary_incidence [DecidableEq V] (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)}
    {a p : V} (hap : G.Adj a p) (havoid : ∀ f ∈ O, a ∉ f) :
    (O ∩ G.incidenceFinset p).card ≤ 2 := by
  have hedge : s(a,p) ∈ G.incidenceFinset p :=
    (G.mem_incidenceFinset _ _).mpr ((G.mk'_mem_incidenceSet_right_iff).mpr hap)
  have hsub : O ∩ G.incidenceFinset p ⊆ (G.incidenceFinset p).erase s(a,p) := by
    intro f hfilt
    obtain ⟨ho, hi⟩ := Finset.mem_inter.mp hfilt
    exact Finset.mem_erase.mpr ⟨fun h => havoid _ ho (h ▸ Sym2.mem_mk_left _ _),hi⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hedge, G.card_incidenceFinset_eq_degree] at h
  have := (G.degree_le_maxDegree p).trans hΔ
  omega

/-- On a cycle with one external neighbour per vertex, a rim edge sees at most four
outside edges. The two external neighbours may coincide. -/
theorem rim_forbidden [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)} (hO : O ⊆ G.edgeFinset)
    {a b p q : V} (hap : G.Adj a p) (hbq : G.Adj b q)
    (ha : ∀ f ∈ O, a ∉ f) (hb : ∀ f ∈ O, b ∉ f)
    (hpa : ∀ f ∈ O, ∀ y ∈ f, G.Adj a y → y = p)
    (hqb : ∀ f ∈ O, ∀ y ∈ f, G.Adj b y → y = q) :
    (O.filter (Conflict G s(a,b))).card ≤ 4 := by
  have hsub : O.filter (Conflict G s(a,b)) ⊆
      (O ∩ G.incidenceFinset p) ∪ (O ∩ G.incidenceFinset q) := by
    intro f hfilt
    obtain ⟨hf, _, x, hx, y, hy, hxy⟩ := Finset.mem_filter.mp hfilt
    have inc (z : V) (h : y = z) : f ∈ O ∩ G.incidenceFinset z :=
      Finset.mem_inter.mpr ⟨hf, (G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp (hO hf), h ▸ hy⟩⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_union_left _ (inc _ (hpa f hf y hy (hxy.resolve_left (fun h => ha f hf (h ▸ hy)))))
    · exact Finset.mem_union_right _ (inc _ (hqb f hf y hy (hxy.resolve_left (fun h => hb f hf (h ▸ hy)))))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (boundary_incidence G hΔ hap ha) (boundary_incidence G hΔ hbq hb)))

/-- A spoke sees at most six outside edges. -/
theorem spoke_forbidden [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)} (hO : O ⊆ G.edgeFinset)
    {a p : V} (hap : G.Adj a p) (ha : ∀ f ∈ O, a ∉ f)
    (hpa : ∀ f ∈ O, ∀ y ∈ f, G.Adj a y → y = p) :
    (O.filter (Conflict G s(a,p))).card ≤ 6 := by
  have hsub : O.filter (Conflict G s(a,p)) ⊆ side G p a := by
    intro f hfilt
    obtain ⟨hf, hne, x, hx, y, hy, hxy⟩ := Finset.mem_filter.mp hfilt
    have hfe := G.mem_edgeFinset.mp (hO hf)
    have inc : p ∈ f → f ∈ side G p a := fun hp =>
      side_of_incident G hfe hp (Sym2.eq_swap.trans_ne hne)
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · have h' := hpa f hf y hy (hxy.resolve_left (fun h => ha f hf (h ▸ hy)))
      exact inc (h' ▸ hy)
    · rcases hxy with rfl | hpy
      · exact inc hy
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_erase.mpr
          ⟨fun h => ha f hf (h ▸ hy), (G.mem_neighborFinset _ _).mpr hpy⟩,
          (G.mem_incidenceFinset _ _).mpr ⟨hfe,hy⟩⟩
  have := (G.degree_le_maxDegree p).trans hΔ
  exact (Finset.card_le_card hsub).trans ((side_card G hap.symm).trans
    (Nat.mul_le_mul (by omega : G.degree p - 1 ≤ 2) hΔ))

/-- Glue a list colouring of the remaining edges to a fixed outside colouring. -/
theorem extendLists [DecidableEq V] [DecidableRel (Conflict G)] {m : ℕ}
    (O : Finset (Sym2 V)) (c d : Sym2 V → Fin m)
    (hc : ∀ e ∈ O, ∀ f ∈ O, Conflict G e f → c e ≠ c f)
    (hd : ∀ e ∈ G.edgeFinset \ O, ∀ f ∈ G.edgeFinset \ O, Conflict G e f → d e ≠ d f)
    (hl : ∀ e ∈ G.edgeFinset \ O, d e ∉ (O.filter (Conflict G e)).image c) :
    ∃ colour : G.edgeSet → Fin m, IsStrongEdgeColouring G colour := by
  refine ⟨fun e => if e.val ∈ O then c e.val else d e.val, ?_⟩
  intro e f hne hcol x hx y hy
  apply not_or.mp
  intro h
  have hR : Conflict G e.val f.val := ⟨fun h' => hne (Subtype.ext h'),x,hx,y,hy,h⟩
  have across {a b : Sym2 V} (ha : a ∈ G.edgeFinset \ O) (hb : b ∈ O) (hr : Conflict G a b) :
      d a ≠ c b := fun h' => hl a ha (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hr⟩,h'.symm⟩)
  by_cases hei : e.val ∈ O <;> by_cases hfi : f.val ∈ O
  · exact hc _ hei _ hfi hR (by simpa [hei,hfi] using hcol)
  · exact across (Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr f.property,hfi⟩) hei
      (conflict_symm G hR) (by simpa [hei,hfi] using hcol.symm)
  · exact across (Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e.property,hei⟩) hfi hR
      (by simpa [hei,hfi] using hcol)
  · exact hd _ (Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e.property,hei⟩)
      _ (Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr f.property,hfi⟩) hR
      (by simpa [hei,hfi] using hcol)

end StrongEdgeWork
end

section
namespace StrongEdgeWork

variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The partial colouring outside the rim, and the colours available to each missing edge. -/
theorem rimLists [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected)
    (v p : I → V) (hp : ∀ i, G.Adj (v i) (p i))
    (hthird : ∀ i y, G.Adj (v i) y → (∃ j, v j = y) ∨ y = p i) :
    ∃ (O : Finset (Sym2 V)) (c : Sym2 V → Fin 10) (L : Sym2 V → Finset (Fin 10)),
      (∀ e, e ∈ O ↔ e ∈ G.edgeFinset ∧ ∀ i, v i ∉ e) ∧
      (∀ e ∈ O, ∀ f ∈ O, Conflict G e f → c e ≠ c f) ∧
      (∀ e, L e = Finset.univ \ (O.filter (Conflict G e)).image c) ∧
      (∀ i j, 6 ≤ (L s(v i,v j)).card) ∧ (∀ i, 4 ≤ (L s(v i,p i)).card) := by
  classical
  let O := G.edgeFinset.filter (fun e => ∀ i, v i ∉ e)
  have horig : O ⊆ G.edgeFinset := Finset.filter_subset _ _
  have avoid i (f : Sym2 V) (hf : f ∈ O) : v i ∉ f := (Finset.mem_filter.mp hf).2 i
  have outside i (f : Sym2 V) (hf : f ∈ O) (y : V) (hy : y ∈ f) (hiy : G.Adj (v i) y) :
      y = p i := by
    obtain ⟨j,rfl⟩ | h := hthird i y hiy
    · exact (avoid j f hf hy).elim
    · exact h
  obtain ⟨c,hc⟩ := colourOutside G hΔ hconn O horig (avoid (Classical.arbitrary I))
  let L := fun e => Finset.univ \ (O.filter (Conflict G e)).image c
  have lower (e : Sym2 V) (k : ℕ) (h : (O.filter (Conflict G e)).card ≤ k) :
      10 - k ≤ (L e).card := by
    have h' := (Finset.card_image_le (s := O.filter (Conflict G e)) (f := c)).trans h
    simpa [L, Finset.card_sdiff_of_subset] using (Nat.sub_le_sub_left h' 10)
  exact ⟨O,c,L, fun _ => Finset.mem_filter, hc,fun _ => rfl,
    fun i j => lower _ 4 (rim_forbidden G hΔ horig (hp i) (hp j) (avoid i) (avoid j) (outside i) (outside j)),
    fun i => lower _ 6 (spoke_forbidden G hΔ horig (hp i) (avoid i) (outside i))⟩

end StrongEdgeWork
end

section
open SimpleGraph SimpleGraph.Walk

namespace StrongEdgeWork

variable {V : Type*} {G : SimpleGraph V}

/-- The short arc of a cycle between two distinct vertices. -/
private theorem shortArc {o x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ 2*p.length ≤ c.length ∧ p.support ⊆ c.support := by
  classical
  let w := c.rotate x hx
  have hw : w.IsCycle := hc.rotate hx
  have hy' : y ∈ w.support := (c.mem_support_rotate_iff x hx).mpr hy
  let a := w.takeUntil y hy'
  let b := w.dropUntil y hy'
  have eq : a.append b = w := w.take_spec hy'
  have hlen : a.length + b.length = c.length := by
    rw [← Walk.length_append, eq, Walk.length_rotate]
  have sub : w.support ⊆ c.support := fun _ h => (c.mem_support_rotate_iff x hx).mp h
  by_cases h : a.length ≤ b.length
  · exact ⟨a, hw.isPath_takeUntil hy', by omega,
      fun _ h => sub ((w.support_takeUntil_prefix_support hy').sublist.subset h)⟩
  · have hb : b.IsPath := (eq.symm ▸ hw).isPath_of_append_right (Walk.not_nil_of_ne hne)
    refine ⟨b.reverse, hb.reverse, by simp only [Walk.length_reverse]; omega, ?_⟩
    intro v hv
    exact sub ((w.support_dropUntil_suffix_support hy').sublist.subset (by simpa using hv))

/-- An edge closing a path of length at least two gives a cycle. -/
private theorem girthClose {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) (h : G.Adj x y) : G.girth ≤ p.length + 1 := by
  have hcyc : (p.cons h.symm).IsCycle := isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa using hp, by simp; omega⟩
  simpa using girth_le_length hcyc

/-- A detour of two or three edges outside a shortest cycle creates a shorter cycle
unless the girth is at most four or six, respectively. -/
private theorem detours {o x y : V} (c : G.Walk o o) (hc : c.IsCycle) (hg : c.length = G.girth)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y)
    {z t : V} (hz : z ∉ c.support) (ht : t ∉ c.support) (hxz : G.Adj x z) (hyt : G.Adj y t) :
    (z = t → G.girth ≤ 4) ∧ (G.Adj z t → G.girth ≤ 6) := by
  obtain ⟨p,hp,hlen,hs⟩ := shortArc c hc hx hy hne
  have hq : (p.cons hxz.symm).IsPath := hp.cons (fun h => hz (hs h))
  have hpos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := p) hne)
  constructor
  · rintro rfl
    have := girthClose _ hq (by simp only [Walk.length_cons]; omega) hyt.symm
    simp only [Walk.length_cons] at this
    omega
  · intro hzt
    have hq' := hq.cons (show t ∉ (p.cons hxz.symm).support by
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hzt.ne.symm, fun h => ht (hs h)⟩) (h := hzt.symm)
    have := girthClose _ hq' (by simp) hyt.symm
    simp only [Walk.length_cons] at this
    omega

/-- In a shortest cycle an edge joining two support vertices lies on the cycle. -/
private theorem shortestChordless {o : V} (w : G.Walk o o) (hw : w.IsCycle)
    (hg : w.length = G.girth) {x y : V} (hx : x ∈ w.support) (hy : y ∈ w.support)
    (hxy : G.Adj x y) : s(x,y) ∈ w.edges := by
  classical
  by_contra hm
  let p := w.rotate x hx
  have hp := hw.rotate hx
  have hy' := (w.mem_support_rotate_iff x hx).mpr hy
  have hmiss : s(x,y) ∉ p.edges := fun he => hm ((w.rotate_edges x hx).mem_iff.mp he)
  have hg' : p.length = G.girth := by simpa [p] using hg
  change y ∈ p.support at hy'
  change p.IsCycle at hp
  clear_value p
  cases p with
  | nil => exact absurd hp (by simp)
  | cons ha q =>
    have hq := ((Walk.cons_isCycle_iff q ha).mp hp).1
    have hyq : y ∈ q.support := (List.mem_cons.mp hy').resolve_left hxy.ne.symm
    let b := q.dropUntil y hyq
    let a := q.takeUntil y hyq
    have hsplit : a.length + b.length = q.length := by
      rw [← Walk.length_append, q.take_spec hyq]
    have hpos : 0 < a.length := by
      by_contra! hl
      have he := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
      subst y
      exact hmiss List.mem_cons_self
    have hb := hq.dropUntil hyq
    have hcyc : (b.cons hxy).IsCycle := (Walk.cons_isCycle_iff _ _).mpr
      ⟨hb, fun h => hmiss (List.mem_cons_of_mem _ (q.edges_dropUntil_subset_edges hyq h))⟩
    have := girth_le_length hcyc
    simp only [Walk.length_cons] at hg' this
    omega

/-- A cubic nonempty graph admits a shortest induced cycle, indexed by the standard
cycle graph, with one off-cycle attachment at each vertex. At girth at least seven
the attachments are pairwise distinct and pairwise nonadjacent. -/
theorem shortestRim [Fintype V] [Nonempty V] [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) :
    ∃ k : ℕ, k + 3 = G.girth ∧ ∃ f : cycleGraph (k+3) ↪g G, ∃ s : Fin (k+3) → V,
      (∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f) ∧
      (5 ≤ G.girth → Function.Injective s) ∧
      (7 ≤ G.girth → ∀ i j, ¬G.Adj (s i) (s j)) := by
  classical
  have hac : ¬ G.IsAcyclic := by
    intro h
    obtain ⟨r⟩ := ‹Nonempty V›
    let C := G.connectedComponentMk r
    have hd (x : C) : C.toSimpleGraph.degree x = 3 := (component_degree G C x).trans (hdeg _)
    let v : C := ⟨r,rfl⟩
    have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by
      have hh := C.toSimpleGraph.degree_lt_card_verts v
      rw [hd] at hh
      omega)
    obtain ⟨u,hu⟩ := (h.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
    rw [hd] at hu
    contradiction
  obtain ⟨a,p,hp,hl⟩ := exists_girth_eq_length.mpr hac
  let k := G.girth - 3
  have hk : k+3 = G.girth := by have := three_le_girth hac; dsimp [k]; omega
  obtain ⟨F⟩ := (cycleGraph_isContained_iff (by omega : 2 < k+3)).mpr ⟨a,p,hp,hl.symm.trans hk.symm⟩
  let c := cycleGraph.cycle k
  let w := c.map F.toHom
  have hc : c.IsCycle := cycleGraph.isCycle_cycle
  have hw : w.IsCycle := hc.map F.injective
  have hg : w.length = G.girth := by simpa [w,c] using hk
  have hmem (i : Fin (k+3)) : F i ∈ w.support := by
    rw [show w.support = c.support.map F.toHom from Walk.support_map ..]
    apply List.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    have hi := c.getVert_mem_support (k+3-i.val)
    have he : c.getVert (k+3-i.val) = i := by
      apply Fin.ext
      rw [cycleGraph.getVert_cycle (by omega)]
      simp only
      rw [show k+3-(k+3-i.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    rwa [he] at hi
  have back {i j : Fin (k+3)} (h : G.Adj (F i) (F j)) : (cycleGraph (k+3)).Adj i j := by
    have he := shortestChordless w hw hg (hmem i) (hmem j) h
    change s(F i,F j) ∈ (c.map F.toHom).edges at he
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e, he, eq⟩ := he
    have hpair : e = s(i,j) := Sym2.map.injective F.injective eq
    exact c.adj_of_mem_edges (hpair ▸ he)
  let f : cycleGraph (k+3) ↪g G :=
    { toFun := F, inj' := F.injective, map_rel_iff' := ⟨back, F.toHom.map_adj⟩ }
  have out (i : Fin (k+3)) : ∃ y : V, G.Adj (f i) y ∧ y ∉ Set.range f := by
    by_contra! hb
    let N := (cycleGraph (k+3)).neighborFinset i
    have hsub : G.neighborFinset (f i) ⊆ N.image f := by
      intro y hy
      have ha := (G.mem_neighborFinset _ _).mp hy
      obtain ⟨j,rfl⟩ := hb y ha
      exact Finset.mem_image.mpr ⟨j,((cycleGraph _).mem_neighborFinset _ _).mpr (f.map_rel_iff.mp ha),rfl⟩
    have hcount := (Finset.card_le_card hsub).trans Finset.card_image_le
    change G.degree (f i) ≤ (cycleGraph (k+3)).degree i at hcount
    rw [hdeg,cycleGraph_degree_three_le] at hcount
    omega
  choose s hsa using out
  refine ⟨k,hk,f,s,hsa,?_,?_⟩
  all_goals
    have hd {i j : Fin (k+3)} (hne : i ≠ j) :=
      detours w hw hg (hmem i) (hmem j) (F.injective.ne hne)
        (z := s i) (t := s j)
        (fun h => (hsa i).2 (by rcases List.mem_map.mp (Walk.support_map .. ▸ h) with ⟨z,_,hz⟩; exact ⟨z,hz⟩))
        (fun h => (hsa j).2 (by rcases List.mem_map.mp (Walk.support_map .. ▸ h) with ⟨z,_,hz⟩; exact ⟨z,hz⟩))
        (hsa i).1 (hsa j).1
  · intro h5 i j he
    by_contra! hne
    have := (hd hne).1 he
    omega
  · intro h7 i j ha
    by_cases h : i = j
    · subst j; exact G.loopless.irrefl _ ha
    · have := (hd h).2 ha
      omega

/-- A cubic rim vertex has just one neighbour off the rim. -/
theorem thirdNeighbour [Fintype V] [DecidableRel G.Adj] {k : ℕ} (f : cycleGraph (k+3) ↪g G)
    (s : Fin (k+3) → V) (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (hd : ∀ i, G.degree (f i) = 3) :
    ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i := by
  classical
  intro i y hiy
  let A := ((cycleGraph (k+3)).neighborFinset i).image f
  have hsub : insert (s i) A ⊆ G.neighborFinset (f i) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hA
    · exact (G.mem_neighborFinset _ _).mpr (hs i).1
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hA
      exact (G.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr (((cycleGraph _).mem_neighborFinset _ _).mp hj))
  have hsize : A.card = 2 :=
    (Finset.card_image_of_injective _ f.injective).trans (@cycleGraph_degree_three_le k i)
  have hnot : s i ∉ A := by
    rintro hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    exact (hs i).2 ⟨j,hj⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_insert_of_notMem hnot,hsize,G.card_neighborFinset_eq_degree,hd])
  have hy : y ∈ insert (s i) A := heq ▸ (G.mem_neighborFinset _ _).mpr hiy
  rcases Finset.mem_insert.mp hy with hy | hy
  · exact Or.inr hy
  · obtain ⟨j,_,h⟩ := Finset.mem_image.mp hy
    exact Or.inl ⟨j,h⟩

end StrongEdgeWork
end

section
open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph

namespace StrongEdgeWork

/-- A false label denotes a rim vertex, a true label its outside neighbour.
The relations E and A bound equality and adjacency among the outside neighbours. -/
def indexNear {n : ℕ} (E A : Fin n → Fin n → Prop) : Fin n × Bool → Fin n × Bool → Prop
  | (i,false), (j,false) => i = j ∨ (cycleGraph n).Adj i j
  | (i,false), (j,true) => E i j
  | (i,true), (j,false) => E i j
  | (i,true), (j,true) => E i j ∨ A i j

instance {n : ℕ} (E A : Fin n → Fin n → Prop) [DecidableRel E] [DecidableRel A] :
    DecidableRel (indexNear E A) := fun ⟨_,b⟩ ⟨_,c⟩ => by
  cases b <;> cases c <;> unfold indexNear <;> infer_instance

/-- The end away from rim vertex i of a rim edge (false) or a spoke (true). -/
def otherIndex {n : ℕ} [NeZero n] : Fin n × Bool → Fin n × Bool
  | (i,false) => (i+1,false)
  | (i,true) => (i,true)

def IndexConflict {n : ℕ} [NeZero n] (E A : Fin n → Fin n → Prop) (i j : Fin n × Bool) : Prop :=
  i ≠ j ∧ (indexNear E A (i.1,false) (j.1,false) ∨
    indexNear E A (i.1,false) (otherIndex j) ∨
    indexNear E A (otherIndex i) (j.1,false) ∨ indexNear E A (otherIndex i) (otherIndex j))

instance {n : ℕ} [NeZero n] (E A : Fin n → Fin n → Prop) [DecidableRel E] [DecidableRel A] :
    DecidableRel (IndexConflict E A) := fun _ _ => by unfold IndexConflict; infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ} (f : cycleGraph (k+3) ↪g G) (s : Fin (k+3) → V)

def indexedVertex (i : Fin (k+3) × Bool) : V := if i.2 then s i.1 else f i.1

def indexedEdge (i : Fin (k+3) × Bool) : Sym2 V := s(f i.1, indexedVertex f s (otherIndex i))

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflict_index {E A : Fin (k+3) → Fin (k+3) → Prop}
    (heq : ∀ i j, s i = s j → E i j) (hadj : ∀ i j, G.Adj (s i) (s j) → A i j)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i)
    {i j : Fin (k+3) × Bool} (h : Conflict G (indexedEdge f s i) (indexedEdge f s j)) :
    IndexConflict E A i j := by
  have outside (i j : Fin (k+3)) (h : G.Adj (f i) (s j)) : s j = s i :=
    (ht i _ h).resolve_left (hs j).2
  have near (p q : Fin (k+3) × Bool) (hn : indexedVertex f s p = indexedVertex f s q ∨
      G.Adj (indexedVertex f s p) (indexedVertex f s q)) : indexNear E A p q := by
    obtain ⟨p,b⟩ := p
    obtain ⟨q,c⟩ := q
    cases b <;> cases c
    · exact hn.imp (fun h => f.injective h) f.map_rel_iff.mp
    · exact hn.elim (fun h => ((hs q).2 ⟨p,h⟩).elim) (fun h => heq p q (outside p q h).symm)
    · exact hn.elim (fun h => ((hs p).2 ⟨q,h.symm⟩).elim) (fun h => heq p q (outside q p h.symm))
    · exact hn.imp (heq p q) (hadj p q)
  obtain ⟨hne,x,hx,y,hy,hxy⟩ := h
  refine ⟨fun h => hne (congrArg (indexedEdge f s) h), ?_⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact Or.inl (near (i.1,false) (j.1,false) hxy)
  · exact Or.inr (Or.inl (near (i.1,false) (otherIndex j) hxy))
  · exact Or.inr (Or.inr (Or.inl (near (otherIndex i) (j.1,false) hxy)))
  · exact Or.inr (Or.inr (Or.inr (near (otherIndex i) (otherIndex j) hxy)))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem indexCover (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hr : ∃ i, f i ∈ e) :
    ∃ j, indexedEdge f s j = e := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hi
  have had : G.Adj (f i) y := he
  obtain ⟨j,rfl⟩ | rfl := ht i y had
  · have hcy : j ∈ (cycleGraph (k+3)).neighborSet i := f.map_rel_iff.mp had
    rw [cycleGraph_neighborSet] at hcy
    rcases hcy with h|h
    · subst j
      refine ⟨(i-1,false), ?_⟩
      change s(f (i-1),f (i-1+1)) = s(f i,f (i-1))
      rw [sub_add_cancel, Sym2.eq_swap]
    · exact ⟨(i,false), h ▸ rfl⟩
  · exact ⟨(i,true),rfl⟩

/-- Convert any solution for the actual boundary lists into a global strong colouring. -/
theorem colourRimOfLists [DecidableEq V] [DecidableRel (Conflict G)]
    {E A : Fin (k+3) → Fin (k+3) → Prop}
    (heq : ∀ i j, s i = s j → E i j) (hadj : ∀ i j, G.Adj (s i) (s j) → A i j)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i)
    {O : Finset (Sym2 V)} {c : Sym2 V → Fin 10}
    (ho : ∀ e, e ∈ O ↔ e ∈ G.edgeFinset ∧ ∀ i, f i ∉ e)
    (hc : ∀ e ∈ O, ∀ g ∈ O, Conflict G e g → c e ≠ c g)
    (d : Fin (k+3) × Bool → Fin 10)
    (hd : ∀ i j, IndexConflict E A i j → d i ≠ d j)
    (hl : ∀ i, d i ∉ (O.filter (Conflict G (indexedEdge f s i))).image c) :
    ∃ colour : G.edgeSet → Fin 10, IsStrongEdgeColouring G colour := by
  classical
  have lift (e) (h : e ∈ G.edgeFinset \ O) : ∃ i, indexedEdge f s i = e := by
    obtain ⟨he,hO⟩ := Finset.mem_sdiff.mp h
    apply indexCover f s ht (G.mem_edgeFinset.mp he)
    by_contra! hn
    exact hO ((ho e).mpr ⟨he,hn⟩)
  let idx (e : Sym2 V) := if h : e ∈ G.edgeFinset \ O then (lift e h).choose else (0,false)
  have hi (e) (h : e ∈ G.edgeFinset \ O) : indexedEdge f s (idx e) = e := by
    simpa only [idx,dif_pos h] using (lift e h).choose_spec
  apply extendLists G O c (fun e => d (idx e)) hc
  · intro e he g hg h
    apply hd
    apply conflict_index f s heq hadj hs ht
    rwa [hi e he, hi g hg]
  · intro e he
    simpa [hi e he] using hl (idx e)

/-- A list-colouring theorem on the ring and spokes with list sizes six and four
suffices for a strong ten-colouring of the original graph. -/
theorem colourRim (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected)
    {E A : Fin (k+3) → Fin (k+3) → Prop}
    (heq : ∀ i j, s i = s j → E i j) (hadj : ∀ i j, G.Adj (s i) (s j) → A i j)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i)
    (solver : ∀ L : Fin (k+3) × Bool → Finset (Fin 10),
      (∀ i, 6 ≤ (L (i,false)).card) → (∀ i, 4 ≤ (L (i,true)).card) →
      ∃ d : Fin (k+3) × Bool → Fin 10, (∀ i, d i ∈ L i) ∧ ∀ i j, IndexConflict E A i j → d i ≠ d j) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  obtain ⟨O,c,L,ho,hc,hL,hr,hp⟩ := rimLists G hΔ hconn f s (fun i => (hs i).1) ht
  obtain ⟨d,hmem,hd⟩ := solver (fun i => L (indexedEdge f s i)) (fun i => hr i (i+1)) hp
  apply colourRimOfLists f s heq hadj hs ht ho hc d hd
  intro i
  have := hmem i
  rw [hL] at this
  exact (Finset.mem_sdiff.mp this).2

end StrongEdgeWork
end

section
namespace OMA.StrongSquare

/-- Parts of the local conflict graph. The first and second spokes are opposite,
as are the third and fourth spokes. The four remaining edges lie on the square. -/
def part (i : Fin 8) : ℕ := if i < 4 then i.val / 2 else i.val

private def masks : Finset (Finset (Fin 8)) :=
  {Finset.univ, {2,3,4,5,6,7}, {0,1,4,5,6,7}, {4,5,6,7}}

private def need (s : Finset (Fin 8)) (i : Fin 8) : ℕ :=
  s.card / 2 + if i < 4 then 0 else 2

set_option maxRecDepth 8000 in
private theorem shrink :
    ∀ s ∈ masks, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → part i = part j →
      let u := (s.erase i).erase j
      u ∈ masks ∧ ∀ a ∈ u, need u a + 1 ≤ need s a := by
  intro s hs
  simp only [masks, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8000 in
private theorem mask_facts : ∀ s ∈ masks,
    (s.filter (fun i => i < 4)).card ≤ s.card / 2 ∧
    (s.image part).card ≤ s.card / 2 + 2 ∧ s.card ≤ s.card / 2 + s.card / 2 := by
  intro s hs
  simp only [masks, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

private theorem bounds :
    ∀ s ∈ masks, ∀ t ∈ s.powerset, t.Nonempty →
      (∃ i ∈ t, t.card ≤ need s i) ∨
      (∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ part i = part j ∧ t.card ≤ need s i + need s j) := by
  intro s hs t ht hn
  have hts := Finset.mem_powerset.mp ht
  obtain ⟨hlow, him, heven⟩ := mask_facts s hs
  by_cases hhigh : ∃ i ∈ t, ¬ i < 4
  · obtain ⟨a, ha, ha4⟩ := hhigh
    by_cases dup : ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ part i = part j
    · obtain ⟨i, hi, j, hj, hij, hp⟩ := dup
      right
      refine ⟨i, hi, j, hj, hij, hp, ?_⟩
      have hc := Finset.card_le_card hts
      unfold need
      omega
    · left
      refine ⟨a,ha,?_⟩
      have hi : Set.InjOn part (t : Set (Fin 8)) := fun i hi j hj hp => by
        by_contra h
        exact dup ⟨i,hi,j,hj,h,hp⟩
      calc t.card = (t.image part).card := (Finset.card_image_of_injOn hi).symm
           _ ≤ (s.image part).card := Finset.card_le_card (Finset.image_subset_image hts)
           _ ≤ need s a := by simpa [need,ha4] using him
  · obtain ⟨a, ha⟩ := hn
    left
    refine ⟨a, ha, ?_⟩
    have hlow' : t ⊆ s.filter (fun i => i < 4) := fun i hi =>
      Finset.mem_filter.mpr ⟨hts hi, by by_contra h; exact hhigh ⟨i,hi,h⟩⟩
    have hc := (Finset.card_le_card hlow').trans hlow
    exact hc.trans (Nat.le_add_right _ _)

private theorem pick {α : Type*} [DecidableEq α] [Inhabited α]
    (s : Finset (Fin 8)) (A : Fin 8 → Finset α) (hs : s ∈ masks)
    (ha : ∀ i ∈ s, need s i ≤ (A i).card) :
    ∃ c : Fin 8 → α, (∀ i ∈ s, c i ∈ A i) ∧
      ∀ i ∈ s, ∀ j ∈ s, part i ≠ part j → c i ≠ c j := by
  classical
  induction s using Finset.strongInductionOn generalizing A with | _ s ih
  by_cases shared : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ part i = part j ∧ ∃ x ∈ A i, x ∈ A j
  · obtain ⟨i,hi,j,hj,hij,hpart,x,hxi,hxj⟩ := shared
    let u := (s.erase i).erase j
    obtain ⟨hum, hneed⟩ := shrink s hs i hi j hj hij hpart
    have hsub : u ⊆ s := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hproper : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by
      have := h ▸ hi
      simp [u] at this⟩
    obtain ⟨g,hg,hg'⟩ := ih u hproper (fun a => (A a).erase x) hum (by
      intro a h
      have h₁ : need u a + 1 ≤ need s a := hneed a h
      have h₂ := ha a (hsub h)
      by_cases hx : x ∈ A a
      · rw [Finset.card_erase_of_mem hx]
        omega
      · simpa [Finset.erase_eq_of_notMem hx] using (show need u a ≤ (A a).card by omega))
    let c a := if a = i ∨ a = j then x else g a
    have hu {a} (h : a ∈ s) (hp : ¬ (a = i ∨ a = j)) : a ∈ u := by simp_all [u]
    have outside {a} (h : a ∈ s) (hp : ¬ (a = i ∨ a = j)) : g a ≠ x ∧ g a ∈ A a :=
      Finset.mem_erase.mp (hg a (hu h hp))
    refine ⟨c, ?_, ?_⟩
    · intro a h
      by_cases hp : a = i ∨ a = j
      · rcases hp with rfl | rfl <;> simp_all [c]
      · simpa [c, hp] using (outside h hp).2
    · intro a hav b hb hab
      by_cases ap : a = i ∨ a = j <;> by_cases bp : b = i ∨ b = j
      · rcases ap with rfl | rfl <;> rcases bp with rfl | rfl <;> simp_all
      · simpa [c, ap, bp] using (outside hb bp).1.symm
      · simpa [c, ap, bp] using (outside hav ap).1
      · simpa [c, ap, bp] using hg' a (hu hav ap) b (hu hb bp) hab
  · obtain ⟨f,hinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun i : s => A i.1)).mp (by
      intro t
      let T := t.image (fun i : s => i.1)
      have hT : T ⊆ s := by
        rintro i hi
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
        exact a.2
      have hcard : T.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hU : T.biUnion A = t.biUnion (fun i => A i.val) := by ext x; simp [T]
      rw [← hcard, ← hU]
      rcases T.eq_empty_or_nonempty with he | hn
      · simp [he]
      rcases bounds s hs T (Finset.mem_powerset.mpr hT) hn with ⟨i,hi,hn⟩ | ⟨i,hi,j,hj,hn,hp,hbound⟩
      · exact hn.trans ((ha i (hT hi)).trans <| Finset.card_le_card (Finset.subset_biUnion_of_mem A hi))
      · have hd : Disjoint (A i) (A j) := by
          rw [Finset.disjoint_left]
          intro z hx hy
          exact shared ⟨i,hT hi,j,hT hj,hn,hp,z,hx,hy⟩
        have hu : A i ∪ A j ⊆ T.biUnion A := Finset.union_subset
          (Finset.subset_biUnion_of_mem A hi) (Finset.subset_biUnion_of_mem A hj)
        have hh := Finset.card_le_card hu
        rw [Finset.card_union_of_disjoint hd] at hh
        exact (hbound.trans (Nat.add_le_add (ha i (hT hi)) (ha j (hT hj)))).trans hh)
    let c i := if hi : i ∈ s then f ⟨i,hi⟩ else default
    refine ⟨c, fun i hi => by simpa [c,hi] using hf ⟨i,hi⟩, ?_⟩
    intro i hi j hj hpart
    have hn : (⟨i,hi⟩ : s) ≠ ⟨j,hj⟩ := fun h => hpart (congrArg part (congrArg Subtype.val h))
    simpa [c,hi,hj] using hinj.ne hn

/-- The residual lists on a square can always be coloured when opposite spokes
do not conflict: four colours per spoke and six per rim edge suffice. -/
theorem list_extension {α : Type*} [DecidableEq α] [Inhabited α] (A : Fin 8 → Finset α)
    (hA : ∀ i, (if i < 4 then 4 else 6) ≤ (A i).card) :
    ∃ c : Fin 8 → α, (∀ i, c i ∈ A i) ∧ ∀ i j, part i ≠ part j → c i ≠ c j := by
  have hneed : ∀ i : Fin 8, need Finset.univ i = (if i < 4 then 4 else 6) := by decide
  simpa using pick Finset.univ A (by decide) (fun i _ => (hneed i).symm ▸ hA i)

end OMA.StrongSquare
end

section
namespace OMA.StrongSquare

private def packArr : Fin 8 → Fin 4 × Bool := ![(0,true),(2,true),(1,true),(3,true),
    (0,false),(1,false),(2,false),(3,false)]

private def unpackArr : Fin 4 × Bool → Fin 8
  | (i,true) => ![0,2,1,3] i
  | (i,false) => ![4,5,6,7] i

private def pack : Fin 8 ≃ Fin 4 × Bool where
  toFun := packArr
  invFun := unpackArr
  left_inv := by decide
  right_inv := by decide

private theorem pack_parts : ∀ i j : Fin 8, part i = part j → i ≠ j →
    ∃ a : Fin 4, pack i = (a,true) ∧ pack j = (a+2,true) := by decide

theorem square_opposites {V : Type*} (G : SimpleGraph V) (s : Fin 4 → V) (a : Fin 4)
    (h : StrongEdgeWork.IndexConflict (fun i j => s i = s j) (fun i j => G.Adj (s i) (s j))
      (a,true) (a+2,true)) : s a = s (a+2) ∨ G.Adj (s a) (s (a+2)) := by
  have hn : ∀ i : Fin 4, i ≠ i+2 ∧ ¬ (SimpleGraph.cycleGraph 4).Adj i (i+2) := by decide
  have := h.2
  simpa [StrongEdgeWork.indexNear,StrongEdgeWork.otherIndex,(hn a).1,(hn a).2, or_assoc] using this

theorem narrow {V : Type*} (G : SimpleGraph V) (s : Fin 4 → V)
    (hn : ∀ a : Fin 4, ¬(s a = s (a+2) ∨ G.Adj (s a) (s (a+2))))
    (A : Fin 4 × Bool → Finset (Fin 10))
    (hsp : ∀ i, 4 ≤ (A (i,true)).card) (hri : ∀ i, 6 ≤ (A (i,false)).card) :
    ∃ c : Fin 4 × Bool → Fin 10, (∀ i, c i ∈ A i) ∧
      ∀ i j, StrongEdgeWork.IndexConflict (fun i j => s i = s j) (fun i j => G.Adj (s i) (s j)) i j →
        c i ≠ c j := by
  obtain ⟨d,hd,hd'⟩ := list_extension (fun i => A (pack i)) (by
    intro i
    have mapSpoke : ∀ i : Fin 8, i < 4 → (pack i).2 = true := by decide
    have mapRim : ∀ i : Fin 8, ¬i < 4 → (pack i).2 = false := by decide
    split
    next h => simpa [← mapSpoke i h] using hsp (pack i).1
    next h => simpa [← mapRim i h] using hri (pack i).1)
  refine ⟨fun i => d (pack.symm i), fun i => by simpa using hd (pack.symm i), ?_⟩
  intro i j hij
  apply hd'
  intro heq
  obtain ⟨a,ha,hb⟩ := pack_parts _ _ heq (pack.symm.injective.ne hij.1)
  simp only [Equiv.apply_symm_apply] at ha hb
  subst i
  subst j
  exact hn a (square_opposites G s a hij)

end OMA.StrongSquare
end

section
namespace StrongEdgeWork

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def palette (O : Finset (Sym2 V)) (c : Sym2 V → Fin 10) (p : V) : Finset (Fin 10) :=
  (O ∩ G.incidenceFinset p).image c

theorem palette_size (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)} (c : Sym2 V → Fin 10)
    {a p : V} (hap : G.Adj a p) (ha : ∀ f ∈ O, a ∉ f) : (palette G O c p).card ≤ 2 :=
  Finset.card_image_le.trans (boundary_incidence G hΔ hap ha)

/-- Two boundary palettes at adjacent vertices can share only the colour of their joining edge. -/
theorem palette_adj {O : Finset (Sym2 V)} {c : Sym2 V → Fin 10}
    (hc : ∀ e ∈ O, ∀ f ∈ O, Conflict G e f → c e ≠ c f)
    {p q : V} (hpq : G.Adj p q) : (palette G O c p ∩ palette G O c q).card ≤ 1 := by
  have sub : palette G O c p ∩ palette G O c q ⊆ {c s(p,q)} := by
    intro z h
    obtain ⟨hp,hq⟩ := Finset.mem_inter.mp h
    obtain ⟨e,he,hec⟩ := Finset.mem_image.mp hp
    obtain ⟨f,hf,hfc⟩ := Finset.mem_image.mp hq
    obtain ⟨heo,hep⟩ := Finset.mem_inter.mp he
    obtain ⟨hfo,hfq⟩ := Finset.mem_inter.mp hf
    have hp' : p ∈ e := ((G.mem_incidenceFinset _ _).mp hep).2
    have hq' : q ∈ f := ((G.mem_incidenceFinset _ _).mp hfq).2
    have heq : e = f := by
      by_contra hne
      exact hc e heo f hfo ⟨hne,p,hp',q,hq',Or.inr hpq⟩ (hec.trans hfc.symm)
    subst f
    obtain ⟨q',rfl⟩ := Sym2.mem_iff_exists.mp hp'
    obtain heq | heq := Sym2.mem_iff.mp hq'
    · exact (hpq.ne heq.symm).elim
    · simpa [heq] using hec.symm
  simpa using Finset.card_le_card sub

/-- A shared boundary vertex has at most one outside incident edge. -/
theorem palette_same (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)} (c : Sym2 V → Fin 10)
    {a b p : V} (ha : ∀ f ∈ O, a ∉ f) (hb : ∀ f ∈ O, b ∉ f)
    (hne : a ≠ b) (hap : G.Adj a p) (hbp : G.Adj b p) :
    (palette G O c p).card ≤ 1 := by
  let e := s(a,p)
  let f := s(b,p)
  have hef : e ≠ f := by
    simp [e,f,hne,hap.ne]
  have he : e ∈ G.incidenceFinset p := (G.mem_incidenceFinset _ _).mpr
    ((G.mk'_mem_incidenceSet_right_iff).mpr hap)
  have hf : f ∈ G.incidenceFinset p := (G.mem_incidenceFinset _ _).mpr
    ((G.mk'_mem_incidenceSet_right_iff).mpr hbp)
  have hfer : f ∈ (G.incidenceFinset p).erase e := Finset.mem_erase.mpr ⟨hef.symm,hf⟩
  have sub : O ∩ G.incidenceFinset p ⊆ ((G.incidenceFinset p).erase e).erase f := by
    intro x hx
    obtain ⟨ho,hi⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun heq => hb _ ho (heq ▸ Sym2.mem_mk_left _ _),
      Finset.mem_erase.mpr ⟨fun heq => ha _ ho (heq ▸ Sym2.mem_mk_left _ _),hi⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hfer, Finset.card_erase_of_mem he, G.card_incidenceFinset_eq_degree] at h
  apply Finset.card_image_le.trans
  have := (G.degree_le_maxDegree p).trans hΔ
  omega

/-- An outside colour forbidden on a rim edge occurs at one of its two boundary neighbours. -/
theorem palette_rim [DecidableRel (Conflict G)] {O : Finset (Sym2 V)} (hO : O ⊆ G.edgeFinset)
    (c : Sym2 V → Fin 10) {a b p q : V}
    (ha : ∀ f ∈ O, a ∉ f) (hb : ∀ f ∈ O, b ∉ f)
    (pa : ∀ f ∈ O, ∀ y ∈ f, G.Adj a y → y = p)
    (qb : ∀ f ∈ O, ∀ y ∈ f, G.Adj b y → y = q) :
    (O.filter (Conflict G s(a,b))).image c ⊆ palette G O c p ∪ palette G O c q := by
  intro z hz
  obtain ⟨e,hfilter,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨he,_,x,hx,y,hy,hxy⟩ := Finset.mem_filter.mp hfilter
  have lift (w : V) (h : y = w) : c e ∈ palette G O c w := Finset.mem_image.mpr
    ⟨e,Finset.mem_inter.mpr ⟨he,(G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp (hO he),h ▸ hy⟩⟩,rfl⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact Finset.mem_union_left _ (lift _ (pa e he y hy (hxy.resolve_left (fun h => ha e he (h ▸ hy)))))
  · exact Finset.mem_union_right _ (lift _ (qb e he y hy (hxy.resolve_left (fun h => hb e he (h ▸ hy)))))

end StrongEdgeWork
end

section
namespace OMA.StrongSquare

abbrev I := Fin 4 × Bool
def rim : Finset I := Finset.univ.filter (fun i => i.2 = false)

private theorem rim_card : rim.card = 4 := by decide
private theorem off_card : ((Finset.univ : Finset I) \ rim).card = 4 := by decide
private theorem small_off (a : Fin 4) :
    (((Finset.univ : Finset I) \ {(a,true),(a+2,true)}) \ rim).card = 2 := by revert a; decide
private theorem erase_pair_card (a : Fin 4) :
    ((Finset.univ : Finset I) \ {(a,true),(a+2,true)}).card = 6 := by revert a; decide

private theorem smallHall (A : I → Finset (Fin 10)) (s t : Finset I) (ht : t ⊆ s)
    {lo hi : ℕ} (hlo : ∀ i ∈ s, lo ≤ (A i).card) (hhi : ∀ i ∈ rim, hi ≤ (A i).card)
    (hloc : (s \ rim).card ≤ lo) (hnt : t.card ≤ hi) :
    t.card ≤ (t.biUnion A).card := by
  rcases t.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · simp [he]
  by_cases hr : (t ∩ rim).Nonempty
  · obtain ⟨b,hb⟩ := hr
    obtain ⟨htb,hrb⟩ := Finset.mem_inter.mp hb
    exact (hnt.trans (hhi b hrb)).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem A htb))
  · have hsub : t ⊆ s \ rim := fun i hi => Finset.mem_sdiff.mpr ⟨ht hi,
        fun h => hr ⟨i, Finset.mem_inter.mpr ⟨hi,h⟩⟩⟩
    exact (((Finset.card_le_card hsub).trans hloc).trans (hlo a (ht ha))).trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem A ha))

private theorem sdr (A : I → Finset (Fin 10)) (s : Finset I)
    (h : ∀ t ⊆ s, t.card ≤ (t.biUnion A).card) :
    ∃ c : I → Fin 10, (∀ a ∈ s, c a ∈ A a) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a ≠ c b := by
  classical
  obtain ⟨d,hinj,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun i : s => A i.1)).mp (by
    intro t
    let T := t.image (fun a : s => a.1)
    have hT : T ⊆ s := by
      intro _ hm
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
      exact a.property
    have hc : T.card = t.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : T.biUnion A = t.biUnion (fun a => A a.val) := by ext i; simp [T]
    rw [← hc, ← hu]
    exact h T hT)
  refine ⟨fun a => if ha : a ∈ s then d ⟨a,ha⟩ else 0, fun a ha => by simpa [ha] using hmem ⟨a,ha⟩, ?_⟩
  intro a ha b hb hn
  simp only [dif_pos ha, dif_pos hb]
  exact hinj.ne (fun h => hn (congrArg Subtype.val h))

/-- A square with a conflicting opposite pair has a colouring from the given lists
if each three rim lists have at least seven colours and either all four have eight
or an opposite pair of spokes may share a colour. -/
theorem colour_wide (A : I → Finset (Fin 10)) (R : I → I → Prop)
    (hirr : ∀ i j, R i j → i ≠ j)
    (hlo : ∀ i, 4 ≤ (A i).card)
    (hhi : ∀ i : Fin 4, 6 ≤ (A (i,false)).card)
    (hwide : ∀ t : Finset I, 3 ≤ (t ∩ rim).card → 7 ≤ (t.biUnion A).card)
    (halt : 8 ≤ (Finset.univ.biUnion A).card ∨
      ∃ a : Fin 4, ¬ R (a,true) (a+2,true) ∧ ¬ R (a+2,true) (a,true)) :
    ∃ c : I → Fin 10, (∀ i, c i ∈ A i) ∧ ∀ i j, R i j → c i ≠ c j := by
  have hr6 (i : I) (h : i ∈ rim) : 6 ≤ (A i).card := by
    obtain ⟨j,b⟩ := i
    cases b <;> simp_all [rim]
  have whole : (Finset.univ : Finset I).card = 8 := by decide
  have seven (t : Finset I) (h : t.card = 7) : t.card ≤ (t.biUnion A).card := by
    have hc := Finset.card_sdiff_add_card_inter t rim
    have hl := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u := rim) (Finset.subset_univ t))
    rw [off_card] at hl
    exact h ▸ hwide t (by omega)
  by_cases full : 8 ≤ (Finset.univ.biUnion A).card
  · obtain ⟨c,hc,hc'⟩ := sdr A Finset.univ (by
      intro t ht
      have hb : t.card ≤ 8 := (Finset.card_le_card ht).trans whole.le
      by_cases h : t.card ≤ 6
      · exact smallHall A _ t ht (fun i _ => hlo i) hr6 off_card.le h
      by_cases h7 : t.card = 7
      · exact seven t h7
      have he := Finset.eq_of_subset_of_card_le ht (show Finset.univ.card ≤ t.card by omega)
      simpa [he,whole] using full)
    exact ⟨c, fun i => hc i (Finset.mem_univ _), fun i j h => hc' i (Finset.mem_univ _) j
      (Finset.mem_univ _) (hirr _ _ h)⟩
  · obtain ⟨a,h01,h10⟩ := halt.resolve_left full
    let i : I := (a,true)
    let j : I := (a+2,true)
    have common : (A i ∩ A j).Nonempty := by
      by_contra! hd
      have hdis := Finset.disjoint_iff_inter_eq_empty.mpr hd
      have hsub : A i ∪ A j ⊆ Finset.univ.biUnion A := Finset.union_subset
        (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))
        (Finset.subset_biUnion_of_mem A (Finset.mem_univ j))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis] at hcard
      have := hlo i
      have := hlo j
      omega
    obtain ⟨x,hx⟩ := common
    let s := (Finset.univ : Finset I) \ {i,j}
    let B v := (A v).erase x
    have eraseBound (v : I) : (A v).card ≤ (B v).card+1 := by
      by_cases h : x ∈ A v
      · simp [B, Finset.card_erase_of_mem h]; have := hlo v; omega
      · simp [B,Finset.erase_eq_of_notMem h]
    have hs : s.card = 6 := erase_pair_card a
    have hsr : rim ⊆ s := by
      intro b hb
      obtain ⟨k,t⟩ := b
      cases t <;> simp_all [rim,s,i,j]
    obtain ⟨d,hd,hd'⟩ := sdr B s (by
      intro t ht
      by_cases h : t.card ≤ 5
      · apply smallHall B s t ht (lo := 3) (hi := 5) _ _ _ h
        · intro b _
          have := eraseBound b
          have := hlo b
          omega
        · intro b hb
          have := eraseBound b
          have := hr6 b hb
          omega
        · exact (small_off a).le.trans (by decide)
      have he := Finset.eq_of_subset_of_card_le ht (show s.card ≤ t.card by omega)
      subst t
      have hu := hwide s (by rw [Finset.inter_eq_right.mpr hsr,rim_card]; decide)
      have hsub : (s.biUnion A).erase x ⊆ s.biUnion B := by
        intro z hz
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
        obtain ⟨b,hb,hz⟩ := Finset.mem_biUnion.mp hm
        exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_erase.mpr ⟨hne,hz⟩⟩
      have bound := Finset.card_le_card hsub
      by_cases hx' : x ∈ s.biUnion A
      · rw [Finset.card_erase_of_mem hx'] at bound
        omega
      · rw [Finset.erase_eq_of_notMem hx'] at bound
        omega)
    have out {z : I} (hz : z ∈ s) := Finset.mem_erase.mp (hd z hz)
    refine ⟨fun z => if z ∈ s then d z else x, ?_, ?_⟩
    · intro z
      by_cases h : z ∈ s
      · simpa [h] using (out h).2
      · have hij : z = i ∨ z = j := by simpa [s, imp_iff_or_not, or_comm] using h
        rcases hij with rfl | rfl
        · simpa [h] using (Finset.mem_inter.mp hx).1
        · simpa [h] using (Finset.mem_inter.mp hx).2
    · intro b b' h
      by_cases hb : b ∈ s <;> by_cases hb' : b' ∈ s
      · simpa [hb,hb'] using hd' b hb b' hb' (hirr _ _ h)
      · simpa [hb,hb'] using (out hb).1
      · simpa [hb,hb'] using (out hb').1.symm
      · have h1 : b = i ∨ b = j := by simpa [s, imp_iff_or_not, or_comm] using hb
        have h2 : b' = i ∨ b' = j := by simpa [s, imp_iff_or_not, or_comm] using hb'
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact ((hirr _ _ h) rfl).elim
        · exact (h01 h).elim
        · exact (h10 h).elim
        · exact ((hirr _ _ h) rfl).elim

end OMA.StrongSquare
end

section
namespace OMA.StrongSquare

private theorem triple_pair : ∀ (a : Fin 4) (q : Finset (Fin 4)), 3 ≤ q.card →
    (a ∈ q ∧ a+1 ∈ q) ∨ (a+2 ∈ q ∧ a+2+1 ∈ q) := by decide

/-- The missing colours at two consecutive rim edges lie in the boundary palette
at their common rim vertex or in both palettes across the square. -/
theorem rim_wide (U : Fin 4 → Finset (Fin 10)) (A : I → Finset (Fin 10))
    (size : ∀ i, (U i).card ≤ 2)
    (allowed : ∀ i, Finset.univ \ (U i ∪ U (i+1)) ⊆ A (i,false))
    {a : Fin 4} (cross : (U a ∩ U (a+2)).card ≤ 1) (t : Finset I)
    (ht : 3 ≤ (t ∩ rim).card) : 7 ≤ (t.biUnion A).card := by
  classical
  let K := Finset.univ \ t.biUnion A
  have forbidden {i : Fin 4} (h : (i,false) ∈ t) {x : Fin 10} (hx : x ∈ K) :
      x ∈ U i ∨ x ∈ U (i+1) := by
    by_contra! hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨_,h,allowed i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => (Finset.mem_union.mp hh).elim hn.1 hn.2⟩)⟩)
  let q := (t ∩ rim).image Prod.fst
  have hq : q.card = (t ∩ rim).card := Finset.card_image_of_injOn (by
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj h
    obtain ⟨_,hb⟩ := Finset.mem_inter.mp hi
    obtain ⟨_,hc⟩ := Finset.mem_inter.mp hj
    simp [rim] at hb hc
    exact Prod.ext h (hb.trans hc.symm))
  have back {i : Fin 4} (h : i ∈ q) : (i,false) ∈ t := by
    obtain ⟨⟨j,b⟩,hj,hi⟩ := Finset.mem_image.mp h
    obtain ⟨hj,hb⟩ := Finset.mem_inter.mp hj
    simp [rim] at hb
    exact hi ▸ hb ▸ hj
  have bound {i : Fin 4} (hx : i ∈ q) (hy : i+1 ∈ q)
      (cr : (U i ∩ U (i+2)).card ≤ 1) : K.card ≤ 3 := by
    have sub : K ⊆ U (i+1) ∪ (U i ∩ U (i+2)) := by
      intro z hz
      have h1 := forbidden (back hx) hz
      have h2 := forbidden (back hy) hz
      have eqq : i+1+1 = i+2 := by omega
      rw [eqq] at h2
      apply Finset.mem_union.mpr
      by_cases h : z ∈ U (i+1)
      · exact Or.inl h
      · exact Or.inr (Finset.mem_inter.mpr ⟨h1.resolve_right h,h2.resolve_left h⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (size _) cr))
  have rem : K.card ≤ 3 := by
    rcases triple_pair a q (hq ▸ ht) with ⟨h,g⟩ | ⟨h,g⟩
    · exact bound h g cross
    · apply bound h g
      have he : a+2+2=a := by omega
      rw [he, Finset.inter_comm]
      exact cross
  have hcard : K.card = 10 - (t.biUnion A).card := by simp [K, Finset.card_sdiff_of_subset]
  omega

/-- Any colour missing on all four rim edges lies in both palettes of an
opposite pair. Two conflicting opposite pairs therefore leave eight colours. -/
theorem rim_eight (U : Fin 4 → Finset (Fin 10)) (A : I → Finset (Fin 10))
    (allowed : ∀ i, Finset.univ \ (U i ∪ U (i+1)) ⊆ A (i,false))
    (c0 : (U 0 ∩ U 2).card ≤ 1) (c1 : (U 1 ∩ U 3).card ≤ 1) :
    8 ≤ (Finset.univ.biUnion A).card := by
  let K := Finset.univ \ Finset.univ.biUnion A
  have sub : K ⊆ (U 0 ∩ U 2) ∪ (U 1 ∩ U 3) := by
    intro z hz
    have atEdge (i : Fin 4) : z ∈ U i ∨ z ∈ U (i+1) := by
      by_contra! hn
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,allowed i
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => (Finset.mem_union.mp hh).elim hn.1 hn.2⟩)⟩)
    have h0 : z ∈ U 0 ∨ z ∈ U 1 := atEdge 0
    have h1 : z ∈ U 1 ∨ z ∈ U 2 := atEdge 1
    have h2 : z ∈ U 2 ∨ z ∈ U 3 := atEdge 2
    have h3 : z ∈ U 3 ∨ z ∈ U 0 := atEdge 3
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have b := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add c0 c1))
  have hcard : K.card = 10 - (Finset.univ.biUnion A).card := by simp [K, Finset.card_sdiff_of_subset]
  omega

end OMA.StrongSquare
end

section
namespace StrongEdgeWork
open OMA.S_opg_strong_edge_colouring_conjecture OMA.StrongSquare

/-- A connected subcubic graph with an induced square and an external neighbour
at each of its four vertices admits a strong ten-edge-colouring. -/
theorem colourSquare {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected) (f : SimpleGraph.cycleGraph 4 ↪g G) (s : Fin 4 → V)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  obtain ⟨O,c,L,ho,hc,hL,hr,hp⟩ := rimLists G hΔ hconn f s (fun a => (hs a).1) ht
  let A : I → Finset (Fin 10) := fun i => L (indexedEdge (k := 1) f s i)
  let U (i : Fin 4) := palette G O c (s i)
  let C (i : Fin 4) := s i = s (i+2) ∨ G.Adj (s i) (s (i+2))
  let R := IndexConflict (fun i j => s i = s j) (fun i j => G.Adj (s i) (s j))
  have avoid (i : Fin 4) (e : Sym2 V) (h : e ∈ O) : f i ∉ e := ((ho e).mp h).2 i
  have other (i : Fin 4) (e : Sym2 V) (h : e ∈ O) (x : V) (hm : x ∈ e) (ha : G.Adj (f i) x) :
      x = s i := (ht i x ha).resolve_left (fun ⟨j,hj⟩ => avoid j e h (hj.symm ▸ hm))
  have sizeU (i : Fin 4) : (U i).card ≤ 2 := palette_size G hΔ c (hs i).1 (avoid i)
  have allowed (i : Fin 4) : Finset.univ \ (U i ∪ U (i+1)) ⊆ A (i,false) := by
    intro z hz
    change z ∈ L s(f i, f (i+1))
    rw [hL]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hz).2
      (palette_rim G (fun e he => ((ho e).mp he).1) c (avoid i) (avoid (i+1))
        (other i) (other (i+1)) h)⟩
  have cross (i : Fin 4) (h : C i) : (U i ∩ U (i+2)).card ≤ 1 := by
    rcases h with he | he
    · have hi : ∀ j : Fin 4, j ≠ j+2 := by decide
      have hj : G.Adj (f (i+2)) (s i) := he ▸ (hs (i+2)).1
      simpa [U,← he] using palette_same G hΔ c (avoid i) (avoid (i+2)) (f.injective.ne (hi i)) (hs i).1 hj
    · exact palette_adj G hc he
  have hsp (i : Fin 4) : 4 ≤ (A (i,true)).card := hp i
  have hri (i : Fin 4) : 6 ≤ (A (i,false)).card := hr i (i+1)
  have solution : ∃ d : I → Fin 10, (∀ i, d i ∈ A i) ∧ ∀ i j, R i j → d i ≠ d j := by
    by_cases anyCross : ∃ a, C a
    · obtain ⟨a,ha⟩ := anyCross
      refine colour_wide A R (fun _ _ h => h.1) ?_ hri (rim_wide U A sizeU allowed (cross _ ha)) ?_
      · rintro ⟨i,b⟩
        cases b
        · exact (by decide : 4 ≤ 6).trans (hri i)
        · exact hsp i
      · by_cases allCross : ∀ a, C a
        · left
          exact rim_eight U A allowed (cross 0 (allCross 0)) (cross 1 (allCross 1))
        · push Not at allCross
          obtain ⟨b,hb⟩ := allCross
          right
          refine ⟨b, fun h => hb (square_opposites G s b h), ?_⟩
          intro h
          have heq : ∀ j : Fin 4, j+2+2=j := by decide
          have h' : R (b+2,true) (b+2+2,true) := by rw [heq]; exact h
          have hh := square_opposites G s (b+2) h'
          rw [heq] at hh
          exact hb (hh.imp Eq.symm SimpleGraph.Adj.symm)
    · exact narrow G s (fun a h => anyCross ⟨a,h⟩) A hsp hri
  obtain ⟨d,hd,hd'⟩ := solution
  apply colourRimOfLists (k := 1) f s (fun _ _ h => h) (fun _ _ h => h) hs ht ho hc d hd'
  intro i
  have hm := hd i
  change d i ∈ L (indexedEdge (k := 1) f s i) at hm
  rw [hL] at hm
  exact (Finset.mem_sdiff.mp hm).2

end StrongEdgeWork
end

section
namespace OMA.StrongEdge
open MvPolynomial

variable {I R C : Type*} [CommRing R] [IsDomain R]

noncomputable def conflictPolynomial (E : List (I × I)) : MvPolynomial I R :=
  (E.map fun ⟨i, j⟩ => X i - X j).prod

theorem degree_conflictPolynomial (E : List (I × I)) :
    (conflictPolynomial E : MvPolynomial I R).totalDegree ≤ E.length := by
  induction E with
  | nil => simp [conflictPolynomial]
  | cons e es ih =>
    simp only [conflictPolynomial, List.map_cons, List.prod_cons, List.length_cons] at *
    apply (totalDegree_mul _ _).trans
    have he := totalDegree_sub (X (R := R) e.1) (X e.2)
    simp only [totalDegree_X, max_self] at he
    omega

theorem listColouring_of_coefficient [Finite I] (embedding : C ↪ R)
    (E : List (I × I)) (L : I → Finset C) (t : I →₀ ℕ)
    (he : E.length ≤ t.degree)
    (hc : (conflictPolynomial E : MvPolynomial I R).coeff t ≠ 0)
    (hl : ∀ i, t i < (L i).card) :
    ∃ c : I → C, (∀ i, c i ∈ L i) ∧ ∀ e ∈ E, c e.1 ≠ c e.2 := by
  classical
  have hd : (conflictPolynomial E : MvPolynomial I R).totalDegree = t.degree :=
    le_antisymm ((degree_conflictPolynomial E).trans he) (le_totalDegree (mem_support_iff.mpr hc))
  obtain ⟨s, hs, h⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ t hc hd
    (fun i => (L i).map embedding) (by simpa using hl)
  have hmem (i : I) : ∃ c ∈ L i, embedding c = s i := Finset.mem_map.mp (hs i)
  choose c hL hc using hmem
  refine ⟨c, hL, ?_⟩
  intro e he hbad
  have hzero : s e.1 - s e.2 = 0 := sub_eq_zero.mpr (by simp [← hc, hbad])
  apply h
  simp only [conflictPolynomial, map_list_prod, List.map_map]
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨e, he, by simpa using hzero⟩

end OMA.StrongEdge

namespace OMA.StrongEdge
open MvPolynomial

variable {I : Type*} [DecidableEq I]

noncomputable def orientationCount : List (I × I) → (I →₀ ℕ) → ℕ
  | [], t => if t = 0 then 1 else 0
  | (i, j) :: es, t =>
    (if i ∈ t.support then orientationCount es (t - Finsupp.single i 1) else 0) +
    (if j ∈ t.support then orientationCount es (t - Finsupp.single j 1) else 0)

lemma orientationCount_eq (E : List (I × I)) (t : I →₀ ℕ) :
    (orientationCount E t : ZMod 2) = (conflictPolynomial E : MvPolynomial I (ZMod 2)).coeff t := by
  induction E generalizing t with
  | nil => simp [orientationCount, conflictPolynomial, coeff_one, eq_comm]
  | cons e es ih =>
    rcases e with ⟨i, j⟩
    change _ = coeff t ((X i - X j) * (conflictPolynomial es : MvPolynomial I (ZMod 2)))
    rw [sub_mul, coeff_sub, CharTwo.sub_eq_add, coeff_X_mul', coeff_X_mul']
    simp [orientationCount, ih]

theorem listColouring_of_odd_orientations [Finite I] (E : List (I × I))
    (L : I → Finset (Fin 10)) (t : I →₀ ℕ) (hdeg : E.length ≤ t.degree)
    (hc : (orientationCount E t : ZMod 2) ≠ 0)
    (hl : ∀ i, t i < (L i).card) :
    ∃ c : I → Fin 10, (∀ i, c i ∈ L i) ∧ ∀ e ∈ E, c e.1 ≠ c e.2 := by
  classical
  let emb : Fin 10 ↪ ℤ := ⟨fun c => (c.val : ℤ), fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩
  apply listColouring_of_coefficient emb E L t hdeg _ hl
  intro hzero
  apply hc
  rw [orientationCount_eq]
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  have hm : map φ (conflictPolynomial E : MvPolynomial I ℤ) = conflictPolynomial E := by
    simp only [conflictPolynomial, map_list_prod, List.map_map, Function.comp_def, map_sub, map_X]
  rw [← hm, coeff_map, hzero, map_zero]

end OMA.StrongEdge
end

section
namespace OMA.StrongEdge.Grid

open MvPolynomial
variable {I : Type*} [DecidableEq I]

/-- Finite-difference weights annihilate every power of degree below the order. -/
def wt (t c : ℕ) : ℤ := (-1 : ℤ)^c * t.choose c

def sumGrid (t : I → ℕ) (rows : List I) (a : I → ℤ) (F : (I → ℤ) → ℤ) : ℤ :=
  match rows with
  | [] => F a
  | i :: is => ∑ j ∈ Finset.range (t i + 1), wt (t i) j *
      sumGrid t is (Function.update a i j) F

theorem sumGrid_const_mul (t : I → ℕ) (r : List I) (a : I → ℤ) (z : ℤ) (F : (I → ℤ) → ℤ) :
    sumGrid t r a (fun b => z * F b) = z * sumGrid t r a F := by
  induction r generalizing a with
  | nil => rfl
  | cons i r ih => simp only [sumGrid,ih,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem sumGrid_sum {J : Type*} (t : I → ℕ) (r : List I) (a : I → ℤ) (S : Finset J)
    (F : J → (I → ℤ) → ℤ) :
    sumGrid t r a (fun b => ∑ j ∈ S, F j b) = ∑ j ∈ S, sumGrid t r a (F j) := by
  induction r generalizing a with
  | nil => rfl
  | cons i r ih =>
    simp only [sumGrid,ih,Finset.mul_sum]
    apply Finset.sum_comm

theorem sumGrid_prod [Fintype I] (t : I → ℕ) (r : List I) (hr : r.Nodup) (a : I → ℤ)
    (f : I → ℤ → ℤ) :
    sumGrid t r a (fun b => ∏ i, f i (b i)) =
      ∏ i, if i ∈ r then ∑ c ∈ Finset.range (t i+1), wt (t i) c * f i c else f i (a i) := by
  induction r generalizing a with
  | nil => simp [sumGrid]
  | cons i r ih =>
    obtain ⟨hni,hr⟩ := List.nodup_cons.mp hr
    let W j := ∑ c ∈ Finset.range (t j+1), wt (t j) c * f j c
    let K := ∏ j ∈ Finset.univ.erase i, if j ∈ r then W j else f j (a j)
    have left (c : ℕ) :
        (∏ j, if j ∈ r then W j else f j (Function.update a i c j)) = f i c * K := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [hni, if_false, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have right :
        (∏ j, if j ∈ i :: r then W j else f j (a j)) = W i * K := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [List.mem_cons_self,if_true]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    simp only [sumGrid,ih hr]
    change (∑ c ∈ Finset.range (t i+1), wt (t i) c *
      (∏ j, if j ∈ r then W j else f j (Function.update a i c j))) = _
    simp_rw [left, ← mul_assoc]
    exact (Finset.sum_mul ..).symm.trans right.symm

private theorem vanish : ∀ t p : Fin 6, p < t →
    ∑ c ∈ Finset.range (t.val+1), wt t.val c * (c : ℤ)^p.val = 0 := by decide

/-- At total degree at most the sum of the grid orders, only the target monomial can
contribute to a nonzero weighted grid sum. -/
theorem detect [Fintype I] (t : I →₀ ℕ) (ht : ∀ i, t i < 6) (r : List I) (hn : r.Nodup)
    (hr : ∀ i, i ∈ r) (P : MvPolynomial I ℤ) (hdeg : P.totalDegree ≤ t.degree)
    (h : sumGrid t r (fun _ => 0) (fun b => eval b P) ≠ 0) :
    P.coeff t ≠ 0 := by
  intro hz
  apply h
  conv_lhs => enter [4,b]; rw [P.as_sum, map_sum]
  rw [sumGrid_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hd' : d ≠ t := fun e => (mem_support_iff.mp hd) (e ▸ hz)
  obtain ⟨i,hi⟩ : ∃ i, d i < t i := by
    by_contra! hle
    apply (not_lt_of_ge ((le_totalDegree hd).trans hdeg))
    change t.degree < d.degree
    simp only [Finsupp.degree_eq_sum]
    apply Finset.sum_lt_sum (fun i _ => hle i)
    obtain ⟨i,hi⟩ : ∃ i, t i < d i := by
      by_contra! hn
      exact hd' (le_antisymm hn hle)
    exact ⟨i,Finset.mem_univ _,hi⟩
  have powers (b : I → ℤ) : (d.prod fun n e => b n ^ e) = ∏ i, b i ^ d i :=
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  simp only [eval_monomial,powers,sumGrid_const_mul]
  rw [sumGrid_prod _ _ hn _ (fun i (z : ℤ) => z ^ d i)]
  have h0 := vanish ⟨t i,ht i⟩ ⟨d i,hi.trans (ht i)⟩ hi
  have hprod : (∏ j, if j ∈ r then ∑ c ∈ Finset.range (t j+1), wt (t j) c * (c : ℤ)^d j
      else (0:ℤ)^d j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hr i,h0])
  rw [hprod,mul_zero]

end OMA.StrongEdge.Grid
end

section
namespace OMA.StrongEdge.Grid

open MvPolynomial
variable {I : Type*} [DecidableEq I]

abbrev Rows (I : Type*) := List (I × List I)

def pairs (es : Rows I) : List (I × I) :=
  es.flatMap fun (i,ns) => ns.map fun j => (i,j)

def goodRows : Rows I → Prop
  | [] => True
  | (i,ns)::es => i ∉ es.map Prod.fst ∧ (∀ j ∈ ns, j ≠ i ∧ j ∉ es.map Prod.fst) ∧ goodRows es

instance decGood (es : Rows I) : Decidable (goodRows es) :=
  match es with
  | [] => isTrue trivial
  | (i,ns)::es => by unfold goodRows; letI := decGood es; infer_instance

def rowWeight (ns : List I) (a : I → ℤ) (j : ℤ) : ℤ :=
  (ns.map fun v => j - a v).prod

/-- Evaluate the weighted grid sum in row order. As soon as an edge has equal endpoint
values, its entire branch contributes zero. -/
def gridValue (t : I → ℕ) : Rows I → (I → ℤ) → ℤ
  | [], _ => 1
  | (i,ns)::es, a => ∑ j ∈ Finset.range (t i+1),
      let z := rowWeight ns a j
      if z = 0 then 0 else (wt (t i) j * z) * gridValue t es (Function.update a i j)

private theorem outFactor (t : I → ℕ) (r : List I) (a : I → ℤ) (D F : (I → ℤ) → ℤ)
    (hf : ∀ i ∈ r, ∀ b z, D (Function.update b i z) = D b) :
    sumGrid t r a (fun b => D b * F b) = D a * sumGrid t r a F := by
  induction r generalizing a with
  | nil => rfl
  | cons i r ih =>
    have hi (z : ℤ) := hf i List.mem_cons_self a z
    simp only [sumGrid,ih _ (fun j hj => hf j (List.mem_cons_of_mem i hj)),hi,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem calc_spec (t : I → ℕ) (es : Rows I) (he : goodRows es) (a : I → ℤ) :
    gridValue t es a = sumGrid t (es.map Prod.fst) a
      (fun b => eval b (conflictPolynomial (pairs es) : MvPolynomial I ℤ)) := by
  induction es generalizing a with
  | nil => simp [sumGrid,gridValue,conflictPolynomial,pairs]
  | cons e es ih =>
    rcases e with ⟨i,ns⟩
    rcases he with ⟨hin,hout,he⟩
    let D (b : I → ℤ) := rowWeight ns b (b i)
    have indep j (hj : j ∈ es.map Prod.fst) (b : I → ℤ) (z : ℤ) :
        D (Function.update b j z) = D b := by
      have hji : i ≠ j := fun h => hin (h ▸ hj)
      unfold D rowWeight
      simp only [Function.update_of_ne hji]
      apply congrArg List.prod
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ j := fun h => (hout v hv).2 (h.symm ▸ hj)
      rw [Function.update_of_ne hne]
    have up (j : ℕ) : D (Function.update a i j) = rowWeight ns a j := by
      simp only [D,rowWeight,Function.update_self]
      apply congrArg List.prod
      exact List.map_congr_left fun v hv => by rw [Function.update_of_ne (hout v hv).1]
    have ev (b : I → ℤ) :
        eval b (conflictPolynomial (pairs ((i,ns)::es)) : MvPolynomial I ℤ) =
          D b * eval b (conflictPolynomial (pairs es) : MvPolynomial I ℤ) := by
      simp [D,pairs,conflictPolynomial,rowWeight,List.map_map,Function.comp_def,map_list_prod]
    simp only [gridValue,List.map_cons,sumGrid,ev,outFactor t _ _ D _ indep,up,← ih he]
    apply Finset.sum_congr rfl
    intro j _
    split
    · simp [*]
    · ring


theorem colouring [Fintype I] (t : I → ℕ) (es : Rows I)
    (ht : ∀ i, t i < 6) (he : goodRows es) (hn : (es.map Prod.fst).Nodup)
    (hr : ∀ i, i ∈ es.map Prod.fst) (hd : (pairs es).length ≤ ∑ i, t i)
    (hv : gridValue t es (fun _ => 0) ≠ 0) (L : I → Finset (Fin 10)) (hL : ∀ i, t i < (L i).card) :
    ∃ c : I → Fin 10, (∀ i, c i ∈ L i) ∧ ∀ e ∈ pairs es, c e.1 ≠ c e.2 := by
  classical
  let u := Finsupp.equivFunOnFinite.symm t
  have hud : (pairs es).length ≤ u.degree := by
    simpa [u,Finsupp.degree_eq_sum] using hd
  let incl : Fin 10 ↪ ℤ := ⟨fun i => (i.val : ℤ),fun i j hij => Fin.ext (Int.ofNat.inj hij)⟩
  apply listColouring_of_coefficient incl _ _ u hud _ (by simpa [u] using hL)
  apply detect u (by simpa [u] using ht) _ hn hr _ ((degree_conflictPolynomial _).trans hud)
  rw [← calc_spec _ _ he]
  exact hv

end OMA.StrongEdge.Grid
end

section
namespace OMA.StrongEdge.Grid.Fast

open OMA.StrongEdge.Grid

/-- Compile vertex tests to offsets in the stack of previously assigned colours. -/
def compile {I : Type*} [DecidableEq I] (t : I → ℕ) : Rows I → (I → ℕ) → List (ℕ × List ℕ)
  | [], _ => []
  | (i,ns)::rows, addr =>
    (t i, ns.map addr)::compile t rows (fun v => if v=i then 0 else addr v+1)

def weight (past : List ℤ) (j : ℤ) : List ℕ → ℤ
  | [] => 1
  | k::ks =>
    let v := past[k]?.getD 0
    if j = v then 0 else (j-v)*weight past j ks

def addUp (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addUp f n + f n

/-- Evaluate a compiled diagram with the newest colour first in the stack. -/
def evaluate : List (ℕ × List ℕ) → List ℤ → ℤ
  | [], _ => 1
  | (d,ns)::rows, past =>
      addUp (fun j =>
        let w := weight past j ns
        if w = 0 then 0 else (wt d j * w)*evaluate rows ((j : ℤ)::past)) (d+1)

private theorem addUp_spec (f : ℕ → ℤ) (n : ℕ) : addUp f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,Finset.sum_range_succ]

private theorem weight_spec {I : Type*} (ns : List I) (past : List ℤ) (a : I → ℤ)
    (addr : I → ℕ) (h : ∀ i, past[addr i]?.getD 0 = a i) (j : ℤ) :
    weight past j (ns.map addr) = rowWeight ns a j := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    simp only [List.map_cons,weight,h,ih,rowWeight,List.prod_cons]
    split <;> simp_all

theorem evaluate_spec {I : Type*} [DecidableEq I] (t : I → ℕ) (es : Rows I) (addr : I → ℕ)
    (past : List ℤ) (a : I → ℤ) (h : ∀ i, past[addr i]?.getD 0 = a i) :
    evaluate (compile t es addr) past = gridValue t es a := by
  induction es generalizing addr past a with
  | nil => rfl
  | cons row es ih =>
    rcases row with ⟨i,ns⟩
    simp only [compile,evaluate,addUp_spec,gridValue,weight_spec ns past a addr h]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · congr 1
      apply ih
      intro v
      by_cases hv : v = i
      · subst v; simp
      · simp [hv, h, Function.update_of_ne]

theorem correct {I : Type*} [DecidableEq I] (t : I → ℕ) (es : Rows I) :
    gridValue t es (fun _ => 0) = evaluate (compile t es (fun _ => 0)) [] :=
  (evaluate_spec t es _ _ _ (by simp)).symm

end OMA.StrongEdge.Grid.Fast
end

section
namespace StrongEdgeWork
open OMA.StrongEdge.Grid

/-- The pentagon certificates differ only on spokes zero and two. When they conflict,
their exterior adjacency gives spoke zero one more available colour. -/
def pentMissingA (i j : Fin 5) : Prop := ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
def pentFullA (_ _ : Fin 5) : Prop := True
def hexA (i j : Fin 6) : Prop := j = i+3
instance : DecidableRel pentMissingA := fun _ _ => by unfold pentMissingA; infer_instance
instance : DecidableRel pentFullA := fun _ _ => isTrue trivial
instance : DecidableRel hexA := fun _ _ => by unfold hexA; infer_instance

def pentMissingT (i : Fin 5 × Bool) : ℕ :=
  if i.2 then ![3,3,3,3,3] i.1 else ![5,5,4,5,5] i.1

private def pentMissingR : Rows (Fin 5 × Bool) := [
  ((0,true),[]),
  ((1,true),[(0,true)]),
  ((2,true),[(1,true)]),
  ((3,true),[(0,true),(1,true),(2,true)]),
  ((4,true),[(0,true),(1,true),(2,true),(3,true)]),
  ((2,false),[(1,true),(2,true),(3,true),(4,true)]),
  ((0,false),[(0,true),(1,true),(2,true),(4,true),(2,false)]),
  ((1,false),[(0,true),(1,true),(2,true),(3,true),(2,false),(0,false)]),
  ((3,false),[(0,true),(2,true),(3,true),(4,true),(2,false),(0,false),(1,false)]),
  ((4,false),[(0,true),(1,true),(3,true),(4,true),(2,false),(0,false),(1,false),(3,false)])]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 65536 in
theorem pentMissing (L : Fin 5 × Bool → Finset (Fin 10)) (hL : ∀ i, pentMissingT i < (L i).card) :
    ∃ c : Fin 5 × Bool → Fin 10, (∀ i, c i ∈ L i) ∧
    ∀ i j, IndexConflict Eq pentMissingA i j → c i ≠ c j := by
  have hv : gridValue pentMissingT pentMissingR (fun _ => 0) ≠ 0 := by
    rw [Fast.correct]
    change Fast.evaluate [(3,[]),(3,[0]),(3,[0]),(3,[2,1,0]),(3,[3,2,1,0]),(4,[3,2,1,0]),(5,[5,4,3,1,0]),(5,[6,5,4,3,1,0]),(5,[7,5,4,3,2,1,0]),(5,[8,7,5,4,3,2,1,0])] [] ≠ 0
    decide +kernel
  obtain ⟨c, hc, edges⟩ := colouring pentMissingT pentMissingR (by decide) (by decide) (by decide) (by decide) (by decide) hv L hL
  have cover : ∀ i j, IndexConflict Eq pentMissingA i j → (i,j) ∈ pairs pentMissingR ∨ (j,i) ∈ pairs pentMissingR := by decide
  exact ⟨c,hc,fun i j h => (cover i j h).elim (edges _) (fun h' => (edges _ h').symm)⟩

def pentFullT (i : Fin 5 × Bool) : ℕ :=
  if i.2 then ![4,3,3,3,3] i.1 else ![5,5,5,5,4] i.1

private def pentFullR : Rows (Fin 5 × Bool) := [
  ((1,true),[]),
  ((2,true),[(1,true)]),
  ((3,true),[(1,true),(2,true)]),
  ((4,true),[(1,true),(2,true),(3,true)]),
  ((4,false),[(1,true),(3,true),(4,true)]),
  ((0,true),[(1,true),(2,true),(3,true),(4,true),(4,false)]),
  ((0,false),[(1,true),(2,true),(4,true),(4,false),(0,true)]),
  ((1,false),[(1,true),(2,true),(3,true),(4,false),(0,true),(0,false)]),
  ((2,false),[(1,true),(2,true),(3,true),(4,true),(4,false),(0,false),(1,false)]),
  ((3,false),[(2,true),(3,true),(4,true),(4,false),(0,true),(0,false),(1,false),(2,false)])]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 65536 in
theorem pentFull (L : Fin 5 × Bool → Finset (Fin 10)) (hL : ∀ i, pentFullT i < (L i).card) :
    ∃ c : Fin 5 × Bool → Fin 10, (∀ i, c i ∈ L i) ∧
    ∀ i j, IndexConflict Eq pentFullA i j → c i ≠ c j := by
  have hv : gridValue pentFullT pentFullR (fun _ => 0) ≠ 0 := by
    rw [Fast.correct]
    change Fast.evaluate [(3,[]),(3,[0]),(3,[1,0]),(3,[2,1,0]),(4,[3,1,0]),(4,[4,3,2,1,0]),(5,[5,4,2,1,0]),(5,[6,5,4,2,1,0]),(5,[7,6,5,4,3,1,0]),(5,[7,6,5,4,3,2,1,0])] [] ≠ 0
    decide +kernel
  obtain ⟨c, hc, edges⟩ := colouring pentFullT pentFullR (by decide) (by decide) (by decide) (by decide) (by decide) hv L hL
  have cover : ∀ i j, IndexConflict Eq pentFullA i j → (i,j) ∈ pairs pentFullR ∨ (j,i) ∈ pairs pentFullR := by decide
  exact ⟨c,hc,fun i j h => (cover i j h).elim (edges _) (fun h' => (edges _ h').symm)⟩

def hexT (i : Fin 6 × Bool) : ℕ :=
  if i.2 then ![2,1,3,3,3,3] i.1 else ![5,5,5,5,5,5] i.1

private def hexR : Rows (Fin 6 × Bool) := [
  ((1,true),[]),
  ((0,true),[(1,true)]),
  ((2,true),[(1,true)]),
  ((3,true),[(0,true),(2,true)]),
  ((4,true),[(1,true),(3,true)]),
  ((5,true),[(0,true),(2,true),(4,true)]),
  ((0,false),[(1,true),(0,true),(2,true),(5,true)]),
  ((1,false),[(1,true),(0,true),(2,true),(3,true),(0,false)]),
  ((2,false),[(1,true),(2,true),(3,true),(4,true),(0,false),(1,false)]),
  ((3,false),[(2,true),(3,true),(4,true),(5,true),(1,false),(2,false)]),
  ((4,false),[(0,true),(3,true),(4,true),(5,true),(0,false),(2,false),(3,false)]),
  ((5,false),[(1,true),(0,true),(4,true),(5,true),(0,false),(1,false),(3,false),(4,false)])]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 65536 in
theorem hex (L : Fin 6 × Bool → Finset (Fin 10)) (hL : ∀ i, hexT i < (L i).card) :
    ∃ c : Fin 6 × Bool → Fin 10, (∀ i, c i ∈ L i) ∧
    ∀ i j, IndexConflict Eq hexA i j → c i ≠ c j := by
  have hv : gridValue hexT hexR (fun _ => 0) ≠ 0 := by
    rw [Fast.correct]
    change Fast.evaluate [(1,[]),(2,[0]),(3,[1]),(3,[1,0]),(3,[3,0]),(3,[3,2,0]),(5,[5,4,3,0]),(5,[6,5,4,3,0]),(5,[7,5,4,3,1,0]),(5,[6,5,4,3,1,0]),(5,[8,6,5,4,3,1,0]),(5,[10,9,6,5,4,3,1,0])] [] ≠ 0
    decide +kernel
  obtain ⟨c, hc, edges⟩ := colouring hexT hexR (by decide) (by decide) (by decide) (by decide) (by decide) hv L hL
  have cover : ∀ i j, IndexConflict Eq hexA i j → (i,j) ∈ pairs hexR ∨ (j,i) ∈ pairs hexR := by decide
  exact ⟨c,hc,fun i j h => (cover i j h).elim (edges _) (fun h' => (edges _ h').symm)⟩

end StrongEdgeWork
end

section
namespace StrongEdgeWork

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An edge between two outside neighbours saves one forbidden colour on the first spoke. -/
theorem spoke_five [DecidableEq V] [DecidableRel (Conflict G)]
    (hΔ : G.maxDegree ≤ 3) {O : Finset (Sym2 V)} (hO : O ⊆ G.edgeFinset)
    {a b p q : V} (hap : G.Adj a p) (hbq : G.Adj b q) (hpq : G.Adj p q) (hqa : q ≠ a)
    (ha : ∀ f ∈ O, a ∉ f) (hb : ∀ f ∈ O, b ∉ f)
    (hpa : ∀ f ∈ O, ∀ y ∈ f, G.Adj a y → y = p) :
    (O.filter (Conflict G s(a,p))).card ≤ 5 := by
  let N := (G.neighborFinset p).erase a
  let N' := N.erase q
  have hq : q ∈ N := Finset.mem_erase.mpr ⟨hqa, (G.mem_neighborFinset _ _).mpr hpq⟩
  have hcard : N'.card ≤ 1 := by
    have := (G.degree_le_maxDegree p).trans hΔ
    simp [N',Finset.card_erase_of_mem hq,N,Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hap.symm)]
    omega
  have subs : O.filter (Conflict G s(a,p)) ⊆
      (O ∩ G.incidenceFinset q) ∪ N'.biUnion (fun y => G.incidenceFinset y) := by
    intro f hfilt
    obtain ⟨hf, hne, x, hx, y, hy, hxy⟩ := Finset.mem_filter.mp hfilt
    have he := G.mem_edgeFinset.mp (hO hf)
    have inc : p ∈ f → f ∈ side G p a := fun hp => side_of_incident G he hp (Sym2.eq_swap.trans_ne hne)
    have hs : f ∈ side G p a := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · have heq := hpa f hf y hy (hxy.resolve_left (fun h => ha f hf (h ▸ hy)))
        exact inc (heq ▸ hy)
      · rcases hxy with rfl | hp
        · exact inc hy
        · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_erase.mpr
            ⟨fun h => ha f hf (h ▸ hy),(G.mem_neighborFinset _ _).mpr hp⟩,
            (G.mem_incidenceFinset _ _).mpr ⟨he,hy⟩⟩
    obtain ⟨z,hz,hfz⟩ := Finset.mem_biUnion.mp hs
    by_cases h : z = q
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hf,h ▸ hfz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩,hfz⟩)
  have h' := Finset.card_biUnion_le_card_mul N' (fun y => G.incidenceFinset y) 3
    (fun z _ => (G.card_incidenceFinset_eq_degree z).le.trans ((G.degree_le_maxDegree z).trans hΔ))
  have h'' := boundary_incidence G hΔ hbq hb
  exact (Finset.card_le_card subs).trans <| (Finset.card_union_le _ _).trans
    (Nat.add_le_add h'' (h'.trans (Nat.mul_le_mul_right 3 hcard)))

end StrongEdgeWork
end

section
open SimpleGraph SimpleGraph.Walk

namespace StrongEdgeWork

theorem spokeGirth {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : cycleGraph (k+3) ↪g G)
    (s : Fin (k+3) → V) (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    {i j : Fin (k+3)} (hne : i ≠ j) :
    (s i = s j → G.girth ≤ (cycleGraph _).dist i j + 2) ∧
    (G.Adj (s i) (s j) → G.girth ≤ (cycleGraph _).dist i j + 3) := by
  obtain ⟨p,hp,hl⟩ := cycleGraph_connected.exists_path_of_dist i j
  let q := p.map f.toHom
  have hq : q.IsPath := hp.map f.injective
  have len : q.length = (cycleGraph _).dist i j := by simpa [q] using hl
  have pos : 0 < q.length := not_nil_iff_lt_length.mp (not_nil_of_ne (f.injective.ne hne))
  have outside (l : Fin (k+3)) : s l ∉ q.support := by
    intro h
    rw [show q.support = p.support.map f.toHom from Walk.support_map ..] at h
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    exact (hs l).2 ⟨a,ha⟩
  let arm := q.cons (hs i).1.symm
  have harp : arm.IsPath := hq.cons (outside i)
  have close {x y : V} (r : G.Walk x y) (hr : r.IsPath) (hn : 2 ≤ r.length) (h : G.Adj x y) :
      G.girth ≤ r.length+1 := by
    have hh : (r.cons h.symm).IsCycle := isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hr, by simp; omega⟩
    simpa using girth_le_length hh
  constructor
  · intro h
    have hh := close arm harp (by simp [arm]; omega) (h ▸ (hs j).1.symm)
    simp only [arm,Walk.length_cons] at hh
    omega
  · intro h
    let r := arm.cons h.symm
    have hr : r.IsPath := harp.cons (by
      simp only [arm, Walk.support_cons, List.mem_cons, not_or]
      exact ⟨h.ne.symm,outside j⟩)
    have hh := close r hr (by simp [r,arm]) (hs j).1.symm
    simp only [r,arm,Walk.length_cons] at hh
    omega

/-- For a pentagonal or longer shortest cycle adjacent rim vertices have nonadjacent spokes.
For a hexagonal or longer shortest cycle the same holds at distance two. -/
theorem spokeFar {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : cycleGraph (k+3) ↪g G)
    (s : Fin (k+3) → V) (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    {i j : Fin (k+3)} (h : G.Adj (s i) (s j)) :
    (5 ≤ G.girth → ¬ (cycleGraph _).Adj i j) ∧
    (6 ≤ G.girth → ¬ ∃ t, (cycleGraph _).Adj i t ∧ (cycleGraph _).Adj t j) := by
  have hbound := (spokeGirth f s hs (fun he => h.ne (congrArg s he))).2 h
  constructor
  · intro h5 h1
    rw [dist_eq_one_iff_adj.mpr h1] at hbound
    omega
  · rintro h6 ⟨t,hit,htj⟩
    have hh := (cycleGraph (k+3)).dist_le (htj.toWalk.cons hit)
    simp at hh
    omega

end StrongEdgeWork
end

section
open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph

namespace StrongEdgeWork

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem girthSix (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected) (hg : 6 ≤ G.girth)
    (f : cycleGraph 6 ↪g G) (s : Fin 6 → V)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i) (hi : Function.Injective s) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have cutoff : ∀ i j : Fin 6, i ≠ j → ¬(cycleGraph 6).Adj i j →
      (¬∃ k, (cycleGraph 6).Adj i k ∧ (cycleGraph 6).Adj k j) → hexA i j := by decide
  apply colourRim (k := 3) f s hΔ hconn (E := Eq) (fun _ _ h => hi h) (fun i j h =>
    cutoff i j (fun he => h.ne (congrArg s he))
      ((spokeFar f s hs h).1 (by omega)) ((spokeFar f s hs h).2 hg)) hs ht
  intro L hr hp
  apply hex
  have hcap : ∀ i : Fin 6, hexT (i,false) < 6 ∧ hexT (i,true) < 4 := by decide
  rintro ⟨i,b⟩
  cases b
  · exact ((hcap i).1).trans_le (hr i)
  · exact ((hcap i).2).trans_le (hp i)

theorem girthFive (hΔ : G.maxDegree ≤ 3) (hconn : G.Preconnected)
    (f : cycleGraph 5 ↪g G) (s : Fin 5 → V)
    (hs : ∀ i, G.Adj (f i) (s i) ∧ s i ∉ Set.range f)
    (ht : ∀ i y, G.Adj (f i) y → (∃ j, f j = y) ∨ y = s i) (hi : Function.Injective s) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  by_cases hlink : G.Adj (s 0) (s 2)
  · obtain ⟨O,c,L,ho,hc,hL,hr,hp⟩ := rimLists G hΔ hconn f s (fun i => (hs i).1) ht
    have avoid i (e : Sym2 V) (he : e ∈ O) : f i ∉ e := ((ho e).mp he).2 i
    have hbound := spoke_five G hΔ (fun e he => ((ho e).mp he).1) (hs 0).1 (hs 2).1 hlink
      (fun he => (hs 2).2 ⟨0,he.symm⟩) (avoid 0) (avoid 2) (by
        intro e he y hy had
        obtain ⟨j,rfl⟩ | h := ht 0 y had
        · exact (avoid j e he hy).elim
        · exact h)
    have hp0 : 5 ≤ (L s(f 0,s 0)).card := by
      rw [hL, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have := (Finset.card_image_le (f := c)).trans hbound
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    let lists i := L (indexedEdge (k := 2) f s i)
    have caps : (∀ i : Fin 5, pentFullT (i,false) < 6) ∧ pentFullT (0,true) < 5 ∧
        ∀ i : Fin 5, i ≠ 0 → pentFullT (i,true) < 4 := by decide
    obtain ⟨d,hd,hgood⟩ := pentFull lists (by
      rintro ⟨i,b⟩
      cases b
      · exact (caps.1 i).trans_le (hr i (i+1))
      · by_cases h : i = 0
        · subst i; exact caps.2.1.trans_le hp0
        · exact (caps.2.2 i h).trans_le (hp i))
    apply colourRimOfLists (k := 2) f s (E := Eq) (fun _ _ h => hi h) (A := pentFullA) (fun _ _ _ => trivial) hs ht ho hc d hgood
    intro i
    have h : d i ∈ L (indexedEdge f s i) := hd i
    rw [hL] at h
    exact (Finset.mem_sdiff.mp h).2
  · have hadj (i j : Fin 5) (h : G.Adj (s i) (s j)) : pentMissingA i j := by
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hlink h
      · exact hlink h.symm
    apply colourRim (k := 2) f s hΔ hconn (E := Eq) (fun _ _ h => hi h) hadj hs ht
    intro L hr hp
    apply pentMissing
    have caps : ∀ i : Fin 5, pentMissingT (i,false) < 6 ∧ pentMissingT (i,true) < 4 := by decide
    rintro ⟨i,b⟩
    cases b
    · exact (caps i).1.trans_le (hr i)
    · exact (caps i).2.trans_le (hp i)

end StrongEdgeWork
end

section
namespace OMA.StrongEdge
open MvPolynomial

variable {I S A V R : Type*} [Fintype I] [Fintype S] [Fintype A] [CommSemiring R]
variable [DecidableEq I] [DecidableEq S] [DecidableEq V]

theorem count_transitions (σ : I → I) (step : I → S → A → S → Prop)
    [∀ i s a, DecidablePred (step i s a)]
    (canon : (I → A) → I → S) (valid : (I → A) → Prop) [DecidablePred valid]
    (h : ∀ a s, (∀ i, step i (s i) (a i) (s (σ i))) ↔ s = canon a ∧ valid a) :
    (∑ s : I → S, ∏ i, ∑ a, if step i (s i) a (s (σ i)) then (1:R) else 0) =
    ∑ a : I → A, if valid a then 1 else 0 := by
  classical
  simp_rw [Fintype.prod_sum, Fintype.prod_boole, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : valid a <;> simp [ha]

theorem localFactor_coefficient (m : I → A → V →₀ ℕ) (t : V →₀ ℕ) :
    (∏ i, ∑ a, monomial (m i a) (1 : R)).coeff t =
    ∑ a : I → A, if (∑ i, m i (a i)) = t then 1 else 0 := by
  classical
  rw [Fintype.prod_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (s : Finset I) : (∏ i ∈ s, monomial (m i (a i)) (1:R)) =
      monomial (∑ i ∈ s, m i (a i)) 1 := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, monomial_mul]
  rw [h, coeff_monomial]

theorem transfer_coefficient (σ : I → I) (step : I → S → A → S → Prop)
    [∀ i s a, DecidablePred (step i s a)] (canon : (I → A) → I → S)
    (m : I → A → V →₀ ℕ) (t : V →₀ ℕ)
    (h : ∀ a s, (∀ i, step i (s i) (a i) (s (σ i))) ↔
      s = canon a ∧ (∑ i, m i (a i)) = t) :
    (∏ i, ∑ a, monomial (m i a) (1 : R)).coeff t =
    ∑ s : I → S, ∏ i, ∑ a, if step i (s i) a (s (σ i)) then 1 else 0 := by
  rw [localFactor_coefficient]
  exact (count_transitions σ step canon _ h).symm

end OMA.StrongEdge

namespace OMA.StrongEdge

structure Contribution where
  head : Bool → ℕ
  mid : Bool → ℕ
  tail : Bool → ℕ

variable {I A S : Type*} [Fintype I] [DecidableEq I]

noncomputable def placeContribution (σ : Equiv.Perm I) (i : I) (c : Contribution) :
    (I × Bool) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun ⟨j,b⟩ =>
  (if i = j then c.head b else 0) +
    (if i = σ.symm j then c.mid b else 0) +
    (if i = σ.symm (σ.symm j) then c.tail b else 0)

lemma placed_sum (σ : Equiv.Perm I) (f : I → Contribution) (i : I) (b : Bool) :
    (∑ j, placeContribution σ j (f j)) (i,b) =
      (f i).head b + (f (σ.symm i)).mid b + (f (σ.symm (σ.symm i))).tail b := by
  simp [placeContribution, Finset.sum_apply, Finset.sum_add_distrib]

def StepValid (shead stail : S → Bool → ℕ) (t : (I × Bool) →₀ ℕ)
    (i : I) (s : S) (c : Contribution) (s' : S) : Prop :=
  (∀ b, shead s b + c.head b = t (i,b)) ∧
  (∀ b, stail s b + c.mid b = shead s' b) ∧
  (∀ b, c.tail b = stail s' b)

theorem cyclic_steps_iff (σ : Equiv.Perm I) (t : (I × Bool) →₀ ℕ) (f : I → Contribution)
    (shead stail : S → Bool → ℕ)
    (extS : ∀ u v, (∀ b, shead u b = shead v b) → (∀ b, stail u b = stail v b) → u = v)
    (s lookup : I → S)
    (h0 : ∀ i b, shead (lookup i) b =
      (f (σ.symm i)).mid b + (f (σ.symm (σ.symm i))).tail b)
    (h1 : ∀ i b, stail (lookup i) b = (f (σ.symm i)).tail b) :
    (∀ i, StepValid shead stail t i (s i) (f i) (s (σ i))) ↔
      s = lookup ∧ (∑ i, placeContribution σ i (f i)) = t := by
  constructor
  · intro h
    have tailEq (i b) : stail (s i) b = (f (σ.symm i)).tail b := by
      simpa using ((h (σ.symm i)).2.2 b).symm
    have headEq (i b) : shead (s i) b =
        (f (σ.symm i)).mid b + (f (σ.symm (σ.symm i))).tail b := by
      simpa [tailEq, add_comm] using ((h (σ.symm i)).2.1 b).symm
    refine ⟨funext fun i => extS _ _ (fun b => (headEq i b).trans (h0 i b).symm)
      (fun b => (tailEq i b).trans (h1 i b).symm), ?_⟩
    ext ⟨i,b⟩
    rw [placed_sum, ← (h i).1 b, headEq]
    omega
  · rintro ⟨rfl, ht⟩ i
    constructor
    · intro b
      simp only [← ht, placed_sum, h0]
      omega
    · constructor
      · intro b
        simp [h0, h1, add_comm]
      · intro b
        simp [h1]

end OMA.StrongEdge
end

section
namespace OMA.StrongEdge.CycleTransfer

/- A term records the six exponents, in base sixteen and in the order
   x, y, x', y', x'', y''. The unsigned expansion takes place in characteristic two. -/
def localTerms : List Nat :=
  let factors : List (Nat × Nat) :=
    [(0, 2), (0, 4), (0, 1), (0, 3), (0, 5), (2, 1), (1, 3)]
  factors.foldl (init := [0]) fun ts f =>
    ts.flatMap fun t => [t + 16 ^ f.1, t + 16 ^ f.2]

/- States pack the next four accumulated exponents into 2,2,1,1 bits. -/
def unpack (s : Nat) : Nat :=
  s / 16 + 16 * (s / 4 % 4) + 256 * (s / 2 % 2) + 4096 * (s % 2)

def pack (t : Nat) : Nat :=
  16 * (t / 256 % 16) + 4 * (t / 4096 % 16) +
    2 * (t / 65536 % 16) + t / 1048576 % 16

abbrev Mat := List Nat

def transfer (p q : Nat) : Mat :=
  (List.range 64).map fun s =>
    localTerms.foldl (init := 0) fun r m =>
      let t := unpack s + m
      if t % 256 = p + 16 * q then r ^^^ (1 <<< pack t) else r

def rowMul : Nat → List Nat → Nat
  | _, [] => 0
  | r, h :: t => (if r % 2 = 1 then h else 0) ^^^ rowMul (r / 2) t

def product (a b : Mat) : Mat := a.map (rowMul · b)

/-- After seven sites, only two rows survive modulo two. Their common support
has one index in common with the row indices, giving trace one. -/
def boundary : Mat :=
  (List.range 64).map fun i =>
    if i = 47 ∨ i = 62 then (1 <<< 47) + (1 <<< 59) else 0

def initialTransfer : Mat :=
  ([(4,3), (5,3), (5,3), (4,0), (4,3), (4,3)] : List (Nat × Nat)).foldl
    (fun a pq => product a (transfer pq.1 pq.2)) (transfer 5 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem prefix_eq : initialTransfer = boundary := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem boundary_step : product boundary (transfer 4 3) = boundary := by decide

def iterate : Nat → Mat
  | 0 => initialTransfer
  | n + 1 => product (iterate n) (transfer 4 3)

theorem iterate_eq (n : Nat) : iterate n = boundary := by
  induction n with
  | zero => exact prefix_eq
  | succ n ih => simp only [iterate, ih, boundary_step]

def trace (a : Mat) : Nat :=
  (a.zipIdx).foldl (init := 0) fun r t => r ^^^ ((t.1 >>> t.2) % 2)

theorem trace_iterate (n : Nat) : trace (iterate n) = 1 := by
  rw [iterate_eq]
  decide

end OMA.StrongEdge.CycleTransfer

namespace OMA.StrongEdge.CycleTransfer

def bit (r j : Nat) : ZMod 2 := if r.testBit j then 1 else 0

private theorem bit_xor (r s j : Nat) : bit (r ^^^ s) j = bit r j + bit s j := by
  simp only [bit, Nat.testBit_xor]
  cases r.testBit j <;> cases s.testBit j <;> decide

private theorem bit_row (r : Nat) (rows : List Nat) (j : Nat) :
    bit (rowMul r rows) j = ∑ i : Fin rows.length, bit r i * bit (rows.get i) j := by
  induction rows generalizing r with
  | nil => simp [rowMul, bit]
  | cons h rows ih =>
    rw [rowMul, bit_xor, ih]
    change _ = ∑ i : Fin (rows.length + 1), bit r i * bit ((h :: rows).get i) j
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero,
      Fin.val_succ, bit, Nat.testBit_zero, decide_eq_true_eq, Nat.testBit_div_two]
    by_cases hr : r % 2 = 1 <;> simp [hr]
    rfl

def asMatrix (rows : Mat) : Matrix (Fin 64) (Fin 64) (ZMod 2) :=
  fun i j => bit (rows.getD i 0) j

theorem product_asMatrix (a b : Mat) (ha : a.length = 64) (hb : b.length = 64) :
    asMatrix (product a b) = asMatrix a * asMatrix b := by
  ext i j
  have hi : (i : ℕ) < a.length := by simp [ha]
  simp only [asMatrix, product, Matrix.mul_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, bit_row]
  refine Fintype.sum_equiv (finCongr hb) _ _ (fun k => ?_)
  change bit a[i] (↑k) * bit b[↑k] (↑j) =
    bit (a.getD ↑i 0) (↑k) * bit (b.getD ↑k 0) (↑j)
  simp only [List.getD_eq_getElem a 0 hi, List.getD_eq_getElem b 0 k.isLt]
  rfl

set_option maxRecDepth 100000 in
theorem trace_asMatrix_iterate (n : Nat) : (asMatrix (iterate n)).trace = 1 := by
  rw [iterate_eq]
  decide

end OMA.StrongEdge.CycleTransfer
end

section
namespace OMA.StrongEdge
open CycleTransfer

def choiceWord (a : Fin 128) : ℕ := localTerms.getD a 0

def cycleChoice (a : Fin 128) : Contribution where
  head b := if b then choiceWord a / 16 % 16 else choiceWord a % 16
  mid b := if b then choiceWord a / 4096 % 16 else choiceWord a / 256 % 16
  tail b := if b then choiceWord a / 1048576 % 16 else choiceWord a / 65536 % 16

def stateHead (s : Fin 64) (b : Bool) : ℕ :=
  if b then (s : ℕ) / 4 % 4 else (s : ℕ) / 16
def stateTail (s : Fin 64) (b : Bool) : ℕ :=
  if b then (s : ℕ) % 2 else (s : ℕ) / 2 % 2

private theorem choice_bounds (a : Fin 128) :
    (choiceWord a < 16777216 ∧
      (∀ b, (cycleChoice a).mid b ≤ 2) ∧
      (∀ b, (cycleChoice a).tail b ≤ 1) ∧
      (cycleChoice a).head false ≤ 5 ∧ (cycleChoice a).head true ≤ 3) := by
  revert a
  decide

theorem state_ext (s t : Fin 64) (h : ∀ b, stateHead s b = stateHead t b)
    (g : ∀ b, stateTail s b = stateTail t b) : s = t := by
  have h0 := h false
  have h1 := h true
  have g0 := g false
  have g1 := g true
  simp [stateHead, stateTail] at *
  apply Fin.ext
  omega

def canonical (a b : Fin 128) : Fin 64 :=
  let v := 16*((cycleChoice a).mid false + (cycleChoice b).tail false) +
     4*((cycleChoice a).mid true + (cycleChoice b).tail true) +
     2*(cycleChoice a).tail false + (cycleChoice a).tail true
  ⟨v, by
    have ha := choice_bounds a
    have hb := choice_bounds b
    dsimp [v]
    have := ha.2.1 false
    have := ha.2.1 true
    have := ha.2.2.1 false
    have := ha.2.2.1 true
    have := hb.2.2.1 false
    have := hb.2.2.1 true
    omega⟩

lemma canonical_decode (a b : Fin 128) :
    (∀ k, stateHead (canonical a b) k = (cycleChoice a).mid k + (cycleChoice b).tail k) ∧
    (∀ k, stateTail (canonical a b) k = (cycleChoice a).tail k) := by
  have ha := choice_bounds a
  have hb := choice_bounds b
  have := ha.2.1 false
  have := ha.2.1 true
  have := ha.2.2.1 false
  have := ha.2.2.1 true
  have := hb.2.2.1 false
  have := hb.2.2.1 true
  constructor <;> intro k <;> cases k <;> simp [stateHead, stateTail, canonical] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma carry_fields (s : Fin 64) (a : Fin 128) :
    let w := unpack s + choiceWord a
    w % 256 = stateHead s false + (cycleChoice a).head false +
         16*(stateHead s true + (cycleChoice a).head true) ∧
    pack w = 16*(stateTail s false + (cycleChoice a).mid false) +
         4*(stateTail s true + (cycleChoice a).mid true) +
         2*(cycleChoice a).tail false + (cycleChoice a).tail true := by
  revert s a
  decide

def StepData (p q : Nat) (s : Fin 64) (a : Fin 128) (t : Fin 64) : Prop :=
  (∀ b, stateHead s b + (cycleChoice a).head b = (if b then q else p)) ∧
  (∀ b, stateTail s b + (cycleChoice a).mid b = stateHead t b) ∧
  (∀ b, (cycleChoice a).tail b = stateTail t b)

instance (p q : Nat) (s t : Fin 64) (a : Fin 128) : Decidable (StepData p q s a t) := by
  unfold StepData
  infer_instance

theorem step_iff (p q : Nat) (hp : p < 16) (s t : Fin 64) (a : Fin 128) :
    ((unpack s + choiceWord a) % 256 = p + 16*q ∧ pack (unpack s + choiceWord a) = t) ↔
    StepData p q s a t := by
  have f := carry_fields s a
  rw [f.1, f.2]
  have hs := s.isLt
  have ht := t.isLt
  have ha := choice_bounds a
  have := ha.2.1 false
  have := ha.2.1 true
  have := ha.2.2.1 false
  have := ha.2.2.1 true
  simp only [StepData, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, stateHead, stateTail]
  omega

end OMA.StrongEdge
end

section
open SimpleGraph
namespace StrongEdgeWork

def localPairsOf {I : Type*} (σ : I → I) (i : I) : List ((I × Bool) × (I × Bool)) :=
  let x (j : I) := (j,false)
  let y (j : I) := (j,true)
  [(x i,x (σ i)),(x i,x (σ (σ i))),(x i,y i),(x i,y (σ i)),
   (x i,y (σ (σ i))),(x (σ i),y i),(y i,y (σ i))]

abbrev localPairs {n : ℕ} [NeZero n] (i : Fin n) := localPairsOf (· + 1) i

private theorem cycleStep {k : ℕ} {i j : Fin (k+3)} :
    (cycleGraph _).Adj i j ↔ i = j+1 ∨ j = i+1 := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']

/-- The seven local factors per position cover all conflicts when outside neighbours
are pairwise distinct and independent. -/
theorem coveredByLocalPairs {k : ℕ} (a b : Fin (k+3) × Bool)
    (h : IndexConflict (· = ·) (fun _ _ => False) a b) :
    ∃ i, (a,b) ∈ localPairs i ∨ (b,a) ∈ localPairs i := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_contra! hh
  have hi := hh i
  have hj := hh j
  cases x <;> cases y <;>
    simp only [IndexConflict, otherIndex, indexNear, cycleStep, localPairs, localPairsOf,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, and_false, true_and, and_true, not_or, not_false_eq_true] at *
    <;> grind

end StrongEdgeWork
end

section
open MvPolynomial
namespace OMA.StrongEdge

/-- Local coordinate chosen by one of the seven factors, with false choosing its
first endpoint and true its second. -/
def factorSlot (j : Fin 7) (b : Bool) : Fin 6 :=
  if b then ![2,4,1,3,5,1,3] j else ![0,0,0,0,0,2,1] j

def factorBits (a : Fin 128) (j : Fin 7) : Bool := a.val.testBit (6-j.val)

private def fromBits (v : Fin 7 → Bool) : Fin 128 :=
  Fin.ofNat _ (∑ j, if v j then 2^(6-j.val) else 0)

set_option maxRecDepth 100000 in
private def bitEquiv : Fin 128 ≃ (Fin 7 → Bool) where
  toFun := factorBits
  invFun := fromBits
  left_inv := by decide
  right_inv := by
    intro f
    funext j
    revert f j
    decide

def slotCount (a : Fin 128) (r : Fin 6) : ℕ :=
  ∑ j : Fin 7, if factorSlot j (factorBits a j) = r then 1 else 0

private theorem collectSlots {J : Type*} (z : Fin 6 → J) (a : Fin 128) :
    (∑ j : Fin 7, Finsupp.single (z (factorSlot j (factorBits a j))) (1:ℕ)) =
      ∑ r : Fin 6, Finsupp.single (z r) (slotCount a r) := by
  classical
  simp only [slotCount, Finsupp.single_finsetSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [apply_ite, Finsupp.single_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem colouredFactors {J : Type*} (z : Fin 6 → J) :
    (∏ j : Fin 7, (X (R := ZMod 2) (z (factorSlot j false)) - X (z (factorSlot j true)))) =
      ∑ a : Fin 128, monomial (∑ r : Fin 6, Finsupp.single (z r) (slotCount a r)) 1 := by
  classical
  have expand (j : Fin 7) : (X (R := ZMod 2) (z (factorSlot j false)) - X (z (factorSlot j true))) =
      ∑ b : Bool, X (z (factorSlot j b)) := by
    rw [CharTwo.sub_eq_add, Fintype.sum_bool, add_comm]
  simp_rw [expand]
  rw [Fintype.prod_sum, ← bitEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [← collectSlots, monomial_sum_one]
  rfl

end OMA.StrongEdge
end

section
open MvPolynomial StrongEdgeWork
namespace OMA.StrongEdge

def localDigit (a : Fin 128) : Fin 6 → ℕ :=
  let c := cycleChoice a
  ![c.head false, c.head true, c.mid false, c.mid true, c.tail false, c.tail true]

set_option maxRecDepth 100000 in
private theorem digit_counts : ∀ a r, slotCount a r = localDigit a r := by decide

def site {I : Type*} (σ : Equiv.Perm I) (i : I) : Fin 6 → I × Bool :=
  ![(i,false),(i,true),(σ i,false),(σ i,true),(σ (σ i),false),(σ (σ i),true)]

private theorem place_digits {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (i : I) (a : Fin 128) :
    (∑ r : Fin 6, Finsupp.single (site σ i r) (slotCount a r)) =
      placeContribution σ i (cycleChoice a) := by
  ext ⟨j,b⟩
  simp only [digit_counts]
  cases b <;>
    simp [Fin.sum_univ_succ, site, localDigit, Finsupp.single_apply, placeContribution,
      Equiv.eq_symm_apply, Nat.add_assoc]

/-- The polynomial whose monomials are generated by the packed local transfer
is exactly the strong-colouring polynomial of the seven local pairs. -/
theorem localPairs_expansion {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) (i : I) :
    (conflictPolynomial (localPairsOf σ i) : MvPolynomial (I × Bool) (ZMod 2)) =
      ∑ a : Fin 128, monomial (placeContribution σ i (cycleChoice a)) 1 := by
  simp_rw [← place_digits]
  rw [← colouredFactors]
  simp [conflictPolynomial, localPairsOf, factorSlot, site, Fin.prod_univ_succ]

end OMA.StrongEdge
end

section
open OMA.StrongEdge MvPolynomial OMA.S_opg_strong_edge_colouring_conjecture
namespace StrongEdgeWork

theorem homogeneousConflict {I R : Type*} [CommRing R] (E : List (I × I)) :
    (conflictPolynomial E : MvPolynomial I R).IsHomogeneous E.length := by
  induction E with
  | nil => exact isHomogeneous_one I R
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simpa only [conflictPolynomial, List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm] using
      (((isHomogeneous_X R u).sub (isHomogeneous_X R v)).mul ih)

private theorem flattenPolynomial {I R : Type*} [CommRing R] (L : List (List (I × I))) :
    (conflictPolynomial L.flatten : MvPolynomial I R) = (L.map conflictPolynomial).prod := by
  induction L with
  | nil => rfl
  | cons e E ih =>
    change conflictPolynomial (e ++ E.flatten) = conflictPolynomial e * (E.map conflictPolynomial).prod
    rw [← ih]
    simp [conflictPolynomial]

theorem ringLists_of_nonzero {k : ℕ} (t : (Fin (k+3) × Bool) →₀ ℕ)
    (hcoeff : (∏ i : Fin (k+3), (conflictPolynomial (localPairs i) :
      MvPolynomial (Fin (k+3) × Bool) (ZMod 2))).coeff t ≠ 0)
    (ht : ∀ i, t (i,false) ≤ 5 ∧ t (i,true) ≤ 3)
    (L : Fin (k+3) × Bool → Finset (Fin 10))
    (hLx : ∀ i, 6 ≤ (L (i,false)).card) (hLy : ∀ i, 4 ≤ (L (i,true)).card) :
    ∃ d : Fin (k+3) × Bool → Fin 10, (∀ i, d i ∈ L i) ∧
      ∀ i j, IndexConflict (· = ·) (fun _ _ => False) i j → d i ≠ d j := by
  let E := (List.ofFn (localPairs (n := k+3))).flatten
  have hE : (conflictPolynomial E : MvPolynomial (Fin (k+3) × Bool) (ZMod 2)).coeff t ≠ 0 := by
    simpa only [E, flattenPolynomial, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using hcoeff
  have hdeg : t.degree = E.length := by
    by_contra h
    exact hE ((homogeneousConflict E).coeff_eq_zero h)
  obtain ⟨d, hd, hproper⟩ := listColouring_of_odd_orientations E L t hdeg.ge
    (by rwa [orientationCount_eq]) (by
      rintro ⟨i,b⟩
      cases b
      · exact (ht i).1.trans_lt (hLx i)
      · exact (ht i).2.trans_lt (hLy i))
  refine ⟨d,hd,?_⟩
  have incl (i : Fin (k+3)) {a} (ha : a ∈ localPairs i) : a ∈ E :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ha⟩
  intro a b h
  obtain ⟨i, h | h⟩ := coveredByLocalPairs a b h
  · exact hproper _ (incl i h)
  · exact (hproper _ (incl i h)).symm

end StrongEdgeWork
end

section
namespace OMA.StrongEdge

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]

omit [DecidableEq S] in
private theorem cons_sum {n : ℕ} (f : (Fin (n+1) → S) → R) :
    (∑ p, f p) = ∑ x, ∑ p : Fin n → S, f (Fin.cons x p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem matrix_path {n : ℕ} (M : Fin (n+1) → Matrix S S R) (u v : S) :
    (List.ofFn M).prod u v = ∑ p : Fin n → S, ∏ i,
      M i (Fin.cons (α := fun _ => S) u p i) (Fin.snoc (α := fun _ => S) p v i) := by
  induction n generalizing u with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, cons_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp

theorem matrix_cycle {n : ℕ} (M : Fin (n+1) → Matrix S S R) :
    (List.ofFn M).prod.trace =
      ∑ s : Fin (n+1) → S, ∏ i, M i (s i) (s (i+1)) := by
  rw [Matrix.trace, cons_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, matrix_path]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.coeSucc_eq_succ]

end OMA.StrongEdge
end

section
namespace OMA.StrongEdge.CycleTransfer
open OMA.StrongEdge

private def addWord (s p q r m : Nat) : Nat :=
  let v := unpack s + m
  if v % 256 = p + 16*q then r ^^^ (1 <<< pack v) else r

private def termIndicator (s p q t m : Nat) : ZMod 2 :=
  let v := unpack s + m
  if v % 256 = p + 16*q ∧ pack v = t then 1 else 0

private lemma foldWords (s p q t r : Nat) (words : List Nat) :
    bit (words.foldl (addWord s p q) r) t =
     bit r t + (words.map (termIndicator s p q t)).sum := by
  induction words generalizing r with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    simp only [addWord, termIndicator]
    by_cases h : (unpack s + w) % 256 = p + 16*q
    · simp only [h, ↓reduceIte, true_and, bit, Nat.testBit_xor, Nat.shiftLeft_eq,
        one_mul, Nat.testBit_two_pow]
      by_cases ht : pack (unpack s+w) = t <;> cases r.testBit t <;> simp [ht]
      decide
    · simp [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem asMatrix_transfer (p q : Nat) (hp : p < 16) (s t : Fin 64) :
    asMatrix (transfer p q) s t =
    ∑ a : Fin 128, if StepData p q s a t then 1 else 0 := by
  simp only [asMatrix, transfer]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  change bit (localTerms.foldl (addWord s p q) 0) t = _
  rw [foldWords]
  have hrep : localTerms = List.ofFn choiceWord := by decide
  rw [hrep, List.map_ofFn, List.sum_ofFn]
  simp only [bit, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Function.comp_apply, termIndicator, step_iff p q hp]

end OMA.StrongEdge.CycleTransfer
end

section
namespace OMA.StrongEdge
open CycleTransfer

abbrev cycleStart : List (Nat × Nat) := [(5,3),(4,3),(5,3),(5,3),(4,0),(4,3),(4,3)]

def cycleTargets (k : Nat) : List (Nat × Nat) := cycleStart ++ List.replicate k (4,3)
@[simp] theorem cycleTargets_len (k : Nat) : (cycleTargets k).length = k + 7 := by
  simp [cycleTargets, cycleStart]

def exponentPair {k : Nat} (i : Fin (k+7)) : Nat × Nat := (cycleTargets k).getD i (0,0)

theorem ofFn_site (k : Nat) : List.ofFn (exponentPair (k := k)) = cycleTargets k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn hi]
    exact List.getD_eq_getElem _ _ hj

def siteMatrix (pq : Nat × Nat) : Matrix (Fin 64) (Fin 64) (ZMod 2) :=
  asMatrix (transfer pq.1 pq.2)

private theorem transfer_len (p q : Nat) : (transfer p q).length = 64 := by simp [transfer]
private theorem product_len (a b : Mat) : (product a b).length = a.length := by simp [product]

private theorem asMatrix_fold (a : Mat) (ha : a.length = 64) (l : List (Nat × Nat)) :
    asMatrix (l.foldl (fun b c => product b (transfer c.1 c.2)) a) =
      asMatrix a * (l.map siteMatrix).prod := by
  induction l generalizing a with
  | nil => simp
  | cons h l ih =>
    rw [List.foldl_cons, ih _ (by simpa [product_len] using ha),
      product_asMatrix _ _ ha (transfer_len ..), List.map_cons, List.prod_cons, mul_assoc]
    rfl

private theorem initial_asMatrix : asMatrix initialTransfer = (cycleStart.map siteMatrix).prod := by
  unfold initialTransfer
  rw [asMatrix_fold _ (transfer_len ..)]
  rfl

private theorem iterate_len (k : Nat) : (iterate k).length = 64 := by
  rw [iterate_eq]
  simp [boundary]

theorem cycle_matrix (k : Nat) : (List.ofFn (fun i : Fin (k+7) => siteMatrix (exponentPair i))).prod =
    asMatrix (iterate k) := by
  rw [← Function.comp_def, ← List.map_ofFn, ofFn_site]
  induction k with
  | zero => simpa [cycleTargets, iterate] using initial_asMatrix.symm
  | succ k ih =>
    have h : cycleTargets (k+1) = cycleTargets k ++ [(4,3)] := by
      simp [cycleTargets, List.replicate_succ']
    rw [h, List.map_append, List.prod_append, ih, iterate,
      product_asMatrix _ _ (iterate_len k) (transfer_len ..)]
    simp [siteMatrix]

noncomputable def cycleExponents (k : Nat) : (Fin (k+7) × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ⟨i,b⟩ => if b then (exponentPair i).2 else (exponentPair i).1

theorem siteBounds {k : Nat} (i : Fin (k+7)) : (exponentPair i).1 ≤ 5 ∧ (exponentPair i).2 ≤ 3 := by
  have hi : (i : Nat) < (cycleTargets k).length := by simp
  have hm : exponentPair i ∈ cycleTargets k := by
    simp only [exponentPair, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem ..
  rcases List.mem_append.mp hm with h | h
  · have hs : ∀ z ∈ cycleStart, z.1 ≤ 5 ∧ z.2 ≤ 3 := by decide
    exact hs _ h
  · rw [(List.mem_replicate.mp h).2]
    decide

end OMA.StrongEdge

namespace OMA.StrongEdge
open CycleTransfer MvPolynomial

def cyclicSucc (k : Nat) : Equiv.Perm (Fin (k+7)) := Equiv.addRight 1

/-- The first seven prescribed exponent pairs give the boundary matrix of trace one.
All subsequent sites use the pair (4,3), whose transition fixes that matrix. -/
theorem long_cycle_coefficient (k : Nat) :
    (∏ i, ∑ a : Fin 128, monomial
      (placeContribution (cyclicSucc k) i (cycleChoice a)) (1 : ZMod 2)).coeff (cycleExponents k) =
      1 := by
  let σ := cyclicSucc k
  let lookup (a : Fin (k+7) → Fin 128) (i : Fin (k+7)) :=
    canonical (a (σ.symm i)) (a (σ.symm (σ.symm i)))
  let step (i : Fin (k+7)) (s : Fin 64) (a : Fin 128) (t : Fin 64) :=
    StepData (exponentPair i).1 (exponentPair i).2 s a t
  have hc (a : Fin (k+7) → Fin 128) (s : Fin (k+7) → Fin 64) :
      (∀ i, step i (s i) (a i) (s (σ i))) ↔
       s = lookup a ∧ ∑ i, placeContribution σ i (cycleChoice (a i)) = cycleExponents k := by
    simpa only [step, StepData, StepValid, cycleExponents,
      Finsupp.coe_equivFunOnFinite_symm] using
      (cyclic_steps_iff σ (cycleExponents k) (fun i => cycleChoice (a i)) stateHead stateTail
        state_ext s (lookup a)
        (fun i b => (canonical_decode (a (σ.symm i)) (a (σ.symm (σ.symm i)))).1 b)
        (fun i b => (canonical_decode (a (σ.symm i)) (a (σ.symm (σ.symm i)))).2 b))
  rw [transfer_coefficient σ step lookup _ _ hc]
  have he (s : Fin (k+7) → Fin 64) (i : Fin (k+7)) :
      (∑ a : Fin 128, if step i (s i) a (s (σ i)) then (1 : ZMod 2) else 0) =
        siteMatrix (exponentPair i) (s i) (s (i+1)) :=
    (asMatrix_transfer _ _ (by have := (siteBounds i).1; omega) _ _).symm
  simp_rw [he]
  rw [← matrix_cycle (n := k+6), cycle_matrix, trace_asMatrix_iterate]

end OMA.StrongEdge
end

section
open OMA.StrongEdge MvPolynomial SimpleGraph OMA.S_opg_strong_edge_colouring_conjecture
namespace StrongEdgeWork

theorem longCycleLists (k : ℕ) (L : Fin (k+7) × Bool → Finset (Fin 10))
    (hLx : ∀ i, 6 ≤ (L (i,false)).card) (hLy : ∀ i, 4 ≤ (L (i,true)).card) :
    ∃ d : Fin (k+7) × Bool → Fin 10, (∀ i, d i ∈ L i) ∧
      ∀ i j, IndexConflict (· = ·) (fun _ _ => False) i j → d i ≠ d j := by
  apply ringLists_of_nonzero (k := k+4) (cycleExponents k) _ _ L hLx hLy
  · have h (i : Fin (k+7)) : (conflictPolynomial (localPairs i) :
        MvPolynomial (Fin (k+7) × Bool) (ZMod 2)) =
      ∑ a : Fin 128, monomial (placeContribution (cyclicSucc k) i (cycleChoice a)) 1 :=
      localPairs_expansion (cyclicSucc k) i
    simp_rw [h]
    rw [long_cycle_coefficient]
    decide
  · intro i
    exact siteBounds i

theorem longGirthCubic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ i, G.degree i = 3) (hg : 7 ≤ G.girth) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have := hc.nonempty
  have hΔ := G.maxDegree_le_of_forall_degree_le 3 (fun i => (hd i).le)
  obtain ⟨k,hk,hf⟩ := shortestRim hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
  rw [Nat.add_comm 4 m] at hf
  obtain ⟨f,s,hs,hinj,hind⟩ := hf
  exact colourRim f s hΔ hc.preconnected (fun _ _ h => hinj (by omega) h)
    (fun i j => hind hg i j) hs (thirdNeighbour f s hs (fun i => hd (f i))) (longCycleLists m)

end StrongEdgeWork
end

section
open SimpleGraph StrongEdgeWork

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1.H1 := by
  apply h1_of_triangleFreeCubic
  intro V _ G _ hc hd ht
  have := hc.nonempty
  have hΔ := G.maxDegree_le_of_forall_degree_le 3 (fun i => (hd i).le)
  by_cases hlong : 7 ≤ G.girth
  · exact longGirthCubic G hc hd hlong
  obtain ⟨k,hk,f,s,hs,hi,_⟩ := shortestRim hd
  have hlast := thirdNeighbour f s hs (fun i => hd (f i))
  have hsmall : k ≤ 3 := by omega
  interval_cases k
  · exact (ht (f 0) (f 1) (f 2) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))).elim
  · exact colourSquare G hΔ hc.preconnected f s hs hlast
  · exact girthFive G hΔ hc.preconnected f s hs hlast (hi (by omega))
  · exact girthSix G hΔ hc.preconnected (by omega) f s hs hlast (hi (by omega))
end
