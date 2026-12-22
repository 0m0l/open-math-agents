import OMAStatements.S_mo_512862
import Mathlib

-- Problem: mo-512862
-- Upstream: https://mathoverflow.net/questions/512862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_512862
open OMA.S_mo_512862

variable {C E : Cat.{1}} {I : DirectedPoset} {D : DirectedDiagram C I}

lemma unique {c : DirectedCocone D} (hc : IsDirectedColimit c)
    (d : DirectedCocone D) (f g : C.Hom c.pt d.pt)
    (hf : ∀ i, C.comp f (c.leg i) = d.leg i)
    (hg : ∀ i, C.comp g (c.leg i) = d.leg i) : f = g := by
  obtain ⟨_, _, u⟩ := hc d
  exact (u f hf).trans (u g hg).symm

lemma compare {c d : DirectedCocone D} (hc : IsDirectedColimit c)
    (f : C.Hom c.pt d.pt) (hf : ∀ i, C.comp f (c.leg i) = d.leg i) :
    IsDirectedColimit d ↔ IsIso C f := by
  constructor
  · intro hd
    obtain ⟨g, hg, _⟩ := hd c
    exact ⟨g, unique hc c _ _ (fun i => by rw [C.assoc, hf, hg]) (fun _ => C.id_comp _),
      unique hd d _ _ (fun i => by rw [C.assoc, hg, hf]) (fun _ => C.id_comp _)⟩
  · rintro ⟨g, hg, h⟩ e
    obtain ⟨m, hm, u⟩ := hc e
    refine ⟨C.comp m g, ?_, ?_⟩
    · intro i
      rw [← hf, C.assoc, ← C.assoc g, hg, C.id_comp, hm]
    · intro a ha
      have t := u (C.comp a f) (fun i => by rw [C.assoc, hf, ha])
      rw [← t, C.assoc, h, C.comp_id]

lemma transfer {F G : Functor C E} (e : NatIso F G) (c : DirectedCocone D)
    (h : IsDirectedColimit (mapDirectedCocone G c)) :
    IsDirectedColimit (mapDirectedCocone F c) := by
  have inv {X Y} (f : C.Hom X Y) :
      E.comp (e.inv Y) (G.map f) = E.comp (F.map f) (e.inv X) := by
    calc
      _ = E.comp (E.comp (e.inv Y) (G.map f)) (E.comp (e.hom X) (e.inv X)) := by
        erw [e.right_inv, E.comp_id]
      _ = _ := by erw [E.assoc, ← E.assoc (G.map f), e.naturality, E.assoc (e.hom Y), ← E.assoc, e.left_inv, E.id_comp]
  intro d
  let b : DirectedCocone (mapDirectedDiagram G D) := {
    pt := d.pt
    leg i := E.comp (d.leg i) (e.inv _)
    comm := by
      intro i j hij
      change E.comp (E.comp _ _) (G.map (D.map hij)) = _
      erw [E.assoc, inv, ← E.assoc]
      exact congrArg (fun z => E.comp z (e.inv _)) (d.comm hij)
  }
  obtain ⟨m, hm, u⟩ := h b
  change ∀ i, E.comp m (G.map (c.leg i)) = E.comp (d.leg i) (e.inv _) at hm
  refine ⟨E.comp m (e.hom _), ?_, ?_⟩
  · intro i
    change E.comp (E.comp m _) (F.map (c.leg i)) = _
    erw [E.assoc, ← e.naturality, ← E.assoc, hm, E.assoc, e.left_inv, E.comp_id]
  · intro a ha
    change ∀ i, E.comp a (F.map (c.leg i)) = d.leg i at ha
    have t := u (E.comp a (e.inv _)) (by
      intro i
      change E.comp (E.comp a _) (G.map (c.leg i)) = _
      erw [E.assoc, inv, ← E.assoc, ha]
      rfl)
    erw [← t, E.assoc, e.left_inv, E.comp_id]

lemma reduce {A B : Cat.{1}} {P : Type} (s : P → Functor C E) (p : P → Functor A B)
    (F : Functor A C) (G : Functor B E) (has : HasDirectedColimits C)
    (joint : JointlyConservative s) (hs : ∀ x, PreservesDirectedColimits (s x))
    (hp : ∀ x, PreservesDirectedColimits (p x))
    (iso : ∀ x, Nonempty (NatIso (Functor.comp (s x) F) (Functor.comp G (p x))))
    (hg : PreservesDirectedColimits G) : PreservesDirectedColimits F := by
  intro J X c hc
  obtain ⟨b, hb⟩ := has J (mapDirectedDiagram F X)
  obtain ⟨f, hf, _⟩ := hb (mapDirectedCocone F c)
  apply (compare hb f hf).mpr
  apply joint
  intro x
  have t := transfer (iso x).some c (hg J _ _ (hp x J X c hc))
  apply (compare (d := mapDirectedCocone (s x) (mapDirectedCocone F c))
    (hs x J _ b hb) ((s x).map f) ?_).mp t
  intro i
  exact ((s x).map_comp f (b.leg i)).symm.trans (congrArg (s x).map (hf i))

lemma cofinal (J : DirectedPoset) : ∃ μ, CofinalUltrafilter J μ := by
  let : Preorder J.Carrier := {
    le := J.le
    le_refl := J.le_refl
    le_trans := fun _ _ _ => J.le_trans
  }
  let : Nonempty J.Carrier := J.nonempty
  let : IsDirectedOrder J.Carrier := ⟨J.directed⟩
  let u := Ultrafilter.of (Filter.atTop : Filter J.Carrier)
  refine ⟨{
    sets := fun A => {x | A x} ∈ u
    univ_mem := Filter.univ_mem
    empty_not_mem := Filter.empty_notMem (u : Filter J.Carrier)
    upward := fun h k => Filter.mem_of_superset h (fun x => k x)
    inter_mem := fun h k => Filter.inter_mem h k
    compl_or := fun A => u.mem_or_compl_mem {x | A x}
  }, fun i => ?_⟩
  exact Ultrafilter.of_le Filter.atTop (Filter.mem_atTop_sets.mpr ⟨i, fun _ h => h⟩)

lemma descend {X : DirectedDiagram setCat I} (c : DirectedCocone X)
    (sur : ∀ y : c.pt, ∃ i, ∃ a : X.obj i, c.leg i a = y)
    (eq : ∀ i j (a : X.obj i) (b : X.obj j), c.leg i a = c.leg j b →
      ∃ k, ∃ h : I.le i k, ∃ l : I.le j k, X.map h a = X.map l b) :
    IsDirectedColimit c := by
  intro d
  choose i a ha using sur
  let f : c.pt → d.pt := fun y => d.leg (i y) (a y)
  refine ⟨f, ?_, ?_⟩
  · intro j
    funext b
    let y := c.leg j b
    obtain ⟨k, h, l, e⟩ := eq _ j _ b (ha y)
    exact (congrFun (d.comm h) (a y)).symm.trans
      ((congrArg (d.leg k) e).trans (congrFun (d.comm l) b))
  · intro g hg
    funext y
    exact (congrArg g (ha y)).symm.trans (congrFun (hg (i y)) (a y))

lemma witness {T : Type} {μ : MyUltrafilter T} {A : T → Prop} (h : μ.sets A) :
    ∃ x, A x := by
  by_contra hn
  exact μ.empty_not_mem (μ.upward h (fun x hx => hn ⟨x, hx⟩))

lemma preserve (U : LeftUltracategory C) (F : Functor C setCat)
    (hu : Nonempty (LeftUltrafunctor U F)) : PreservesDirectedColimits F := by
  obtain ⟨L⟩ := hu
  intro J X c hc
  obtain ⟨μ, hμ⟩ := cofinal J
  let d : DirectedCocone X := {
    pt := U.uprod μ X.obj
    leg := U.coconeMap μ hμ X
    comm := U.coconeMap_comm μ hμ X
  }
  obtain ⟨m, hm, _⟩ := hc d
  let s := fun y : F.obj c.pt => L.sigma μ X.obj (F.map m y)
  apply descend
  · intro y
    let b : DirectedCocone X := {
      pt := U.uprod μ (fun _ => c.pt)
      leg i := C.comp (U.diag μ c.pt) (c.leg i)
      comm := fun h => by rw [C.assoc, c.comm h]
    }
    have e : C.comp (U.umap μ c.leg) m = U.diag μ c.pt :=
      unique hc b _ _ (fun i => by
        rw [C.assoc, hm]
        exact U.umap_coconeMap μ hμ X c i) (fun _ => rfl)
    have t : setUltraMap μ (fun i => F.map (c.leg i)) (s y) = setUltraDiag μ y := by
      unfold s
      erw [← L.sigma_nat μ c.leg, ← L.sigma_diag μ c.pt y, ← e, F.map_comp]
    obtain ⟨g, hg⟩ := Quotient.exists_rep (s y)
    rw [← hg] at t
    obtain ⟨i, hi, _, he⟩ := witness (μ := μ) (Quotient.exact t)
    exact ⟨i, g.val i hi, he⟩
  · intro i j a b h
    have leg (k : J.Carrier) (z : F.obj (X.obj k)) :
        s (F.map (c.leg k) z) = L.sigma μ X.obj (F.map (U.coconeMap μ hμ X k) z) := by
      unfold s
      rw [← show C.comp m (c.leg k) = U.coconeMap μ hμ X k from hm k, F.map_comp]
    have t : s (F.map (c.leg i) a) = s (F.map (c.leg j) b) := congrArg s h
    erw [leg, leg, L.sigma_coconeMap, L.sigma_coconeMap] at t
    exact witness (μ := μ) (Quotient.exact t)

abbrev chain : DirectedPoset where
  Carrier := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  nonempty := ⟨0⟩
  directed i j := ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

abbrev stages : DirectedDiagram setCat chain where
  obj n := Fin n
  map h a := Fin.castLE h a
  map_refl _ := rfl
  map_trans _ _ := rfl

abbrev unionCone : DirectedCocone stages where
  pt := Nat
  leg _ a := Fin.val a
  comm _ := rfl

lemma failure : ¬ PreservesDirectedColimits natHomFunctor := by
  intro hp
  have hc : IsDirectedColimit unionCone := by
    apply descend
    · intro n
      exact ⟨Nat.succ n, ⟨n, Nat.lt_succ_self n⟩, rfl⟩
    · intro i j a b h
      obtain ⟨k, hi, hj⟩ := chain.directed i j
      exact ⟨k, hi, hj, Fin.ext h⟩
  let d : DirectedCocone (mapDirectedDiagram natHomFunctor stages) := {
    pt := Prop
    leg := fun _ _ => True
    comm := fun _ => rfl
  }
  have e : (fun f : Nat → Nat => ∃ k, ∀ n, f n < k) = (fun _ => True) := by
    refine unique (hp chain stages unionCone hc) d (fun f : Nat → Nat => ∃ k, ∀ n, f n < k) (fun _ => True) ?_ ?_
    · intro i
      funext a
      exact propext (iff_true_intro ⟨i, fun n => (a n).isLt⟩)
    · intro
      rfl
  obtain ⟨k, hk⟩ := (congrFun e id).mpr trivial
  exact Nat.lt_irrefl k (hk k)

end OMA.Aux_mo_512862

open OMA.S_mo_512862 OMA.Aux_mo_512862

theorem OMA.solution : type_of% @OMA.S_mo_512862.main := by
  refine ⟨fun _ _ _ _ _ => OMA.Aux_mo_512862.reduce, ⟨cofinal, fun _ => preserve⟩,
    ?_, ⟨?_⟩, failure, fun h => failure (preserve setUltracategory _ h)⟩
  · intro A B C P U s p F G h j hs hp e hu
    exact OMA.Aux_mo_512862.reduce s p F G h j hs hp e (preserve U G hu)
  · exact {
      sigma := fun _ _ z => z
      sigma_nat := by intros; rfl
      sigma_diag := fun _ _ _ => rfl
      sigma_coconeMap := fun _ _ _ _ _ => rfl
    }
