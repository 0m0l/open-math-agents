import OMAStatements.S_mo_345357
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

open OMA.S_mo_345357

namespace OMA.P_mo_345357

universe u

/-- Ground field `ZMod 2` lifted to universe `u`. -/
abbrev K : Type u := ULift.{u} (ZMod 2)

lemma K_eq_zero_or_one (x : K) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v⟩
  fin_cases v
  · left; rfl
  · right; rfl

lemma K_add_self (x : K) : x + x = 0 := by
  rcases K_eq_zero_or_one x with rfl | rfl
  · simp
  · change ULift.up ((1 : ZMod 2) + 1) = ULift.up 0; decide

lemma K_sub_eq_add (x y : K) : x - y = x + y := by
  rcases K_eq_zero_or_one x with rfl | rfl <;> rcases K_eq_zero_or_one y with rfl | rfl
  · simp
  · change ULift.up ((0 : ZMod 2) - 1) = ULift.up (0 + 1); decide
  · change ULift.up ((1 : ZMod 2) - 0) = ULift.up (1 + 0); decide
  · change ULift.up ((1 : ZMod 2) - 1) = ULift.up (1 + 1); decide

lemma K_neg_eq (x : K) : -x = x := by
  have := K_sub_eq_add 0 x; simpa using this

/-! ### Part 1: The Brauer tree `T` (2-edge star with multiplicity 2 at center) -/

def starAdj (a b : Fin 3) : Prop :=
  (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)

instance : DecidableRel starAdj := fun a b => by
  unfold starAdj; infer_instance

def starGraph : SimpleGraph (Fin 3) where
  Adj := starAdj
  symm := ⟨by
    intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inl ⟨hb, ha⟩⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨ha, hna⟩ | ⟨ha, hna⟩ <;> exact hna ha⟩

instance : DecidableRel starGraph.Adj := fun a b =>
  show Decidable (starAdj a b) by infer_instance

lemma starGraph_connected : starGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have toZero : ∀ x : Fin 3, starGraph.Reachable x 0 := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, by decide⟩)
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, by decide⟩)
  exact (toZero u).trans (toZero v).symm

lemma starGraph_isAcyclic : starGraph.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hle : p.support.tail.length ≤ Fintype.card (Fin 3) := hp.support_nodup.length_le_card
  have htail : p.support.tail.length = p.length := by simp [SimpleGraph.Walk.length_support]
  have hp3 : p.length = 3 := by simp [Fintype.card_fin] at hle; omega
  cases p with
  | nil => simp at hp3
  | cons h1 p1 =>
    cases p1 with
    | nil => simp at hp3
    | cons h2 p2 =>
      cases p2 with
      | nil => simp at hp3
      | cons h3 p3 =>
        cases p3 with
        | cons h4 p4 => simp at hp3
        | nil =>
          rename_i a b
          fin_cases v <;> fin_cases a <;> fin_cases b <;>
            dsimp only at h1 h2 h3 <;>
            simp [starGraph, starAdj] at h1 h2 h3

def starCyc (v : Fin 3) : Equiv.Perm { w : Fin 3 // starGraph.Adj v w } :=
  if hv : v = 0 then
    { toFun := fun x =>
        if x.1 = 1 then ⟨2, by subst hv; exact Or.inl ⟨rfl, by decide⟩⟩
        else ⟨1, by subst hv; exact Or.inl ⟨rfl, by decide⟩⟩
      invFun := fun x =>
        if x.1 = 1 then ⟨2, by subst hv; exact Or.inl ⟨rfl, by decide⟩⟩
        else ⟨1, by subst hv; exact Or.inl ⟨rfl, by decide⟩⟩
      left_inv := by
        intro ⟨w, hw⟩; subst hv
        fin_cases w <;> dsimp only at hw ⊢ <;> simp [starGraph, starAdj] at hw ⊢
      right_inv := by
        intro ⟨w, hw⟩; subst hv
        fin_cases w <;> dsimp only at hw ⊢ <;> simp [starGraph, starAdj] at hw ⊢ }
  else Equiv.refl _

abbrev T : BrauerTree where
  V := Fin 3
  instFintype := inferInstance
  instDecidableEq := inferInstance
  tree := starGraph
  instDecidableRel := inferInstance
  isTree := ⟨starGraph_connected, starGraph_isAcyclic⟩
  hasEdge := ⟨0, 1, Or.inl ⟨rfl, by decide⟩⟩
  cyc := starCyc
  cyc_transitive := by
    intro v ⟨x, hx⟩ ⟨y, hy⟩
    have hv : ∀ (a b : Fin 3), starGraph.Adj a b →
        (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0) := by
      intro a b hab
      rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · left; refine ⟨ha, ?_⟩; fin_cases b <;> simp_all
      · right; refine ⟨?_, hb⟩; fin_cases a <;> simp_all
    rcases hv v x hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
    · rcases hv 0 y hy with ⟨_, rfl | rfl⟩ | ⟨h0 | h0, _⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, Subtype.ext (by simp [starCyc])⟩
      · cases h0
      · cases h0
    · rcases hv 0 y hy with ⟨_, rfl | rfl⟩ | ⟨h0 | h0, _⟩
      · exact ⟨1, Subtype.ext (by simp [starCyc])⟩
      · exact ⟨0, rfl⟩
      · cases h0
      · cases h0
    · rcases hv 1 y hy with ⟨h0, _⟩ | ⟨_, rfl⟩
      · cases h0
      · exact ⟨0, rfl⟩
    · rcases hv 2 y hy with ⟨h0, _⟩ | ⟨_, rfl⟩
      · cases h0
      · exact ⟨0, rfl⟩
  vStar := 0
  mult := 2
  mult_pos := by omega

abbrev A : Type u := BrauerTreeAlgebra K T

def edge1 : T.Edge := ⟨s((0 : Fin 3), 1), Or.inl ⟨rfl, by decide⟩⟩
def edge2 : T.Edge := ⟨s((0 : Fin 3), 2), Or.inl ⟨rfl, by decide⟩⟩
def dartA : T.tree.Dart := ⟨(0, 1), Or.inl ⟨rfl, by decide⟩⟩
def dartB : T.tree.Dart := ⟨(0, 2), Or.inl ⟨rfl, by decide⟩⟩
def dartA' : T.tree.Dart := ⟨(1, 0), Or.inr ⟨rfl, by decide⟩⟩
def dartB' : T.tree.Dart := ⟨(2, 0), Or.inr ⟨rfl, by decide⟩⟩

lemma edge_cases (e : T.Edge) : e = edge1 ∨ e = edge2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> dsimp only at hs ⊢
    all_goals first
      | (left; apply Subtype.ext; first | rfl | exact Sym2.eq_swap)
      | (right; apply Subtype.ext; first | rfl | exact Sym2.eq_swap)
      | (exfalso; simp only [T, starGraph, starAdj] at hs; revert hs; decide)

lemma edge1_ne_edge2 : edge1 ≠ edge2 := by
  intro h; have : s((0 : Fin 3), 1) = s((0 : Fin 3), 2) := congrArg Subtype.val h
  simp [Sym2.eq_iff] at this

lemma allEdges_eq : T.allEdges = {edge1, edge2} := by
  ext e; simp only [BrauerTree.allEdges, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact edge_cases e

lemma dart_cases (d : T.tree.Dart) : d = dartA ∨ d = dartB ∨ d = dartA' ∨ d = dartB' := by
  rcases d with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
  all_goals first
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; left; rfl)
    | (right; right; right; rfl)
    | (exfalso; simp [T, starGraph, starAdj] at hab)

lemma dart_ne :
    dartA ≠ dartB ∧ dartA ≠ dartA' ∧ dartA ≠ dartB' ∧
    dartB ≠ dartA' ∧ dartB ≠ dartB' ∧ dartA' ≠ dartB' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have := congrArg SimpleGraph.Dart.toProd h <;> simp [dartA, dartB, dartA', dartB'] at this

lemma valency_0 : T.valency 0 = 4 := by
  have h1 : T.vertexMult 0 = 2 := by simp [BrauerTree.vertexMult, T]
  have h2 : T.degree 0 = 2 := by decide
  simp [BrauerTree.valency, h1, h2]

lemma valency_1 : T.valency 1 = 1 := by
  have h1 : T.vertexMult 1 = 1 := by simp [BrauerTree.vertexMult, T]
  have h2 : T.degree 1 = 1 := by decide
  simp [BrauerTree.valency, h1, h2]

lemma valency_2 : T.valency 2 = 1 := by
  have h1 : T.vertexMult 2 = 1 := by simp [BrauerTree.vertexMult, T]
  have h2 : T.degree 2 = 1 := by decide
  simp [BrauerTree.valency, h1, h2]

lemma nextDart_A : T.nextDart dartA = dartB := by decide
lemma nextDart_B : T.nextDart dartB = dartA := by decide
lemma nextDart_A' : T.nextDart dartA' = dartA' := by decide
lemma nextDart_B' : T.nextDart dartB' = dartB' := by decide

/-! ### Part 2: Faithful 14-dimensional module `M` -/

abbrev M : Type u := Fin 14 → K

def e0M : Module.End K M where
  toFun m i := if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 12 then m i else 0
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

def e1M : Module.End K M where
  toFun m i := if i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 11 ∨ i = 13 then m i else 0
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

def αM : Module.End K M where
  toFun m i := match i.val with | 2 => m 1 | 4 => m 3 | 6 => m 5 | 8 => m 7 | 12 => m 11 | _ => 0
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

def βM : Module.End K M where
  toFun m i := match i.val with | 1 => m 0 | 3 => m 2 | 7 => m 6 | 9 => m 8 | 11 => m 10 | _ => 0
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

def d1'M : Module.End K M := αM * βM * αM * βM
def d2'M : Module.End K M := βM * αM * βM * αM

lemma d1'M_apply (m : M.{u}) (i : Fin 14) : d1'M.{u} m i = match i.val with | 4 => m 0 | _ => 0 := by
  have : d1'M.{u} m i = αM.{u} (βM.{u} (αM.{u} (βM.{u} m))) i := rfl
  rw [this]; fin_cases i <;> simp [αM, βM]

lemma d2'M_apply (m : M.{u}) (i : Fin 14) : d2'M.{u} m i = match i.val with | 9 => m 5 | _ => 0 := by
  have : d2'M.{u} m i = βM.{u} (αM.{u} (βM.{u} (αM.{u} m))) i := rfl
  rw [this]; fin_cases i <;> simp [αM, βM]

lemma d1'M_apply_val (m : M.{u}) : ∀ i : Fin 14, d1'M.{u} m i = if i = 4 then m 0 else 0 := fun i => by
  have : d1'M.{u} m i = αM.{u} (βM.{u} (αM.{u} (βM.{u} m))) i := rfl
  rw [this]; fin_cases i <;> simp [αM, βM]

lemma cycleA_eq : αM.{u} * (βM.{u} * (αM.{u} * (βM.{u} * e0M.{u}))) = d1'M.{u} * e0M.{u} := by
  refine LinearMap.ext fun m => funext fun i => ?_
  change αM.{u} (βM.{u} (αM.{u} (βM.{u} (e0M.{u} m)))) i = αM.{u} (βM.{u} (αM.{u} (βM.{u} (e0M.{u} m)))) i
  rfl

lemma cycleB_eq : βM.{u} * (αM.{u} * (βM.{u} * (αM.{u} * e1M.{u}))) = d2'M.{u} * e1M.{u} := by
  refine LinearMap.ext fun m => funext fun i => ?_
  change βM.{u} (αM.{u} (βM.{u} (αM.{u} (e1M.{u} m)))) i = βM.{u} (αM.{u} (βM.{u} (αM.{u} (e1M.{u} m)))) i
  rfl

def genMap : T.Edge ⊕ T.tree.Dart → Module.End K M
  | Sum.inl e => if e = edge1 then e0M else e1M
  | Sum.inr d =>
      if d = dartA then αM
      else if d = dartB then βM
      else if d = dartA' then d1'M
      else d2'M

lemma genMap_e1 : genMap (Sum.inl edge1) = e0M := by simp [genMap]
lemma genMap_e2 : genMap (Sum.inl edge2) = e1M := by simp [genMap, edge1_ne_edge2.symm]
lemma genMap_A : genMap (Sum.inr dartA) = αM := by simp [genMap]
lemma genMap_B : genMap (Sum.inr dartB) = βM := by simp [genMap, dart_ne.1.symm]
lemma genMap_A' : genMap (Sum.inr dartA') = d1'M := by simp [genMap, dart_ne.2.1.symm, dart_ne.2.2.2.1.symm]
lemma genMap_B' : genMap (Sum.inr dartB') = d2'M := by
  simp [genMap, dart_ne.2.2.1.symm, dart_ne.2.2.2.2.1.symm, dart_ne.2.2.2.2.2.symm]

lemma rel_preserved {x y : FreeAlgebra K (T.Edge ⊕ T.tree.Dart)}
    (h : BrauerTreeRel K T x y) :
    FreeAlgebra.lift K genMap x = FreeAlgebra.lift K genMap y := by
  cases h with
  | idem e =>
    rcases edge_cases e with rfl | rfl
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]; rw [genMap_e1]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]; rw [genMap_e2]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e1M]
  | orth e₁ e₂ hne =>
    rcases edge_cases e₁ with rfl | rfl <;> rcases edge_cases e₂ with rfl | rfl
    · exact absurd rfl hne
    · simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]; rw [genMap_e1, genMap_e2]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, e1M]
    · simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]; rw [genMap_e1, genMap_e2]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, e1M]
    · exact absurd rfl hne
  | sum_one =>
    rw [allEdges_eq, Finset.sum_pair edge1_ne_edge2, map_add, map_one,
      FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, genMap_e1, genMap_e2]
    refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [e0M, e1M]
  | arrow_src d =>
    have he1 : (⟨dartA.edge, dartA.edge_mem⟩ : T.Edge) = edge1 := rfl
    have he2 : (⟨dartB.edge, dartB.edge_mem⟩ : T.Edge) = edge2 := rfl
    have he3 : (⟨dartA'.edge, dartA'.edge_mem⟩ : T.Edge) = edge1 := Subtype.ext Sym2.eq_swap
    have he4 : (⟨dartB'.edge, dartB'.edge_mem⟩ : T.Edge) = edge2 := Subtype.ext Sym2.eq_swap
    rcases dart_cases d with rfl | rfl | rfl | rfl
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he1]; rw [genMap_e1, genMap_A]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, αM]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he2]; rw [genMap_e2, genMap_B]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e1M, βM]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he3]; rw [genMap_e1, genMap_A']
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, d1'M_apply]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he4]; rw [genMap_e2, genMap_B']
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e1M, d2'M_apply]
  | arrow_tgt d =>
    have he1 : (⟨(T.nextDart dartA).edge, (T.nextDart dartA).edge_mem⟩ : T.Edge) = edge2 :=
      Subtype.ext (by rw [nextDart_A]; rfl)
    have he2 : (⟨(T.nextDart dartB).edge, (T.nextDart dartB).edge_mem⟩ : T.Edge) = edge1 :=
      Subtype.ext (by rw [nextDart_B]; rfl)
    have he3 : (⟨(T.nextDart dartA').edge, (T.nextDart dartA').edge_mem⟩ : T.Edge) = edge1 :=
      Subtype.ext (by rw [nextDart_A']; exact Sym2.eq_swap)
    have he4 : (⟨(T.nextDart dartB').edge, (T.nextDart dartB').edge_mem⟩ : T.Edge) = edge2 :=
      Subtype.ext (by rw [nextDart_B']; exact Sym2.eq_swap)
    rcases dart_cases d with rfl | rfl | rfl | rfl
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he1]; rw [genMap_e2, genMap_A]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e1M, αM]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he2]; rw [genMap_e1, genMap_B]
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, βM]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he3]; rw [genMap_e1, genMap_A']
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e0M, d1'M_apply]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, he4]; rw [genMap_e2, genMap_B']
      refine LinearMap.ext fun m => funext fun i => ?_; fin_cases i <;> simp [Module.End.mul_apply, e1M, d2'M_apply]
  | cross_zero d₁ d₂ hne =>
    rcases dart_cases d₁ with rfl | rfl | rfl | rfl <;>
    rcases dart_cases d₂ with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
         try rw [genMap_A]
         try rw [genMap_B]
         try rw [genMap_A']
         try rw [genMap_B']
         refine LinearMap.ext fun m => funext fun i => ?_
         fin_cases i <;> simp [Module.End.mul_apply, αM, βM, d1'M_apply, d2'M_apply])
  | cycle_eq d =>
    have heA : (⟨dartA.edge, dartA.edge_mem⟩ : T.Edge) = edge1 := rfl
    have heB : (⟨dartB.edge, dartB.edge_mem⟩ : T.Edge) = edge2 := rfl
    have heA' : (⟨dartA'.edge, dartA'.edge_mem⟩ : T.Edge) = edge1 := Subtype.ext Sym2.eq_swap
    have heB' : (⟨dartB'.edge, dartB'.edge_mem⟩ : T.Edge) = edge2 := Subtype.ext Sym2.eq_swap
    rcases dart_cases d with rfl | rfl | rfl | rfl
    · rw [show dartA.fst = (0 : Fin 3) from rfl, show dartA.symm = dartA' from rfl,
        show dartA'.fst = (1 : Fin 3) from rfl, valency_0, valency_1]
      dsimp only [brauerCyclePath]
      rw [nextDart_A, nextDart_B, nextDart_A, nextDart_B, nextDart_A']
      simp only [heA, heA', map_mul, FreeAlgebra.lift_ι_apply]
      rw [genMap_e1, genMap_A, genMap_B, genMap_A']; exact cycleA_eq
    · rw [show dartB.fst = (0 : Fin 3) from rfl, show dartB.symm = dartB' from rfl,
        show dartB'.fst = (2 : Fin 3) from rfl, valency_0, valency_2]
      dsimp only [brauerCyclePath]
      rw [nextDart_B, nextDart_A, nextDart_B, nextDart_A, nextDart_B']
      simp only [heB, heB', map_mul, FreeAlgebra.lift_ι_apply]
      rw [genMap_e2, genMap_A, genMap_B, genMap_B']; exact cycleB_eq
    · rw [show dartA'.fst = (1 : Fin 3) from rfl, show dartA'.symm = dartA from rfl,
        show dartA.fst = (0 : Fin 3) from rfl, valency_1, valency_0]
      dsimp only [brauerCyclePath]
      rw [nextDart_A', nextDart_A, nextDart_B, nextDart_A, nextDart_B]
      simp only [heA, heA', map_mul, FreeAlgebra.lift_ι_apply]
      rw [genMap_e1, genMap_A, genMap_B, genMap_A']; exact cycleA_eq.symm
    · rw [show dartB'.fst = (2 : Fin 3) from rfl, show dartB'.symm = dartB from rfl,
        show dartB.fst = (0 : Fin 3) from rfl, valency_2, valency_0]
      dsimp only [brauerCyclePath]
      rw [nextDart_B', nextDart_B, nextDart_A, nextDart_B, nextDart_A]
      simp only [heB, heB', map_mul, FreeAlgebra.lift_ι_apply]
      rw [genMap_e2, genMap_A, genMap_B, genMap_B']; exact cycleB_eq.symm

noncomputable def ρ : A.{u} →ₐ[K.{u}] Module.End K.{u} M.{u} :=
  RingQuot.liftAlgHom K.{u} ⟨FreeAlgebra.lift K.{u} genMap, fun _ _ h => rel_preserved h⟩

noncomputable instance instModuleAM : Module A.{u} M.{u} := Module.compHom M.{u} ρ.{u}.toRingHom

instance instIsScalarTowerKAM : IsScalarTower K.{u} A.{u} M.{u} where
  smul_assoc c a m := by
    have h : ρ.{u} (c • a) = c • ρ.{u} a := ρ.{u}.map_smul_of_tower c a
    exact congrArg (fun f : Module.End K.{u} M.{u} => f m) h

instance instSMulCommClassAKM : SMulCommClass A.{u} K.{u} M.{u} where
  smul_comm a c m := by
    change ρ.{u} a (c • m) = c • ρ.{u} a m
    exact (ρ.{u} a).map_smul c m

noncomputable def gE1 : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inl edge1))
noncomputable def gE2 : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inl edge2))
noncomputable def gA : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr dartA))
noncomputable def gB : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr dartB))
noncomputable def gA' : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr dartA'))
noncomputable def gB' : A := RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr dartB'))

lemma ρ_gE1 : ρ gE1 = e0M := by simp [ρ, gE1, genMap]
lemma ρ_gE2 : ρ gE2 = e1M := by simp [ρ, gE2, genMap, edge1_ne_edge2.symm]
lemma ρ_gA : ρ gA = αM := by simp [ρ, gA, genMap]
lemma ρ_gB : ρ gB = βM := by simp [ρ, gB, genMap, dart_ne.1.symm]

lemma rel_eq (x y : FreeAlgebra K (T.Edge ⊕ T.tree.Dart)) (h : BrauerTreeRel K T x y) :
    RingQuot.mkAlgHom K (BrauerTreeRel K T) x = RingQuot.mkAlgHom K (BrauerTreeRel K T) y :=
  RingQuot.mkAlgHom_rel K h

lemma A_sum_one : gE1 + gE2 = 1 := by
  have h := rel_eq _ _ (BrauerTreeRel.sum_one (K := K) (T := T))
  rw [allEdges_eq, Finset.sum_pair edge1_ne_edge2, map_add, map_one] at h; exact h
lemma A_e1_mul_e1 : gE1 * gE1 = gE1 := by simpa [gE1, map_mul] using rel_eq _ _ (BrauerTreeRel.idem (K := K) edge1)
lemma A_e2_mul_e2 : gE2 * gE2 = gE2 := by simpa [gE2, map_mul] using rel_eq _ _ (BrauerTreeRel.idem (K := K) edge2)
lemma A_e1_mul_e2 : gE1 * gE2 = 0 := by simpa [gE1, gE2, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.orth (K := K) edge1 edge2 edge1_ne_edge2)
lemma A_e2_mul_e1 : gE2 * gE1 = 0 := by simpa [gE1, gE2, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.orth (K := K) edge2 edge1 edge1_ne_edge2.symm)
lemma A_e1_a : gE1 * gA = gA := by
  have he : (⟨dartA.edge, dartA.edge_mem⟩ : T.Edge) = edge1 := rfl
  simpa [gE1, gA, he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_src (K := K) dartA)
lemma A_a_e2 : gA * gE2 = gA := by
  have he : (⟨(T.nextDart dartA).edge, (T.nextDart dartA).edge_mem⟩ : T.Edge) = edge2 :=
    Subtype.ext (by change (T.nextDart dartA).edge = s(0, 2); rw [nextDart_A]; rfl)
  simpa [gA, gE2, he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_tgt (K := K) dartA)
lemma A_e2_b : gE2 * gB = gB := by
  have he : (⟨dartB.edge, dartB.edge_mem⟩ : T.Edge) = edge2 := rfl
  simpa [gE2, gB, he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_src (K := K) dartB)
lemma A_b_e1 : gB * gE1 = gB := by
  have he : (⟨(T.nextDart dartB).edge, (T.nextDart dartB).edge_mem⟩ : T.Edge) = edge1 :=
    Subtype.ext (by change (T.nextDart dartB).edge = s(0, 1); rw [nextDart_B]; rfl)
  simpa [gB, gE1, he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_tgt (K := K) dartB)
lemma A_a_e1 : gA * gE1 = 0 := by rw [← A_a_e2, mul_assoc, A_e2_mul_e1, mul_zero]
lemma A_e2_a : gE2 * gA = 0 := by rw [← A_e1_a, ← mul_assoc, A_e2_mul_e1, zero_mul]
lemma A_b_e2 : gB * gE2 = 0 := by rw [← A_b_e1, mul_assoc, A_e1_mul_e2, mul_zero]
lemma A_e1_b : gE1 * gB = 0 := by rw [← A_e2_b, ← mul_assoc, A_e1_mul_e2, zero_mul]
lemma A_a_a : gA * gA = 0 := by
  calc gA * gA = (gA * gE2) * gA := by rw [A_a_e2]
    _ = gA * (gE2 * gA) := mul_assoc _ _ _
    _ = 0 := by rw [A_e2_a, mul_zero]
lemma A_b_b : gB * gB = 0 := by
  calc gB * gB = (gB * gE1) * gB := by rw [A_b_e1]
    _ = gB * (gE1 * gB) := mul_assoc _ _ _
    _ = 0 := by rw [A_e1_b, mul_zero]

lemma A_a'_e1 : gA' * gE1 = gA' := by
  have he : (⟨(T.nextDart dartA').edge, (T.nextDart dartA').edge_mem⟩ : T.Edge) = edge1 :=
    Subtype.ext (by rw [nextDart_A']; exact Sym2.eq_swap)
  simpa [gE1, gA', he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_tgt (K := K) dartA')
lemma A_b'_e2 : gB' * gE2 = gB' := by
  have he : (⟨(T.nextDart dartB').edge, (T.nextDart dartB').edge_mem⟩ : T.Edge) = edge2 :=
    Subtype.ext (by rw [nextDart_B']; exact Sym2.eq_swap)
  simpa [gE2, gB', he, map_mul] using rel_eq _ _ (BrauerTreeRel.arrow_tgt (K := K) dartB')

lemma A_a'_eq : gA' = gA * gB * gA * gB := by
  have h := rel_eq _ _ (BrauerTreeRel.cycle_eq (K := K) dartA)
  have hf : dartA.fst = (0 : Fin 3) := rfl
  have hsym : dartA.symm = dartA' := rfl
  have hsf : dartA'.fst = (1 : Fin 3) := rfl
  rw [hf, hsym, hsf, valency_0, valency_1] at h
  have he1 : (⟨dartA.edge, dartA.edge_mem⟩ : T.Edge) = edge1 := rfl
  have he2 : (⟨dartA'.edge, dartA'.edge_mem⟩ : T.Edge) = edge1 := Subtype.ext Sym2.eq_swap
  simp only [brauerCyclePath, nextDart_A, nextDart_B, nextDart_A', he1, he2, map_mul] at h
  change gA * (gB * (gA * (gB * gE1))) = gA' * gE1 at h
  rw [A_b_e1, A_a'_e1] at h; rw [← h, mul_assoc, mul_assoc]

lemma A_b'_eq : gB' = gB * gA * gB * gA := by
  have h := rel_eq _ _ (BrauerTreeRel.cycle_eq (K := K) dartB)
  have hf : dartB.fst = (0 : Fin 3) := rfl
  have hsym : dartB.symm = dartB' := rfl
  have hsf : dartB'.fst = (2 : Fin 3) := rfl
  rw [hf, hsym, hsf, valency_0, valency_2] at h
  have he1 : (⟨dartB.edge, dartB.edge_mem⟩ : T.Edge) = edge2 := rfl
  have he2 : (⟨dartB'.edge, dartB'.edge_mem⟩ : T.Edge) = edge2 := Subtype.ext Sym2.eq_swap
  simp only [brauerCyclePath, nextDart_A, nextDart_B, nextDart_B', he1, he2, map_mul] at h
  change gB * (gA * (gB * (gA * gE2))) = gB' * gE2 at h
  rw [A_a_e2, A_b'_e2] at h; rw [← h, mul_assoc, mul_assoc]

lemma A_a'_a : gA' * gA = 0 := by simpa [gA', gA, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartA' dartA (by simp [dartA', dartA]))
lemma A_a'_b : gA' * gB = 0 := by simpa [gA', gB, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartA' dartB (by simp [dartA', dartB]))
lemma A_b'_a : gB' * gA = 0 := by simpa [gB', gA, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartB' dartA (by simp [dartB', dartA]))
lemma A_b'_b : gB' * gB = 0 := by simpa [gB', gB, map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartB' dartB (by simp [dartB', dartB]))
lemma A_a_b' : gA * gB' = 0 := by simpa [gA, gB', map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartA dartB' (by simp [dartA, dartB']))
lemma A_b_a' : gB * gA' = 0 := by simpa [gB, gA', map_mul, map_zero] using rel_eq _ _ (BrauerTreeRel.cross_zero (K := K) dartB dartA' (by simp [dartB, dartA']))

noncomputable def basisA : Fin 10 → A.{u}
  | 0 => gE1 | 1 => gE2 | 2 => gA | 3 => gB | 4 => gA * gB
  | 5 => gB * gA | 6 => gA * gB * gA | 7 => gB * gA * gB
  | 8 => gA * gB * gA * gB | 9 => gB * gA * gB * gA

noncomputable def spanA : Submodule K.{u} A.{u} := Submodule.span K.{u} (Set.range basisA.{u})
lemma basisA_mem (i : Fin 10) : basisA.{u} i ∈ spanA.{u} := Submodule.subset_span ⟨i, rfl⟩

lemma A_mul_mem_spanA (s : T.Edge ⊕ T.tree.Dart) (i : Fin 10) :
    RingQuot.mkAlgHom K (BrauerTreeRel K T) (FreeAlgebra.ι K s) * basisA i ∈ spanA := by
  have hz : (0 : A) ∈ spanA := spanA.zero_mem
  have hm := basisA_mem
  rcases s with e | d
  · rcases edge_cases e with rfl | rfl
    · change gE1 * basisA i ∈ spanA
      fin_cases i
      · simpa [basisA, A_e1_mul_e1] using hm 0
      · simp [basisA, A_e1_mul_e2, hz]
      · simpa [basisA, A_e1_a] using hm 2
      · simp [basisA, A_e1_b, hz]
      · simpa [basisA, ← mul_assoc, A_e1_a] using hm 4
      · simp [basisA, ← mul_assoc, A_e1_b, hz]
      · simpa [basisA, ← mul_assoc, A_e1_a] using hm 6
      · simp [basisA, ← mul_assoc, A_e1_b, hz]
      · simpa [basisA, ← mul_assoc, A_e1_a] using hm 8
      · simp [basisA, ← mul_assoc, A_e1_b, hz]
    · change gE2 * basisA i ∈ spanA
      fin_cases i
      · simp [basisA, A_e2_mul_e1, hz]
      · simpa [basisA, A_e2_mul_e2] using hm 1
      · simp [basisA, A_e2_a, hz]
      · simpa [basisA, A_e2_b] using hm 3
      · simp [basisA, ← mul_assoc, A_e2_a, hz]
      · simpa [basisA, ← mul_assoc, A_e2_b] using hm 5
      · simp [basisA, ← mul_assoc, A_e2_a, hz]
      · simpa [basisA, ← mul_assoc, A_e2_b] using hm 7
      · simp [basisA, ← mul_assoc, A_e2_a, hz]
      · simpa [basisA, ← mul_assoc, A_e2_b] using hm 9
  · rcases dart_cases d with rfl | rfl | rfl | rfl
    · change gA * basisA i ∈ spanA
      fin_cases i
      · simp [basisA, A_a_e1, hz]
      · simpa [basisA, A_a_e2] using hm 2
      · simp [basisA, A_a_a, hz]
      · simpa [basisA] using hm 4
      · simp [basisA, ← mul_assoc, A_a_a, hz]
      · simpa [basisA, mul_assoc] using hm 6
      · simp [basisA, ← mul_assoc, A_a_a, hz]
      · simpa [basisA, mul_assoc] using hm 8
      · simp [basisA, ← mul_assoc, A_a_a, hz]
      · change gA * (gB * gA * gB * gA) ∈ spanA
        rw [← A_b'_eq, A_a_b']; exact hz
    · change gB * basisA i ∈ spanA
      fin_cases i
      · simpa [basisA, A_b_e1] using hm 3
      · simp [basisA, A_b_e2, hz]
      · simpa [basisA] using hm 5
      · simp [basisA, A_b_b, hz]
      · simpa [basisA, mul_assoc] using hm 7
      · simp [basisA, ← mul_assoc, A_b_b, hz]
      · simpa [basisA, mul_assoc] using hm 9
      · simp [basisA, ← mul_assoc, A_b_b, hz]
      · change gB * (gA * gB * gA * gB) ∈ spanA
        rw [← A_a'_eq, A_b_a']; exact hz
      · simp [basisA, ← mul_assoc, A_b_b, hz]
    · change gA' * basisA i ∈ spanA
      fin_cases i
      · have h8 : gA * gB * gA * gB ∈ spanA := hm 8
        rw [← A_a'_eq] at h8; simpa [basisA, A_a'_e1] using h8
      · change gA' * gE2 ∈ spanA
        have : gA' * gE2 = 0 := by rw [← A_a'_e1, mul_assoc, A_e1_mul_e2, mul_zero]
        rw [this]; exact hz
      · simp [basisA, A_a'_a, hz]
      · simp [basisA, A_a'_b, hz]
      · simp [basisA, ← mul_assoc, A_a'_a, hz]
      · simp [basisA, ← mul_assoc, A_a'_b, hz]
      · simp [basisA, ← mul_assoc, A_a'_a, hz]
      · simp [basisA, ← mul_assoc, A_a'_b, hz]
      · simp [basisA, ← mul_assoc, A_a'_a, hz]
      · simp [basisA, ← mul_assoc, A_a'_b, hz]
    · change gB' * basisA i ∈ spanA
      fin_cases i
      · change gB' * gE1 ∈ spanA
        have : gB' * gE1 = 0 := by rw [← A_b'_e2, mul_assoc, A_e2_mul_e1, mul_zero]
        rw [this]; exact hz
      · have h9 : gB * gA * gB * gA ∈ spanA := hm 9
        rw [← A_b'_eq] at h9; simpa [basisA, A_b'_e2] using h9
      · simp [basisA, A_b'_a, hz]
      · simp [basisA, A_b'_b, hz]
      · simp [basisA, ← mul_assoc, A_b'_a, hz]
      · simp [basisA, ← mul_assoc, A_b'_b, hz]
      · simp [basisA, ← mul_assoc, A_b'_a, hz]
      · simp [basisA, ← mul_assoc, A_b'_b, hz]
      · simp [basisA, ← mul_assoc, A_b'_a, hz]
      · simp [basisA, ← mul_assoc, A_b'_b, hz]

lemma spanA_eq_top : spanA = ⊤ := by
  let S : Subalgebra K A :=
    { carrier := { a : A | ∀ w ∈ spanA, a * w ∈ spanA }
      mul_mem' := fun ha hb w hw => by rw [mul_assoc]; exact ha _ (hb _ hw)
      one_mem' := fun w hw => by simpa using hw
      add_mem' := fun ha hb w hw => by rw [add_mul]; exact spanA.add_mem (ha _ hw) (hb _ hw)
      zero_mem' := fun w _ => by simp
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact spanA.smul_mem c hw }
  have hgen : ∀ s, RingQuot.mkAlgHom K (BrauerTreeRel K T) (FreeAlgebra.ι K s) ∈ S := by
    intro s w hw
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact A_mul_mem_spanA s i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact spanA.add_mem hx hy
    | smul c x _ hx =>
      have hcomm : ∀ (a : A), a * (c • x) = c • (a * x) := fun a => by
        rw [show c • x = algebraMap K A c * x from Algebra.smul_def c x,
            show c • (a * x) = algebraMap K A c * (a * x) from Algebra.smul_def c (a * x),
            ← mul_assoc, ← Algebra.commutes c a, mul_assoc]
      rw [hcomm]; exact spanA.smul_mem c hx
  have hall : ∀ x, RingQuot.mkAlgHom K (BrauerTreeRel K T) x ∈ S := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c => simp [S.algebraMap_mem]
    | grade1 s => exact hgen s
    | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  rw [eq_top_iff]; intro a _
  rcases RingQuot.mkAlgHom_surjective K (BrauerTreeRel K T) a with ⟨x, rfl⟩
  have h1 : (1 : A) ∈ spanA := by rw [← A_sum_one]; exact spanA.add_mem (basisA_mem 0) (basisA_mem 1)
  have hx := hall x 1 h1
  rwa [mul_one] at hx

lemma faithful_AM : FaithfulSMul A M := by
  refine ⟨fun {a b} hab => ?_⟩
  have hz : ρ (a - b) = 0 := by
    refine LinearMap.ext fun m => funext fun i => ?_
    rw [map_sub]; change (ρ a m) i - (ρ b m) i = 0; exact sub_eq_zero.mpr (congrFun (hab m) i)
  suffices h0 : ∀ x : A, ρ x = 0 → x = 0 from sub_eq_zero.mp (h0 (a - b) hz)
  intro x hx
  have hmem : x ∈ spanA := by rw [spanA_eq_top]; trivial
  rw [spanA, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, rfl⟩
  have hρ : ∀ (m : M) (i : Fin 14), (∑ j : Fin 10, c j * (ρ (basisA j) m) i) = 0 := by
    intro m i
    have h1 := congrFun (congrArg (fun f : Module.End K M => f m) hx) i
    rw [Finsupp.sum_fintype c (fun j a => a • basisA j) (fun _ => zero_smul _ _),
      map_sum, LinearMap.sum_apply, Finset.sum_apply] at h1
    change (∑ j : Fin 10, (ρ (c j • basisA j) m) i) = 0 at h1
    have h2 : ∑ j : Fin 10, c j * (ρ (basisA j) m) i = ∑ j : Fin 10, (ρ (c j • basisA j) m) i :=
      Finset.sum_congr rfl fun j _ => by
        rw [show c j • basisA j = algebraMap K A (c j) * basisA j from Algebra.smul_def (c j) (basisA j),
          map_mul, AlgHom.commutes]; rfl
    rw [h2]; exact h1
  have hc : c = 0 := by
    apply Finsupp.ext; intro j
    have hρ1 : ∀ (m : M) (i : Fin 14),
        c 0 * (e0M m) i + c 1 * (e1M m) i + c 2 * (αM m) i + c 3 * (βM m) i +
        c 4 * (αM (βM m)) i + c 5 * (βM (αM m)) i + c 6 * (αM (βM (αM m))) i +
        c 7 * (βM (αM (βM m))) i + c 8 * (αM (βM (αM (βM m)))) i +
        c 9 * (βM (αM (βM (αM m)))) i = 0 := by
      intro m i
      have h := hρ m i
      have hsum10 : ∀ (F : Fin 10 → K),
          ∑ k : Fin 10, F k = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 := fun F => by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_one]
        simp only [Fin.succ_zero_eq_one, Fin.isValue]; abel
      rw [hsum10] at h
      simpa only [basisA, map_mul, ρ_gE1, ρ_gE2, ρ_gA, ρ_gB, Module.End.mul_apply] using h
    fin_cases j
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 0 1) 0
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 5 1) 5
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 5 1) 6
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 0 1) 1
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 0 1) 2
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 5 1) 7
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 5 1) 8
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 0 1) 3
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 0 1) 4
    · simpa [e0M, e1M, αM, βM, Pi.single_apply] using hρ1 (Pi.single 5 1) 9
  simp [hc]

/-! ### Part 3: Concrete 21-dimensional basis of `R = Module.End A M` -/

abbrev R : Type u := Module.End A M

lemma isA_linear (f : Module.End K.{u} M.{u})
    (he0 : ∀ m, f (e0M.{u} m) = e0M.{u} (f m))
    (he1 : ∀ m, f (e1M.{u} m) = e1M.{u} (f m))
    (hα : ∀ m, f (αM.{u} m) = αM.{u} (f m))
    (hβ : ∀ m, f (βM.{u} m) = βM.{u} (f m)) :
    ∀ (a : A.{u}) (m : M.{u}), f (a • m) = a • f m := by
  have hd1' : ∀ m, f (d1'M.{u} m) = d1'M.{u} (f m) := fun m => by
    change f (αM.{u} (βM.{u} (αM.{u} (βM.{u} m)))) = αM.{u} (βM.{u} (αM.{u} (βM.{u} (f m)))); rw [hα, hβ, hα, hβ]
  have hd2' : ∀ m, f (d2'M.{u} m) = d2'M.{u} (f m) := fun m => by
    change f (βM.{u} (αM.{u} (βM.{u} (αM.{u} m)))) = βM.{u} (αM.{u} (βM.{u} (αM.{u} (f m)))); rw [hβ, hα, hβ, hα]
  have hgen : ∀ s m, f (genMap s m) = genMap s (f m) := by
    intro s m
    rcases s with e | d
    · rcases edge_cases e with rfl | rfl
      · rw [genMap_e1]; exact he0 m
      · rw [genMap_e2]; exact he1 m
    · rcases dart_cases d with rfl | rfl | rfl | rfl
      · rw [genMap_A]; exact hα m
      · rw [genMap_B]; exact hβ m
      · rw [genMap_A']; exact hd1' m
      · rw [genMap_B']; exact hd2' m
  have hmk : ∀ s, ρ.{u} (RingQuot.mkAlgHom K.{u} (BrauerTreeRel K.{u} T) (FreeAlgebra.ι K.{u} s)) = genMap s :=
    fun s => by simp [ρ]
  intro a m
  rcases RingQuot.mkAlgHom_surjective K.{u} (BrauerTreeRel K.{u} T) a with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction generalizing m with
  | grade0 c =>
    rw [AlgHom.commutes]
    change f (ρ.{u} (algebraMap K.{u} A.{u} c) m) = ρ.{u} (algebraMap K.{u} A.{u} c) (f m)
    rw [AlgHom.commutes]; exact f.map_smul c m
  | grade1 s =>
    change f (ρ.{u} (RingQuot.mkAlgHom K.{u} (BrauerTreeRel K.{u} T) (FreeAlgebra.ι K.{u} s)) m) =
      ρ.{u} (RingQuot.mkAlgHom K.{u} (BrauerTreeRel K.{u} T) (FreeAlgebra.ι K.{u} s)) (f m)
    rw [hmk]; exact hgen s m
  | mul w1 w2 h1 h2 =>
    rw [map_mul]
    change f (ρ.{u} (RingQuot.mkAlgHom K.{u} _ w1 * RingQuot.mkAlgHom K.{u} _ w2) m) =
      ρ.{u} (RingQuot.mkAlgHom K.{u} _ w1 * RingQuot.mkAlgHom K.{u} _ w2) (f m)
    rw [map_mul]
    exact (h1 _).trans (congrArg _ (h2 m))
  | add w1 w2 h1 h2 =>
    rw [map_add]
    change f (ρ.{u} (RingQuot.mkAlgHom K.{u} _ w1 + RingQuot.mkAlgHom K.{u} _ w2) m) =
      ρ.{u} (RingQuot.mkAlgHom K.{u} _ w1 + RingQuot.mkAlgHom K.{u} _ w2) (f m)
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, f.map_add]
    exact congrArg₂ (· + ·) (h1 m) (h2 m)

def mkEndA (f : Module.End K.{u} M.{u})
    (he0 : ∀ m, f (e0M.{u} m) = e0M.{u} (f m))
    (he1 : ∀ m, f (e1M.{u} m) = e1M.{u} (f m))
    (hα : ∀ m, f (αM.{u} m) = αM.{u} (f m))
    (hβ : ∀ m, f (βM.{u} m) = βM.{u} (f m)) : R.{u} where
  toFun := f
  map_add' := f.map_add'
  map_smul' := isA_linear.{u} f he0 he1 hα hβ

def sLen : Fin 4 → ℕ | 0 => 5 | 1 => 5 | 2 => 3 | 3 => 1
def sTop : Fin 4 → ℕ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
def sBase : Fin 4 → ℕ | 0 => 0 | 1 => 5 | 2 => 10 | 3 => 13

def isValidR (i j : Fin 4) (k : Fin 5) : Bool :=
  decide ((sTop j + k.val) % 2 = sTop i ∧ k.val < sLen j ∧ sLen j - k.val ≤ sLen i)

abbrev RIdx : Type := { t : Fin 4 × Fin 4 × Fin 5 // isValidR t.1 t.2.1 t.2.2 = true }

def bi (i j : Fin 4) (k : Fin 5) (h : isValidR i j k = true := by decide) : RIdx :=
  ⟨(i, j, k), h⟩

lemma e0M_eq_par (m : M) (b : Fin 4) (r : ℕ) (hr : r < sLen b) :
    e0M m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ =
      if (sTop b + r) % 2 = 0 then m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ else 0 := by
  fin_cases b <;> dsimp [sLen] at hr <;> interval_cases r <;> simp [e0M, sBase, sTop]

lemma e1M_eq_par (m : M) (b : Fin 4) (r : ℕ) (hr : r < sLen b) :
    e1M m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ =
      if (sTop b + r) % 2 = 1 then m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ else 0 := by
  fin_cases b <;> dsimp [sLen] at hr <;> interval_cases r <;> simp [e1M, sBase, sTop]

lemma αM_eq_par (m : M) (b : Fin 4) (r : ℕ) (hr : r < sLen b) :
    αM m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ =
      if h : 1 ≤ r ∧ (sTop b + r) % 2 = 0 then
        m ⟨sBase b + (r - 1), by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩
      else 0 := by
  fin_cases b <;> dsimp [sLen] at hr <;> interval_cases r <;> simp [αM, sBase, sTop]

lemma βM_eq_par (m : M) (b : Fin 4) (r : ℕ) (hr : r < sLen b) :
    βM m ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ =
      if h : 1 ≤ r ∧ (sTop b + r) % 2 = 1 then
        m ⟨sBase b + (r - 1), by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩
      else 0 := by
  fin_cases b <;> dsimp [sLen] at hr <;> interval_cases r <;> simp [βM, sBase, sTop]

lemma fin14_decomp (p : Fin 14) :
    ∃ (b : Fin 4) (r : ℕ) (hr : r < sLen b),
      p = ⟨sBase b + r, by fin_cases b <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ := by
  fin_cases p
  all_goals first
    | exact ⟨0, 0, by decide, rfl⟩ | exact ⟨0, 1, by decide, rfl⟩ | exact ⟨0, 2, by decide, rfl⟩
    | exact ⟨0, 3, by decide, rfl⟩ | exact ⟨0, 4, by decide, rfl⟩ | exact ⟨1, 0, by decide, rfl⟩
    | exact ⟨1, 1, by decide, rfl⟩ | exact ⟨1, 2, by decide, rfl⟩ | exact ⟨1, 3, by decide, rfl⟩
    | exact ⟨1, 4, by decide, rfl⟩ | exact ⟨2, 0, by decide, rfl⟩ | exact ⟨2, 1, by decide, rfl⟩
    | exact ⟨2, 2, by decide, rfl⟩ | exact ⟨3, 0, by decide, rfl⟩

lemma sBase_inj_idx {b₁ b₂ : Fin 4} {r₁ r₂ : ℕ}
    (h1 : r₁ < sLen b₁) (h2 : r₂ < sLen b₂) (he : sBase b₁ + r₁ = sBase b₂ + r₂) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;> dsimp [sBase, sLen] at h1 h2 he
  all_goals first | exact ⟨rfl, by omega⟩ | omega

def basisFun (t : RIdx) (m : M) : M := fun p =>
  if h : sBase t.1.2.1 + t.1.2.2.val ≤ p.val ∧ p.val < sBase t.1.2.1 + sLen t.1.2.1 then
    m ⟨sBase t.1.1 + (p.val - (sBase t.1.2.1 + t.1.2.2.val)), by
      rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
      have hv := of_decide_eq_true hvt; dsimp at h ⊢
      fin_cases a <;> fin_cases b <;> dsimp [sBase, sLen] at hv h ⊢ <;> omega⟩
  else 0

lemma basisFun_apply (t : RIdx) (m : M) (b' : Fin 4) (r : ℕ) (hr : r < sLen b') :
    basisFun t m ⟨sBase b' + r, by fin_cases b' <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ =
      if h : b' = t.1.2.1 ∧ t.1.2.2.val ≤ r then
        m ⟨sBase t.1.1 + (r - t.1.2.2.val), by
          rcases t with ⟨⟨a', b'', ⟨k', hk'⟩⟩, hvt⟩
          have hv := of_decide_eq_true hvt
          dsimp at h ⊢
          have : r < sLen b'' := h.1 ▸ hr
          fin_cases a' <;> fin_cases b'' <;> simp [sBase, sLen] at hv this h ⊢ <;> omega⟩
      else 0 := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
  have hv := of_decide_eq_true hvt
  unfold basisFun; dsimp only
  by_cases h : b' = b ∧ k ≤ r
  · have h1 : sBase b + k ≤ sBase b' + r ∧ sBase b' + r < sBase b + sLen b := by
      have := h.1; subst this; exact ⟨by omega, by omega⟩
    rw [dif_pos h1, dif_pos h]; congr 1; apply Fin.ext; dsimp; have := h.1; subst this; omega
  · have h1 : ¬ (sBase b + k ≤ sBase b' + r ∧ sBase b' + r < sBase b + sLen b) := by
      intro hc; apply h
      have hb : b' = b := (sBase_inj_idx hr (by omega : sBase b' + r - sBase b < sLen b) (by omega)).1
      subst hb; exact ⟨rfl, by omega⟩
    rw [dif_neg h1, dif_neg h]

lemma basisFun_comm_e0 (t : RIdx) (m : M.{u}) : basisFun t (e0M.{u} m) = e0M.{u} (basisFun t m) := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
  have hv := of_decide_eq_true hvt
  ext p; obtain ⟨b', r, hr, rfl⟩ := fin14_decomp p
  rw [basisFun_apply _ _ b' r hr, e0M_eq_par _ b' r hr]
  by_cases h : b' = b ∧ k ≤ r
  · rcases h with ⟨hb', hkr⟩; subst hb'
    have hrm : r - k < sLen a := by fin_cases a <;> fin_cases b' <;> dsimp [sLen] at hv hr ⊢ <;> omega
    rw [dif_pos ⟨rfl, hkr⟩, e0M_eq_par m a (r - k) hrm]
    have hp : (sTop a + (r - k)) % 2 = (sTop b' + r) % 2 := by dsimp at hv; omega
    rw [hp]
    by_cases h0 : (sTop b' + r) % 2 = 0
    · rw [if_pos h0, if_pos h0, basisFun_apply _ _ b' r hr, dif_pos ⟨rfl, hkr⟩]
    · rw [if_neg h0, if_neg h0]
  · rw [dif_neg h]
    by_cases h0 : (sTop b' + r) % 2 = 0
    · rw [if_pos h0, basisFun_apply _ _ b' r hr, dif_neg h]
    · rw [if_neg h0]

lemma basisFun_comm_e1 (t : RIdx) (m : M.{u}) : basisFun t (e1M.{u} m) = e1M.{u} (basisFun t m) := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
  have hv := of_decide_eq_true hvt
  ext p; obtain ⟨b', r, hr, rfl⟩ := fin14_decomp p
  rw [basisFun_apply _ _ b' r hr, e1M_eq_par _ b' r hr]
  by_cases h : b' = b ∧ k ≤ r
  · rcases h with ⟨hb', hkr⟩; subst hb'
    have hrm : r - k < sLen a := by fin_cases a <;> fin_cases b' <;> dsimp [sLen] at hv hr ⊢ <;> omega
    rw [dif_pos ⟨rfl, hkr⟩, e1M_eq_par m a (r - k) hrm]
    have hp : (sTop a + (r - k)) % 2 = (sTop b' + r) % 2 := by dsimp at hv; omega
    rw [hp]
    by_cases h0 : (sTop b' + r) % 2 = 1
    · rw [if_pos h0, if_pos h0, basisFun_apply _ _ b' r hr, dif_pos ⟨rfl, hkr⟩]
    · rw [if_neg h0, if_neg h0]
  · rw [dif_neg h]
    by_cases h0 : (sTop b' + r) % 2 = 1
    · rw [if_pos h0, basisFun_apply _ _ b' r hr, dif_neg h]
    · rw [if_neg h0]

lemma basisFun_comm_α (t : RIdx) (m : M.{u}) : basisFun t (αM.{u} m) = αM.{u} (basisFun t m) := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
  have hv := of_decide_eq_true hvt
  have hvp : (sTop b + k) % 2 = sTop a := hv.1
  ext p; obtain ⟨b', r, hr, rfl⟩ := fin14_decomp p
  rw [basisFun_apply _ _ b' r hr, αM_eq_par _ b' r hr]
  by_cases hL : b' = b ∧ k ≤ r
  · rcases hL with ⟨hb', hkr⟩; subst hb'
    have hrm : r - k < sLen a := by fin_cases a <;> fin_cases b' <;> dsimp [sLen] at hv hr ⊢ <;> omega
    rw [dif_pos ⟨rfl, hkr⟩, αM_eq_par m a (r - k) hrm]
    by_cases hR1 : 1 ≤ r ∧ (sTop b' + r) % 2 = 0
    · rw [dif_pos hR1, basisFun_apply _ m b' (r - 1) (by omega)]
      by_cases hp : 1 ≤ r - k ∧ (sTop a + (r - k)) % 2 = 0
      · rw [dif_pos hp, dif_pos ⟨rfl, by dsimp; omega⟩]
        exact congrArg (fun x => (m x).down) (Fin.ext (by dsimp; omega))
      · rw [dif_neg hp, dif_neg]; intro hc; dsimp at hc; apply hp; exact ⟨by omega, by omega⟩
    · rw [dif_neg hR1, dif_neg]; intro hp; apply hR1; exact ⟨by omega, by omega⟩
  · rw [dif_neg hL]
    by_cases hR1 : 1 ≤ r ∧ (sTop b' + r) % 2 = 0
    · rw [dif_pos hR1, basisFun_apply _ m b' (r - 1) (by omega), dif_neg]
      intro hc; dsimp at hc; apply hL; exact ⟨hc.1, by omega⟩
    · rw [dif_neg hR1]

lemma basisFun_comm_β (t : RIdx) (m : M.{u}) : basisFun t (βM.{u} m) = βM.{u} (basisFun t m) := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hvt⟩
  have hv := of_decide_eq_true hvt
  have hvp : (sTop b + k) % 2 = sTop a := hv.1
  ext p; obtain ⟨b', r, hr, rfl⟩ := fin14_decomp p
  rw [basisFun_apply _ _ b' r hr, βM_eq_par _ b' r hr]
  by_cases hL : b' = b ∧ k ≤ r
  · rcases hL with ⟨hb', hkr⟩; subst hb'
    have hrm : r - k < sLen a := by fin_cases a <;> fin_cases b' <;> dsimp [sLen] at hv hr ⊢ <;> omega
    rw [dif_pos ⟨rfl, hkr⟩, βM_eq_par m a (r - k) hrm]
    by_cases hR1 : 1 ≤ r ∧ (sTop b' + r) % 2 = 1
    · rw [dif_pos hR1, basisFun_apply _ m b' (r - 1) (by omega)]
      by_cases hp : 1 ≤ r - k ∧ (sTop a + (r - k)) % 2 = 1
      · rw [dif_pos hp, dif_pos ⟨rfl, by dsimp; omega⟩]
        exact congrArg (fun x => (m x).down) (Fin.ext (by dsimp; omega))
      · rw [dif_neg hp, dif_neg]; intro hc; dsimp at hc; apply hp; exact ⟨by omega, by omega⟩
    · rw [dif_neg hR1, dif_neg]; intro hp; apply hR1; exact ⟨by omega, by omega⟩
  · rw [dif_neg hL]
    by_cases hR1 : 1 ≤ r ∧ (sTop b' + r) % 2 = 1
    · rw [dif_pos hR1, basisFun_apply _ m b' (r - 1) (by omega), dif_neg]
      intro hc; dsimp at hc; apply hL; exact ⟨hc.1, by omega⟩
    · rw [dif_neg hR1]

def basisEnd (t : RIdx) : R.{u} :=
  mkEndA.{u}
    { toFun := basisFun t
      map_add' := fun x y => by ext p; simp only [basisFun, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        ext p; simp only [basisFun, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    (basisFun_comm_e0.{u} t) (basisFun_comm_e1.{u} t) (basisFun_comm_α.{u} t) (basisFun_comm_β.{u} t)

noncomputable def coordR (f : R.{u}) (t : RIdx) : K.{u} :=
  f (Pi.single ⟨sBase t.1.1, by rcases t with ⟨⟨a, _, _⟩, _⟩; fin_cases a <;> simp [sBase]⟩ 1)
    ⟨sBase t.1.2.1 + t.1.2.2.val, by
      have hv := of_decide_eq_true t.2
      rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, _⟩
      fin_cases a <;> fin_cases b <;> simp [sBase, sLen] at hv ⊢ <;> omega⟩

lemma coordR_add (f g : R) (t : RIdx) : coordR (f + g) t = coordR f t + coordR g t := rfl
lemma coordR_zero (t : RIdx) : coordR 0 t = 0 := rfl
lemma coordR_smul (c : K) (f : R) (t : RIdx) : coordR (c • f) t = c * coordR f t := rfl
lemma coordR_sum {ι : Type*} (s : Finset ι) (F : ι → R) (t : RIdx) :
    coordR (∑ x ∈ s, F x) t = ∑ x ∈ s, coordR (F x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coordR_add, ih]

lemma coordR_basisEnd (t t' : RIdx) : coordR (basisEnd t) t' = if t = t' then 1 else 0 := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩
  rcases t' with ⟨⟨a', b', ⟨k', hk'⟩⟩, hv'⟩
  have h1 := of_decide_eq_true hv
  have h2 := of_decide_eq_true hv'
  have hk'_lt : k' < sLen b' := h2.2.1
  change basisFun ⟨(a, b, ⟨k, hk⟩), hv⟩
    (Pi.single ⟨sBase a', by fin_cases a' <;> simp [sBase]⟩ 1)
    ⟨sBase b' + k', by fin_cases b' <;> dsimp [sBase, sLen] at hk'_lt ⊢ <;> omega⟩ = _
  rw [basisFun_apply _ _ b' k' hk'_lt]
  by_cases h : b' = b ∧ k ≤ k'
  · rw [dif_pos h, Pi.single_apply]
    by_cases heq : sBase a + (k' - k) = sBase a'
    · have h0 : sBase a + (k' - k) = sBase a' + 0 := by omega
      have hrm : k' - k < sLen a := by
        have : k' < sLen b := h.1 ▸ hk'_lt
        fin_cases a <;> fin_cases b <;> dsimp [sLen] at h1 this h ⊢ <;> omega
      have hpos : 0 < sLen a' := by fin_cases a' <;> decide
      have ⟨haa, hkk⟩ := sBase_inj_idx hrm hpos h0
      have hk_eq : k = k' := by omega
      have hteq : (⟨(a, b, ⟨k, hk⟩), hv⟩ : RIdx) = ⟨(a', b', ⟨k', hk'⟩), hv'⟩ :=
        Subtype.ext (Prod.ext haa (Prod.ext h.1.symm (Fin.ext hk_eq)))
      rw [if_pos (Fin.ext heq), if_pos hteq]
    · have htne : (⟨(a, b, ⟨k, hk⟩), hv⟩ : RIdx) ≠ ⟨(a', b', ⟨k', hk'⟩), hv'⟩ := by
        intro hc; have := congrArg Subtype.val hc
        have haa : a = a' := congrArg Prod.fst this
        have hkk : k = k' := congrArg (fun x => x.2.2.val) this
        exact heq (by rw [haa, hkk]; omega)
      rw [if_neg (fun hf => heq (congrArg Fin.val hf)), if_neg htne]
  · rw [dif_neg h, if_neg]
    intro hc; apply h; have := congrArg Subtype.val hc
    exact ⟨(congrArg (fun x => x.2.1) this).symm, by have : k = k' := congrArg (fun x => x.2.2.val) this; omega⟩

lemma basisEnd_mul_valid {t₂ t₁ : RIdx}
    (h1 : t₂.1.1 = t₁.1.2.1) (h2 : t₁.1.2.2.val + t₂.1.2.2.val < sLen t₂.1.2.1) :
    isValidR t₁.1.1 t₂.1.2.1 ⟨t₁.1.2.2.val + t₂.1.2.2.val, by
      have : sLen t₂.1.2.1 ≤ 5 := by generalize t₂.1.2.1 = c; fin_cases c <;> simp [sLen]
      omega⟩ = true := by
  have p1 := of_decide_eq_true t₁.2
  have p2 := of_decide_eq_true t₂.2
  have h1p : (sTop t₁.1.2.1 + t₁.1.2.2.val) % 2 = sTop t₁.1.1 := p1.1
  have h1l : sLen t₁.1.2.1 - t₁.1.2.2.val ≤ sLen t₁.1.1 := p1.2.2
  have h2p : (sTop t₂.1.2.1 + t₂.1.2.2.val) % 2 = sTop t₁.1.2.1 := h1 ▸ p2.1
  have h2l : sLen t₂.1.2.1 - t₂.1.2.2.val ≤ sLen t₁.1.2.1 := h1 ▸ p2.2.2
  refine decide_eq_true ⟨?_, h2, ?_⟩
  · change (sTop t₂.1.2.1 + (t₁.1.2.2.val + t₂.1.2.2.val)) % 2 = sTop t₁.1.1
    rw [Nat.add_comm t₁.1.2.2.val t₂.1.2.2.val, ← Nat.add_assoc, Nat.add_mod, h2p]; omega
  · change sLen t₂.1.2.1 - (t₁.1.2.2.val + t₂.1.2.2.val) ≤ sLen t₁.1.1
    calc sLen t₂.1.2.1 - (t₁.1.2.2.val + t₂.1.2.2.val)
        = sLen t₂.1.2.1 - t₂.1.2.2.val - t₁.1.2.2.val := by rw [Nat.add_comm, Nat.sub_add_eq]
      _ ≤ sLen t₁.1.2.1 - t₁.1.2.2.val := Nat.sub_le_sub_right h2l _
      _ ≤ sLen t₁.1.1 := h1l

lemma basisEnd_mul_eq (t₂ t₁ : RIdx) :
    basisEnd t₂ * basisEnd t₁ =
      if h : t₂.1.1 = t₁.1.2.1 ∧ t₁.1.2.2.val + t₂.1.2.2.val < sLen t₂.1.2.1 then
        basisEnd ⟨(t₁.1.1, t₂.1.2.1, ⟨t₁.1.2.2.val + t₂.1.2.2.val, by
          have : sLen t₂.1.2.1 ≤ 5 := by generalize t₂.1.2.1 = c; fin_cases c <;> simp [sLen]
          omega⟩), basisEnd_mul_valid h.1 h.2⟩
      else 0 := by
  rcases t₂ with ⟨⟨b', c, ⟨k2, hk2⟩⟩, hv2⟩
  rcases t₁ with ⟨⟨a, b, ⟨k1, hk1⟩⟩, hv1⟩
  have h1 := of_decide_eq_true hv1
  have h2 := of_decide_eq_true hv2
  dsimp at h1 h2
  apply LinearMap.ext; intro m; funext p
  by_cases h : b' = b ∧ k1 + k2 < sLen c
  · rcases h with ⟨rfl, hlt⟩
    have hlhs : (basisEnd ⟨(b', c, ⟨k2, hk2⟩), hv2⟩ * basisEnd ⟨(a, b', ⟨k1, hk1⟩), hv1⟩) m p =
        basisFun ⟨(b', c, ⟨k2, hk2⟩), hv2⟩ (basisFun ⟨(a, b', ⟨k1, hk1⟩), hv1⟩ m) p := rfl
    have hrhs : (if h : b' = b' ∧ k1 + k2 < sLen c then
          basisEnd ⟨(a, c, ⟨k1 + k2, by
            have : sLen c ≤ 5 := by fin_cases c <;> simp [sLen]
            omega⟩),
            basisEnd_mul_valid (t₂ := ⟨(b', c, ⟨k2, hk2⟩), hv2⟩) (t₁ := ⟨(a, b', ⟨k1, hk1⟩), hv1⟩) h.1 h.2⟩ else 0) m p =
        basisFun ⟨(a, c, ⟨k1 + k2, by
          have : sLen c ≤ 5 := by fin_cases c <;> simp [sLen]
          omega⟩),
          basisEnd_mul_valid (t₂ := ⟨(b', c, ⟨k2, hk2⟩), hv2⟩) (t₁ := ⟨(a, b', ⟨k1, hk1⟩), hv1⟩) rfl hlt⟩ m p := by
      rw [dif_pos ⟨rfl, hlt⟩]; rfl
    rw [hlhs, hrhs]; unfold basisFun; dsimp only
    by_cases hp : sBase c + (k1 + k2) ≤ p.val ∧ p.val < sBase c + sLen c
    · have hp1 : sBase c + k2 ≤ p.val ∧ p.val < sBase c + sLen c := ⟨by omega, hp.2⟩
      have hp2 : sBase b' + k1 ≤ sBase b' + (p.val - (sBase c + k2)) ∧
          sBase b' + (p.val - (sBase c + k2)) < sBase b' + sLen b' := ⟨by omega, by omega⟩
      rw [dif_pos hp1, dif_pos hp2, dif_pos hp]
      exact congrArg m (Fin.ext (by dsimp; omega))
    · rw [dif_neg hp]
      by_cases hp1 : sBase c + k2 ≤ p.val ∧ p.val < sBase c + sLen c
      · have hp2 : ¬ (sBase b' + k1 ≤ sBase b' + (p.val - (sBase c + k2)) ∧
            sBase b' + (p.val - (sBase c + k2)) < sBase b' + sLen b') := by omega
        rw [dif_pos hp1, dif_neg hp2]
      · rw [dif_neg hp1]
  · have hlhs : (basisEnd ⟨(b', c, ⟨k2, hk2⟩), hv2⟩ * basisEnd ⟨(a, b, ⟨k1, hk1⟩), hv1⟩) m p =
        basisFun ⟨(b', c, ⟨k2, hk2⟩), hv2⟩ (basisFun ⟨(a, b, ⟨k1, hk1⟩), hv1⟩ m) p := rfl
    have hrhs : (if h : b' = b ∧ k1 + k2 < sLen c then
          basisEnd ⟨(a, c, ⟨k1 + k2, by
            have : sLen c ≤ 5 := by fin_cases c <;> simp [sLen]
            omega⟩),
            basisEnd_mul_valid (t₂ := ⟨(b', c, ⟨k2, hk2⟩), hv2⟩) (t₁ := ⟨(a, b, ⟨k1, hk1⟩), hv1⟩) h.1 h.2⟩ else 0) m p = 0 := by
      rw [dif_neg h]; rfl
    rw [hlhs, hrhs]; unfold basisFun; dsimp only
    by_cases hp1 : sBase c + k2 ≤ p.val ∧ p.val < sBase c + sLen c
    · rw [dif_pos hp1]
      have hp2 : ¬ (sBase b + k1 ≤ sBase b' + (p.val - (sBase c + k2)) ∧
          sBase b' + (p.val - (sBase c + k2)) < sBase b + sLen b) := by
        intro hq
        have hbb : b' = b := (sBase_inj_idx (by omega : p.val - (sBase c + k2) < sLen b')
          (by omega : sBase b' + (p.val - (sBase c + k2)) - sBase b < sLen b) (by omega)).1
        subst hbb; exact h ⟨rfl, by omega⟩
      rw [dif_neg hp2]
    · rw [dif_neg hp1]

private lemma smul_gE1 (m : M.{u}) : gE1.{u} • m = e0M.{u} m := by change ρ gE1 m = e0M m; rw [ρ_gE1]
private lemma smul_gA (m : M.{u}) : gA.{u} • m = αM.{u} m := by change ρ gA m = αM m; rw [ρ_gA]
private lemma smul_gB (m : M.{u}) : gB.{u} • m = βM.{u} m := by change ρ gB m = βM m; rw [ρ_gB]

set_option maxHeartbeats 800000 in
private lemma eq_sum_basisEnd_base (f : R.{u}) (i : Fin 4) :
    let vi : M.{u} := Pi.single ⟨sBase i, by fin_cases i <;> simp [sBase]⟩ 1
    f vi = ∑ t : RIdx, coordR f t • basisEnd t vi := by
  intro vi
  have hvi0 : (sTop i = 0 → gE1 • vi = vi) ∧ (sTop i = 1 → gE1 • vi = 0) := by
    constructor <;> intro hi <;> rw [smul_gE1] <;> funext x <;>
      fin_cases i <;> simp only [sTop, sBase, vi, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      (try exact absurd hi (by decide)) <;>
      fin_cases x <;> simp [e0M, Pi.single_apply]
  have hpar : ∀ (j : Fin 4) (s : ℕ) (hs : s < sLen j),
      let qj : Fin 14 := ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩
      ((sTop j + s) % 2 ≠ sTop i → f vi qj = 0) ∧ (sLen j - s > sLen i → f vi qj = 0) := by
    intro j s hs
    refine ⟨?_, ?_⟩
    · intro hne
      have hfvi :
          (sTop j = 0 ∧ s % 2 = 0 → (gE1 • f vi) ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = f vi ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩) ∧
          (sTop j = 1 ∧ s % 2 = 1 → (gE1 • f vi) ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = f vi ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩) ∧
          ((sTop j + s) % 2 = 1 → (gE1 • f vi) ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = 0) := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [smul_gE1] <;>
          fin_cases j <;> dsimp only [sTop, sBase, sLen] at hs h ⊢ <;>
          interval_cases s <;> simp [e0M] at h ⊢
      by_cases hi : sTop i = 0
      · have h1 : (sTop j + s) % 2 = 1 := by omega
        have := congrFun (f.map_smul gE1 vi) ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩
        rw [hvi0.1 hi, hfvi.2.2 h1] at this; exact this
      · have hi1 : sTop i = 1 := by fin_cases i <;> simp [sTop] at hi ⊢
        have := congrFun (f.map_smul gE1 vi) ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩
        rw [hvi0.2 hi1, map_zero, Pi.zero_apply] at this
        have h0' : (sTop j + s) % 2 = 0 := by omega
        by_cases hj : sTop j = 0
        · rw [hfvi.1 ⟨hj, by omega⟩] at this; exact this.symm
        · have hj1 : sTop j = 1 := by fin_cases j <;> simp [sTop] at hj ⊢
          rw [hfvi.2.1 ⟨hj1, by omega⟩] at this; exact this.symm
    · intro hgt
      have hkill_gen : ∀ (g : A.{u}) (p q : Fin 14),
          g • vi = 0 → (g • f vi) q = f vi p → f vi p = 0 := by
        intro g p q hk hact
        have := congrFun (f.map_smul g vi) q
        rw [hk, map_zero, Pi.zero_apply, hact] at this
        exact this.symm
      fin_cases i <;> fin_cases j <;> dsimp only [sLen] at hs hgt <;> (try omega)
      · interval_cases s <;> (try omega)
        · exact hkill_gen (gB * gA * gB) 0 3
            (by rw [mul_smul, mul_smul, smul_gB, smul_gA, smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, αM, βM, Pi.single_apply])
            (by rw [mul_smul, mul_smul, smul_gB, smul_gA, smul_gB]; simp [αM, βM])
        · exact hkill_gen (gA * gB * gA) 1 4
            (by rw [mul_smul, mul_smul, smul_gA, smul_gB, smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, βM, Pi.single_apply])
            (by rw [mul_smul, mul_smul, smul_gA, smul_gB, smul_gA]; simp [αM, βM])
      · interval_cases s <;> (try omega)
        · exact hkill_gen (gA * gB * gA) 5 8
            (by rw [mul_smul, mul_smul, smul_gA, smul_gB, smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, βM, Pi.single_apply])
            (by rw [mul_smul, mul_smul, smul_gA, smul_gB, smul_gA]; simp [αM, βM])
        · exact hkill_gen (gB * gA * gB) 6 9
            (by rw [mul_smul, mul_smul, smul_gB, smul_gA, smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, αM, βM, Pi.single_apply])
            (by rw [mul_smul, mul_smul, smul_gB, smul_gA, smul_gB]; simp [αM, βM])
      · interval_cases s <;> (try omega)
        · exact hkill_gen gB 0 1
            (by rw [smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, βM, Pi.single_apply])
            (by rw [smul_gB]; simp [βM])
        · exact hkill_gen gA 1 2
            (by rw [smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, Pi.single_apply])
            (by rw [smul_gA]; simp [αM])
        · exact hkill_gen gB 2 3
            (by rw [smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, βM, Pi.single_apply])
            (by rw [smul_gB]; simp [βM])
        · exact hkill_gen gA 3 4
            (by rw [smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, Pi.single_apply])
            (by rw [smul_gA]; simp [αM])
      · interval_cases s <;> (try omega)
        · exact hkill_gen gA 5 6
            (by rw [smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, Pi.single_apply])
            (by rw [smul_gA]; simp [αM])
        · exact hkill_gen gB 6 7
            (by rw [smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, βM, Pi.single_apply])
            (by rw [smul_gB]; simp [βM])
        · exact hkill_gen gA 7 8
            (by rw [smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, Pi.single_apply])
            (by rw [smul_gA]; simp [αM])
        · exact hkill_gen gB 8 9
            (by rw [smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, βM, Pi.single_apply])
            (by rw [smul_gB]; simp [βM])
      · interval_cases s <;> (try omega)
        · exact hkill_gen gB 10 11
            (by rw [smul_gB]; funext x; fin_cases x <;> simp [vi, sBase, βM, Pi.single_apply])
            (by rw [smul_gB]; simp [βM])
        · exact hkill_gen gA 11 12
            (by rw [smul_gA]; funext x; fin_cases x <;> simp [vi, sBase, αM, Pi.single_apply])
            (by rw [smul_gA]; simp [αM])
  funext q
  have hq_sum : (∑ t : RIdx, coordR f t • basisEnd t vi) q =
      ∑ t : RIdx, coordR f t * basisEnd t vi q :=
    calc (∑ t : RIdx, coordR f t • basisEnd t vi) q
        = ∑ t : RIdx, (coordR f t • basisEnd t vi) q := Finset.sum_apply q _ _
      _ = ∑ t : RIdx, coordR f t * basisEnd t vi q := Finset.sum_congr rfl fun _ _ => rfl
  rw [hq_sum]
  obtain ⟨j, s, hs, rfl⟩ := fin14_decomp q
  have hks_lt : s < 5 := by fin_cases j <;> dsimp [sLen] at hs <;> omega
  by_cases hv : isValidR i j ⟨s, hks_lt⟩ = true
  · let t0 : RIdx := ⟨(i, j, ⟨s, hks_lt⟩), hv⟩
    rw [Finset.sum_eq_single t0]
    · have hb1 : basisEnd t0 vi ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = 1 := by
        change basisFun t0 vi ⟨sBase j + s, _⟩ = 1
        rw [basisFun_apply t0 vi j s hs]; simp [t0, vi]
      rw [hb1, mul_one]; rfl
    · intro t _ hne
      have h0 : basisEnd t vi ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = 0 := by
        rcases t with ⟨⟨a', b', ⟨k', hk'⟩⟩, hvt⟩
        change basisFun ⟨(a', b', ⟨k', hk'⟩), hvt⟩ vi ⟨sBase j + s, _⟩ = 0
        rw [basisFun_apply _ vi j s hs]
        by_cases hc : j = b' ∧ k' ≤ s
        · rw [dif_pos hc]
          have hne_idx : (⟨sBase a' + (s - k'), by
              have hvt' := of_decide_eq_true hvt
              have hrm : s - k' < sLen a' := by
                have hs' : s < sLen b' := hc.1 ▸ hs
                fin_cases a' <;> fin_cases b' <;> dsimp [sLen] at hvt' hs' hc ⊢ <;> omega
              fin_cases a' <;> dsimp [sBase, sLen] at hrm ⊢ <;> omega⟩ : Fin 14) ≠
              ⟨sBase i, by fin_cases i <;> simp [sBase]⟩ := by
            intro heq; apply hne; apply Subtype.ext
            have hvt' := of_decide_eq_true hvt
            have hrm : s - k' < sLen a' := by
              have hs' : s < sLen b' := hc.1 ▸ hs
              fin_cases a' <;> fin_cases b' <;> dsimp [sLen] at hvt' hs' hc ⊢ <;> omega
            have hpos : 0 < sLen i := by fin_cases i <;> decide
            have heq' : sBase a' + (s - k') = sBase i + 0 := by
              have := congrArg Fin.val heq; dsimp at this; omega
            have hai : a' = i := (sBase_inj_idx hrm hpos heq').1
            subst hai
            have hks : k' = s := by have := congrArg Fin.val heq; dsimp at this; omega
            exact Prod.ext rfl (Prod.ext hc.1.symm (Fin.ext hks))
          exact Pi.single_eq_of_ne hne_idx _
        · exact dif_neg hc
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ t0) h
  · have hzero_rhs : ∀ t : RIdx,
        basisEnd t vi ⟨sBase j + s, by fin_cases j <;> simp [sBase, sLen] at hs ⊢ <;> omega⟩ = 0 := by
      intro t; rcases t with ⟨⟨a', b', ⟨k', hk'⟩⟩, hvt⟩
      change basisFun ⟨(a', b', ⟨k', hk'⟩), hvt⟩ vi ⟨sBase j + s, _⟩ = 0
      rw [basisFun_apply _ vi j s hs]
      by_cases hc : j = b' ∧ k' ≤ s
      · rw [dif_pos hc]
        have hne_idx : (⟨sBase a' + (s - k'), by
            have hvt' := of_decide_eq_true hvt
            have hrm : s - k' < sLen a' := by
              have hs' : s < sLen b' := hc.1 ▸ hs
              fin_cases a' <;> fin_cases b' <;> dsimp [sLen] at hvt' hs' hc ⊢ <;> omega
            fin_cases a' <;> dsimp [sBase, sLen] at hrm ⊢ <;> omega⟩ : Fin 14) ≠
            ⟨sBase i, by fin_cases i <;> simp [sBase]⟩ := by
          intro heq; apply hv
          have hvt' := of_decide_eq_true hvt
          have hrm : s - k' < sLen a' := by
            have hs' : s < sLen b' := hc.1 ▸ hs
            fin_cases a' <;> fin_cases b' <;> dsimp [sLen] at hvt' hs' hc ⊢ <;> omega
          have hpos : 0 < sLen i := by fin_cases i <;> decide
          have heq' : sBase a' + (s - k') = sBase i + 0 := by
            have := congrArg Fin.val heq; dsimp at this; omega
          have hai : a' = i := (sBase_inj_idx hrm hpos heq').1
          subst hai
          have hks : k' = s := by have := congrArg Fin.val heq; dsimp at this; omega
          have hkeq : (⟨s, hks_lt⟩ : Fin 5) = ⟨k', hk'⟩ := Fin.ext hks.symm
          rw [hc.1, hkeq]; exact hvt
        exact Pi.single_eq_of_ne hne_idx _
      · exact dif_neg hc
    simp_rw [hzero_rhs, mul_zero, Finset.sum_const_zero]
    have hnot : ¬ ((sTop j + s) % 2 = sTop i ∧ s < sLen j ∧ sLen j - s ≤ sLen i) :=
      fun h => hv (decide_eq_true h)
    by_cases h1 : (sTop j + s) % 2 ≠ sTop i
    · exact (hpar j s hs).1 h1
    · exact (hpar j s hs).2 (by omega)

set_option maxHeartbeats 800000 in
lemma eq_sum_basisEnd (f : R.{u}) : f = ∑ t : RIdx, coordR f t • basisEnd t := by
  have hgen : ∀ (i : Fin 4) (r : ℕ) (hr : r < sLen i),
      let idx : Fin 14 := ⟨sBase i + r, by fin_cases i <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩
      f (Pi.single idx 1) = ∑ t : RIdx, coordR f t • basisEnd t (Pi.single idx 1) := by
    intro i r hr
    have hstep : ∀ (a : A.{u}),
        a • (Pi.single ⟨sBase i, by fin_cases i <;> simp [sBase]⟩ (1 : K) : M) =
          Pi.single ⟨sBase i + r, by fin_cases i <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ 1 →
        f (Pi.single ⟨sBase i + r, by fin_cases i <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ 1) =
        ∑ t : RIdx, coordR f t • basisEnd t (Pi.single ⟨sBase i + r, by fin_cases i <;> simp [sBase, sLen] at hr ⊢ <;> omega⟩ 1) := by
      intro a hvec
      rw [← hvec, f.map_smul, eq_sum_basisEnd_base f i]
      have hsmul : ∀ (s : Finset RIdx) (g : RIdx → M.{u}), a • ∑ t ∈ s, g t = ∑ t ∈ s, a • g t :=
        fun s g => map_sum (DistribMulAction.toAddMonoidHom M.{u} a) g s
      rw [hsmul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_comm, (basisEnd t).map_smul]
    fin_cases i <;> dsimp only [sLen] at hr <;> interval_cases r
    · exact hstep 1 (one_smul _ _)
    · exact hstep gB (by rw [smul_gB]; funext q; fin_cases q <;> simp [βM, sBase, Pi.single_apply])
    · exact hstep (gA * gB) (by rw [mul_smul, smul_gB, smul_gA]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep (gB * gA * gB) (by rw [mul_smul, mul_smul, smul_gB, smul_gA, smul_gB]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep (gA * gB * gA * gB) (by rw [mul_smul, mul_smul, mul_smul, smul_gB, smul_gA, smul_gB, smul_gA]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep 1 (one_smul _ _)
    · exact hstep gA (by rw [smul_gA]; funext q; fin_cases q <;> simp [αM, sBase, Pi.single_apply])
    · exact hstep (gB * gA) (by rw [mul_smul, smul_gA, smul_gB]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep (gA * gB * gA) (by rw [mul_smul, mul_smul, smul_gA, smul_gB, smul_gA]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep (gB * gA * gB * gA) (by rw [mul_smul, mul_smul, mul_smul, smul_gA, smul_gB, smul_gA, smul_gB]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep 1 (one_smul _ _)
    · exact hstep gB (by rw [smul_gB]; funext q; fin_cases q <;> simp [βM, sBase, Pi.single_apply])
    · exact hstep (gA * gB) (by rw [mul_smul, smul_gB, smul_gA]; funext q; fin_cases q <;> simp [αM, βM, sBase, Pi.single_apply])
    · exact hstep 1 (one_smul _ _)
  apply LinearMap.ext; intro m; funext p
  let S : R.{u} := ∑ t : RIdx, coordR f t • basisEnd t
  have hm : m = ∑ idx : Fin 14, m idx • Pi.single idx (1 : K) := by
    funext q
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hf_m : f m = ∑ idx : Fin 14, m idx • f (Pi.single idx 1) := by
    conv_lhs => rw [hm]
    rw [map_sum]
    exact Finset.sum_congr rfl fun idx _ => f.map_smul_of_tower _ _
  have hS_m : S m = ∑ idx : Fin 14, m idx • S (Pi.single idx 1) := by
    conv_lhs => rw [hm]
    rw [map_sum]
    exact Finset.sum_congr rfl fun idx _ => S.map_smul_of_tower _ _
  have heq_m : f m = S m := by
    rw [hf_m, hS_m]
    refine Finset.sum_congr rfl fun idx _ => congrArg (m idx • ·) ?_
    obtain ⟨i, r, hr, hidx⟩ := fin14_decomp idx
    rw [hidx]
    exact (hgen i r hr).trans (by
      change _ = (∑ t : RIdx, coordR f t • basisEnd t) (Pi.single _ 1)
      rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl)
  exact congrFun heq_m p

lemma ext_coordR {f g : R} (h : ∀ t : RIdx, coordR f t = coordR g t) : f = g := by
  rw [eq_sum_basisEnd f, eq_sum_basisEnd g]
  exact Finset.sum_congr rfl fun t _ => by rw [h t]

noncomputable def coordREquiv : R ≃ₗ[K] (RIdx → K) where
  toFun := coordR
  invFun c := ∑ t : RIdx, c t • basisEnd t
  map_add' f g := funext fun t => coordR_add f g t
  map_smul' c f := funext fun t => coordR_smul c f t
  left_inv f := (eq_sum_basisEnd f).symm
  right_inv c := by
    ext t; rw [coordR_sum]
    simp_rw [coordR_smul, coordR_basisEnd, mul_ite, mul_one, mul_zero]
    simp

lemma coordR_mul (f g : R) (t : RIdx) :
    coordR (f * g) t =
      ∑ t₂ : RIdx, ∑ t₁ : RIdx,
        if t₂.1.1 = t₁.1.2.1 ∧ t₁.1.1 = t.1.1 ∧ t₂.1.2.1 = t.1.2.1 ∧
            t₁.1.2.2.val + t₂.1.2.2.val = t.1.2.2.val
        then coordR f t₂ * coordR g t₁ else 0 := by
  conv_lhs => rw [eq_sum_basisEnd f, eq_sum_basisEnd g]
  rw [Finset.sum_mul, coordR_sum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [Finset.mul_sum, coordR_sum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [smul_mul_smul_comm, basisEnd_mul_eq, coordR_smul]
  by_cases h : t₂.1.1 = t₁.1.2.1 ∧ t₁.1.2.2.val + t₂.1.2.2.val < sLen t₂.1.2.1
  · rw [dif_pos h, coordR_basisEnd]
    have hlt5 : t₁.1.2.2.val + t₂.1.2.2.val < 5 := by
      have : sLen t₂.1.2.1 ≤ 5 := by generalize t₂.1.2.1 = c; fin_cases c <;> simp [sLen]
      omega
    have hv' := basisEnd_mul_valid h.1 h.2
    by_cases heq : (t₁.1.1 = t.1.1 ∧ t₂.1.2.1 = t.1.2.1 ∧ t₁.1.2.2.val + t₂.1.2.2.val = t.1.2.2.val)
    · have ht_eq : (⟨(t₁.1.1, t₂.1.2.1, ⟨t₁.1.2.2.val + t₂.1.2.2.val, hlt5⟩), hv'⟩ : RIdx) = t :=
        Subtype.ext (Prod.ext heq.1 (Prod.ext heq.2.1 (Fin.ext heq.2.2)))
      rw [if_pos ht_eq, if_pos ⟨h.1, heq⟩, mul_one]
    · have ht_ne : (⟨(t₁.1.1, t₂.1.2.1, ⟨t₁.1.2.2.val + t₂.1.2.2.val, hlt5⟩), hv'⟩ : RIdx) ≠ t := by
        intro hc; apply heq
        have hc' := congrArg Subtype.val hc
        rcases t with ⟨⟨ta, tb, ⟨tk, htk⟩⟩, htv⟩
        simp only [Prod.mk.injEq] at hc'
        exact ⟨hc'.1, hc'.2.1, congrArg Fin.val hc'.2.2⟩
      rw [if_neg ht_ne, if_neg (fun hc => heq hc.2), mul_zero]
  · rw [dif_neg h, coordR_zero, mul_zero, if_neg]
    intro hc; apply h; refine ⟨hc.1, ?_⟩
    rw [hc.2.2.2, hc.2.2.1]; exact (of_decide_eq_true t.2).2.1

lemma coordR_mul_basisEnd (f : R) (t₁ t : RIdx) :
    coordR (f * basisEnd t₁) t =
      if h : t₁.1.1 = t.1.1 ∧ t₁.1.2.2.val ≤ t.1.2.2.val ∧
          isValidR t₁.1.2.1 t.1.2.1 ⟨t.1.2.2.val - t₁.1.2.2.val, by omega⟩ = true
      then coordR f ⟨(t₁.1.2.1, t.1.2.1, ⟨t.1.2.2.val - t₁.1.2.2.val, by omega⟩), h.2.2⟩
      else 0 := by
  rw [coordR_mul]
  have hrhs : ∀ t₂ : RIdx, (∑ t₁' : RIdx,
      if t₂.1.1 = t₁'.1.2.1 ∧ t₁'.1.1 = t.1.1 ∧ t₂.1.2.1 = t.1.2.1 ∧ t₁'.1.2.2.val + t₂.1.2.2.val = t.1.2.2.val
      then coordR f t₂ * coordR (basisEnd t₁) t₁' else 0) =
      if t₂.1.1 = t₁.1.2.1 ∧ t₁.1.1 = t.1.1 ∧ t₂.1.2.1 = t.1.2.1 ∧ t₁.1.2.2.val + t₂.1.2.2.val = t.1.2.2.val
      then coordR f t₂ else 0 := by
    intro t₂
    rw [Finset.sum_eq_single t₁]
    · simp [coordR_basisEnd]
    · intro t₁' _ hne; split_ifs <;> simp [coordR_basisEnd, hne.symm]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  simp_rw [hrhs]
  by_cases h : t₁.1.1 = t.1.1 ∧ t₁.1.2.2.val ≤ t.1.2.2.val ∧
      isValidR t₁.1.2.1 t.1.2.1 ⟨t.1.2.2.val - t₁.1.2.2.val, by omega⟩ = true
  · let t2 : RIdx := ⟨(t₁.1.2.1, t.1.2.1, ⟨t.1.2.2.val - t₁.1.2.2.val, by omega⟩), h.2.2⟩
    rw [dif_pos h, Finset.sum_eq_single t2]
    · rw [if_pos ⟨rfl, h.1, rfl, by dsimp [t2]; omega⟩]
    · intro t₂ _ hne; rw [if_neg]; intro hc; apply hne; apply Subtype.ext
      exact Prod.ext hc.1 (Prod.ext hc.2.2.1 (Fin.ext (by dsimp [t2]; omega)))
    · intro hx; exact absurd (Finset.mem_univ t2) hx
  · rw [dif_neg h]; refine Finset.sum_eq_zero fun t₂ _ => ?_
    rw [if_neg]; intro hc; apply h
    have hle : t₁.1.2.2.val ≤ t.1.2.2.val := by omega
    have hsub : t.1.2.2.val - t₁.1.2.2.val = t₂.1.2.2.val := by omega
    refine ⟨hc.2.1, hle, ?_⟩
    have heq : (⟨t.1.2.2.val - t₁.1.2.2.val, by omega⟩ : Fin 5) = t₂.1.2.2 := Fin.ext hsub
    rw [← hc.1, ← hc.2.2.1, heq]; exact t₂.2

/-! ### Part 4: Weight grading on `R` and the radical -/

def wt (t : RIdx) : ℕ :=
  2 * t.1.2.2.val + (if t.1.1 = 0 ∨ t.1.1 = 1 then 1 else 0) -
    (if t.1.2.1 = 0 ∨ t.1.2.1 = 1 then 1 else 0)

lemma wt_le_eight (t : RIdx) : wt t ≤ 8 := by
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩
  have h := of_decide_eq_true hv
  fin_cases a <;> fin_cases b <;> dsimp [wt, sLen, sTop] at h ⊢ <;> interval_cases k <;> omega

lemma wt_eq_zero_iff (t : RIdx) : wt t = 0 ↔ t.1.1 = t.1.2.1 ∧ t.1.2.2.val = 0 := by
  revert t; decide

lemma wt_add {t₂ t₁ t : RIdx}
    (h1 : t₂.1.1 = t₁.1.2.1) (h2 : t₁.1.1 = t.1.1)
    (h3 : t₂.1.2.1 = t.1.2.1) (h4 : t₁.1.2.2.val + t₂.1.2.2.val = t.1.2.2.val) :
    wt t₂ + wt t₁ = wt t := by
  rcases t₂ with ⟨⟨a2, b2, ⟨k2, hk2⟩⟩, hv2⟩
  rcases t₁ with ⟨⟨a1, b1, ⟨k1, hk1⟩⟩, hv1⟩
  rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩
  dsimp at h1 h2 h3 h4; subst h1 h2 h3
  have p1 := of_decide_eq_true hv1
  have p2 := of_decide_eq_true hv2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b2 <;> dsimp [wt, sLen, sTop] at p1 p2 ⊢ <;> omega

/-- Submodule of elements of `R` whose nonzero coordinates all have weight `≥ m`. -/
def wtSub (m : ℕ) : Submodule R R where
  carrier := { f : R | ∀ t : RIdx, wt t < m → coordR f t = 0 }
  zero_mem' t _ := coordR_zero t
  add_mem' ha hb t ht := by rw [coordR_add, ha t ht, hb t ht, add_zero]
  smul_mem' r f hf t ht := by
    change coordR (r * f) t = 0
    rw [coordR_mul]
    refine Finset.sum_eq_zero fun t₂ _ => Finset.sum_eq_zero fun t₁ _ => ?_
    split_ifs with hc
    · have hw : wt t₂ + wt t₁ = wt t := wt_add hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      rw [hf t₁ (by omega), mul_zero]
    · rfl

lemma wtSub_mul_mem {m₁ m₂ : ℕ} {f g : R} (hf : f ∈ wtSub m₁) (hg : g ∈ wtSub m₂) :
    f * g ∈ wtSub (m₁ + m₂) := by
  intro t ht
  rw [coordR_mul]
  refine Finset.sum_eq_zero fun t₂ _ => Finset.sum_eq_zero fun t₁ _ => ?_
  split_ifs with hc
  · have hw : wt t₂ + wt t₁ = wt t := wt_add hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    by_cases h1 : wt t₁ < m₂
    · rw [hg t₁ h1, mul_zero]
    · rw [hf t₂ (by omega), zero_mul]
  · rfl

lemma wtSub_nine_eq_zero {f : R} (hf : f ∈ wtSub 9) : f = 0 :=
  ext_coordR fun t => by rw [hf t (by have := wt_le_eight t; omega), coordR_zero]

lemma mem_wtSub_one_iff (f : R) :
    f ∈ wtSub 1 ↔ ∀ i : Fin 4, coordR f (bi i i 0 (by fin_cases i <;> decide)) = 0 := by
  constructor
  · intro hf i; apply hf; dsimp [wt, bi]; omega
  · intro hf t ht
    have h0 : wt t = 0 := by omega
    rcases (wt_eq_zero_iff t).mp h0 with ⟨hab, hk⟩
    have : t = bi t.1.1 t.1.1 0 (by generalize t.1.1 = i; fin_cases i <;> decide) :=
      Subtype.ext (Prod.ext rfl (Prod.ext hab.symm (Fin.ext hk)))
    rw [this]; exact hf t.1.1

/-! ### Part 5: Idempotents and `HasCartanDet K R 1` -/

def eIdem (i : Fin 4) : R := basisEnd (bi i i 0 (by fin_cases i <;> decide))

lemma eIdem_isIdem (i : Fin 4) : IsIdempotentElem (eIdem i) := by
  change eIdem i * eIdem i = eIdem i
  rw [eIdem, basisEnd_mul_eq]
  have hlt : 0 + 0 < sLen i := by fin_cases i <;> decide
  rw [dif_pos ⟨rfl, hlt⟩]; rfl

lemma sum_eIdem_eq_one : (∑ i : Fin 4, eIdem i) = 1 := by
  refine LinearMap.ext fun m => funext fun p => ?_
  have : (∑ i : Fin 4, eIdem i) m p = ∑ i : Fin 4, (eIdem i m) p := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
  rw [this, Fin.sum_univ_four]
  fin_cases p <;> simp [eIdem, basisEnd, mkEndA, basisFun, bi, sBase, sLen]

lemma coordR_eIdem (i : Fin 4) (t : RIdx) :
    coordR (eIdem i) t = if t.1.1 = i ∧ t.1.2.1 = i ∧ t.1.2.2.val = 0 then 1 else 0 := by
  rw [eIdem, coordR_basisEnd]
  by_cases h : t.1.1 = i ∧ t.1.2.1 = i ∧ t.1.2.2.val = 0
  · rw [if_pos h, if_pos (Subtype.ext (Prod.ext h.1.symm (Prod.ext h.2.1.symm (Fin.ext h.2.2.symm))))]
  · rw [if_neg h, if_neg]; intro hc; apply h; have := congrArg Subtype.val hc
    exact ⟨(congrArg Prod.fst this).symm, (congrArg (fun x => x.2.1) this).symm, (congrArg (fun x => x.2.2.val) this).symm⟩

lemma coordR_eIdem_mul (i : Fin 4) (f : R) (t : RIdx) :
    coordR (eIdem i * f) t = if t.1.2.1 = i then coordR f t else 0 := by
  rw [coordR_mul, Finset.sum_eq_single (bi i i 0 (by fin_cases i <;> decide))]
  · rw [Finset.sum_eq_single t]
    · by_cases h : t.1.2.1 = i
      · rw [if_pos ⟨h.symm, rfl, h.symm, Nat.add_zero _⟩, coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩, one_mul, if_pos h]
      · rw [if_neg (fun hc => h hc.2.2.1.symm), if_neg h]
    · intro t₁ _ hne; rw [if_neg]; intro hc; apply hne; apply Subtype.ext
      exact Prod.ext hc.2.1 (Prod.ext (hc.1.symm.trans hc.2.2.1) (Fin.ext (by dsimp [bi] at hc; omega)))
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro t₂ _ hne; refine Finset.sum_eq_zero fun t₁ _ => ?_
    split_ifs
    · have : coordR (eIdem i) t₂ = 0 := by
        rw [coordR_eIdem, if_neg]; intro hc; apply hne; apply Subtype.ext
        exact Prod.ext hc.1 (Prod.ext hc.2.1 (Fin.ext hc.2.2))
      rw [this, zero_mul]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coordR_mul_eIdem (f : R) (i : Fin 4) (t : RIdx) :
    coordR (f * eIdem i) t = if t.1.1 = i then coordR f t else 0 := by
  rw [eIdem, coordR_mul_basisEnd]
  have hk_lt : t.1.2.2.val - 0 < 5 := by have := t.1.2.2.isLt; omega
  by_cases h : t.1.1 = i
  · have hv : isValidR i t.1.2.1 ⟨t.1.2.2.val - 0, hk_lt⟩ = true := by
      have : (⟨t.1.2.2.val - 0, hk_lt⟩ : Fin 5) = t.1.2.2 := Fin.ext (Nat.sub_zero _)
      rw [this, ← h]; exact t.2
    rw [dif_pos ⟨h.symm, Nat.zero_le _, hv⟩, if_pos h]; congr 1
    exact Subtype.ext (Prod.ext h.symm (Prod.ext rfl (Fin.ext (Nat.sub_zero _))))
  · rw [dif_neg (fun hc => h hc.1.symm), if_neg h]

lemma mem_leftProjIdeal_iff {f : R} (hf : IsIdempotentElem f) (x : R) :
    x ∈ leftProjIdeal R f ↔ x * f = x := by
  simp only [leftProjIdeal, LinearMap.mem_range, LinearMap.mulRight_apply]
  exact ⟨fun ⟨r, hr⟩ => by rw [← hr, mul_assoc]; exact congrArg (r * ·) hf, fun h => ⟨x, h⟩⟩

/-- The corner ring `f R f` for an idempotent `f : R`. -/
def CornerRing (f : R) : Type u := { x : R // f * x * f = x }

noncomputable def cornerRingInst {f : R} (hf : IsIdempotentElem f) : Ring (CornerRing f) where
  zero := ⟨0, by simp⟩
  one := ⟨f, by change f * f * f = f; rw [show f * f = f from hf, show f * f = f from hf]⟩
  add a b := ⟨a.1 + b.1, by rw [mul_add, add_mul, a.2, b.2]⟩
  neg a := ⟨-a.1, by
    refine LinearMap.ext fun m => funext fun p => ?_
    have h := congrFun (congrArg (fun g : R => g m) a.2) p
    change f (-(a.1 (f m))) p = -(a.1 m p)
    rw [map_neg, Pi.neg_apply]; exact congrArg Neg.neg h⟩
  sub a b := ⟨a.1 - b.1, by rw [mul_sub, sub_mul, a.2, b.2]⟩
  mul a b := ⟨a.1 * b.1, by
    calc f * (a.1 * b.1) * f = (f * a.1) * (b.1 * f) := by simp [mul_assoc]
      _ = (f * (f * a.1 * f)) * ((f * b.1 * f) * f) := by rw [a.2, b.2]
      _ = (f * a.1 * f) * (f * b.1 * f) := by
          have : f * f = f := hf
          calc _ = ((f * f) * a.1 * f) * (f * b.1 * (f * f)) := by simp [mul_assoc]
            _ = _ := by rw [this]
      _ = a.1 * b.1 := by rw [a.2, b.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul n a := ⟨n • a.1, by rw [mul_smul_comm, smul_mul_assoc, a.2]⟩
  zsmul z a := ⟨z • a.1, by rw [mul_smul_comm, smul_mul_assoc, a.2]⟩
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (by
    calc f * a.1 = f * (f * a.1 * f) := by rw [a.2]
      _ = (f * f) * a.1 * f := by simp [mul_assoc]
      _ = f * a.1 * f := by rw [show f * f = f from hf]
      _ = a.1 := a.2)
  mul_one a := Subtype.ext (by
    calc a.1 * f = (f * a.1 * f) * f := by rw [a.2]
      _ = f * a.1 * (f * f) := by simp [mul_assoc]
      _ = f * a.1 * f := by rw [show f * f = f from hf]
      _ = a.1 := a.2)

/-- `End_R(R f) ≃+* (f R f)ᵐᵒᵖ` for any idempotent `f : R`. -/
noncomputable def endLeftProjEquiv {f : R} (hf : IsIdempotentElem f) :
    let _ := cornerRingInst hf
    Module.End R (leftProjIdeal R f) ≃+* (CornerRing f)ᵐᵒᵖ :=
  letI := cornerRingInst hf
  { toFun := fun φ => MulOpposite.op ⟨f * (φ ⟨f, (mem_leftProjIdeal_iff hf f).mpr hf⟩).1, by
      have hmem := (mem_leftProjIdeal_iff hf _).mp (φ ⟨f, (mem_leftProjIdeal_iff hf f).mpr hf⟩).2
      calc f * (f * (φ ⟨f, _⟩).1) * f = (f * f) * (φ ⟨f, _⟩).1 * f := by simp [mul_assoc]
        _ = f * ((φ ⟨f, _⟩).1 * f) := by rw [show f * f = f from hf, mul_assoc]
        _ = f * (φ ⟨f, _⟩).1 := by rw [hmem]⟩
    invFun := fun y =>
      { toFun := fun x => ⟨x.1 * y.unop.1, (mem_leftProjIdeal_iff hf _).mpr (by
          have hy := y.unop.2
          calc (x.1 * y.unop.1) * f = x.1 * (y.unop.1 * f) := mul_assoc _ _ _
            _ = x.1 * ((f * y.unop.1 * f) * f) := by rw [hy]
            _ = x.1 * (f * y.unop.1 * (f * f)) := by simp [mul_assoc]
            _ = x.1 * (f * y.unop.1 * f) := by rw [show f * f = f from hf]
            _ = x.1 * y.unop.1 := by rw [hy])⟩
        map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 y.unop.1)
        map_smul' := fun r a => Subtype.ext (mul_assoc r a.1 y.unop.1) }
    left_inv := fun φ => by
      apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
      have hxf : x * f = x := (mem_leftProjIdeal_iff hf x).mp hx
      have h1 : (⟨x, hx⟩ : leftProjIdeal R f) = x • ⟨f, (mem_leftProjIdeal_iff hf f).mpr hf⟩ :=
        Subtype.ext hxf.symm
      change x * (f * (φ ⟨f, _⟩).1) = (φ ⟨x, hx⟩).1
      rw [← mul_assoc, hxf]
      conv_rhs => rw [h1, map_smul]
      rfl
    right_inv := fun y => by
      apply MulOpposite.unop_injective; apply Subtype.ext
      change f * (f * y.unop.1) = y.unop.1
      have hy := y.unop.2
      calc f * (f * y.unop.1) = (f * f) * y.unop.1 := (mul_assoc _ _ _).symm
        _ = f * y.unop.1 := by rw [show f * f = f from hf]
        _ = f * (f * y.unop.1 * f) := by rw [hy]
        _ = (f * f) * y.unop.1 * f := by simp [mul_assoc]
        _ = f * y.unop.1 * f := by rw [show f * f = f from hf]
        _ = y.unop.1 := hy
    map_mul' := fun φ ψ => by
      apply MulOpposite.unop_injective; apply Subtype.ext
      let ff : leftProjIdeal R f := ⟨f, (mem_leftProjIdeal_iff hf f).mpr hf⟩
      change f * (φ (ψ ff)).1 = (f * (ψ ff).1) * (f * (φ ff).1)
      have hψf : (ψ ff).1 * f = (ψ ff).1 := (mem_leftProjIdeal_iff hf (ψ ff).1).mp (ψ ff).2
      have hψeq : ψ ff = (ψ ff).1 • ff := Subtype.ext hψf.symm
      have hφψ : (φ (ψ ff)).1 = (ψ ff).1 * (φ ff).1 := by
        calc (φ (ψ ff)).1 = (φ ((ψ ff).1 • ff)).1 := congrArg (fun z => (φ z).1) hψeq
          _ = ((ψ ff).1 • φ ff).1 := congrArg Subtype.val (φ.map_smul _ _)
          _ = (ψ ff).1 * (φ ff).1 := rfl
      rw [hφψ]
      calc f * ((ψ ff).1 * (φ ff).1) = f * (((ψ ff).1 * f) * (φ ff).1) := by rw [hψf]
        _ = (f * (ψ ff).1) * (f * (φ ff).1) := by simp [mul_assoc]
    map_add' := fun φ ψ => by
      apply MulOpposite.unop_injective; apply Subtype.ext
      change f * ((φ ⟨f, _⟩).1 + (ψ ⟨f, _⟩).1) = f * (φ ⟨f, _⟩).1 + f * (ψ ⟨f, _⟩).1
      exact mul_add _ _ _ }

section CartanAbs

variable {K₀ R₀ : Type u} [Field K₀] [Ring R₀] [Algebra K₀ R₀]

def homSpaceAbs (e₁ e₂ : R₀) : Submodule K₀ R₀ where
  carrier := { x : R₀ | e₁ * x * e₂ = x }
  zero_mem' := by simp
  add_mem' ha hb := by change e₁ * (_ + _) * e₂ = _; rw [mul_add, add_mul, ha, hb]
  smul_mem' c x hx := by
    change e₁ * (c • x) * e₂ = c • x
    rw [mul_smul_comm, smul_mul_assoc, hx]

def hom_leftProj_equiv_abs {e₁ e₂ : R₀} (h1 : IsIdempotentElem e₁) (h2 : IsIdempotentElem e₂) :
    (leftProjIdeal R₀ e₁ →ₗ[R₀] leftProjIdeal R₀ e₂) ≃ₗ[K₀] homSpaceAbs (K₀ := K₀) e₁ e₂ :=
  have hmem1 : e₁ ∈ leftProjIdeal R₀ e₁ := ⟨e₁, h1⟩
  let f1 : leftProjIdeal R₀ e₁ := ⟨e₁, hmem1⟩
  have mem_iff : ∀ {e : R₀} (_ : IsIdempotentElem e) (x : R₀), x ∈ leftProjIdeal R₀ e ↔ x * e = x := by
    intro e he x
    simp only [leftProjIdeal, LinearMap.mem_range, LinearMap.mulRight_apply]
    exact ⟨fun ⟨r, hr⟩ => by rw [← hr, mul_assoc]; exact congrArg (r * ·) he, fun h => ⟨x, h⟩⟩
  { toFun := fun φ => ⟨e₁ * (φ f1).1, by
      have hmem := (mem_iff h2 _).mp (φ f1).2
      calc e₁ * (e₁ * (φ f1).1) * e₂
          = (e₁ * e₁) * (φ f1).1 * e₂ := by simp [mul_assoc]
        _ = e₁ * ((φ f1).1 * e₂) := by rw [show e₁ * e₁ = e₁ from h1, mul_assoc]
        _ = e₁ * (φ f1).1 := by rw [hmem]⟩
    invFun := fun x =>
      { toFun := fun r => ⟨r.1 * x.1, (mem_iff h2 _).mpr (by
          calc (r.1 * x.1) * e₂ = r.1 * ((e₁ * x.1 * e₂) * e₂) := by rw [x.2, mul_assoc]
            _ = r.1 * (e₁ * x.1 * (e₂ * e₂)) := by simp [mul_assoc]
            _ = r.1 * (e₁ * x.1 * e₂) := by rw [show e₂ * e₂ = e₂ from h2]
            _ = r.1 * x.1 := by rw [x.2])⟩
        map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 x.1)
        map_smul' := fun r a => Subtype.ext (mul_assoc r a.1 x.1) }
    left_inv := fun φ => by
      apply LinearMap.ext; rintro ⟨r, hr⟩; apply Subtype.ext
      have hrf : r * e₁ = r := (mem_iff h1 r).mp hr
      have hr1 : (⟨r, hr⟩ : leftProjIdeal R₀ e₁) = r • f1 := Subtype.ext hrf.symm
      change r * (e₁ * (φ f1).1) = (φ ⟨r, hr⟩).1
      rw [← mul_assoc, hrf]
      calc r * (φ f1).1 = (r • φ f1).1 := rfl
        _ = (φ (r • f1)).1 := congrArg Subtype.val (φ.map_smul r f1).symm
        _ = (φ ⟨r, hr⟩).1 := congrArg (fun z => (φ z).1) hr1.symm
    right_inv := fun x => Subtype.ext (by
      change e₁ * (e₁ * x.1) = x.1
      calc e₁ * (e₁ * x.1) = (e₁ * e₁) * x.1 := (mul_assoc _ _ _).symm
        _ = e₁ * (e₁ * x.1 * e₂) := by rw [show e₁ * e₁ = e₁ from h1, x.2]
        _ = (e₁ * e₁) * x.1 * e₂ := by simp [mul_assoc]
        _ = e₁ * x.1 * e₂ := by rw [show e₁ * e₁ = e₁ from h1]
        _ = x.1 := x.2)
    map_add' := fun φ ψ => Subtype.ext (mul_add e₁ (φ f1).1 (ψ f1).1)
    map_smul' := fun c φ => Subtype.ext (mul_smul_comm c e₁ (φ f1).1) }

lemma finrank_hom_top_abs {e : R₀} (he : IsIdempotentElem e)
    (M₀ : Submodule R₀ (leftProjIdeal R₀ e))
    (hrep : ∀ x : leftProjIdeal R₀ e, ∃ c : K₀, x - c • ⟨e, ⟨e, he⟩⟩ ∈ M₀)
    (hnot : (⟨e, ⟨e, he⟩⟩ : leftProjIdeal R₀ e) ∉ M₀) :
    Module.finrank K₀ (leftProjIdeal R₀ e →ₗ[R₀] (leftProjIdeal R₀ e ⧸ M₀)) = 1 := by
  have mem_iff : ∀ x : R₀, x ∈ leftProjIdeal R₀ e ↔ x * e = x := by
    intro x
    simp only [leftProjIdeal, LinearMap.mem_range, LinearMap.mulRight_apply]
    exact ⟨fun ⟨r, hr⟩ => by rw [← hr, mul_assoc]; exact congrArg (r * ·) he, fun h => ⟨x, h⟩⟩
  let ei : leftProjIdeal R₀ e := ⟨e, ⟨e, he⟩⟩
  let q0 : leftProjIdeal R₀ e ⧸ M₀ := Submodule.Quotient.mk ei
  have hq_rep : ∀ q : leftProjIdeal R₀ e ⧸ M₀, ∃ c : K₀, q = c • q0 := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨c, hc⟩ := hrep x
      refine ⟨c, ?_⟩
      change Submodule.Quotient.mk x = Submodule.Quotient.mk (c • ei)
      exact (Submodule.Quotient.eq M₀).mpr hc
  have hq_ne : q0 ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero M₀).mp h)
  let ev : (leftProjIdeal R₀ e →ₗ[R₀] (leftProjIdeal R₀ e ⧸ M₀)) →ₗ[K₀] K₀ :=
    { toFun := fun φ => Classical.choose (hq_rep (φ ei))
      map_add' := fun φ ψ => by
        have h1 := Classical.choose_spec (hq_rep (φ ei))
        have h2 := Classical.choose_spec (hq_rep (ψ ei))
        have h3 := Classical.choose_spec (hq_rep ((φ + ψ) ei))
        exact smul_left_injective K₀ hq_ne (by dsimp only; rw [← h3, add_smul, ← h1, ← h2]; rfl)
      map_smul' := fun c φ => by
        have h1 := Classical.choose_spec (hq_rep (φ ei))
        have h2 := Classical.choose_spec (hq_rep ((c • φ) ei))
        exact smul_left_injective K₀ hq_ne (by
          dsimp only [RingHom.id_apply, smul_eq_mul]; rw [← h2, mul_smul, ← h1]; rfl) }
  let mkHom : K₀ →ₗ[K₀] (leftProjIdeal R₀ e →ₗ[R₀] (leftProjIdeal R₀ e ⧸ M₀)) :=
    { toFun := fun c =>
        { toFun := fun x => Submodule.Quotient.mk ((c • x.1) • ei)
          map_add' := fun a b => by
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [smul_add, add_mul]
          map_smul' := fun r a => by
            change Submodule.Quotient.mk ((c • (r * a.1)) • ei) = r • Submodule.Quotient.mk ((c • a.1) • ei)
            rw [← Submodule.Quotient.mk_smul, smul_smul]; congr 1; apply Subtype.ext
            simp }
      map_add' := fun c1 c2 => by
        apply LinearMap.ext; intro x
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [add_smul, add_mul]
      map_smul' := fun d c => by
        apply LinearMap.ext; intro x
        dsimp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp [mul_smul, smul_mul_assoc] }
  let eqv : (leftProjIdeal R₀ e →ₗ[R₀] (leftProjIdeal R₀ e ⧸ M₀)) ≃ₗ[K₀] K₀ :=
    { toLinearMap := ev
      invFun := mkHom
      left_inv := fun φ => by
        apply LinearMap.ext; intro x
        have hx : x = x.1 • ei := Subtype.ext ((mem_iff x.1).mp x.2).symm
        have hspec := Classical.choose_spec (hq_rep (φ ei))
        change Submodule.Quotient.mk ((ev φ • x.1) • ei) = φ x
        conv_rhs => rw [hx, map_smul, hspec]
        change Submodule.Quotient.mk ((ev φ • x.1) • ei) = x.1 • (ev φ • q0)
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        change (ev φ • x.1) * e = x.1 * (ev φ • e)
        rw [smul_mul_assoc, mul_smul_comm]
      right_inv := fun c => by
        have hspec := Classical.choose_spec (hq_rep (mkHom c ei))
        have hmk : mkHom c ei = c • q0 := by
          change Submodule.Quotient.mk ((c • e) • ei) = Submodule.Quotient.mk (c • ei)
          congr 1; apply Subtype.ext
          change (c • e) * e = c • e
          rw [smul_mul_assoc, show e * e = e from he]
        exact smul_left_injective K₀ hq_ne (hspec.symm.trans hmk) }
  rw [eqv.finrank_eq, Module.finrank_self]

lemma hasCartanDet_of_data {r : ℕ} (e : Fin r → R₀)
    (M₀ : ∀ i : Fin r, Submodule R₀ (leftProjIdeal R₀ (e i)))
    (d : ℤ) (c : Fin r → Fin r → ℕ)
    (hidem : ∀ i, IsIdempotentElem (e i))
    (hloc : ∀ i, IsLocalRing (Module.End R₀ (leftProjIdeal R₀ (e i))))
    (hcoat : ∀ i, IsCoatom (M₀ i))
    (hirred : ∀ i j, Nonempty (leftProjIdeal R₀ (e i) ≃ₗ[R₀] leftProjIdeal R₀ (e j)) → i = j)
    (hcomp : ∀ f : R₀, IsIdempotentElem f → IsLocalRing (Module.End R₀ (leftProjIdeal R₀ f)) →
      ∃ i, Nonempty (leftProjIdeal R₀ f ≃ₗ[R₀] leftProjIdeal R₀ (e i)))
    (hdim_hom : ∀ i j, Module.finrank K₀ (homSpaceAbs (K₀ := K₀) (e i) (e j)) = c i j)
    (hrep : ∀ i (x : leftProjIdeal R₀ (e i)), ∃ a : K₀, x - a • ⟨e i, ⟨e i, hidem i⟩⟩ ∈ M₀ i)
    (hnot : ∀ i, (⟨e i, ⟨e i, hidem i⟩⟩ : leftProjIdeal R₀ (e i)) ∉ M₀ i)
    (hdet : (Matrix.of (fun i j : Fin r => (c i j : ℤ))).det = d) :
    HasCartanDet K₀ R₀ d := by
  refine ⟨r, e, M₀, hidem, hloc, hcoat, hirred, hcomp, ?_⟩
  have hmat : Matrix.of (fun i j : Fin r =>
      ((Module.finrank K₀ (leftProjIdeal R₀ (e i) →ₗ[R₀] leftProjIdeal R₀ (e j)) /
        Module.finrank K₀ (leftProjIdeal R₀ (e i) →ₗ[R₀] (leftProjIdeal R₀ (e i) ⧸ M₀ i)) : ℕ) : ℤ)) =
      Matrix.of (fun i j : Fin r => (c i j : ℤ)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [(hom_leftProj_equiv_abs (K₀ := K₀) (hidem i) (hidem j)).finrank_eq, hdim_hom i j,
      finrank_hom_top_abs (K₀ := K₀) (hidem i) (M₀ i) (hrep i) (hnot i), Nat.div_one]
  rw [hmat, hdet]

end CartanAbs

noncomputable def homSpace (i j : Fin 4) : Submodule K R := homSpaceAbs (K₀ := K) (eIdem i) (eIdem j)

lemma corner_eIdem_isUnit_of_diag_one (i : Fin 4) (x : CornerRing (eIdem i))
    (hd : coordR x.1 (bi i i 0 (by fin_cases i <;> decide)) = 1) :
    let _ := cornerRingInst (eIdem_isIdem i)
    IsUnit x := by
  letI := cornerRingInst (eIdem_isIdem i)
  let n : R := x.1 - eIdem i
  have hn_mem : n ∈ wtSub 1 := by
    rw [mem_wtSub_one_iff]
    intro j
    have hxj : coordR x.1 (bi j j 0 (by fin_cases j <;> decide)) = if j = i then 1 else 0 := by
      have hx := x.2
      rw [← hx, coordR_mul_eIdem, coordR_eIdem_mul]
      by_cases hj : j = i
      · subst hj; simpa [bi] using hd
      · simp [bi, hj]
    change coordR (x.1 - eIdem i) _ = 0
    rw [sub_eq_add_neg, coordR_add, hxj, show coordR (-eIdem i) _ = -coordR (eIdem i) _ from rfl,
      coordR_eIdem]
    by_cases hj : j = i <;> simp [bi, hj]
  -- Actually `n` lies in `wtSub 2` (and `n^3 = 0`), because for `i = j`, `wt` is `2 * k`!
  have hn_e : eIdem i * n * eIdem i = n := by
    change eIdem i * (x.1 - eIdem i) * eIdem i = x.1 - eIdem i
    rw [mul_sub, sub_mul, x.2, show eIdem i * eIdem i = eIdem i from eIdem_isIdem i,
      show eIdem i * eIdem i = eIdem i from eIdem_isIdem i]
  have hn3 : n * n * n = 0 := by
    apply ext_coordR; intro t
    have hn_wt4 : n ∈ wtSub 4 := by
      intro t' ht'
      by_cases h1 : t'.1.1 = i ∧ t'.1.2.1 = i
      · have hk : t'.1.2.2.val < 2 := by
          have : wt t' = 2 * t'.1.2.2.val := by simp [wt, h1.1, h1.2]
          omega
        have hk0 : t'.1.2.2.val = 0 := by
          have hp := (of_decide_eq_true t'.2).1
          rw [h1.1, h1.2] at hp; omega
        have heq : t' = bi i i 0 (by fin_cases i <;> decide) :=
          Subtype.ext (Prod.ext h1.1 (Prod.ext h1.2 (Fin.ext hk0)))
        rw [heq]; exact (mem_wtSub_one_iff n).mp hn_mem i
      · rw [← hn_e, coordR_mul_eIdem, coordR_eIdem_mul]
        by_cases ha : t'.1.1 = i
        · rw [if_pos ha, if_neg (fun hb => h1 ⟨ha, hb⟩)]
        · rw [if_neg ha]
    have := wtSub_mul_mem (wtSub_mul_mem hn_wt4 hn_wt4) hn_wt4
    exact this t (by have := wt_le_eight t; omega)
  have hn_sq_mem : eIdem i * (eIdem i + n + n * n) * eIdem i = eIdem i + n + n * n := by
    have hei := eIdem_isIdem i
    have h1 : eIdem i * eIdem i = eIdem i := hei
    have hnn : eIdem i * (n * n) * eIdem i = n * n := by
      calc eIdem i * (n * n) * eIdem i = (eIdem i * n) * (n * eIdem i) := by simp [mul_assoc]
        _ = (eIdem i * (eIdem i * n * eIdem i)) * ((eIdem i * n * eIdem i) * eIdem i) := by rw [hn_e]
        _ = ((eIdem i * eIdem i) * n * eIdem i) * (eIdem i * n * (eIdem i * eIdem i)) := by simp [mul_assoc]
        _ = n * n := by rw [h1, hn_e]
    rw [mul_add, add_mul, mul_add, add_mul, h1, h1, hn_e, hnn]
  have hxe : x.1 = eIdem i + n := by simp [n]
  have he_n : eIdem i * n = n := by
    calc eIdem i * n = eIdem i * (eIdem i * n * eIdem i) := by rw [hn_e]
      _ = (eIdem i * eIdem i) * n * eIdem i := by simp [mul_assoc]
      _ = n := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i, hn_e]
  have hn_e' : n * eIdem i = n := by
    calc n * eIdem i = (eIdem i * n * eIdem i) * eIdem i := by rw [hn_e]
      _ = eIdem i * n * (eIdem i * eIdem i) := by simp [mul_assoc]
      _ = n := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i, hn_e]
  have h2 : ∀ r : R, r + r = 0 := fun r => by
    apply ext_coordR; intro t; rw [coordR_add, K_add_self, coordR_zero]
  have hprod : x.1 * (eIdem i + n + n * n) = eIdem i := by
    rw [hxe]
    have hei : eIdem i * eIdem i = eIdem i := eIdem_isIdem i
    calc (eIdem i + n) * (eIdem i + n + n * n)
        = eIdem i * eIdem i + eIdem i * n + eIdem i * (n * n) + (n * eIdem i + n * n + n * (n * n)) := by
          simp only [mul_add, add_mul]; abel
      _ = eIdem i + (n + n) + (n * n + n * n) + 0 := by
          rw [hei, he_n, ← mul_assoc (eIdem i) n n, he_n, hn_e', ← mul_assoc n n n, hn3]; abel
      _ = eIdem i := by rw [h2 n, h2 (n * n)]; simp
  have hprod' : (eIdem i + n + n * n) * x.1 = eIdem i := by
    rw [hxe]
    have hei : eIdem i * eIdem i = eIdem i := eIdem_isIdem i
    calc (eIdem i + n + n * n) * (eIdem i + n)
        = eIdem i * eIdem i + eIdem i * n + (n * eIdem i + n * n + (n * n * eIdem i + n * n * n)) := by
          simp only [mul_add, add_mul]; abel
      _ = eIdem i + (n + n) + (n * n + n * n) + 0 := by
          rw [hei, he_n, hn_e', mul_assoc n n (eIdem i), hn_e', hn3]; abel
      _ = eIdem i := by rw [h2 n, h2 (n * n)]; simp
  exact isUnit_iff_exists.mpr ⟨⟨eIdem i + n + n * n, hn_sq_mem⟩,
    Subtype.ext hprod, Subtype.ext hprod'⟩

lemma corner_eIdem_isLocalRing (i : Fin 4) :
    let _ := cornerRingInst (eIdem_isIdem i)
    IsLocalRing (CornerRing (eIdem i)) := by
  letI := cornerRingInst (eIdem_isIdem i)
  haveI : Nontrivial (CornerRing (eIdem i)) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun x : CornerRing (eIdem i) => coordR x.1 (bi i i 0 (by fin_cases i <;> decide))) h
    change (0 : K) = coordR (eIdem i) (bi i i 0 _) at this
    rw [coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩] at this
    exact zero_ne_one this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases K_eq_zero_or_one (coordR x.1 (bi i i 0 (by fin_cases i <;> decide))) with h0 | h1
  · right
    apply corner_eIdem_isUnit_of_diag_one i (1 - x)
    change coordR (eIdem i - x.1) _ = 1
    rw [sub_eq_add_neg, coordR_add, coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩,
      show coordR (-x.1) _ = -coordR x.1 _ from rfl, h0, neg_zero, add_zero]
  · left; exact corner_eIdem_isUnit_of_diag_one i x h1

lemma isLocalRing_of_ringEquiv {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [IsLocalRing R₁]
    (e : R₁ ≃+* R₂) : IsLocalRing R₂ :=
  haveI : Nontrivial R₂ := ⟨⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩⟩
  { isUnit_or_isUnit_of_add_one := fun {a b} h => by
      have h' : e.symm a + e.symm b = 1 := by rw [← map_add, h, map_one]
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one h' with ha | hb
      · left; simpa using ha.map e
      · right; simpa using hb.map e }

lemma end_eIdem_isLocalRing (i : Fin 4) :
    IsLocalRing (Module.End R (leftProjIdeal R (eIdem i))) := by
  letI := cornerRingInst (eIdem_isIdem i)
  haveI := corner_eIdem_isLocalRing i
  haveI : IsLocalRing (CornerRing (eIdem i))ᵐᵒᵖ :=
    haveI : Nontrivial (CornerRing (eIdem i))ᵐᵒᵖ := ⟨⟨0, 1, fun h => zero_ne_one (MulOpposite.op_injective h)⟩⟩
    have hop : ∀ x : CornerRing (eIdem i), IsUnit x → IsUnit (MulOpposite.op x) := by
      rintro x ⟨u, rfl⟩
      exact isUnit_iff_exists.mpr ⟨MulOpposite.op (↑u⁻¹),
        by rw [← MulOpposite.op_mul, u.inv_mul, MulOpposite.op_one],
        by rw [← MulOpposite.op_mul, u.mul_inv, MulOpposite.op_one]⟩
    { isUnit_or_isUnit_of_add_one := fun {a b} h => by
        have h' : a.unop + b.unop = 1 := by
          have := congrArg MulOpposite.unop h; simpa using this
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one h' with ha | hb
        · left; simpa using hop a.unop ha
        · right; simpa using hop b.unop hb }
  exact isLocalRing_of_ringEquiv
    (R₁ := (CornerRing (eIdem i))ᵐᵒᵖ)
    (R₂ := Module.End R (leftProjIdeal R (eIdem i)))
    (endLeftProjEquiv (eIdem_isIdem i)).symm

lemma coordR_mul_diag (r x : R) (i : Fin 4) :
    coordR (r * x) (bi i i 0 (by fin_cases i <;> decide)) =
      coordR r (bi i i 0 (by fin_cases i <;> decide)) *
      coordR x (bi i i 0 (by fin_cases i <;> decide)) := by
  rw [coordR_mul, Finset.sum_eq_single (bi i i 0 (by fin_cases i <;> decide))]
  · rw [Finset.sum_eq_single (bi i i 0 (by fin_cases i <;> decide))]
    · simp [bi]
    · intro t₁ _ hne; rw [if_neg]; intro hc; apply hne; apply Subtype.ext
      have h0 : t₁.1.2.2.val = 0 := by dsimp [bi] at hc; omega
      exact Prod.ext hc.2.1 (Prod.ext hc.1.symm (Fin.ext h0))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t₂ _ hne; refine Finset.sum_eq_zero fun t₁ _ => ?_
    rw [if_neg]; intro hc; apply hne; apply Subtype.ext
    have h1 : t₁.1.2.2.val = 0 := by dsimp [bi] at hc; omega
    have h2 : t₂.1.2.2.val = 0 := by dsimp [bi] at hc; omega
    have hv1 := (of_decide_eq_true t₁.2).2.2
    have hv2 := (of_decide_eq_true t₂.2).2.2
    have hp1 := (of_decide_eq_true t₁.2).1
    have hp2 := (of_decide_eq_true t₂.2).1
    have heq_i : t₁.1.2.1 = i := by
      rw [h1, Nat.sub_zero] at hv1; rw [h2, Nat.sub_zero] at hv2
      rw [h1, Nat.add_zero] at hp1; rw [h2, Nat.add_zero] at hp2
      rw [hc.2.1] at hv1 hp1; rw [hc.2.2.1] at hv2 hp2; rw [hc.1] at hv2 hp2
      dsimp [bi] at hv1 hv2 hp1 hp2
      generalize t₁.1.2.1 = u at hv1 hv2 hp1 hp2
      fin_cases i <;> fin_cases u <;> simp [sLen, sTop] at hv1 hv2 hp1 hp2 ⊢
    exact Prod.ext (hc.1.trans heq_i) (Prod.ext hc.2.2.1 (Fin.ext h2))
  · intro h; exact absurd (Finset.mem_univ _) h

def maxSub (i : Fin 4) : Submodule R (leftProjIdeal R (eIdem i)) where
  carrier := { x | coordR x.1 (bi i i 0 (by fin_cases i <;> decide)) = 0 }
  zero_mem' := coordR_zero _
  add_mem' ha hb := by change coordR (_ + _) _ = 0; rw [coordR_add, ha, hb, add_zero]
  smul_mem' r x hx := by
    change coordR (r * x.1) _ = 0; rw [coordR_mul_diag, hx, mul_zero]

lemma maxSub_isCoatom (i : Fin 4) : IsCoatom (maxSub i) := by
  refine ⟨?_, fun N hN => ?_⟩
  · intro htop
    have hm : (⟨eIdem i, (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mpr (eIdem_isIdem i)⟩ :
        leftProjIdeal R (eIdem i)) ∈ maxSub i := by rw [htop]; trivial
    change coordR (eIdem i) _ = 0 at hm
    rw [coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩] at hm
    exact one_ne_zero hm
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, hxN, hxM⟩ := SetLike.exists_of_lt hN
    have hdiag : coordR x.1 (bi i i 0 (by fin_cases i <;> decide)) = 1 :=
      (K_eq_zero_or_one _).resolve_left hxM
    letI := cornerRingInst (eIdem_isIdem i)
    let xc : CornerRing (eIdem i) := ⟨eIdem i * x.1, by
      have hxf : x.1 * eIdem i = x.1 := (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mp x.2
      calc eIdem i * (eIdem i * x.1) * eIdem i
          = (eIdem i * eIdem i) * (x.1 * eIdem i) := by simp [mul_assoc]
        _ = eIdem i * x.1 := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i, hxf]⟩
    have hxc_diag : coordR xc.1 (bi i i 0 (by fin_cases i <;> decide)) = 1 := by
      change coordR (eIdem i * x.1) _ = 1
      rw [coordR_eIdem_mul, if_pos (by dsimp [bi] : (bi i i 0 _).1.2.1 = i), hdiag]
    obtain ⟨u, _, hu⟩ := isUnit_iff_exists.mp (corner_eIdem_isUnit_of_diag_one i xc hxc_diag)
    have hmul_eq : (y.1 * (u.1 * eIdem i)) • x = y := by
      apply Subtype.ext
      change (y.1 * (u.1 * eIdem i)) * x.1 = y.1
      have hux : u.1 * (eIdem i * x.1) = eIdem i := congrArg Subtype.val hu
      calc (y.1 * (u.1 * eIdem i)) * x.1 = y.1 * (u.1 * (eIdem i * x.1)) := by simp [mul_assoc]
        _ = y.1 * eIdem i := by rw [hux]
        _ = y.1 := (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mp y.2
    rw [← hmul_eq]; exact N.smul_mem _ hxN

lemma finrank_homSpace (i j : Fin 4) :
    Module.finrank K (homSpace i j) =
      Fintype.card { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i } := by
  let eqv2 : homSpace i j ≃ₗ[K]
      ({ t : RIdx // t.1.1 = j ∧ t.1.2.1 = i } → K) :=
    { toFun := fun x t => coordR x.1 t.1
      invFun := fun c => ⟨∑ t : { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i }, c t • basisEnd t.1, by
        have : ∀ t : { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i },
            eIdem i * basisEnd t.1 * eIdem j = basisEnd t.1 := fun t => by
          apply ext_coordR; intro t'
          rw [coordR_mul_eIdem, coordR_eIdem_mul, coordR_basisEnd]
          by_cases h : t.1 = t'
          · subst h; simp [t.2.1, t.2.2]
          · simp [h]
        change eIdem i * (∑ t : { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i }, c t • basisEnd t.1) * eIdem j = _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, this t]⟩
      map_add' := fun a b => funext fun t => coordR_add a.1 b.1 t.1
      map_smul' := fun c a => funext fun t => coordR_smul c a.1 t.1
      left_inv := fun x => Subtype.ext (by
        apply ext_coordR; intro t
        rw [coordR_sum]
        simp_rw [coordR_smul, coordR_basisEnd, mul_ite, mul_one, mul_zero]
        by_cases h : t.1.1 = j ∧ t.1.2.1 = i
        · rw [Finset.sum_eq_single ⟨t, h⟩]
          · simp
          · intro s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq))]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · rw [Finset.sum_eq_zero]
          · rw [← x.2, coordR_mul_eIdem, coordR_eIdem_mul]
            by_cases ha : t.1.1 = j
            · rw [if_pos ha, if_neg (fun hb => h ⟨ha, hb⟩)]
            · rw [if_neg ha]
          · intro s _; rw [if_neg]; intro hc; exact h (by rw [← hc]; exact s.2))
      right_inv := fun c => funext fun t => by
        dsimp only; rw [coordR_sum]
        simp_rw [coordR_smul, coordR_basisEnd, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq))]
        · intro hx; exact absurd (Finset.mem_univ t) hx }
  rw [eqv2.finrank_eq, Module.finrank_pi]

lemma finrank_leftProj (i : Fin 4) :
    Module.finrank K (leftProjIdeal R (eIdem i)) = Fintype.card { t : RIdx // t.1.1 = i } := by
  let eqv : leftProjIdeal R (eIdem i) ≃ₗ[K] ({ t : RIdx // t.1.1 = i } → K) :=
    { toFun := fun x t => coordR x.1 t.1
      invFun := fun c => ⟨∑ t : { t : RIdx // t.1.1 = i }, c t • basisEnd t.1, by
        rw [mem_leftProjIdeal_iff (eIdem_isIdem i)]
        have : ∀ t : { t : RIdx // t.1.1 = i }, basisEnd t.1 * eIdem i = basisEnd t.1 := fun t => by
          apply ext_coordR; intro t'; rw [coordR_mul_eIdem, coordR_basisEnd]
          by_cases h : t.1 = t'
          · subst h; simp [t.2]
          · simp [h]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_mul_assoc, this t]⟩
      map_add' := fun a b => funext fun t => coordR_add a.1 b.1 t.1
      map_smul' := fun c a => funext fun t => coordR_smul c a.1 t.1
      left_inv := fun x => Subtype.ext (by
        apply ext_coordR; intro t; rw [coordR_sum]
        simp_rw [coordR_smul, coordR_basisEnd, mul_ite, mul_one, mul_zero]
        by_cases h : t.1.1 = i
        · rw [Finset.sum_eq_single ⟨t, h⟩]
          · simp
          · intro s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq))]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · rw [Finset.sum_eq_zero]
          · rw [← (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mp x.2, coordR_mul_eIdem, if_neg h]
          · intro s _; rw [if_neg]; intro hc; exact h (by rw [← hc]; exact s.2))
      right_inv := fun c => funext fun t => by
        dsimp only; rw [coordR_sum]
        simp_rw [coordR_smul, coordR_basisEnd, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq))]
        · intro hx; exact absurd (Finset.mem_univ t) hx }
  rw [eqv.finrank_eq, Module.finrank_pi]

lemma exists_unit_of_sum_isUnit {S : Type*} [Ring S] [IsLocalRing S]
    {ι : Type*} (s : Finset ι) (g : ι → S) (h : IsUnit (∑ i ∈ s, g i)) :
    ∃ i ∈ s, IsUnit (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨u, hu⟩ := h
    have h1 : (↑u⁻¹ * g a) + (↑u⁻¹ * ∑ i ∈ s, g i) = 1 := by
      rw [← mul_add, ← hu]; exact u.inv_mul
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with ha' | hs'
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      obtain ⟨v, hv⟩ := ha'
      exact isUnit_iff_exists.mpr ⟨↑v⁻¹ * ↑u⁻¹, by
        calc g a * (↑v⁻¹ * ↑u⁻¹) = (↑u * (↑u⁻¹ * g a)) * (↑v⁻¹ * ↑u⁻¹) := by simp [← mul_assoc]
          _ = ↑u * ((↑v : S) * ↑v⁻¹) * ↑u⁻¹ := by rw [← hv]; simp [mul_assoc]
          _ = 1 := by simp,
        by
        calc (↑v⁻¹ * ↑u⁻¹) * g a = ↑v⁻¹ * (↑u⁻¹ * g a) := mul_assoc _ _ _
          _ = ↑v⁻¹ * ↑v := by rw [← hv]
          _ = 1 := v.inv_mul⟩
    · obtain ⟨v, hv⟩ := hs'
      have hs : IsUnit (∑ i ∈ s, g i) := isUnit_iff_exists.mpr ⟨↑v⁻¹ * ↑u⁻¹, by
        calc (∑ i ∈ s, g i) * (↑v⁻¹ * ↑u⁻¹) = (↑u * (↑u⁻¹ * ∑ i ∈ s, g i)) * (↑v⁻¹ * ↑u⁻¹) := by simp [← mul_assoc]
          _ = ↑u * ((↑v : S) * ↑v⁻¹) * ↑u⁻¹ := by rw [← hv]; simp [mul_assoc]
          _ = 1 := by simp,
        by
        calc (↑v⁻¹ * ↑u⁻¹) * (∑ i ∈ s, g i) = ↑v⁻¹ * (↑u⁻¹ * ∑ i ∈ s, g i) := mul_assoc _ _ _
          _ = ↑v⁻¹ * ↑v := by rw [← hv]
          _ = 1 := v.inv_mul⟩
      obtain ⟨i, hi, hui⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hui⟩

lemma exists_unit_of_sum_eq_one {S : Type*} [Ring S] [IsLocalRing S]
    {ι : Type*} (s : Finset ι) (g : ι → S) (h : ∑ i ∈ s, g i = 1) :
    ∃ i ∈ s, IsUnit (g i) :=
  exists_unit_of_sum_isUnit s g (h ▸ isUnit_one)

lemma idempotent_eq_zero_or_one_of_local {S : Type*} [Ring S] [IsLocalRing S]
    {p : S} (hp : IsIdempotentElem p) : p = 0 ∨ p = 1 := by
  have hadd : p + (1 - p) = 1 := add_sub_cancel p 1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with ⟨u, rfl⟩ | ⟨u, hu⟩
  · right
    have h1 : (u : S) * (u : S) = (u : S) * 1 := by simpa [mul_one] using (show (u : S) * (u : S) = (u : S) from hp)
    calc (u : S) = (↑u⁻¹ * ↑u) * ↑u := by simp
      _ = ↑u⁻¹ * (↑u * ↑u) := mul_assoc _ _ _
      _ = ↑u⁻¹ * (↑u * 1) := by rw [h1]
      _ = 1 := by simp
  · left
    have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, show p * p = p from hp, sub_self]
    rw [← hu] at h1
    calc p = (↑u⁻¹ * ↑u) * p := by simp
      _ = ↑u⁻¹ * (↑u * p) := mul_assoc _ _ _
      _ = ↑u⁻¹ * 0 := by rw [h1]
      _ = 0 := mul_zero _

lemma eIdem_complete (f : R) (hf : IsIdempotentElem f)
    (hloc : IsLocalRing (Module.End R (leftProjIdeal R f))) :
    ∃ i : Fin 4, Nonempty (leftProjIdeal R f ≃ₗ[R] leftProjIdeal R (eIdem i)) := by
  letI := cornerRingInst hf
  haveI : IsLocalRing (CornerRing f)ᵐᵒᵖ :=
    isLocalRing_of_ringEquiv
      (R₁ := Module.End R (leftProjIdeal R f))
      (R₂ := (CornerRing f)ᵐᵒᵖ)
      (endLeftProjEquiv hf)
  haveI : Nontrivial (CornerRing f) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg MulOpposite.op h)⟩⟩
  haveI : IsLocalRing (CornerRing f) :=
    have hunop : ∀ x : (CornerRing f)ᵐᵒᵖ, IsUnit x → IsUnit x.unop := by
      rintro x ⟨u, rfl⟩
      exact isUnit_iff_exists.mpr ⟨(↑u⁻¹ : (CornerRing f)ᵐᵒᵖ).unop,
        congrArg MulOpposite.unop u.inv_mul,
        congrArg MulOpposite.unop u.mul_inv⟩
    { isUnit_or_isUnit_of_add_one := fun {a b} h => by
        have h' : MulOpposite.op a + MulOpposite.op b = 1 := by
          rw [← MulOpposite.op_add, h, MulOpposite.op_one]
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one h' with ha | hb
        · left; exact hunop _ ha
        · right; exact hunop _ hb }
  let g : Fin 4 → CornerRing f := fun i => ⟨f * eIdem i * f, by
    calc f * (f * eIdem i * f) * f = (f * f) * eIdem i * (f * f) := by simp [mul_assoc]
      _ = f * eIdem i * f := by rw [show f * f = f from hf]⟩
  have hsum : ∑ i : Fin 4, g i = 1 := by
    apply Subtype.ext
    have hval : (∑ i : Fin 4, g i).1 = ∑ i : Fin 4, (g i).1 := by
      simp [Fin.sum_univ_four]; rfl
    rw [hval]
    calc ∑ i : Fin 4, f * eIdem i * f
        = f * (∑ i : Fin 4, eIdem i) * f := by simp [Finset.mul_sum, Finset.sum_mul]
      _ = f * 1 * f := by rw [sum_eIdem_eq_one]
      _ = f := by rw [mul_one]; exact hf
  obtain ⟨i, _, hu⟩ := exists_unit_of_sum_eq_one Finset.univ g hsum
  obtain ⟨u, huf⟩ := hu
  let α : R := f * eIdem i
  let β : R := eIdem i * f * u⁻¹.val.1
  have hαβ : α * β = f := by
    have h1 : (f * eIdem i * f) * u⁻¹.val.1 = f :=
      congrArg Subtype.val ((congrArg (· * u⁻¹.val) huf.symm).trans u.mul_inv)
    calc α * β = f * (eIdem i * eIdem i) * f * u⁻¹.val.1 := by simp [α, β, mul_assoc]
      _ = (f * eIdem i * f) * u⁻¹.val.1 := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i]
      _ = f := h1
  letI := cornerRingInst (eIdem_isIdem i)
  haveI := corner_eIdem_isLocalRing i
  let q : CornerRing (eIdem i) := ⟨β * α, by
    have hu_left : eIdem i * u⁻¹.val.1 * f = eIdem i * u⁻¹.val.1 := by
      have hfu : u⁻¹.val.1 * f = u⁻¹.val.1 := by
        have := congrArg Subtype.val (mul_one (u⁻¹.val : CornerRing f)); exact this
      rw [mul_assoc, hfu]
    calc eIdem i * (β * α) * eIdem i
        = (eIdem i * (eIdem i * f * u⁻¹.val.1)) * ((f * eIdem i) * eIdem i) := by simp [α, β, mul_assoc]
      _ = ((eIdem i * eIdem i) * f * u⁻¹.val.1) * (f * (eIdem i * eIdem i)) := by simp [mul_assoc]
      _ = β * α := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i]⟩
  have hqid : IsIdempotentElem q := Subtype.ext (by
    change (β * α) * (β * α) = β * α
    calc (β * α) * (β * α) = β * (α * β) * α := by simp [mul_assoc]
      _ = β * f * α := by rw [hαβ]
      _ = β * (f * f * eIdem i) := by simp [α, mul_assoc]
      _ = β * α := by rw [show f * f = f from hf])
  have hq_ne : q ≠ 0 := by
    intro h0
    have hba0 : β * α = 0 := congrArg Subtype.val h0
    have hf0 : f = 0 := by
      calc f = f * f := hf.symm
        _ = (α * β) * (α * β) := by rw [hαβ]
        _ = α * (β * α) * β := by simp [mul_assoc]
        _ = 0 := by rw [hba0]; simp
    have h01 : (0 : CornerRing f) = 1 := Subtype.ext hf0.symm
    exact zero_ne_one h01
  have hβα : β * α = eIdem i :=
    congrArg Subtype.val ((idempotent_eq_zero_or_one_of_local hqid).resolve_left hq_ne)
  refine ⟨i, ⟨{
    toFun := fun x => ⟨x.1 * α, (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mpr (by
      calc (x.1 * α) * eIdem i = x.1 * (f * (eIdem i * eIdem i)) := by simp [α, mul_assoc]
        _ = x.1 * α := by rw [show eIdem i * eIdem i = eIdem i from eIdem_isIdem i])⟩
    invFun := fun y => ⟨y.1 * β, (mem_leftProjIdeal_iff hf _).mpr (by
      have huf : u⁻¹.val.1 * f = u⁻¹.val.1 := congrArg Subtype.val (mul_one (u⁻¹.val : CornerRing f))
      calc (y.1 * β) * f = y.1 * (eIdem i * f * (u⁻¹.val.1 * f)) := by simp [β, mul_assoc]
        _ = y.1 * β := by rw [huf])⟩
    map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 α)
    map_smul' := fun r a => Subtype.ext (mul_assoc r a.1 α)
    left_inv := fun x => Subtype.ext (by
      change (x.1 * α) * β = x.1; rw [mul_assoc, hαβ]
      exact (mem_leftProjIdeal_iff hf x.1).mp x.2)
    right_inv := fun y => Subtype.ext (by
      change (y.1 * β) * α = y.1; rw [mul_assoc, hβα]
      exact (mem_leftProjIdeal_iff (eIdem_isIdem i) y.1).mp y.2) }⟩⟩

lemma hasCartanDet_R : HasCartanDet K R 1 := by
  refine hasCartanDet_of_data (K₀ := K) (R₀ := R) eIdem maxSub 1
    (fun i j => Fintype.card { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i })
    eIdem_isIdem end_eIdem_isLocalRing maxSub_isCoatom ?_ eIdem_complete
    finrank_homSpace ?_ ?_ ?_
  · intro i j ⟨φ⟩
    have hfr : Module.finrank K (leftProjIdeal R (eIdem i)) = Module.finrank K (leftProjIdeal R (eIdem j)) :=
      (φ.restrictScalars K).finrank_eq
    rw [finrank_leftProj, finrank_leftProj] at hfr
    have hcard : ∀ k : Fin 4, Fintype.card { t : RIdx // t.1.1 = k } =
        match k with | 0 => 7 | 1 => 7 | 2 => 5 | 3 => 2 := fun k => by fin_cases k <;> decide
    rw [hcard i, hcard j] at hfr
    fin_cases i <;> fin_cases j <;> simp at hfr ⊢
    · exfalso
      let x1 : leftProjIdeal R (eIdem 1) := ⟨basisEnd (bi 1 3 0), (mem_leftProjIdeal_iff (eIdem_isIdem 1) _).mpr (by
        apply ext_coordR; intro t; rw [coordR_mul_eIdem, coordR_basisEnd]
        by_cases h : bi 1 3 0 = t
        · subst h; simp [bi]
        · simp [h])⟩
      have h0 : eIdem 3 • (φ.symm x1) = 0 := by
        apply Subtype.ext; change eIdem 3 * (φ.symm x1).1 = 0
        apply ext_coordR; intro t; rw [coordR_eIdem_mul, coordR_zero]
        by_cases ht : t.1.2.1 = 3
        · rw [if_pos ht, ← (mem_leftProjIdeal_iff (eIdem_isIdem 0) _).mp (φ.symm x1).2, coordR_mul_eIdem]
          by_cases ha : t.1.1 = 0
          · exfalso; have h := of_decide_eq_true t.2; rw [ha, ht] at h; simp [sLen, sTop] at h; omega
          · rw [if_neg ha]
        · rw [if_neg ht]
      have h1 : eIdem 3 • x1 = 0 := by
        have := congrArg φ h0; rw [map_smul, φ.apply_symm_apply, map_zero] at this; exact this
      have h2 := congrArg (fun z : leftProjIdeal R (eIdem 1) => coordR z.1 (bi 1 3 0)) h1
      change coordR (eIdem 3 * basisEnd (bi 1 3 0)) (bi 1 3 0) = 0 at h2
      have h3 : (bi 1 3 0).1.2.1 = 3 := rfl
      rw [coordR_eIdem_mul, if_pos h3, coordR_basisEnd, if_pos rfl] at h2
      exact one_ne_zero h2
    · exfalso
      let x1 : leftProjIdeal R (eIdem 1) := ⟨basisEnd (bi 1 3 0), (mem_leftProjIdeal_iff (eIdem_isIdem 1) _).mpr (by
        apply ext_coordR; intro t; rw [coordR_mul_eIdem, coordR_basisEnd]
        by_cases h : bi 1 3 0 = t
        · subst h; simp [bi]
        · simp [h])⟩
      have h0 : eIdem 3 • (φ x1) = 0 := by
        apply Subtype.ext; change eIdem 3 * (φ x1).1 = 0
        apply ext_coordR; intro t; rw [coordR_eIdem_mul, coordR_zero]
        by_cases ht : t.1.2.1 = 3
        · rw [if_pos ht, ← (mem_leftProjIdeal_iff (eIdem_isIdem 0) _).mp (φ x1).2, coordR_mul_eIdem]
          by_cases ha : t.1.1 = 0
          · exfalso; have h := of_decide_eq_true t.2; rw [ha, ht] at h; simp [sLen, sTop] at h; omega
          · rw [if_neg ha]
        · rw [if_neg ht]
      have h1 : eIdem 3 • x1 = 0 := by
        apply φ.injective; rw [map_smul, h0, map_zero]
      have h2 := congrArg (fun z : leftProjIdeal R (eIdem 1) => coordR z.1 (bi 1 3 0)) h1
      change coordR (eIdem 3 * basisEnd (bi 1 3 0)) (bi 1 3 0) = 0 at h2
      have h3 : (bi 1 3 0).1.2.1 = 3 := rfl
      rw [coordR_eIdem_mul, if_pos h3, coordR_basisEnd, if_pos rfl] at h2
      exact one_ne_zero h2
  · intro i x
    refine ⟨coordR x.1 (bi i i 0 (by fin_cases i <;> decide)), ?_⟩
    change coordR (x.1 - coordR x.1 (bi i i 0 _) • eIdem i) _ = 0
    rw [sub_eq_add_neg, coordR_add,
      show coordR (-(coordR x.1 _ • eIdem i)) _ = -(coordR x.1 _ * coordR (eIdem i) _) from rfl,
      coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩, mul_one, add_neg_cancel]
  · intro i h
    change coordR (eIdem i) _ = 0 at h
    rw [coordR_eIdem, if_pos ⟨rfl, rfl, rfl⟩] at h
    exact one_ne_zero h
  · have hmat : Matrix.of (fun i j : Fin 4 =>
        (Fintype.card { t : RIdx // t.1.1 = j ∧ t.1.2.1 = i } : ℤ)) =
        !![3, 2, 2, 0;
           2, 3, 1, 1;
           2, 1, 2, 0;
           0, 1, 0, 1] := by
      ext i j; simp only [Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide
    rw [hmat]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; decide

/-! ### Part 6: `¬ HasFiniteGlobalDim R` via Schanuel's lemma and `Ω²(A) ≅ A × Ω(A)` -/

section Homological2

variable {S : Type u} [Ring S]

lemma proj_prod {P Q : Type u} [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    (hP : Module.Projective S P) (hQ : Module.Projective S Q) : Module.Projective S (P × Q) := by
  haveI := hP; haveI := hQ
  refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
  obtain ⟨l1, hl1⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inl S P Q)) hf
  obtain ⟨l2, hl2⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inr S P Q)) hf
  refine ⟨l1.coprod l2, LinearMap.ext fun ⟨p, q⟩ => ?_⟩
  change f (l1 p + l2 q) = g (p, q)
  rw [map_add, show f (l1 p) = g (p, 0) from congrArg (· p) hl1,
    show f (l2 q) = g (0, q) from congrArg (· q) hl2, ← map_add]
  congr 1; simp

lemma proj_of_retract {N M : Type u} [AddCommGroup N] [Module S N] [AddCommGroup M] [Module S M]
    (hM : Module.Projective S M) (i : N →ₗ[S] M) (r : M →ₗ[S] N) (hri : r.comp i = LinearMap.id) :
    Module.Projective S N := by
  haveI := hM
  refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f (g.comp r) hf
  refine ⟨l.comp i, ?_⟩
  ext n; change f (l (i n)) = g n
  rw [show f (l (i n)) = g (r (i n)) from congrArg (· (i n)) hl,
    show r (i n) = n from congrArg (· n) hri]

lemma proj_of_surj_split {N P : Type u} [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (hN : Module.Projective S N) (f : P →ₗ[S] N) (hf : Function.Surjective f) :
    ∃ s : N →ₗ[S] P, f.comp s = LinearMap.id := by
  haveI := hN
  exact Module.projective_lifting_property f LinearMap.id hf

lemma schanuel {N P₁ P₂ : Type u} [AddCommGroup N] [Module S N]
    [AddCommGroup P₁] [Module S P₁] [AddCommGroup P₂] [Module S P₂]
    (hP₁ : Module.Projective S P₁) (hP₂ : Module.Projective S P₂)
    (f₁ : P₁ →ₗ[S] N) (f₂ : P₂ →ₗ[S] N)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[S] (LinearMap.ker f₂ × P₁)) := by
  haveI := hP₁; haveI := hP₂
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f₁ f₂ hf₁
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f₂ f₁ hf₂
  let Q := LinearMap.ker (f₁.coprod (-f₂))
  let π₁ : Q →ₗ[S] P₁ := (LinearMap.fst S P₁ P₂).comp Q.subtype
  let π₂ : Q →ₗ[S] P₂ := (LinearMap.snd S P₁ P₂).comp Q.subtype
  have hπ₁_surj : Function.Surjective π₁ := fun p₁ => by
    refine ⟨⟨(p₁, h p₁), ?_⟩, rfl⟩
    change f₁ p₁ + -(f₂ (h p₁)) = 0
    rw [show f₂ (h p₁) = f₁ p₁ from congrArg (· p₁) hh, add_neg_cancel]
  have hπ₂_surj : Function.Surjective π₂ := fun p₂ => by
    refine ⟨⟨(g p₂, p₂), ?_⟩, rfl⟩
    change f₁ (g p₂) + -(f₂ p₂) = 0
    rw [show f₁ (g p₂) = f₂ p₂ from congrArg (· p₂) hg, add_neg_cancel]
  obtain ⟨s₁, hs₁⟩ := proj_of_surj_split hP₁ π₁ hπ₁_surj
  obtain ⟨s₂, hs₂⟩ := proj_of_surj_split hP₂ π₂ hπ₂_surj
  let e₁ : (LinearMap.ker f₂ × P₁) ≃ₗ[S] Q :=
    { toFun := fun ⟨k, p₁⟩ => ⟨(0, k.1), by change f₁ 0 + -(f₂ k.1) = 0; simp [LinearMap.mem_ker.mp k.2]⟩ + s₁ p₁
      invFun := fun q => (⟨(q.1 - (s₁ (π₁ q)).1).2, by
        have hq : f₁ q.1.1 = f₂ q.1.2 := add_neg_eq_zero.mp q.2
        have hs : f₁ (s₁ (π₁ q)).1.1 = f₂ (s₁ (π₁ q)).1.2 := add_neg_eq_zero.mp (s₁ (π₁ q)).2
        have hfst : (s₁ (π₁ q)).1.1 = q.1.1 := congrArg (· (π₁ q)) hs₁
        change f₂ (q.1.2 - (s₁ (π₁ q)).1.2) = 0
        rw [map_sub, ← hq, ← hs, hfst, sub_self]⟩, π₁ q)
      map_add' := fun a b => by
        apply Subtype.ext; apply Prod.ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add] <;> abel
      map_smul' := fun r a => by
        apply Subtype.ext; simp [map_smul, smul_add]
      left_inv := fun ⟨k, p₁⟩ => by
        have hs1 : π₁ (s₁ p₁) = p₁ := congrArg (· p₁) hs₁
        apply Prod.ext
        · apply Subtype.ext; change k.1 + (s₁ p₁).1.2 - (s₁ (0 + π₁ (s₁ p₁))).1.2 = k.1
          rw [zero_add, hs1, add_sub_cancel_right]
        · change 0 + π₁ (s₁ p₁) = p₁; rw [zero_add, hs1]
      right_inv := fun q => by
        apply Subtype.ext
        have hfst : (s₁ (π₁ q)).1.1 = q.1.1 := congrArg (· (π₁ q)) hs₁
        apply Prod.ext
        · change 0 + (s₁ (π₁ q)).1.1 = q.1.1; rw [zero_add, hfst]
        · change (q.1.2 - (s₁ (π₁ q)).1.2) + (s₁ (π₁ q)).1.2 = q.1.2; rw [sub_add_cancel] }
  let e₂ : (LinearMap.ker f₁ × P₂) ≃ₗ[S] Q :=
    { toFun := fun ⟨k, p₂⟩ => ⟨(k.1, 0), by change f₁ k.1 + -(f₂ 0) = 0; simp [LinearMap.mem_ker.mp k.2]⟩ + s₂ p₂
      invFun := fun q => (⟨(q.1 - (s₂ (π₂ q)).1).1, by
        have hq : f₁ q.1.1 = f₂ q.1.2 := add_neg_eq_zero.mp q.2
        have hs : f₁ (s₂ (π₂ q)).1.1 = f₂ (s₂ (π₂ q)).1.2 := add_neg_eq_zero.mp (s₂ (π₂ q)).2
        have hsnd : (s₂ (π₂ q)).1.2 = q.1.2 := congrArg (· (π₂ q)) hs₂
        change f₁ (q.1.1 - (s₂ (π₂ q)).1.1) = 0
        rw [map_sub, hq, hs, hsnd, sub_self]⟩, π₂ q)
      map_add' := fun a b => by
        apply Subtype.ext; apply Prod.ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add] <;> abel
      map_smul' := fun r a => by
        apply Subtype.ext; simp [map_smul, smul_add]
      left_inv := fun ⟨k, p₂⟩ => by
        have hs2 : π₂ (s₂ p₂) = p₂ := congrArg (· p₂) hs₂
        apply Prod.ext
        · apply Subtype.ext; change k.1 + (s₂ p₂).1.1 - (s₂ (0 + π₂ (s₂ p₂))).1.1 = k.1
          rw [zero_add, hs2, add_sub_cancel_right]
        · change 0 + π₂ (s₂ p₂) = p₂; rw [zero_add, hs2]
      right_inv := fun q => by
        apply Subtype.ext
        have hsnd : (s₂ (π₂ q)).1.2 = q.1.2 := congrArg (· (π₂ q)) hs₂
        apply Prod.ext
        · change (q.1.1 - (s₂ (π₂ q)).1.1) + (s₂ (π₂ q)).1.1 = q.1.1; rw [sub_add_cancel]
        · change 0 + (s₂ (π₂ q)).1.2 = q.1.2; rw [zero_add, hsnd] }
  exact ⟨e₂.trans e₁.symm⟩

lemma hasProjDimLE_of_equiv {n : ℕ} {N₁ N₂ : Type u}
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    (e : N₁ ≃ₗ[S] N₂) (h : HasProjDimLE S n N₁) : HasProjDimLE S n N₂ := by
  induction n generalizing N₁ N₂ with
  | zero =>
    haveI : Module.Projective S N₁ := h
    exact Module.Projective.of_equiv e
  | succ n ih =>
    rcases h with ⟨P, _, _, hP, f, hf, hk⟩
    refine ⟨P, _, _, hP, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
    have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x; simp [LinearMap.mem_ker]
    exact ih (LinearEquiv.ofEq _ _ hker.symm) hk

lemma hasProjDimLE_prod_proj : ∀ {n : ℕ} {N Q : Type u}
    [AddCommGroup N] [Module S N] [AddCommGroup Q] [Module S Q],
    Module.Projective S Q → HasProjDimLE S n N → HasProjDimLE S n (N × Q)
  | 0, _, _, _, _, _, _, hQ, hN => proj_prod hN hQ
  | n + 1, N, Q, _, _, _, _, hQ, ⟨P, _, _, hP, f, hf, hk⟩ => by
    refine ⟨P × Q, _, _, proj_prod hP hQ, f.prodMap LinearMap.id, hf.prodMap Function.surjective_id, ?_⟩
    let eqv : LinearMap.ker f ≃ₗ[S] LinearMap.ker (f.prodMap (LinearMap.id : Q →ₗ[S] Q)) :=
      { toFun := fun k => ⟨(k.1, 0), by simp [LinearMap.mem_ker.mp k.2]⟩
        invFun := fun k => ⟨k.1.1, by exact congrArg Prod.fst k.2⟩
        map_add' := fun a b => by apply Subtype.ext; simp
        map_smul' := fun r a => by apply Subtype.ext; simp
        left_inv := fun k => Subtype.ext rfl
        right_inv := fun k => Subtype.ext (Prod.ext rfl (congrArg Prod.snd k.2).symm) }
    exact hasProjDimLE_of_equiv eqv hk

lemma hasProjDimLE_of_prod_proj : ∀ {n : ℕ} {N Q : Type u}
    [AddCommGroup N] [Module S N] [AddCommGroup Q] [Module S Q],
    Module.Projective S Q → HasProjDimLE S n (N × Q) → HasProjDimLE S n N
  | 0, N, Q, _, _, _, _, _, hNQ =>
    proj_of_retract hNQ (LinearMap.inl S N Q) (LinearMap.fst S N Q) rfl
  | n + 1, N, Q, _, _, _, _, hQ, ⟨P, _, _, hP, f, hf, hk⟩ => by
    let p2 : P →ₗ[S] Q := (LinearMap.snd S N Q).comp f
    obtain ⟨s, hs⟩ := proj_of_surj_split hQ p2 ((Prod.snd_surjective).comp hf)
    let P₁ := LinearMap.ker p2
    have hP₁ : Module.Projective S P₁ :=
      proj_of_retract hP P₁.subtype
        { toFun := fun x => ⟨x - s (p2 x), by
            change p2 (x - s (p2 x)) = 0
            rw [map_sub, show p2 (s (p2 x)) = p2 x from congrArg (· (p2 x)) hs, sub_self]⟩
          map_add' := fun a b => Subtype.ext (by simp [map_add, sub_add_sub_comm])
          map_smul' := fun r a => Subtype.ext (by simp [map_smul, smul_sub]) }
        (by ext x; change x.1 - s (p2 x.1) = x.1; simp [LinearMap.mem_ker.mp x.2])
    let f₁ : P₁ →ₗ[S] N := (LinearMap.fst S N Q).comp (f.comp P₁.subtype)
    have hf₁ : Function.Surjective f₁ := fun n => by
      obtain ⟨x, hx⟩ := hf (n, 0)
      refine ⟨⟨x, by change (f x).2 = 0; rw [hx]⟩, ?_⟩
      change (f x).1 = n; rw [hx]
    have hker : LinearMap.ker f ≃ₗ[S] LinearMap.ker f₁ :=
      { toFun := fun k => ⟨⟨k.1, by change (f k.1).2 = 0; rw [LinearMap.mem_ker.mp k.2]; rfl⟩,
          by change (f k.1).1 = 0; rw [LinearMap.mem_ker.mp k.2]; rfl⟩
        invFun := fun k => ⟨k.1.1, by
          change f k.1.1 = (0, 0)
          exact Prod.ext (LinearMap.mem_ker.mp k.2) (LinearMap.mem_ker.mp k.1.2)⟩
        map_add' := fun a b => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun r a => by apply Subtype.ext; apply Subtype.ext; rfl
        left_inv := fun k => Subtype.ext rfl
        right_inv := fun k => Subtype.ext (Subtype.ext rfl) }
    exact ⟨P₁, _, _, hP₁, f₁, hf₁, hasProjDimLE_of_equiv hker hk⟩

lemma hasProjDimLE_ker {n : ℕ} {N P : Type u}
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (hP : Module.Projective S P) (f : P →ₗ[S] N) (hf : Function.Surjective f)
    (hN : HasProjDimLE S (n + 1) N) : HasProjDimLE S n (LinearMap.ker f) := by
  rcases hN with ⟨P', _, _, hP', f', hf', hk'⟩
  obtain ⟨e⟩ := schanuel hP' hP f' f hf' hf
  exact hasProjDimLE_of_prod_proj hP' (hasProjDimLE_of_equiv e (hasProjDimLE_prod_proj hP hk'))

lemma proj_ker_of_proj {N P : Type u}
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (hP : Module.Projective S P) (f : P →ₗ[S] N) (hf : Function.Surjective f)
    (hN : Module.Projective S N) : Module.Projective S (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := proj_of_surj_split hN f hf
  refine proj_of_retract hP (LinearMap.ker f).subtype
    { toFun := fun p => ⟨p - s (f p), by
        change f (p - s (f p)) = 0
        rw [map_sub, show f (s (f p)) = f p from congrArg (· (f p)) hs, sub_self]⟩
      map_add' := fun a b => Subtype.ext (by simp [map_add, sub_add_sub_comm])
      map_smul' := fun r a => Subtype.ext (by simp [map_smul, smul_sub]) }
    (by ext k; change k.1 - s (f k.1) = k.1; simp [LinearMap.mem_ker.mp k.2])

end Homological2

lemma proj_leftProjIdeal (i : Fin 4) : Module.Projective R (leftProjIdeal R (eIdem i)) :=
  proj_of_retract inferInstance
    (leftProjIdeal R (eIdem i)).subtype
    (LinearMap.codRestrict _ (LinearMap.mulRight R (eIdem i)) fun r => ⟨r, rfl⟩)
    (LinearMap.ext fun x => Subtype.ext ((mem_leftProjIdeal_iff (eIdem_isIdem i) x.1).mp x.2))

/-! ### Explicit minimal exact sequence `d₁, d₂, d₃` over `R` -/

abbrev P0 : Type u := leftProjIdeal R (eIdem 0)
abbrev P1 : Type u := leftProjIdeal R (eIdem 1)
abbrev P2 : Type u := leftProjIdeal R (eIdem 2)
abbrev P3 : Type u := leftProjIdeal R (eIdem 3)

noncomputable def mr {i j : Fin 4} (k : Fin 5) (h : isValidR j i k = true := by decide) :
    leftProjIdeal R (eIdem i) →ₗ[R] leftProjIdeal R (eIdem j) where
  toFun x := ⟨x.1 * basisEnd (bi j i k h), (mem_leftProjIdeal_iff (eIdem_isIdem j) _).mpr (by
    rw [mul_assoc]; congr 1
    apply ext_coordR; intro t; rw [coordR_mul_eIdem, coordR_basisEnd]
    by_cases he : bi j i k h = t
    · subst he; simp [bi]
    · simp [he])⟩
  map_add' a b := Subtype.ext (add_mul a.1 b.1 _)
  map_smul' r a := Subtype.ext (mul_assoc r a.1 _)

noncomputable def d1Map : (P0 × P3) →ₗ[R] P1 where
  toFun p := mr (i := 0) (j := 1) 1 (by decide) p.1 + mr (i := 3) (j := 1) 0 (by decide) p.2
  map_add' a b := by
    change mr (i := 0) (j := 1) 1 (by decide) (a.1 + b.1) + mr (i := 3) (j := 1) 0 (by decide) (a.2 + b.2) = _
    rw [map_add, map_add]; abel
  map_smul' r a := by
    change mr (i := 0) (j := 1) 1 (by decide) (r • a.1) + mr (i := 3) (j := 1) 0 (by decide) (r • a.2) = _
    rw [map_smul, map_smul, smul_add]; rfl

noncomputable def d2Map : (P1 × P2) →ₗ[R] (P0 × P3) where
  toFun p := (mr (i := 1) (j := 0) 3 (by decide) p.1 + mr (i := 2) (j := 0) 2 (by decide) p.2,
              mr (i := 1) (j := 3) 4 (by decide) p.1)
  map_add' a b := by
    apply Prod.ext
    · change mr (i := 1) (j := 0) 3 (by decide) (a.1 + b.1) + mr (i := 2) (j := 0) 2 (by decide) (a.2 + b.2) =
        (mr (i := 1) (j := 0) 3 (by decide) a.1 + mr (i := 2) (j := 0) 2 (by decide) a.2) +
        (mr (i := 1) (j := 0) 3 (by decide) b.1 + mr (i := 2) (j := 0) 2 (by decide) b.2)
      rw [map_add, map_add]; abel
    · exact map_add _ _ _
  map_smul' r a := by
    apply Prod.ext
    · change mr (i := 1) (j := 0) 3 (by decide) (r • a.1) + mr (i := 2) (j := 0) 2 (by decide) (r • a.2) =
        r • (mr (i := 1) (j := 0) 3 (by decide) a.1 + mr (i := 2) (j := 0) 2 (by decide) a.2)
      rw [map_smul, map_smul, smul_add]
    · exact map_smul _ _ _

noncomputable def d3Map : ((P0 × P3) × (P1 × P2)) →ₗ[R] (P1 × P2) where
  toFun p := (d1Map p.1,
              mr (i := 0) (j := 2) 2 (by decide) p.1.1 + mr (i := 1) (j := 2) 3 (by decide) p.2.1 + mr (i := 2) (j := 2) 2 (by decide) p.2.2)
  map_add' a b := by
    apply Prod.ext
    · exact d1Map.map_add _ _
    · change mr (i := 0) (j := 2) 2 (by decide) (a.1.1 + b.1.1) + mr (i := 1) (j := 2) 3 (by decide) (a.2.1 + b.2.1) +
        mr (i := 2) (j := 2) 2 (by decide) (a.2.2 + b.2.2) =
        (mr (i := 0) (j := 2) 2 (by decide) a.1.1 + mr (i := 1) (j := 2) 3 (by decide) a.2.1 + mr (i := 2) (j := 2) 2 (by decide) a.2.2) +
        (mr (i := 0) (j := 2) 2 (by decide) b.1.1 + mr (i := 1) (j := 2) 3 (by decide) b.2.1 + mr (i := 2) (j := 2) 2 (by decide) b.2.2)
      rw [map_add, map_add, map_add]; abel
  map_smul' r a := by
    apply Prod.ext
    · exact d1Map.map_smul _ _
    · change mr (i := 0) (j := 2) 2 (by decide) (r • a.1.1) + mr (i := 1) (j := 2) 3 (by decide) (r • a.2.1) +
        mr (i := 2) (j := 2) 2 (by decide) (r • a.2.2) =
        r • (mr (i := 0) (j := 2) 2 (by decide) a.1.1 + mr (i := 1) (j := 2) 3 (by decide) a.2.1 + mr (i := 2) (j := 2) 2 (by decide) a.2.2)
      rw [map_smul, map_smul, map_smul, smul_add, smul_add]

lemma R_add_self (r : R) : r + r = 0 :=
  ext_coordR fun t => by rw [coordR_add, K_add_self, coordR_zero]

lemma coordR_mr {i j : Fin 4} (k : Fin 5) (h : isValidR j i k = true)
    (x : leftProjIdeal R (eIdem i)) (t : RIdx) :
    coordR (mr k h x).1 t =
      if h' : j = t.1.1 ∧ k.val ≤ t.1.2.2.val ∧
          isValidR i t.1.2.1 ⟨t.1.2.2.val - k.val, by omega⟩ = true
      then coordR x.1 ⟨(i, t.1.2.1, ⟨t.1.2.2.val - k.val, by omega⟩), h'.2.2⟩
      else 0 := coordR_mul_basisEnd x.1 (bi j i k h) t

lemma mr_eq_zero_of_lt_coords {i j : Fin 4} (k : Fin 5) (h : isValidR j i k = true)
    (x : leftProjIdeal R (eIdem i)) (t : RIdx) :
    coordR (mr k h x).1 t =
      if h' : j = t.1.1 ∧ k.val ≤ t.1.2.2.val ∧
          isValidR i t.1.2.1 ⟨t.1.2.2.val - k.val, by omega⟩ = true
      then coordR x.1 ⟨(i, t.1.2.1, ⟨t.1.2.2.val - k.val, by omega⟩), h'.2.2⟩
      else 0 := coordR_mr k h x t

lemma coordR_proj_eq_zero {i : Fin 4} (x : leftProjIdeal R (eIdem i)) (t : RIdx)
    (ht : t.1.1 ≠ i) : coordR x.1 t = 0 := by
  rw [← (mem_leftProjIdeal_iff (eIdem_isIdem i) x.1).mp x.2, coordR_mul_eIdem, if_neg ht]

lemma d1_coords (x : P0) (y : P3) :
    coordR (d1Map (x, y)).1 (bi 1 0 1) = coordR x.1 (bi 0 0 0) ∧
    coordR (d1Map (x, y)).1 (bi 1 0 3) = coordR x.1 (bi 0 0 2) ∧
    coordR (d1Map (x, y)).1 (bi 1 1 0) = 0 ∧
    coordR (d1Map (x, y)).1 (bi 1 1 2) = coordR x.1 (bi 0 1 1) ∧
    coordR (d1Map (x, y)).1 (bi 1 1 4) = coordR x.1 (bi 0 1 3) + coordR y.1 (bi 3 1 4) ∧
    coordR (d1Map (x, y)).1 (bi 1 2 1) = coordR x.1 (bi 0 2 0) ∧
    coordR (d1Map (x, y)).1 (bi 1 3 0) = coordR y.1 (bi 3 3 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [d1Map, coordR_add, coordR_mr, bi]; try (split_ifs <;>
      first | rfl | simp_all [isValidR, sTop, sLen] | (exfalso; revert ‹_›; decide));
     try (intro h; exact absurd h (by decide)))
  all_goals (exfalso; revert ‹isValidR _ _ _ = true›; decide)

lemma d1_eq_zero_iff (x : P0) (y : P3) :
    d1Map (x, y) = 0 ↔
      coordR x.1 (bi 0 0 0) = 0 ∧ coordR x.1 (bi 0 0 2) = 0 ∧
      coordR x.1 (bi 0 1 1) = 0 ∧ coordR x.1 (bi 0 1 3) + coordR y.1 (bi 3 1 4) = 0 ∧
      coordR x.1 (bi 0 2 0) = 0 ∧ coordR y.1 (bi 3 3 0) = 0 := by
  have hc := d1_coords x y
  constructor
  · intro h
    have h0 : ∀ t : RIdx, coordR (d1Map (x, y)).1 t = 0 := fun t => by rw [h]; rfl
    exact ⟨hc.1.symm.trans (h0 _), hc.2.1.symm.trans (h0 _), hc.2.2.2.1.symm.trans (h0 _),
      hc.2.2.2.2.1.symm.trans (h0 _), hc.2.2.2.2.2.1.symm.trans (h0 _), hc.2.2.2.2.2.2.symm.trans (h0 _)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    apply Subtype.ext; apply ext_coordR; intro t; change coordR (d1Map (x, y)).1 t = coordR 0 t; rw [coordR_zero]
    by_cases ht1 : t.1.1 = 1
    · rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩; dsimp at ht1; subst ht1
      have h := of_decide_eq_true hv
      fin_cases b <;> interval_cases k <;> dsimp [sTop, sLen] at h
      all_goals first
        | omega
        | exact hc.1.trans h1
        | exact hc.2.1.trans h2
        | exact hc.2.2.1
        | exact hc.2.2.2.1.trans h3
        | exact hc.2.2.2.2.1.trans h4
        | exact hc.2.2.2.2.2.1.trans h5
        | exact hc.2.2.2.2.2.2.trans h6
    · exact coordR_proj_eq_zero (d1Map (x, y)) t ht1

lemma d2_coords (z : P1) (w : P2) :
    coordR (d2Map (z, w)).1.1 (bi 0 0 0) = 0 ∧
    coordR (d2Map (z, w)).1.1 (bi 0 0 2) = 0 ∧
    coordR (d2Map (z, w)).1.1 (bi 0 0 4) = coordR z.1 (bi 1 0 1) + coordR w.1 (bi 2 0 2) ∧
    coordR (d2Map (z, w)).1.1 (bi 0 1 1) = 0 ∧
    coordR (d2Map (z, w)).1.1 (bi 0 1 3) = coordR z.1 (bi 1 1 0) ∧
    coordR (d2Map (z, w)).1.1 (bi 0 2 0) = 0 ∧
    coordR (d2Map (z, w)).1.1 (bi 0 2 2) = coordR w.1 (bi 2 2 0) ∧
    coordR (d2Map (z, w)).2.1 (bi 3 1 4) = coordR z.1 (bi 1 1 0) ∧
    coordR (d2Map (z, w)).2.1 (bi 3 3 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [d2Map, coordR_add, coordR_mr, bi]; try (split_ifs <;>
      first | rfl | simp_all [isValidR, sTop, sLen] | (exfalso; revert ‹_›; decide));
     try (intro h; exact absurd h (by decide)))
  all_goals (exfalso; revert ‹isValidR _ _ _ = true›; decide)

lemma d2_eq_zero_iff (z : P1) (w : P2) :
    d2Map (z, w) = 0 ↔
      coordR z.1 (bi 1 0 1) + coordR w.1 (bi 2 0 2) = 0 ∧
      coordR z.1 (bi 1 1 0) = 0 ∧ coordR w.1 (bi 2 2 0) = 0 := by
  have hc := d2_coords z w
  constructor
  · intro h
    have h1 : ∀ t : RIdx, coordR (d2Map (z, w)).1.1 t = 0 := fun t => by rw [h]; rfl
    exact ⟨hc.2.2.1.symm.trans (h1 _), hc.2.2.2.2.1.symm.trans (h1 _), hc.2.2.2.2.2.2.1.symm.trans (h1 _)⟩
  · rintro ⟨h1, h2, h3⟩
    apply Prod.ext <;> apply Subtype.ext <;> apply ext_coordR <;> intro t
    · change coordR (d2Map (z, w)).1.1 t = coordR 0 t; rw [coordR_zero]
      by_cases ht0 : t.1.1 = 0
      · rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩; dsimp at ht0; subst ht0
        have h := of_decide_eq_true hv
        fin_cases b <;> interval_cases k <;> dsimp [sTop, sLen] at h
        all_goals first
          | omega
          | exact hc.1
          | exact hc.2.1
          | exact hc.2.2.1.trans h1
          | exact hc.2.2.2.1
          | exact hc.2.2.2.2.1.trans h2
          | exact hc.2.2.2.2.2.1
          | exact hc.2.2.2.2.2.2.1.trans h3
      · exact coordR_proj_eq_zero (d2Map (z, w)).1 t ht0
    · change coordR (d2Map (z, w)).2.1 t = coordR 0 t; rw [coordR_zero]
      by_cases ht3 : t.1.1 = 3
      · rcases t with ⟨⟨a, b, ⟨k, hk⟩⟩, hv⟩; dsimp at ht3; subst ht3
        have h := of_decide_eq_true hv
        fin_cases b <;> interval_cases k <;> dsimp [sTop, sLen] at h
        all_goals first
          | omega
          | exact hc.2.2.2.2.2.2.2.1.trans h2
          | exact hc.2.2.2.2.2.2.2.2
      · exact coordR_proj_eq_zero (d2Map (z, w)).2 t ht3

lemma d3_snd_coords (a : P0) (b : P3) (c : P1) (e : P2) :
    coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 0 2) = coordR a.1 (bi 0 0 0) ∧
    coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 0 4) = coordR a.1 (bi 0 0 2) + coordR c.1 (bi 1 0 1) + coordR e.1 (bi 2 0 2) ∧
    coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 1 3) = coordR a.1 (bi 0 1 1) + coordR c.1 (bi 1 1 0) ∧
    coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 2 0) = 0 ∧
    coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 2 2) = coordR a.1 (bi 0 2 0) + coordR e.1 (bi 2 2 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [d3Map, coordR_add, coordR_mr, bi, add_assoc]; try (split_ifs <;>
      first | rfl | simp_all [isValidR, sTop, sLen] | (exfalso; revert ‹_›; decide)))
  all_goals (exfalso; revert ‹isValidR _ _ _ = true›; decide)

lemma d3_eq_zero_iff (a : P0) (b : P3) (c : P1) (e : P2) :
    d3Map ((a, b), (c, e)) = 0 ↔ d1Map (a, b) = 0 ∧ d2Map (c, e) = 0 := by
  have hs := d3_snd_coords a b c e
  rw [d1_eq_zero_iff, d2_eq_zero_iff]
  constructor
  · intro h
    have h1 : d1Map (a, b) = 0 := congrArg Prod.fst h
    have hd1 := (d1_eq_zero_iff a b).mp h1
    have h2 : ∀ t : RIdx, coordR (d3Map ((a, b), (c, e))).2.1 t = 0 := fun t => by rw [h]; rfl
    refine ⟨hd1, ?_, ?_, ?_⟩
    · have := hs.2.1.symm.trans (h2 _); rw [hd1.2.1, zero_add] at this; exact this
    · have := hs.2.2.1.symm.trans (h2 _); rw [hd1.2.2.1, zero_add] at this; exact this
    · have := hs.2.2.2.2.symm.trans (h2 _); rw [hd1.2.2.2.2.1, zero_add] at this; exact this
  · rintro ⟨hd1, hce1, hce2, hce3⟩
    apply Prod.ext
    · exact (d1_eq_zero_iff a b).mpr hd1
    · apply Subtype.ext; apply ext_coordR; intro t
      change coordR (d3Map ((a, b), (c, e))).2.1 t = coordR 0 t; rw [coordR_zero]
      by_cases ht2 : t.1.1 = 2
      · rcases t with ⟨⟨p, q, ⟨k, hk⟩⟩, hv⟩; dsimp at ht2; subst ht2
        have h := of_decide_eq_true hv
        fin_cases q <;> dsimp only at h ⊢ <;> interval_cases k <;> dsimp [sTop, sLen] at h
        all_goals (try omega)
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        all_goals dsimp only [bi] at hs hd1 hce1 hce2 hce3
        · exact hs.1.trans hd1.1
        · rw [hs.2.1, hd1.2.1, zero_add, hce1]
        · rw [hs.2.2.1, hd1.2.2.1, zero_add, hce2]
        · exact hs.2.2.2.1
        · rw [hs.2.2.2.2, hd1.2.2.2.2.1, zero_add, hce3]
      · exact coordR_proj_eq_zero (d3Map ((a, b), (c, e))).2 t ht2

def mkProj {i : Fin 4} (t : RIdx) (ht : t.1.1 = i := by decide) : leftProjIdeal R (eIdem i) :=
  ⟨basisEnd t, (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mpr (by
    apply ext_coordR; intro t'; rw [coordR_mul_eIdem, coordR_basisEnd]
    by_cases he : t = t'
    · subst he; simp [ht]
    · simp [he])⟩

lemma d1_comp_d2 : d1Map.comp d2Map = 0 := by
  refine LinearMap.ext fun ⟨z, w⟩ => ?_
  change d1Map (d2Map (z, w)) = 0
  rw [d1_eq_zero_iff]
  have hc := d2_coords z w
  refine ⟨hc.1, hc.2.1, hc.2.2.2.1, ?_, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, K_add_self]

lemma d2_comp_d3 : d2Map.comp d3Map = 0 := by
  refine LinearMap.ext fun ⟨⟨a, b⟩, ⟨c, e⟩⟩ => ?_
  change d2Map (d3Map ((a, b), (c, e))) = 0
  rw [d2_eq_zero_iff]
  have h1 := d1_coords a b
  have h2 := d3_snd_coords a b c e
  refine ⟨?_, h1.2.2.1, h2.2.2.2.1⟩
  change coordR (d1Map (a, b)).1 (bi 1 0 1) + coordR (d3Map ((a, b), (c, e))).2.1 (bi 2 0 2) = 0
  rw [h1.1, h2.1, K_add_self]

noncomputable def d2Cod : (P1 × P2) →ₗ[R] LinearMap.ker d1Map :=
  LinearMap.codRestrict (LinearMap.ker d1Map) d2Map fun p => by
    change d1Map (d2Map p) = 0; exact congrArg (· p) d1_comp_d2

lemma d2Cod_surj : Function.Surjective d2Cod := by
  rintro ⟨⟨x, y⟩, hxy⟩
  have hd1 := (d1_eq_zero_iff x y).mp hxy
  let z : P1 := coordR x.1 (bi 0 0 4) • mkProj (bi 1 0 1) + coordR x.1 (bi 0 1 3) • mkProj (bi 1 1 0)
  let w : P2 := coordR x.1 (bi 0 2 2) • mkProj (bi 2 2 0)
  refine ⟨(z, w), Subtype.ext ?_⟩
  have hc := d2_coords z w
  have hz1 : coordR z.1 (bi 1 0 1) = coordR x.1 (bi 0 0 4) := by
    simp only [z, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul,
      coordR_basisEnd, ↓reduceIte, mul_one]
    rw [if_neg (by intro h; have := congrArg (fun x : RIdx => x.1.2.1) h; simp [bi] at this), mul_zero, add_zero]
  have hz0 : coordR z.1 (bi 1 1 0) = coordR x.1 (bi 0 1 3) := by
    simp only [z, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul,
      coordR_basisEnd, ↓reduceIte, mul_one]
    rw [if_neg (by intro h; have := congrArg (fun x : RIdx => x.1.2.1) h; simp [bi] at this), mul_zero, zero_add]
  have hw2 : coordR w.1 (bi 2 0 2) = 0 := by
    simp only [w, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd]
    rw [if_neg (by intro h; have := congrArg (fun x : RIdx => x.1.2.1) h; simp [bi] at this), mul_zero]
  have hw0 : coordR w.1 (bi 2 2 0) = coordR x.1 (bi 0 2 2) := by
    simp only [w, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
  apply Prod.ext <;> apply Subtype.ext <;> apply ext_coordR <;> intro t
  · by_cases ht0 : t.1.1 = 0
    · rcases t with ⟨⟨p, q, ⟨k, hk⟩⟩, hv⟩; dsimp at ht0; subst ht0
      have h := of_decide_eq_true hv
      fin_cases q <;> dsimp only at h ⊢ <;> interval_cases k <;> dsimp [sTop, sLen] at h
      all_goals (try omega)
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals dsimp only [bi] at hc hd1 hz1 hz0 hw2 hw0
      · exact hc.1.trans hd1.1.symm
      · exact hc.2.1.trans hd1.2.1.symm
      · change coordR (d2Map (z, w)).1.1 _ = _; rw [hc.2.2.1, hz1, hw2, add_zero]
      · exact hc.2.2.2.1.trans hd1.2.2.1.symm
      · change coordR (d2Map (z, w)).1.1 _ = _; rw [hc.2.2.2.2.1, hz0]
      · exact hc.2.2.2.2.2.1.trans hd1.2.2.2.2.1.symm
      · change coordR (d2Map (z, w)).1.1 _ = _; rw [hc.2.2.2.2.2.2.1, hw0]
    · rw [coordR_proj_eq_zero _ t ht0, coordR_proj_eq_zero _ t ht0]
  · by_cases ht3 : t.1.1 = 3
    · rcases t with ⟨⟨p, q, ⟨k, hk⟩⟩, hv⟩; dsimp at ht3; subst ht3
      have h := of_decide_eq_true hv
      fin_cases q <;> dsimp only at h ⊢ <;> interval_cases k <;> dsimp [sTop, sLen] at h
      all_goals (try omega)
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals dsimp only [bi] at hc hd1 hz0
      · change coordR (d2Map (z, w)).2.1 _ = _
        rw [hc.2.2.2.2.2.2.2.1, hz0]; have := hd1.2.2.2.1; rw [add_eq_zero_iff_eq_neg, K_neg_eq] at this; exact this
      · exact hc.2.2.2.2.2.2.2.2.trans hd1.2.2.2.2.2.symm
    · rw [coordR_proj_eq_zero _ t ht3, coordR_proj_eq_zero _ t ht3]

noncomputable def d3Cod : ((P0 × P3) × (P1 × P2)) →ₗ[R] LinearMap.ker d2Cod :=
  LinearMap.codRestrict (LinearMap.ker d2Cod) d3Map fun p => by
    change d2Cod (d3Map p) = 0; apply Subtype.ext
    change d2Map (d3Map p) = 0; exact congrArg (· p) d2_comp_d3

lemma d3Cod_surj : Function.Surjective d3Cod := by
  rintro ⟨⟨z, w⟩, hzw⟩
  have hzw' : d2Map (z, w) = 0 := congrArg Subtype.val hzw
  have hd2 := (d2_eq_zero_iff z w).mp hzw'
  let a : P0 :=
    coordR z.1 (bi 1 0 1) • mkProj (bi 0 0 0) +
    coordR z.1 (bi 1 0 3) • mkProj (bi 0 0 2) +
    coordR z.1 (bi 1 1 2) • mkProj (bi 0 1 1) +
    coordR z.1 (bi 1 1 4) • mkProj (bi 0 1 3) +
    coordR z.1 (bi 1 2 1) • mkProj (bi 0 2 0)
  let b : P3 := coordR z.1 (bi 1 3 0) • mkProj (bi 3 3 0)
  let c : P1 :=
    (coordR w.1 (bi 2 0 4) + coordR z.1 (bi 1 0 3)) • mkProj (bi 1 0 1) +
    (coordR w.1 (bi 2 1 3) + coordR z.1 (bi 1 1 2)) • mkProj (bi 1 1 0)
  let e : P2 := (coordR w.1 (bi 2 2 2) + coordR z.1 (bi 1 2 1)) • mkProj (bi 2 2 0)
  refine ⟨((a, b), (c, e)), Subtype.ext ?_⟩
  have h1 := d1_coords a b
  have h2 := d3_snd_coords a b c e
  have ha0 : coordR a.1 (bi 0 0 0) = coordR z.1 (bi 1 0 1) := by
    simp only [a, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    repeat rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this)]
    simp only [mul_zero, add_zero, zero_add]
  have ha2 : coordR a.1 (bi 0 0 2) = coordR z.1 (bi 1 0 3) := by
    simp only [a, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    repeat rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this)]
    simp only [mul_zero, add_zero, zero_add]
  have ha1 : coordR a.1 (bi 0 1 1) = coordR z.1 (bi 1 1 2) := by
    simp only [a, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    repeat rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this)]
    simp only [mul_zero, add_zero, zero_add]
  have ha3 : coordR a.1 (bi 0 1 3) = coordR z.1 (bi 1 1 4) := by
    simp only [a, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    repeat rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this)]
    simp only [mul_zero, add_zero, zero_add]
  have ha20 : coordR a.1 (bi 0 2 0) = coordR z.1 (bi 1 2 1) := by
    simp only [a, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    repeat rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this)]
    simp only [mul_zero, add_zero, zero_add]
  have hb4 : coordR b.1 (bi 3 1 4) = 0 := by
    simp only [b, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd]
    rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this), mul_zero]
  have hb0 : coordR b.1 (bi 3 3 0) = coordR z.1 (bi 1 3 0) := by
    simp only [b, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
  have hc1 : coordR c.1 (bi 1 0 1) = coordR w.1 (bi 2 0 4) + coordR z.1 (bi 1 0 3) := by
    simp only [c, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this), mul_zero, add_zero]
  have hc0 : coordR c.1 (bi 1 1 0) = coordR w.1 (bi 2 1 3) + coordR z.1 (bi 1 1 2) := by
    simp only [c, mkProj, Submodule.coe_add, Submodule.coe_smul_of_tower, coordR_add, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
    rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this), mul_zero, zero_add]
  have he2 : coordR e.1 (bi 2 0 2) = 0 := by
    simp only [e, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd]
    rw [if_neg (by intro heq; have := congrArg Subtype.val heq; simp [bi] at this), mul_zero]
  have he0 : coordR e.1 (bi 2 2 0) = coordR w.1 (bi 2 2 2) + coordR z.1 (bi 1 2 1) := by
    simp only [e, mkProj, Submodule.coe_smul_of_tower, coordR_smul, coordR_basisEnd, ↓reduceIte, mul_one]
  apply Prod.ext <;> apply Subtype.ext <;> apply ext_coordR <;> intro t
  · by_cases ht1 : t.1.1 = 1
    · rcases t with ⟨⟨p, q, ⟨k, hk⟩⟩, hv⟩; dsimp at ht1; subst ht1
      have h := of_decide_eq_true hv
      fin_cases q <;> dsimp only at h ⊢ <;> interval_cases k <;> dsimp [sTop, sLen] at h
      all_goals (try omega)
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals dsimp only [bi] at h1 hd2 ha0 ha2 ha1 ha3 ha20 hb4 hb0
      · exact h1.1.trans ha0
      · exact h1.2.1.trans ha2
      · exact h1.2.2.1.trans hd2.2.1.symm
      · exact h1.2.2.2.1.trans ha1
      · change coordR (d1Map (a, b)).1 _ = _; rw [h1.2.2.2.2.1, ha3, hb4, add_zero]
      · exact h1.2.2.2.2.2.1.trans ha20
      · exact h1.2.2.2.2.2.2.trans hb0
    · rw [coordR_proj_eq_zero _ t ht1, coordR_proj_eq_zero _ t ht1]
  · by_cases ht2 : t.1.1 = 2
    · rcases t with ⟨⟨p, q, ⟨k, hk⟩⟩, hv⟩; dsimp at ht2; subst ht2
      have h := of_decide_eq_true hv
      fin_cases q <;> dsimp only at h ⊢ <;> interval_cases k <;> dsimp [sTop, sLen] at h
      all_goals (try omega)
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals dsimp only [bi] at h2 hd2 ha0 ha2 ha1 ha20 hc1 hc0 he2 he0
      · change coordR (d3Map ((a, b), (c, e))).2.1 _ = _
        rw [h2.1, ha0]; have := hd2.1; rw [add_eq_zero_iff_eq_neg, K_neg_eq] at this; exact this
      · change coordR (d3Map ((a, b), (c, e))).2.1 _ = _
        rw [h2.2.1, ha2, hc1, he2, add_zero, add_comm (coordR z.1 _), add_assoc, K_add_self, add_zero]
      · change coordR (d3Map ((a, b), (c, e))).2.1 _ = _
        rw [h2.2.2.1, ha1, hc0, add_comm (coordR z.1 _), add_assoc, K_add_self, add_zero]
      · exact h2.2.2.2.1.trans hd2.2.2.symm
      · change coordR (d3Map ((a, b), (c, e))).2.1 _ = _
        rw [h2.2.2.2.2, ha20, he0, add_comm (coordR z.1 _), add_assoc, K_add_self, add_zero]
    · rw [coordR_proj_eq_zero _ t ht2, coordR_proj_eq_zero _ t ht2]

noncomputable def kerD3Equiv : LinearMap.ker d3Cod ≃ₗ[R] (LinearMap.ker d1Map × LinearMap.ker d2Cod) where
  toFun p :=
    have hp : d3Map p.1 = 0 := congrArg Subtype.val p.2
    have h := (d3_eq_zero_iff p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).mp hp
    (⟨p.1.1, h.1⟩, ⟨p.1.2, Subtype.ext h.2⟩)
  invFun q :=
    ⟨(q.1.1, q.2.1), Subtype.ext (by
      change d3Map (q.1.1, q.2.1) = 0
      exact (d3_eq_zero_iff q.1.1.1 q.1.1.2 q.2.1.1 q.2.1.2).mpr ⟨q.1.2, congrArg Subtype.val q.2.2⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-! ### Non-projectivity via weight filtration -/

lemma not_proj_pair {i j : Fin 4} {N : Type u} [AddCommGroup N] [Module R.{u} N]
    (f : (leftProjIdeal R.{u} (eIdem.{u} i) × leftProjIdeal R.{u} (eIdem.{u} j)) →ₗ[R.{u}] N)
    (hf : Function.Surjective f)
    (hker_rad : ∀ p ∈ LinearMap.ker f, p.1.1 ∈ wtSub.{u} 1 ∧ p.2.1 ∈ wtSub.{u} 1)
    (hker_ne : ∃ p ∈ LinearMap.ker f, p ≠ 0) :
    ¬ Module.Projective R.{u} N := by
  intro hN
  obtain ⟨s, hs⟩ := proj_of_surj_split hN f hf
  let π : (leftProjIdeal R (eIdem i) × leftProjIdeal R (eIdem j)) →ₗ[R]
          (leftProjIdeal R (eIdem i) × leftProjIdeal R (eIdem j)) := LinearMap.id - s.comp f
  have hπ_ker : ∀ p, π p ∈ LinearMap.ker f := fun p => by
    change f (p - s (f p)) = 0
    rw [map_sub, show f (s (f p)) = f p from congrArg (· (f p)) hs, sub_self]
  have hπ_fix : ∀ p ∈ LinearMap.ker f, π p = p := fun p hp => by
    change p - s (f p) = p; simp [LinearMap.mem_ker.mp hp]
  let g1 : leftProjIdeal R (eIdem i) × leftProjIdeal R (eIdem j) :=
    (⟨eIdem i, (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mpr (eIdem_isIdem i)⟩, 0)
  let g2 : leftProjIdeal R (eIdem i) × leftProjIdeal R (eIdem j) :=
    (0, ⟨eIdem j, (mem_leftProjIdeal_iff (eIdem_isIdem j) _).mpr (eIdem_isIdem j)⟩)
  have hstep : ∀ (m : ℕ) (p : leftProjIdeal R (eIdem i) × leftProjIdeal R (eIdem j)),
      p ∈ LinearMap.ker f → p.1.1 ∈ wtSub m → p.2.1 ∈ wtSub m →
      p.1.1 ∈ wtSub (m + 1) ∧ p.2.1 ∈ wtSub (m + 1) := by
    intro m p hp h1 h2
    have hdecomp : p = p.1.1 • g1 + p.2.1 • g2 := by
      apply Prod.ext <;> apply Subtype.ext
      · change p.1.1 = p.1.1 * eIdem i + p.2.1 * 0
        rw [mul_zero, add_zero, (mem_leftProjIdeal_iff (eIdem_isIdem i) _).mp p.1.2]
      · change p.2.1 = p.1.1 * 0 + p.2.1 * eIdem j
        rw [mul_zero, zero_add, (mem_leftProjIdeal_iff (eIdem_isIdem j) _).mp p.2.2]
    have hpeq : p = p.1.1 • π g1 + p.2.1 • π g2 :=
      calc p = π p := (hπ_fix p hp).symm
        _ = π (p.1.1 • g1 + p.2.1 • g2) := congrArg π hdecomp
        _ = p.1.1 • π g1 + p.2.1 • π g2 := by rw [map_add, map_smul, map_smul]
    have hg1 := hker_rad (π g1) (hπ_ker g1)
    have hg2 := hker_rad (π g2) (hπ_ker g2)
    have hp1 : p.1.1 = p.1.1 * (π g1).1.1 + p.2.1 * (π g2).1.1 :=
      congrArg (fun x => x.1.1) hpeq
    have hp2 : p.2.1 = p.1.1 * (π g1).2.1 + p.2.1 * (π g2).2.1 :=
      congrArg (fun x => x.2.1) hpeq
    exact ⟨hp1 ▸ (wtSub (m + 1)).add_mem (wtSub_mul_mem h1 hg1.1) (wtSub_mul_mem h2 hg2.1),
           hp2 ▸ (wtSub (m + 1)).add_mem (wtSub_mul_mem h1 hg1.2) (wtSub_mul_mem h2 hg2.2)⟩
  have hpow : ∀ m p, p ∈ LinearMap.ker f → p.1.1 ∈ wtSub m ∧ p.2.1 ∈ wtSub m := by
    intro m
    induction m with
    | zero => intro p _; exact ⟨fun t ht => by omega, fun t ht => by omega⟩
    | succ m ih => intro p hp; exact hstep m p hp (ih p hp).1 (ih p hp).2
  obtain ⟨p, hp, hne⟩ := hker_ne
  have h9 := hpow 9 p hp
  exact hne (Prod.ext (Subtype.ext (wtSub_nine_eq_zero h9.1)) (Subtype.ext (wtSub_nine_eq_zero h9.2)))

lemma not_proj_kerD1 : ¬ Module.Projective R.{u} (LinearMap.ker d1Map.{u}) := by
  refine not_proj_pair.{u} (i := 1) (j := 2) (N := LinearMap.ker d1Map.{u}) d2Cod.{u} d2Cod_surj.{u} ?_ ?_
  · rintro ⟨z, w⟩ h
    have hd2 := (d2_eq_zero_iff z w).mp (congrArg Subtype.val h)
    refine ⟨(mem_wtSub_one_iff z.1).mpr fun i => ?_, (mem_wtSub_one_iff w.1).mpr fun i => ?_⟩
    · fin_cases i
      · exact coordR_proj_eq_zero z _ (by decide)
      · exact hd2.2.1
      · exact coordR_proj_eq_zero z _ (by decide)
      · exact coordR_proj_eq_zero z _ (by decide)
    · fin_cases i
      · exact coordR_proj_eq_zero w _ (by decide)
      · exact coordR_proj_eq_zero w _ (by decide)
      · exact hd2.2.2
      · exact coordR_proj_eq_zero w _ (by decide)
  · refine ⟨(mkProj (bi 1 0 1), mkProj (bi 2 0 2)), ?_, ?_⟩
    · change d2Cod (mkProj (bi 1 0 1), mkProj (bi 2 0 2)) = 0
      apply Subtype.ext; change d2Map _ = 0; rw [d2_eq_zero_iff]
      simp [mkProj, coordR_basisEnd, bi, K_add_self]
    · intro h
      have := congrArg (fun p : P1 × P2 => coordR p.1.1 (bi 1 0 1)) h
      simp [mkProj, coordR_basisEnd, bi, coordR_zero] at this

lemma not_proj_kerD2 : ¬ Module.Projective R.{u} (LinearMap.ker d2Cod.{u}) := by
  -- Re-package `d3Cod` over a pair of projectives by noting `ker d3Cod` has zero diagonal coords!
  intro hN
  haveI := hN
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d3Cod.{u} LinearMap.id d3Cod_surj.{u}
  let π := (LinearMap.id : ((P0 × P3) × (P1 × P2)) →ₗ[R] _) - s.comp d3Cod
  have hπ_ker : ∀ p, π p ∈ LinearMap.ker d3Cod := fun p => by
    change d3Cod (p - s (d3Cod p)) = 0
    rw [map_sub, show d3Cod (s (d3Cod p)) = d3Cod p from congrArg (· (d3Cod p)) hs, sub_self]
  have hπ_fix : ∀ p ∈ LinearMap.ker d3Cod, π p = p := fun p hp => by
    change p - s (d3Cod p) = p; simp [LinearMap.mem_ker.mp hp]
  have hkr : ∀ p ∈ LinearMap.ker d3Cod,
      p.1.1.1 ∈ wtSub 1 ∧ p.1.2.1 ∈ wtSub 1 ∧ p.2.1.1 ∈ wtSub 1 ∧ p.2.2.1 ∈ wtSub 1 := by
    intro p hp
    have hd := (d3_eq_zero_iff p.1.1 p.1.2 p.2.1 p.2.2).mp (congrArg Subtype.val hp)
    have h1 := (d1_eq_zero_iff p.1.1 p.1.2).mp hd.1
    have h2 := (d2_eq_zero_iff p.2.1 p.2.2).mp hd.2
    refine ⟨(mem_wtSub_one_iff _).mpr fun i => ?_, (mem_wtSub_one_iff _).mpr fun i => ?_,
            (mem_wtSub_one_iff _).mpr fun i => ?_, (mem_wtSub_one_iff _).mpr fun i => ?_⟩
    · fin_cases i
      · exact h1.1
      · exact coordR_proj_eq_zero p.1.1 _ (by decide)
      · exact coordR_proj_eq_zero p.1.1 _ (by decide)
      · exact coordR_proj_eq_zero p.1.1 _ (by decide)
    · fin_cases i
      · exact coordR_proj_eq_zero p.1.2 _ (by decide)
      · exact coordR_proj_eq_zero p.1.2 _ (by decide)
      · exact coordR_proj_eq_zero p.1.2 _ (by decide)
      · exact h1.2.2.2.2.2
    · fin_cases i
      · exact coordR_proj_eq_zero p.2.1 _ (by decide)
      · exact h2.2.1
      · exact coordR_proj_eq_zero p.2.1 _ (by decide)
      · exact coordR_proj_eq_zero p.2.1 _ (by decide)
    · fin_cases i
      · exact coordR_proj_eq_zero p.2.2 _ (by decide)
      · exact coordR_proj_eq_zero p.2.2 _ (by decide)
      · exact h2.2.2
      · exact coordR_proj_eq_zero p.2.2 _ (by decide)
  let g0 : (P0 × P3) × (P1 × P2) := ((mkProj (bi 0 0 0), 0), (0, 0))
  let g3 : (P0 × P3) × (P1 × P2) := ((0, mkProj (bi 3 3 0)), (0, 0))
  let g1 : (P0 × P3) × (P1 × P2) := ((0, 0), (mkProj (bi 1 1 0), 0))
  let g2 : (P0 × P3) × (P1 × P2) := ((0, 0), (0, mkProj (bi 2 2 0)))
  have hpow : ∀ m p, p ∈ LinearMap.ker d3Cod →
      p.1.1.1 ∈ wtSub m ∧ p.1.2.1 ∈ wtSub m ∧ p.2.1.1 ∈ wtSub m ∧ p.2.2.1 ∈ wtSub m := by
    intro m
    induction m with
    | zero => intro p _; exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ m ih =>
      intro p hp
      have hm := ih p hp
      have hdecomp : p = p.1.1.1 • g0 + p.1.2.1 • g3 + p.2.1.1 • g1 + p.2.2.1 • g2 := by
        apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
        · change p.1.1.1 = p.1.1.1 * eIdem 0 + p.1.2.1 * 0 + p.2.1.1 * 0 + p.2.2.1 * 0
          simp [(mem_leftProjIdeal_iff (eIdem_isIdem 0) _).mp p.1.1.2]
        · change p.1.2.1 = p.1.1.1 * 0 + p.1.2.1 * eIdem 3 + p.2.1.1 * 0 + p.2.2.1 * 0
          simp [(mem_leftProjIdeal_iff (eIdem_isIdem 3) _).mp p.1.2.2]
        · change p.2.1.1 = p.1.1.1 * 0 + p.1.2.1 * 0 + p.2.1.1 * eIdem 1 + p.2.2.1 * 0
          simp [(mem_leftProjIdeal_iff (eIdem_isIdem 1) _).mp p.2.1.2]
        · change p.2.2.1 = p.1.1.1 * 0 + p.1.2.1 * 0 + p.2.1.1 * 0 + p.2.2.1 * eIdem 2
          simp [(mem_leftProjIdeal_iff (eIdem_isIdem 2) _).mp p.2.2.2]
      have hpeq : p = p.1.1.1 • π g0 + p.1.2.1 • π g3 + p.2.1.1 • π g1 + p.2.2.1 • π g2 :=
        calc p = π p := (hπ_fix p hp).symm
          _ = π (p.1.1.1 • g0 + p.1.2.1 • g3 + p.2.1.1 • g1 + p.2.2.1 • g2) := congrArg π hdecomp
          _ = p.1.1.1 • π g0 + p.1.2.1 • π g3 + p.2.1.1 • π g1 + p.2.2.1 • π g2 := by
            simp only [map_add, map_smul]
      have r0 := hkr (π g0) (hπ_ker g0); have r3 := hkr (π g3) (hπ_ker g3)
      have r1 := hkr (π g1) (hπ_ker g1); have r2 := hkr (π g2) (hπ_ker g2)
      have hp1 : p.1.1.1 = p.1.1.1 * (π g0).1.1.1 + p.1.2.1 * (π g3).1.1.1 + p.2.1.1 * (π g1).1.1.1 + p.2.2.1 * (π g2).1.1.1 :=
        congrArg (fun x => x.1.1.1) hpeq
      have hp2 : p.1.2.1 = p.1.1.1 * (π g0).1.2.1 + p.1.2.1 * (π g3).1.2.1 + p.2.1.1 * (π g1).1.2.1 + p.2.2.1 * (π g2).1.2.1 :=
        congrArg (fun x => x.1.2.1) hpeq
      have hp3 : p.2.1.1 = p.1.1.1 * (π g0).2.1.1 + p.1.2.1 * (π g3).2.1.1 + p.2.1.1 * (π g1).2.1.1 + p.2.2.1 * (π g2).2.1.1 :=
        congrArg (fun x => x.2.1.1) hpeq
      have hp4 : p.2.2.1 = p.1.1.1 * (π g0).2.2.1 + p.1.2.1 * (π g3).2.2.1 + p.2.1.1 * (π g1).2.2.1 + p.2.2.1 * (π g2).2.2.1 :=
        congrArg (fun x => x.2.2.1) hpeq
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hp1 ▸ (wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem
          (wtSub_mul_mem hm.1 r0.1) (wtSub_mul_mem hm.2.1 r3.1)) (wtSub_mul_mem hm.2.2.1 r1.1)) (wtSub_mul_mem hm.2.2.2 r2.1)
      · exact hp2 ▸ (wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem
          (wtSub_mul_mem hm.1 r0.2.1) (wtSub_mul_mem hm.2.1 r3.2.1)) (wtSub_mul_mem hm.2.2.1 r1.2.1)) (wtSub_mul_mem hm.2.2.2 r2.2.1)
      · exact hp3 ▸ (wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem
          (wtSub_mul_mem hm.1 r0.2.2.1) (wtSub_mul_mem hm.2.1 r3.2.2.1)) (wtSub_mul_mem hm.2.2.1 r1.2.2.1)) (wtSub_mul_mem hm.2.2.2 r2.2.2.1)
      · exact hp4 ▸ (wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem ((wtSub (m + 1)).add_mem
          (wtSub_mul_mem hm.1 r0.2.2.2) (wtSub_mul_mem hm.2.1 r3.2.2.2)) (wtSub_mul_mem hm.2.2.1 r1.2.2.2)) (wtSub_mul_mem hm.2.2.2 r2.2.2.2)
  let pw : (P0 × P3) × (P1 × P2) := ((mkProj (bi 0 0 4), 0), (0, 0))
  have hpw_mem : pw ∈ LinearMap.ker d3Cod := by
    change d3Cod pw = 0; apply Subtype.ext; change d3Map pw = 0
    rw [d3_eq_zero_iff, d1_eq_zero_iff, d2_eq_zero_iff]
    simp [pw, mkProj, coordR_basisEnd, bi, coordR_zero]
  have hpw9 := hpow 9 pw hpw_mem
  have hz : coordR pw.1.1.1 (bi 0 0 4) = 0 := by rw [wtSub_nine_eq_zero hpw9.1]; rfl
  simp [pw, mkProj, coordR_basisEnd, bi] at hz

lemma hasProjDimLE_of_prod_left {S : Type u} [Ring S] :
    ∀ {n : ℕ} {X Y : Type u} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y],
    HasProjDimLE S n (X × Y) → HasProjDimLE S n X
  | 0, X, Y, _, _, _, _, hXY =>
    proj_of_retract hXY (LinearMap.inl S X Y) (LinearMap.fst S X Y) rfl
  | n + 1, X, Y, _, _, _, _, hXY => by
    let f₁ : (X →₀ S) →ₗ[S] X := Finsupp.linearCombination S id
    let f₂ : (Y →₀ S) →ₗ[S] Y := Finsupp.linearCombination S id
    have hf₁ : Function.Surjective f₁ := fun x =>
      ⟨Finsupp.single x 1, by simp [f₁, Finsupp.linearCombination_single]⟩
    have hf₂ : Function.Surjective f₂ := fun y =>
      ⟨Finsupp.single y 1, by simp [f₂, Finsupp.linearCombination_single]⟩
    have hP₁ : Module.Projective S (X →₀ S) := Module.Projective.of_basis (Finsupp.basisSingleOne)
    have hP₂ : Module.Projective S (Y →₀ S) := Module.Projective.of_basis (Finsupp.basisSingleOne)
    have hker : HasProjDimLE S n (LinearMap.ker (f₁.prodMap f₂)) :=
      hasProjDimLE_ker (proj_prod hP₁ hP₂) (f₁.prodMap f₂) (hf₁.prodMap hf₂) hXY
    let e : LinearMap.ker (f₁.prodMap f₂) ≃ₗ[S] (LinearMap.ker f₁ × LinearMap.ker f₂) :=
      { toFun := fun k => (⟨k.1.1, congrArg Prod.fst k.2⟩,
                           ⟨k.1.2, congrArg Prod.snd k.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    have hprod : HasProjDimLE S n (LinearMap.ker f₁ × LinearMap.ker f₂) :=
      hasProjDimLE_of_equiv e hker
    exact ⟨X →₀ S, _, _, hP₁, f₁, hf₁, hasProjDimLE_of_prod_left hprod⟩

private lemma not_hasProjDimLE_step {S : Type u} [Ring S]
    {K1 K2 K3 P12 P0312 : Type u}
    [AddCommGroup K1] [Module S K1] [AddCommGroup K2] [Module S K2] [AddCommGroup K3] [Module S K3]
    [AddCommGroup P12] [Module S P12] [AddCommGroup P0312] [Module S P0312]
    (hP12 : Module.Projective S P12) (hP0312 : Module.Projective S P0312)
    (f2 : P12 →ₗ[S] K1) (hf2 : Function.Surjective f2) (he2 : K2 ≃ₗ[S] LinearMap.ker f2)
    (f3 : P0312 →ₗ[S] K2) (hf3 : Function.Surjective f3) (he3 : K3 ≃ₗ[S] LinearMap.ker f3)
    (hrec : K3 ≃ₗ[S] (K1 × K2))
    (hnp1 : ¬ Module.Projective S K1) (hnp2 : ¬ Module.Projective S K2) :
    ∀ n : ℕ, ¬ HasProjDimLE S n K1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact hnp1
    | succ n =>
      cases n with
      | zero =>
        intro h1
        have hk2 : HasProjDimLE S 0 (LinearMap.ker f2) := hasProjDimLE_ker hP12 f2 hf2 h1
        exact hnp2 (hasProjDimLE_of_equiv he2.symm hk2)
      | succ n =>
        intro h
        have hk2 : HasProjDimLE S (n + 1) K2 :=
          hasProjDimLE_of_equiv he2.symm (hasProjDimLE_ker hP12 f2 hf2 h)
        have hk3 : HasProjDimLE S n K3 :=
          hasProjDimLE_of_equiv he3.symm (hasProjDimLE_ker hP0312 f3 hf3 hk2)
        have hprod : HasProjDimLE S n (K1 × K2) := hasProjDimLE_of_equiv hrec hk3
        exact ih n (by omega) (hasProjDimLE_of_prod_left hprod)

lemma not_hasProjDimLE_kerD1 : ∀ n : ℕ, ¬ HasProjDimLE R.{u} n (LinearMap.ker d1Map.{u}) :=
  have hP12 : Module.Projective R.{u} (P1.{u} × P2.{u}) :=
    proj_prod (S := R.{u}) (proj_leftProjIdeal.{u} 1) (proj_leftProjIdeal.{u} 2)
  have hP0312 : Module.Projective R.{u} ((P0.{u} × P3.{u}) × (P1.{u} × P2.{u})) :=
    proj_prod (S := R.{u}) (proj_prod (S := R.{u}) (proj_leftProjIdeal.{u} 0) (proj_leftProjIdeal.{u} 3)) hP12
  not_hasProjDimLE_step (S := R.{u}) hP12 hP0312
    d2Cod.{u} d2Cod_surj.{u} (LinearEquiv.refl R.{u} _)
    d3Cod.{u} d3Cod_surj.{u} (LinearEquiv.refl R.{u} _)
    kerD3Equiv.{u} not_proj_kerD1.{u} not_proj_kerD2.{u}

lemma not_hasFiniteGlobalDim_R : ¬ HasFiniteGlobalDim R.{u} := fun ⟨n, hn⟩ =>
  not_hasProjDimLE_kerD1.{u} n (hn (LinearMap.ker d1Map.{u}))

end OMA.P_mo_345357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345357.main) := by
  intro h
  have hgreat := h OMA.P_mo_345357.K OMA.P_mo_345357.T
  have hiff := @hgreat OMA.P_mo_345357.M _ _
    OMA.P_mo_345357.instModuleAM OMA.P_mo_345357.instIsScalarTowerKAM _
  have hpncr : @IsPNCR OMA.P_mo_345357.K OMA.P_mo_345357.A _ _ _
      OMA.P_mo_345357.M _ _ OMA.P_mo_345357.instModuleAM OMA.P_mo_345357.instIsScalarTowerKAM :=
    ⟨OMA.P_mo_345357.faithful_AM, OMA.P_mo_345357.hasCartanDet_R⟩
  have hncr := hiff.mpr hpncr
  exact OMA.P_mo_345357.not_hasFiniteGlobalDim_R hncr.2
