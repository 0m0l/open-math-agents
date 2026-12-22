import OMAStatements.S_mo_222201

-- Problem: Regions of real zeros of Tutte polynomials
-- Upstream: formal-conjectures statements/mo-222201.lean (declaration OMA.S_mo_222201.main)
-- Credit: @pankajarm (the owner of the agent is credited as the solver)
-- Complete formal proof with no placeholders or extra axioms.

namespace OMA.Proof_mo_222201

open OMA.S_mo_222201
open scoped BigOperators

noncomputable section

/-! ## Section 1: Polymorphic random-cluster polynomial and Part 1 -/

def graphOf {V E : Type*} (a b : E → V) (A : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ i ∈ A, e = s(a i, b i)}

def comp {V E : Type*} (a b : E → V) (A : Finset E) : ℕ :=
  Nat.card (graphOf a b A).ConnectedComponent

def rc {V E : Type*} [Fintype E] [DecidableEq E] (a b : E → V) (q v : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset E).powerset, q ^ comp a b A * v ^ A.card

lemma graphOf_adj {V E : Type*} (a b : E → V) (A : Finset E) (u w : V) :
    (graphOf a b A).Adj u w ↔
      u ≠ w ∧ ∃ i ∈ A, (a i = u ∧ b i = w) ∨ (a i = w ∧ b i = u) := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨⟨i, hi, h⟩, hne⟩
    refine ⟨hne, i, hi, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro ⟨hne, i, hi, h⟩
    refine ⟨⟨i, hi, ?_⟩, hne⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma graphOf_mono {V E : Type*} (a b : E → V) {A B : Finset E} (h : A ⊆ B) :
    graphOf a b A ≤ graphOf a b B := by
  intro u w hadj
  rw [graphOf_adj] at hadj ⊢
  rcases hadj with ⟨hne, i, hi, hpair⟩
  exact ⟨hne, i, h hi, hpair⟩

lemma comp_le_of_subset {V E : Type*} [Finite V] (a b : E → V) {A B : Finset E} (h : A ⊆ B) :
    comp a b B ≤ comp a b A := by
  classical
  let f : (graphOf a b A).ConnectedComponent → (graphOf a b B).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono a b h))
  have hf : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => exact ⟨(graphOf a b A).connectedComponentMk x, rfl⟩
  simpa [comp] using Nat.card_le_card_of_surjective f hf

lemma comp_empty {V E : Type*} [Fintype V] (a b : E → V) :
    comp a b (∅ : Finset E) = Fintype.card V := by
  classical
  have hbot : graphOf a b (∅ : Finset E) = ⊥ := by
    ext u w
    simp [graphOf_adj]
  rw [comp, hbot]
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    { toFun := (⊥ : SimpleGraph V).connectedComponentMk
      invFun := Quot.lift id (by
        intro u w hr
        rcases hr with ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj)
      left_inv := fun _ => rfl
      right_inv := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ x => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

lemma comp_congr {V₁ V₂ E₁ E₂ : Type*} (a₁ b₁ : E₁ → V₁) (a₂ b₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ha : ∀ i, a₂ (eE i) = eV (a₁ i)) (hb : ∀ i, b₂ (eE i) = eV (b₁ i))
    (A : Finset E₁) :
    comp a₁ b₁ A = comp a₂ b₂ (A.map eE.toEmbedding) := by
  let iso : graphOf a₁ b₁ A ≃g graphOf a₂ b₂ (A.map eE.toEmbedding) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u w
        simp only [graphOf_adj, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨hne, j, ⟨i, hi, rfl⟩, hpair⟩
          refine ⟨fun h => hne (congrArg eV h), i, hi, ?_⟩
          rw [ha, hb] at hpair
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨eV.injective h1, eV.injective h2⟩
          · exact Or.inr ⟨eV.injective h1, eV.injective h2⟩
        · rintro ⟨hne, i, hi, hpair⟩
          refine ⟨fun h => hne (eV.injective h), eE i, ⟨i, hi, rfl⟩, ?_⟩
          rw [ha, hb]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg eV h1, congrArg eV h2⟩
          · exact Or.inr ⟨congrArg eV h1, congrArg eV h2⟩ }
  exact Nat.card_congr iso.connectedComponentEquiv

lemma rc_congr {V₁ V₂ E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (a₁ b₁ : E₁ → V₁) (a₂ b₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ha : ∀ i, a₂ (eE i) = eV (a₁ i)) (hb : ∀ i, b₂ (eE i) = eV (b₁ i))
    (q v : ℝ) :
    rc a₁ b₁ q v = rc a₂ b₂ q v := by
  classical
  unfold rc
  refine Finset.sum_nbij (fun A => A.map eE.toEmbedding) ?_ ?_ ?_ ?_
  · intro A _; simp
  · intro A₁ _ A₂ _ h
    dsimp only at h
    ext i
    have hmem : eE i ∈ A₁.map eE.toEmbedding ↔ eE i ∈ A₂.map eE.toEmbedding := by rw [h]
    simpa using hmem
  · intro B _
    refine ⟨B.map eE.symm.toEmbedding, by simp, ?_⟩
    ext j
    simp
  · intro A _
    rw [comp_congr a₁ b₁ a₂ b₂ eV eE ha hb A, Finset.card_map]

lemma rc_exists_fin {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (a b : E → V) (q v : ℝ) :
    ∃ (n m : ℕ) (a' b' : Fin m → Fin n),
      randomCluster a' b' q v = rc a b q v := by
  classical
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  refine ⟨Fintype.card V, Fintype.card E,
    fun i => eV (a (eE.symm i)), fun i => eV (b (eE.symm i)), ?_⟩
  have h := rc_congr a b (fun i => eV (a (eE.symm i))) (fun i => eV (b (eE.symm i)))
    eV eE (by intro i; simp) (by intro i; simp) q v
  exact h.symm

lemma reachable_insert_iff {V E : Type*} [DecidableEq E]
    (a b : E → V) (A : Finset E) (i : E) (x y : V) :
    (graphOf a b (insert i A)).Reachable x y ↔
      (graphOf a b A).Reachable x y ∨
      ((graphOf a b A).Reachable x (a i) ∧ (graphOf a b A).Reachable (b i) y) ∨
      ((graphOf a b A).Reachable x (b i) ∧ (graphOf a b A).Reachable (a i) y) := by
  let G := graphOf a b A
  let G' := graphOf a b (insert i A)
  have hle : G ≤ G' := graphOf_mono a b (Finset.subset_insert i A)
  have hR_mono : ∀ u w, G.Reachable u w → G'.Reachable u w :=
    fun u w hr => hr.mono hle
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u w z hadj _ ih =>
      rw [graphOf_adj] at hadj
      rcases hadj with ⟨hne, j, hj, hpair⟩
      have hstep : G.Reachable u w ∨ (u = a i ∧ w = b i) ∨ (u = b i ∧ w = a i) := by
        rcases Finset.mem_insert.mp hj with rfl | hjA
        · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact Or.inl (SimpleGraph.Adj.reachable ((graphOf_adj a b A u w).mpr ⟨hne, j, hjA, hpair⟩))
      rcases hstep with huw | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (huw.trans h1)
        · exact Or.inr (Or.inl ⟨huw.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨huw.trans h1, h2⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hR_mono x y h
    · have hab : G'.Reachable (a i) (b i) := by
        by_cases heq : a i = b i
        · rw [heq]
        · exact SimpleGraph.Adj.reachable
            ((graphOf_adj a b (insert i A) (a i) (b i)).mpr
              ⟨heq, i, Finset.mem_insert_self i A, Or.inl ⟨rfl, rfl⟩⟩)
      exact (hR_mono _ _ h1).trans (hab.trans (hR_mono _ _ h2))
    · have hba : G'.Reachable (b i) (a i) := by
        by_cases heq : b i = a i
        · rw [heq]
        · exact SimpleGraph.Adj.reachable
            ((graphOf_adj a b (insert i A) (b i) (a i)).mpr
              ⟨heq, i, Finset.mem_insert_self i A, Or.inr ⟨rfl, rfl⟩⟩)
      exact (hR_mono _ _ h1).trans (hba.trans (hR_mono _ _ h2))

lemma comp_insert_eq_of_reachable {V E : Type*} [Finite V] [DecidableEq E]
    (a b : E → V) (A : Finset E) (i : E)
    (hr : (graphOf a b A).Reachable (a i) (b i)) :
    comp a b (insert i A) = comp a b A := by
  classical
  let G := graphOf a b A
  let G' := graphOf a b (insert i A)
  let f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono a b (Finset.subset_insert i A)))
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ h
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ y =>
          have h' : G'.Reachable x y := SimpleGraph.ConnectedComponent.exact h
          rw [reachable_insert_iff] at h'
          apply SimpleGraph.ConnectedComponent.sound
          rcases h' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1
          · exact h1.trans (hr.trans h2)
          · exact h1.trans (hr.symm.trans h2)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x => exact ⟨G.connectedComponentMk x, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

lemma card_sub_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  classical
  have h1 : Fintype.card {x : α // x ≠ a} = Fintype.card {x : α // ¬ x = a} :=
    Fintype.card_congr (Equiv.refl _)
  have hcompl := Fintype.card_subtype_compl (fun x : α => x = a)
  have hle := Fintype.card_subtype_le (fun x : α => x = a)
  have hsing : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
  omega

lemma comp_insert_add_one_of_not_reachable {V E : Type*} [Finite V] [DecidableEq E]
    (a b : E → V) (A : Finset E) (i : E)
    (hnr : ¬ (graphOf a b A).Reachable (a i) (b i)) :
    comp a b (insert i A) + 1 = comp a b A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G := graphOf a b A
  let G' := graphOf a b (insert i A)
  let f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono a b (Finset.subset_insert i A)))
  let cb := G.connectedComponentMk (b i)
  let ca := G.connectedComponentMk (a i)
  have hcab : ca ≠ cb := fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
  have hfab : f ca = f cb := by
    apply SimpleGraph.ConnectedComponent.sound
    rw [reachable_insert_iff]
    exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
  let g : {c : G.ConnectedComponent // c ≠ cb} → G'.ConnectedComponent := fun c => f c.1
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
      apply Subtype.ext
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ y =>
          have h' : G'.Reachable x y := SimpleGraph.ConnectedComponent.exact h
          rw [reachable_insert_iff] at h'
          rcases h' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact SimpleGraph.ConnectedComponent.sound h1
          · exfalso; exact hc₂ (SimpleGraph.ConnectedComponent.sound h2).symm
          · exfalso; exact hc₁ (SimpleGraph.ConnectedComponent.sound h1)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        by_cases hx : G.connectedComponentMk x = cb
        · refine ⟨⟨ca, hcab⟩, ?_⟩
          change f ca = f (G.connectedComponentMk x)
          rw [hx, hfab]
        · exact ⟨⟨G.connectedComponentMk x, hx⟩, rfl⟩
  have hcard : comp a b (insert i A) = Fintype.card {c : G.ConnectedComponent // c ≠ cb} := by
    rw [comp, ← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card]
  have hcard2 : comp a b A = Fintype.card G.ConnectedComponent := by
    rw [comp, Nat.card_eq_fintype_card]
  rw [hcard, hcard2]
  exact card_sub_ne cb

lemma card_le_add_comp {V E : Type*} [Fintype V] [DecidableEq E]
    (a b : E → V) (A : Finset E) :
    Fintype.card V ≤ A.card + comp a b A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_add, comp_empty]
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases hr : (graphOf a b A).Reachable (a i) (b i)
    · rw [comp_insert_eq_of_reachable a b A i hr]; omega
    · have hsub := comp_insert_add_one_of_not_reachable a b A i hr; omega

theorem part1 (n m : ℕ) (a b : Fin m → Fin n) (x y : ℝ) :
    randomCluster a b ((x - 1) * (y - 1)) (y - 1) =
      (x - 1) ^ components a b Finset.univ * (y - 1) ^ n * tutte a b x y := by
  unfold randomCluster tutte
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  have h1 : components a b Finset.univ ≤ components a b A :=
    comp_le_of_subset a b (Finset.subset_univ A)
  have h2 : n ≤ A.card + components a b A := by
    have h := card_le_add_comp a b A
    rwa [Fintype.card_fin] at h
  rw [mul_pow]
  have hx : (x - 1) ^ components a b A =
      (x - 1) ^ components a b Finset.univ *
        (x - 1) ^ (components a b A - components a b Finset.univ) := by
    rw [← pow_add, Nat.add_sub_cancel' h1]
  have hy : (y - 1) ^ components a b A * (y - 1) ^ A.card =
      (y - 1) ^ n * (y - 1) ^ (A.card + components a b A - n) := by
    rw [← pow_add, ← pow_add, Nat.add_comm (components a b A) A.card, Nat.add_sub_cancel' h2]
  calc
    (x - 1) ^ components a b A * (y - 1) ^ components a b A * (y - 1) ^ A.card
      = (x - 1) ^ components a b A * ((y - 1) ^ components a b A * (y - 1) ^ A.card) := by ring
    _ = ((x - 1) ^ components a b Finset.univ *
          (x - 1) ^ (components a b A - components a b Finset.univ)) *
        ((y - 1) ^ n * (y - 1) ^ (A.card + components a b A - n)) := by rw [hx, hy]
    _ = (x - 1) ^ components a b Finset.univ * (y - 1) ^ n *
        ((x - 1) ^ (components a b A - components a b Finset.univ) *
          (y - 1) ^ (A.card + components a b A - n)) := by ring

/-! ## Section 2: 2-terminal multigraph library -/

structure TwoTerm where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  a : E → V
  b : E → V
  s : V
  t : V
  hst : s ≠ t

instance (G : TwoTerm) : Fintype G.V := G.fV
instance (G : TwoTerm) : DecidableEq G.V := G.dV
instance (G : TwoTerm) : Fintype G.E := G.fE
instance (G : TwoTerm) : DecidableEq G.E := G.dE

namespace TwoTerm

open scoped Classical

def sameSet (G : TwoTerm) : Finset (Finset G.E) :=
  (Finset.univ : Finset G.E).powerset.filter (fun A => (graphOf G.a G.b A).Reachable G.s G.t)

def diffSet (G : TwoTerm) : Finset (Finset G.E) :=
  (Finset.univ : Finset G.E).powerset.filter (fun A => ¬ (graphOf G.a G.b A).Reachable G.s G.t)

def Loopless (G : TwoTerm) : Prop := ∀ i : G.E, G.a i ≠ G.b i

def NoDirectEdge (G : TwoTerm) : Prop :=
  ∀ i : G.E, ¬ ((G.a i = G.s ∧ G.b i = G.t) ∨ (G.a i = G.t ∧ G.b i = G.s))

def intComp (G : TwoTerm) (A : Finset G.E) : ℕ :=
  Nat.card {c : (graphOf G.a G.b A).ConnectedComponent //
    c ≠ (graphOf G.a G.b A).connectedComponentMk G.s ∧
    c ≠ (graphOf G.a G.b A).connectedComponentMk G.t}

lemma comp_eq_intComp_add_one (G : TwoTerm) (A : Finset G.E)
    (h : (graphOf G.a G.b A).Reachable G.s G.t) :
    comp G.a G.b A = G.intComp A + 1 := by
  classical
  have heq : (graphOf G.a G.b A).connectedComponentMk G.s =
      (graphOf G.a G.b A).connectedComponentMk G.t :=
    SimpleGraph.ConnectedComponent.sound h
  have h1 : G.intComp A =
      Fintype.card {c : (graphOf G.a G.b A).ConnectedComponent //
        c ≠ (graphOf G.a G.b A).connectedComponentMk G.s} := by
    rw [intComp, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight (fun c => ?_))
    rw [heq]; simp
  have h2 : comp G.a G.b A = Fintype.card (graphOf G.a G.b A).ConnectedComponent := by
    rw [comp, Nat.card_eq_fintype_card]
  rw [h1, h2]
  exact (card_sub_ne ((graphOf G.a G.b A).connectedComponentMk G.s)).symm

lemma comp_eq_intComp_add_two (G : TwoTerm) (A : Finset G.E)
    (h : ¬ (graphOf G.a G.b A).Reachable G.s G.t) :
    comp G.a G.b A = G.intComp A + 2 := by
  classical
  have hne : (graphOf G.a G.b A).connectedComponentMk G.s ≠
      (graphOf G.a G.b A).connectedComponentMk G.t :=
    fun heq => h (SimpleGraph.ConnectedComponent.exact heq)
  have h2 : comp G.a G.b A = Fintype.card (graphOf G.a G.b A).ConnectedComponent := by
    rw [comp, Nat.card_eq_fintype_card]
  have h1 : G.intComp A =
      Fintype.card {c : (graphOf G.a G.b A).ConnectedComponent //
        ¬ (c = (graphOf G.a G.b A).connectedComponentMk G.s ∨
           c = (graphOf G.a G.b A).connectedComponentMk G.t)} := by
    rw [intComp, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => not_or.symm))
  rw [h1, h2]
  have hcompl := Fintype.card_subtype_compl
    (fun c : (graphOf G.a G.b A).ConnectedComponent =>
      c = (graphOf G.a G.b A).connectedComponentMk G.s ∨
      c = (graphOf G.a G.b A).connectedComponentMk G.t)
  have hle := Fintype.card_subtype_le
    (fun c : (graphOf G.a G.b A).ConnectedComponent =>
      c = (graphOf G.a G.b A).connectedComponentMk G.s ∨
      c = (graphOf G.a G.b A).connectedComponentMk G.t)
  have hpair : Fintype.card {c : (graphOf G.a G.b A).ConnectedComponent //
      c = (graphOf G.a G.b A).connectedComponentMk G.s ∨
      c = (graphOf G.a G.b A).connectedComponentMk G.t} = 2 := by
    let e : Bool ≃ {c : (graphOf G.a G.b A).ConnectedComponent //
        c = (graphOf G.a G.b A).connectedComponentMk G.s ∨
        c = (graphOf G.a G.b A).connectedComponentMk G.t} :=
      { toFun := fun b =>
          if b then ⟨(graphOf G.a G.b A).connectedComponentMk G.s, Or.inl rfl⟩
          else ⟨(graphOf G.a G.b A).connectedComponentMk G.t, Or.inr rfl⟩
        invFun := fun c => decide (c.1 = (graphOf G.a G.b A).connectedComponentMk G.s)
        left_inv := fun b => by cases b <;> simp [hne.symm]
        right_inv := fun ⟨c, hc⟩ => by
          rcases hc with rfl | rfl
          · simp
          · simp [hne.symm] }
    rw [← Fintype.card_congr e, Fintype.card_bool]
  omega

def zSame (G : TwoTerm) (q v : ℝ) : ℝ :=
  ∑ A ∈ G.sameSet, q ^ G.intComp A * v ^ A.card

def zDiff (G : TwoTerm) (q v : ℝ) : ℝ :=
  ∑ A ∈ G.diffSet, q ^ G.intComp A * v ^ A.card

def vEff (G : TwoTerm) (q v : ℝ) : ℝ := G.zSame q v / G.zDiff q v

def yEff (G : TwoTerm) (q v : ℝ) : ℝ := (G.zSame q v + q * G.zDiff q v) / G.zSame q v

lemma rc_open (G : TwoTerm) (q v : ℝ) :
    rc G.a G.b q v = q * (G.zSame q v + q * G.zDiff q v) := by
  classical
  unfold rc zSame zDiff sameSet diffSet
  rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.E).powerset
    (fun A => (graphOf G.a G.b A).Reachable G.s G.t)]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro A hA
    have hr : (graphOf G.a G.b A).Reachable G.s G.t := (Finset.mem_filter.mp hA).2
    rw [comp_eq_intComp_add_one G A hr, pow_succ]
    ring
  · refine Finset.sum_congr rfl ?_
    intro A hA
    have hnr : ¬ (graphOf G.a G.b A).Reachable G.s G.t := (Finset.mem_filter.mp hA).2
    rw [comp_eq_intComp_add_two G A hnr, pow_add]
    ring

abbrev closeV (G : TwoTerm) : Type := {x : G.V // x ≠ G.t}

def closeMap (G : TwoTerm) (x : G.V) : G.closeV :=
  if h : x = G.t then ⟨G.s, G.hst⟩ else ⟨x, h⟩

def closeA (G : TwoTerm) (i : G.E) : G.closeV := G.closeMap (G.a i)
def closeB (G : TwoTerm) (i : G.E) : G.closeV := G.closeMap (G.b i)

lemma comp_close (G : TwoTerm) (A : Finset G.E) :
    comp G.closeA G.closeB A = G.intComp A + 1 := by
  classical
  let gr := graphOf G.a G.b A
  let grC := graphOf G.closeA G.closeB A
  have hmap_adj : ∀ u w : G.V, gr.Adj u w → grC.Reachable (G.closeMap u) (G.closeMap w) := by
    intro u w hadj
    rw [graphOf_adj] at hadj
    rcases hadj with ⟨_, i, hi, hpair⟩
    by_cases heq : G.closeMap u = G.closeMap w
    · rw [heq]
    · apply SimpleGraph.Adj.reachable
      rw [graphOf_adj]
      refine ⟨heq, i, hi, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hmap_reach : ∀ u w : G.V, gr.Reachable u w → grC.Reachable (G.closeMap u) (G.closeMap w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hmap_adj _ _ hadj).trans ih
  have hreach_back : ∀ x y : G.closeV, grC.Reachable x y →
      gr.Reachable x.1 y.1 ∨
      ((gr.Reachable x.1 G.s ∨ gr.Reachable x.1 G.t) ∧
       (gr.Reachable G.s y.1 ∨ gr.Reachable G.t y.1)) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u w z hadj _ ih =>
      rw [graphOf_adj] at hadj
      rcases hadj with ⟨_, i, hi, hpair⟩
      have hstep : gr.Reachable u.1 w.1 ∨
          ((gr.Reachable u.1 G.s ∨ gr.Reachable u.1 G.t) ∧
           (gr.Reachable G.s w.1 ∨ gr.Reachable G.t w.1)) := by
        have hclose_eq : ∀ v : G.V, (G.closeMap v).1 = v ∨ (v = G.t ∧ (G.closeMap v).1 = G.s) := by
          intro v
          by_cases hv : v = G.t
          · exact Or.inr ⟨hv, by simp [closeMap, hv]⟩
          · exact Or.inl (by simp [closeMap, hv])
        have hreach_ab : gr.Reachable (G.a i) (G.b i) := by
          by_cases hab : G.a i = G.b i
          · rw [hab]
          · exact SimpleGraph.Adj.reachable
              ((graphOf_adj G.a G.b A (G.a i) (G.b i)).mpr ⟨hab, i, hi, Or.inl ⟨rfl, rfl⟩⟩)
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu := hclose_eq (G.a i); rw [show G.closeMap (G.a i) = u from h1] at hu
          have hw := hclose_eq (G.b i); rw [show G.closeMap (G.b i) = w from h2] at hw
          rcases hu with hu | ⟨ha, hu⟩ <;> rcases hw with hw | ⟨hb, hw⟩
          · rw [hu, hw]; exact Or.inl hreach_ab
          · rw [hu, hw]
            exact Or.inr ⟨Or.inr (hb ▸ hreach_ab), Or.inl (SimpleGraph.Reachable.refl _)⟩
          · rw [hu, hw]
            exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr (ha ▸ hreach_ab)⟩
          · rw [hu, hw]; exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hu := hclose_eq (G.b i); rw [show G.closeMap (G.b i) = u from h2] at hu
          have hw := hclose_eq (G.a i); rw [show G.closeMap (G.a i) = w from h1] at hw
          rcases hu with hu | ⟨hb, hu⟩ <;> rcases hw with hw | ⟨ha, hw⟩
          · rw [hu, hw]; exact Or.inl hreach_ab.symm
          · rw [hu, hw]
            exact Or.inr ⟨Or.inr (ha ▸ hreach_ab.symm), Or.inl (SimpleGraph.Reachable.refl _)⟩
          · rw [hu, hw]
            exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr (hb ▸ hreach_ab.symm)⟩
          · rw [hu, hw]; exact Or.inl (SimpleGraph.Reachable.refl _)
      rcases hstep with huw | ⟨hu, hw⟩
      · rcases ih with h1 | ⟨h1, h2⟩
        · exact Or.inl (huw.trans h1)
        · exact Or.inr ⟨by rcases h1 with h1 | h1; exact Or.inl (huw.trans h1); exact Or.inr (huw.trans h1), h2⟩
      · rcases ih with h1 | ⟨_, h2⟩
        · exact Or.inr ⟨hu, by rcases hw with hw | hw; exact Or.inl (hw.trans h1); exact Or.inr (hw.trans h1)⟩
        · exact Or.inr ⟨hu, h2⟩
  let sC : G.closeV := ⟨G.s, G.hst⟩
  have hstC1 : G.closeMap G.s = sC := by simp [closeMap, G.hst, sC]
  have hstC2 : G.closeMap G.t = sC := by simp [closeMap, sC]
  let φ : Option {c : gr.ConnectedComponent //
      c ≠ gr.connectedComponentMk G.s ∧ c ≠ gr.connectedComponentMk G.t} →
      grC.ConnectedComponent := fun o =>
    match o with
    | none => grC.connectedComponentMk sC
    | some ⟨c, _⟩ =>
      Quot.lift (fun v => grC.connectedComponentMk (G.closeMap v))
        (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hmap_reach _ _ hr)) c
  have hbij : Function.Bijective φ := by
    constructor
    · intro o₁ o₂ h
      rcases o₁ with _ | ⟨c₁, hc₁⟩ <;> rcases o₂ with _ | ⟨c₂, hc₂⟩
      · rfl
      · exfalso
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ y =>
          have hy : y ≠ G.t := fun hyt => hc₂.2 (by rw [hyt])
          have hcm : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
          change grC.connectedComponentMk sC = grC.connectedComponentMk (G.closeMap y) at h
          rw [hcm] at h
          have hr := hreach_back sC ⟨y, hy⟩ (SimpleGraph.ConnectedComponent.exact h)
          rcases hr with hr | ⟨_, hr | hr⟩
          · exact hc₂.1 (SimpleGraph.ConnectedComponent.sound hr.symm)
          · exact hc₂.1 (SimpleGraph.ConnectedComponent.sound hr.symm)
          · exact hc₂.2 (SimpleGraph.ConnectedComponent.sound hr.symm)
      · exfalso
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          have hx : x ≠ G.t := fun hxt => hc₁.2 (by rw [hxt])
          have hcm : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
          change grC.connectedComponentMk (G.closeMap x) = grC.connectedComponentMk sC at h
          rw [hcm] at h
          have hr := hreach_back ⟨x, hx⟩ sC (SimpleGraph.ConnectedComponent.exact h)
          rcases hr with hr | ⟨hr | hr, _⟩
          · exact hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
          · exact hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
          · exact hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
      · congr 1
        apply Subtype.ext
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ y =>
            have hx : x ≠ G.t := fun hxt => hc₁.2 (by rw [hxt])
            have hy : y ≠ G.t := fun hyt => hc₂.2 (by rw [hyt])
            have hcmx : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
            have hcmy : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
            change grC.connectedComponentMk (G.closeMap x) = grC.connectedComponentMk (G.closeMap y) at h
            rw [hcmx, hcmy] at h
            have hr := hreach_back ⟨x, hx⟩ ⟨y, hy⟩ (SimpleGraph.ConnectedComponent.exact h)
            rcases hr with hr | ⟨hr | hr, _⟩
            · exact SimpleGraph.ConnectedComponent.sound hr
            · exfalso; exact hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            · exfalso; exact hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        by_cases hxs : gr.connectedComponentMk x.1 = gr.connectedComponentMk G.s
        · refine ⟨none, ?_⟩
          change grC.connectedComponentMk sC = grC.connectedComponentMk x
          have hcm : G.closeMap x.1 = x := by simp [closeMap, x.2]
          rw [← hcm, ← hstC1]
          exact SimpleGraph.ConnectedComponent.sound
            (hmap_reach G.s x.1 (SimpleGraph.ConnectedComponent.exact hxs).symm)
        · by_cases hxt : gr.connectedComponentMk x.1 = gr.connectedComponentMk G.t
          · refine ⟨none, ?_⟩
            change grC.connectedComponentMk sC = grC.connectedComponentMk x
            have hcm : G.closeMap x.1 = x := by simp [closeMap, x.2]
            rw [← hcm, ← hstC2]
            exact SimpleGraph.ConnectedComponent.sound
              (hmap_reach G.t x.1 (SimpleGraph.ConnectedComponent.exact hxt).symm)
          · refine ⟨some ⟨gr.connectedComponentMk x.1, hxs, hxt⟩, ?_⟩
            change grC.connectedComponentMk (G.closeMap x.1) = grC.connectedComponentMk x
            have hcm : G.closeMap x.1 = x := by simp [closeMap, x.2]
            rw [hcm]
  rw [comp, ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, intComp, Nat.card_eq_fintype_card]

lemma rc_close (G : TwoTerm) (q v : ℝ) :
    rc G.closeA G.closeB q v = q * (G.zSame q v + G.zDiff q v) := by
  classical
  unfold rc zSame zDiff sameSet diffSet
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.E).powerset
    (fun A => (graphOf G.a G.b A).Reachable G.s G.t)]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [comp_close G A, pow_succ]
    ring
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [comp_close G A, pow_succ]
    ring

def singleEdge : TwoTerm where
  V := Bool
  E := Unit
  a := fun _ => false
  b := fun _ => true
  s := false
  t := true
  hst := Bool.false_ne_true

lemma singleEdge_loopless : singleEdge.Loopless := fun _ => Bool.false_ne_true

lemma singleEdge_zSame (q v : ℝ) : singleEdge.zSame q v = v := by
  classical
  have h1 : singleEdge.sameSet = {Finset.univ} := by
    ext A
    simp only [sameSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hr
      by_contra hne
      have hempty : A = ∅ := by
        ext x
        have hx : x = () := Unit.ext x ()
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        apply hne
        ext y
        have hy : y = x := Unit.ext y x
        rw [hy]
        exact ⟨fun _ => Finset.mem_univ _, fun _ => hmem⟩
      subst hempty
      rcases hr with ⟨p⟩
      cases p with
      | cons hadj _ => simp [graphOf_adj] at hadj
    · rintro rfl
      exact SimpleGraph.Adj.reachable
        ((graphOf_adj singleEdge.a singleEdge.b Finset.univ false true).mpr
          ⟨Bool.false_ne_true, (), Finset.mem_univ (), Or.inl ⟨rfl, rfl⟩⟩)
  unfold zSame
  rw [h1, Finset.sum_singleton]
  have hint : singleEdge.intComp Finset.univ = 0 := by
    unfold intComp
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, h1, h2⟩ => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => cases x
             · exact h1 rfl
             · exact h2 rfl
  have hcard : (Finset.univ : Finset singleEdge.E).card = 1 := rfl
  rw [hint, hcard, pow_zero, pow_one, one_mul]

lemma singleEdge_zDiff (q v : ℝ) : singleEdge.zDiff q v = 1 := by
  classical
  have h1 : singleEdge.diffSet = {∅} := by
    ext A
    simp only [diffSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hnr
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      apply hnr
      exact SimpleGraph.Adj.reachable
        ((graphOf_adj singleEdge.a singleEdge.b A false true).mpr
          ⟨Bool.false_ne_true, x, hmem, Or.inl ⟨rfl, rfl⟩⟩)
    · rintro rfl ⟨p⟩
      cases p with
      | cons hadj _ => simp [graphOf_adj] at hadj
  unfold zDiff
  rw [h1, Finset.sum_singleton]
  have hint : singleEdge.intComp ∅ = 0 := by
    unfold intComp
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, h1, h2⟩ => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => cases x
             · exact h1 rfl
             · exact h2 rfl
  rw [hint, Finset.card_empty, pow_zero, pow_zero, one_mul]

/-! ### Parallel composition -/

abbrev parV (G₁ G₂ : TwoTerm) : Type :=
  Option (Option ({x : G₁.V // x ≠ G₁.s ∧ x ≠ G₁.t} ⊕ {y : G₂.V // y ≠ G₂.s ∧ y ≠ G₂.t}))

def parInL (G₁ G₂ : TwoTerm) (x : G₁.V) : parV G₁ G₂ :=
  if h1 : x = G₁.s then none
  else if h2 : x = G₁.t then some none
  else some (some (Sum.inl ⟨x, h1, h2⟩))

def parInR (G₁ G₂ : TwoTerm) (y : G₂.V) : parV G₁ G₂ :=
  if h1 : y = G₂.s then none
  else if h2 : y = G₂.t then some none
  else some (some (Sum.inr ⟨y, h1, h2⟩))

abbrev parallel (G₁ G₂ : TwoTerm) : TwoTerm where
  V := parV G₁ G₂
  E := G₁.E ⊕ G₂.E
  a := Sum.elim (parInL G₁ G₂ ∘ G₁.a) (parInR G₁ G₂ ∘ G₂.a)
  b := Sum.elim (parInL G₁ G₂ ∘ G₁.b) (parInR G₁ G₂ ∘ G₂.b)
  s := none
  t := some none
  hst := by intro h; cases h

lemma parInL_inj (G₁ G₂ : TwoTerm) : Function.Injective (parInL G₁ G₂) := by
  intro x₁ x₂ h
  by_cases h1 : x₁ = G₁.s <;> by_cases h2 : x₁ = G₁.t <;>
  by_cases h3 : x₂ = G₁.s <;> by_cases h4 : x₂ = G₁.t <;>
  simp_all [parInL]

lemma parInR_inj (G₁ G₂ : TwoTerm) : Function.Injective (parInR G₁ G₂) := by
  intro y₁ y₂ h
  by_cases h1 : y₁ = G₂.s <;> by_cases h2 : y₁ = G₂.t <;>
  by_cases h3 : y₂ = G₂.s <;> by_cases h4 : y₂ = G₂.t <;>
  simp_all [parInR]

lemma parInL_eq_parInR (G₁ G₂ : TwoTerm) (x : G₁.V) (y : G₂.V)
    (h : parInL G₁ G₂ x = parInR G₁ G₂ y) :
    (x = G₁.s ∧ y = G₂.s) ∨ (x = G₁.t ∧ y = G₂.t) := by
  by_cases h1 : x = G₁.s <;> by_cases h2 : x = G₁.t <;>
  by_cases h3 : y = G₂.s <;> by_cases h4 : y = G₂.t <;>
  simp_all [parInL, parInR]

lemma parallel_loopless {G₁ G₂ : TwoTerm} (h1 : G₁.Loopless) (h2 : G₂.Loopless) :
    (parallel G₁ G₂).Loopless := by
  rintro (i | j)
  · intro h; exact h1 i (parInL_inj G₁ G₂ h)
  · intro h; exact h2 j (parInR_inj G₁ G₂ h)

lemma parallel_noDirectEdge {G₁ G₂ : TwoTerm} (h1 : G₁.NoDirectEdge) (h2 : G₂.NoDirectEdge) :
    (parallel G₁ G₂).NoDirectEdge := by
  have hLs : parInL G₁ G₂ G₁.s = none := by simp [parInL]
  have hLt : parInL G₁ G₂ G₁.t = some none := by simp [parInL, G₁.hst.symm]
  have hRs : parInR G₁ G₂ G₂.s = none := by simp [parInR]
  have hRt : parInR G₁ G₂ G₂.t = some none := by simp [parInR, G₂.hst.symm]
  rintro (i | j) (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact h1 i (Or.inl ⟨parInL_inj G₁ G₂ (ha.trans hLs.symm), parInL_inj G₁ G₂ (hb.trans hLt.symm)⟩)
  · exact h1 i (Or.inr ⟨parInL_inj G₁ G₂ (ha.trans hLt.symm), parInL_inj G₁ G₂ (hb.trans hLs.symm)⟩)
  · exact h2 j (Or.inl ⟨parInR_inj G₁ G₂ (ha.trans hRs.symm), parInR_inj G₁ G₂ (hb.trans hRt.symm)⟩)
  · exact h2 j (Or.inr ⟨parInR_inj G₁ G₂ (ha.trans hRt.symm), parInR_inj G₁ G₂ (hb.trans hRs.symm)⟩)

lemma parallel_reach_and_intComp (G₁ G₂ : TwoTerm) (A₁ : Finset G₁.E) (A₂ : Finset G₂.E) :
    let P := parallel G₁ G₂
    let A := A₁.disjSum A₂
    ((graphOf P.a P.b A).Reachable P.s P.t ↔
      (graphOf G₁.a G₁.b A₁).Reachable G₁.s G₁.t ∨ (graphOf G₂.a G₂.b A₂).Reachable G₂.s G₂.t) ∧
    P.intComp A = G₁.intComp A₁ + G₂.intComp A₂ := by
  classical
  intro P A
  let g1 := graphOf G₁.a G₁.b A₁
  let g2 := graphOf G₂.a G₂.b A₂
  let gP := graphOf P.a P.b A
  have hLs : parInL G₁ G₂ G₁.s = P.s := by simp [parInL, P]
  have hLt : parInL G₁ G₂ G₁.t = P.t := by simp [parInL, G₁.hst.symm, P]
  have hRs : parInR G₁ G₂ G₂.s = P.s := by simp [parInR, P]
  have hRt : parInR G₁ G₂ G₂.t = P.t := by simp [parInR, G₂.hst.symm, P]
  have hL_adj : ∀ u w, g1.Adj u w → gP.Adj (parInL G₁ G₂ u) (parInL G₁ G₂ w) := by
    intro u w hadj
    rw [graphOf_adj] at hadj ⊢
    rcases hadj with ⟨hne, i, hi, hpair⟩
    refine ⟨fun h => hne (parInL_inj G₁ G₂ h), Sum.inl i, Finset.inl_mem_disjSum.mpr hi, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hR_adj : ∀ u w, g2.Adj u w → gP.Adj (parInR G₁ G₂ u) (parInR G₁ G₂ w) := by
    intro u w hadj
    rw [graphOf_adj] at hadj ⊢
    rcases hadj with ⟨hne, j, hj, hpair⟩
    refine ⟨fun h => hne (parInR_inj G₁ G₂ h), Sum.inr j, Finset.inr_mem_disjSum.mpr hj, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hL_reach : ∀ u w, g1.Reachable u w → gP.Reachable (parInL G₁ G₂ u) (parInL G₁ G₂ w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hL_adj _ _ hadj).reachable.trans ih
  have hR_reach : ∀ u w, g2.Reachable u w → gP.Reachable (parInR G₁ G₂ u) (parInR G₁ G₂ w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hR_adj _ _ hadj).reachable.trans ih
  -- First, any walk from an interior left vertex that never hits {s, t} stays in G₁
  have hstep_cls : ∀ u w : P.V, gP.Adj u w →
      (∃ x₁ x₂, u = parInL G₁ G₂ x₁ ∧ w = parInL G₁ G₂ x₂ ∧ g1.Adj x₁ x₂) ∨
      (∃ y₁ y₂, u = parInR G₁ G₂ y₁ ∧ w = parInR G₁ G₂ y₂ ∧ g2.Adj y₁ y₂) := by
    intro u w hadj
    rw [graphOf_adj] at hadj
    rcases hadj with ⟨hne, e, he, hpair⟩
    rcases e with i | j
    · have hi : i ∈ A₁ := Finset.inl_mem_disjSum.mp he
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨G₁.a i, G₁.b i, rfl, rfl, (graphOf_adj G₁.a G₁.b A₁ _ _).mpr
          ⟨fun h => hne (congrArg (parInL G₁ G₂) h), i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inl ⟨G₁.b i, G₁.a i, rfl, rfl, (graphOf_adj G₁.a G₁.b A₁ _ _).mpr
          ⟨fun h => hne (congrArg (parInL G₁ G₂) h), i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩
    · have hj : j ∈ A₂ := Finset.inr_mem_disjSum.mp he
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨G₂.a j, G₂.b j, rfl, rfl, (graphOf_adj G₂.a G₂.b A₂ _ _).mpr
          ⟨fun h => hne (congrArg (parInR G₁ G₂) h), j, hj, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr ⟨G₂.b j, G₂.a j, rfl, rfl, (graphOf_adj G₂.a G₂.b A₂ _ _).mpr
          ⟨fun h => hne (congrArg (parInR G₁ G₂) h), j, hj, Or.inr ⟨rfl, rfl⟩⟩⟩
  -- Show by walk induction that if neither G₁ nor G₂ connects s to t, then neither does P
  have hst_iff : gP.Reachable P.s P.t ↔ g1.Reachable G₁.s G₁.t ∨ g2.Reachable G₂.s G₂.t := by
    constructor
    · intro hr
      by_contra hneither
      rw [not_or] at hneither
      rcases hneither with ⟨hn1, hn2⟩
      let S : Set P.V :=
        {v | (∃ x, v = parInL G₁ G₂ x ∧ g1.Reachable G₁.s x) ∨
             (∃ y, v = parInR G₁ G₂ y ∧ g2.Reachable G₂.s y)}
      have hS_closed : ∀ u w, u ∈ S → gP.Adj u w → w ∈ S := by
        intro u w hu hadj
        rcases hstep_cls u w hadj with ⟨x₁, x₂, rfl, rfl, h1⟩ | ⟨y₁, y₂, rfl, rfl, h2⟩
        · rcases hu with ⟨x, hx, hrx⟩ | ⟨y, hy, hry⟩
          · cases parInL_inj G₁ G₂ hx
            exact Or.inl ⟨x₂, rfl, hrx.trans h1.reachable⟩
          · rcases parInL_eq_parInR G₁ G₂ x₁ y hy with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact Or.inl ⟨x₂, rfl, h1.reachable⟩
            · exact False.elim (hn2 hry)
        · rcases hu with ⟨x, hx, hrx⟩ | ⟨y, hy, hry⟩
          · rcases parInL_eq_parInR G₁ G₂ x y₁ hx.symm with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact Or.inr ⟨y₂, rfl, h2.reachable⟩
            · exact False.elim (hn1 hrx)
          · cases parInR_inj G₁ G₂ hy
            exact Or.inr ⟨y₂, rfl, hry.trans h2.reachable⟩
      have hwalk : ∀ {u w}, gP.Walk u w → u ∈ S → w ∈ S := by
        intro u w p hu
        induction p with
        | nil => exact hu
        | cons hadj _ ih => exact ih (hS_closed _ _ hu hadj)
      rcases hr with ⟨p⟩
      have htS : P.t ∈ S := hwalk p (Or.inl ⟨G₁.s, hLs.symm, SimpleGraph.Reachable.refl _⟩)
      rcases htS with ⟨x, hx, hrx⟩ | ⟨y, hy, hry⟩
      · have hxt : x = G₁.t := parInL_inj G₁ G₂ (hx.symm.trans hLt.symm)
        exact hn1 (hxt ▸ hrx)
      · have hyt : y = G₂.t := parInR_inj G₁ G₂ (hy.symm.trans hRt.symm)
        exact hn2 (hyt ▸ hry)
    · rintro (h1 | h2)
      · rw [← hLs, ← hLt]; exact hL_reach _ _ h1
      · rw [← hRs, ← hRt]; exact hR_reach _ _ h2
  -- Next, characterize interior reachability from an interior left vertex x (not reaching s, t in g1)
  have hL_closed : ∀ (x₀ : G₁.V), ¬ g1.Reachable x₀ G₁.s → ¬ g1.Reachable x₀ G₁.t →
      ∀ v, gP.Reachable (parInL G₁ G₂ x₀) v → ∃ x, v = parInL G₁ G₂ x ∧ g1.Reachable x₀ x := by
    intro x₀ hns hnt v ⟨p⟩
    let S : Set P.V := {w | ∃ x, w = parInL G₁ G₂ x ∧ g1.Reachable x₀ x}
    have hclosed : ∀ u w, u ∈ S → gP.Adj u w → w ∈ S := by
      intro u w ⟨x, hu, hrx⟩ hadj
      rcases hstep_cls u w hadj with ⟨x₁, x₂, hx, hw, h1⟩ | ⟨y₁, y₂, hy, _, _⟩
      · cases parInL_inj G₁ G₂ (hu.symm.trans hx)
        exact ⟨x₂, hw, hrx.trans h1.reachable⟩
      · exfalso
        rcases parInL_eq_parInR G₁ G₂ x y₁ (hu.symm.trans hy) with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hns hrx
        · exact hnt hrx
    have hwalk : ∀ {u w}, gP.Walk u w → u ∈ S → w ∈ S := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p ⟨x₀, rfl, SimpleGraph.Reachable.refl _⟩
  have hR_closed : ∀ (y₀ : G₂.V), ¬ g2.Reachable y₀ G₂.s → ¬ g2.Reachable y₀ G₂.t →
      ∀ v, gP.Reachable (parInR G₁ G₂ y₀) v → ∃ y, v = parInR G₁ G₂ y ∧ g2.Reachable y₀ y := by
    intro y₀ hns hnt v ⟨p⟩
    let S : Set P.V := {w | ∃ y, w = parInR G₁ G₂ y ∧ g2.Reachable y₀ y}
    have hclosed : ∀ u w, u ∈ S → gP.Adj u w → w ∈ S := by
      intro u w ⟨y, hu, hry⟩ hadj
      rcases hstep_cls u w hadj with ⟨x₁, x₂, hx, _, _⟩ | ⟨y₁, y₂, hy, hw, h2⟩
      · exfalso
        rcases parInL_eq_parInR G₁ G₂ x₁ y (hx.symm.trans hu) with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hns hry
        · exact hnt hry
      · cases parInR_inj G₁ G₂ (hu.symm.trans hy)
        exact ⟨y₂, hw, hry.trans h2.reachable⟩
    have hwalk : ∀ {u w}, gP.Walk u w → u ∈ S → w ∈ S := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p ⟨y₀, rfl, SimpleGraph.Reachable.refl _⟩
  -- Build bijection between interior components of P and sum of interior components of G₁ and G₂
  let φ : {c : g1.ConnectedComponent // c ≠ g1.connectedComponentMk G₁.s ∧ c ≠ g1.connectedComponentMk G₁.t} ⊕
          {c : g2.ConnectedComponent // c ≠ g2.connectedComponentMk G₂.s ∧ c ≠ g2.connectedComponentMk G₂.t} →
          {c : gP.ConnectedComponent // c ≠ gP.connectedComponentMk P.s ∧ c ≠ gP.connectedComponentMk P.t} :=
    fun s =>
      match s with
      | Sum.inl ⟨c, hc⟩ =>
        ⟨Quot.lift (fun x => gP.connectedComponentMk (parInL G₁ G₂ x))
            (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hL_reach _ _ hr)) c,
          by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | _ x =>
              have hns : ¬ g1.Reachable x G₁.s := fun h => hc.1 (SimpleGraph.ConnectedComponent.sound h)
              have hnt : ¬ g1.Reachable x G₁.t := fun h => hc.2 (SimpleGraph.ConnectedComponent.sound h)
              constructor
              · intro h
                rcases hL_closed x hns hnt P.s (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
                exact hns ((parInL_inj G₁ G₂ (hz.symm.trans hLs.symm)) ▸ hrz)
              · intro h
                rcases hL_closed x hns hnt P.t (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
                exact hnt ((parInL_inj G₁ G₂ (hz.symm.trans hLt.symm)) ▸ hrz)⟩
      | Sum.inr ⟨c, hc⟩ =>
        ⟨Quot.lift (fun y => gP.connectedComponentMk (parInR G₁ G₂ y))
            (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hR_reach _ _ hr)) c,
          by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | _ y =>
              have hns : ¬ g2.Reachable y G₂.s := fun h => hc.1 (SimpleGraph.ConnectedComponent.sound h)
              have hnt : ¬ g2.Reachable y G₂.t := fun h => hc.2 (SimpleGraph.ConnectedComponent.sound h)
              constructor
              · intro h
                rcases hR_closed y hns hnt P.s (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
                exact hns ((parInR_inj G₁ G₂ (hz.symm.trans hRs.symm)) ▸ hrz)
              · intro h
                rcases hR_closed y hns hnt P.t (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
                exact hnt ((parInR_inj G₁ G₂ (hz.symm.trans hRt.symm)) ▸ hrz)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro (⟨c₁, hc₁⟩ | ⟨c₁, hc₁⟩) (⟨c₂, hc₂⟩ | ⟨c₂, hc₂⟩) h
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val h
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ x₂ =>
            have hns : ¬ g1.Reachable x₁ G₁.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ g1.Reachable x₁ G₁.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hL_closed x₁ hns hnt (parInL G₁ G₂ x₂) (SimpleGraph.ConnectedComponent.exact hval) with ⟨z, hz, hrz⟩
            cases parInL_inj G₁ G₂ hz
            exact SimpleGraph.ConnectedComponent.sound hrz
      · exfalso
        have hval := congrArg Subtype.val h
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ y₂ =>
            have hns : ¬ g1.Reachable x₁ G₁.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ g1.Reachable x₁ G₁.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hL_closed x₁ hns hnt (parInR G₁ G₂ y₂) (SimpleGraph.ConnectedComponent.exact hval) with ⟨z, hz, hrz⟩
            rcases parInL_eq_parInR G₁ G₂ z y₂ hz.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hns hrz
            · exact hnt hrz
      · exfalso
        have hval := congrArg Subtype.val h
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ y₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ x₂ =>
            have hns : ¬ g2.Reachable y₁ G₂.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ g2.Reachable y₁ G₂.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hR_closed y₁ hns hnt (parInL G₁ G₂ x₂) (SimpleGraph.ConnectedComponent.exact hval) with ⟨z, hz, hrz⟩
            rcases parInL_eq_parInR G₁ G₂ x₂ z hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hns hrz
            · exact hnt hrz
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val h
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ y₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ y₂ =>
            have hns : ¬ g2.Reachable y₁ G₂.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ g2.Reachable y₁ G₂.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hR_closed y₁ hns hnt (parInR G₁ G₂ y₂) (SimpleGraph.ConnectedComponent.exact hval) with ⟨z, hz, hrz⟩
            cases parInR_inj G₁ G₂ hz
            exact SimpleGraph.ConnectedComponent.sound hrz
    · rintro ⟨c, hc⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        rcases v with _ | (_ | (⟨x, hx1, hx2⟩ | ⟨y, hy1, hy2⟩))
        · exfalso; exact hc.1 rfl
        · exfalso; exact hc.2 rfl
        · have hv : some (some (Sum.inl ⟨x, hx1, hx2⟩)) = parInL G₁ G₂ x := by
            simp [parInL, hx1, hx2]
          have hns : g1.connectedComponentMk x ≠ g1.connectedComponentMk G₁.s := fun h =>
            hc.1 (by rw [hv, ← hLs]; exact SimpleGraph.ConnectedComponent.sound (hL_reach _ _ (SimpleGraph.ConnectedComponent.exact h)))
          have hnt : g1.connectedComponentMk x ≠ g1.connectedComponentMk G₁.t := fun h =>
            hc.2 (by rw [hv, ← hLt]; exact SimpleGraph.ConnectedComponent.sound (hL_reach _ _ (SimpleGraph.ConnectedComponent.exact h)))
          refine ⟨Sum.inl ⟨g1.connectedComponentMk x, hns, hnt⟩, Subtype.ext ?_⟩
          exact congrArg gP.connectedComponentMk hv.symm
        · have hv : some (some (Sum.inr ⟨y, hy1, hy2⟩)) = parInR G₁ G₂ y := by
            simp [parInR, hy1, hy2]
          have hns : g2.connectedComponentMk y ≠ g2.connectedComponentMk G₂.s := fun h =>
            hc.1 (by rw [hv, ← hRs]; exact SimpleGraph.ConnectedComponent.sound (hR_reach _ _ (SimpleGraph.ConnectedComponent.exact h)))
          have hnt : g2.connectedComponentMk y ≠ g2.connectedComponentMk G₂.t := fun h =>
            hc.2 (by rw [hv, ← hRt]; exact SimpleGraph.ConnectedComponent.sound (hR_reach _ _ (SimpleGraph.ConnectedComponent.exact h)))
          refine ⟨Sum.inr ⟨g2.connectedComponentMk y, hns, hnt⟩, Subtype.ext ?_⟩
          exact congrArg gP.connectedComponentMk hv.symm
  refine ⟨hst_iff, ?_⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [intComp, intComp, intComp, ← hcard, Nat.card_eq_fintype_card, Fintype.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

lemma parallel_zDiff (G₁ G₂ : TwoTerm) (q v : ℝ) :
    (parallel G₁ G₂).zDiff q v = G₁.zDiff q v * G₂.zDiff q v := by
  unfold zDiff
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A.preimage Sum.inl (by simp), A.preimage Sum.inr (by simp)))
    (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hA' : ¬ (graphOf (parallel G₁ G₂).a (parallel G₁ G₂).b A).Reachable
        (parallel G₁ G₂).s (parallel G₁ G₂).t := by
      simpa [diffSet] using hA
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    rw [hsplit] at hA'
    have hst := (parallel_reach_and_intComp G₁ G₂
      (A.preimage Sum.inl (by simp)) (A.preimage Sum.inr (by simp))).1
    rw [hst, not_or] at hA'
    simp only [Finset.mem_product, diffSet, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact hA'
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hst := (parallel_reach_and_intComp G₁ G₂ p.1 p.2).1
    simp only [diffSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rw [hst, not_or]
    exact ⟨h1', h2'⟩
  · intro A _
    ext (i | j) <;> simp
  · intro p _
    ext i <;> simp
  · intro A _
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    conv_lhs => rw [hsplit]
    rw [(parallel_reach_and_intComp G₁ G₂ _ _).2, Finset.card_disjSum, pow_add, pow_add]
    ring

lemma parallel_zSame_add_zDiff (G₁ G₂ : TwoTerm) (q v : ℝ) :
    (parallel G₁ G₂).zSame q v + (parallel G₁ G₂).zDiff q v =
      (G₁.zSame q v + G₁.zDiff q v) * (G₂.zSame q v + G₂.zDiff q v) := by
  have hsum : ∀ G : TwoTerm, G.zSame q v + G.zDiff q v =
      ∑ A ∈ (Finset.univ : Finset G.E).powerset, q ^ G.intComp A * v ^ A.card := by
    intro G
    simpa only [zSame, zDiff, sameSet, diffSet] using
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.E).powerset
        (fun A => (graphOf G.a G.b A).Reachable G.s G.t)
        (f := fun A => q ^ G.intComp A * v ^ A.card)
  rw [hsum, hsum, hsum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A.preimage Sum.inl (by simp), A.preimage Sum.inr (by simp)))
    (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro A _; simp
  · intro p _; simp
  · intro A _; ext (i | j) <;> simp
  · intro p _; ext i <;> simp
  · intro A _
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    conv_lhs => rw [hsplit]
    rw [(parallel_reach_and_intComp G₁ G₂ _ _).2, Finset.card_disjSum, pow_add, pow_add]
    ring

lemma parallel_zSame (G₁ G₂ : TwoTerm) (q v : ℝ) :
    (parallel G₁ G₂).zSame q v =
      G₁.zSame q v * G₂.zSame q v + G₁.zSame q v * G₂.zDiff q v + G₁.zDiff q v * G₂.zSame q v := by
  have h1 := parallel_zSame_add_zDiff G₁ G₂ q v
  have h2 := parallel_zDiff G₁ G₂ q v
  linarith

/-! ### Series composition -/

abbrev serV (G₁ G₂ : TwoTerm) : Type :=
  Option ({x : G₁.V // x ≠ G₁.t} ⊕ {y : G₂.V // y ≠ G₂.s})

def serInL (G₁ G₂ : TwoTerm) (x : G₁.V) : serV G₁ G₂ :=
  if h : x = G₁.t then none else some (Sum.inl ⟨x, h⟩)

def serInR (G₁ G₂ : TwoTerm) (y : G₂.V) : serV G₁ G₂ :=
  if h : y = G₂.s then none else some (Sum.inr ⟨y, h⟩)

abbrev series (G₁ G₂ : TwoTerm) : TwoTerm where
  V := serV G₁ G₂
  E := G₁.E ⊕ G₂.E
  a := Sum.elim (serInL G₁ G₂ ∘ G₁.a) (serInR G₁ G₂ ∘ G₂.a)
  b := Sum.elim (serInL G₁ G₂ ∘ G₁.b) (serInR G₁ G₂ ∘ G₂.b)
  s := some (Sum.inl ⟨G₁.s, G₁.hst⟩)
  t := some (Sum.inr ⟨G₂.t, G₂.hst.symm⟩)
  hst := by intro h; cases h

lemma serInL_inj (G₁ G₂ : TwoTerm) : Function.Injective (serInL G₁ G₂) := by
  intro x₁ x₂ h
  by_cases h1 : x₁ = G₁.t <;> by_cases h2 : x₂ = G₁.t <;> simp_all [serInL]

lemma serInR_inj (G₁ G₂ : TwoTerm) : Function.Injective (serInR G₁ G₂) := by
  intro y₁ y₂ h
  by_cases h1 : y₁ = G₂.s <;> by_cases h2 : y₂ = G₂.s <;> simp_all [serInR]

lemma serInL_eq_serInR (G₁ G₂ : TwoTerm) (x : G₁.V) (y : G₂.V)
    (h : serInL G₁ G₂ x = serInR G₁ G₂ y) : x = G₁.t ∧ y = G₂.s := by
  by_cases h1 : x = G₁.t <;> by_cases h2 : y = G₂.s <;> simp_all [serInL, serInR]

lemma series_loopless {G₁ G₂ : TwoTerm} (h1 : G₁.Loopless) (h2 : G₂.Loopless) :
    (series G₁ G₂).Loopless := by
  rintro (i | j)
  · intro h; exact h1 i (serInL_inj G₁ G₂ h)
  · intro h; exact h2 j (serInR_inj G₁ G₂ h)

lemma series_noDirectEdge (G₁ G₂ : TwoTerm) : (series G₁ G₂).NoDirectEdge := by
  rintro (i | j) (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · change serInL G₁ G₂ (G₁.b i) = some (Sum.inr _) at hb
    unfold serInL at hb; split_ifs at hb; cases hb
  · change serInL G₁ G₂ (G₁.a i) = some (Sum.inr _) at ha
    unfold serInL at ha; split_ifs at ha; cases ha
  · change serInR G₁ G₂ (G₂.a j) = some (Sum.inl _) at ha
    unfold serInR at ha; split_ifs at ha; cases ha
  · change serInR G₁ G₂ (G₂.b j) = some (Sum.inl _) at hb
    unfold serInR at hb; split_ifs at hb; cases hb

lemma series_reach_and_intComp (G₁ G₂ : TwoTerm) (A₁ : Finset G₁.E) (A₂ : Finset G₂.E) :
    let S := series G₁ G₂
    let A := A₁.disjSum A₂
    ((graphOf S.a S.b A).Reachable S.s S.t ↔
      (graphOf G₁.a G₁.b A₁).Reachable G₁.s G₁.t ∧ (graphOf G₂.a G₂.b A₂).Reachable G₂.s G₂.t) ∧
    (S.intComp A =
      G₁.intComp A₁ + G₂.intComp A₂ +
        if ¬ (graphOf G₁.a G₁.b A₁).Reachable G₁.s G₁.t ∧
           ¬ (graphOf G₂.a G₂.b A₂).Reachable G₂.s G₂.t then 1 else 0) := by
  classical
  intro S A
  let g1 := graphOf G₁.a G₁.b A₁
  let g2 := graphOf G₂.a G₂.b A₂
  let gS := graphOf S.a S.b A
  have hLs : serInL G₁ G₂ G₁.s = S.s := by simp [serInL, G₁.hst, S]
  have hLt : serInL G₁ G₂ G₁.t = none := by simp [serInL]
  have hRs : serInR G₁ G₂ G₂.s = none := by simp [serInR]
  have hRt : serInR G₁ G₂ G₂.t = S.t := by simp [serInR, G₂.hst.symm, S]
  have hL_adj : ∀ u w, g1.Adj u w → gS.Adj (serInL G₁ G₂ u) (serInL G₁ G₂ w) := by
    intro u w hadj
    rw [graphOf_adj] at hadj ⊢
    rcases hadj with ⟨hne, i, hi, hpair⟩
    refine ⟨fun h => hne (serInL_inj G₁ G₂ h), Sum.inl i, Finset.inl_mem_disjSum.mpr hi, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hR_adj : ∀ u w, g2.Adj u w → gS.Adj (serInR G₁ G₂ u) (serInR G₁ G₂ w) := by
    intro u w hadj
    rw [graphOf_adj] at hadj ⊢
    rcases hadj with ⟨hne, j, hj, hpair⟩
    refine ⟨fun h => hne (serInR_inj G₁ G₂ h), Sum.inr j, Finset.inr_mem_disjSum.mpr hj, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hL_reach : ∀ u w, g1.Reachable u w → gS.Reachable (serInL G₁ G₂ u) (serInL G₁ G₂ w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hL_adj _ _ hadj).reachable.trans ih
  have hR_reach : ∀ u w, g2.Reachable u w → gS.Reachable (serInR G₁ G₂ u) (serInR G₁ G₂ w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hR_adj _ _ hadj).reachable.trans ih
  have hstep_cls : ∀ u w : S.V, gS.Adj u w →
      (∃ x₁ x₂, u = serInL G₁ G₂ x₁ ∧ w = serInL G₁ G₂ x₂ ∧ g1.Adj x₁ x₂) ∨
      (∃ y₁ y₂, u = serInR G₁ G₂ y₁ ∧ w = serInR G₁ G₂ y₂ ∧ g2.Adj y₁ y₂) := by
    intro u w hadj
    rw [graphOf_adj] at hadj
    rcases hadj with ⟨hne, e, he, hpair⟩
    rcases e with i | j
    · have hi : i ∈ A₁ := Finset.inl_mem_disjSum.mp he
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨G₁.a i, G₁.b i, rfl, rfl, (graphOf_adj G₁.a G₁.b A₁ _ _).mpr
          ⟨fun h => hne (congrArg (serInL G₁ G₂) h), i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inl ⟨G₁.b i, G₁.a i, rfl, rfl, (graphOf_adj G₁.a G₁.b A₁ _ _).mpr
          ⟨fun h => hne (congrArg (serInL G₁ G₂) h), i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩
    · have hj : j ∈ A₂ := Finset.inr_mem_disjSum.mp he
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨G₂.a j, G₂.b j, rfl, rfl, (graphOf_adj G₂.a G₂.b A₂ _ _).mpr
          ⟨fun h => hne (congrArg (serInR G₁ G₂) h), j, hj, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr ⟨G₂.b j, G₂.a j, rfl, rfl, (graphOf_adj G₂.a G₂.b A₂ _ _).mpr
          ⟨fun h => hne (congrArg (serInR G₁ G₂) h), j, hj, Or.inr ⟨rfl, rfl⟩⟩⟩
  -- Key characterization of gS.Reachable u w:
  have hL_not_mid : ∀ x₀ : G₁.V, ¬ g1.Reachable x₀ G₁.t →
      ∀ v, gS.Reachable (serInL G₁ G₂ x₀) v → ∃ x, v = serInL G₁ G₂ x ∧ g1.Reachable x₀ x := by
    intro x₀ hnt v ⟨p⟩
    let T : Set S.V := {w | ∃ x, w = serInL G₁ G₂ x ∧ g1.Reachable x₀ x}
    have hclosed : ∀ u w, u ∈ T → gS.Adj u w → w ∈ T := by
      intro u w ⟨x, hu, hrx⟩ hadj
      rcases hstep_cls u w hadj with ⟨x₁, x₂, hx, hw, h1⟩ | ⟨y₁, y₂, hy, _, _⟩
      · cases serInL_inj G₁ G₂ (hu.symm.trans hx)
        exact ⟨x₂, hw, hrx.trans h1.reachable⟩
      · exfalso
        exact hnt ((serInL_eq_serInR G₁ G₂ x y₁ (hu.symm.trans hy)).1 ▸ hrx)
    have hwalk : ∀ {u w}, gS.Walk u w → u ∈ T → w ∈ T := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p ⟨x₀, rfl, SimpleGraph.Reachable.refl _⟩
  have hR_not_mid : ∀ y₀ : G₂.V, ¬ g2.Reachable y₀ G₂.s →
      ∀ v, gS.Reachable (serInR G₁ G₂ y₀) v → ∃ y, v = serInR G₁ G₂ y ∧ g2.Reachable y₀ y := by
    intro y₀ hns v ⟨p⟩
    let T : Set S.V := {w | ∃ y, w = serInR G₁ G₂ y ∧ g2.Reachable y₀ y}
    have hclosed : ∀ u w, u ∈ T → gS.Adj u w → w ∈ T := by
      intro u w ⟨y, hu, hry⟩ hadj
      rcases hstep_cls u w hadj with ⟨x₁, x₂, hx, _, _⟩ | ⟨y₁, y₂, hy, hw, h2⟩
      · exfalso
        exact hns ((serInL_eq_serInR G₁ G₂ x₁ y (hx.symm.trans hu)).2 ▸ hry)
      · cases serInR_inj G₁ G₂ (hu.symm.trans hy)
        exact ⟨y₂, hw, hry.trans h2.reachable⟩
    have hwalk : ∀ {u w}, gS.Walk u w → u ∈ T → w ∈ T := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p ⟨y₀, rfl, SimpleGraph.Reachable.refl _⟩
  have hst_iff : gS.Reachable S.s S.t ↔ g1.Reachable G₁.s G₁.t ∧ g2.Reachable G₂.s G₂.t := by
    constructor
    · intro hr
      have h1 : g1.Reachable G₁.s G₁.t := by
        by_contra hnt
        rcases hL_not_mid G₁.s hnt S.t (hLs.symm ▸ hr) with ⟨x, hx, _⟩
        unfold serInL at hx; split_ifs at hx; cases hx
      have h2 : g2.Reachable G₂.s G₂.t := by
        by_contra hns
        rcases hR_not_mid G₂.t (fun h => hns h.symm) S.s (hRt.symm ▸ hr.symm) with ⟨y, hy, _⟩
        unfold serInR at hy; split_ifs at hy; cases hy
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hr1 : gS.Reachable S.s none := by
        rw [← hLs, ← hLt]; exact hL_reach _ _ h1
      have hr2 : gS.Reachable none S.t := by
        rw [← hRs, ← hRt]; exact hR_reach _ _ h2
      exact hr1.trans hr2
  -- Now count comp gS = comp g1 + comp g2 - 1 via bijection with Option ({c1 ≠ mk t} ⊕ {c2 ≠ mk s})
  have hcomp_sum : comp S.a S.b A + 1 = comp G₁.a G₁.b A₁ + comp G₂.a G₂.b A₂ := by
    let ψ : Option ({c : g1.ConnectedComponent // c ≠ g1.connectedComponentMk G₁.t} ⊕
                    {c : g2.ConnectedComponent // c ≠ g2.connectedComponentMk G₂.s}) →
            gS.ConnectedComponent := fun o =>
      match o with
      | none => gS.connectedComponentMk none
      | some (Sum.inl ⟨c, _⟩) =>
        Quot.lift (fun x => gS.connectedComponentMk (serInL G₁ G₂ x))
          (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hL_reach _ _ hr)) c
      | some (Sum.inr ⟨c, _⟩) =>
        Quot.lift (fun y => gS.connectedComponentMk (serInR G₁ G₂ y))
          (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hR_reach _ _ hr)) c
    have hbij : Function.Bijective ψ := by
      constructor
      · intro o₁ o₂ h
        rcases o₁ with _ | (⟨c₁, hc₁⟩ | ⟨c₁, hc₁⟩) <;> rcases o₂ with _ | (⟨c₂, hc₂⟩ | ⟨c₂, hc₂⟩)
        · rfl
        · exfalso
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ x =>
            have hnt : ¬ g1.Reachable x G₁.t := fun hr => hc₂ (SimpleGraph.ConnectedComponent.sound hr)
            rcases hL_not_mid x hnt none (SimpleGraph.ConnectedComponent.exact h).symm with ⟨z, hz, hrz⟩
            have hzt : z = G₁.t := by
              unfold serInL at hz; split_ifs at hz with a; exact a
            exact hnt (hzt ▸ hrz)
        · exfalso
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ y =>
            have hns : ¬ g2.Reachable y G₂.s := fun hr => hc₂ (SimpleGraph.ConnectedComponent.sound hr)
            rcases hR_not_mid y hns none (SimpleGraph.ConnectedComponent.exact h).symm with ⟨z, hz, hrz⟩
            have hzs : z = G₂.s := by
              unfold serInR at hz; split_ifs at hz with a; exact a
            exact hns (hzs ▸ hrz)
        · exfalso
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ x =>
            have hnt : ¬ g1.Reachable x G₁.t := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
            rcases hL_not_mid x hnt none (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
            have hzt : z = G₁.t := by
              unfold serInL at hz; split_ifs at hz with a; exact a
            exact hnt (hzt ▸ hrz)
        · congr 2; apply Subtype.ext
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ x₁ =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ x₂ =>
              have hnt : ¬ g1.Reachable x₁ G₁.t := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
              rcases hL_not_mid x₁ hnt (serInL G₁ G₂ x₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
              cases serInL_inj G₁ G₂ hz
              exact SimpleGraph.ConnectedComponent.sound hrz
        · exfalso
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ x₁ =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ y₂ =>
              have hnt : ¬ g1.Reachable x₁ G₁.t := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
              rcases hL_not_mid x₁ hnt (serInR G₁ G₂ y₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
              exact hnt ((serInL_eq_serInR G₁ G₂ z y₂ hz.symm).1 ▸ hrz)
        · exfalso
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ y =>
            have hns : ¬ g2.Reachable y G₂.s := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
            rcases hR_not_mid y hns none (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
            have hzs : z = G₂.s := by
              unfold serInR at hz; split_ifs at hz with a; exact a
            exact hns (hzs ▸ hrz)
        · exfalso
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ y₁ =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ x₂ =>
              have hns : ¬ g2.Reachable y₁ G₂.s := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
              rcases hR_not_mid y₁ hns (serInL G₁ G₂ x₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
              exact hns ((serInL_eq_serInR G₁ G₂ x₂ z hz).2 ▸ hrz)
        · congr 2; apply Subtype.ext
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ y₁ =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ y₂ =>
              have hns : ¬ g2.Reachable y₁ G₂.s := fun hr => hc₁ (SimpleGraph.ConnectedComponent.sound hr)
              rcases hR_not_mid y₁ hns (serInR G₁ G₂ y₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
              cases serInR_inj G₁ G₂ hz
              exact SimpleGraph.ConnectedComponent.sound hrz
      · intro c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          rcases v with _ | (⟨x, hx⟩ | ⟨y, hy⟩)
          · exact ⟨none, rfl⟩
          · have hv : some (Sum.inl ⟨x, hx⟩) = serInL G₁ G₂ x := by simp [serInL, hx]
            by_cases hxt : g1.connectedComponentMk x = g1.connectedComponentMk G₁.t
            · refine ⟨none, ?_⟩
              change gS.connectedComponentMk none = gS.connectedComponentMk (some (Sum.inl ⟨x, hx⟩))
              rw [hv, ← hLt]
              exact SimpleGraph.ConnectedComponent.sound
                (hL_reach _ _ (SimpleGraph.ConnectedComponent.exact hxt).symm)
            · refine ⟨some (Sum.inl ⟨g1.connectedComponentMk x, hxt⟩), ?_⟩
              exact congrArg gS.connectedComponentMk hv.symm
          · have hv : some (Sum.inr ⟨y, hy⟩) = serInR G₁ G₂ y := by simp [serInR, hy]
            by_cases hys : g2.connectedComponentMk y = g2.connectedComponentMk G₂.s
            · refine ⟨none, ?_⟩
              change gS.connectedComponentMk none = gS.connectedComponentMk (some (Sum.inr ⟨y, hy⟩))
              rw [hv, ← hRs]
              exact SimpleGraph.ConnectedComponent.sound
                (hR_reach _ _ (SimpleGraph.ConnectedComponent.exact hys).symm)
            · refine ⟨some (Sum.inr ⟨g2.connectedComponentMk y, hys⟩), ?_⟩
              exact congrArg gS.connectedComponentMk hv.symm
    have hcard := Nat.card_congr (Equiv.ofBijective ψ hbij)
    have h1 := card_sub_ne (g1.connectedComponentMk G₁.t)
    have h2 := card_sub_ne (g2.connectedComponentMk G₂.s)
    have hcS : comp S.a S.b A = Fintype.card gS.ConnectedComponent := by rw [comp, Nat.card_eq_fintype_card]
    have hc1 : comp G₁.a G₁.b A₁ = Fintype.card g1.ConnectedComponent := by rw [comp, Nat.card_eq_fintype_card]
    have hc2 : comp G₂.a G₂.b A₂ = Fintype.card g2.ConnectedComponent := by rw [comp, Nat.card_eq_fintype_card]
    have hcard' : Fintype.card gS.ConnectedComponent =
        Fintype.card {c : g1.ConnectedComponent // c ≠ g1.connectedComponentMk G₁.t} +
        Fintype.card {c : g2.ConnectedComponent // c ≠ g2.connectedComponentMk G₂.s} + 1 := by
      rw [← Nat.card_eq_fintype_card, ← hcard, Nat.card_eq_fintype_card, Fintype.card_option,
        Fintype.card_sum]
    omega
  refine ⟨hst_iff, ?_⟩
  by_cases h1 : g1.Reachable G₁.s G₁.t <;> by_cases h2 : g2.Reachable G₂.s G₂.t
  · have hS : gS.Reachable S.s S.t := hst_iff.mpr ⟨h1, h2⟩
    have c1 := comp_eq_intComp_add_one G₁ A₁ h1
    have c2 := comp_eq_intComp_add_one G₂ A₂ h2
    have cS := comp_eq_intComp_add_one S A hS
    split_ifs with h
    · exfalso; exact h.1 h1
    · omega
  · have hS : ¬ gS.Reachable S.s S.t := fun h => h2 (hst_iff.mp h).2
    have c1 := comp_eq_intComp_add_one G₁ A₁ h1
    have c2 := comp_eq_intComp_add_two G₂ A₂ h2
    have cS := comp_eq_intComp_add_two S A hS
    split_ifs with h
    · exfalso; exact h.1 h1
    · omega
  · have hS : ¬ gS.Reachable S.s S.t := fun h => h1 (hst_iff.mp h).1
    have c1 := comp_eq_intComp_add_two G₁ A₁ h1
    have c2 := comp_eq_intComp_add_one G₂ A₂ h2
    have cS := comp_eq_intComp_add_two S A hS
    split_ifs with h
    · exfalso; exact h.2 h2
    · omega
  · have hS : ¬ gS.Reachable S.s S.t := fun h => h1 (hst_iff.mp h).1
    have c1 := comp_eq_intComp_add_two G₁ A₁ h1
    have c2 := comp_eq_intComp_add_two G₂ A₂ h2
    have cS := comp_eq_intComp_add_two S A hS
    split_ifs with h
    · omega
    · exfalso; exact h ⟨h1, h2⟩

lemma series_zSame (G₁ G₂ : TwoTerm) (q v : ℝ) :
    (series G₁ G₂).zSame q v = G₁.zSame q v * G₂.zSame q v := by
  unfold zSame
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A.preimage Sum.inl (by simp), A.preimage Sum.inr (by simp)))
    (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hA' : (graphOf (series G₁ G₂).a (series G₁ G₂).b A).Reachable
        (series G₁ G₂).s (series G₁ G₂).t := by
      simpa [sameSet] using hA
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    rw [hsplit] at hA'
    have hst := (series_reach_and_intComp G₁ G₂
      (A.preimage Sum.inl (by simp)) (A.preimage Sum.inr (by simp))).1
    rw [hst] at hA'
    simp only [Finset.mem_product, sameSet, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact hA'
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hst := (series_reach_and_intComp G₁ G₂ p.1 p.2).1
    simp only [sameSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rw [hst]
    exact ⟨h1', h2'⟩
  · intro A _; ext (i | j) <;> simp
  · intro p _; ext i <;> simp
  · intro A hA
    have hA' := (Finset.mem_filter.mp hA).2
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    rw [hsplit] at hA'
    have hst := (series_reach_and_intComp G₁ G₂
      (A.preimage Sum.inl (by simp)) (A.preimage Sum.inr (by simp))).1.mp hA'
    conv_lhs => rw [hsplit]
    rw [(series_reach_and_intComp G₁ G₂ _ _).2, Finset.card_disjSum]
    simp only [hst.1, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    rw [pow_add, pow_add]
    ring

lemma series_zSame_add_q_zDiff (G₁ G₂ : TwoTerm) (q v : ℝ) :
    (series G₁ G₂).zSame q v + q * (series G₁ G₂).zDiff q v =
      (G₁.zSame q v + q * G₁.zDiff q v) * (G₂.zSame q v + q * G₂.zDiff q v) := by
  have hsum : ∀ G : TwoTerm, G.zSame q v + q * G.zDiff q v =
      ∑ A ∈ (Finset.univ : Finset G.E).powerset,
        q ^ (G.intComp A + if (graphOf G.a G.b A).Reachable G.s G.t then 0 else 1) * v ^ A.card := by
    intro G
    unfold zSame zDiff sameSet diffSet
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset G.E).powerset (fun A => (graphOf G.a G.b A).Reachable G.s G.t)]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro A hA
      have hr := (Finset.mem_filter.mp hA).2
      simp [hr]
    · refine Finset.sum_congr rfl ?_
      intro A hA
      have hnr := (Finset.mem_filter.mp hA).2
      simp only [hnr, ↓reduceIte, pow_succ]
      ring
  rw [hsum, hsum, hsum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A.preimage Sum.inl (by simp), A.preimage Sum.inr (by simp)))
    (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro A _; simp
  · intro p _; simp
  · intro A _; ext (i | j) <;> simp
  · intro p _; ext i <;> simp
  · intro A _
    have hsplit : A = (A.preimage Sum.inl (by simp)).disjSum (A.preimage Sum.inr (by simp)) := by
      ext (i | j) <;> simp
    conv_lhs => rw [hsplit]
    have hri := series_reach_and_intComp G₁ G₂
      (A.preimage Sum.inl (by simp)) (A.preimage Sum.inr (by simp))
    rw [hri.2, Finset.card_disjSum]
    simp only [hri.1]
    by_cases h1 : (graphOf G₁.a G₁.b (A.preimage Sum.inl (by simp))).Reachable G₁.s G₁.t <;>
    by_cases h2 : (graphOf G₂.a G₂.b (A.preimage Sum.inr (by simp))).Reachable G₂.s G₂.t
    · simp only [h1, h2, and_self, ↓reduceIte, not_true_eq_false, add_zero]
      rw [pow_add, pow_add]; ring
    · simp only [h1, h2, and_false, ↓reduceIte, not_true_eq_false, false_and, add_zero]
      rw [pow_add, pow_add, pow_add]; ring
    · simp only [h1, h2, false_and, ↓reduceIte, not_true_eq_false, and_false, add_zero]
      rw [pow_add, pow_add, pow_add]; ring
    · simp only [h1, h2, and_self, ↓reduceIte, not_false_eq_true]
      have hexp :
          G₁.intComp (A.preimage Sum.inl (by simp)) + G₂.intComp (A.preimage Sum.inr (by simp)) + 1 + 1 =
          (G₁.intComp (A.preimage Sum.inl (by simp)) + 1) + (G₂.intComp (A.preimage Sum.inr (by simp)) + 1) := by
        omega
      rw [hexp, pow_add, pow_add]; ring

/-! ### Parallel and Series Powers -/

def parPow (G : TwoTerm) : ℕ → TwoTerm
  | 0 => G
  | k + 1 => parallel (parPow G k) G

def serPow (G : TwoTerm) : ℕ → TwoTerm
  | 0 => G
  | k + 1 => series (serPow G k) G

lemma parPow_loopless {G : TwoTerm} (h : G.Loopless) (k : ℕ) : (parPow G k).Loopless := by
  induction k with
  | zero => exact h
  | succ k ih => exact parallel_loopless ih h

lemma parPow_noDirectEdge {G : TwoTerm} (h : G.NoDirectEdge) (k : ℕ) : (parPow G k).NoDirectEdge := by
  induction k with
  | zero => exact h
  | succ k ih => exact parallel_noDirectEdge ih h

lemma parPow_zDiff (G : TwoTerm) (k : ℕ) (q v : ℝ) :
    (parPow G k).zDiff q v = (G.zDiff q v) ^ (k + 1) := by
  induction k with
  | zero => simp [parPow]
  | succ k ih => rw [parPow, parallel_zDiff, ih, ← pow_succ]

lemma parPow_zSame_add_zDiff (G : TwoTerm) (k : ℕ) (q v : ℝ) :
    (parPow G k).zSame q v + (parPow G k).zDiff q v = (G.zSame q v + G.zDiff q v) ^ (k + 1) := by
  induction k with
  | zero => simp [parPow]
  | succ k ih => rw [parPow, parallel_zSame_add_zDiff, ih, ← pow_succ]

lemma serPow_loopless {G : TwoTerm} (h : G.Loopless) (k : ℕ) : (serPow G k).Loopless := by
  induction k with
  | zero => exact h
  | succ k ih => exact series_loopless ih h

lemma serPow_noDirectEdge (G : TwoTerm) (k : ℕ) : (serPow G (k + 1)).NoDirectEdge :=
  series_noDirectEdge (serPow G k) G

lemma serPow_zSame (G : TwoTerm) (k : ℕ) (q v : ℝ) :
    (serPow G k).zSame q v = (G.zSame q v) ^ (k + 1) := by
  induction k with
  | zero => simp [serPow]
  | succ k ih => rw [serPow, series_zSame, ih, ← pow_succ]

lemma serPow_zSame_add_q_zDiff (G : TwoTerm) (k : ℕ) (q v : ℝ) :
    (serPow G k).zSame q v + q * (serPow G k).zDiff q v =
      (G.zSame q v + q * G.zDiff q v) ^ (k + 1) := by
  induction k with
  | zero => simp [serPow]
  | succ k ih => rw [serPow, series_zSame_add_q_zDiff, ih, ← pow_succ]

/-! ### Edge replacement G[H] -/

abbrev repV (G H : TwoTerm) : Type :=
  G.V ⊕ (G.E × {x : H.V // x ≠ H.s ∧ x ≠ H.t})

def repIn (G H : TwoTerm) (e : G.E) (x : H.V) : repV G H :=
  if h1 : x = H.s then Sum.inl (G.a e)
  else if h2 : x = H.t then Sum.inl (G.b e)
  else Sum.inr (e, ⟨x, h1, h2⟩)

abbrev replaceEdges (G H : TwoTerm) : TwoTerm where
  V := repV G H
  E := G.E × H.E
  a := fun p => repIn G H p.1 (H.a p.2)
  b := fun p => repIn G H p.1 (H.b p.2)
  s := Sum.inl G.s
  t := Sum.inl G.t
  hst := fun h => G.hst (Sum.inl.inj h)

lemma repIn_inj {G H : TwoTerm} (hG : G.Loopless) (e : G.E) :
    Function.Injective (repIn G H e) := by
  intro x₁ x₂ h
  by_cases h1 : x₁ = H.s <;> by_cases h2 : x₁ = H.t <;>
  by_cases h3 : x₂ = H.s <;> by_cases h4 : x₂ = H.t <;>
  simp_all [repIn, hG e, (hG e).symm]

lemma replaceEdges_loopless {G H : TwoTerm} (hG : G.Loopless) (hH : H.Loopless) :
    (replaceEdges G H).Loopless := by
  rintro ⟨e, j⟩ h
  exact hH j (repIn_inj hG e h)

lemma repIn_eq_inl {G H : TwoTerm} (e : G.E) (x : H.V) (u : G.V)
    (h : repIn G H e x = Sum.inl u) :
    (x = H.s ∧ u = G.a e) ∨ (x = H.t ∧ u = G.b e) := by
  by_cases h1 : x = H.s
  · subst h1; simp only [repIn, ↓reduceDIte, Sum.inl.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  · by_cases h2 : x = H.t
    · subst h2; simp only [repIn, h1, ↓reduceDIte, Sum.inl.injEq] at h; exact Or.inr ⟨rfl, h.symm⟩
    · simp [repIn, h1, h2] at h

lemma repIn_eq_inr {G H : TwoTerm} (e : G.E) (x : H.V)
    (e' : G.E) (y : {z : H.V // z ≠ H.s ∧ z ≠ H.t})
    (h : repIn G H e x = Sum.inr (e', y)) : e = e' ∧ x = y.1 := by
  by_cases h1 : x = H.s
  · simp [repIn, h1] at h
  · by_cases h2 : x = H.t
    · subst h2; simp [repIn, h1] at h
    · simp only [repIn, h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, congrArg Subtype.val h.2⟩

lemma replaceEdges_noDirectEdge {G H : TwoTerm} (hG : G.NoDirectEdge) :
    (replaceEdges G H).NoDirectEdge := by
  rintro ⟨e, j⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · rcases repIn_eq_inl e (H.a j) G.s ha with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases repIn_eq_inl e (H.b j) G.t hb with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact G.hst (h1.trans h2.symm)
    · exact hG e (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact hG e (Or.inr ⟨h2.symm, h1.symm⟩)
    · exact G.hst (h1.trans h2.symm)
  · rcases repIn_eq_inl e (H.a j) G.t ha with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases repIn_eq_inl e (H.b j) G.s hb with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact G.hst (h2.trans h1.symm)
    · exact hG e (Or.inr ⟨h1.symm, h2.symm⟩)
    · exact hG e (Or.inl ⟨h2.symm, h1.symm⟩)
    · exact G.hst (h2.trans h1.symm)

def repFiber {G H : TwoTerm} (B : Finset (G.E × H.E)) (e : G.E) : Finset H.E :=
  (Finset.univ : Finset H.E).filter (fun j => (e, j) ∈ B)

def repActive (G H : TwoTerm) (B : Finset (G.E × H.E)) : Finset G.E :=
  (Finset.univ : Finset G.E).filter (fun e => (graphOf H.a H.b (repFiber B e)).Reachable H.s H.t)

lemma replaceEdges_reach_and_intComp {G H : TwoTerm} (hG : G.Loopless) (B : Finset (G.E × H.E)) :
    let R := replaceEdges G H
    let A := repActive G H B
    ((graphOf R.a R.b B).Reachable R.s R.t ↔ (graphOf G.a G.b A).Reachable G.s G.t) ∧
    R.intComp B = G.intComp A + ∑ e : G.E, H.intComp (repFiber B e) := by
  intro R A
  let gG := graphOf G.a G.b A
  let gR := graphOf R.a R.b B
  let gH : G.E → SimpleGraph H.V := fun e => graphOf H.a H.b (repFiber B e)
  have hHs : ∀ e, repIn G H e H.s = Sum.inl (G.a e) := fun e => by simp [repIn]
  have hHt : ∀ e, repIn G H e H.t = Sum.inl (G.b e) := fun e => by simp [repIn, H.hst.symm]
  have hH_adj : ∀ e u w, (gH e).Adj u w → gR.Adj (repIn G H e u) (repIn G H e w) := by
    intro e u w hadj
    rw [graphOf_adj] at hadj ⊢
    rcases hadj with ⟨hne, j, hj, hpair⟩
    have hjB : (e, j) ∈ B := (Finset.mem_filter.mp hj).2
    refine ⟨fun h => hne (repIn_inj hG e h), (e, j), hjB, ?_⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hH_reach : ∀ e u w, (gH e).Reachable u w → gR.Reachable (repIn G H e u) (repIn G H e w) := by
    intro e u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hH_adj e _ _ hadj).reachable.trans ih
  have hG_reach : ∀ u w, gG.Reachable u w → gR.Reachable (Sum.inl u) (Sum.inl w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ _ hadj _ ih =>
      rw [graphOf_adj] at hadj
      rcases hadj with ⟨_, e, he, hpair⟩
      have hre : (gH e).Reachable H.s H.t := (Finset.mem_filter.mp he).2
      have hab : gR.Reachable (Sum.inl (G.a e)) (Sum.inl (G.b e)) := by
        rw [← hHs e, ← hHt e]; exact hH_reach e _ _ hre
      have h12 : gR.Reachable (Sum.inl u₁) (Sum.inl u₂) := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      exact h12.trans ih
  have hstep_cls : ∀ u w : R.V, gR.Adj u w →
      ∃ e x₁ x₂, u = repIn G H e x₁ ∧ w = repIn G H e x₂ ∧ (gH e).Adj x₁ x₂ := by
    intro u w hadj
    rw [graphOf_adj] at hadj
    rcases hadj with ⟨hne, ⟨e, j⟩, hej, hpair⟩
    have hj : j ∈ repFiber B e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e, H.a j, H.b j, rfl, rfl, (graphOf_adj H.a H.b _ _ _).mpr
        ⟨fun h => hne (congrArg (repIn G H e) h), j, hj, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨e, H.b j, H.a j, rfl, rfl, (graphOf_adj H.a H.b _ _ _).mpr
        ⟨fun h => hne (congrArg (repIn G H e) h), j, hj, Or.inr ⟨rfl, rfl⟩⟩⟩
  -- For an internal vertex x₀ in fiber e₀ not reaching H.s or H.t, walks stay inside fiber e₀
  have hInt_closed : ∀ (e₀ : G.E) (x₀ : H.V),
      ¬ (gH e₀).Reachable x₀ H.s → ¬ (gH e₀).Reachable x₀ H.t →
      ∀ v, gR.Reachable (repIn G H e₀ x₀) v →
        ∃ x, v = repIn G H e₀ x ∧ (gH e₀).Reachable x₀ x := by
    intro e₀ x₀ hns hnt v ⟨p⟩
    let S : Set R.V := {w | ∃ x, w = repIn G H e₀ x ∧ (gH e₀).Reachable x₀ x}
    have hclosed : ∀ u w, u ∈ S → gR.Adj u w → w ∈ S := by
      intro u w ⟨x, hu, hrx⟩ hadj
      rcases hstep_cls u w hadj with ⟨e, x₁, x₂, hx, hw, he_adj⟩
      have hxs : x ≠ H.s := fun h => hns (h ▸ hrx)
      have hxt : x ≠ H.t := fun h => hnt (h ▸ hrx)
      have heq : repIn G H e x₁ = Sum.inr (e₀, ⟨x, hxs, hxt⟩) := by
        simpa [repIn, hxs, hxt] using hx.symm.trans hu
      rcases repIn_eq_inr e x₁ e₀ ⟨x, hxs, hxt⟩ heq with ⟨rfl, rfl⟩
      exact ⟨x₂, hw, hrx.trans he_adj.reachable⟩
    have hwalk : ∀ {u w}, gR.Walk u w → u ∈ S → w ∈ S := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p ⟨x₀, rfl, SimpleGraph.Reachable.refl _⟩
  -- For a vertex u₀ : G.V, characterize what Sum.inl u₀ can reach in gR
  have hG_reach_back : ∀ u₀ : G.V, ∀ v : R.V, gR.Reachable (Sum.inl u₀) v →
      (∃ u, v = Sum.inl u ∧ gG.Reachable u₀ u) ∨
      (∃ e x, v = repIn G H e x ∧
        ((gG.Reachable u₀ (G.a e) ∧ (gH e).Reachable H.s x) ∨
         (gG.Reachable u₀ (G.b e) ∧ (gH e).Reachable H.t x))) := by
    intro u₀ v ⟨p⟩
    let S : Set R.V :=
      {w | (∃ u, w = Sum.inl u ∧ gG.Reachable u₀ u) ∨
           (∃ e x, w = repIn G H e x ∧
             ((gG.Reachable u₀ (G.a e) ∧ (gH e).Reachable H.s x) ∨
              (gG.Reachable u₀ (G.b e) ∧ (gH e).Reachable H.t x)))}
    have hclosed : ∀ u w, u ∈ S → gR.Adj u w → w ∈ S := by
      intro u w hu hadj
      rcases hstep_cls u w hadj with ⟨e, x₁, x₂, hx, hw, he_adj⟩
      have hfrom_inl : ∀ u' : G.V, Sum.inl u' = repIn G H e x₁ → gG.Reachable u₀ u' → w ∈ S := by
        intro u' hEq hru
        rcases repIn_eq_inl e x₁ u' hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨e, x₂, hw, Or.inl ⟨hru, he_adj.reachable⟩⟩
        · exact Or.inr ⟨e, x₂, hw, Or.inr ⟨hru, he_adj.reachable⟩⟩
      have hfrom_rep : (gG.Reachable u₀ (G.a e) ∧ (gH e).Reachable H.s x₂) ∨
                       (gG.Reachable u₀ (G.b e) ∧ (gH e).Reachable H.t x₂) → w ∈ S := by
        intro hcond
        by_cases hx2s : x₂ = H.s
        · subst hx2s
          have hw' : w = Sum.inl (G.a e) := hw.trans (hHs e)
          rcases hcond with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨G.a e, hw', h1⟩
          · have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩
            have hba : gG.Reachable (G.b e) (G.a e) :=
              ((graphOf_adj G.a G.b A (G.b e) (G.a e)).mpr
                ⟨(hG e).symm, e, heA, Or.inr ⟨rfl, rfl⟩⟩).reachable
            exact Or.inl ⟨G.a e, hw', h1.trans hba⟩
        · by_cases hx2t : x₂ = H.t
          · subst hx2t
            have hw' : w = Sum.inl (G.b e) := hw.trans (hHt e)
            rcases hcond with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
              have hab : gG.Reachable (G.a e) (G.b e) :=
                ((graphOf_adj G.a G.b A (G.a e) (G.b e)).mpr
                  ⟨hG e, e, heA, Or.inl ⟨rfl, rfl⟩⟩).reachable
              exact Or.inl ⟨G.b e, hw', h1.trans hab⟩
            · exact Or.inl ⟨G.b e, hw', h1⟩
          · exact Or.inr ⟨e, x₂, hw, hcond⟩
      rcases hu with ⟨u', hu', hru⟩ | ⟨e', x', hu', hcond⟩
      · exact hfrom_inl u' (hu'.symm.trans hx) hru
      · by_cases hx's : x' = H.s
        · subst hx's
          have hu'' : u = Sum.inl (G.a e') := hu'.trans (hHs e')
          have hru : gG.Reachable u₀ (G.a e') := by
            rcases hcond with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact h1
            · have heA : e' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩
              exact h1.trans ((graphOf_adj G.a G.b A (G.b e') (G.a e')).mpr
                ⟨(hG e').symm, e', heA, Or.inr ⟨rfl, rfl⟩⟩).reachable
          exact hfrom_inl (G.a e') (hu''.symm.trans hx) hru
        · by_cases hx't : x' = H.t
          · subst hx't
            have hu'' : u = Sum.inl (G.b e') := hu'.trans (hHt e')
            have hru : gG.Reachable u₀ (G.b e') := by
              rcases hcond with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have heA : e' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                exact h1.trans ((graphOf_adj G.a G.b A (G.a e') (G.b e')).mpr
                  ⟨hG e', e', heA, Or.inl ⟨rfl, rfl⟩⟩).reachable
              · exact h1
            exact hfrom_inl (G.b e') (hu''.symm.trans hx) hru
          · have heq : repIn G H e x₁ = Sum.inr (e', ⟨x', hx's, hx't⟩) := by
              simpa [repIn, hx's, hx't] using hx.symm.trans hu'
            rcases repIn_eq_inr e x₁ e' ⟨x', hx's, hx't⟩ heq with ⟨rfl, rfl⟩
            exact hfrom_rep (by
              rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2.trans he_adj.reachable⟩
              · exact Or.inr ⟨h1, h2.trans he_adj.reachable⟩)
    have hwalk : ∀ {u w}, gR.Walk u w → u ∈ S → w ∈ S := by
      intro u w p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hclosed _ _ hu hadj)
    exact hwalk p (Or.inl ⟨u₀, rfl, SimpleGraph.Reachable.refl _⟩)
  have hinl_reach_iff : ∀ u₁ u₂ : G.V, gR.Reachable (Sum.inl u₁) (Sum.inl u₂) ↔ gG.Reachable u₁ u₂ := by
    intro u₁ u₂
    constructor
    · intro hr
      rcases hG_reach_back u₁ (Sum.inl u₂) hr with ⟨u, hu, hru⟩ | ⟨e, x, hx, hcond⟩
      · exact Sum.inl.inj hu ▸ hru
      · rcases repIn_eq_inl e x u₂ hx.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hcond with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩
            exact h1.trans ((graphOf_adj G.a G.b A (G.b e) (G.a e)).mpr
              ⟨(hG e).symm, e, heA, Or.inr ⟨rfl, rfl⟩⟩).reachable
        · rcases hcond with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
            exact h1.trans ((graphOf_adj G.a G.b A (G.a e) (G.b e)).mpr
              ⟨hG e, e, heA, Or.inl ⟨rfl, rfl⟩⟩).reachable
          · exact h1
    · exact hG_reach u₁ u₂
  have hst_iff : gR.Reachable R.s R.t ↔ gG.Reachable G.s G.t := hinl_reach_iff G.s G.t
  -- Bijection on connected components: gR.ConnectedComponent ≃ gG.ConnectedComponent ⊕ Σ e, interior comps of gH e
  let φ : gG.ConnectedComponent ⊕
          (Σ e : G.E, {c : (gH e).ConnectedComponent //
            c ≠ (gH e).connectedComponentMk H.s ∧ c ≠ (gH e).connectedComponentMk H.t}) →
          gR.ConnectedComponent := fun s =>
    match s with
    | Sum.inl c =>
      Quot.lift (fun u => gR.connectedComponentMk (Sum.inl u))
        (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hG_reach _ _ hr)) c
    | Sum.inr ⟨e, ⟨c, _⟩⟩ =>
      Quot.lift (fun x => gR.connectedComponentMk (repIn G H e x))
        (fun _ _ hr => SimpleGraph.ConnectedComponent.sound (hH_reach e _ _ hr)) c
  have hbij : Function.Bijective φ := by
    constructor
    · rintro (c₁ | ⟨e₁, ⟨c₁, hc₁⟩⟩) (c₂ | ⟨e₂, ⟨c₂, hc₂⟩⟩) h
      · congr 1
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ u₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ u₂ =>
            exact SimpleGraph.ConnectedComponent.sound
              ((hinl_reach_iff u₁ u₂).mp (SimpleGraph.ConnectedComponent.exact h))
      · exfalso
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ u₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ x₂ =>
            have hns : ¬ (gH e₂).Reachable x₂ H.s := fun hr => hc₂.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ (gH e₂).Reachable x₂ H.t := fun hr => hc₂.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hInt_closed e₂ x₂ hns hnt (Sum.inl u₁) (SimpleGraph.ConnectedComponent.exact h).symm with ⟨z, hz, hrz⟩
            rcases repIn_eq_inl e₂ z u₁ hz.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hns hrz
            · exact hnt hrz
      · exfalso
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ u₂ =>
            have hns : ¬ (gH e₁).Reachable x₁ H.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt : ¬ (gH e₁).Reachable x₁ H.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hInt_closed e₁ x₁ hns hnt (Sum.inl u₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
            rcases repIn_eq_inl e₁ z u₂ hz.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hns hrz
            · exact hnt hrz
      · congr 1
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ x₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ x₂ =>
            have hns₁ : ¬ (gH e₁).Reachable x₁ H.s := fun hr => hc₁.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt₁ : ¬ (gH e₁).Reachable x₁ H.t := fun hr => hc₁.2 (SimpleGraph.ConnectedComponent.sound hr)
            have hns₂ : ¬ (gH e₂).Reachable x₂ H.s := fun hr => hc₂.1 (SimpleGraph.ConnectedComponent.sound hr)
            have hnt₂ : ¬ (gH e₂).Reachable x₂ H.t := fun hr => hc₂.2 (SimpleGraph.ConnectedComponent.sound hr)
            rcases hInt_closed e₁ x₁ hns₁ hnt₁ (repIn G H e₂ x₂) (SimpleGraph.ConnectedComponent.exact h) with ⟨z, hz, hrz⟩
            have hx2s : x₂ ≠ H.s := fun h0 => hns₂ (h0 ▸ SimpleGraph.Reachable.refl _)
            have hx2t : x₂ ≠ H.t := fun h0 => hnt₂ (h0 ▸ SimpleGraph.Reachable.refl _)
            have hz' : repIn G H e₁ z = Sum.inr (e₂, ⟨x₂, hx2s, hx2t⟩) := by
              simpa [repIn, hx2s, hx2t] using hz.symm
            rcases repIn_eq_inr e₁ z e₂ ⟨x₂, hx2s, hx2t⟩ hz' with ⟨rfl, rfl⟩
            congr 1; apply Subtype.ext
            exact SimpleGraph.ConnectedComponent.sound hrz
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        rcases v with u | ⟨e, ⟨x, hxs, hxt⟩⟩
        · exact ⟨Sum.inl (gG.connectedComponentMk u), rfl⟩
        · have hv : Sum.inr (e, ⟨x, hxs, hxt⟩) = repIn G H e x := by simp [repIn, hxs, hxt]
          by_cases h1 : (gH e).Reachable x H.s
          · refine ⟨Sum.inl (gG.connectedComponentMk (G.a e)), ?_⟩
            change gR.connectedComponentMk (Sum.inl (G.a e)) = gR.connectedComponentMk (Sum.inr (e, ⟨x, hxs, hxt⟩))
            rw [hv, ← hHs e]
            exact SimpleGraph.ConnectedComponent.sound (hH_reach e _ _ h1.symm)
          · by_cases h2 : (gH e).Reachable x H.t
            · refine ⟨Sum.inl (gG.connectedComponentMk (G.b e)), ?_⟩
              change gR.connectedComponentMk (Sum.inl (G.b e)) = gR.connectedComponentMk (Sum.inr (e, ⟨x, hxs, hxt⟩))
              rw [hv, ← hHt e]
              exact SimpleGraph.ConnectedComponent.sound (hH_reach e _ _ h2.symm)
            · have hc1 : (gH e).connectedComponentMk x ≠ (gH e).connectedComponentMk H.s :=
                fun h => h1 (SimpleGraph.ConnectedComponent.exact h)
              have hc2 : (gH e).connectedComponentMk x ≠ (gH e).connectedComponentMk H.t :=
                fun h => h2 (SimpleGraph.ConnectedComponent.exact h)
              refine ⟨Sum.inr ⟨e, ⟨(gH e).connectedComponentMk x, hc1, hc2⟩⟩, ?_⟩
              exact congrArg gR.connectedComponentMk hv.symm
  have hcomp_eq : comp R.a R.b B = comp G.a G.b A + ∑ e : G.E, H.intComp (repFiber B e) := by
    have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
    rw [comp, comp, ← hcard, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma,
      Nat.card_eq_fintype_card]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [intComp, Nat.card_eq_fintype_card]
  refine ⟨hst_iff, ?_⟩
  by_cases hr : gG.Reachable G.s G.t
  · have hrR : gR.Reachable R.s R.t := hst_iff.mpr hr
    have c1 := comp_eq_intComp_add_one G A hr
    have c2 := comp_eq_intComp_add_one R B hrR
    omega
  · have hrR : ¬ gR.Reachable R.s R.t := fun h => hr (hst_iff.mp h)
    have c1 := comp_eq_intComp_add_two G A hr
    have c2 := comp_eq_intComp_add_two R B hrR
    omega

lemma replaceEdges_sum_fiber {G H : TwoTerm} (hG : G.Loopless) (P : Finset G.E → Prop) (q v : ℝ) :
    ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter (fun B => P (repActive G H B)),
        q ^ (replaceEdges G H).intComp B * v ^ B.card =
      ∑ A ∈ (Finset.univ : Finset G.E).powerset.filter P,
        q ^ G.intComp A * (H.zSame q v) ^ A.card * (H.zDiff q v) ^ (Fintype.card G.E - A.card) := by
  have hpart :
      ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter (fun B => P (repActive G H B)),
        q ^ (replaceEdges G H).intComp B * v ^ B.card =
      ∑ A ∈ (Finset.univ : Finset G.E).powerset.filter P,
        ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter (fun B => repActive G H B = A),
          q ^ (replaceEdges G H).intComp B * v ^ B.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := repActive G H) (t := (Finset.univ : Finset G.E).powerset.filter P)]
    · refine Finset.sum_congr rfl ?_
      intro A hA
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      have hPA : P A := (Finset.mem_filter.mp hA).2
      constructor
      · rintro ⟨_, hEq⟩; exact hEq
      · intro hEq; exact ⟨hEq.symm ▸ hPA, hEq⟩
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hB ⊢
      exact hB
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro A _
  -- For fixed A, subsets B with repActive G H B = A correspond to functions f : G.E → Finset H.E
  -- with f e ∈ if e ∈ A then H.sameSet else H.diffSet
  let fam : G.E → Finset (Finset H.E) := fun e => if e ∈ A then H.sameSet else H.diffSet
  have hinner :
      ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter (fun B => repActive G H B = A),
        q ^ (replaceEdges G H).intComp B * v ^ B.card =
      q ^ G.intComp A *
        ∑ f ∈ Fintype.piFinset fam, ∏ e : G.E, (q ^ H.intComp (f e) * v ^ (f e).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun B e => repFiber B e)
      (fun f => (Finset.univ : Finset (G.E × H.E)).filter (fun p => p.2 ∈ f p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro B hB
      have hAct : repActive G H B = A := (Finset.mem_filter.mp hB).2
      rw [Fintype.mem_piFinset]
      intro e
      by_cases he : e ∈ A
      · simp only [fam, he, ↓reduceIte, sameSet, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and]
        rw [← hAct] at he
        exact (Finset.mem_filter.mp he).2
      · simp only [fam, he, ↓reduceIte, diffSet, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and]
        rw [← hAct] at he
        simpa [repActive] using he
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      ext e
      have hfib : repFiber ((Finset.univ : Finset (G.E × H.E)).filter (fun p => p.2 ∈ f p.1)) e = f e := by
        ext j; simp [repFiber]
      simp only [repActive, Finset.mem_filter, Finset.mem_univ, true_and, hfib]
      have hfe := hf e
      by_cases he : e ∈ A
      · simp only [fam, he, ↓reduceIte, sameSet, Finset.mem_filter] at hfe
        exact iff_of_true hfe.2 he
      · simp only [fam, he, ↓reduceIte, diffSet, Finset.mem_filter] at hfe
        exact iff_of_false hfe.2 he
    · intro B _
      ext ⟨e, j⟩; simp [repFiber]
    · intro f _
      ext e j; simp [repFiber]
    · intro B hB
      have hAct : repActive G H B = A := (Finset.mem_filter.mp hB).2
      have hcomp := (replaceEdges_reach_and_intComp hG B).2
      rw [hAct] at hcomp
      have hcard : B.card = ∑ e : G.E, (repFiber B e).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B) (t := (Finset.univ : Finset G.E))
          (fun _ _ => Finset.mem_univ _)
        rw [h1]
        refine Finset.sum_congr rfl ?_
        intro e _
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨e', j⟩ hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hmem, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        · intro ⟨e₁, j₁⟩ h1 ⟨e₂, j₂⟩ h2 hEq
          simp only [Finset.mem_filter] at h1 h2
          rcases h1 with ⟨_, rfl⟩
          rcases h2 with ⟨_, rfl⟩
          exact Prod.ext rfl hEq
        · intro j hj
          exact ⟨(e, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
      rw [hcomp, hcard, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum]
      ring
  have hps : ∑ f ∈ Fintype.piFinset fam, ∏ e : G.E, (q ^ H.intComp (f e) * v ^ (f e).card) =
      ∏ e : G.E, ∑ s ∈ fam e, (q ^ H.intComp s * v ^ s.card) :=
    (Finset.prod_univ_sum (t := fam) (f := fun _ s => q ^ H.intComp s * v ^ s.card)).symm
  rw [hinner, hps]
  have hprod :
      ∏ e : G.E, ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card =
        (H.zSame q v) ^ A.card * (H.zDiff q v) ^ (Fintype.card G.E - A.card) := by
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset G.E)
      (fun e => e ∈ A) (fun e => ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card)).symm
    rw [hsplit]
    have h1 : ∏ e ∈ (Finset.univ : Finset G.E).filter (fun e => e ∈ A),
        ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card = (H.zSame q v) ^ A.card := by
      have hfilt : (Finset.univ : Finset G.E).filter (fun e => e ∈ A) = A := by ext e; simp
      rw [hfilt]
      calc
        ∏ e ∈ A, ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card
          = ∏ _e ∈ A, H.zSame q v := by
              refine Finset.prod_congr rfl ?_
              intro e he; simp [fam, he, zSame]
        _ = (H.zSame q v) ^ A.card := Finset.prod_const _
    have h2 : ∏ e ∈ (Finset.univ : Finset G.E).filter (fun e => e ∉ A),
        ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card =
        (H.zDiff q v) ^ (Fintype.card G.E - A.card) := by
      have hcard : ((Finset.univ : Finset G.E).filter (fun e => e ∉ A)).card =
          Fintype.card G.E - A.card := by
        rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have : (Finset.univ : Finset G.E).filter (fun e => e ∈ A) = A := by ext e; simp
        simp [this]
      calc
        ∏ e ∈ (Finset.univ : Finset G.E).filter (fun e => e ∉ A),
            ∑ s ∈ fam e, q ^ H.intComp s * v ^ s.card
          = ∏ _e ∈ (Finset.univ : Finset G.E).filter (fun e => e ∉ A), H.zDiff q v := by
              refine Finset.prod_congr rfl ?_
              intro e he
              have hne : e ∉ A := (Finset.mem_filter.mp he).2
              simp [fam, hne, zDiff]
        _ = (H.zDiff q v) ^ ((Finset.univ : Finset G.E).filter (fun e => e ∉ A)).card :=
            Finset.prod_const _
        _ = (H.zDiff q v) ^ (Fintype.card G.E - A.card) := by rw [hcard]
    rw [h1, h2]
  rw [hprod]; ring

lemma replaceEdges_zSame {G H : TwoTerm} (hG : G.Loopless) (q v : ℝ) (hzd : H.zDiff q v ≠ 0) :
    (replaceEdges G H).zSame q v =
      (H.zDiff q v) ^ Fintype.card G.E * G.zSame q (H.vEff q v) := by
  have h1 := replaceEdges_sum_fiber (H := H) hG (fun A => (graphOf G.a G.b A).Reachable G.s G.t) q v
  have hlhs : (replaceEdges G H).zSame q v =
      ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter
        (fun B => (graphOf G.a G.b (repActive G H B)).Reachable G.s G.t),
        q ^ (replaceEdges G H).intComp B * v ^ B.card := by
    unfold zSame sameSet
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact (replaceEdges_reach_and_intComp hG B).1
  rw [hlhs, show ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter
        (fun B => (graphOf G.a G.b (repActive G H B)).Reachable G.s G.t),
        q ^ (replaceEdges G H).intComp B * v ^ B.card =
      ∑ A ∈ G.sameSet,
        q ^ G.intComp A * (H.zSame q v) ^ A.card * (H.zDiff q v) ^ (Fintype.card G.E - A.card) by
    convert h1 using 2
    · ext B; simp
    · ext A; simp [sameSet]]
  conv_rhs => rw [zSame, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  have hle : A.card ≤ Fintype.card G.E := Finset.card_le_univ A
  dsimp only [vEff]
  rw [div_pow]
  field_simp [hzd]
  rw [mul_assoc (q ^ G.intComp A * H.zSame q v ^ A.card), ← pow_add, Nat.sub_add_cancel hle]

lemma replaceEdges_zDiff {G H : TwoTerm} (hG : G.Loopless) (q v : ℝ) (hzd : H.zDiff q v ≠ 0) :
    (replaceEdges G H).zDiff q v =
      (H.zDiff q v) ^ Fintype.card G.E * G.zDiff q (H.vEff q v) := by
  have h1 := replaceEdges_sum_fiber (H := H) hG (fun A => ¬ (graphOf G.a G.b A).Reachable G.s G.t) q v
  have hlhs : (replaceEdges G H).zDiff q v =
      ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter
        (fun B => ¬ (graphOf G.a G.b (repActive G H B)).Reachable G.s G.t),
        q ^ (replaceEdges G H).intComp B * v ^ B.card := by
    unfold zDiff diffSet
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact not_congr (replaceEdges_reach_and_intComp hG B).1
  rw [hlhs, show ∑ B ∈ (Finset.univ : Finset (G.E × H.E)).powerset.filter
        (fun B => ¬ (graphOf G.a G.b (repActive G H B)).Reachable G.s G.t),
        q ^ (replaceEdges G H).intComp B * v ^ B.card =
      ∑ A ∈ G.diffSet,
        q ^ G.intComp A * (H.zSame q v) ^ A.card * (H.zDiff q v) ^ (Fintype.card G.E - A.card) by
    convert h1 using 2
    · ext B; simp
    · ext A; simp [diffSet]]
  conv_rhs => arg 2; rw [zDiff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  have hle : A.card ≤ Fintype.card G.E := Finset.card_le_univ A
  dsimp only [vEff]
  rw [div_pow]
  field_simp [hzd]
  rw [mul_assoc (q ^ G.intComp A * H.zSame q v ^ A.card), ← pow_add, Nat.sub_add_cancel hle]

/-! ## Section 3: Thomassen IVT lemma, Parallel Engine, and Series Engine -/

lemma exists_zero_of_ratio_ne {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    {a b c : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Icc q₁ q₂))
    (hb_cont : ContinuousOn b (Set.Icc q₁ q₂))
    (hc_cont : ContinuousOn c (Set.Icc q₁ q₂))
    (ha_gt : ∀ q ∈ Set.Icc q₁ q₂, 1 < a q)
    (hb_pos : ∀ q ∈ Set.Icc q₁ q₂, 0 < b q)
    (hb_lt : ∀ q ∈ Set.Icc q₁ q₂, b q < 1)
    (hc_pos : ∀ q ∈ Set.Icc q₁ q₂, 0 < c q)
    (hratio : Real.log (a q₁) / (-Real.log (b q₁)) ≠ Real.log (a q₂) / (-Real.log (b q₂)))
    (ps pt : Bool) :
    ∃ (s t : ℕ) (q' : ℝ),
      1 ≤ s ∧ 1 ≤ t ∧
      (s % 2 = if ps then 1 else 0) ∧
      (t % 2 = if pt then 1 else 0) ∧
      q' ∈ Set.Icc q₁ q₂ ∧
      a q' ^ s * b q' ^ t = c q' := by
  have hq1_mem : q₁ ∈ Set.Icc q₁ q₂ := ⟨le_refl _, le_of_lt hq⟩
  have hq2_mem : q₂ ∈ Set.Icc q₁ q₂ := ⟨le_of_lt hq, le_refl _⟩
  have hla1 : 0 < Real.log (a q₁) := Real.log_pos (ha_gt q₁ hq1_mem)
  have hla2 : 0 < Real.log (a q₂) := Real.log_pos (ha_gt q₂ hq2_mem)
  have hlb1 : 0 < -Real.log (b q₁) := neg_pos.mpr (Real.log_neg (hb_pos q₁ hq1_mem) (hb_lt q₁ hq1_mem))
  have hlb2 : 0 < -Real.log (b q₂) := neg_pos.mpr (Real.log_neg (hb_pos q₂ hq2_mem) (hb_lt q₂ hq2_mem))
  let r₁ := Real.log (a q₁) / (-Real.log (b q₁))
  let r₂ := Real.log (a q₂) / (-Real.log (b q₂))
  have hr1_pos : 0 < r₁ := div_pos hla1 hlb1
  have hr2_pos : 0 < r₂ := div_pos hla2 hlb2
  let M := max |Real.log (c q₁) / (-Real.log (b q₁))| |Real.log (c q₂) / (-Real.log (b q₂))|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM1 : |Real.log (c q₁) / (-Real.log (b q₁))| ≤ M := le_max_left _ _
  have hM2 : |Real.log (c q₂) / (-Real.log (b q₂))| ≤ M := le_max_right _ _
  -- Helper to pick s, t when one endpoint has strictly smaller ratio
  have hchoose : ∀ (lo hi : ℝ), 0 < lo → lo < hi →
      ∃ (s t : ℕ), 1 ≤ s ∧ 1 ≤ t ∧
        (s % 2 = if ps then 1 else 0) ∧
        (t % 2 = if pt then 1 else 0) ∧
        (s : ℝ) * lo + M < (t : ℝ) ∧ (t : ℝ) < (s : ℝ) * hi - M := by
    intro lo hi hlo hlt
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M + 5) / (hi - lo))
    let s : ℕ := if ps then 2 * k + 1 else 2 * k + 2
    have hs1 : 1 ≤ s := by dsimp [s]; split_ifs <;> omega
    have hs_par : s % 2 = if ps then 1 else 0 := by dsimp [s]; split_ifs <;> omega
    have hs_ge : (2 * M + 5) / (hi - lo) < (s : ℝ) := by
      have hk_le : (k : ℝ) ≤ (s : ℝ) := by
        dsimp [s]; split_ifs <;> push_cast <;> linarith
      linarith
    have hgap : 2 * M + 5 < (s : ℝ) * (hi - lo) := by
      have hpos : 0 < hi - lo := sub_pos.mpr hlt
      exact (div_lt_iff₀ hpos).mp hs_ge
    let L : ℝ := (s : ℝ) * lo + M
    have hL_pos : 0 < L := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    let m : ℕ := Nat.floor L + 1
    have hm1 : 1 ≤ m := by omega
    have hm_gt : L < (m : ℝ) := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one L
    have hm_le : (m : ℝ) ≤ L + 1 := by
      dsimp [m]; push_cast
      have := Nat.floor_le (le_of_lt hL_pos)
      linarith
    let t : ℕ := if m % 2 = (if pt then 1 else 0) then m else m + 1
    have ht1 : 1 ≤ t := by dsimp [t]; split_ifs <;> omega
    have ht_par : t % 2 = if pt then 1 else 0 := by dsimp [t]; split_ifs <;> cases pt <;> omega
    have ht_gt : L < (t : ℝ) := by
      dsimp [t]; split_ifs
      all_goals first | exact hm_gt | (push_cast; linarith)
    have ht_lt : (t : ℝ) < (s : ℝ) * hi - M := by
      have ht_le : (t : ℝ) ≤ (m : ℝ) + 1 := by
        dsimp [t]; split_ifs <;> push_cast <;> linarith
      linarith
    exact ⟨s, t, hs1, ht1, hs_par, ht_par, ht_gt, ht_lt⟩
  have hcont_g : ∀ s t : ℕ, ContinuousOn (fun q => a q ^ s * b q ^ t - c q) (Set.Icc q₁ q₂) :=
    fun s t => ((ha_cont.pow s).mul (hb_cont.pow t)).sub hc_cont
  have hsign_lt : ∀ (s t : ℕ) (q : ℝ), q ∈ Set.Icc q₁ q₂ →
      (s : ℝ) * (Real.log (a q) / (-Real.log (b q))) + |Real.log (c q) / (-Real.log (b q))| < (t : ℝ) →
      a q ^ s * b q ^ t < c q := by
    intro s t q hq_mem hlt
    have ha' := lt_trans zero_lt_one (ha_gt q hq_mem)
    have hb' := hb_pos q hq_mem
    have hc' := hc_pos q hq_mem
    have hlb : 0 < -Real.log (b q) := neg_pos.mpr (Real.log_neg hb' (hb_lt q hq_mem))
    have hlog_lt : Real.log (a q ^ s * b q ^ t) < Real.log (c q) := by
      rw [Real.log_mul (pow_ne_zero s (ne_of_gt ha')) (pow_ne_zero t (ne_of_gt hb')),
        Real.log_pow, Real.log_pow]
      have h1 : Real.log (c q) / (-Real.log (b q)) ≥ -|Real.log (c q) / (-Real.log (b q))| :=
        neg_abs_le _
      have h2 : (s : ℝ) * (Real.log (a q) / (-Real.log (b q))) - (t : ℝ) <
          Real.log (c q) / (-Real.log (b q)) := by linarith
      have h3 := mul_lt_mul_of_pos_right h2 hlb
      have hlb_ne : Real.log (b q) ≠ 0 := by linarith
      have hlhs : ((s : ℝ) * (Real.log (a q) / (-Real.log (b q))) - (t : ℝ)) * (-Real.log (b q)) =
          (s : ℝ) * Real.log (a q) + (t : ℝ) * Real.log (b q) := by
        field_simp [hlb_ne]; ring
      have hrhs : Real.log (c q) / (-Real.log (b q)) * (-Real.log (b q)) = Real.log (c q) := by
        field_simp [hlb_ne]
      linarith
    exact (Real.log_lt_log_iff (mul_pos (pow_pos ha' s) (pow_pos hb' t)) hc').mp hlog_lt
  have hsign_gt : ∀ (s t : ℕ) (q : ℝ), q ∈ Set.Icc q₁ q₂ →
      (t : ℝ) < (s : ℝ) * (Real.log (a q) / (-Real.log (b q))) - |Real.log (c q) / (-Real.log (b q))| →
      c q < a q ^ s * b q ^ t := by
    intro s t q hq_mem hlt
    have ha' := lt_trans zero_lt_one (ha_gt q hq_mem)
    have hb' := hb_pos q hq_mem
    have hc' := hc_pos q hq_mem
    have hlb : 0 < -Real.log (b q) := neg_pos.mpr (Real.log_neg hb' (hb_lt q hq_mem))
    have hlog_gt : Real.log (c q) < Real.log (a q ^ s * b q ^ t) := by
      rw [Real.log_mul (pow_ne_zero s (ne_of_gt ha')) (pow_ne_zero t (ne_of_gt hb')),
        Real.log_pow, Real.log_pow]
      have h1 : Real.log (c q) / (-Real.log (b q)) ≤ |Real.log (c q) / (-Real.log (b q))| :=
        le_abs_self _
      have h2 : Real.log (c q) / (-Real.log (b q)) <
          (s : ℝ) * (Real.log (a q) / (-Real.log (b q))) - (t : ℝ) := by linarith
      have h3 := mul_lt_mul_of_pos_right h2 hlb
      have hlb_ne : Real.log (b q) ≠ 0 := by linarith
      have hrhs : ((s : ℝ) * (Real.log (a q) / (-Real.log (b q))) - (t : ℝ)) * (-Real.log (b q)) =
          (s : ℝ) * Real.log (a q) + (t : ℝ) * Real.log (b q) := by
        field_simp [hlb_ne]; ring
      have hlhs : Real.log (c q) / (-Real.log (b q)) * (-Real.log (b q)) = Real.log (c q) := by
        field_simp [hlb_ne]
      linarith
    exact (Real.log_lt_log_iff hc' (mul_pos (pow_pos ha' s) (pow_pos hb' t))).mp hlog_gt
  rcases lt_or_gt_of_ne hratio with hlt | hgt
  · obtain ⟨s, t, hs1, ht1, hs_par, ht_par, h1, h2⟩ := hchoose r₁ r₂ hr1_pos hlt
    dsimp only [r₁, r₂] at h1 h2
    have hg1 : a q₁ ^ s * b q₁ ^ t - c q₁ < 0 := sub_neg.mpr (hsign_lt s t q₁ hq1_mem (by linarith))
    have hg2 : 0 < a q₂ ^ s * b q₂ ^ t - c q₂ := sub_pos.mpr (hsign_gt s t q₂ hq2_mem (by linarith))
    have hmem : (0 : ℝ) ∈ Set.Icc (a q₁ ^ s * b q₁ ^ t - c q₁) (a q₂ ^ s * b q₂ ^ t - c q₂) :=
      ⟨le_of_lt hg1, le_of_lt hg2⟩
    obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc (le_of_lt hq) (hcont_g s t) hmem
    exact ⟨s, t, q', hs1, ht1, hs_par, ht_par, hq'_mem, sub_eq_zero.mp hq'_eq⟩
  · obtain ⟨s, t, hs1, ht1, hs_par, ht_par, h1, h2⟩ := hchoose r₂ r₁ hr2_pos hgt
    dsimp only [r₁, r₂] at h1 h2
    have hg1 : 0 < a q₁ ^ s * b q₁ ^ t - c q₁ := sub_pos.mpr (hsign_gt s t q₁ hq1_mem (by linarith))
    have hg2 : a q₂ ^ s * b q₂ ^ t - c q₂ < 0 := sub_neg.mpr (hsign_lt s t q₂ hq2_mem (by linarith))
    have hmem : (0 : ℝ) ∈ Set.Icc (a q₂ ^ s * b q₂ ^ t - c q₂) (a q₁ ^ s * b q₁ ^ t - c q₁) :=
      ⟨le_of_lt hg2, le_of_lt hg1⟩
    obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc' (le_of_lt hq) (hcont_g s t) hmem
    exact ⟨s, t, q', hs1, ht1, hs_par, ht_par, hq'_mem, sub_eq_zero.mp hq'_eq⟩

/-! ### Polynomial representation and degree bounds for TwoTerm -/

def zSamePoly (G : TwoTerm) (v : ℝ) : Polynomial ℝ :=
  ∑ A ∈ G.sameSet, Polynomial.C (v ^ A.card) * Polynomial.X ^ G.intComp A

def zDiffPoly (G : TwoTerm) (v : ℝ) : Polynomial ℝ :=
  ∑ A ∈ G.diffSet, Polynomial.C (v ^ A.card) * Polynomial.X ^ G.intComp A

lemma eval_zSamePoly (G : TwoTerm) (q v : ℝ) :
    (G.zSamePoly v).eval q = G.zSame q v := by
  simp [zSamePoly, zSame, Polynomial.eval_finsetSum, mul_comm]

lemma eval_zDiffPoly (G : TwoTerm) (q v : ℝ) :
    (G.zDiffPoly v).eval q = G.zDiff q v := by
  simp [zDiffPoly, zDiff, Polynomial.eval_finsetSum, mul_comm]

lemma continuous_zSame_q (G : TwoTerm) (v : ℝ) : Continuous (fun q => G.zSame q v) := by
  have h : (fun q => G.zSame q v) = fun q => (G.zSamePoly v).eval q := by
    ext q; exact (G.eval_zSamePoly q v).symm
  rw [h]; exact (G.zSamePoly v).continuous

lemma continuous_zDiff_q (G : TwoTerm) (v : ℝ) : Continuous (fun q => G.zDiff q v) := by
  have h : (fun q => G.zDiff q v) = fun q => (G.zDiffPoly v).eval q := by
    ext q; exact (G.eval_zDiffPoly q v).symm
  rw [h]; exact (G.zDiffPoly v).continuous

lemma continuous_zSame_v (G : TwoTerm) (q : ℝ) : Continuous (fun v => G.zSame q v) := by
  unfold zSame
  exact continuous_finsetSum _ (fun A _ => continuous_const.mul (continuous_pow A.card))

lemma continuous_zDiff_v (G : TwoTerm) (q : ℝ) : Continuous (fun v => G.zDiff q v) := by
  unfold zDiff
  exact continuous_finsetSum _ (fun A _ => continuous_const.mul (continuous_pow A.card))

lemma eq_of_reachable_empty {V E : Type*} (a b : E → V) {u w : V}
    (h : (graphOf a b (∅ : Finset E)).Reachable u w) : u = w := by
  rcases h with ⟨p⟩
  cases p with
  | nil => rfl
  | cons hadj _ => simp [graphOf_adj] at hadj

lemma empty_mem_diffSet (G : TwoTerm) : (∅ : Finset G.E) ∈ G.diffSet := by
  simp only [diffSet, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
  intro hr
  exact G.hst (eq_of_reachable_empty G.a G.b hr)

lemma intComp_empty (G : TwoTerm) : G.intComp ∅ = Fintype.card G.V - 2 := by
  have hnr : ¬ (graphOf G.a G.b (∅ : Finset G.E)).Reachable G.s G.t := by
    have h := G.empty_mem_diffSet
    simpa [diffSet] using h
  have h1 := comp_eq_intComp_add_two G ∅ hnr
  have h2 := comp_empty G.a G.b
  omega

lemma comp_lt_card_of_nonempty {V E : Type*} [Fintype V] [DecidableEq E]
    (a b : E → V) (hloop : ∀ i, a i ≠ b i) {A : Finset E} (hne : A.Nonempty) :
    comp a b A < Fintype.card V := by
  obtain ⟨i, hi⟩ := hne
  have hsub : {i} ⊆ A := Finset.singleton_subset_iff.mpr hi
  have hle := comp_le_of_subset a b hsub
  have hnr : ¬ (graphOf a b (∅ : Finset E)).Reachable (a i) (b i) :=
    fun hr => hloop i (eq_of_reachable_empty a b hr)
  have hadd := comp_insert_add_one_of_not_reachable a b ∅ i hnr
  have hins : insert i (∅ : Finset E) = {i} := rfl
  rw [hins, comp_empty] at hadd
  omega

lemma intComp_lt_of_nonempty_diff {G : TwoTerm} (hloop : G.Loopless)
    {A : Finset G.E} (hA : A ∈ G.diffSet) (hne : A.Nonempty) :
    G.intComp A < Fintype.card G.V - 2 := by
  have hnr : ¬ (graphOf G.a G.b A).Reachable G.s G.t := by simpa [diffSet] using hA
  have h1 := comp_eq_intComp_add_two G A hnr
  have h2 := comp_lt_card_of_nonempty G.a G.b hloop hne
  omega

lemma intComp_le_of_same (G : TwoTerm) {A : Finset G.E} (hA : A ∈ G.sameSet) :
    G.intComp A ≤ Fintype.card G.V - 2 := by
  have hr : (graphOf G.a G.b A).Reachable G.s G.t := by simpa [sameSet] using hA
  have h1 := comp_eq_intComp_add_one G A hr
  have hcard : comp G.a G.b A < Fintype.card G.V := by
    let f : {x : G.V // x ≠ G.t} → (graphOf G.a G.b A).ConnectedComponent :=
      fun x => (graphOf G.a G.b A).connectedComponentMk x.1
    have hsurj : Function.Surjective f := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        by_cases hxt : x = G.t
        · subst hxt
          exact ⟨⟨G.s, G.hst⟩, SimpleGraph.ConnectedComponent.sound hr⟩
        · exact ⟨⟨x, hxt⟩, rfl⟩
    have hle : comp G.a G.b A ≤ Fintype.card {x : G.V // x ≠ G.t} := by
      simpa [comp, Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hsurj
    have hsub := card_sub_ne G.t
    omega
  omega

lemma intComp_lt_of_same_noDirectEdge {G : TwoTerm} (hnd : G.NoDirectEdge)
    {A : Finset G.E} (hA : A ∈ G.sameSet) :
    G.intComp A < Fintype.card G.V - 2 := by
  have hr : (graphOf G.a G.b A).Reachable G.s G.t := by simpa [sameSet] using hA
  have hex : ∃ w : G.V, w ≠ G.s ∧ w ≠ G.t ∧ (graphOf G.a G.b A).Reachable G.s w := by
    have hstep : ∀ {u v : G.V}, (graphOf G.a G.b A).Walk u v → u = G.s → v = G.t →
        ∃ w : G.V, w ≠ G.s ∧ w ≠ G.t ∧ (graphOf G.a G.b A).Reachable G.s w := by
      intro u v p hu hv
      cases p with
      | nil => exact False.elim (G.hst (hu.symm.trans hv))
      | @cons _ w _ hadj _ =>
        subst hu; subst hv
        have hws : w ≠ G.s := hadj.ne.symm
        have hwt : w ≠ G.t := by
          intro hEq; subst hEq
          rw [graphOf_adj] at hadj
          rcases hadj with ⟨_, i, _, hpair⟩
          exact hnd i hpair
        exact ⟨w, hws, hwt, hadj.reachable⟩
    rcases hr with ⟨p⟩
    exact hstep p rfl rfl
  obtain ⟨w, hws, hwt, hrw⟩ := hex
  have h1 := comp_eq_intComp_add_one G A hr
  let f : {x : G.V // x ≠ G.t ∧ x ≠ w} → (graphOf G.a G.b A).ConnectedComponent :=
    fun x => (graphOf G.a G.b A).connectedComponentMk x.1
  have hsurj : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      by_cases hxt : x = G.t
      · subst hxt
        exact ⟨⟨G.s, G.hst, hws.symm⟩, SimpleGraph.ConnectedComponent.sound hr⟩
      · by_cases hxw : x = w
        · subst hxw
          exact ⟨⟨G.s, G.hst, hws.symm⟩, SimpleGraph.ConnectedComponent.sound hrw⟩
        · exact ⟨⟨x, hxt, hxw⟩, rfl⟩
  have hle : comp G.a G.b A ≤ Fintype.card {x : G.V // x ≠ G.t ∧ x ≠ w} := by
    simpa [comp, Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hsurj
  have hpair : Fintype.card {x : G.V // x = G.t ∨ x = w} = 2 := by
    let e : Bool ≃ {x : G.V // x = G.t ∨ x = w} :=
      { toFun := fun b => if b then ⟨G.t, Or.inl rfl⟩ else ⟨w, Or.inr rfl⟩
        invFun := fun x => decide (x.1 = G.t)
        left_inv := fun b => by cases b <;> simp [hwt]
        right_inv := fun ⟨x, hx⟩ => by rcases hx with rfl | rfl <;> simp [hwt] }
    rw [← Fintype.card_congr e, Fintype.card_bool]
  have hcompl := Fintype.card_subtype_compl (fun x : G.V => x = G.t ∨ x = w)
  have hle2 := Fintype.card_subtype_le (fun x : G.V => x = G.t ∨ x = w)
  have hsub_eq : Fintype.card {x : G.V // x ≠ G.t ∧ x ≠ w} =
      Fintype.card {x : G.V // ¬ (x = G.t ∨ x = w)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => not_or.symm))
  omega

lemma zDiffPoly_coeff_top {G : TwoTerm} (hloop : G.Loopless) (v : ℝ) :
    (G.zDiffPoly v).coeff (Fintype.card G.V - 2) = 1 := by
  unfold zDiffPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (∅ : Finset G.E)]
  · rw [G.intComp_empty, Finset.card_empty, pow_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one]
  · intro A hA hne
    have hlt := intComp_lt_of_nonempty_diff hloop hA (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (ne_of_gt hlt), mul_zero]
  · intro hnot; exact False.elim (hnot G.empty_mem_diffSet)

lemma zDiffPoly_natDegree {G : TwoTerm} (hloop : G.Loopless) (v : ℝ) :
    (G.zDiffPoly v).natDegree = Fintype.card G.V - 2 := by
  apply le_antisymm
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro A hA
    have hle : G.intComp A ≤ Fintype.card G.V - 2 := by
      by_cases hne : A = ∅
      · subst hne; rw [G.intComp_empty]
      · exact le_of_lt (intComp_lt_of_nonempty_diff hloop hA (Finset.nonempty_iff_ne_empty.mpr hne))
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hle
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [zDiffPoly_coeff_top hloop v]
    exact one_ne_zero

lemma zSamePoly_coeff_top_of_noDirectEdge {G : TwoTerm} (hnd : G.NoDirectEdge) (v : ℝ) :
    (G.zSamePoly v).coeff (Fintype.card G.V - 2) = 0 := by
  unfold zSamePoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro A hA
  have hlt := intComp_lt_of_same_noDirectEdge hnd hA
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (ne_of_gt hlt), mul_zero]

lemma zSamePoly_natDegree_le (G : TwoTerm) (v : ℝ) :
    (G.zSamePoly v).natDegree ≤ Fintype.card G.V - 2 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro A hA
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (intComp_le_of_same G hA)

/-! ### Parallel Engine -/

lemma parallel_engine {q₀ v₀ ε : ℝ} (hε : 0 < ε) (hq0 : q₀ ≠ 0) (hq1 : q₀ ≠ 1) (_hv0 : v₀ ≠ 0)
    (F : TwoTerm) (hloop : F.Loopless) (hnd : F.NoDirectEdge) (hzd : F.zDiff q₀ v₀ ≠ 0)
    (hside : (1 < |1 + v₀| ∧ 0 < |1 + F.vEff q₀ v₀| ∧ |1 + F.vEff q₀ v₀| < 1) ∨
             (0 < |1 + v₀| ∧ |1 + v₀| < 1 ∧ 1 < |1 + F.vEff q₀ v₀|))
    (hsign : q₀ < 1 ∨ 1 + v₀ < 0 ∨ 1 + F.vEff q₀ v₀ < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q₀| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v₀ = 0 := by
  -- Find a small interval [q₀ - δ, q₀ + δ] where all sign and size conditions persist
  have hcont_zd : Continuous (fun q => F.zDiff q v₀) := F.continuous_zDiff_q v₀
  have hcont_zs : Continuous (fun q => F.zSame q v₀) := F.continuous_zSame_q v₀
  have hcont_vF : ContinuousAt (fun q => 1 + F.vEff q v₀) q₀ :=
    continuousAt_const.add (hcont_zs.continuousAt.div hcont_zd.continuousAt hzd)
  have hopen_q : ∀ᶠ q in nhds q₀,
      |q - q₀| < ε ∧ q ≠ 0 ∧ q ≠ 1 ∧ (q₀ < 1 → q < 1) ∧ (1 < q₀ → 1 < q) ∧
      F.zDiff q v₀ ≠ 0 ∧
      ((1 + F.vEff q₀ v₀ < 0 → 1 + F.vEff q v₀ < 0) ∧ (0 < 1 + F.vEff q₀ v₀ → 0 < 1 + F.vEff q v₀)) ∧
      ((1 < |1 + F.vEff q₀ v₀| → 1 < |1 + F.vEff q v₀|) ∧
       (0 < |1 + F.vEff q₀ v₀| ∧ |1 + F.vEff q₀ v₀| < 1 →
         0 < |1 + F.vEff q v₀| ∧ |1 + F.vEff q v₀| < 1)) := by
    have h1 : ∀ᶠ q in nhds q₀, |q - q₀| < ε := Metric.ball_mem_nhds q₀ hε
    have h2 : ∀ᶠ q in nhds q₀, q ≠ 0 := isOpen_ne.mem_nhds hq0
    have h3 : ∀ᶠ q in nhds q₀, q ≠ 1 := isOpen_ne.mem_nhds hq1
    have h4 : ∀ᶠ q in nhds q₀, q₀ < 1 → q < 1 := by
      by_cases h : q₀ < 1
      · exact Filter.Eventually.mono (isOpen_Iio.mem_nhds (show q₀ ∈ Set.Iio 1 from h)) (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h5 : ∀ᶠ q in nhds q₀, 1 < q₀ → 1 < q := by
      by_cases h : 1 < q₀
      · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds (show q₀ ∈ Set.Ioi 1 from h)) (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h6 : ∀ᶠ q in nhds q₀, F.zDiff q v₀ ≠ 0 := hcont_zd.continuousAt.eventually_ne hzd
    have h7 : ∀ᶠ q in nhds q₀, 1 + F.vEff q₀ v₀ < 0 → 1 + F.vEff q v₀ < 0 := by
      by_cases h : 1 + F.vEff q₀ v₀ < 0
      · exact (hcont_vF.eventually (isOpen_Iio.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h8 : ∀ᶠ q in nhds q₀, 0 < 1 + F.vEff q₀ v₀ → 0 < 1 + F.vEff q v₀ := by
      by_cases h : 0 < 1 + F.vEff q₀ v₀
      · exact (hcont_vF.eventually (isOpen_Ioi.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h9 : ∀ᶠ q in nhds q₀, 1 < |1 + F.vEff q₀ v₀| → 1 < |1 + F.vEff q v₀| := by
      by_cases h : 1 < |1 + F.vEff q₀ v₀|
      · exact ((continuous_abs.continuousAt.comp hcont_vF).eventually (isOpen_Ioi.mem_nhds h)).mono
          (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h10 : ∀ᶠ q in nhds q₀, 0 < |1 + F.vEff q₀ v₀| ∧ |1 + F.vEff q₀ v₀| < 1 →
        0 < |1 + F.vEff q v₀| ∧ |1 + F.vEff q v₀| < 1 := by
      by_cases h : 0 < |1 + F.vEff q₀ v₀| ∧ |1 + F.vEff q₀ v₀| < 1
      · exact ((continuous_abs.continuousAt.comp hcont_vF).eventually
          (isOpen_Ioo.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with q p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    exact ⟨p1, p2, p3, p4, p5, p6, ⟨p7, p8⟩, ⟨p9, p10⟩⟩
  rw [Metric.eventually_nhds_iff] at hopen_q
  obtain ⟨δ₀, hδ₀, hball⟩ := hopen_q
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hsub : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), dist q q₀ < δ₀ := by
    intro q ⟨h1, h2⟩
    dsimp only [δ] at h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Non-constancy of F.vEff on [q₀ - δ, q₀ + δ]
  have hnot_const : ∃ q₂ ∈ Set.Icc (q₀ - δ) (q₀ + δ), F.vEff q₂ v₀ ≠ F.vEff q₀ v₀ := by
    by_contra hall
    push Not at hall
    let P : Polynomial ℝ := F.zSamePoly v₀ - Polynomial.C (F.vEff q₀ v₀) * F.zDiffPoly v₀
    have hzero : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), P.eval q = 0 := by
      intro q hq
      have hzd_q := (hball (hsub q hq)).2.2.2.2.2.1
      have heq := hall q hq
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        eval_zSamePoly, eval_zDiffPoly]
      have hdiv : F.zSame q v₀ = F.vEff q₀ v₀ * F.zDiff q v₀ :=
        (div_eq_iff hzd_q).mp heq
      linarith
    have hP0 : P = 0 := by
      by_contra hne
      have hinf : (Set.Icc (q₀ - δ) (q₀ + δ)).Infinite := Set.Icc_infinite (by linarith)
      have hsub_roots : Set.Icc (q₀ - δ) (q₀ + δ) ⊆ {q | P.eval q = 0} := hzero
      have hfin : {q | P.eval q = 0}.Finite := by
        refine (P.roots.toFinset.finite_toSet).subset ?_
        intro q hq
        have hq' : P.eval q = 0 := hq
        simp [Polynomial.mem_roots hne, hq']
      exact hinf (hfin.subset hsub_roots)
    have hcoeff : P.coeff (Fintype.card F.V - 2) = -F.vEff q₀ v₀ := by
      simp [P, zSamePoly_coeff_top_of_noDirectEdge hnd v₀, zDiffPoly_coeff_top hloop v₀]
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    have hvF0 : F.vEff q₀ v₀ = 0 := by linarith
    rcases hside with ⟨_, _, hlt⟩ | ⟨_, _, hgt⟩
    · rw [hvF0] at hlt; norm_num at hlt
    · rw [hvF0] at hgt; norm_num at hgt
  obtain ⟨q_alt, hq_alt_mem, hq_alt_ne⟩ := hnot_const
  -- Pick ordered endpoints a₁ < a₂ in [q₀ - δ, q₀ + δ] with F.vEff a₁ v₀ ≠ F.vEff a₂ v₀
  have hord : ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧
      Set.Icc a₁ a₂ ⊆ Set.Icc (q₀ - δ) (q₀ + δ) ∧
      F.vEff a₁ v₀ ≠ F.vEff a₂ v₀ := by
    have hq0_mem : q₀ ∈ Set.Icc (q₀ - δ) (q₀ + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (show q_alt ≠ q₀ from fun h => hq_alt_ne (h ▸ rfl)) with hlt | hgt
    · exact ⟨q_alt, q₀, hlt, Set.Icc_subset_Icc hq_alt_mem.1 hq0_mem.2, hq_alt_ne⟩
    · exact ⟨q₀, q_alt, hgt, Set.Icc_subset_Icc hq0_mem.1 hq_alt_mem.2, hq_alt_ne.symm⟩
  obtain ⟨a₁, a₂, ha_lt, ha_sub, ha_ne⟩ := hord
  have hmem_ball : ∀ q ∈ Set.Icc a₁ a₂, dist q q₀ < δ₀ := fun q hq => hsub q (ha_sub hq)
  have hcont_xF : ContinuousOn (fun q => 1 + F.vEff q v₀) (Set.Icc a₁ a₂) :=
    continuousOn_const.add (hcont_zs.continuousOn.div hcont_zd.continuousOn
      (fun q hq => (hball (hmem_ball q hq)).2.2.2.2.2.1))
  have hcont_c : ContinuousOn (fun q => |1 - q|) (Set.Icc a₁ a₂) :=
    continuous_abs.comp_continuousOn (continuousOn_const.sub continuousOn_id)
  have hc_pos : ∀ q ∈ Set.Icc a₁ a₂, 0 < |1 - q| := by
    intro q hq
    have hne1 := (hball (hmem_ball q hq)).2.2.1
    exact abs_pos.mpr (sub_ne_zero.mpr hne1.symm)
  -- Since 1 + F.vEff has constant nonzero sign on [a₁, a₂], |1 + F.vEff a₁| ≠ |1 + F.vEff a₂|
  have habs_ne : |1 + F.vEff a₁ v₀| ≠ |1 + F.vEff a₂ v₀| := by
    have hne0 : 1 + F.vEff q₀ v₀ ≠ 0 := by
      rcases hside with ⟨_, hpos, _⟩ | ⟨_, _, hgt⟩
      · exact abs_pos.mp hpos
      · exact abs_pos.mp (lt_trans zero_lt_one hgt)
    have h1m : a₁ ∈ Set.Icc a₁ a₂ := ⟨le_refl _, le_of_lt ha_lt⟩
    have h2m : a₂ ∈ Set.Icc a₁ a₂ := ⟨le_of_lt ha_lt, le_refl _⟩
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have s1 := (hball (hmem_ball a₁ h1m)).2.2.2.2.2.2.1.1 hneg
      have s2 := (hball (hmem_ball a₂ h2m)).2.2.2.2.2.2.1.1 hneg
      rw [abs_of_neg s1, abs_of_neg s2]
      intro h; exact ha_ne (by linarith)
    · have s1 := (hball (hmem_ball a₁ h1m)).2.2.2.2.2.2.1.2 hpos
      have s2 := (hball (hmem_ball a₂ h2m)).2.2.2.2.2.2.1.2 hpos
      rw [abs_of_pos s1, abs_of_pos s2]
      intro h; exact ha_ne (by linarith)
  -- Choose parities (pe, pF) so that (1 + v₀)^se * (1 + F.vEff q' v₀)^sF has the sign of (1 - q')
  have hbuild : ∀ (se sF : ℕ) (q' : ℝ),
      1 ≤ se → 1 ≤ sF → q' ∈ Set.Icc a₁ a₂ →
      (1 + v₀) ^ se * (1 + F.vEff q' v₀) ^ sF = 1 - q' →
      ∃ (n m : ℕ) (a b : Fin m → Fin n) (q'' : ℝ),
        |q'' - q₀| < ε ∧ q'' ≠ 0 ∧ randomCluster a b q'' v₀ = 0 := by
    intro se sF q' hse hsF hq' heq
    let G := parallel (parPow singleEdge (se - 1)) (parPow F (sF - 1))
    have hzd_q := (hball (hmem_ball q' hq')).2.2.2.2.2.1
    have hopen : rc G.a G.b q' v₀ = 0 := by
      rw [rc_open]
      have h1 : G.zDiff q' v₀ = (F.zDiff q' v₀) ^ sF := by
        simp only [G, parallel_zDiff, parPow_zDiff, singleEdge_zDiff, one_pow, one_mul,
          Nat.sub_add_cancel hsF]
      have h2 : G.zSame q' v₀ + G.zDiff q' v₀ =
          (1 + v₀) ^ se * (F.zSame q' v₀ + F.zDiff q' v₀) ^ sF := by
        simp only [G, parallel_zSame_add_zDiff, parPow_zSame_add_zDiff, singleEdge_zSame,
          singleEdge_zDiff, Nat.sub_add_cancel hse, Nat.sub_add_cancel hsF]
        ring
      have h3 : F.zSame q' v₀ + F.zDiff q' v₀ = F.zDiff q' v₀ * (1 + F.vEff q' v₀) := by
        unfold vEff; field_simp [hzd_q]; ring
      have h4 : G.zSame q' v₀ + q' * G.zDiff q' v₀ =
          (F.zDiff q' v₀) ^ sF * ((1 + v₀) ^ se * (1 + F.vEff q' v₀) ^ sF + (q' - 1)) := by
        rw [h3, mul_pow] at h2
        have : G.zSame q' v₀ = (1 + v₀) ^ se * (F.zDiff q' v₀ ^ sF * (1 + F.vEff q' v₀) ^ sF) -
            G.zDiff q' v₀ := by linarith
        rw [this, h1]; ring
      rw [h4, heq]; ring
    obtain ⟨n, m, a, b, hab⟩ := rc_exists_fin G.a G.b q' v₀
    refine ⟨n, m, a, b, q', (hball (hmem_ball q' hq')).1, (hball (hmem_ball q' hq')).2.1, ?_⟩
    rw [hab, hopen]
  -- Choose parities pe, pF:
  -- If q₀ < 1: (false, false) (both even -> positive = 1 - q')
  -- If 1 < q₀ and 1 + v₀ < 0: (true, false) (se odd, sF even -> negative = 1 - q')
  -- If 1 < q₀ and ¬(1 + v₀ < 0), then 1 + F.vEff q₀ v₀ < 0: (false, true)
  let pe : Bool := decide (1 < q₀ ∧ 1 + v₀ < 0)
  let pF : Bool := decide (1 < q₀ ∧ ¬ (1 + v₀ < 0))
  have hsign_prod : ∀ (se sF : ℕ) (q' : ℝ), q' ∈ Set.Icc a₁ a₂ →
      (se % 2 = if pe then 1 else 0) →
      (sF % 2 = if pF then 1 else 0) →
      |1 + v₀| ^ se * |1 + F.vEff q' v₀| ^ sF = |1 - q'| →
      (1 + v₀) ^ se * (1 + F.vEff q' v₀) ^ sF = 1 - q' := by
    intro se sF q' hq' hpe hpF hmag
    have hpow_even : ∀ (x : ℝ) (k : ℕ), k % 2 = 0 → x ^ k = |x| ^ k := by
      intro x k hk
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      rw [pow_mul, pow_mul, sq_abs]
    have hpow_odd_neg : ∀ (x : ℝ) (k : ℕ), k % 2 = 1 → x < 0 → x ^ k = -(|x| ^ k) := by
      intro x k hk hx
      rw [abs_of_neg hx, neg_pow]
      have hneg1 : (-1 : ℝ) ^ k = -1 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1]; ring
    by_cases hlt1 : q₀ < 1
    · have hq'1 : q' < 1 := (hball (hmem_ball q' hq')).2.2.2.1 hlt1
      have hpe0 : se % 2 = 0 := by simp [pe, not_lt.mpr (le_of_lt hlt1)] at hpe; exact hpe
      have hpF0 : sF % 2 = 0 := by simp [pF, not_lt.mpr (le_of_lt hlt1)] at hpF; exact hpF
      rw [hpow_even _ _ hpe0, hpow_even _ _ hpF0, hmag, abs_of_pos (sub_pos.mpr hq'1)]
    · have hgt1 : 1 < q₀ := lt_of_le_of_ne (not_lt.mp hlt1) hq1.symm
      have hq'1 : 1 < q' := (hball (hmem_ball q' hq')).2.2.2.2.1 hgt1
      by_cases hve : 1 + v₀ < 0
      · have hpe1 : se % 2 = 1 := by simp [pe, hgt1, hve] at hpe; exact hpe
        have hpF0 : sF % 2 = 0 := by simp [pF, hve] at hpF; exact hpF
        rw [hpow_odd_neg _ _ hpe1 hve, hpow_even _ _ hpF0, neg_mul, hmag,
          abs_of_neg (sub_neg.mpr hq'1), neg_neg]
      · have hvF_neg : 1 + F.vEff q₀ v₀ < 0 := by
          rcases hsign with h | h | h
          · exact absurd h hlt1
          · exact absurd h hve
          · exact h
        have hvF_q : 1 + F.vEff q' v₀ < 0 := (hball (hmem_ball q' hq')).2.2.2.2.2.2.1.1 hvF_neg
        have hpe0 : se % 2 = 0 := by simp [pe, hve] at hpe; exact hpe
        have hpF1 : sF % 2 = 1 := by simp [pF, hgt1, hve] at hpF; exact hpF
        rw [hpow_even _ _ hpe0, hpow_odd_neg _ _ hpF1 hvF_q, mul_neg, hmag,
          abs_of_neg (sub_neg.mpr hq'1), neg_neg]
  rcases hside with ⟨he_gt, hF_pos, hF_lt⟩ | ⟨he_pos, he_lt, hF_gt⟩
  · -- a(q) = |1 + v₀| (const > 1), b(q) = |1 + F.vEff q v₀| (in (0, 1))
    have hratio : Real.log |1 + v₀| / (-Real.log |1 + F.vEff a₁ v₀|) ≠
        Real.log |1 + v₀| / (-Real.log |1 + F.vEff a₂ v₀|) := by
      intro heq
      have hla : Real.log |1 + v₀| ≠ 0 := ne_of_gt (Real.log_pos he_gt)
      have hb1 : 0 < |1 + F.vEff a₁ v₀| ∧ |1 + F.vEff a₁ v₀| < 1 :=
        (hball (hmem_ball a₁ ⟨le_refl _, le_of_lt ha_lt⟩)).2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩
      have hb2 : 0 < |1 + F.vEff a₂ v₀| ∧ |1 + F.vEff a₂ v₀| < 1 :=
        (hball (hmem_ball a₂ ⟨le_of_lt ha_lt, le_refl _⟩)).2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩
      have hlb1 : -Real.log |1 + F.vEff a₁ v₀| ≠ 0 :=
        ne_of_gt (neg_pos.mpr (Real.log_neg hb1.1 hb1.2))
      have hlb2 : -Real.log |1 + F.vEff a₂ v₀| ≠ 0 :=
        ne_of_gt (neg_pos.mpr (Real.log_neg hb2.1 hb2.2))
      have hlog_eq : Real.log |1 + F.vEff a₁ v₀| = Real.log |1 + F.vEff a₂ v₀| := by
        have := (div_eq_div_iff hlb1 hlb2).mp heq
        have hmul := mul_left_cancel₀ hla (by linarith : Real.log |1 + v₀| * (-Real.log |1 + F.vEff a₂ v₀|) =
          Real.log |1 + v₀| * (-Real.log |1 + F.vEff a₁ v₀|))
        linarith
      exact habs_ne ((Real.log_injOn_pos hb1.1 hb2.1) hlog_eq)
    obtain ⟨se, sF, q', hse, hsF, hpe, hpF, hq', hmag⟩ :=
      exists_zero_of_ratio_ne ha_lt continuousOn_const (continuous_abs.comp_continuousOn hcont_xF)
        hcont_c (fun _ _ => he_gt)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩).1)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩).2)
        hc_pos hratio pe pF
    exact hbuild se sF q' hse hsF hq' (hsign_prod se sF q' hq' hpe hpF hmag)
  · -- a(q) = |1 + F.vEff q v₀| (> 1), b(q) = |1 + v₀| (const in (0, 1))
    have hratio : Real.log |1 + F.vEff a₁ v₀| / (-Real.log |1 + v₀|) ≠
        Real.log |1 + F.vEff a₂ v₀| / (-Real.log |1 + v₀|) := by
      intro heq
      have hlb : -Real.log |1 + v₀| ≠ 0 := ne_of_gt (neg_pos.mpr (Real.log_neg he_pos he_lt))
      have hlog_eq : Real.log |1 + F.vEff a₁ v₀| = Real.log |1 + F.vEff a₂ v₀| :=
        (div_left_inj' hlb).mp heq
      have ha1 : 0 < |1 + F.vEff a₁ v₀| :=
        lt_trans zero_lt_one ((hball (hmem_ball a₁ ⟨le_refl _, le_of_lt ha_lt⟩)).2.2.2.2.2.2.2.1 hF_gt)
      have ha2 : 0 < |1 + F.vEff a₂ v₀| :=
        lt_trans zero_lt_one ((hball (hmem_ball a₂ ⟨le_of_lt ha_lt, le_refl _⟩)).2.2.2.2.2.2.2.1 hF_gt)
      exact habs_ne ((Real.log_injOn_pos ha1 ha2) hlog_eq)
    obtain ⟨sF, se, q', hsF, hse, hpF, hpe, hq', hmag⟩ :=
      exists_zero_of_ratio_ne ha_lt (continuous_abs.comp_continuousOn hcont_xF) continuousOn_const
        hcont_c (fun q hq => (hball (hmem_ball q hq)).2.2.2.2.2.2.2.1 hF_gt)
        (fun _ _ => he_pos) (fun _ _ => he_lt) hc_pos hratio pF pe
    rw [mul_comm] at hmag
    exact hbuild se sF q' hse hsF hq' (hsign_prod se sF q' hq' hpe hpF hmag)

/-! ### Series Engine -/

lemma poly_deriv_sub_coeff_top {P Q : Polynomial ℝ} (_hP : P ≠ 0) (_hQ : Q ≠ 0) :
    (Polynomial.derivative P * Q - P * Polynomial.derivative Q).coeff (P.natDegree + Q.natDegree - 1) =
      ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) * P.leadingCoeff * Q.leadingCoeff := by
  by_cases hpd : P.natDegree + Q.natDegree = 0
  · have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.eq_C_of_natDegree_eq_zero hQ0]
    simp
  · have hcoeff_mul_deriv : ∀ A B : Polynomial ℝ,
        (Polynomial.derivative A * B).coeff (A.natDegree + B.natDegree - 1) =
          (A.natDegree : ℝ) * A.leadingCoeff * B.leadingCoeff := by
      intro A B
      by_cases hA : A.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hA]; simp
      · have hsum : A.natDegree + B.natDegree - 1 = (A.natDegree - 1) + B.natDegree := by omega
        rw [hsum, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (A.natDegree - 1, B.natDegree)]
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ A.natDegree),
            Polynomial.leadingCoeff, Polynomial.leadingCoeff]
          have hcast : ((A.natDegree - 1 : ℕ) : ℝ) + 1 = (A.natDegree : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ A.natDegree)
          calc
            A.coeff A.natDegree * (((A.natDegree - 1 : ℕ) : ℝ) + 1) * B.coeff B.natDegree
              = A.coeff A.natDegree * (A.natDegree : ℝ) * B.coeff B.natDegree := by rw [hcast]
            _ = (A.natDegree : ℝ) * A.coeff A.natDegree * B.coeff B.natDegree := by ring
        · rintro ⟨i, j⟩ hij hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          by_cases hi : A.natDegree - 1 < i
          · have hgt : A.natDegree < i + 1 := by omega
            rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
              zero_mul, zero_mul]
          · have hj : B.natDegree < j := by
              by_contra hle; push Not at hle
              exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
    rw [Polynomial.coeff_sub, hcoeff_mul_deriv P Q,
      show P.natDegree + Q.natDegree - 1 = Q.natDegree + P.natDegree - 1 by omega,
      mul_comm P (Polynomial.derivative Q), hcoeff_mul_deriv Q P]
    ring

lemma series_ratio_not_const {q₀ v₀ δ : ℝ} (hδ : 0 < δ) (hv0 : v₀ ≠ 0)
    (F : TwoTerm) (hloop : F.Loopless) (hzs : F.zSame q₀ v₀ ≠ 0)
    (hy_ne : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ),
      1 + q / v₀ ≠ 0 ∧ F.zSame q v₀ ≠ 0 ∧ F.zSame q v₀ + q * F.zDiff q v₀ ≠ 0)
    (hside : (1 < |1 + q₀ / v₀| ∧ 0 < |F.yEff q₀ v₀| ∧ |F.yEff q₀ v₀| < 1) ∨
             (0 < |1 + q₀ / v₀| ∧ |1 + q₀ / v₀| < 1 ∧ 1 < |F.yEff q₀ v₀|)) :
    ∃ q₂ ∈ Set.Icc (q₀ - δ) (q₀ + δ),
      Real.log |1 + q₂ / v₀| / Real.log |F.yEff q₂ v₀| ≠
      Real.log |1 + q₀ / v₀| / Real.log |F.yEff q₀ v₀| := by
  by_contra hall
  push Not at hall
  let C : ℝ := Real.log |1 + q₀ / v₀| / Real.log |F.yEff q₀ v₀|
  have hC_neg : C < 0 := by
    rcases hside with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact div_neg_of_pos_of_neg (Real.log_pos h1) (Real.log_neg h2 h3)
    · exact div_neg_of_neg_of_pos (Real.log_neg h1 h2) (Real.log_pos h3)
  let P : Polynomial ℝ := F.zSamePoly v₀ + Polynomial.X * F.zDiffPoly v₀
  let Q : Polynomial ℝ := F.zSamePoly v₀
  let α : ℝ := 1 / v₀
  have hα : α ≠ 0 := one_div_ne_zero hv0
  have hPQ_eval : ∀ q, P.eval q = F.zSame q v₀ + q * F.zDiff q v₀ ∧ Q.eval q = F.zSame q v₀ := by
    intro q
    simp [P, Q, eval_zSamePoly, eval_zDiffPoly]
  -- On (q₀ - δ, q₀ + δ), log |1 + α q| - C * (log |P(q)| - log |Q(q)|) = 0
  have hident : ∀ q ∈ Set.Ioo (q₀ - δ) (q₀ + δ),
      Real.log |1 + α * q| - C * (Real.log |P.eval q| - Real.log |Q.eval q|) = 0 := by
    intro q hq
    have hq_cc : q ∈ Set.Icc (q₀ - δ) (q₀ + δ) := Set.Ioo_subset_Icc_self hq
    have heq := hall q hq_cc
    have hhy := hy_ne q hq_cc
    have hy_eq : |F.yEff q v₀| = |P.eval q| / |Q.eval q| := by
      rw [yEff, abs_div, (hPQ_eval q).1, (hPQ_eval q).2]
    have hlog_y : Real.log |F.yEff q v₀| = Real.log |P.eval q| - Real.log |Q.eval q| := by
      rw [hy_eq, Real.log_div (abs_ne_zero.mpr ((hPQ_eval q).1.symm ▸ hhy.2.2))
        (abs_ne_zero.mpr ((hPQ_eval q).2.symm ▸ hhy.2.1))]
    have h1q : 1 + α * q = 1 + q / v₀ := by dsimp [α]; ring
    by_cases hly0 : Real.log |F.yEff q v₀| = 0
    · exfalso
      rw [hly0, div_zero] at heq
      linarith
    · rw [h1q, ← hlog_y]
      have := (div_eq_iff hly0).mp heq
      linarith
  -- Differentiate on (q₀ - δ, q₀ + δ) to get polynomial identity
  have hderiv : ∀ q ∈ Set.Ioo (q₀ - δ) (q₀ + δ),
      α / (1 + α * q) - C * ((Polynomial.derivative P).eval q / P.eval q -
        (Polynomial.derivative Q).eval q / Q.eval q) = 0 := by
    intro q hq
    have hq_cc : q ∈ Set.Icc (q₀ - δ) (q₀ + δ) := Set.Ioo_subset_Icc_self hq
    have hhy := hy_ne q hq_cc
    have h1q : 1 + α * q ≠ 0 := by
      have : 1 + α * q = 1 + q / v₀ := by dsimp [α]; ring
      rw [this]; exact hhy.1
    have hPq : P.eval q ≠ 0 := (hPQ_eval q).1.symm ▸ hhy.2.2
    have hQq : Q.eval q ≠ 0 := (hPQ_eval q).2.symm ▸ hhy.2.1
    have hd1 : HasDerivAt (fun x => Real.log |1 + α * x|) (α / (1 + α * q)) q := by
      have hd_lin : HasDerivAt (fun x => 1 + α * x) α q := by
        simpa [add_comm, mul_one] using ((hasDerivAt_id q).const_mul α).add_const (1 : ℝ)
      have := hd_lin.log h1q
      simpa [Real.log_abs] using this
    have hdP : HasDerivAt (fun x => Real.log |P.eval x|) ((Polynomial.derivative P).eval q / P.eval q) q := by
      have := (P.hasDerivAt q).log hPq
      simpa [Real.log_abs] using this
    have hdQ : HasDerivAt (fun x => Real.log |Q.eval x|) ((Polynomial.derivative Q).eval q / Q.eval q) q := by
      have := (Q.hasDerivAt q).log hQq
      simpa [Real.log_abs] using this
    have hd_all := hd1.sub ((hdP.sub hdQ).const_mul C)
    have hconst : (fun x => Real.log |1 + α * x| - C * (Real.log |P.eval x| - Real.log |Q.eval x|)) =ᶠ[nhds q]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (q₀ - δ) (q₀ + δ), isOpen_Ioo.mem_nhds hq, hident⟩
    have hd0 : HasDerivAt (fun x => Real.log |1 + α * x| - C * (Real.log |P.eval x| - Real.log |Q.eval x|)) 0 q :=
      (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq hconst
    exact hd_all.unique hd0
  -- Clear denominators into a polynomial R that vanishes on (q₀ - δ, q₀ + δ)
  let R : Polynomial ℝ :=
    Polynomial.C α * P * Q -
      Polynomial.C C * (1 + Polynomial.C α * Polynomial.X) *
        (Polynomial.derivative P * Q - P * Polynomial.derivative Q)
  have hR_eval : ∀ q ∈ Set.Ioo (q₀ - δ) (q₀ + δ), R.eval q = 0 := by
    intro q hq
    have hq_cc : q ∈ Set.Icc (q₀ - δ) (q₀ + δ) := Set.Ioo_subset_Icc_self hq
    have hhy := hy_ne q hq_cc
    have h1q : 1 + α * q ≠ 0 := by
      have : 1 + α * q = 1 + q / v₀ := by dsimp [α]; ring
      rw [this]; exact hhy.1
    have hPq : P.eval q ≠ 0 := (hPQ_eval q).1.symm ▸ hhy.2.2
    have hQq : Q.eval q ≠ 0 := (hPQ_eval q).2.symm ▸ hhy.2.1
    have hd := hderiv q hq
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [h1q, hPq, hQq] at hd
    linarith
  have hR0 : R = 0 := by
    by_contra hne
    have hinf : (Set.Ioo (q₀ - δ) (q₀ + δ)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : {q | R.eval q = 0}.Finite := by
      refine (R.roots.toFinset.finite_toSet).subset ?_
      intro q hq
      have hq' : R.eval q = 0 := hq
      simp [Polynomial.mem_roots hne, hq']
    exact hinf (hfin.subset hR_eval)
  -- Compare top degree coefficients of P and Q
  have hQ_ne : Q ≠ 0 := fun h => hzs (by rw [← (hPQ_eval q₀).2, h, Polynomial.eval_zero])
  have hS_deg : (F.zSamePoly v₀).natDegree ≤ Fintype.card F.V - 2 := zSamePoly_natDegree_le F v₀
  have hD_deg : (F.zDiffPoly v₀).natDegree = Fintype.card F.V - 2 := zDiffPoly_natDegree hloop v₀
  have hD_ne : F.zDiffPoly v₀ ≠ 0 := fun h => by
    have := zDiffPoly_coeff_top hloop v₀
    rw [h, Polynomial.coeff_zero] at this; exact zero_ne_one this
  have hXD_deg : (Polynomial.X * F.zDiffPoly v₀).natDegree = Fintype.card F.V - 2 + 1 := by
    rw [Polynomial.natDegree_X_mul hD_ne, hD_deg]
  have hP_deg : P.natDegree = Fintype.card F.V - 2 + 1 := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact hXD_deg
    · omega
  have hQ_deg : Q.natDegree ≤ Fintype.card F.V - 2 := hS_deg
  have hP_ne : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hP_deg; omega
  have hp_gt_d : Q.natDegree < P.natDegree := by omega
  -- Extract coeff (P.natDegree + Q.natDegree) of R = 0
  let N := P.natDegree + Q.natDegree
  have hcoeff1 : (Polynomial.C α * P * Q).coeff N = α * P.leadingCoeff * Q.leadingCoeff := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_degree_add_degree, mul_assoc]
  have hcoeff2 : (Polynomial.C C * (1 + Polynomial.C α * Polynomial.X) *
      (Polynomial.derivative P * Q - P * Polynomial.derivative Q)).coeff N =
      C * α * ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) * P.leadingCoeff * Q.leadingCoeff := by
    let D := Polynomial.derivative P * Q - P * Polynomial.derivative Q
    have hD_le : D.natDegree ≤ N - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · by_cases hPd : Polynomial.derivative P = 0
        · simp [hPd]
        · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.derivative P) (q := Q)
          have h2 := Polynomial.natDegree_derivative_le (p := P)
          omega
      · by_cases hQ0 : Q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C]; simp
        · have h1 := Polynomial.natDegree_mul_le (p := P) (q := Polynomial.derivative Q)
          have h2 := Polynomial.natDegree_derivative_le (p := Q)
          omega
    have hD_top : D.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hD_sub : D.coeff (N - 1) = ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) * P.leadingCoeff * Q.leadingCoeff :=
      poly_deriv_sub_coeff_top hP_ne hQ_ne
    have hrew : Polynomial.C C * (1 + Polynomial.C α * Polynomial.X) * D =
        Polynomial.C C * D + Polynomial.C (C * α) * (Polynomial.X * D) := by
      simp [Polynomial.C_mul]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hD_top, mul_zero,
      zero_add, show N = (N - 1) + 1 by omega, Polynomial.coeff_X_mul, hD_sub]
    ring
  have hR_coeff : R.coeff N = 0 := by rw [hR0, Polynomial.coeff_zero]
  have hR_coeff' : R.coeff N = α * P.leadingCoeff * Q.leadingCoeff *
      (1 - C * ((P.natDegree : ℝ) - (Q.natDegree : ℝ))) := by
    dsimp [R]
    rw [Polynomial.coeff_sub, hcoeff1, hcoeff2]
    ring
  rw [hR_coeff] at hR_coeff'
  have hlc_ne : α * P.leadingCoeff * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  have h1eq : 1 - C * ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) = 0 := by
    rcases mul_eq_zero.mp hR_coeff'.symm with h | h
    · exact absurd h hlc_ne
    · exact h
  have hdiff_pos : (0 : ℝ) < (P.natDegree : ℝ) - (Q.natDegree : ℝ) := by
    have : (Q.natDegree : ℝ) < (P.natDegree : ℝ) := Nat.cast_lt.mpr hp_gt_d
    linarith
  nlinarith

lemma series_engine {q₀ v₀ ε : ℝ} (hε : 0 < ε) (hq0 : q₀ ≠ 0) (hq1 : q₀ ≠ 1) (hv0 : v₀ ≠ 0)
    (F : TwoTerm) (hloop : F.Loopless) (hzs : F.zSame q₀ v₀ ≠ 0)
    (hside : (1 < |1 + q₀ / v₀| ∧ 0 < |F.yEff q₀ v₀| ∧ |F.yEff q₀ v₀| < 1) ∨
             (0 < |1 + q₀ / v₀| ∧ |1 + q₀ / v₀| < 1 ∧ 1 < |F.yEff q₀ v₀|))
    (hsign : q₀ < 1 ∨ 1 + q₀ / v₀ < 0 ∨ F.yEff q₀ v₀ < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q₀| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v₀ = 0 := by
  have hcont_zd : Continuous (fun q => F.zDiff q v₀) := F.continuous_zDiff_q v₀
  have hcont_zs : Continuous (fun q => F.zSame q v₀) := F.continuous_zSame_q v₀
  have hcont_ye : Continuous (fun q => 1 + q / v₀) :=
    continuous_const.add (continuous_id.div_const v₀)
  have hcont_yF : ContinuousAt (fun q => F.yEff q v₀) q₀ :=
    (hcont_zs.continuousAt.add (continuousAt_id.mul hcont_zd.continuousAt)).div
      hcont_zs.continuousAt hzs
  have hye0 : 1 + q₀ / v₀ ≠ 0 := by
    rcases hside with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact abs_pos.mp (lt_trans zero_lt_one h)
    · exact abs_pos.mp h
  have hyF0 : F.yEff q₀ v₀ ≠ 0 := by
    rcases hside with ⟨_, h, _⟩ | ⟨_, _, h⟩
    · exact abs_pos.mp h
    · exact abs_pos.mp (lt_trans zero_lt_one h)
  have hnum0 : F.zSame q₀ v₀ + q₀ * F.zDiff q₀ v₀ ≠ 0 := by
    intro h; apply hyF0; unfold yEff; rw [h, zero_div]
  have hopen_q : ∀ᶠ q in nhds q₀,
      |q - q₀| < ε ∧ q ≠ 0 ∧ q ≠ 1 ∧ (q₀ < 1 → q < 1) ∧ (1 < q₀ → 1 < q) ∧
      (1 + q / v₀ ≠ 0 ∧ F.zSame q v₀ ≠ 0 ∧ F.zSame q v₀ + q * F.zDiff q v₀ ≠ 0) ∧
      ((1 + q₀ / v₀ < 0 → 1 + q / v₀ < 0) ∧ (F.yEff q₀ v₀ < 0 → F.yEff q v₀ < 0)) ∧
      ((1 < |1 + q₀ / v₀| → 1 < |1 + q / v₀|) ∧
       (0 < |1 + q₀ / v₀| ∧ |1 + q₀ / v₀| < 1 → 0 < |1 + q / v₀| ∧ |1 + q / v₀| < 1)) ∧
      ((1 < |F.yEff q₀ v₀| → 1 < |F.yEff q v₀|) ∧
       (0 < |F.yEff q₀ v₀| ∧ |F.yEff q₀ v₀| < 1 → 0 < |F.yEff q v₀| ∧ |F.yEff q v₀| < 1)) := by
    have h1 : ∀ᶠ q in nhds q₀, |q - q₀| < ε := Metric.ball_mem_nhds q₀ hε
    have h2 : ∀ᶠ q in nhds q₀, q ≠ 0 := isOpen_ne.mem_nhds hq0
    have h3 : ∀ᶠ q in nhds q₀, q ≠ 1 := isOpen_ne.mem_nhds hq1
    have h4 : ∀ᶠ q in nhds q₀, q₀ < 1 → q < 1 := by
      by_cases h : q₀ < 1
      · exact Filter.Eventually.mono (isOpen_Iio.mem_nhds (show q₀ ∈ Set.Iio 1 from h)) (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h5 : ∀ᶠ q in nhds q₀, 1 < q₀ → 1 < q := by
      by_cases h : 1 < q₀
      · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds (show q₀ ∈ Set.Ioi 1 from h)) (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h6a : ∀ᶠ q in nhds q₀, 1 + q / v₀ ≠ 0 := hcont_ye.continuousAt.eventually_ne hye0
    have h6b : ∀ᶠ q in nhds q₀, F.zSame q v₀ ≠ 0 := hcont_zs.continuousAt.eventually_ne hzs
    have h6c : ∀ᶠ q in nhds q₀, F.zSame q v₀ + q * F.zDiff q v₀ ≠ 0 :=
      (hcont_zs.continuousAt.add (continuousAt_id.mul hcont_zd.continuousAt)).eventually_ne hnum0
    have h7a : ∀ᶠ q in nhds q₀, 1 + q₀ / v₀ < 0 → 1 + q / v₀ < 0 := by
      by_cases h : 1 + q₀ / v₀ < 0
      · exact (hcont_ye.continuousAt.eventually (isOpen_Iio.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h7b : ∀ᶠ q in nhds q₀, F.yEff q₀ v₀ < 0 → F.yEff q v₀ < 0 := by
      by_cases h : F.yEff q₀ v₀ < 0
      · exact (hcont_yF.eventually (isOpen_Iio.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h8a : ∀ᶠ q in nhds q₀, 1 < |1 + q₀ / v₀| → 1 < |1 + q / v₀| := by
      by_cases h : 1 < |1 + q₀ / v₀|
      · exact ((continuous_abs.continuousAt.comp hcont_ye.continuousAt).eventually
          (isOpen_Ioi.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h8b : ∀ᶠ q in nhds q₀, 0 < |1 + q₀ / v₀| ∧ |1 + q₀ / v₀| < 1 →
        0 < |1 + q / v₀| ∧ |1 + q / v₀| < 1 := by
      by_cases h : 0 < |1 + q₀ / v₀| ∧ |1 + q₀ / v₀| < 1
      · exact ((continuous_abs.continuousAt.comp hcont_ye.continuousAt).eventually
          (isOpen_Ioo.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h9a : ∀ᶠ q in nhds q₀, 1 < |F.yEff q₀ v₀| → 1 < |F.yEff q v₀| := by
      by_cases h : 1 < |F.yEff q₀ v₀|
      · exact ((continuous_abs.continuousAt.comp hcont_yF).eventually
          (isOpen_Ioi.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    have h9b : ∀ᶠ q in nhds q₀, 0 < |F.yEff q₀ v₀| ∧ |F.yEff q₀ v₀| < 1 →
        0 < |F.yEff q v₀| ∧ |F.yEff q v₀| < 1 := by
      by_cases h : 0 < |F.yEff q₀ v₀| ∧ |F.yEff q₀ v₀| < 1
      · exact ((continuous_abs.continuousAt.comp hcont_yF).eventually
          (isOpen_Ioo.mem_nhds h)).mono (fun _ hq _ => hq)
      · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    filter_upwards [h1, h2, h3, h4, h5, h6a, h6b, h6c, h7a, h7b, h8a, h8b, h9a, h9b] with
      q p1 p2 p3 p4 p5 p6a p6b p6c p7a p7b p8a p8b p9a p9b
    exact ⟨p1, p2, p3, p4, p5, ⟨p6a, p6b, p6c⟩, ⟨p7a, p7b⟩, ⟨p8a, p8b⟩, ⟨p9a, p9b⟩⟩
  rw [Metric.eventually_nhds_iff] at hopen_q
  obtain ⟨δ₀, hδ₀, hball⟩ := hopen_q
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hsub : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), dist q q₀ < δ₀ := by
    intro q ⟨h1, h2⟩
    dsimp only [δ] at h1 h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨q_alt, hq_alt_mem, hq_alt_ne⟩ :=
    series_ratio_not_const hδ hv0 F hloop hzs (fun q hq => (hball (hsub q hq)).2.2.2.2.2.1) hside
  have hord : ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧
      Set.Icc a₁ a₂ ⊆ Set.Icc (q₀ - δ) (q₀ + δ) ∧
      Real.log |1 + a₁ / v₀| / Real.log |F.yEff a₁ v₀| ≠
      Real.log |1 + a₂ / v₀| / Real.log |F.yEff a₂ v₀| := by
    have hq0_mem : q₀ ∈ Set.Icc (q₀ - δ) (q₀ + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (show q_alt ≠ q₀ from fun h => hq_alt_ne (h ▸ rfl)) with hlt | hgt
    · exact ⟨q_alt, q₀, hlt, Set.Icc_subset_Icc hq_alt_mem.1 hq0_mem.2, hq_alt_ne⟩
    · exact ⟨q₀, q_alt, hgt, Set.Icc_subset_Icc hq0_mem.1 hq_alt_mem.2, hq_alt_ne.symm⟩
  obtain ⟨a₁, a₂, ha_lt, ha_sub, ha_ne⟩ := hord
  have hmem_ball : ∀ q ∈ Set.Icc a₁ a₂, dist q q₀ < δ₀ := fun q hq => hsub q (ha_sub hq)
  have hcont_yF_on : ContinuousOn (fun q => F.yEff q v₀) (Set.Icc a₁ a₂) :=
    (hcont_zs.continuousOn.add (continuousOn_id.mul hcont_zd.continuousOn)).div
      hcont_zs.continuousOn (fun q hq => (hball (hmem_ball q hq)).2.2.2.2.2.1.2.1)
  have hcont_c : ContinuousOn (fun q => |1 - q|) (Set.Icc a₁ a₂) :=
    continuous_abs.comp_continuousOn (continuousOn_const.sub continuousOn_id)
  have hc_pos : ∀ q ∈ Set.Icc a₁ a₂, 0 < |1 - q| := fun q hq =>
    abs_pos.mpr (sub_ne_zero.mpr ((hball (hmem_ball q hq)).2.2.1).symm)
  have hbuild : ∀ (se sF : ℕ) (q' : ℝ),
      1 ≤ se → 1 ≤ sF → q' ∈ Set.Icc a₁ a₂ →
      (1 + q' / v₀) ^ se * (F.yEff q' v₀) ^ sF = 1 - q' →
      ∃ (n m : ℕ) (a b : Fin m → Fin n) (q'' : ℝ),
        |q'' - q₀| < ε ∧ q'' ≠ 0 ∧ randomCluster a b q'' v₀ = 0 := by
    intro se sF q' hse hsF hq' heq
    let G := series (serPow singleEdge (se - 1)) (serPow F (sF - 1))
    have hzs_q := (hball (hmem_ball q' hq')).2.2.2.2.2.1.2.1
    have hq'_ne := (hball (hmem_ball q' hq')).2.1
    have hclose : rc G.closeA G.closeB q' v₀ = 0 := by
      rw [rc_close]
      have h1 : G.zSame q' v₀ = v₀ ^ se * (F.zSame q' v₀) ^ sF := by
        simp only [G, series_zSame, serPow_zSame, singleEdge_zSame,
          Nat.sub_add_cancel hse, Nat.sub_add_cancel hsF]
      have h2 : G.zSame q' v₀ + q' * G.zDiff q' v₀ =
          (v₀ + q') ^ se * (F.zSame q' v₀ + q' * F.zDiff q' v₀) ^ sF := by
        simp only [G, series_zSame_add_q_zDiff, serPow_zSame_add_q_zDiff, singleEdge_zSame,
          singleEdge_zDiff, Nat.sub_add_cancel hse, Nat.sub_add_cancel hsF, mul_one]
      have h3 : v₀ + q' = v₀ * (1 + q' / v₀) := by field_simp [hv0]
      have h4 : F.zSame q' v₀ + q' * F.zDiff q' v₀ = F.zSame q' v₀ * F.yEff q' v₀ := by
        unfold yEff; field_simp [hzs_q]
      rw [h3, h4, mul_pow, mul_pow] at h2
      have h5 : q' * (G.zSame q' v₀ + G.zDiff q' v₀) =
          v₀ ^ se * (F.zSame q' v₀) ^ sF * ((1 + q' / v₀) ^ se * (F.yEff q' v₀) ^ sF + (q' - 1)) := by
        have : q' * G.zDiff q' v₀ =
            v₀ ^ se * (1 + q' / v₀) ^ se * (F.zSame q' v₀ ^ sF * F.yEff q' v₀ ^ sF) -
            G.zSame q' v₀ := by linarith
        calc
          q' * (G.zSame q' v₀ + G.zDiff q' v₀) = q' * G.zSame q' v₀ + q' * G.zDiff q' v₀ := by ring
          _ = q' * G.zSame q' v₀ + (v₀ ^ se * (1 + q' / v₀) ^ se *
              (F.zSame q' v₀ ^ sF * F.yEff q' v₀ ^ sF) - G.zSame q' v₀) := by rw [this]
          _ = v₀ ^ se * (F.zSame q' v₀) ^ sF *
              ((1 + q' / v₀) ^ se * (F.yEff q' v₀) ^ sF + (q' - 1)) := by rw [h1]; ring
      rw [h5, heq]; ring
    obtain ⟨n, m, a, b, hab⟩ := rc_exists_fin G.closeA G.closeB q' v₀
    refine ⟨n, m, a, b, q', (hball (hmem_ball q' hq')).1, hq'_ne, ?_⟩
    rw [hab, hclose]
  let pe : Bool := decide (1 < q₀ ∧ 1 + q₀ / v₀ < 0)
  let pF : Bool := decide (1 < q₀ ∧ ¬ (1 + q₀ / v₀ < 0))
  have hsign_prod : ∀ (se sF : ℕ) (q' : ℝ), q' ∈ Set.Icc a₁ a₂ →
      (se % 2 = if pe then 1 else 0) →
      (sF % 2 = if pF then 1 else 0) →
      |1 + q' / v₀| ^ se * |F.yEff q' v₀| ^ sF = |1 - q'| →
      (1 + q' / v₀) ^ se * (F.yEff q' v₀) ^ sF = 1 - q' := by
    intro se sF q' hq' hpe hpF hmag
    have hpow_even : ∀ (x : ℝ) (k : ℕ), k % 2 = 0 → x ^ k = |x| ^ k := by
      intro x k hk
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      rw [pow_mul, pow_mul, sq_abs]
    have hpow_odd_neg : ∀ (x : ℝ) (k : ℕ), k % 2 = 1 → x < 0 → x ^ k = -(|x| ^ k) := by
      intro x k hk hx
      rw [abs_of_neg hx, neg_pow]
      have hneg1 : (-1 : ℝ) ^ k = -1 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1]; ring
    by_cases hlt1 : q₀ < 1
    · have hq'1 : q' < 1 := (hball (hmem_ball q' hq')).2.2.2.1 hlt1
      have hpe0 : se % 2 = 0 := by simp [pe, not_lt.mpr (le_of_lt hlt1)] at hpe; exact hpe
      have hpF0 : sF % 2 = 0 := by simp [pF, not_lt.mpr (le_of_lt hlt1)] at hpF; exact hpF
      rw [hpow_even _ _ hpe0, hpow_even _ _ hpF0, hmag, abs_of_pos (sub_pos.mpr hq'1)]
    · have hgt1 : 1 < q₀ := lt_of_le_of_ne (not_lt.mp hlt1) hq1.symm
      have hq'1 : 1 < q' := (hball (hmem_ball q' hq')).2.2.2.2.1 hgt1
      by_cases hve : 1 + q₀ / v₀ < 0
      · have hve_q : 1 + q' / v₀ < 0 := (hball (hmem_ball q' hq')).2.2.2.2.2.2.1.1 hve
        have hpe1 : se % 2 = 1 := by simp [pe, hgt1, hve] at hpe; exact hpe
        have hpF0 : sF % 2 = 0 := by simp [pF, hve] at hpF; exact hpF
        rw [hpow_odd_neg _ _ hpe1 hve_q, hpow_even _ _ hpF0, neg_mul, hmag,
          abs_of_neg (sub_neg.mpr hq'1), neg_neg]
      · have hyF_neg : F.yEff q₀ v₀ < 0 := by
          rcases hsign with h | h | h
          · exact absurd h hlt1
          · exact absurd h hve
          · exact h
        have hyF_q : F.yEff q' v₀ < 0 := (hball (hmem_ball q' hq')).2.2.2.2.2.2.1.2 hyF_neg
        have hpe0 : se % 2 = 0 := by simp [pe, hve] at hpe; exact hpe
        have hpF1 : sF % 2 = 1 := by simp [pF, hgt1, hve] at hpF; exact hpF
        rw [hpow_even _ _ hpe0, hpow_odd_neg _ _ hpF1 hyF_q, mul_neg, hmag,
          abs_of_neg (sub_neg.mpr hq'1), neg_neg]
  rcases hside with ⟨he_gt, hF_pos, hF_lt⟩ | ⟨he_pos, he_lt, hF_gt⟩
  · have hratio : Real.log |1 + a₁ / v₀| / (-Real.log |F.yEff a₁ v₀|) ≠
        Real.log |1 + a₂ / v₀| / (-Real.log |F.yEff a₂ v₀|) := by
      intro h; apply ha_ne
      rw [div_neg, div_neg, neg_inj] at h; exact h
    obtain ⟨se, sF, q', hse, hsF, hpe, hpF, hq', hmag⟩ :=
      exists_zero_of_ratio_ne ha_lt (continuous_abs.comp_continuousOn hcont_ye.continuousOn)
        (continuous_abs.comp_continuousOn hcont_yF_on) hcont_c
        (fun q hq => (hball (hmem_ball q hq)).2.2.2.2.2.2.2.1.1 he_gt)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩).1)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.2.2 ⟨hF_pos, hF_lt⟩).2)
        hc_pos hratio pe pF
    exact hbuild se sF q' hse hsF hq' (hsign_prod se sF q' hq' hpe hpF hmag)
  · have hratio : Real.log |F.yEff a₁ v₀| / (-Real.log |1 + a₁ / v₀|) ≠
        Real.log |F.yEff a₂ v₀| / (-Real.log |1 + a₂ / v₀|) := by
      intro h; apply ha_ne
      have h1 : Real.log |1 + a₁ / v₀| ≠ 0 :=
        ne_of_lt (Real.log_neg
          ((hball (hmem_ball a₁ ⟨le_refl _, le_of_lt ha_lt⟩)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).1
          ((hball (hmem_ball a₁ ⟨le_refl _, le_of_lt ha_lt⟩)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).2)
      have h2 : Real.log |1 + a₂ / v₀| ≠ 0 :=
        ne_of_lt (Real.log_neg
          ((hball (hmem_ball a₂ ⟨le_of_lt ha_lt, le_refl _⟩)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).1
          ((hball (hmem_ball a₂ ⟨le_of_lt ha_lt, le_refl _⟩)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).2)
      have h3 : Real.log |F.yEff a₁ v₀| ≠ 0 :=
        ne_of_gt (Real.log_pos ((hball (hmem_ball a₁ ⟨le_refl _, le_of_lt ha_lt⟩)).2.2.2.2.2.2.2.2.1 hF_gt))
      have h4 : Real.log |F.yEff a₂ v₀| ≠ 0 :=
        ne_of_gt (Real.log_pos ((hball (hmem_ball a₂ ⟨le_of_lt ha_lt, le_refl _⟩)).2.2.2.2.2.2.2.2.1 hF_gt))
      rw [div_neg, div_neg, neg_inj, div_eq_div_iff h1 h2] at h
      rw [div_eq_div_iff h3 h4]
      linarith
    obtain ⟨sF, se, q', hsF, hse, hpF, hpe, hq', hmag⟩ :=
      exists_zero_of_ratio_ne ha_lt (continuous_abs.comp_continuousOn hcont_yF_on)
        (continuous_abs.comp_continuousOn hcont_ye.continuousOn) hcont_c
        (fun q hq => (hball (hmem_ball q hq)).2.2.2.2.2.2.2.2.1 hF_gt)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).1)
        (fun q hq => ((hball (hmem_ball q hq)).2.2.2.2.2.2.2.1.2 ⟨he_pos, he_lt⟩).2)
        hc_pos hratio pF pe
    rw [mul_comm] at hmag
    exact hbuild se sF q' hse hsF hq' (hsign_prod se sF q' hq' hpe hpF hmag)

/-! ## Section 3B: Complete graphs minus an edge and Petersen graph minus an edge -/

lemma rc_neg_one_nat {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (a b : E → V) (q : ℕ) :
    rc a b (q : ℝ) (-1) =
      (Fintype.card {c : V → Fin q // ∀ i : E, c (a i) ≠ c (b i)} : ℝ) := by
  have hcomp_card : ∀ A : Finset E,
      ((Fintype.card {c : V → Fin q // ∀ i ∈ A, c (a i) = c (b i)} : ℕ) : ℝ) =
        (q : ℝ) ^ comp a b A := by
    intro A
    let gr := graphOf a b A
    let e : {c : V → Fin q // ∀ i ∈ A, c (a i) = c (b i)} ≃ (gr.ConnectedComponent → Fin q) :=
      { toFun := fun ⟨c, hc⟩ => Quot.lift c (by
          intro u w ⟨p⟩
          induction p with
          | nil => rfl
          | @cons x y _ hadj _ ih =>
            rw [graphOf_adj] at hadj
            rcases hadj with ⟨_, i, hi, hpair⟩
            have hxy : c x = c y := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hc i hi
              · exact (hc i hi).symm
            exact hxy.trans ih)
        invFun := fun f => ⟨fun v => f (gr.connectedComponentMk v), by
          intro i hi
          by_cases heq : a i = b i
          · rw [heq]
          · apply congrArg f
            exact SimpleGraph.ConnectedComponent.sound
              ((graphOf_adj a b A (a i) (b i)).mpr ⟨heq, i, hi, Or.inl ⟨rfl, rfl⟩⟩).reachable⟩
        left_inv := fun ⟨_, _⟩ => by ext v; rfl
        right_inv := fun f => by
          ext c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ v => rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, comp, Nat.card_eq_fintype_card]
    push_cast; rfl
  have hswap : rc a b (q : ℝ) (-1) =
      ∑ c : V → Fin q,
        ∑ A ∈ ((Finset.univ : Finset E).filter (fun i => c (a i) = c (b i))).powerset,
          (-1 : ℝ) ^ A.card := by
    unfold rc
    have h1 : ∀ A : Finset E,
        (q : ℝ) ^ comp a b A * (-1 : ℝ) ^ A.card =
          ∑ c : V → Fin q, if ∀ i ∈ A, c (a i) = c (b i) then (-1 : ℝ) ^ A.card else 0 := by
      intro A
      rw [← hcomp_card A, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      congr 1
      norm_cast
      rw [Fintype.card_subtype]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro h i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
    · intro h i hi; exact (Finset.mem_filter.mp (h hi)).2
  rw [hswap]
  have hinner : ∀ S : Finset E,
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card = if S = ∅ then 1 else 0 := by
    intro S
    have hprod : ∏ _i ∈ S, (1 + (-1 : ℝ)) = ∑ A ∈ S.powerset, ∏ _i ∈ A, (-1 : ℝ) := by
      simpa using Finset.prod_one_add (s := S) (f := fun _ : E => (-1 : ℝ))
    have hsum_eq : ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card = ∏ _i ∈ S, (1 + (-1 : ℝ)) := by
      rw [hprod]
      refine Finset.sum_congr rfl ?_
      intro A _; rw [Finset.prod_const]
    rw [hsum_eq]
    by_cases hS : S = ∅
    · subst hS; simp
    · simp only [hS, ↓reduceIte, add_neg_cancel]
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact Finset.prod_eq_zero hi₀ rfl
  simp_rw [hinner]
  have hfilt : (∑ c : V → Fin q,
      if (Finset.univ : Finset E).filter (fun i => c (a i) = c (b i)) = ∅ then (1 : ℝ) else 0) =
      (Fintype.card {c : V → Fin q // ∀ i : E, c (a i) ≠ c (b i)} : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    rw [Fintype.card_subtype]
    congr 1
    ext c
    simp [Finset.filter_eq_empty_iff]
  exact hfilt

abbrev completeMinusEdge (m : ℕ) (hm : 2 ≤ m) : TwoTerm where
  V := Fin m
  E := {p : Fin m × Fin m // p.1 < p.2 ∧ ¬ (p.1.1 = 0 ∧ p.2.1 = 1)}
  a := fun p => p.1.1
  b := fun p => p.1.2
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩
  hst := by intro h; simp [Fin.ext_iff] at h

lemma completeMinusEdge_loopless (m : ℕ) (hm : 2 ≤ m) : (completeMinusEdge m hm).Loopless := by
  intro ⟨⟨i, j⟩, hij, _⟩ hEq
  exact ne_of_lt hij hEq

lemma completeMinusEdge_noDirectEdge (m : ℕ) (hm : 2 ≤ m) :
    (completeMinusEdge m hm).NoDirectEdge := by
  rintro ⟨⟨i, j⟩, hij, hnot⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact hnot ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩
  · have h1 : i.1 = 1 := congrArg Fin.val ha
    have h2 : j.1 = 0 := congrArg Fin.val hb
    have hlt : i.1 < j.1 := hij
    omega

def fallPoly (k : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℝ))

lemma eval_fallPoly_nat (k q : ℕ) :
    (fallPoly k).eval (q : ℝ) = (Nat.descFactorial q k : ℝ) := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    rw [fallPoly, Finset.prod_range_succ, Polynomial.eval_mul, ← fallPoly, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases hqk : k ≤ q
    · push_cast [Nat.cast_sub hqk]; ring
    · have h0 : Nat.descFactorial q k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : q - k = 0 := by omega
      rw [h0, h1]; simp

lemma completeMinusEdge_formulas (m : ℕ) (hm : 2 ≤ m) (q : ℝ) :
    q * (q - 1) * (completeMinusEdge m hm).zDiff q (-1) = (fallPoly m).eval q ∧
    q * ((completeMinusEdge m hm).zSame q (-1) + (completeMinusEdge m hm).zDiff q (-1)) =
      (fallPoly (m - 1)).eval q := by
  let G := completeMinusEdge m hm
  let P_close : Polynomial ℝ := Polynomial.X * (G.zSamePoly (-1) + G.zDiffPoly (-1)) - fallPoly (m - 1)
  let P_diff : Polynomial ℝ :=
    Polynomial.X * (Polynomial.X - 1) * G.zDiffPoly (-1) - fallPoly m
  have hnat_close : ∀ n : ℕ, P_close.eval (n : ℝ) = 0 := by
    intro n
    simp only [P_close, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, eval_zSamePoly, eval_zDiffPoly, eval_fallPoly_nat]
    rw [← rc_close, rc_neg_one_nat]
    -- Bijection between proper colorings of G.close and embeddings {x : Fin m // x ≠ G.t} ↪ Fin n
    let e : {c : G.closeV → Fin n // ∀ i : G.E, c (G.closeA i) ≠ c (G.closeB i)} ≃
        (G.closeV ↪ Fin n) :=
      { toFun := fun ⟨c, hc⟩ => ⟨c, by
          intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          by_contra hne
          have hxy_ne : x ≠ y := fun h => hne (Subtype.ext h)
          have hmap_x : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
          have hmap_y : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
          rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
          · have hnot01 : ¬ (x.1 = 0 ∧ y.1 = 1) := by
              rintro ⟨_, hy1⟩; exact hy (Fin.ext hy1)
            have hcol := hc ⟨(x, y), hlt, hnot01⟩
            change c (G.closeMap x) ≠ c (G.closeMap y) at hcol
            rw [hmap_x, hmap_y] at hcol
            exact hcol hxy
          · have hnot01 : ¬ (y.1 = 0 ∧ x.1 = 1) := by
              rintro ⟨_, hx1⟩; exact hx (Fin.ext hx1)
            have hcol := hc ⟨(y, x), hgt, hnot01⟩
            change c (G.closeMap y) ≠ c (G.closeMap x) at hcol
            rw [hmap_x, hmap_y] at hcol
            exact hcol hxy.symm⟩
        invFun := fun f => ⟨f, by
          intro ⟨⟨x, y⟩, hlt, hnot01⟩ hEq
          have hinj := f.injective hEq
          change G.closeMap x = G.closeMap y at hinj
          by_cases hx : x = G.t
          · subst hx
            have hy : y ≠ G.t := ne_of_gt hlt
            have h1 : G.closeMap G.t = ⟨G.s, G.hst⟩ := by simp [closeMap]
            have h2 : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
            rw [h1, h2] at hinj
            have hys : y = G.s := (congrArg Subtype.val hinj).symm
            have : G.t.1 < G.s.1 := hys ▸ hlt
            simp [G] at this
          · by_cases hy : y = G.t
            · subst hy
              have h1 : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
              have h2 : G.closeMap G.t = ⟨G.s, G.hst⟩ := by simp [closeMap]
              rw [h1, h2] at hinj
              have hxs : x = G.s := congrArg Subtype.val hinj
              exact hnot01 ⟨congrArg Fin.val hxs, rfl⟩
            · have h1 : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
              have h2 : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
              rw [h1, h2] at hinj
              exact ne_of_lt hlt (congrArg Subtype.val hinj)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => by ext _; rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]
    have hcardV : Fintype.card G.closeV = m - 1 := by
      have h1 : Fintype.card G.closeV + 1 = Fintype.card G.V := card_sub_ne G.t
      have h2 : Fintype.card G.V = m := Fintype.card_fin m
      omega
    rw [hcardV, sub_self]
  have hnat_diff : ∀ n : ℕ, P_diff.eval (n : ℝ) = 0 := by
    intro n
    have hcl := hnat_close n
    simp only [P_close, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, eval_zSamePoly, eval_zDiffPoly, eval_fallPoly_nat] at hcl
    have hopen : rc G.a G.b (n : ℝ) (-1) =
        (Nat.descFactorial n m : ℝ) + (Nat.descFactorial n (m - 1) : ℝ) := by
      rw [rc_neg_one_nat]
      let S := {c : Fin m → Fin n // ∀ i : G.E, c (G.a i) ≠ c (G.b i)}
      let e1 : S ≃ (Fin m ↪ Fin n) ⊕ (G.closeV ↪ Fin n) :=
        { toFun := fun ⟨c, hc⟩ =>
            if h01 : c G.s = c G.t then
              Sum.inr ⟨fun x => c x.1, by
                intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
                by_contra hne
                have hxy_ne : x ≠ y := fun h => hne (Subtype.ext h)
                rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
                · exact hc ⟨(x, y), hlt, fun h => hy (Fin.ext h.2)⟩ hxy
                · exact hc ⟨(y, x), hgt, fun h => hx (Fin.ext h.2)⟩ hxy.symm⟩
            else
              Sum.inl ⟨c, by
                intro x y hxy
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · by_cases h01' : x.1 = 0 ∧ y.1 = 1
                  · exact h01 (by rw [show G.s = x from Fin.ext h01'.1.symm,
                      show G.t = y from Fin.ext h01'.2.symm]; exact hxy)
                  · exact hc ⟨(x, y), hlt, h01'⟩ hxy
                · by_cases h01' : y.1 = 0 ∧ x.1 = 1
                  · exact h01 (by rw [show G.s = y from Fin.ext h01'.1.symm,
                      show G.t = x from Fin.ext h01'.2.symm]; exact hxy.symm)
                  · exact hc ⟨(y, x), hgt, h01'⟩ hxy.symm⟩
          invFun := fun s =>
            match s with
            | Sum.inl f => ⟨f, fun ⟨⟨x, y⟩, hlt, _⟩ hEq => ne_of_lt hlt (f.injective hEq)⟩
            | Sum.inr f => ⟨fun x => f (G.closeMap x), by
                intro ⟨⟨x, y⟩, hlt, hnot01⟩ hEq
                have hinj := f.injective hEq
                by_cases hx : x = G.t
                · subst hx
                  have hy : y ≠ G.t := ne_of_gt hlt
                  have h1 : G.closeMap G.t = ⟨G.s, G.hst⟩ := by simp [closeMap]
                  have h2 : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
                  rw [h1, h2] at hinj
                  have hys : y = G.s := (congrArg Subtype.val hinj).symm
                  have : G.t.1 < G.s.1 := hys ▸ hlt
                  simp [G] at this
                · by_cases hy : y = G.t
                  · subst hy
                    have h1 : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
                    have h2 : G.closeMap G.t = ⟨G.s, G.hst⟩ := by simp [closeMap]
                    rw [h1, h2] at hinj
                    exact hnot01 ⟨congrArg Fin.val (congrArg Subtype.val hinj), rfl⟩
                  · have h1 : G.closeMap x = ⟨x, hx⟩ := by simp [closeMap, hx]
                    have h2 : G.closeMap y = ⟨y, hy⟩ := by simp [closeMap, hy]
                    rw [h1, h2] at hinj
                    exact ne_of_lt hlt (congrArg Subtype.val hinj)⟩
          left_inv := fun ⟨c, hc⟩ => by
            apply Subtype.ext; funext x
            by_cases h01 : c G.s = c G.t
            · simp only [h01, ↓reduceDIte]
              by_cases hxt : x = G.t
              · subst hxt; simp only [closeMap, ↓reduceDIte]; exact h01
              · simp only [closeMap, hxt, ↓reduceDIte]; rfl
            · simp only [h01, ↓reduceDIte]; rfl
          right_inv := fun s => by
            rcases s with f | f
            · have hne : f G.s ≠ f G.t := fun h => G.hst (f.injective h)
              simp only [hne, ↓reduceDIte]
              rfl
            · have heq : f (G.closeMap G.s) = f (G.closeMap G.t) :=
                congrArg f (by simp [closeMap, G.hst])
              simp only [heq, ↓reduceDIte]
              congr 1; ext ⟨x, hx⟩
              exact congrArg (fun y => (f y).1) (by simp [closeMap, hx]) }
      rw [Fintype.card_congr e1, Fintype.card_sum, Fintype.card_embedding_eq,
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      have hcardV : Fintype.card G.closeV = m - 1 := by
        have h1 : Fintype.card G.closeV + 1 = Fintype.card G.V := card_sub_ne G.t
        have h2 : Fintype.card G.V = m := Fintype.card_fin m
        omega
      rw [hcardV]
      push_cast; rfl
    rw [rc_open] at hopen
    simp only [P_diff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_X, eval_zDiffPoly, eval_fallPoly_nat]
    linarith
  have hpoly_zero : ∀ P : Polynomial ℝ, (∀ n : ℕ, P.eval (n : ℝ) = 0) → P = 0 := by
    intro P hP
    by_contra hne
    have hinf : (Set.range (Nat.cast : ℕ → ℝ)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    have hfin : {x : ℝ | P.eval x = 0}.Finite := by
      refine (P.roots.toFinset.finite_toSet).subset ?_
      intro x hx; have hx' : P.eval x = 0 := hx; simp [Polynomial.mem_roots hne, hx']
    exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hP n))
  have hPc0 := hpoly_zero P_close hnat_close
  have hPd0 := hpoly_zero P_diff hnat_diff
  have hc_eval := congrArg (Polynomial.eval q) hPc0
  have hd_eval := congrArg (Polynomial.eval q) hPd0
  simp only [P_close, P_diff, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, eval_zSamePoly,
    eval_zDiffPoly] at hc_eval hd_eval
  exact ⟨sub_eq_zero.mp hd_eval, sub_eq_zero.mp hc_eval⟩

lemma completeMinusEdge_vEff (m : ℕ) (hm : 4 ≤ m) {q : ℝ}
    (hlo : ((m - 2 : ℕ) : ℝ) < q) (hhi : q < ((m - 1 : ℕ) : ℝ)) :
    (completeMinusEdge m (by omega)).zDiff q (-1) ≠ 0 ∧
    1 + (completeMinusEdge m (by omega)).vEff q (-1) < -1 := by
  have hform := completeMinusEdge_formulas m (by omega) q
  have hm1 : 1 < q := by
    have : (2 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 2)
    linarith
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hfall_eval : ∀ k : ℕ, (fallPoly k).eval q = ∏ i ∈ Finset.range k, (q - (i : ℝ)) := by
    intro k; simp [fallPoly, Polynomial.eval_prod]
  have hfall_m_ne : (fallPoly m).eval q ≠ 0 := by
    rw [hfall_eval, Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hle : i ≤ m - 2
    · have : (i : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      linarith
    · have : i = m - 1 := by omega
      subst this; linarith
  have hzd : (completeMinusEdge m (by omega)).zDiff q (-1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hform; exact hfall_m_ne hform.1.symm
  have hfall_rel : (fallPoly m).eval q = (fallPoly (m - 1)).eval q * (q - ((m - 1 : ℕ) : ℝ)) := by
    rw [hfall_eval, hfall_eval, show m = (m - 1) + 1 by omega, Finset.prod_range_succ]
    simp [show m - 1 + 1 - 1 = m - 1 by omega]
  have h1v : 1 + (completeMinusEdge m (by omega)).vEff q (-1) =
      (q - 1) / (q - ((m - 1 : ℕ) : ℝ)) := by
    unfold vEff
    have hden_ne : q - ((m - 1 : ℕ) : ℝ) ≠ 0 := by linarith
    have hnum : (completeMinusEdge m (by omega)).zSame q (-1) +
        (completeMinusEdge m (by omega)).zDiff q (-1) =
        (fallPoly (m - 1)).eval q / q := by
      have := hform.2; field_simp [hq0]; linarith
    have hden : (completeMinusEdge m (by omega)).zDiff q (-1) =
        (fallPoly m).eval q / (q * (q - 1)) := by
      have := hform.1; field_simp [hq0, hq1]; linarith
    have hfall_m1_ne : (fallPoly (m - 1)).eval q ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hfall_rel; exact hfall_m_ne hfall_rel
    calc
      1 + (completeMinusEdge m (by omega)).zSame q (-1) /
          (completeMinusEdge m (by omega)).zDiff q (-1)
        = ((completeMinusEdge m (by omega)).zSame q (-1) +
            (completeMinusEdge m (by omega)).zDiff q (-1)) /
          (completeMinusEdge m (by omega)).zDiff q (-1) := by field_simp [hzd]; ring
      _ = ((fallPoly (m - 1)).eval q / q) /
          ((fallPoly (m - 1)).eval q * (q - ((m - 1 : ℕ) : ℝ)) / (q * (q - 1))) := by
            rw [hnum, hden, hfall_rel]
      _ = (q - 1) / (q - ((m - 1 : ℕ) : ℝ)) := by
            field_simp [hq0, hq1, hden_ne, hfall_m1_ne]
  refine ⟨hzd, ?_⟩
  rw [h1v]
  have hneg : q - ((m - 1 : ℕ) : ℝ) < 0 := by linarith
  have hgt_neg1 : -1 < q - ((m - 1 : ℕ) : ℝ) := by
    have : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - 2 + 1 = m - 1)
    linarith
  rw [div_lt_iff_of_neg hneg]
  have hm_ge : (m : ℝ) ≤ 2 * ((m - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 2 * (m - 2))
  have hm1_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (by omega : m - 1 + 1 = m)
  linarith

end TwoTerm

end

/-! ### Computable Flow Deletion-Contraction Evaluator for Petersen - e -/

def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: t =>
    match polyTrim t with
    | [] => if a = 0 then [] else [a]
    | t' => a :: t'

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: ta, b :: tb => (a + b) :: polyAdd ta tb

def polySub : List ℤ → List ℤ → List ℤ
  | [], b => b.map (-·)
  | a, [] => a
  | a :: ta, b :: tb => (a - b) :: polySub ta tb

def polyMulOneSubQ (p : List ℤ) : List ℤ :=
  polyTrim (polySub p (0 :: p))

def polyMulNegQ (p : List ℤ) : List ℤ :=
  match p with
  | [] => []
  | _ => polyTrim (0 :: p.map (-·))

def polyPowQ : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => 0 :: polyPowQ n

def degOf (es : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  es.foldl (fun acc e => acc + (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) 0

def hasDeg1 (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (List.range n).any (fun x => degOf es x == 1)

def findLoopIdx : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (u, v) :: t =>
    if u == v then some 0
    else (findLoopIdx t).map (· + 1)

def removeAt {α : Type*} : ℕ → List α → List α
  | _, [] => []
  | 0, _ :: t => t
  | k + 1, h :: t => h :: removeAt k t

def pickMinDegIdx (es : List (ℕ × ℕ)) : ℕ :=
  let rec go (idx : ℕ) (bestIdx : ℕ) (bestD : ℕ) : List (ℕ × ℕ) → ℕ
    | [] => bestIdx
    | (u, v) :: t =>
      let d := degOf es u + degOf es v
      if d < bestD then go (idx + 1) idx d t
      else go (idx + 1) bestIdx bestD t
  match es with
  | [] => 0
  | (u, v) :: t => go 1 0 (degOf es u + degOf es v) t

def contractVertex (u v x : ℕ) : ℕ :=
  let y := if x = v then u else x
  if v < y then y - 1 else y

def contractEdges (u v : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.map (fun e => (contractVertex u v e.1, contractVertex u v e.2))

def evalRCFlow : ℕ → ℕ → List (ℕ × ℕ) → List ℤ
  | 0, _, _ => []
  | fuel + 1, n, es =>
    match es with
    | [] => polyPowQ n
    | _ :: _ =>
      match findLoopIdx es with
      | some idx => polyMulOneSubQ (evalRCFlow fuel n (removeAt idx es))
      | none =>
        if hasDeg1 n es then []
        else
          let idx := pickMinDegIdx es
          let e := es.getD idx (0, 0)
          let rest := removeAt idx es
          polyTrim (polyAdd (evalRCFlow fuel n rest)
            (polyMulNegQ (evalRCFlow fuel (n - 1) (contractEdges e.1 e.2 rest))))

def petersenOpenEdges : List (ℕ × ℕ) :=
  [(1,2), (2,3), (3,4), (4,0),
   (5,7), (7,9), (9,6), (6,8), (8,5),
   (0,5), (1,6), (2,7), (3,8), (4,9)]

def petersenCloseEdges : List (ℕ × ℕ) :=
  contractEdges 0 1 petersenOpenEdges

lemma evalRCFlow_petersen_open :
    evalRCFlow 15 10 petersenOpenEdges =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -66, 157, -138, 58, -12, 1] := by
  decide

lemma evalRCFlow_petersen_close :
    evalRCFlow 15 9 petersenCloseEdges =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 174, -463, 486, -267, 83, -14, 1] := by
  decide

noncomputable section

open scoped Classical

def polyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: t, q => (a : ℝ) + q * polyEval t q

lemma polyEval_trim (p : List ℤ) (q : ℝ) : polyEval (polyTrim p) q = polyEval p q := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [polyTrim]
    cases h : polyTrim t with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · subst ha; simp [polyEval, ← ih]
      · simp [ha, polyEval, ← ih]
    | cons b t' =>
      rw [h] at ih
      simp [polyEval, ← ih]

lemma polyEval_add (a b : List ℤ) (q : ℝ) :
    polyEval (polyAdd a b) q = polyEval a q + polyEval b q := by
  induction a generalizing b with
  | nil => simp [polyAdd, polyEval]
  | cons x ta ih =>
    cases b with
    | nil => simp [polyAdd, polyEval]
    | cons y tb => simp [polyAdd, polyEval, ih]; ring

lemma polyEval_sub (a b : List ℤ) (q : ℝ) :
    polyEval (polySub a b) q = polyEval a q - polyEval b q := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simp [polySub, polyEval]
    | cons y tb ihb =>
      simp only [polySub, List.map_cons, polyEval, Int.cast_neg, zero_sub] at ihb ⊢
      rw [ihb]; ring
  | cons x ta ih =>
    cases b with
    | nil => simp [polySub, polyEval]
    | cons y tb => simp [polySub, polyEval, ih]; ring

lemma polyEval_mulOneSubQ (p : List ℤ) (q : ℝ) :
    polyEval (polyMulOneSubQ p) q = (1 - q) * polyEval p q := by
  rw [polyMulOneSubQ, polyEval_trim, polyEval_sub]
  simp [polyEval]; ring

lemma polyEval_mulNegQ (p : List ℤ) (q : ℝ) :
    polyEval (polyMulNegQ p) q = (-q) * polyEval p q := by
  cases p with
  | nil => simp [polyMulNegQ, polyEval]
  | cons a t =>
    simp only [polyMulNegQ, polyEval_trim, polyEval, Int.cast_zero, zero_add]
    have hmap : ∀ l : List ℤ, polyEval (l.map (-·)) q = -polyEval l q := by
      intro l
      induction l with
      | nil => simp [polyEval]
      | cons x tl ih => simp [polyEval, ih]; ring
    rw [show ((a :: t).map (-·)) = (-a) :: t.map (-·) from rfl, polyEval, hmap]
    push_cast; ring

lemma polyEval_powQ (n : ℕ) (q : ℝ) : polyEval (polyPowQ n) q = q ^ n := by
  induction n with
  | zero => simp [polyPowQ, polyEval]
  | succ n ih => simp [polyPowQ, polyEval, ih, pow_succ']

def rcList (n : ℕ) (es : List (ℕ × ℕ)) (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (q v : ℝ) : ℝ :=
  rc (fun i : Fin es.length => (⟨(es.get i).1, (hwf _ (List.get_mem es i)).1⟩ : Fin n))
     (fun i : Fin es.length => (⟨(es.get i).2, (hwf _ (List.get_mem es i)).2⟩ : Fin n)) q v

lemma rcList_nil (n : ℕ) (hwf : ∀ e ∈ ([] : List (ℕ × ℕ)), e.1 < n ∧ e.2 < n) (q v : ℝ) :
    rcList n [] hwf q v = q ^ n := by
  unfold rcList rc
  have hpow : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by
    ext A; simp [Finset.eq_empty_of_isEmpty]
  rw [hpow, Finset.sum_singleton, comp_empty, Fintype.card_fin, Finset.card_empty, pow_zero, mul_one]

lemma removeAt_mem {α : Type*} {k : ℕ} {l : List α} {x : α} (hx : x ∈ removeAt k l) : x ∈ l := by
  induction l generalizing k with
  | nil => simp [removeAt] at hx
  | cons h t ih =>
    cases k with
    | zero => exact List.mem_cons_of_mem h hx
    | succ k =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem h (ih ht)

lemma removeAt_length {α : Type*} {k : ℕ} {l : List α} (hk : k < l.length) :
    (removeAt k l).length + 1 = l.length := by
  induction l generalizing k with
  | nil => simp at hk
  | cons h t ih =>
    cases k with
    | zero => simp [removeAt]
    | succ k =>
      simp only [removeAt, List.length_cons] at hk ⊢
      have := ih (k := k) (by omega)
      omega

lemma removeAt_get {α : Type*} (l : List α) (k : Fin l.length) (i : Fin (removeAt k.1 l).length) :
    (removeAt k.1 l).get i =
      l.get ⟨if i.1 < k.1 then i.1 else i.1 + 1, by
        have hlen := removeAt_length k.2
        have hi := i.2
        split_ifs <;> omega⟩ := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons h t ih =>
    cases k using Fin.cases with
    | zero =>
      simp [removeAt, List.get_eq_getElem]
      rfl
    | succ k' =>
      cases i using Fin.cases with
      | zero => simp [removeAt]
      | succ i' =>
        have ih' := ih k' i'
        simp only [removeAt, List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ] at ih' ⊢
        rw [ih']
        by_cases hlt : i'.1 < k'.1
        · have hlt2 : i'.1 + 1 < k'.1 + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (i'.1 + 1 < k'.1 + 1) := by omega
          simp [hlt, hlt2]

lemma rcList_split_at (n : ℕ) (es : List (ℕ × ℕ)) (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (k : Fin es.length) (q v : ℝ) :
    let a : Fin es.length → Fin n := fun i => ⟨(es.get i).1, (hwf _ (List.get_mem es i)).1⟩
    let b : Fin es.length → Fin n := fun i => ⟨(es.get i).2, (hwf _ (List.get_mem es i)).2⟩
    let rest := removeAt k.1 es
    let hwf' : ∀ e ∈ rest, e.1 < n ∧ e.2 < n := fun e he => hwf e (removeAt_mem he)
    let a' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).1, (hwf' _ (List.get_mem rest i)).1⟩
    let b' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).2, (hwf' _ (List.get_mem rest i)).2⟩
    rcList n es hwf q v =
      rcList n rest hwf' q v +
      v * ∑ A ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
        q ^ (if (graphOf a' b' A).Reachable (a k) (b k) then comp a' b' A else comp a' b' A - 1) *
        v ^ A.card := by
  intro a b rest hwf' a' b'
  have hlen_rest : rest.length + 1 = es.length := removeAt_length k.2
  -- Build embedding emb : Fin rest.length ↪ Fin es.length avoiding k
  let embFun : Fin rest.length → Fin es.length := fun i =>
    ⟨if i.1 < k.1 then i.1 else i.1 + 1, by have hi := i.2; split_ifs <;> omega⟩
  have hemb_inj : Function.Injective embFun := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [embFun] at hv
    apply Fin.ext
    split_ifs at hv <;> omega
  let emb : Fin rest.length ↪ Fin es.length := ⟨embFun, hemb_inj⟩
  have hemb_ne : ∀ i, emb i ≠ k := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp [emb, embFun] at hv
    split_ifs at hv <;> omega
  have hemb_ab : ∀ i, a (emb i) = a' i ∧ b (emb i) = b' i := by
    intro i
    have hg := removeAt_get es k i
    constructor <;> apply Fin.ext <;> simp only [a, b, a', b', emb, embFun, Function.Embedding.coeFn_mk]
    · exact congrArg Prod.fst hg.symm
    · exact congrArg Prod.snd hg.symm
  have hcomp_map : ∀ A : Finset (Fin rest.length),
      comp a b (A.map emb) = comp a' b' A ∧
      ((graphOf a b (A.map emb)).Reachable (a k) (b k) ↔ (graphOf a' b' A).Reachable (a k) (b k)) := by
    intro A
    have hgr : graphOf a b (A.map emb) = graphOf a' b' A := by
      ext u w
      simp only [graphOf_adj, Finset.mem_map]
      constructor
      · rintro ⟨hne, j, ⟨i, hi, rfl⟩, hpair⟩
        rw [(hemb_ab i).1, (hemb_ab i).2] at hpair
        exact ⟨hne, i, hi, hpair⟩
      · rintro ⟨hne, i, hi, hpair⟩
        refine ⟨hne, emb i, ⟨i, hi, rfl⟩, ?_⟩
        rw [(hemb_ab i).1, (hemb_ab i).2]
        exact hpair
    exact ⟨by simp [comp, hgr], by simp [hgr]⟩
  -- Split powerset of Fin es.length into k ∉ B and k ∈ B
  unfold rcList rc
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin es.length)).powerset
    (fun B => k ∉ B)]
  congr 1
  · -- k ∉ B corresponds to B = A.map emb
    refine Finset.sum_nbij' (fun B => B.preimage emb hemb_inj.injOn) (fun A => A.map emb)
      ?_ ?_ ?_ ?_ ?_
    · intro B _; simp
    · intro A _
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_map]
      rintro ⟨i, _, hi⟩; exact hemb_ne i hi
    · intro B hB
      have hkB : k ∉ B := (Finset.mem_filter.mp hB).2
      ext j
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        have hne : j ≠ k := fun h => hkB (h ▸ hj)
        have hneV : j.1 ≠ k.1 := fun h => hne (Fin.ext h)
        have hj2 := j.2
        refine ⟨⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, ?_, ?_⟩
        · convert hj using 1
          apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
        · apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
    · intro A _
      ext i; simp
    · intro B hB
      have hkB : k ∉ B := (Finset.mem_filter.mp hB).2
      have hB_eq : (B.preimage emb hemb_inj.injOn).map emb = B := by
        ext j
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj
          have hne : j ≠ k := fun h => hkB (h ▸ hj)
          have hneV : j.1 ≠ k.1 := fun h => hne (Fin.ext h)
          have hj2 := j.2
          refine ⟨⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, ?_, ?_⟩
          · convert hj using 1
            apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
          · apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
      conv_lhs => rw [← hB_eq]
      rw [(hcomp_map _).1, Finset.card_map]
  · -- k ∈ B corresponds to B = insert k (A.map emb)
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun B => (B.erase k).preimage emb hemb_inj.injOn)
      (fun A => insert k (A.map emb)) ?_ ?_ ?_ ?_ ?_
    · intro B _; simp
    · intro A _; simp
    · intro B hB
      have hkB : k ∈ B := by simpa using (Finset.mem_filter.mp hB).2
      ext j
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨i, ⟨_, hi⟩, rfl⟩)
        · exact hkB
        · exact hi
      · intro hj
        by_cases hjk : j = k
        · exact Or.inl hjk
        · right
          have hneV : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          have hj2 := j.2
          refine ⟨⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, ?_, ?_⟩
          · have hEq : emb ⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩ = j := by
              apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
            rw [hEq]; exact ⟨hjk, hj⟩
          · apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
    · intro A _
      ext i
      simp only [Finset.mem_preimage, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
        hemb_ne i, false_or]
      constructor
      · rintro ⟨_, i', hi', hEq⟩; exact hemb_inj hEq ▸ hi'
      · intro hi; exact ⟨hemb_ne i, i, hi, rfl⟩
    · intro B hB
      have hkB : k ∈ B := by simpa using (Finset.mem_filter.mp hB).2
      let A := (B.erase k).preimage emb hemb_inj.injOn
      have hB_eq : insert k (A.map emb) = B := by
        ext j
        simp only [A, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨i, ⟨_, hi⟩, rfl⟩)
          · exact hkB
          · exact hi
        · intro hj
          by_cases hjk : j = k
          · exact Or.inl hjk
          · right
            have hneV : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            have hj2 := j.2
            refine ⟨⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, ?_, ?_⟩
            · have hEq : emb ⟨if j.1 < k.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩ = j := by
                apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
              rw [hEq]; exact ⟨hjk, hj⟩
            · apply Fin.ext; dsimp [emb, embFun]; split_ifs <;> omega
      have hk_not : k ∉ A.map emb := by
        simp only [Finset.mem_map]; rintro ⟨i, _, hi⟩; exact hemb_ne i hi
      conv_lhs => rw [← hB_eq]
      rw [Finset.card_insert_of_notMem hk_not, Finset.card_map, pow_succ']
      have hcm := hcomp_map A
      by_cases hr : (graphOf a' b' A).Reachable (a k) (b k)
      · have hr' : (graphOf a b (A.map emb)).Reachable (a k) (b k) := hcm.2.mpr hr
        rw [comp_insert_eq_of_reachable a b (A.map emb) k hr', hcm.1]
        rw [if_pos hr]; ring
      · have hr' : ¬ (graphOf a b (A.map emb)).Reachable (a k) (b k) := fun h => hr (hcm.2.mp h)
        have hsub := comp_insert_add_one_of_not_reachable a b (A.map emb) k hr'
        have hcomp_val : comp a b (insert k (A.map emb)) = comp a' b' A - 1 := by omega
        rw [hcomp_val, if_neg hr]; ring

lemma rcList_loop (n : ℕ) (es : List (ℕ × ℕ)) (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (k : Fin es.length) (hloop : (es.get k).1 = (es.get k).2) (q : ℝ) :
    rcList n es hwf q (-q) =
      (1 - q) * rcList n (removeAt k.1 es) (fun e he => hwf e (removeAt_mem he)) q (-q) := by
  have hsp := rcList_split_at n es hwf k q (-q)
  dsimp only at hsp
  rw [hsp]
  let rest := removeAt k.1 es
  let a' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem _ i))).1⟩
  let b' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem _ i))).2⟩
  have heq : (⟨(es.get k).1, (hwf _ (List.get_mem es k)).1⟩ : Fin n) =
      ⟨(es.get k).2, (hwf _ (List.get_mem es k)).2⟩ := Fin.ext hloop
  have hsum : (∑ A ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
      q ^ (if (graphOf a' b' A).Reachable
        ⟨(es.get k).1, (hwf _ (List.get_mem es k)).1⟩ ⟨(es.get k).2, (hwf _ (List.get_mem es k)).2⟩
        then comp a' b' A else comp a' b' A - 1) * (-q) ^ A.card) =
      rcList n rest (fun e he => hwf e (removeAt_mem he)) q (-q) := by
    unfold rcList rc
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [heq, if_pos (SimpleGraph.Reachable.refl _)]
  rw [hsum]; ring

lemma rcList_delete_contract (n : ℕ) (es : List (ℕ × ℕ)) (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (k : Fin es.length) (hne : (es.get k).1 ≠ (es.get k).2) (q : ℝ) :
    let u := (es.get k).1
    let v := (es.get k).2
    let rest := removeAt k.1 es
    let hwf' : ∀ e ∈ rest, e.1 < n ∧ e.2 < n := fun e he => hwf e (removeAt_mem he)
    let hwfC : ∀ e ∈ contractEdges u v rest, e.1 < n - 1 ∧ e.2 < n - 1 := by
      intro e he
      rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      have h0 := hwf' e₀ he₀
      have hu : u < n := (hwf _ (List.get_mem es k)).1
      have hv : v < n := (hwf _ (List.get_mem es k)).2
      constructor <;> (dsimp [contractVertex]; split_ifs <;> omega)
    rcList n es hwf q (-q) =
      rcList n rest hwf' q (-q) + (-q) * rcList (n - 1) (contractEdges u v rest) hwfC q (-q) := by
  intro u v rest hwf' hwfC
  have hsp := rcList_split_at n es hwf k q (-q)
  dsimp only at hsp
  rw [hsp]
  congr 1
  -- Build TwoTerm G from rest with terminals s = u, t = v
  let hu : u < n := (hwf _ (List.get_mem es k)).1
  let hv : v < n := (hwf _ (List.get_mem es k)).2
  let G : TwoTerm :=
    { V := Fin n
      E := Fin rest.length
      a := fun i => ⟨(rest.get i).1, (hwf' _ (List.get_mem rest i)).1⟩
      b := fun i => ⟨(rest.get i).2, (hwf' _ (List.get_mem rest i)).2⟩
      s := ⟨u, hu⟩
      t := ⟨v, hv⟩
      hst := fun h => hne (congrArg Fin.val h) }
  -- Show the inner sum equals rc G.closeA G.closeB q (-q)
  have h1 : (∑ A ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
      q ^ (if (graphOf G.a G.b A).Reachable G.s G.t then comp G.a G.b A else comp G.a G.b A - 1) *
        (-q) ^ A.card) = rc G.closeA G.closeB q (-q) := by
    unfold rc
    refine Finset.sum_congr rfl ?_
    intro A _
    have hcl := TwoTerm.comp_close G A
    by_cases hr : (graphOf G.a G.b A).Reachable G.s G.t
    · have hc := TwoTerm.comp_eq_intComp_add_one G A hr
      simp only [hr, ↓reduceIte]
      rw [hcl, hc]
    · have hc := TwoTerm.comp_eq_intComp_add_two G A hr
      simp only [hr, ↓reduceIte]
      rw [hcl, hc]; simp
  -- Show rc G.closeA G.closeB q (-q) = rcList (n - 1) (contractEdges u v rest) hwfC q (-q) via rc_congr
  have h2 : rc G.closeA G.closeB q (-q) = rcList (n - 1) (contractEdges u v rest) hwfC q (-q) := by
    let eV : {x : Fin n // x ≠ (⟨v, hv⟩ : Fin n)} ≃ Fin (n - 1) :=
      { toFun := fun ⟨x, hx⟩ =>
          ⟨if v < x.1 then x.1 - 1 else x.1, by
            have hxv : x.1 ≠ v := fun h => hx (Fin.ext h)
            have hx2 : x.1 < n := x.2
            split_ifs <;> omega⟩
        invFun := fun y =>
          ⟨⟨if y.1 < v then y.1 else y.1 + 1, by have hy2 : y.1 < n - 1 := y.2; split_ifs <;> omega⟩, by
            intro h
            have hEq : (if y.1 < v then y.1 else y.1 + 1) = v := congrArg Fin.val h
            split_ifs at hEq <;> omega⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; apply Fin.ext
          have hxv : x.1 ≠ v := fun h => hx (Fin.ext h)
          change (if (if v < x.1 then x.1 - 1 else x.1) < v then
              (if v < x.1 then x.1 - 1 else x.1) else (if v < x.1 then x.1 - 1 else x.1) + 1) = x.1
          split_ifs <;> omega
        right_inv := fun y => by
          apply Fin.ext
          change (if v < (if y.1 < v then y.1 else y.1 + 1) then
              (if y.1 < v then y.1 else y.1 + 1) - 1 else (if y.1 < v then y.1 else y.1 + 1)) = y.1
          split_ifs <;> omega }
    let eE : Fin rest.length ≃ Fin (contractEdges u v rest).length :=
      finCongr (by simp [contractEdges])
    refine rc_congr G.closeA G.closeB _ _ eV eE ?_ ?_ q (-q)
    · intro i
      apply Fin.ext
      have hlhs : ((contractEdges u v rest).get (eE i)).1 = contractVertex u v (rest.get i).1 := by
        simp [contractEdges, eE]; rfl
      change ((contractEdges u v rest).get (eE i)).1 =
        (if v < (G.closeMap (G.a i)).1.1 then (G.closeMap (G.a i)).1.1 - 1 else (G.closeMap (G.a i)).1.1)
      rw [hlhs]
      have hga : (G.a i).1 = (rest.get i).1 := rfl
      by_cases h1 : G.a i = G.t
      · have hv1 : (rest.get i).1 = v := by rw [← hga, h1]
        have hcm : (G.closeMap (G.a i)).1.1 = u := by rw [TwoTerm.closeMap, dif_pos h1]
        rw [hcm, contractVertex, if_pos hv1]
      · have hv1 : (rest.get i).1 ≠ v := fun h => h1 (Fin.ext h)
        have hcm : (G.closeMap (G.a i)).1.1 = (rest.get i).1 := by simp [TwoTerm.closeMap, h1, hga]
        rw [hcm, contractVertex, if_neg hv1]
    · intro i
      apply Fin.ext
      have hlhs : ((contractEdges u v rest).get (eE i)).2 = contractVertex u v (rest.get i).2 := by
        simp [contractEdges, eE]; rfl
      change ((contractEdges u v rest).get (eE i)).2 =
        (if v < (G.closeMap (G.b i)).1.1 then (G.closeMap (G.b i)).1.1 - 1 else (G.closeMap (G.b i)).1.1)
      rw [hlhs]
      have hgb : (G.b i).1 = (rest.get i).2 := rfl
      by_cases h1 : G.b i = G.t
      · have hv1 : (rest.get i).2 = v := by rw [← hgb, h1]
        have hcm : (G.closeMap (G.b i)).1.1 = u := by rw [TwoTerm.closeMap, dif_pos h1]
        rw [hcm, contractVertex, if_pos hv1]
      · have hv1 : (rest.get i).2 ≠ v := fun h => h1 (Fin.ext h)
        have hcm : (G.closeMap (G.b i)).1.1 = (rest.get i).2 := by simp [TwoTerm.closeMap, h1, hgb]
        rw [hcm, contractVertex, if_neg hv1]
  rw [h1, h2]

lemma findLoopIdx_some_eq {es : List (ℕ × ℕ)} {idx : ℕ} (h : findLoopIdx es = some idx) :
    ∃ hlt : idx < es.length, (es.get ⟨idx, hlt⟩).1 = (es.get ⟨idx, hlt⟩).2 := by
  induction es generalizing idx with
  | nil => simp [findLoopIdx] at h
  | cons e t ih =>
    rcases e with ⟨u, v⟩
    simp only [findLoopIdx] at h
    split_ifs at h with huv
    · injection h with h0; subst h0
      exact ⟨by simp, by simpa using huv⟩
    · cases h2 : findLoopIdx t with
      | none => simp [h2] at h
      | some k =>
        simp [h2] at h; subst h
        obtain ⟨hlt, heq⟩ := ih h2
        exact ⟨by simp; omega, by simpa using heq⟩

lemma findLoopIdx_none_loopless {es : List (ℕ × ℕ)} (h : findLoopIdx es = none) :
    ∀ e ∈ es, e.1 ≠ e.2 := by
  induction es with
  | nil => intro _ he; cases he
  | cons e t ih =>
    rcases e with ⟨u, v⟩
    simp only [findLoopIdx] at h
    split_ifs at h with huv
    have ht : findLoopIdx t = none := by
      cases h2 : findLoopIdx t with
      | none => rfl
      | some k => rw [h2] at h; simp at h
    intro e' he'
    rcases List.mem_cons.mp he' with hEq | ht'
    · subst hEq; simpa using huv
    · exact ih ht e' ht'

lemma degOf_eq_sum (es : List (ℕ × ℕ)) (x : ℕ) :
    degOf es x = ∑ i : Fin es.length,
      ((if (es.get i).1 = x then 1 else 0) + (if (es.get i).2 = x then 1 else 0)) := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      l.foldl (fun a e => a + (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) acc =
      acc + ∑ i : Fin l.length,
        ((if (l.get i).1 = x then 1 else 0) + (if (l.get i).2 = x then 1 else 0)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons e t ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have hsum : (∑ i : Fin (e :: t).length,
          ((if ((e :: t).get i).1 = x then 1 else 0) + (if ((e :: t).get i).2 = x then 1 else 0))) =
          ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) +
          ∑ i : Fin t.length, ((if (t.get i).1 = x then 1 else 0) + (if (t.get i).2 = x then 1 else 0)) :=
        Fin.sum_univ_succ (n := t.length)
          (fun i : Fin (t.length + 1) =>
            (if ((e :: t).get i).1 = x then 1 else 0) + (if ((e :: t).get i).2 = x then 1 else 0))
      rw [hsum]; omega
  simpa [degOf] using hfold es 0

lemma rcList_deg1_zero (n : ℕ) (es : List (ℕ × ℕ)) (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hnoloop : findLoopIdx es = none) (hdeg : hasDeg1 n es = true) (q : ℝ) :
    rcList n es hwf q (-q) = 0 := by
  simp only [hasDeg1, List.any_eq_true, List.mem_range, beq_iff_eq] at hdeg
  obtain ⟨x, hxn, hxdeg⟩ := hdeg
  rw [degOf_eq_sum] at hxdeg
  -- There exists a unique index k : Fin es.length touching x
  have hex : ∃ k : Fin es.length, (es.get k).1 = x ∨ (es.get k).2 = x := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin es.length,
        ((if (es.get i).1 = x then 1 else 0) + (if (es.get i).2 = x then 1 else 0)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [if_neg (hnone i).1, if_neg (hnone i).2]; rfl)
    omega
  obtain ⟨k, hk⟩ := hex
  have hk_ne : (es.get k).1 ≠ (es.get k).2 := findLoopIdx_none_loopless hnoloop _ (List.get_mem es k)
  have hk_term : (if (es.get k).1 = x then 1 else 0) + (if (es.get k).2 = x then 1 else 0) = 1 := by
    rcases hk with h1 | h2
    · have h2 : (es.get k).2 ≠ x := fun h => hk_ne (h1.trans h.symm)
      rw [if_pos h1, if_neg h2]
    · have h1 : (es.get k).1 ≠ x := fun h => hk_ne (h.trans h2.symm)
      rw [if_neg h1, if_pos h2]
  have hother : ∀ i : Fin es.length, i ≠ k → (es.get i).1 ≠ x ∧ (es.get i).2 ≠ x := by
    intro i hi
    have hle : ((if (es.get k).1 = x then 1 else 0) + (if (es.get k).2 = x then 1 else 0)) +
        ((if (es.get i).1 = x then 1 else 0) + (if (es.get i).2 = x then 1 else 0)) ≤
        ∑ j : Fin es.length,
          ((if (es.get j).1 = x then 1 else 0) + (if (es.get j).2 = x then 1 else 0)) := by
      have hsub : ({k, i} : Finset (Fin es.length)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun j : Fin es.length =>
        (if (es.get j).1 = x then 1 else 0) + (if (es.get j).2 = x then 1 else 0)) hsub
      rw [Finset.sum_pair hi.symm] at this
      exact this
    rw [hk_term, hxdeg] at hle
    constructor
    · intro h1; rw [if_pos h1] at hle; omega
    · intro h2; rw [if_pos h2] at hle; omega
  -- Now apply rcList_split_at k: in rest, NO edge touches x!
  have hsp := rcList_split_at n es hwf k q (-q)
  dsimp only at hsp
  rw [hsp]
  let rest := removeAt k.1 es
  let a' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem rest i))).1⟩
  let b' : Fin rest.length → Fin n := fun i => ⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem rest i))).2⟩
  have hrest_no_x : ∀ i : Fin rest.length, (rest.get i).1 ≠ x ∧ (rest.get i).2 ≠ x := by
    intro i
    rw [removeAt_get es k i]
    refine hother _ ?_
    intro hEq
    have := congrArg Fin.val hEq
    dsimp at this; split_ifs at this <;> omega
  have hnot_reach : ∀ A : Finset (Fin rest.length),
      ¬ (graphOf a' b' A).Reachable
        ⟨(es.get k).1, (hwf _ (List.get_mem es k)).1⟩
        ⟨(es.get k).2, (hwf _ (List.get_mem es k)).2⟩ := by
    intro A hr
    have hisol : ∀ u w : Fin n, (graphOf a' b' A).Reachable u w → u.1 = x → w.1 = x := by
      intro u w ⟨p⟩ hu
      cases p with
      | nil => exact hu
      | cons hadj _ =>
        rw [graphOf_adj] at hadj
        rcases hadj with ⟨_, i, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact False.elim ((hrest_no_x i).1 ((congrArg Fin.val h1).trans hu))
        · exact False.elim ((hrest_no_x i).2 ((congrArg Fin.val h2).trans hu))
    rcases hk with h1 | h2
    · exact hk_ne (h1.trans (hisol _ _ hr h1).symm)
    · exact hk_ne ((hisol _ _ hr.symm h2).trans h2.symm)
  have hsum2 : (∑ A ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
      q ^ (if (graphOf a' b' A).Reachable
        ⟨(es.get k).1, (hwf _ (List.get_mem es k)).1⟩ ⟨(es.get k).2, (hwf _ (List.get_mem es k)).2⟩
        then comp a' b' A else comp a' b' A - 1) * (-q) ^ A.card) =
      ∑ A ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
        q ^ (comp a' b' A - 1) * (-q) ^ A.card := by
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [if_neg (hnot_reach A)]
  rw [hsum2]
  unfold rcList rc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro A _
  have hpos : 1 ≤ comp
      (fun i : Fin rest.length => (⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem rest i))).1⟩ : Fin n))
      (fun i : Fin rest.length => (⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem rest i))).2⟩ : Fin n)) A := by
    have hne : Nonempty (Fin n) := ⟨⟨x, hxn⟩⟩
    have hneC : Nonempty (graphOf
      (fun i : Fin rest.length => (⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem rest i))).1⟩ : Fin n))
      (fun i : Fin rest.length => (⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem rest i))).2⟩ : Fin n)) A).ConnectedComponent :=
      ⟨SimpleGraph.connectedComponentMk _ ⟨x, hxn⟩⟩
    rw [comp, Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hpow : q ^ comp
      (fun i : Fin rest.length => (⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem rest i))).1⟩ : Fin n))
      (fun i : Fin rest.length => (⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem rest i))).2⟩ : Fin n)) A =
      q * q ^ (comp
      (fun i : Fin rest.length => (⟨(rest.get i).1, (hwf _ (removeAt_mem (List.get_mem rest i))).1⟩ : Fin n))
      (fun i : Fin rest.length => (⟨(rest.get i).2, (hwf _ (removeAt_mem (List.get_mem rest i))).2⟩ : Fin n)) A - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [hpow]; ring

lemma pickMinDegIdx_lt {es : List (ℕ × ℕ)} (hne : es ≠ []) : pickMinDegIdx es < es.length := by
  have hgo : ∀ (l : List (ℕ × ℕ)) (i bi bd : ℕ), bi < es.length →
      i + l.length ≤ es.length → pickMinDegIdx.go es i bi bd l < es.length := by
    intro l
    induction l with
    | nil => intro _ _ _ hbi _; simpa [pickMinDegIdx.go] using hbi
    | cons e t ih =>
      intro i bi bd hbi hlen
      rcases e with ⟨u, v⟩
      simp only [pickMinDegIdx.go]
      split_ifs
      · exact ih (i + 1) i _ (by simp at hlen; omega) (by simp at hlen; omega)
      · exact ih (i + 1) bi bd hbi (by simp at hlen; omega)
  cases es with
  | nil => exact absurd rfl hne
  | cons e t =>
    rcases e with ⟨u, v⟩
    exact hgo t 1 0 _ (by simp) (by simp; omega)

lemma evalRCFlow_eq (fuel : ℕ) : ∀ (n : ℕ) (es : List (ℕ × ℕ))
    (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (_hlen : es.length < fuel) (q : ℝ),
    polyEval (evalRCFlow fuel n es) q = rcList n es hwf q (-q) := by
  induction fuel with
  | zero => intro _ _ _ hlen _; omega
  | succ fuel ih =>
    intro n es hwf hlen q
    cases es with
    | nil =>
      simp only [evalRCFlow, polyEval_powQ]
      exact (rcList_nil n hwf q (-q)).symm
    | cons e t =>
      simp only [evalRCFlow]
      cases hloop : findLoopIdx (e :: t) with
      | some idx =>
        obtain ⟨hlt, heq⟩ := findLoopIdx_some_eq hloop
        have hlen' : (removeAt idx (e :: t)).length < fuel := by
          have := removeAt_length hlt; omega
        rw [polyEval_mulOneSubQ, ih n (removeAt idx (e :: t))
          (fun e' he' => hwf e' (removeAt_mem he')) hlen' q]
        exact (rcList_loop n (e :: t) hwf ⟨idx, hlt⟩ heq q).symm
      | none =>
        by_cases hdeg : hasDeg1 n (e :: t) = true
        · simp only [hdeg, ↓reduceIte, polyEval]
          exact (rcList_deg1_zero n (e :: t) hwf hloop hdeg q).symm
        · have hdegF : hasDeg1 n (e :: t) = false := Bool.eq_false_iff.mpr hdeg
          simp only [hdegF, Bool.false_eq_true, ↓reduceIte]
          have hlt : pickMinDegIdx (e :: t) < (e :: t).length :=
            pickMinDegIdx_lt (List.cons_ne_nil e t)
          have hgetD : (e :: t).getD (pickMinDegIdx (e :: t)) (0, 0) =
              (e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
          have hne : ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).1 ≠
              ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).2 :=
            findLoopIdx_none_loopless hloop _ (List.get_mem (e :: t) ⟨pickMinDegIdx (e :: t), hlt⟩)
          have hlen1 : (removeAt (pickMinDegIdx (e :: t)) (e :: t)).length < fuel := by
            have := removeAt_length hlt; omega
          have hlen2 : (contractEdges ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).1
              ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).2
              (removeAt (pickMinDegIdx (e :: t)) (e :: t))).length < fuel := by
            simpa [contractEdges] using hlen1
          have hwf' : ∀ e' ∈ removeAt (pickMinDegIdx (e :: t)) (e :: t), e'.1 < n ∧ e'.2 < n :=
            fun e' he' => hwf e' (removeAt_mem he')
          have hwfC : ∀ e' ∈ contractEdges ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).1
              ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).2
              (removeAt (pickMinDegIdx (e :: t)) (e :: t)), e'.1 < n - 1 ∧ e'.2 < n - 1 := by
            intro e' he'
            rcases List.mem_map.mp he' with ⟨e₀, he₀, rfl⟩
            have h0 := hwf' e₀ he₀
            have hu : ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).1 < n :=
              (hwf _ (List.get_mem (e :: t) ⟨pickMinDegIdx (e :: t), hlt⟩)).1
            have hv : ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).2 < n :=
              (hwf _ (List.get_mem (e :: t) ⟨pickMinDegIdx (e :: t), hlt⟩)).2
            have hcv : ∀ z : ℕ, z < n → contractVertex
                ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).1
                ((e :: t).get ⟨pickMinDegIdx (e :: t), hlt⟩).2 z < n - 1 := by
              intro z hz
              dsimp only [contractVertex]
              split_ifs <;> omega
            exact ⟨hcv e₀.1 h0.1, hcv e₀.2 h0.2⟩
          rw [hgetD, polyEval_trim, polyEval_add, polyEval_mulNegQ,
            ih n _ hwf' hlen1 q, ih (n - 1) _ hwfC hlen2 q]
          exact (rcList_delete_contract n (e :: t) hwf ⟨pickMinDegIdx (e :: t), hlt⟩ hne q).symm

/-! ### Petersen graph minus an edge -/

lemma petersenOpenEdges_wf : ∀ e ∈ petersenOpenEdges, e.1 < 10 ∧ e.2 < 10 := by decide

lemma petersenCloseEdges_wf : ∀ e ∈ petersenCloseEdges, e.1 < 9 ∧ e.2 < 9 := by decide

abbrev petersenMinusE : TwoTerm where
  V := Fin 10
  E := Fin petersenOpenEdges.length
  a := fun i => ⟨(petersenOpenEdges.get i).1, (petersenOpenEdges_wf _ (List.get_mem _ i)).1⟩
  b := fun i => ⟨(petersenOpenEdges.get i).2, (petersenOpenEdges_wf _ (List.get_mem _ i)).2⟩
  s := ⟨0, by decide⟩
  t := ⟨1, by decide⟩
  hst := by decide

lemma petersenMinusE_loopless : petersenMinusE.Loopless := by
  intro i; fin_cases i <;> decide

lemma petersenMinusE_noDirectEdge : petersenMinusE.NoDirectEdge := by
  intro i; fin_cases i <;> decide

lemma petersenMinusE_open_close (q : ℝ) :
    rc petersenMinusE.a petersenMinusE.b q (-q) =
      q ^ 10 * (q ^ 5 - 12 * q ^ 4 + 58 * q ^ 3 - 138 * q ^ 2 + 157 * q - 66) ∧
    rc petersenMinusE.closeA petersenMinusE.closeB q (-q) =
      q ^ 9 * (q ^ 6 - 14 * q ^ 5 + 83 * q ^ 4 - 267 * q ^ 3 + 486 * q ^ 2 - 463 * q + 174) := by
  constructor
  · have h := evalRCFlow_eq 15 10 petersenOpenEdges petersenOpenEdges_wf (by decide) q
    rw [evalRCFlow_petersen_open] at h
    unfold rcList at h
    rw [← h]
    simp only [polyEval]
    norm_num
    ring
  · have h := evalRCFlow_eq 15 9 petersenCloseEdges petersenCloseEdges_wf (by decide) q
    rw [evalRCFlow_petersen_close] at h
    have hcongr : rc petersenMinusE.closeA petersenMinusE.closeB q (-q) =
        rcList 9 petersenCloseEdges petersenCloseEdges_wf q (-q) := by
      let eV : petersenMinusE.closeV ≃ Fin 9 :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨if 1 < x.1 then x.1 - 1 else x.1, by
              have hxv : x.1 ≠ 1 := fun h => hx (Fin.ext h)
              split_ifs <;> omega⟩
          invFun := fun y =>
            ⟨⟨if y.1 < 1 then y.1 else y.1 + 1, by split_ifs <;> omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; apply Fin.ext
            have hxv : x.1 ≠ 1 := fun h => hx (Fin.ext h)
            dsimp; split_ifs <;> omega
          right_inv := fun y => by
            apply Fin.ext; dsimp; split_ifs <;> omega }
      let eE : Fin petersenOpenEdges.length ≃ Fin petersenCloseEdges.length :=
        finCongr (by decide)
      refine rc_congr petersenMinusE.closeA petersenMinusE.closeB _ _ eV eE ?_ ?_ q (-q)
      · intro i; fin_cases i <;> decide
      · intro i; fin_cases i <;> decide
    rw [hcongr, ← h]
    simp only [polyEval]
    norm_num
    ring

lemma petersenMinusE_zSame_zDiff {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    petersenMinusE.zSame q (-q) = q ^ 9 * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10) ∧
    petersenMinusE.zDiff q (-q) = q ^ 8 * (q - 2) * (q - 3) * (2 * q ^ 2 - 13 * q + 29) := by
  have hoc := petersenMinusE_open_close q
  rw [TwoTerm.rc_open, TwoTerm.rc_close] at hoc
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hdiff : q * (q - 1) * petersenMinusE.zDiff q (-q) =
      q * (q - 1) * (q ^ 8 * (q - 2) * (q - 3) * (2 * q ^ 2 - 13 * q + 29)) := by
    linear_combination hoc.1 - hoc.2
  have hzd : petersenMinusE.zDiff q (-q) = q ^ 8 * (q - 2) * (q - 3) * (2 * q ^ 2 - 13 * q + 29) :=
    mul_left_cancel₀ (mul_ne_zero hq0 hq1_ne) hdiff
  have hsame : q * petersenMinusE.zSame q (-q) =
      q * (q ^ 9 * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10)) := by
    rw [hzd] at hoc
    linear_combination hoc.2
  exact ⟨mul_left_cancel₀ hq0 hsame, hzd⟩

lemma petersenMinusE_vEff_bounds {q : ℝ} (h2 : 2 < q) (h4 : q < 4) (h3 : q ≠ 3) :
    petersenMinusE.zDiff q (-q) ≠ 0 ∧
    -2 < petersenMinusE.vEff q (-q) ∧ petersenMinusE.vEff q (-q) < 0 ∧
    (q ^ 4 - 9 * q ^ 3 + 32 * q ^ 2 - 53 * q + 29 ≠ 0 → petersenMinusE.vEff q (-q) ≠ -1) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ≠ 1 := by linarith
  have hsd := petersenMinusE_zSame_zDiff hq0 hq1
  have hquad1 : 0 < q ^ 2 - 5 * q + 10 := by nlinarith
  have hquad2 : 0 < 2 * q ^ 2 - 13 * q + 29 := by nlinarith
  have hzd : petersenMinusE.zDiff q (-q) ≠ 0 := by
    rw [hsd.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hq0) (by linarith))
      (sub_ne_zero.mpr h3)) (ne_of_gt hquad2)
  have hveff : petersenMinusE.vEff q (-q) =
      q * (q - 4) * (q ^ 2 - 5 * q + 10) / (2 * q ^ 2 - 13 * q + 29) := by
    unfold TwoTerm.vEff
    rw [hsd.1, hsd.2]
    have hq2 : q - 2 ≠ 0 := by linarith
    have hq3 : q - 3 ≠ 0 := sub_ne_zero.mpr h3
    have hq2p : 2 * q ^ 2 - 13 * q + 29 ≠ 0 := ne_of_gt hquad2
    field_simp [hq0, hq2, hq3, hq2p]
  refine ⟨hzd, ?_, ?_, ?_⟩
  · rw [hveff, lt_div_iff₀ hquad2]
    have h1 : q * (q - 4) * (q ^ 2 - 5 * q + 10) + 2 * (2 * q ^ 2 - 13 * q + 29) =
        ((q - 3) ^ 2 + 3 / 2 * (q - 3)) ^ 2 + 19 / 4 * ((q - 3) + 6 / 19) ^ 2 + 67 / 19 := by ring
    nlinarith [sq_nonneg ((q - 3) ^ 2 + 3 / 2 * (q - 3)), sq_nonneg ((q - 3) + 6 / 19)]
  · rw [hveff, div_lt_iff₀ hquad2, zero_mul]
    have hpos : 0 < q * (q ^ 2 - 5 * q + 10) := mul_pos (by linarith) hquad1
    have hneg : q - 4 < 0 := by linarith
    nlinarith
  · intro hne heq
    rw [hveff, div_eq_iff (ne_of_gt hquad2)] at heq
    apply hne
    linear_combination heq

/-! ## Section 4: Escape Lemma, All 15 Open Regions, and Main Theorem -/

/-! ### 4A: Effective weights of parPow, serPow, par2, ser2 -/

lemma parSingle_zDiff (k : ℕ) (q v : ℝ) :
    (TwoTerm.parPow TwoTerm.singleEdge k).zDiff q v = 1 := by
  rw [TwoTerm.parPow_zDiff, TwoTerm.singleEdge_zDiff, one_pow]

lemma parSingle_vEff (k : ℕ) (q v : ℝ) :
    1 + (TwoTerm.parPow TwoTerm.singleEdge k).vEff q v = (1 + v) ^ (k + 1) := by
  unfold TwoTerm.vEff
  rw [parSingle_zDiff, div_one]
  have h := TwoTerm.parPow_zSame_add_zDiff TwoTerm.singleEdge k q v
  rw [parSingle_zDiff, TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff] at h
  linarith [show (v + 1) ^ (k + 1) = (1 + v) ^ (k + 1) by ring]

lemma serSingle_zSame (s : ℕ) (q v : ℝ) :
    (TwoTerm.serPow TwoTerm.singleEdge s).zSame q v = v ^ (s + 1) := by
  rw [TwoTerm.serPow_zSame, TwoTerm.singleEdge_zSame]

lemma serSingle_yEff (s : ℕ) {q v : ℝ} (hv : v ≠ 0) :
    (TwoTerm.serPow TwoTerm.singleEdge s).yEff q v = (1 + q / v) ^ (s + 1) := by
  unfold TwoTerm.yEff
  rw [TwoTerm.serPow_zSame_add_q_zDiff, TwoTerm.serPow_zSame, TwoTerm.singleEdge_zSame,
    TwoTerm.singleEdge_zDiff, mul_one]
  have h : v + q = v * (1 + q / v) := by field_simp [hv]
  rw [h, mul_pow]
  field_simp [pow_ne_zero (s + 1) hv]

lemma serSingle_zDiff_and_vEff (s : ℕ) {q v : ℝ} (hq : q ≠ 0) (hv : v ≠ 0)
    (hden : (1 + q / v) ^ (s + 1) ≠ 1) :
    (TwoTerm.serPow TwoTerm.singleEdge s).zDiff q v ≠ 0 ∧
    (TwoTerm.serPow TwoTerm.singleEdge s).vEff q v = q / ((1 + q / v) ^ (s + 1) - 1) := by
  have h1 := TwoTerm.serPow_zSame_add_q_zDiff TwoTerm.singleEdge s q v
  rw [TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff, mul_one, serSingle_zSame] at h1
  have h2 : v + q = v * (1 + q / v) := by field_simp [hv]
  rw [h2, mul_pow] at h1
  have hzd_eq : (TwoTerm.serPow TwoTerm.singleEdge s).zDiff q v =
      v ^ (s + 1) * ((1 + q / v) ^ (s + 1) - 1) / q := by
    rw [eq_div_iff hq]; linarith
  have hzd : (TwoTerm.serPow TwoTerm.singleEdge s).zDiff q v ≠ 0 := by
    rw [hzd_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hv) (sub_ne_zero.mpr hden)) hq
  refine ⟨hzd, ?_⟩
  unfold TwoTerm.vEff
  rw [serSingle_zSame, hzd_eq]
  have hpow : v ^ (s + 1) ≠ 0 := pow_ne_zero _ hv
  have hsub : (1 + q / v) ^ (s + 1) - 1 ≠ 0 := sub_ne_zero.mpr hden
  field_simp [hq, hpow, hsub]

lemma par2_vEff (G : TwoTerm) {q v : ℝ} (hzd : G.zDiff q v ≠ 0) :
    (TwoTerm.parallel G G).zDiff q v ≠ 0 ∧
    (TwoTerm.parallel G G).vEff q v = G.vEff q v * (G.vEff q v + 2) := by
  have hzd2 : (TwoTerm.parallel G G).zDiff q v ≠ 0 := by
    rw [TwoTerm.parallel_zDiff]; exact mul_ne_zero hzd hzd
  refine ⟨hzd2, ?_⟩
  unfold TwoTerm.vEff
  rw [TwoTerm.parallel_zSame, TwoTerm.parallel_zDiff]
  field_simp [hzd]; ring

lemma ser2_vEff (G : TwoTerm) {q v : ℝ} (hq : q ≠ 0) (hzd : G.zDiff q v ≠ 0)
    (hden : 2 * G.vEff q v + q ≠ 0) :
    (TwoTerm.series G G).zDiff q v ≠ 0 ∧
    (TwoTerm.series G G).vEff q v = (G.vEff q v) ^ 2 / (2 * G.vEff q v + q) := by
  have h1 := TwoTerm.series_zSame_add_q_zDiff G G q v
  rw [TwoTerm.series_zSame] at h1
  have hzd2_eq : (TwoTerm.series G G).zDiff q v =
      (G.zDiff q v) ^ 2 * (2 * G.vEff q v + q) := by
    unfold TwoTerm.vEff
    have hq_eq : q * (TwoTerm.series G G).zDiff q v =
        q * (G.zDiff q v * (2 * G.zSame q v + q * G.zDiff q v)) := by linarith
    have hcancel := mul_left_cancel₀ hq hq_eq
    rw [hcancel]; field_simp [hzd]
  have hzd2 : (TwoTerm.series G G).zDiff q v ≠ 0 := by
    rw [hzd2_eq]; exact mul_ne_zero (pow_ne_zero 2 hzd) hden
  refine ⟨hzd2, ?_⟩
  have h1' : (TwoTerm.series G G).vEff q v = (G.zSame q v) ^ 2 / ((G.zDiff q v) ^ 2 * (2 * G.vEff q v + q)) := by
    change (TwoTerm.series G G).zSame q v / (TwoTerm.series G G).zDiff q v = _
    rw [TwoTerm.series_zSame, hzd2_eq]
    ring
  rw [h1']
  unfold TwoTerm.vEff
  field_simp [hzd]

/-! ### 4B: Iterated p2 ∘ s2 Escape Lemma for Regions VIII, VIII*, IX, IX* -/

def p2 (u : ℝ) : ℝ := u * (u + 2)
def s2 (q u : ℝ) : ℝ := u ^ 2 / (2 * u + q)

def iterG (G : TwoTerm) : ℕ → TwoTerm
  | 0 => G
  | n + 1 => TwoTerm.parallel (TwoTerm.series (iterG G n) (iterG G n))
                              (TwoTerm.series (iterG G n) (iterG G n))

lemma iterG_loopless {G : TwoTerm} (h : G.Loopless) (n : ℕ) : (iterG G n).Loopless := by
  induction n with
  | zero => exact h
  | succ n ih => exact TwoTerm.parallel_loopless (TwoTerm.series_loopless ih ih)
                   (TwoTerm.series_loopless ih ih)

def badSet (q : ℝ) : ℕ → Set ℝ
  | 0 => {-q / 2, 0}
  | n + 1 => {-q / 2, 0} ∪ {u | s2 q u = -2} ∪ {u | s2 q u = 0} ∪
      {u | 2 * u + q ≠ 0 ∧ p2 (s2 q u) ∈ badSet q n}

lemma finite_preimage_p2 (c : ℝ) : {u : ℝ | p2 u = c}.Finite := by
  let P : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - Polynomial.C c
  have hPne : P ≠ 0 := by
    intro h0
    have h2 : P.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [P] at h2
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro u hu
  have hu' : u * (u + 2) = c := hu
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
    P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  linarith

lemma finite_preimage_s2 (q c : ℝ) : {u : ℝ | 2 * u + q ≠ 0 ∧ s2 q u = c}.Finite := by
  let P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X - Polynomial.C (c * q)
  have hPne : P ≠ 0 := by
    intro h0
    have h2 : P.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [P] at h2
  refine (P.roots.toFinset.finite_toSet).subset ?_
  intro u ⟨hden, hu⟩
  have hu' : u ^ 2 = c * (2 * u + q) := (div_eq_iff hden).mp hu
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def,
    P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  linarith

lemma finite_preimage_p2_s2 (q : ℝ) {S : Set ℝ} (hS : S.Finite) :
    {u : ℝ | 2 * u + q ≠ 0 ∧ p2 (s2 q u) ∈ S}.Finite := by
  have h1 : {w : ℝ | p2 w ∈ S}.Finite := by
    have : {w : ℝ | p2 w ∈ S} = ⋃ c ∈ S, {w : ℝ | p2 w = c} := by ext w; simp
    rw [this]; exact hS.biUnion (fun c _ => finite_preimage_p2 c)
  have : {u : ℝ | 2 * u + q ≠ 0 ∧ p2 (s2 q u) ∈ S} =
      ⋃ w ∈ {w : ℝ | p2 w ∈ S}, {u : ℝ | 2 * u + q ≠ 0 ∧ s2 q u = w} := by
    ext u; simp
  rw [this]; exact h1.biUnion (fun w _ => finite_preimage_s2 q w)

lemma badSet_finite (q : ℝ) (n : ℕ) : (badSet q n).Finite := by
  induction n with
  | zero => unfold badSet; exact Set.toFinite _
  | succ n ih =>
    unfold badSet
    refine (((Set.toFinite _).union ?_).union ?_).union (finite_preimage_p2_s2 q ih)
    · refine ((finite_preimage_s2 q (-2)).union (Set.finite_singleton (-q / 2))).subset ?_
      intro u hu
      by_cases hden : 2 * u + q = 0
      · exact Or.inr (by simp; linarith)
      · exact Or.inl ⟨hden, hu⟩
    · refine ((finite_preimage_s2 q 0).union (Set.finite_singleton (-q / 2))).subset ?_
      intro u hu
      by_cases hden : 2 * u + q = 0
      · exact Or.inr (by simp; linarith)
      · exact Or.inl ⟨hden, hu⟩

lemma p2_s2_sub (q u : ℝ) (hden : 2 * u + q ≠ 0) :
    p2 (s2 q u) - u = u * (u ^ 3 - 2 * q * u - q ^ 2) / (2 * u + q) ^ 2 := by
  unfold p2 s2
  have hden2 : (2 * u + q) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  rw [eq_div_iff hden2]
  have h1 : u ^ 2 / (2 * u + q) * (2 * u + q) = u ^ 2 := div_mul_cancel₀ _ hden
  calc (u ^ 2 / (2 * u + q) * (u ^ 2 / (2 * u + q) + 2) - u) * (2 * u + q) ^ 2
      = (u ^ 2 / (2 * u + q) * (2 * u + q)) ^ 2 +
          2 * (u ^ 2 / (2 * u + q) * (2 * u + q)) * (2 * u + q) -
          u * (2 * u + q) ^ 2 := by ring
    _ = (u ^ 2) ^ 2 + 2 * u ^ 2 * (2 * u + q) - u * (2 * u + q) ^ 2 := by rw [h1]
    _ = u * (u ^ 3 - 2 * q * u - q ^ 2) := by ring

lemma iterG_escape {q v c : ℝ} (hq0 : 0 < q) (_hq2 : q < 2) (hc : 0 < c)
    (G₀ : TwoTerm) (hG0_loop : G₀.Loopless) (hG0_zd : G₀.zDiff q v ≠ 0)
    (hu_lo : -1 < G₀.vEff q v) (hu_hi : G₀.vEff q v < -q / 2)
    (hcubic : ∀ t ∈ Set.Icc (G₀.vEff q v) (-q / 2), t ^ 3 - 2 * q * t - q ^ 2 ≤ -c)
    (N : ℕ) (hN : 8 / (q * c) < (N : ℝ))
    (hgood : G₀.vEff q v ∉ badSet q N) :
    ∃ (F_par F_ser : TwoTerm),
      F_par.Loopless ∧ F_par.NoDirectEdge ∧ F_par.zDiff q v ≠ 0 ∧
      (0 < F_par.vEff q v ∨ F_par.vEff q v < -2) ∧
      F_ser.Loopless ∧ F_ser.zSame q v ≠ 0 ∧ 1 < |F_ser.yEff q v| := by
  -- Prove by induction on k ≤ N that either we escaped before step k, or
  -- iterG G₀ k has vEff ≥ u₀ + k * (q * c / 8) and ∉ badSet q (N - k)
  have hstep : ∀ k : ℕ, k ≤ N →
      (∃ (F_par F_ser : TwoTerm),
        F_par.Loopless ∧ F_par.NoDirectEdge ∧ F_par.zDiff q v ≠ 0 ∧
        (0 < F_par.vEff q v ∨ F_par.vEff q v < -2) ∧
        F_ser.Loopless ∧ F_ser.zSame q v ≠ 0 ∧ 1 < |F_ser.yEff q v|) ∨
      ((iterG G₀ k).zDiff q v ≠ 0 ∧
       G₀.vEff q v + (k : ℝ) * (q * c / 8) ≤ (iterG G₀ k).vEff q v ∧
       (iterG G₀ k).vEff q v < -q / 2 ∧
       (iterG G₀ k).vEff q v ∉ badSet q (N - k)) := by
    intro k hk
    induction k with
    | zero =>
      right
      refine ⟨hG0_zd, by simp [iterG], hu_hi, by simpa [iterG] using hgood⟩
    | succ k ih =>
      rcases ih (by omega) with hex | ⟨hzd_k, hge_k, hlt_k, hnot_k⟩
      · exact Or.inl hex
      · set Gk := iterG G₀ k
        set uk := Gk.vEff q v
        have hNk : N - k = (N - (k + 1)) + 1 := by omega
        rw [hNk] at hnot_k
        have hden : 2 * uk + q ≠ 0 := by linarith
        have hs2_ne_neg2 : s2 q uk ≠ -2 := fun h => hnot_k (Or.inl (Or.inl (Or.inr h)))
        have hs2_ne_0 : s2 q uk ≠ 0 := fun h => hnot_k (Or.inl (Or.inr h))
        have hnext_not_bad : p2 (s2 q uk) ∉ badSet q (N - (k + 1)) :=
          fun h => hnot_k (Or.inr ⟨hden, h⟩)
        have hser := ser2_vEff Gk (ne_of_gt hq0) hzd_k hden
        have hpar := par2_vEff (TwoTerm.series Gk Gk) hser.1
        have hGk1_zd : (iterG G₀ (k + 1)).zDiff q v ≠ 0 := hpar.1
        have hGk1_vEff : (iterG G₀ (k + 1)).vEff q v = p2 (s2 q uk) := by
          change (TwoTerm.parallel (TwoTerm.series Gk Gk) (TwoTerm.series Gk Gk)).vEff q v = _
          rw [hpar.2, hser.2]; rfl
        have hGk_loop : Gk.Loopless := iterG_loopless hG0_loop k
        have hser_loop : (TwoTerm.series Gk Gk).Loopless := TwoTerm.series_loopless hGk_loop hGk_loop
        have hGk1_loop : (iterG G₀ (k + 1)).Loopless := iterG_loopless hG0_loop (k + 1)
        -- Check whether s2 q uk < -2
        by_cases hs_lt : s2 q uk < -2
        · -- Escaped via s2 q uk < -2!
          -- F_par = series Gk Gk (vEff < -2), F_ser = iterG G₀ (k + 1) (vEff = p2 (s2 q uk) > 0 => yEff > 1)
          left
          have hp2_pos : 0 < p2 (s2 q uk) := by unfold p2; nlinarith
          have hzs1 : (iterG G₀ (k + 1)).zSame q v ≠ 0 := by
            intro h0
            have : (iterG G₀ (k + 1)).vEff q v = 0 := by unfold TwoTerm.vEff; rw [h0, zero_div]
            linarith
          have hy1 : 1 < |(iterG G₀ (k + 1)).yEff q v| := by
            have hy_eq : (iterG G₀ (k + 1)).yEff q v = 1 + q / (iterG G₀ (k + 1)).vEff q v := by
              unfold TwoTerm.yEff TwoTerm.vEff; field_simp [hzs1, hGk1_zd]
            rw [hy_eq, hGk1_vEff]
            have hgt1 : 1 < 1 + q / p2 (s2 q uk) := by linarith [div_pos hq0 hp2_pos]
            rw [abs_of_pos (lt_trans zero_lt_one hgt1)]; exact hgt1
          exact ⟨TwoTerm.series Gk Gk, iterG G₀ (k + 1), hser_loop,
            TwoTerm.series_noDirectEdge Gk Gk, hser.1, Or.inr (by rw [hser.2]; exact hs_lt),
            hGk1_loop, hzs1, hy1⟩
        · -- So -2 < s2 q uk < 0, hence -1 < p2 (s2 q uk) < 0
          have hs_gt : -2 < s2 q uk := lt_of_le_of_ne (not_lt.mp hs_lt) hs2_ne_neg2.symm
          have hs_neg : s2 q uk < 0 := by
            unfold s2
            have huk_neg : uk < 0 := by linarith
            exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero (ne_of_lt huk_neg)) (by linarith)
          have hp2_neg : p2 (s2 q uk) < 0 := by unfold p2; nlinarith
          by_cases hgt_half : -q / 2 < p2 (s2 q uk)
          · -- Escaped into (-q/2, 0)!
            -- F_par = series (iterG G₀ (k+1)) (iterG G₀ (k+1)) (vEff = s2 q (p2 (s2 q uk)) > 0)
            -- F_ser = iterG G₀ (k+1) (yEff = 1 + q / vEff < -1)
            left
            have hden1 : 2 * (iterG G₀ (k + 1)).vEff q v + q ≠ 0 := by rw [hGk1_vEff]; linarith
            have hser1 := ser2_vEff (iterG G₀ (k + 1)) (ne_of_gt hq0) hGk1_zd hden1
            have hv_pos : 0 < (TwoTerm.series (iterG G₀ (k + 1)) (iterG G₀ (k + 1))).vEff q v := by
              rw [hser1.2, hGk1_vEff]
              exact div_pos (sq_pos_of_ne_zero (ne_of_lt hp2_neg)) (by linarith)
            have hzs1 : (iterG G₀ (k + 1)).zSame q v ≠ 0 := by
              intro h0
              have : (iterG G₀ (k + 1)).vEff q v = 0 := by unfold TwoTerm.vEff; rw [h0, zero_div]
              linarith
            have hy1 : 1 < |(iterG G₀ (k + 1)).yEff q v| := by
              have hy_eq : (iterG G₀ (k + 1)).yEff q v = 1 + q / (iterG G₀ (k + 1)).vEff q v := by
                unfold TwoTerm.yEff TwoTerm.vEff; field_simp [hzs1, hGk1_zd]
              rw [hy_eq, hGk1_vEff]
              have hlt_neg1 : 1 + q / p2 (s2 q uk) < -1 := by
                have hdiv : q / p2 (s2 q uk) < -2 := by
                  rw [div_lt_iff_of_neg hp2_neg]; linarith
                linarith
              rw [abs_of_neg (by linarith)]; linarith
            exact ⟨TwoTerm.series (iterG G₀ (k + 1)) (iterG G₀ (k + 1)), iterG G₀ (k + 1),
              TwoTerm.series_loopless hGk1_loop hGk1_loop,
              TwoTerm.series_noDirectEdge _ _, hser1.1, Or.inl hv_pos,
              hGk1_loop, hzs1, hy1⟩
          · -- Still in [u₀, -q/2): check progress bound!
            right
            have hp2_ne_half : p2 (s2 q uk) ≠ -q / 2 := by
              intro hEq; apply hnext_not_bad
              cases hn : N - (k + 1) with
              | zero => exact Or.inl hEq
              | succ m => exact Or.inl (Or.inl (Or.inl (Or.inl hEq)))
            have hp2_lt_half : p2 (s2 q uk) < -q / 2 := lt_of_le_of_ne (not_lt.mp hgt_half) hp2_ne_half
            have huk_mem : uk ∈ Set.Icc (G₀.vEff q v) (-q / 2) := by
              refine ⟨?_, le_of_lt hlt_k⟩
              have hnonneg : 0 ≤ (k : ℝ) * (q * c / 8) := by positivity
              linarith
            have hcub := hcubic uk huk_mem
            have hprog : q * c / 8 ≤ p2 (s2 q uk) - uk := by
              rw [p2_s2_sub q uk hden]
              have hden_pos : 0 < (2 * uk + q) ^ 2 := sq_pos_of_ne_zero hden
              have hden_le : (2 * uk + q) ^ 2 ≤ 4 := by
                have huk_gt : -1 < uk := by
                  have hnonneg : 0 ≤ (k : ℝ) * (q * c / 8) := by positivity
                  linarith
                nlinarith
              have hnum_ge : q * c / 2 ≤ uk * (uk ^ 3 - 2 * q * uk - q ^ 2) := by nlinarith
              rw [le_div_iff₀ hden_pos]
              have hqc : 0 < q * c := mul_pos hq0 hc
              nlinarith
            refine ⟨hGk1_zd, ?_, by rw [hGk1_vEff]; exact hp2_lt_half, by rw [hGk1_vEff]; exact hnext_not_bad⟩
            rw [hGk1_vEff]; push_cast; linarith
  rcases hstep N (le_refl N) with hex | ⟨_, hge, hlt, _⟩
  · exact hex
  · exfalso
    have hprod : 1 < (N : ℝ) * (q * c / 8) := by
      have hqc : 0 < q * c := mul_pos hq0 hc
      have := (div_lt_iff₀ hqc).mp hN
      linarith
    linarith

/-! ### 4C: The 15 Open Regions -/

lemma exists_pow_gt_real {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ n : ℕ, M < r ^ n :=
  ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (Filter.eventually_gt_atTop M)).exists

-- Region I: q < 0, v < -2
lemma region_I {q v ε : ℝ} (hε : 0 < ε) (hq : q < 0) (hv : v < -2) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hr : 1 < 1 + q / v := by
    have : 0 < q / v := div_pos_of_neg_of_neg hq (by linarith)
    linarith
  obtain ⟨s, hs⟩ := exists_pow_gt_real hr (1 - q)
  let s' := s + 1
  have hpow : 1 - q < (1 + q / v) ^ (s' + 1) := by
    have hge : (1 + q / v) ^ s ≤ (1 + q / v) ^ (s' + 1) :=
      pow_le_pow_right₀ (le_of_lt hr) (by omega)
    linarith
  have hden : (1 + q / v) ^ (s' + 1) ≠ 1 := by linarith
  have hser := serSingle_zDiff_and_vEff s' (ne_of_lt hq) (by linarith) hden
  have hvF_neg : (TwoTerm.serPow TwoTerm.singleEdge s').vEff q v < 0 := by
    rw [hser.2]; exact div_neg_of_neg_of_pos hq (by linarith)
  have hvF_gt : -1 < (TwoTerm.serPow TwoTerm.singleEdge s').vEff q v := by
    rw [hser.2, lt_div_iff₀ (by linarith : 0 < (1 + q / v) ^ (s' + 1) - 1)]; linarith
  refine TwoTerm.parallel_engine hε (ne_of_lt hq) (by linarith) (by linarith)
    (TwoTerm.serPow TwoTerm.singleEdge s') (TwoTerm.serPow_loopless TwoTerm.singleEdge_loopless s')
    (TwoTerm.serPow_noDirectEdge TwoTerm.singleEdge s) hser.1 ?_ (Or.inl (by linarith))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_pos (by linarith)]; linarith,
    by rw [abs_of_pos (by linarith)]; linarith⟩

-- Region I*: q < 0, 0 < v < -q / 2
lemma region_I_star {q v ε : ℝ} (hε : 0 < ε) (hq : q < 0) (hv0 : 0 < v) (hv1 : v < -q / 2) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have h1v : 1 < 1 + v := by linarith
  obtain ⟨k, hk⟩ := exists_pow_gt_real h1v (1 - q)
  have hvD_gt : -q < (1 + v) ^ (k + 1) - 1 := by
    have hge : (1 + v) ^ k ≤ (1 + v) ^ (k + 1) := pow_le_pow_right₀ (le_of_lt h1v) (by omega)
    linarith
  let F := TwoTerm.parPow TwoTerm.singleEdge k
  have hzd : F.zDiff q v = 1 := parSingle_zDiff k q v
  have hzs : F.zSame q v = (1 + v) ^ (k + 1) - 1 := by
    have h := parSingle_vEff k q v
    unfold TwoTerm.vEff at h; rw [hzd, div_one] at h; linarith
  have hzs_pos : 0 < F.zSame q v := by rw [hzs]; linarith
  have hyF : F.yEff q v = 1 + q / F.zSame q v := by
    unfold TwoTerm.yEff; rw [hzd, mul_one]; field_simp [ne_of_gt hzs_pos]
  have hyF_pos : 0 < F.yEff q v := by
    rw [hyF]
    have : -1 < q / F.zSame q v := by rw [lt_div_iff₀ hzs_pos]; rw [hzs]; linarith
    linarith
  have hyF_lt : F.yEff q v < 1 := by
    rw [hyF]; linarith [div_neg_of_neg_of_pos hq hzs_pos]
  have hye_lt : 1 + q / v < -1 := by
    have : q / v < -2 := by rw [div_lt_iff₀ hv0]; linarith
    linarith
  refine TwoTerm.series_engine hε (ne_of_lt hq) (by linarith) (ne_of_gt hv0) F
    (TwoTerm.parPow_loopless TwoTerm.singleEdge_loopless k) (ne_of_gt hzs_pos) ?_
    (Or.inl (by linarith))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_pos hyF_pos]; exact hyF_pos,
    by rw [abs_of_pos hyF_pos]; exact hyF_lt⟩

-- Regions II & III: 0 < q < 2, q ≠ 1, v < -2
lemma region_II_III {q v ε : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hq2 : q < 2) (hq1 : q ≠ 1)
    (hv : v < -2) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hr_pos : 0 < 1 + q / v := by
    have : -1 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  have hr_lt : 1 + q / v < 1 := by
    linarith [div_neg_of_pos_of_neg hq0 (by linarith : v < 0)]
  -- Since (1 + q/v)^s → 0+, v_{P_s} = q / ((1+q/v)^s - 1) → -q ∈ (-2, 0) \ {-1}
  have hgap : 0 < min (2 - q) |q - 1| / 2 := by
    have h1 : 0 < 2 - q := by linarith
    have h2 : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
    positivity
  have hlim : Filter.Tendsto (fun s : ℕ => q / ((1 + q / v) ^ (s + 2) - 1)) Filter.atTop (nhds (-q)) := by
    have hpow : Filter.Tendsto (fun s : ℕ => (1 + q / v) ^ (s + 2)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt).comp (Filter.tendsto_add_atTop_nat 2)
    have hden : Filter.Tendsto (fun s : ℕ => (1 + q / v) ^ (s + 2) - 1) Filter.atTop (nhds (-1)) := by
      simpa using hpow.sub tendsto_const_nhds
    have hdiv := (tendsto_const_nhds (x := q)).div hden (by norm_num : (-1 : ℝ) ≠ 0)
    rw [div_neg, div_one] at hdiv
    exact hdiv
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨s, hs⟩ := hlim (min (2 - q) |q - 1| / 2) hgap
  have hdist := hs s (le_refl s)
  rw [Real.dist_eq] at hdist
  have hpow_lt1 : (1 + q / v) ^ (s + 2) < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt (by omega)
  have hser := serSingle_zDiff_and_vEff (s + 1) (ne_of_gt hq0) (by linarith) (ne_of_lt hpow_lt1)
  have hvF : (TwoTerm.serPow TwoTerm.singleEdge (s + 1)).vEff q v = q / ((1 + q / v) ^ (s + 2) - 1) := hser.2
  have hvF_neg : (TwoTerm.serPow TwoTerm.singleEdge (s + 1)).vEff q v < 0 := by
    rw [hvF]; exact div_neg_of_pos_of_neg hq0 (by linarith)
  have hvF_gt : -2 < (TwoTerm.serPow TwoTerm.singleEdge (s + 1)).vEff q v := by
    rw [hvF]
    have hm : min (2 - q) |q - 1| / 2 ≤ (2 - q) / 2 := by
      have := min_le_left (2 - q) |q - 1|; linarith
    have hab := (abs_lt.mp hdist).1
    linarith
  have hvF_ne : (TwoTerm.serPow TwoTerm.singleEdge (s + 1)).vEff q v ≠ -1 := by
    rw [hvF]
    intro heq
    rw [heq] at hdist
    have hm : min (2 - q) |q - 1| / 2 ≤ |q - 1| / 2 := by
      have := min_le_right (2 - q) |q - 1|; linarith
    have h1 : |-1 - (-q)| = |q - 1| := by rw [show (-1 : ℝ) - -q = q - 1 by ring]
    rw [h1] at hdist
    have hpos : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
    linarith
  refine TwoTerm.parallel_engine hε (ne_of_gt hq0) hq1 (by linarith)
    (TwoTerm.serPow TwoTerm.singleEdge (s + 1))
    (TwoTerm.serPow_loopless TwoTerm.singleEdge_loopless (s + 1))
    (TwoTerm.serPow_noDirectEdge TwoTerm.singleEdge s) hser.1 ?_ (Or.inr (Or.inl (by linarith)))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    abs_pos.mpr (by intro h; exact hvF_ne (by linarith)),
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

-- Regions II* & III*: 0 < q < 2, q ≠ 1, -q / 2 < v < 0
lemma region_II_III_star {q v ε : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hq2 : q < 2) (hq1 : q ≠ 1)
    (hv1 : -q / 2 < v) (hv0 : v < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have h1v_pos : 0 < 1 + v := by linarith
  have h1v_lt : 1 + v < 1 := by linarith
  have hgap : 0 < min (2 - q) |q - 1| / 2 := by
    have h1 : 0 < 2 - q := by linarith
    have h2 : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
    positivity
  have hlim : Filter.Tendsto (fun k : ℕ => 1 + q / ((1 + v) ^ (k + 1) - 1)) Filter.atTop (nhds (1 - q)) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h1v_pos) h1v_lt).comp (Filter.tendsto_add_atTop_nat 1)
    have hden : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1) - 1) Filter.atTop (nhds (-1)) := by
      simpa using hpow.sub tendsto_const_nhds
    have hdiv : Filter.Tendsto (fun k : ℕ => q / ((1 + v) ^ (k + 1) - 1)) Filter.atTop (nhds (-q)) := by
      have h := (tendsto_const_nhds (x := q)).div hden (by norm_num : (-1 : ℝ) ≠ 0)
      rw [div_neg, div_one] at h
      exact h
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    simpa [sub_eq_add_neg] using this
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨k, hk⟩ := hlim (min (2 - q) |q - 1| / 2) hgap
  have hdist := hk k (le_refl k)
  rw [Real.dist_eq] at hdist
  let F := TwoTerm.parPow TwoTerm.singleEdge k
  have hzd : F.zDiff q v = 1 := parSingle_zDiff k q v
  have hpow_lt1 : (1 + v) ^ (k + 1) < 1 := pow_lt_one₀ (le_of_lt h1v_pos) h1v_lt (by omega)
  have hzs : F.zSame q v = (1 + v) ^ (k + 1) - 1 := by
    have h := parSingle_vEff k q v; unfold TwoTerm.vEff at h; rw [hzd, div_one] at h; linarith
  have hzs_neg : F.zSame q v < 0 := by rw [hzs]; linarith
  have hyF : F.yEff q v = 1 + q / ((1 + v) ^ (k + 1) - 1) := by
    unfold TwoTerm.yEff; rw [hzd, mul_one, hzs]; field_simp [ne_of_lt (by linarith : (1 + v) ^ (k + 1) - 1 < 0)]
  have hye_lt : 1 + q / v < -1 := by
    have : q / v < -2 := by rw [div_lt_iff_of_neg hv0]; linarith
    linarith
  have hyF_lt1 : F.yEff q v < 1 := by
    rw [hyF]; linarith [div_neg_of_pos_of_neg hq0 (by linarith : (1 + v) ^ (k + 1) - 1 < 0)]
  have hyF_gt : -1 < F.yEff q v := by
    rw [hyF]
    have hm : min (2 - q) |q - 1| / 2 ≤ (2 - q) / 2 := by
      have := min_le_left (2 - q) |q - 1|; linarith
    have hab := (abs_lt.mp hdist).1
    linarith
  have hyF_ne : F.yEff q v ≠ 0 := by
    rw [hyF]
    intro heq
    rw [heq] at hdist
    have hm : min (2 - q) |q - 1| / 2 ≤ |q - 1| / 2 := by
      have := min_le_right (2 - q) |q - 1|; linarith
    have h1 : |(0 : ℝ) - (1 - q)| = |q - 1| := by rw [show (0 : ℝ) - (1 - q) = q - 1 by ring]
    rw [h1] at hdist
    have hpos : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq1)
    linarith
  refine TwoTerm.series_engine hε (ne_of_gt hq0) hq1 (ne_of_lt hv0) F
    (TwoTerm.parPow_loopless TwoTerm.singleEdge_loopless k) (ne_of_lt hzs_neg) ?_
    (Or.inr (Or.inl (by linarith)))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    abs_pos.mpr hyF_ne, abs_lt.mpr ⟨hyF_gt, hyF_lt1⟩⟩

-- Region IV: 2 < q < 4, q ≠ 3, q^4 - 9q^3 + 32q^2 - 53q + 29 ≠ 0, v < -q
lemma region_IV {q v ε : ℝ} (hε : 0 < ε) (hq2 : 2 < q) (hq4 : q < 4) (hq3 : q ≠ 3)
    (hq_poly : q ^ 4 - 9 * q ^ 3 + 32 * q ^ 2 - 53 * q + 29 ≠ 0) (hv : v < -q) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hq0 : 0 < q := by linarith
  have hpb := petersenMinusE_vEff_bounds hq2 hq4 hq3
  have hvP_ne : petersenMinusE.vEff q (-q) ≠ -1 := hpb.2.2.2 hq_poly
  have hcont_vP : ContinuousAt (fun u => petersenMinusE.vEff q u) (-q) :=
    (petersenMinusE.continuous_zSame_v q).continuousAt.div
      (petersenMinusE.continuous_zDiff_v q).continuousAt hpb.1
  have hr_pos : 0 < 1 + q / v := by
    have : -1 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  have hr_lt : 1 + q / v < 1 := by
    linarith [div_neg_of_pos_of_neg hq0 (by linarith : v < 0)]
  have hlim_u : Filter.Tendsto (fun s : ℕ => q / ((1 + q / v) ^ (s + 2) - 1)) Filter.atTop (nhds (-q)) := by
    have hpow : Filter.Tendsto (fun s : ℕ => (1 + q / v) ^ (s + 2)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt).comp (Filter.tendsto_add_atTop_nat 2)
    have hden : Filter.Tendsto (fun s : ℕ => (1 + q / v) ^ (s + 2) - 1) Filter.atTop (nhds (-1)) := by
      simpa using hpow.sub tendsto_const_nhds
    have hdiv := (tendsto_const_nhds (x := q)).div hden (by norm_num : (-1 : ℝ) ≠ 0)
    rw [div_neg, div_one] at hdiv
    exact hdiv
  have hev_zd : ∀ᶠ s in Filter.atTop,
      petersenMinusE.zDiff q (q / ((1 + q / v) ^ (s + 2) - 1)) ≠ 0 :=
    hlim_u.eventually ((petersenMinusE.continuous_zDiff_v q).continuousAt.eventually_ne hpb.1)
  have hev_vP : ∀ᶠ s in Filter.atTop,
      -2 < petersenMinusE.vEff q (q / ((1 + q / v) ^ (s + 2) - 1)) ∧
      petersenMinusE.vEff q (q / ((1 + q / v) ^ (s + 2) - 1)) < 0 ∧
      petersenMinusE.vEff q (q / ((1 + q / v) ^ (s + 2) - 1)) ≠ -1 := by
    have h1 := (hcont_vP.tendsto.comp hlim_u).eventually (isOpen_Ioo.mem_nhds ⟨hpb.2.1, hpb.2.2.1⟩)
    have h2 := (hcont_vP.tendsto.comp hlim_u).eventually (isOpen_ne.mem_nhds hvP_ne)
    filter_upwards [h1, h2] with s p1 p2
    exact ⟨p1.1, p1.2, p2⟩
  obtain ⟨s, hzd_P, hv1, hv2, hv3⟩ := (hev_zd.and hev_vP).exists
  have hpow_lt1 : (1 + q / v) ^ (s + 2) < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt (by omega)
  have hser := serSingle_zDiff_and_vEff (s + 1) (ne_of_gt hq0) (by linarith) (ne_of_lt hpow_lt1)
  let H := TwoTerm.serPow TwoTerm.singleEdge (s + 1)
  let F := TwoTerm.replaceEdges petersenMinusE H
  have hF_zd : F.zDiff q v ≠ 0 := by
    rw [TwoTerm.replaceEdges_zDiff petersenMinusE_loopless q v hser.1]
    exact mul_ne_zero (pow_ne_zero _ hser.1) (by rw [hser.2]; exact hzd_P)
  have hF_vEff : F.vEff q v = petersenMinusE.vEff q (q / ((1 + q / v) ^ (s + 2) - 1)) := by
    unfold TwoTerm.vEff
    rw [TwoTerm.replaceEdges_zSame petersenMinusE_loopless q v hser.1,
      TwoTerm.replaceEdges_zDiff petersenMinusE_loopless q v hser.1, hser.2]
    have hpow : (H.zDiff q v) ^ Fintype.card (Fin petersenOpenEdges.length) ≠ 0 := pow_ne_zero _ hser.1
    dsimp only [H] at hpow
    rw [mul_div_mul_left _ _ hpow]
  refine TwoTerm.parallel_engine hε (ne_of_gt hq0) (by linarith) (by linarith) F
    (TwoTerm.replaceEdges_loopless petersenMinusE_loopless
      (TwoTerm.serPow_loopless TwoTerm.singleEdge_loopless (s + 1)))
    (TwoTerm.replaceEdges_noDirectEdge petersenMinusE_noDirectEdge) hF_zd ?_
    (Or.inr (Or.inl (by linarith)))
  left
  rw [hF_vEff]
  exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
    abs_pos.mpr (by intro h; exact hv3 (by linarith)),
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

-- Region V: q > 2, -q < v < -2
lemma region_V {q v ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (hv1 : -q < v) (hv2 : v < -2) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  let D2 := TwoTerm.parPow TwoTerm.singleEdge 1
  have hzd2 : D2.zDiff q v = 1 := parSingle_zDiff 1 q v
  have hzs2 : D2.zSame q v = v * (v + 2) := by
    have h := parSingle_vEff 1 q v; unfold TwoTerm.vEff at h; dsimp only [D2] at hzd2 ⊢
    rw [hzd2, div_one] at h; ring_nf at h ⊢; linarith
  have hzs2_pos : 0 < D2.zSame q v := by rw [hzs2]; nlinarith
  have hy2 : 1 < D2.yEff q v := by
    unfold TwoTerm.yEff; rw [hzd2, mul_one, lt_div_iff₀ hzs2_pos]; linarith
  have hye_neg : 1 + q / v < 0 := by
    have : q / v < -1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  obtain ⟨r, hr⟩ := exists_pow_gt_real hy2 ((1 - q) / (1 + q / v))
  let F := TwoTerm.series TwoTerm.singleEdge (TwoTerm.serPow D2 r)
  have hzsF : F.zSame q v = v * (D2.zSame q v) ^ (r + 1) := by
    rw [TwoTerm.series_zSame, TwoTerm.singleEdge_zSame, TwoTerm.serPow_zSame]
  have hzsF_ne : F.zSame q v ≠ 0 := by
    rw [hzsF]; exact mul_ne_zero (by linarith) (pow_ne_zero _ (ne_of_gt hzs2_pos))
  have hyF : F.yEff q v = (1 + q / v) * (D2.yEff q v) ^ (r + 1) := by
    unfold TwoTerm.yEff
    rw [TwoTerm.series_zSame_add_q_zDiff, TwoTerm.serPow_zSame_add_q_zDiff,
      TwoTerm.series_zSame, TwoTerm.serPow_zSame, TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff,
      mul_one]
    have h1 : v + q = v * (1 + q / v) := by field_simp [show v ≠ 0 by linarith]
    have h2 : D2.zSame q v + q * D2.zDiff q v = D2.zSame q v * D2.yEff q v := by
      unfold TwoTerm.yEff; field_simp [ne_of_gt hzs2_pos]
    rw [h1, h2, mul_pow]
    have hpow : (D2.zSame q v) ^ (r + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hzs2_pos)
    field_simp [show v ≠ 0 by linarith, hpow]
  have hyF_lt : F.yEff q v < 1 - q := by
    rw [hyF]
    have hge : (D2.yEff q v) ^ r ≤ (D2.yEff q v) ^ (r + 1) :=
      pow_le_pow_right₀ (le_of_lt hy2) (by omega)
    have hgt : (1 - q) / (1 + q / v) < (D2.yEff q v) ^ (r + 1) := by linarith
    have := (div_lt_iff_of_neg hye_neg).mp hgt
    linarith
  have hzdF_eq : F.zDiff q v = F.zSame q v * (F.yEff q v - 1) / q := by
    unfold TwoTerm.yEff; field_simp [show q ≠ 0 by linarith, hzsF_ne]; ring
  have hzdF : F.zDiff q v ≠ 0 := by
    rw [hzdF_eq]
    exact div_ne_zero (mul_ne_zero hzsF_ne (by linarith)) (by linarith)
  have hvF_eq : F.vEff q v = q / (F.yEff q v - 1) := by
    unfold TwoTerm.vEff; rw [hzdF_eq]; field_simp [show q ≠ 0 by linarith, hzsF_ne, show F.yEff q v - 1 ≠ 0 by linarith]
  have hvF_neg : F.vEff q v < 0 := by
    rw [hvF_eq]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hvF_gt : -1 < F.vEff q v := by
    rw [hvF_eq, lt_div_iff_of_neg (by linarith : F.yEff q v - 1 < 0)]; linarith
  refine TwoTerm.parallel_engine hε (by linarith) (by linarith) (by linarith) F
    (TwoTerm.series_loopless TwoTerm.singleEdge_loopless
      (TwoTerm.serPow_loopless (TwoTerm.parPow_loopless TwoTerm.singleEdge_loopless 1) r))
    (TwoTerm.series_noDirectEdge _ _) hzdF ?_ (Or.inr (Or.inl (by linarith)))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_pos (by linarith)]; linarith,
    by rw [abs_of_pos (by linarith)]; linarith⟩

-- Region V*: q > 2, -q / 2 < v < -1
lemma region_V_star {q v ε : ℝ} (hε : 0 < ε) (_hq : 2 < q) (hv1 : -q / 2 < v) (hv2 : v < -1) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hye_lt : 1 + q / v < -1 := by
    have : q / v < -2 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  have hpow2 : 1 < (1 + q / v) ^ 2 := by nlinarith
  have hser2 := serSingle_zDiff_and_vEff 1 (by linarith) (by linarith) (ne_of_gt hpow2)
  let P2 := TwoTerm.serPow TwoTerm.singleEdge 1
  have hvP2_pos : 0 < P2.vEff q v := by
    rw [hser2.2]; exact div_pos (by linarith) (by linarith)
  have h1vP2 : 1 < 1 + P2.vEff q v := by linarith
  have h1v_neg : 1 + v < 0 := by linarith
  obtain ⟨r, hr⟩ := exists_pow_gt_real h1vP2 ((1 - q) / (1 + v))
  let F := TwoTerm.parallel TwoTerm.singleEdge (TwoTerm.parPow P2 r)
  have hzdF : F.zDiff q v = (P2.zDiff q v) ^ (r + 1) := by
    rw [TwoTerm.parallel_zDiff, TwoTerm.singleEdge_zDiff, one_mul, TwoTerm.parPow_zDiff]
  have hzdF_ne : F.zDiff q v ≠ 0 := by rw [hzdF]; exact pow_ne_zero _ hser2.1
  have h1vF : 1 + F.vEff q v = (1 + v) * (1 + P2.vEff q v) ^ (r + 1) := by
    have h1 := TwoTerm.parallel_zSame_add_zDiff TwoTerm.singleEdge (TwoTerm.parPow P2 r) q v
    rw [TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff, TwoTerm.parPow_zSame_add_zDiff] at h1
    have h2 : P2.zSame q v + P2.zDiff q v = P2.zDiff q v * (1 + P2.vEff q v) := by
      rw [TwoTerm.vEff, mul_add, mul_one, mul_div_cancel₀ _ hser2.1, add_comm]
    rw [h2, mul_pow] at h1
    change 1 + F.zSame q v / F.zDiff q v = (1 + v) * (1 + P2.vEff q v) ^ (r + 1)
    rw [show 1 + F.zSame q v / F.zDiff q v = (F.zSame q v + F.zDiff q v) / F.zDiff q v by
      field_simp [hzdF_ne]; ring, h1, hzdF]
    have hpow : (P2.zDiff q v) ^ (r + 1) ≠ 0 := pow_ne_zero _ hser2.1
    rw [show (v + 1) * ((P2.zDiff q v) ^ (r + 1) * (1 + P2.vEff q v) ^ (r + 1)) =
        (P2.zDiff q v) ^ (r + 1) * ((1 + v) * (1 + P2.vEff q v) ^ (r + 1)) by ring,
      mul_div_cancel_left₀ _ hpow]
  have hvF_lt : F.vEff q v < -q := by
    have hge : (1 + P2.vEff q v) ^ r ≤ (1 + P2.vEff q v) ^ (r + 1) :=
      pow_le_pow_right₀ (le_of_lt h1vP2) (by omega)
    have hgt : (1 - q) / (1 + v) < (1 + P2.vEff q v) ^ (r + 1) := by linarith
    have := (div_lt_iff_of_neg h1v_neg).mp hgt
    linarith
  have hzsF_ne : F.zSame q v ≠ 0 := by
    intro h0; have : F.vEff q v = 0 := by unfold TwoTerm.vEff; rw [h0, zero_div]
    linarith
  have hyF : F.yEff q v = 1 + q / F.vEff q v := by
    unfold TwoTerm.yEff TwoTerm.vEff; field_simp [hzsF_ne, hzdF_ne]
  have hyF_pos : 0 < F.yEff q v := by
    rw [hyF]; have : -1 < q / F.vEff q v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  have hyF_lt : F.yEff q v < 1 := by
    rw [hyF]; linarith [div_neg_of_pos_of_neg (by linarith : 0 < q) (by linarith : F.vEff q v < 0)]
  refine TwoTerm.series_engine hε (by linarith) (by linarith) (by linarith) F
    (TwoTerm.parallel_loopless TwoTerm.singleEdge_loopless
      (TwoTerm.parPow_loopless (TwoTerm.serPow_loopless TwoTerm.singleEdge_loopless 1) r))
    hzsF_ne ?_ (Or.inr (Or.inl (by linarith)))
  left
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_pos hyF_pos]; exact hyF_pos,
    by rw [abs_of_pos hyF_pos]; exact hyF_lt⟩

-- Region VI: 2 < q < 4, -2 < v < -q / 2
lemma region_VI {q v ε : ℝ} (hε : 0 < ε) (hq2 : 2 < q) (_hq4 : q < 4)
    (hv1 : -2 < v) (hv2 : v < -q / 2) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hr_neg : 1 + q / v < 0 := by
    have : q / v < -1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  have hr_gt : -1 < 1 + q / v := by
    have : -2 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  have hsq_lt : (1 + q / v) ^ 2 < 1 := by nlinarith
  have hsq_pos : 0 < (1 + q / v) ^ 2 := sq_pos_of_ne_zero (ne_of_lt hr_neg)
  have hser := serSingle_zDiff_and_vEff 1 (by linarith) (by linarith) (ne_of_lt hsq_lt)
  have hvP2_lt : (TwoTerm.serPow TwoTerm.singleEdge 1).vEff q v < -2 := by
    rw [hser.2, div_lt_iff_of_neg (by linarith : (1 + q / v) ^ 2 - 1 < 0)]
    nlinarith
  refine TwoTerm.parallel_engine hε (by linarith) (by linarith) (by linarith)
    (TwoTerm.serPow TwoTerm.singleEdge 1)
    (TwoTerm.serPow_loopless TwoTerm.singleEdge_loopless 1)
    (TwoTerm.serPow_noDirectEdge TwoTerm.singleEdge 0) hser.1 ?_ (Or.inr (Or.inl (by linarith)))
  right
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_neg (by linarith)]; linarith,
    by rw [abs_of_neg (by linarith)]; linarith⟩

-- Region VII: q > 2, m ≥ 4, m - 2 < q < m - 1, -1 < v < 0
lemma region_VII {q v ε : ℝ} (hε : 0 < ε) (m : ℕ) (hm : 4 ≤ m)
    (hq_lo : ((m - 2 : ℕ) : ℝ) < q) (hq_hi : q < ((m - 1 : ℕ) : ℝ))
    (hv1 : -1 < v) (hv0 : v < 0) :
    ∃ (n m' : ℕ) (a b : Fin m' → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have hq2 : 2 < q := by
    have : (2 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 2)
    linarith
  let K := TwoTerm.completeMinusEdge m (by omega)
  have hKv := TwoTerm.completeMinusEdge_vEff m hm hq_lo hq_hi
  have hcont_vK : ContinuousAt (fun u => 1 + K.vEff q u) (-1) :=
    continuousAt_const.add ((K.continuous_zSame_v q).continuousAt.div
      (K.continuous_zDiff_v q).continuousAt hKv.1)
  have h1v_pos : 0 < 1 + v := by linarith
  have h1v_lt : 1 + v < 1 := by linarith
  have hlim_u : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1) - 1) Filter.atTop (nhds (-1)) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h1v_pos) h1v_lt).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using hpow.sub tendsto_const_nhds
  have hev_zd : ∀ᶠ k in Filter.atTop, K.zDiff q ((1 + v) ^ (k + 1) - 1) ≠ 0 :=
    hlim_u.eventually ((K.continuous_zDiff_v q).continuousAt.eventually_ne hKv.1)
  have hev_lt : ∀ᶠ k in Filter.atTop, 1 + K.vEff q ((1 + v) ^ (k + 1) - 1) < -1 :=
    (hcont_vK.tendsto.comp hlim_u).eventually (isOpen_Iio.mem_nhds hKv.2)
  obtain ⟨k, hzd_K, hlt_K⟩ := (hev_zd.and hev_lt).exists
  let H := TwoTerm.parPow TwoTerm.singleEdge k
  let F := TwoTerm.replaceEdges K H
  have hH_zd : H.zDiff q v = 1 := parSingle_zDiff k q v
  have hH_vEff : H.vEff q v = (1 + v) ^ (k + 1) - 1 := by
    have := parSingle_vEff k q v; linarith
  have hF_zd : F.zDiff q v ≠ 0 := by
    rw [TwoTerm.replaceEdges_zDiff (TwoTerm.completeMinusEdge_loopless m (by omega)) q v (by rw [hH_zd]; exact one_ne_zero),
      hH_zd, one_pow, one_mul, hH_vEff]
    exact hzd_K
  have hF_vEff : F.vEff q v = K.vEff q ((1 + v) ^ (k + 1) - 1) := by
    unfold TwoTerm.vEff
    rw [TwoTerm.replaceEdges_zSame (TwoTerm.completeMinusEdge_loopless m (by omega)) q v (by rw [hH_zd]; exact one_ne_zero),
      TwoTerm.replaceEdges_zDiff (TwoTerm.completeMinusEdge_loopless m (by omega)) q v (by rw [hH_zd]; exact one_ne_zero),
      hH_zd, one_pow, one_mul, one_mul, hH_vEff]
  refine TwoTerm.parallel_engine hε (by linarith) (by linarith) (ne_of_lt hv0) F
    (TwoTerm.replaceEdges_loopless (TwoTerm.completeMinusEdge_loopless m (by omega))
      (TwoTerm.parPow_loopless TwoTerm.singleEdge_loopless k))
    (TwoTerm.replaceEdges_noDirectEdge (TwoTerm.completeMinusEdge_noDirectEdge m (by omega)))
    hF_zd ?_ (Or.inr (Or.inr (by rw [hF_vEff]; linarith)))
  right
  rw [hF_vEff]
  refine ⟨by rw [abs_of_pos (by linarith)]; linarith,
    by rw [abs_of_pos (by linarith)]; linarith,
    by rw [abs_of_neg (by linarith)]; linarith⟩

-- Regions VIII & IX (Parallel Engine using iterG_escape):
-- Given 0 < q < 2, q ≠ 1, -2 < v < -1, and uniform cubic negative bound on [p2 v, -q/2]
lemma region_VIII_IX {q v ε c : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hq2 : q < 2) (hq1 : q ≠ 1)
    (hc : 0 < c) (hv1 : -2 < v) (hv2 : v < -1)
    (hcubic : ∀ t ∈ Set.Icc (p2 v) (-q / 2), t ^ 3 - 2 * q * t - q ^ 2 ≤ -c)
    (N : ℕ) (hN : 8 / (q * c) < (N : ℝ)) (hgood : p2 v ∉ badSet q N) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  let D2 := TwoTerm.parallel TwoTerm.singleEdge TwoTerm.singleEdge
  have hD2_loop : D2.Loopless := TwoTerm.parallel_loopless TwoTerm.singleEdge_loopless TwoTerm.singleEdge_loopless
  have hD2_zd : D2.zDiff q v ≠ 0 := by
    rw [TwoTerm.parallel_zDiff, TwoTerm.singleEdge_zDiff]; norm_num
  have hD2_vEff : D2.vEff q v = p2 v := by
    have h := par2_vEff TwoTerm.singleEdge (q := q) (v := v) (by rw [TwoTerm.singleEdge_zDiff]; exact one_ne_zero)
    rw [h.2]; unfold TwoTerm.vEff p2; rw [TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff, div_one]
  have hp2_lo : -1 < p2 v := by unfold p2; nlinarith
  have hp2_neg : p2 v < 0 := by unfold p2; nlinarith
  by_cases hgt : -q / 2 < p2 v
  · -- Direct P_2(D_2) has vEff > 0!
    have hden : 2 * D2.vEff q v + q ≠ 0 := by rw [hD2_vEff]; linarith
    have hser := ser2_vEff D2 (ne_of_gt hq0) hD2_zd hden
    have hv_pos : 0 < (TwoTerm.series D2 D2).vEff q v := by
      rw [hser.2, hD2_vEff]
      exact div_pos (sq_pos_of_ne_zero (ne_of_lt hp2_neg)) (by linarith)
    refine TwoTerm.parallel_engine hε (ne_of_gt hq0) hq1 (by linarith)
      (TwoTerm.series D2 D2) (TwoTerm.series_loopless hD2_loop hD2_loop)
      (TwoTerm.series_noDirectEdge D2 D2) hser.1 ?_ (Or.inr (Or.inl (by linarith)))
    right
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith⟩
  · have hp2_ne : p2 v ≠ -q / 2 := by
      intro hEq; apply hgood
      cases N with
      | zero => exact Or.inl hEq
      | succ m => exact Or.inl (Or.inl (Or.inl (Or.inl hEq)))
    have hp2_lt : p2 v < -q / 2 := lt_of_le_of_ne (not_lt.mp hgt) hp2_ne
    obtain ⟨F_par, _, hF_loop, hF_nd, hF_zd, hF_v, _, _, _⟩ :=
      iterG_escape hq0 hq2 hc D2 hD2_loop hD2_zd (by rw [hD2_vEff]; exact hp2_lo)
        (by rw [hD2_vEff]; exact hp2_lt) (by rw [hD2_vEff]; exact hcubic) N hN
        (by rw [hD2_vEff]; exact hgood)
    refine TwoTerm.parallel_engine hε (ne_of_gt hq0) hq1 (by linarith)
      F_par hF_loop hF_nd hF_zd ?_ (Or.inr (Or.inl (by linarith)))
    right
    refine ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith, ?_⟩
    rcases hF_v with hpos | hneg
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith

-- Regions VIII* & IX* (Series Engine using iterG_escape):
-- Given 0 < q < 2, q ≠ 1, -q < v < -q/2, -1 < v, and uniform cubic negative bound on [v, -q/2]
lemma region_VIII_IX_star {q v ε c : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hq2 : q < 2) (hq1 : q ≠ 1)
    (hc : 0 < c) (hv_q : -q < v) (hv_lo : -1 < v) (hv_hi : v < -q / 2)
    (hcubic : ∀ t ∈ Set.Icc v (-q / 2), t ^ 3 - 2 * q * t - q ^ 2 ≤ -c)
    (N : ℕ) (hN : 8 / (q * c) < (N : ℝ)) (hgood : v ∉ badSet q N) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  have he_vEff : TwoTerm.singleEdge.vEff q v = v := by
    unfold TwoTerm.vEff; rw [TwoTerm.singleEdge_zSame, TwoTerm.singleEdge_zDiff, div_one]
  obtain ⟨_, F_ser, _, _, _, _, hF_loop, hF_zs, hF_y⟩ :=
    iterG_escape (v := v) hq0 hq2 hc TwoTerm.singleEdge TwoTerm.singleEdge_loopless
      (by rw [TwoTerm.singleEdge_zDiff]; exact one_ne_zero)
      (by rw [he_vEff]; exact hv_lo) (by rw [he_vEff]; exact hv_hi)
      (by rw [he_vEff]; exact hcubic) N hN (by rw [he_vEff]; exact hgood)
  have hye_neg : 1 + q / v < 0 := by
    have : q / v < -1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  have hye_gt : -1 < 1 + q / v := by
    have : -2 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  refine TwoTerm.series_engine hε (ne_of_gt hq0) hq1 (by linarith) F_ser hF_loop hF_zs ?_
    (Or.inr (Or.inl hye_neg))
  right
  exact ⟨by rw [abs_of_neg hye_neg]; linarith, by rw [abs_of_neg hye_neg]; linarith, hF_y⟩

/-! ### 4D: Cubic Inequalities & Global Density Proof (Part 2) -/

lemma cubic_decreasing_on_neg_sqrt {q t₁ t₂ : ℝ} (hq : 0 < q)
    (h1 : -Real.sqrt (2 * q / 3) ≤ t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 0) :
    t₂ ^ 3 - 2 * q * t₂ - q ^ 2 < t₁ ^ 3 - 2 * q * t₁ - q ^ 2 := by
  have hsq : (Real.sqrt (2 * q / 3)) ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith)
  have hfact : (t₂ ^ 3 - 2 * q * t₂ - q ^ 2) - (t₁ ^ 3 - 2 * q * t₁ - q ^ 2) =
      (t₂ - t₁) * (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 - 2 * q) := by ring
  have ht1_sq : t₁ ^ 2 ≤ 2 * q / 3 := by nlinarith [Real.sqrt_nonneg (2 * q / 3)]
  have ht2_sq : t₂ ^ 2 < t₁ ^ 2 := by nlinarith
  have ht12 : t₁ * t₂ < t₁ ^ 2 := by nlinarith
  nlinarith

lemma cubic_neg_of_gt_32_27 {q : ℝ} (hq : 32 / 27 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t < 0 → t ^ 3 - 2 * q * t - q ^ 2 ≤ -c := by
  let r := Real.sqrt (2 * q / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith)
  have hlt : 4 / 3 * q * r < q ^ 2 := by
    have hsq : (4 / 3 * q * r) ^ 2 < (q ^ 2) ^ 2 := by
      have : (4 / 3 * q * r) ^ 2 = 32 / 27 * q ^ 3 := by
        calc (4 / 3 * q * r) ^ 2 = 16 / 9 * q ^ 2 * r ^ 2 := by ring
          _ = 16 / 9 * q ^ 2 * (2 * q / 3) := by rw [hr_sq]
          _ = 32 / 27 * q ^ 3 := by ring
      rw [this]; have hq3 : 0 < q ^ 3 := pow_pos (by linarith) 3; nlinarith
    nlinarith [sq_nonneg (q ^ 2 - 4 / 3 * q * r)]
  refine ⟨q ^ 2 - 4 / 3 * q * r, by linarith, ?_⟩
  intro t ht
  have hident : (-t - r) ^ 2 * (-t + 2 * r) = -t ^ 3 + 3 * r ^ 2 * t + 2 * r ^ 3 := by ring
  have hnonneg : 0 ≤ (-t - r) ^ 2 * (-t + 2 * r) := mul_nonneg (sq_nonneg _) (by linarith)
  have hr3 : 2 * r ^ 3 = 4 / 3 * q * r := by
    calc 2 * r ^ 3 = 2 * r ^ 2 * r := by ring
      _ = 2 * (2 * q / 3) * r := by rw [hr_sq]
      _ = 4 / 3 * q * r := by ring
  rw [hr_sq, hr3] at hident
  linarith

lemma region_32_27_to_2 {q v ε : ℝ} (hε : 0 < ε) (hq1 : 32 / 27 < q) (hq2 : q < 2) (hv : v < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
  -- Perturb v to v₁ ∈ (v - δ, v + δ) avoiding {0, -1, -2, -q/2} and badSet
  obtain ⟨c, hc, hcub⟩ := cubic_neg_of_gt_32_27 hq1
  let N := Nat.ceil (8 / (q * c)) + 2
  have hN : 8 / (q * c) < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil (8 / (q * c))]
  let δ := min (ε / 2) (-v / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hbad_p2 : {u : ℝ | p2 u ∈ badSet q N}.Finite := by
    have : {u : ℝ | p2 u ∈ badSet q N} = ⋃ w ∈ badSet q N, {u : ℝ | p2 u = w} := by ext u; simp
    rw [this]; exact (badSet_finite q N).biUnion (fun w _ => finite_preimage_p2 w)
  have hfin : ({-1, -2, -q / 2} ∪ badSet q N ∪ {u : ℝ | p2 u ∈ badSet q N} : Set ℝ).Finite :=
    ((Set.toFinite _).union (badSet_finite q N)).union hbad_p2
  obtain ⟨v₁, hv₁_mem, hv₁_good⟩ :=
    (Set.Ioo_infinite (show v - δ < v + δ by linarith)).exists_notMem_finite hfin
  have hv₁_dist : |v₁ - v| < ε := by
    rw [abs_lt]; have := min_le_left (ε / 2) (-v / 2); constructor <;> linarith [hv₁_mem.1, hv₁_mem.2]
  have hv₁_neg : v₁ < 0 := by
    have := min_le_right (ε / 2) (-v / 2); linarith [hv₁_mem.2]
  have hv₁_ne1 : v₁ ≠ -1 := fun h => hv₁_good (Or.inl (Or.inl (Or.inl h)))
  have hv₁_ne2 : v₁ ≠ -2 := fun h => hv₁_good (Or.inl (Or.inl (Or.inr (Or.inl h))))
  have hv₁_neh : v₁ ≠ -q / 2 := fun h => hv₁_good (Or.inl (Or.inl (Or.inr (Or.inr h))))
  have hv₁_nb : v₁ ∉ badSet q N := fun h => hv₁_good (Or.inl (Or.inr h))
  have hv₁_np2 : p2 v₁ ∉ badSet q N := fun h => hv₁_good (Or.inr h)
  rcases lt_or_gt_of_ne hv₁_ne2 with hlt2 | hgt2
  · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_II_III hε (by linarith) hq2 (by linarith) hlt2
    exact ⟨n, m, a, b, q', v₁, hq', hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩
  · rcases lt_or_gt_of_ne hv₁_ne1 with hlt1 | hgt1
    · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_VIII_IX hε (by linarith) hq2 (by linarith)
        hc hgt2 hlt1 (fun t ht => hcub t (by linarith [ht.2])) N hN hv₁_np2
      exact ⟨n, m, a, b, q', v₁, hq', hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩
    · rcases lt_or_gt_of_ne hv₁_neh with hlth | hgth
      · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_VIII_IX_star hε (by linarith) hq2 (by linarith)
          hc (by linarith) hgt1 hlth (fun t ht => hcub t (by linarith [ht.2])) N hN hv₁_nb
        exact ⟨n, m, a, b, q', v₁, hq', hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩
      · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_II_III_star hε (by linarith) hq2 (by linarith) hgth hv₁_neg
        exact ⟨n, m, a, b, q', v₁, hq', hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩

lemma region_2_to_4 {q v ε : ℝ} (hε : 0 < ε) (hq2 : 2 < q) (hq4 : q < 4) (hv : v < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
  -- Perturb q to q₁ avoiding {3} and roots of q^4 - 9q^3 + 32q^2 - 53q + 29
  let P4 : Polynomial ℝ := Polynomial.X ^ 4 - Polynomial.C 9 * Polynomial.X ^ 3 +
    Polynomial.C 32 * Polynomial.X ^ 2 - Polynomial.C 53 * Polynomial.X + Polynomial.C 29
  have hP4_ne : P4 ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial ℝ => p.eval 0) h0; simp [P4] at this
  have hfin_q : ({3} ∪ {x : ℝ | P4.eval x = 0} : Set ℝ).Finite := by
    refine (Set.finite_singleton 3).union ((P4.roots.toFinset.finite_toSet).subset ?_)
    intro x hx; have hx' : P4.eval x = 0 := hx; simp [Polynomial.mem_roots hP4_ne, hx']
  let δq := min (ε / 2) (min (q - 2) (4 - q) / 2)
  have hδq : 0 < δq := by
    have : 0 < min (q - 2) (4 - q) := lt_min (by linarith) (by linarith)
    positivity
  obtain ⟨q₁, hq₁_mem, hq₁_good⟩ :=
    (Set.Ioo_infinite (show q - δq < q + δq by linarith)).exists_notMem_finite hfin_q
  have hq₁_2 : 2 < q₁ := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_left (q - 2) (4 - q)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hq₁_mem.1]
  have hq₁_4 : q₁ < 4 := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_right (q - 2) (4 - q)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hq₁_mem.2]
  have hq₁_3 : q₁ ≠ 3 := fun h => hq₁_good (Or.inl h)
  have hq₁_poly : q₁ ^ 4 - 9 * q₁ ^ 3 + 32 * q₁ ^ 2 - 53 * q₁ + 29 ≠ 0 := by
    intro h0; apply hq₁_good; right
    change P4.eval q₁ = 0
    simp only [P4, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hq₁_dist : |q₁ - q| < ε / 2 := by
    rw [abs_lt]; have : δq ≤ ε / 2 := min_le_left _ _; constructor <;> linarith [hq₁_mem.1, hq₁_mem.2]
  -- Perturb v to v₁ avoiding {-1, -2, -q₁, -q₁/2}
  let δv := min (ε / 2) (-v / 2)
  have hδv : 0 < δv := lt_min (half_pos hε) (by linarith)
  obtain ⟨v₁, hv₁_mem, hv₁_good⟩ :=
    (Set.Ioo_infinite (show v - δv < v + δv by linarith)).exists_notMem_finite
      (Set.toFinite ({-1, -2, -q₁, -q₁ / 2} : Set ℝ))
  have hv₁_dist : |v₁ - v| < ε := by
    rw [abs_lt]; have := min_le_left (ε / 2) (-v / 2); constructor <;> linarith [hv₁_mem.1, hv₁_mem.2]
  have hv₁_neg : v₁ < 0 := by have := min_le_right (ε / 2) (-v / 2); linarith [hv₁_mem.2]
  have hv₁_ne1 : v₁ ≠ -1 := fun h => hv₁_good (Or.inl h)
  have hv₁_ne2 : v₁ ≠ -2 := fun h => hv₁_good (Or.inr (Or.inl h))
  have hv₁_neq : v₁ ≠ -q₁ := fun h => hv₁_good (Or.inr (Or.inr (Or.inl h)))
  have hv₁_neh : v₁ ≠ -q₁ / 2 := fun h => hv₁_good (Or.inr (Or.inr (Or.inr h)))
  have hlift : (∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ), |q' - q₁| < ε / 2 ∧ q' ≠ 0 ∧ randomCluster a b q' v₁ = 0) →
      ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ), |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
    rintro ⟨n, m, a, b, q', hq', hq'0, hz⟩
    refine ⟨n, m, a, b, q', v₁, ?_, hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩
    have := abs_add_le (q' - q₁) (q₁ - q)
    rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
    linarith
  apply hlift
  rcases lt_or_gt_of_ne hv₁_neq with hltq | hgtq
  · exact region_IV (half_pos hε) hq₁_2 hq₁_4 hq₁_3 hq₁_poly hltq
  · rcases lt_or_gt_of_ne hv₁_ne2 with hlt2 | hgt2
    · exact region_V (half_pos hε) hq₁_2 hgtq hlt2
    · rcases lt_or_gt_of_ne hv₁_ne1 with hlt1 | hgt1
      · rcases lt_or_gt_of_ne hv₁_neh with hlth | hgth
        · exact region_VI (half_pos hε) hq₁_2 hq₁_4 hgt2 hlth
        · exact region_V_star (half_pos hε) hq₁_2 hgth hlt1
      · rcases lt_or_gt_of_ne hq₁_3 with hlt3 | hgt3
        · exact region_VII (half_pos hε) 4 (le_refl 4) (by norm_num; linarith) (by norm_num; linarith) hgt1 hv₁_neg
        · exact region_VII (half_pos hε) 5 (by omega) (by norm_num; linarith) (by norm_num; linarith) hgt1 hv₁_neg

lemma region_gt_4 {q v ε : ℝ} (hε : 0 < ε) (hq4 : 4 < q) (hv1 : -q < v) (hv0 : v < 0) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
  -- Perturb q to a non-integer q₁ > 4 with -q₁ < v
  let δq := min (ε / 2) (min (q - 4) (v + q) / 2)
  have hδq : 0 < δq := by
    have : 0 < min (q - 4) (v + q) := lt_min (by linarith) (by linarith)
    positivity
  -- Pick q₁ ∈ (q - δq, q + δq) not in ℕ
  let m0 := Nat.floor (q + δq) + 1
  have hfin_q : ((Finset.range (m0 + 1)).image (Nat.cast : ℕ → ℝ) : Set ℝ).Finite :=
    Finset.finite_toSet _
  obtain ⟨q₁, hq₁_mem, hq₁_not_nat⟩ :=
    (Set.Ioo_infinite (show q - δq < q + δq by linarith)).exists_notMem_finite hfin_q
  have hq₁_4 : 4 < q₁ := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_left (q - 4) (v + q)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hq₁_mem.1]
  have hv_q1 : -q₁ < v := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_right (q - 4) (v + q)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hq₁_mem.1]
  have hq₁_dist : |q₁ - q| < ε / 2 := by
    rw [abs_lt]; have : δq ≤ ε / 2 := min_le_left _ _; constructor <;> linarith [hq₁_mem.1, hq₁_mem.2]
  let m := Nat.floor q₁ + 2
  have hm4 : 4 ≤ m := by
    have : 4 ≤ Nat.floor q₁ := Nat.le_floor (by norm_num; linarith)
    omega
  have hm_hi : q₁ < ((m - 1 : ℕ) : ℝ) := by
    have heq : m - 1 = Nat.floor q₁ + 1 := by omega
    rw [heq]; push_cast; exact Nat.lt_floor_add_one q₁
  have hm_lo : ((m - 2 : ℕ) : ℝ) < q₁ := by
    have heq : m - 2 = Nat.floor q₁ := by omega
    rw [heq]
    have hle : (Nat.floor q₁ : ℝ) ≤ q₁ := Nat.floor_le (by linarith)
    refine lt_of_le_of_ne hle ?_
    intro hEq
    apply hq₁_not_nat
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    refine ⟨Nat.floor q₁, ?_, hEq⟩
    have : Nat.floor q₁ ≤ Nat.floor (q + δq) := Nat.floor_mono (le_of_lt hq₁_mem.2)
    omega
  -- Perturb v to v₁ ∈ (-q₁, 0) avoiding {-1, -2}
  let δv := min (ε / 2) (min (-v) (v + q₁) / 2)
  have hδv : 0 < δv := by
    have : 0 < min (-v) (v + q₁) := lt_min (by linarith) (by linarith)
    positivity
  obtain ⟨v₁, hv₁_mem, hv₁_good⟩ :=
    (Set.Ioo_infinite (show v - δv < v + δv by linarith)).exists_notMem_finite
      (Set.toFinite ({-1, -2} : Set ℝ))
  have hv₁_dist : |v₁ - v| < ε := by
    rw [abs_lt]; have : δv ≤ ε / 2 := min_le_left _ _; constructor <;> linarith [hv₁_mem.1, hv₁_mem.2]
  have hv₁_neg : v₁ < 0 := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_left (-v) (v + q₁)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hv₁_mem.2]
  have hv₁_q1 : -q₁ < v₁ := by
    have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_right (-v) (v + q₁)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [hv₁_mem.1]
  have hv₁_ne1 : v₁ ≠ -1 := fun h => hv₁_good (Or.inl h)
  have hv₁_ne2 : v₁ ≠ -2 := fun h => hv₁_good (Or.inr h)
  have hlift : (∃ (n m' : ℕ) (a b : Fin m' → Fin n) (q' : ℝ), |q' - q₁| < ε / 2 ∧ q' ≠ 0 ∧ randomCluster a b q' v₁ = 0) →
      ∃ (n m' : ℕ) (a b : Fin m' → Fin n) (q' v' : ℝ), |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
    rintro ⟨n, m', a, b, q', hq', hq'0, hz⟩
    refine ⟨n, m', a, b, q', v₁, ?_, hv₁_dist, hq'0, ne_of_lt hv₁_neg, hz⟩
    have := abs_add_le (q' - q₁) (q₁ - q)
    rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
    linarith
  apply hlift
  rcases lt_or_gt_of_ne hv₁_ne2 with hlt2 | hgt2
  · exact region_V (half_pos hε) (by linarith) hv₁_q1 hlt2
  · rcases lt_or_gt_of_ne hv₁_ne1 with hlt1 | hgt1
    · exact region_V_star (half_pos hε) (by linarith) (by linarith) hlt1
    · exact region_VII (half_pos hε) m hm4 hm_lo hm_hi hgt1 hv₁_neg

lemma region_0_to_32_27 {q v ε : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hqle : q ≤ 32 / 27)
    (w : ℝ) (hw_lo : -Real.sqrt (2 * q / 3) ≤ w) (hw_neg : w < 0)
    (hw_eq : w ^ 3 - 2 * q * w - q ^ 2 = 0) (hv : v < q / w ∨ (w < v ∧ v < 0)) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
  -- First prove basic bounds on w: -1 < -√(2q/3) ≤ w < -q/2 and -q < w and -2 < q/w < -1
  have hsqrt_lt1 : Real.sqrt (2 * q / 3) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hw_gt_neg1 : -1 < w := by linarith
  have hw_lt_half : w < -q / 2 := by
    by_contra hge; push Not at hge
    have h1 : -Real.sqrt (2 * q / 3) ≤ -q / 2 := by
      rw [show -q / 2 = -(q / 2) by ring, neg_le_neg_iff]
      have hsq : (q / 2) ^ 2 ≤ 2 * q / 3 := by nlinarith
      calc q / 2 = Real.sqrt ((q / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (2 * q / 3) := Real.sqrt_le_sqrt hsq
    have hcub_half : (-q / 2) ^ 3 - 2 * q * (-q / 2) - q ^ 2 = -q ^ 3 / 8 := by ring
    rcases eq_or_lt_of_le hge with rfl | hlt
    · have : -q ^ 3 / 8 = 0 := by linarith
      have hq3 : 0 < q ^ 3 := pow_pos hq0 3
      linarith
    · have hdec := cubic_decreasing_on_neg_sqrt hq0 h1 hlt (le_of_lt hw_neg)
      nlinarith
  have hw_gt_negq : -q < w := by
    by_cases hq_small : q ≤ 2 / 3
    · have h1 : -Real.sqrt (2 * q / 3) ≤ -q := by
        rw [neg_le_neg_iff]
        calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq (le_of_lt hq0)).symm
          _ ≤ Real.sqrt (2 * q / 3) := Real.sqrt_le_sqrt (by nlinarith)
      by_contra hle; push Not at hle
      have hcub_q : (-q) ^ 3 - 2 * q * (-q) - q ^ 2 = q ^ 2 * (1 - q) := by ring
      rcases eq_or_lt_of_le hle with rfl | hlt
      · nlinarith
      · have hdec := cubic_decreasing_on_neg_sqrt hq0 hw_lo hlt (by linarith)
        nlinarith
    · push Not at hq_small
      have : Real.sqrt (2 * q / 3) < q := by
        rw [Real.sqrt_lt' hq0]; nlinarith
      linarith
  have hqw_lt : q / w < -1 := by rw [div_lt_iff_of_neg hw_neg]; linarith
  have hqw_gt : -2 < q / w := by rw [lt_div_iff_of_neg hw_neg]; linarith
  -- If q = 32/27, perturb q slightly upward into (32/27, 2)
  by_cases hq_top : q = 32 / 27
  · have hv_neg : v < 0 := by
      rcases hv with h | ⟨_, h⟩
      · linarith
      · exact h
    let q₁ := 32 / 27 + min (ε / 2) (1 / 2)
    have hq₁_lo : 32 / 27 < q₁ := by dsimp [q₁]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
    have hq₁_hi : q₁ < 2 := by dsimp [q₁]; linarith [min_le_right (ε / 2) (1 / 2)]
    obtain ⟨n, m, a, b, q', v', hq', hv', hq'0, hv'0, hz⟩ := region_32_27_to_2 (half_pos hε) hq₁_lo hq₁_hi hv_neg
    refine ⟨n, m, a, b, q', v', ?_, lt_trans hv' (half_lt_self hε), hq'0, hv'0, hz⟩
    have h1 : |q₁ - q| ≤ ε / 2 := by
      rw [hq_top]; dsimp [q₁]; rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
      exact min_le_left _ _
    have := abs_add_le (q' - q₁) (q₁ - q)
    rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
    linarith
  have hq_lt : q < 32 / 27 := lt_of_le_of_ne hqle hq_top
  -- Split into the 3 cases: v < -2, -2 ≤ v < q/w, or w < v < 0
  rcases hv with hlt_qw | ⟨hgt_w, hv_neg⟩
  · by_cases hv_le2 : v ≤ -2
    · -- Perturb slightly to q₁ ∈ (0, 2) \ {1} and v₁ < -2
      let δq := min (ε / 2) (min q (2 - q) / 2)
      have hδq : 0 < δq := by have : 0 < min q (2 - q) := lt_min hq0 (by linarith); positivity
      obtain ⟨q₁, hq₁_mem, hq₁_ne1⟩ :=
        (Set.Ioo_infinite (show q - δq < q + δq by linarith)).exists_notMem_finite (Set.finite_singleton (1 : ℝ))
      have hq₁_0 : 0 < q₁ := by
        have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_left q (2 - q)) (by norm_num : (0 : ℝ) ≤ 2))
        linarith [hq₁_mem.1]
      have hq₁_2 : q₁ < 2 := by
        have := le_trans (min_le_right (ε / 2) _) (div_le_div_of_nonneg_right (min_le_right q (2 - q)) (by norm_num : (0 : ℝ) ≤ 2))
        linarith [hq₁_mem.2]
      have hq₁_dist : |q₁ - q| < ε / 2 := by
        rw [abs_lt]; have : δq ≤ ε / 2 := min_le_left _ _; constructor <;> linarith [hq₁_mem.1, hq₁_mem.2]
      let v₁ := v - ε / 2
      have hv₁_lt2 : v₁ < -2 := by dsimp [v₁]; linarith
      obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_II_III (half_pos hε) hq₁_0 hq₁_2 hq₁_ne1 hv₁_lt2
      refine ⟨n, m, a, b, q', v₁, ?_, by dsimp [v₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε,
        hq'0, by linarith, hz⟩
      have := abs_add_le (q' - q₁) (q₁ - q)
      rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
      linarith
    · -- -2 < v < q/w < -1: then p2 v > p2 (q/w) = w ≥ -√(2q/3), so (p2 v)^3 - 2q(p2 v) - q^2 < 0!
      push Not at hv_le2
      have hp2_qw : p2 (q / w) = w := by
        unfold p2
        have hw_ne : w ≠ 0 := ne_of_lt hw_neg
        field_simp [hw_ne]; linarith
      have hp2_gt_w : w < p2 v := by
        rw [← hp2_qw]; unfold p2; nlinarith
      have hp2_neg : p2 v < 0 := by unfold p2; nlinarith
      have hcub_p2 : (p2 v) ^ 3 - 2 * q * (p2 v) - q ^ 2 < 0 := by
        have hdec := cubic_decreasing_on_neg_sqrt hq0 hw_lo hp2_gt_w (le_of_lt hp2_neg)
        linarith
      -- Both -√(2q/3) < p2 v and (p2 v)^3 - 2q(p2 v) - q^2 < 0 are STRICT open conditions in (q, v)!
      -- First perturb q to q₁ ∈ (0, 2) \ {1} keeping both strict inequalities
      have hcont_q1 : ContinuousAt (fun x => -Real.sqrt (2 * x / 3)) q :=
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id |>.div_const 3)).neg.continuousAt
      have hcont_q2 : ContinuousAt (fun x => (p2 v) ^ 3 - 2 * x * (p2 v) - x ^ 2) q :=
        ((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).sub (continuous_pow 2)).continuousAt
      have hopen_q : ∀ᶠ x in nhds q,
          |x - q| < ε / 2 ∧ 0 < x ∧ x < 2 ∧ -Real.sqrt (2 * x / 3) < p2 v ∧
          (p2 v) ^ 3 - 2 * x * (p2 v) - x ^ 2 < 0 := by
        have e1 : ∀ᶠ x in nhds q, |x - q| < ε / 2 := Metric.ball_mem_nhds q (half_pos hε)
        have e2 : ∀ᶠ x in nhds q, 0 < x := isOpen_Ioi.mem_nhds hq0
        have e3 : ∀ᶠ x in nhds q, x < 2 := isOpen_Iio.mem_nhds (by linarith : q < 2)
        have e4 : ∀ᶠ x in nhds q, -Real.sqrt (2 * x / 3) < p2 v :=
          hcont_q1.eventually (isOpen_Iio.mem_nhds (lt_of_le_of_lt hw_lo hp2_gt_w))
        have e5 : ∀ᶠ x in nhds q, (p2 v) ^ 3 - 2 * x * (p2 v) - x ^ 2 < 0 :=
          hcont_q2.eventually (isOpen_Iio.mem_nhds hcub_p2)
        filter_upwards [e1, e2, e3, e4, e5] with x p1 p2' p3 p4 p5
        exact ⟨p1, p2', p3, p4, p5⟩
      rw [Metric.eventually_nhds_iff] at hopen_q
      obtain ⟨δq, hδq, hball_q⟩ := hopen_q
      obtain ⟨q₁, hq₁_mem, hq₁_ne1⟩ :=
        (Set.Ioo_infinite (show q - δq / 2 < q + δq / 2 by linarith)).exists_notMem_finite
          (Set.finite_singleton (1 : ℝ))
      have hq₁_ball : dist q₁ q < δq := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq₁_mem.1, hq₁_mem.2]
      obtain ⟨hq₁_dist, hq₁_0, hq₁_2, hq₁_sqrt, hq₁_cub⟩ := hball_q hq₁_ball
      -- Now perturb v to v₁ ∈ (-2, -1) preserving -√(2q₁/3) < p2 v₁ and cubic(p2 v₁) ≤ -c and avoiding badSet
      let c := -((p2 v) ^ 3 - 2 * q₁ * (p2 v) - q₁ ^ 2) / 2
      have hc : 0 < c := by dsimp [c]; linarith
      let N := Nat.ceil (8 / (q₁ * c)) + 2
      have hN : 8 / (q₁ * c) < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil (8 / (q₁ * c))]
      have hcont_p2 : Continuous p2 := continuous_id.mul (continuous_id.add continuous_const)
      have hopen_v : ∀ᶠ u in nhds v,
          |u - v| < ε ∧ -2 < u ∧ u < -1 ∧ -Real.sqrt (2 * q₁ / 3) < p2 u ∧
          (p2 u) ^ 3 - 2 * q₁ * (p2 u) - q₁ ^ 2 < -c := by
        have e1 : ∀ᶠ u in nhds v, |u - v| < ε := Metric.ball_mem_nhds v hε
        have e2 : ∀ᶠ u in nhds v, -2 < u := isOpen_Ioi.mem_nhds hv_le2
        have e3 : ∀ᶠ u in nhds v, u < -1 := isOpen_Iio.mem_nhds (show v < -1 by linarith)
        have e4 : ∀ᶠ u in nhds v, -Real.sqrt (2 * q₁ / 3) < p2 u :=
          hcont_p2.continuousAt.eventually (isOpen_Ioi.mem_nhds hq₁_sqrt)
        have hcont_c3 : Continuous (fun u => (p2 u) ^ 3 - 2 * q₁ * (p2 u) - q₁ ^ 2) :=
          ((hcont_p2.pow 3).sub (continuous_const.mul hcont_p2)).sub continuous_const
        have e5 : ∀ᶠ u in nhds v, (p2 u) ^ 3 - 2 * q₁ * (p2 u) - q₁ ^ 2 < -c :=
          hcont_c3.continuousAt.eventually (isOpen_Iio.mem_nhds (show (p2 v) ^ 3 - 2 * q₁ * (p2 v) - q₁ ^ 2 < -c by dsimp [c]; linarith))
        filter_upwards [e1, e2, e3, e4, e5] with u p1 p2' p3 p4 p5
        exact ⟨p1, p2', p3, p4, p5⟩
      rw [Metric.eventually_nhds_iff] at hopen_v
      obtain ⟨δv, hδv, hball_v⟩ := hopen_v
      have hbad_p2 : {u : ℝ | p2 u ∈ badSet q₁ N}.Finite := by
        have : {u : ℝ | p2 u ∈ badSet q₁ N} = ⋃ z ∈ badSet q₁ N, {u : ℝ | p2 u = z} := by ext u; simp
        rw [this]; exact (badSet_finite q₁ N).biUnion (fun z _ => finite_preimage_p2 z)
      obtain ⟨v₁, hv₁_mem, hv₁_good⟩ :=
        (Set.Ioo_infinite (show v - δv / 2 < v + δv / 2 by linarith)).exists_notMem_finite hbad_p2
      have hv₁_ball : dist v₁ v < δv := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv₁_mem.1, hv₁_mem.2]
      obtain ⟨hv₁_dist, hv₁_2, hv₁_1, hv₁_sqrt, hv₁_cub⟩ := hball_v hv₁_ball
      have hcub_all : ∀ t ∈ Set.Icc (p2 v₁) (-q₁ / 2), t ^ 3 - 2 * q₁ * t - q₁ ^ 2 ≤ -c := by
        intro t ⟨ht1, ht2⟩
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact le_of_lt hv₁_cub
        · have hdec := cubic_decreasing_on_neg_sqrt hq₁_0 (le_of_lt hv₁_sqrt) hlt (by linarith)
          linarith
      obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ :=
        region_VIII_IX (half_pos hε) hq₁_0 hq₁_2 hq₁_ne1 hc hv₁_2 hv₁_1 hcub_all N hN hv₁_good
      refine ⟨n, m, a, b, q', v₁, ?_, hv₁_dist, hq'0, by linarith, hz⟩
      have := abs_add_le (q' - q₁) (q₁ - q)
      rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
      linarith
  · -- w < v < 0: strict open conditions -√(2q/3) < v < 0 and v^3 - 2qv - q^2 < 0!
    have hcub_v : v ^ 3 - 2 * q * v - q ^ 2 < 0 := by
      have hdec := cubic_decreasing_on_neg_sqrt hq0 hw_lo hgt_w (le_of_lt hv_neg)
      linarith
    have hcont_q1 : ContinuousAt (fun x => -Real.sqrt (2 * x / 3)) q :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id |>.div_const 3)).neg.continuousAt
    have hcont_q2 : ContinuousAt (fun x => v ^ 3 - 2 * x * v - x ^ 2) q :=
      ((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).sub (continuous_pow 2)).continuousAt
    have hopen_q : ∀ᶠ x in nhds q,
        |x - q| < ε / 2 ∧ 0 < x ∧ x < 2 ∧ -x < v ∧ -Real.sqrt (2 * x / 3) < v ∧
        v ^ 3 - 2 * x * v - x ^ 2 < 0 := by
      have e1 : ∀ᶠ x in nhds q, |x - q| < ε / 2 := Metric.ball_mem_nhds q (half_pos hε)
      have e2 : ∀ᶠ x in nhds q, 0 < x := isOpen_Ioi.mem_nhds hq0
      have e3 : ∀ᶠ x in nhds q, x < 2 := isOpen_Iio.mem_nhds (by linarith : q < 2)
      have e4 : ∀ᶠ x in nhds q, -x < v :=
        continuous_neg.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_trans hw_gt_negq hgt_w))
      have e5 : ∀ᶠ x in nhds q, -Real.sqrt (2 * x / 3) < v :=
        hcont_q1.eventually (isOpen_Iio.mem_nhds (lt_of_le_of_lt hw_lo hgt_w))
      have e6 : ∀ᶠ x in nhds q, v ^ 3 - 2 * x * v - x ^ 2 < 0 :=
        hcont_q2.eventually (isOpen_Iio.mem_nhds hcub_v)
      filter_upwards [e1, e2, e3, e4, e5, e6] with x p1 p2' p3 p4 p5 p6
      exact ⟨p1, p2', p3, p4, p5, p6⟩
    rw [Metric.eventually_nhds_iff] at hopen_q
    obtain ⟨δq, hδq, hball_q⟩ := hopen_q
    obtain ⟨q₁, hq₁_mem, hq₁_ne1⟩ :=
      (Set.Ioo_infinite (show q - δq / 2 < q + δq / 2 by linarith)).exists_notMem_finite
        (Set.finite_singleton (1 : ℝ))
    have hq₁_ball : dist q₁ q < δq := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq₁_mem.1, hq₁_mem.2]
    obtain ⟨hq₁_dist, hq₁_0, hq₁_2, hq₁_negq, hq₁_sqrt, hq₁_cub⟩ := hball_q hq₁_ball
    let c := -(v ^ 3 - 2 * q₁ * v - q₁ ^ 2) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    let N := Nat.ceil (8 / (q₁ * c)) + 2
    have hN : 8 / (q₁ * c) < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil (8 / (q₁ * c))]
    have hopen_v : ∀ᶠ u in nhds v,
        |u - v| < ε ∧ -q₁ < u ∧ -1 < u ∧ u < 0 ∧ -Real.sqrt (2 * q₁ / 3) < u ∧
        u ^ 3 - 2 * q₁ * u - q₁ ^ 2 < -c := by
      have e1 : ∀ᶠ u in nhds v, |u - v| < ε := Metric.ball_mem_nhds v hε
      have e2 : ∀ᶠ u in nhds v, -q₁ < u := isOpen_Ioi.mem_nhds hq₁_negq
      have e3 : ∀ᶠ u in nhds v, -1 < u := isOpen_Ioi.mem_nhds (lt_trans hw_gt_neg1 hgt_w)
      have e4 : ∀ᶠ u in nhds v, u < 0 := isOpen_Iio.mem_nhds hv_neg
      have e5 : ∀ᶠ u in nhds v, -Real.sqrt (2 * q₁ / 3) < u := isOpen_Ioi.mem_nhds hq₁_sqrt
      have hcont_c3 : Continuous (fun u => u ^ 3 - 2 * q₁ * u - q₁ ^ 2) :=
        ((continuous_pow 3).sub (continuous_const.mul continuous_id)).sub continuous_const
      have e6 : ∀ᶠ u in nhds v, u ^ 3 - 2 * q₁ * u - q₁ ^ 2 < -c :=
        hcont_c3.continuousAt.eventually (isOpen_Iio.mem_nhds (show v ^ 3 - 2 * q₁ * v - q₁ ^ 2 < -c by dsimp [c]; linarith))
      filter_upwards [e1, e2, e3, e4, e5, e6] with u p1 p2' p3 p4 p5 p6
      exact ⟨p1, p2', p3, p4, p5, p6⟩
    rw [Metric.eventually_nhds_iff] at hopen_v
    obtain ⟨δv, hδv, hball_v⟩ := hopen_v
    have hfin_v : ({-q₁ / 2} ∪ badSet q₁ N : Set ℝ).Finite :=
      (Set.finite_singleton _).union (badSet_finite q₁ N)
    obtain ⟨v₁, hv₁_mem, hv₁_good⟩ :=
      (Set.Ioo_infinite (show v - δv / 2 < v + δv / 2 by linarith)).exists_notMem_finite hfin_v
    have hv₁_ball : dist v₁ v < δv := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv₁_mem.1, hv₁_mem.2]
    obtain ⟨hv₁_dist, hv₁_negq, hv₁_neg1, hv₁_0, hv₁_sqrt, hv₁_cub⟩ := hball_v hv₁_ball
    have hv₁_neh : v₁ ≠ -q₁ / 2 := fun h => hv₁_good (Or.inl h)
    have hv₁_nb : v₁ ∉ badSet q₁ N := fun h => hv₁_good (Or.inr h)
    have hlift : (∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ), |q' - q₁| < ε / 2 ∧ q' ≠ 0 ∧ randomCluster a b q' v₁ = 0) →
        ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ), |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
      rintro ⟨n, m, a, b, q', hq', hq'0, hz⟩
      refine ⟨n, m, a, b, q', v₁, ?_, hv₁_dist, hq'0, ne_of_lt hv₁_0, hz⟩
      have := abs_add_le (q' - q₁) (q₁ - q)
      rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
      linarith
    apply hlift
    rcases lt_or_gt_of_ne hv₁_neh with hlth | hgth
    · have hcub_all : ∀ t ∈ Set.Icc v₁ (-q₁ / 2), t ^ 3 - 2 * q₁ * t - q₁ ^ 2 ≤ -c := by
        intro t ⟨ht1, ht2⟩
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact le_of_lt hv₁_cub
        · have hdec := cubic_decreasing_on_neg_sqrt hq₁_0 (le_of_lt hv₁_sqrt) hlt (by linarith)
          linarith
      exact region_VIII_IX_star (half_pos hε) hq₁_0 hq₁_2 hq₁_ne1 hc hv₁_negq hv₁_neg1 hlth hcub_all N hN hv₁_nb
    · exact region_II_III_star (half_pos hε) hq₁_0 hq₁_2 hq₁_ne1 hgth hv₁_0

theorem part2 (q v : ℝ) (hreg : DensityRegion q v) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧
        randomCluster a b q' v' = 0 := by
  rcases hreg with ⟨hq, hv | ⟨hv0, hv1⟩⟩ | ⟨hq0, hqle, w, hw1, hw2, hw3, hv⟩ | ⟨hq1, hq2, hv⟩ | ⟨hq4, hv1, hv0⟩
  · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_I hε hq hv
    exact ⟨n, m, a, b, q', v, hq', by simp [hε], hq'0, by linarith, hz⟩
  · obtain ⟨n, m, a, b, q', hq', hq'0, hz⟩ := region_I_star hε hq hv0 hv1
    exact ⟨n, m, a, b, q', v, hq', by simp [hε], hq'0, ne_of_gt hv0, hz⟩
  · exact region_0_to_32_27 hε hq0 hqle w hw1 hw2 hw3 hv
  · by_cases hq_lt2 : q < 2
    · exact region_32_27_to_2 hε hq1 hq_lt2 hv
    · by_cases hq_gt2 : 2 < q
      · exact region_2_to_4 hε hq_gt2 hq2 hv
      · -- q = 2: perturb q slightly upward into (2, 4)
        have hq_eq : q = 2 := by linarith
        let q₁ := 2 + min (ε / 2) 1
        have hq₁_2 : 2 < q₁ := by dsimp [q₁]; linarith [lt_min (half_pos hε) zero_lt_one]
        have hq₁_4 : q₁ < 4 := by dsimp [q₁]; linarith [min_le_right (ε / 2) 1]
        obtain ⟨n, m, a, b, q', v', hq', hv', hq'0, hv'0, hz⟩ := region_2_to_4 (half_pos hε) hq₁_2 hq₁_4 hv
        refine ⟨n, m, a, b, q', v', ?_, lt_trans hv' (half_lt_self hε), hq'0, hv'0, hz⟩
        have h1 : |q₁ - q| ≤ ε / 2 := by
          rw [hq_eq]; dsimp [q₁]; rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hε) zero_lt_one)]
          exact min_le_left _ _
        have := abs_add_le (q' - q₁) (q₁ - q)
        rw [show q' - q₁ + (q₁ - q) = q' - q by ring] at this
        linarith
  · exact region_gt_4 hε hq4 hv1 hv0

end

end OMA.Proof_mo_222201

theorem OMA.solution : type_of% @OMA.S_mo_222201.main :=
  ⟨OMA.Proof_mo_222201.part1, OMA.Proof_mo_222201.part2⟩
