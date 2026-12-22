import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

/-! Reduce radius-two coloring to private and shared neighbors of stable minimal covers. -/
namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H1_R1

open SimpleGraph

/-- With stable parents in the first layer, bound the part of the second
layer where each vertex has exactly one parent. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    ∀ b : ℕ, ∃ d : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → (∀ u, (G.induce (G.neighborSet u)).Colorable b) →
      ∀ (r : V) (P X : Set V), P ⊆ G.neighborSet r →
      (∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) →
      (∀ x ∈ X, G.dist r x = 2) →
      (∀ x ∈ X, ∃! u, u ∈ P ∧ G.Adj u x) → (G.induce X).Colorable d

/-- Bound the multiply covered part when every parent also has a
private neighbor in the second layer outside the part being colored. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    ∀ b : ℕ, ∃ d : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → (∀ u, (G.induce (G.neighborSet u)).Colorable b) →
      ∀ (r : V) (P X : Set V), P ⊆ G.neighborSet r →
      (∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) →
      (∀ x ∈ X, G.dist r x = 2) →
      (∀ u ∈ P, ∃ y, y ∉ X ∧ G.dist r y = 2 ∧ G.Adj u y ∧
        ∀ v ∈ P, G.Adj v y → v = u) →
      (∀ x ∈ X, ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ G.Adj u x ∧ G.Adj v x) →
      (G.induce X).Colorable d

lemma palette {V I : Type} [Fintype I] (G : SimpleGraph V)
    (S : Set V) (A : I → Set V) (d : ℕ)
    (cover : ∀ x ∈ S, ∃ i, x ∈ A i)
    (colors : ∀ i, (G.induce (A i)).Colorable d) :
    (G.induce S).Colorable (Fintype.card I * d) := by
  classical
  choose k hk using fun x : S => cover x x.property
  let c := fun i => Classical.choice (colors i)
  let e : I × Fin d ≃ Fin (Fintype.card I * d) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨Coloring.mk (fun x => e (k x, c (k x) ⟨x.val, hk x⟩)) ?_⟩
  intro x y adj eq
  obtain ⟨same, he⟩ := Prod.mk.inj (e.injective eq)
  have compat : ∀ i j, i = j → ∀ (hx : x.val ∈ A i) (hy : y.val ∈ A j),
      c i ⟨x.val, hx⟩ ≠ c j ⟨y.val, hy⟩ := by
    rintro i _ rfl hx hy
    exact (c i).valid adj
  exact compat _ _ same (hk x) (hk y) he

lemma thin {V : Type} [Fintype V] (G : SimpleGraph V) (A S : Set V)
    (cover : ∀ x ∈ S, ∃ u ∈ A, G.Adj u x) :
    ∃ P : Set V, P ⊆ A ∧ (∀ x ∈ S, ∃ u ∈ P, G.Adj u x) ∧
      ∀ u ∈ P, ∃ y ∈ S, G.Adj u y ∧ ∀ v ∈ P, G.Adj v y → v = u := by
  classical
  let C := {P : Set V | P ⊆ A ∧ ∀ x ∈ S, ∃ u ∈ P, G.Adj u x}
  obtain ⟨P, ⟨sub, cov⟩, minimal⟩ := C.toFinite.exists_minimal ⟨A, Set.Subset.rfl, cover⟩
  refine ⟨P, sub, cov, ?_⟩
  intro u hu
  by_contra! bad
  have smaller : P \ {u} ∈ C := by
    refine ⟨fun _ h => sub h.1, ?_⟩
    intro x hx
    obtain ⟨v, hv, hvx⟩ := cov x hx
    by_cases eq : v = u
    · subst v
      obtain ⟨w, hw, hwx, ne⟩ := bad x hx hvx
      exact ⟨w, ⟨hw, ne⟩, hwx⟩
    exact ⟨v, ⟨hv, eq⟩, hvx⟩
  exact (minimal smaller Set.sdiff_subset hu).2 rfl

lemma midpoint {V : Type} {G : SimpleGraph V} (conn : G.Connected)
    (r x : V) (hx : G.dist r x = 2) : ∃ u, G.Adj r u ∧ G.Adj u x := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist r x
  rw [hx] at hp
  cases p with
  | nil => simp at hp
  | @cons _ u _ h p =>
    cases p with
    | nil => simp at hp
    | cons g q =>
      cases q with
      | nil => exact ⟨u, h, g⟩
      | cons _ _ => simp at hp

lemma combine {V : Type} (G : SimpleGraph V) (S A B : Set V) {a b : ℕ}
    (cover : ∀ x ∈ S, x ∈ A ∨ x ∈ B)
    (left : (G.induce A).Colorable a) (right : (G.induce B).Colorable b) :
    (G.induce S).Colorable (a + b) := by
  classical
  obtain ⟨f⟩ := left
  obtain ⟨g⟩ := right
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let c : S → Fin a ⊕ Fin b := fun x =>
    if h : x.val ∈ A then .inl (f ⟨x.val, h⟩)
    else .inr (g ⟨x.val, (cover x x.property).resolve_left h⟩)
  refine ⟨Coloring.mk (fun x => e (c x)) ?_⟩
  intro x y adj eq
  have he := e.injective eq
  dsimp only [c] at he
  split at he <;> split at he
  · apply f.valid _ (Sum.inl.inj he)
    exact adj
  · contradiction
  · contradiction
  · apply g.valid _ (Sum.inr.inj he)
    exact adj

theorem main : H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1.H1 := by
  classical
  intro single shared W _ _ T _ tree rad deg b
  obtain ⟨a, ha⟩ := single T tree rad deg b
  obtain ⟨c, hc⟩ := shared T tree rad deg b
  refine ⟨1 + b + Fintype.card (Fin b) * (a + c), ?_⟩
  rintro V _ G conn ⟨r, radius⟩ free loc
  obtain ⟨f⟩ := loc r
  let A := fun i : Fin b => {u : V | ∃ h : u ∈ G.neighborSet r, f ⟨u, h⟩ = i}
  let L := {x : V | G.dist r x = 2}
  let S := fun i => {x : V | x ∈ L ∧ ∃ u ∈ A i, G.Adj u x}
  have layer : (G.induce L).Colorable (Fintype.card (Fin b) * (a + c)) := by
    apply palette G L S
    · intro x hx
      obtain ⟨u, h, hux⟩ := midpoint conn r x hx
      exact ⟨f ⟨u, h⟩, hx, u, ⟨h, rfl⟩, hux⟩
    intro i
    obtain ⟨P, sub, cov, witness⟩ := thin G (A i) (S i) (fun _ h => h.2)
    have parents : P ⊆ G.neighborSet r := fun _ hu => (sub hu).choose
    have stable : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := by
      intro u hu v hv adj
      obtain ⟨h, e⟩ := sub hu
      obtain ⟨k, d⟩ := sub hv
      exact f.valid (show (G.induce (G.neighborSet r)).Adj ⟨u,h⟩ ⟨v,k⟩ from adj) (e.trans d.symm)
    let X := {x : V | x ∈ S i ∧ ∃! u, u ∈ P ∧ G.Adj u x}
    apply combine G (S i) X (S i \ X)
    · intro x hx
      exact or_iff_not_imp_left.mpr fun h => ⟨hx, h⟩
    · exact ha G free loc r P X parents stable (fun _ h => h.1.1) (fun _ h => h.2)
    apply hc G free loc r P _ parents stable (fun _ h => h.1.1)
    · intro u hu
      obtain ⟨y, hy, adj, uniq⟩ := witness u hu
      exact ⟨y, fun h => h.2 ⟨hy, u, ⟨hu, adj⟩, fun v hv => uniq v hv.1 hv.2⟩,
        hy.1, adj, uniq⟩
    intro x hx
    obtain ⟨u, hu, adj⟩ := cov x hx.1
    refine ⟨u, hu, ?_⟩
    by_contra! bad
    apply hx.2
    refine ⟨hx.1, u, ⟨hu, adj⟩, ?_⟩
    intro v hv
    by_contra ne
    exact bad v hv.1 (Ne.symm ne) adj hv.2
  let B := {x : V | x = r ∨ G.Adj r x}
  have ball : (G.induce B).Colorable (1 + b) := by
    apply combine G B {r} (G.neighborSet r) (fun _ h => h) _ (loc r)
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro x y adj
    have h : x.val = r := x.property
    have k : y.val = r := y.property
    exact (G.ne_of_adj adj (h.trans k.symm)).elim
  have all : (G.induce Set.univ).Colorable (1 + b + Fintype.card (Fin b) * (a + c)) := by
    apply combine G Set.univ B L _ ball layer
    intro x _
    have h := radius x
    by_cases zero : G.dist r x = 0
    · exact Or.inl (Or.inl ((G.dist_eq_zero_iff_eq_or_not_reachable.mp zero).resolve_right
        (not_not.mpr (conn r x))).symm)
    by_cases one : G.dist r x = 1
    · exact Or.inl (Or.inr (dist_eq_one_iff_adj.mp one))
    exact Or.inr (show G.dist r x = 2 by omega)
  exact Colorable.of_hom ⟨fun x => ⟨x, Set.mem_univ x⟩, fun h => h⟩ all

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H1_R1
