import OMAReductions.R_opg_seymours_self_minor_conjecture_R4

-- Credit: @a458312
-- Source: Max Pitz, On well-quasi-ordering, self-minors and the number
-- of minor types of countable graphs, Proposition 4.1.
-- https://arxiv.org/abs/2612.37394
-- Adaptation: use 2n+2 fixed leaves and one switchable leaf at vertex n.
-- A comparison between two decorations projects to the core. If that
-- model is not proper, it permutes vertices. It cannot move a vertex
-- to an earlier index, so fixes all indices, forcing subset inclusion.
-- Thus a counterexample would realize the entire powerset order by
-- independent leaf choices on one connected graph.

namespace OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Project any minor model between two decorations of G to the old vertices.
In case the projection is a permutation, it cannot decrease leaf counts.
Vertex (v,0) belongs to the old graph; (v,1),...,(v,a v) are its leaves. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (H : SimpleGraph (V × ℕ)),
  (∀ x y, H.Adj x y ↔
    (x.2=0 ∧ y.2=0 ∧ G.Adj x.1 y.1) ∨
    (x.1=y.1 ∧ ((x.2=0 ∧ y.2≠0) ∨ (y.2=0 ∧ x.2≠0)))) →
  ∀ (a b : V → ℕ), (∀ v, 2 ≤ a v) →
  ∀ M : V × ℕ → Set (V × ℕ),
    (∀ x, x.2 ≤ a x.1 → (H.induce (M x)).Connected ∧
      ∀ y ∈ M x, y.2 ≤ b y.1) →
    (∀ x y, x.2 ≤ a x.1 → y.2 ≤ a y.1 → x ≠ y → Disjoint (M x) (M y)) →
    (∀ x y, x.2 ≤ a x.1 → y.2 ≤ a y.1 → H.Adj x y →
      ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t) →
    ∃ B, IsSelfMinorModel G B ∧
      ∀ f : V ≃ V, (∀ v, B v = {f v}) → ∀ v, a v ≤ b (f v)

/-- A single optional leaf at each vertex of a fixed connected core
cannot encode the full inclusion order of subsets of the naturals by minors.
Here S contains the core and its fixed leaves. The switch u i is a new
leaf at p i. The conclusion asks just for one comparison against inclusion. -/
def H2 : Prop :=
  ∀ (W : Type) [Countable W] (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W),
    (H.induce S).Connected →
    (∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) →
    (∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) →
    ∃ A B : Set ℕ, ¬ A ⊆ B ∧
      ∃ M : W → Set W,
        (∀ x ∈ S ∪ u '' A, (H.induce (M x)).Connected ∧ M x ⊆ S ∪ u '' B) ∧
        (∀ x ∈ S ∪ u '' A, ∀ y ∈ S ∪ u '' A, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ S ∪ u '' A, ∀ y ∈ S ∪ u '' A, H.Adj x y →
          ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)

theorem upward {V : Type} (e : V ≃ ℕ) (f : V ≃ V) (h : ∀ x, e x ≤ e (f x)) :
    ∀ x, f x = x := by
  intro x
  induction x using WellFounded.induction (InvImage.wf e Nat.lt_wfRel.wf) with
  | h x ih =>
    obtain ⟨y,hy⟩ := f.surjective x
    have le : e y ≤ e x := hy ▸ h y
    rcases le.eq_or_lt with he | hl
    · exact (e.injective he) ▸ hy
    · have h' := ih y hl
      rw [h'] at hy
      exact (lt_irrefl _ (hy ▸ hl)).elim

private theorem permutation {V : Type} {G : SimpleGraph V} {B : V → Set V}
    (m : IsSelfMinorModel G B) (no : ¬IsProperModel G B) :
    ∃ f : V ≃ V, ∀ v, B v = {f v} := by
  classical
  have one (v : V) : ∃ x, B v = {x} := by
    obtain ⟨x,hx⟩ := (m.1 v).nonempty
    have sub : (B v).Subsingleton :=
      Set.not_nontrivial_iff.mp fun h => no (Or.inr (Or.inl ⟨v,h⟩))
    exact ⟨x,sub.eq_singleton_of_mem hx⟩
  choose f hf using one
  have mem (x : V) : f x ∈ B x := by rw [hf]; exact Set.mem_singleton _
  have inj : Function.Injective f := by
    intro x y he
    by_contra h
    exact Set.disjoint_left.mp (m.2.1 h) (mem x) (he.symm ▸ mem y)
  have sur : Function.Surjective f := by
    intro x
    by_contra! h
    refine no (Or.inl ⟨x,fun v hv => h v ?_⟩)
    rw [hf,Set.mem_singleton_iff] at hv
    exact hv.symm
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

private theorem leaf_graph {V : Type} (G : SimpleGraph V) :
    ∃ H : SimpleGraph (V × ℕ), ∀ x y, H.Adj x y ↔
      (x.2=0 ∧ y.2=0 ∧ G.Adj x.1 y.1) ∨
      (x.1=y.1 ∧ ((x.2=0 ∧ y.2≠0) ∨ (y.2=0 ∧ x.2≠0))) := by
  let R (x y : V × ℕ) := (x.2=0 ∧ y.2=0 ∧ G.Adj x.1 y.1) ∨
    (x.1=y.1 ∧ ((x.2=0 ∧ y.2≠0) ∨ (y.2=0 ∧ x.2≠0)))
  have sym : Std.Symm R := by
    constructor
    rintro x y (⟨a,b,t⟩ | ⟨e,h⟩)
    · exact Or.inl ⟨b,a,t.symm⟩
    · exact Or.inr ⟨e.symm,h.symm⟩
  have irr : Std.Irrefl R := by
    constructor
    rintro x (⟨_,_,t⟩ | ⟨_,h⟩)
    · exact t.ne rfl
    · rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> exact b a
  exact ⟨⟨R,sym,irr⟩,fun _ _ => Iff.rfl⟩

private theorem connected_case : H1 → H2 →
    ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
      ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  intro reflect compare V _ _ G conn
  obtain ⟨e⟩ : Nonempty (V ≃ ℕ) := nonempty_equiv_of_countable
  obtain ⟨H,hadj⟩ := leaf_graph G
  let S : Set (V × ℕ) := {x | x.2 ≤ 2*e x.1+2}
  let p : ℕ ↪ V × ℕ := ⟨fun n => (e.symm n,0), fun _ _ h => e.symm.injective (congrArg Prod.fst h)⟩
  let u : ℕ ↪ V × ℕ :=
    ⟨fun n => (e.symm n,2*n+3), fun _ _ h => e.symm.injective (congrArg Prod.fst h)⟩
  have nbr (x : V × ℕ) (h : x.2 ≠ 0) : H.neighborSet x = {(x.1,0)} := by
    ext y
    rw [mem_neighborSet,hadj,Set.mem_singleton_iff]
    constructor
    · rintro (⟨t,_⟩ | ⟨ht,⟨t,_⟩ | ⟨t,_⟩⟩)
      · exact (h t).elim
      · exact (h t).elim
      · exact Prod.ext ht.symm t
    · rintro rfl
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩
  have con : (H.induce S).Connected := by
    let j : G →g H.induce S :=
      { toFun := fun v => ⟨(v,0),Nat.zero_le _⟩
        map_rel' := fun {v w} h => (hadj (v,0) (w,0)).mpr (Or.inl ⟨rfl,rfl,h⟩) }
    obtain ⟨v⟩ := conn.nonempty
    refine (H.induce S).connected_iff_exists_forall_reachable.mpr ⟨j v,?_⟩
    rintro ⟨⟨w,n⟩,hw⟩
    have reach := (conn.preconnected v w).map j
    by_cases hn : n=0
    · subst n
      exact reach
    · have h : (H.induce S).Adj (j w) ⟨(w,n),hw⟩ :=
        (hadj (w,0) (w,n)).mpr (Or.inr ⟨rfl,Or.inl ⟨rfl,hn⟩⟩)
      exact reach.trans h.reachable
  have leaf (i : ℕ) : p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i} := by
    refine ⟨Nat.zero_le _,?_,nbr (u i) (by change 2*i+3 ≠ 0; omega)⟩
    change ¬ 2*i+3 ≤ 2*e (e.symm i)+2
    rw [e.apply_symm_apply]
    omega
  have base : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i} := by
    rintro ⟨x,n⟩ _ h
    have he : p (e x) = (x,0) := by change (e.symm (e x),0) = _; rw [e.symm_apply_apply]
    have hn : n ≠ 0 := by rintro rfl; exact h ⟨e x,he⟩
    exact ⟨e x,by rw [he]; exact nbr _ hn⟩
  obtain ⟨A,B,notSub,M,cm,dm,em⟩ := compare _ H S p u con leaf base
  let n (T : Set ℕ) (v : V) := 2*e v+2 + if e v ∈ T then 1 else 0
  have test (T : Set ℕ) (z : V × ℕ) : z.2 ≤ n T z.1 ↔ z ∈ S ∪ u '' T := by
    constructor
    · intro h
      by_cases hl : z.2 ≤ 2*e z.1+2
      · exact Or.inl hl
      unfold n at h
      split at h
      next ht =>
        refine Or.inr ⟨e z.1,ht,Prod.ext ?_ ?_⟩
        · exact e.symm_apply_apply _
        · change 2*e z.1+3=z.2
          omega
      next => omega
    · rintro (h | ⟨i,hi,rfl⟩)
      · exact le_trans h (Nat.le_add_right _ _)
      · change 2*i+3 ≤ n T (e.symm i)
        unfold n
        rw [e.apply_symm_apply,if_pos hi]
  have two (v : V) : 2 ≤ n A v := by unfold n; split <;> omega
  obtain ⟨U,model,counts⟩ := reflect V G H hadj (n A) (n B) two M
    (fun x hx => ⟨(cm x ((test A x).mp hx)).1,
      fun y hy => (test B y).mpr ((cm x ((test A x).mp hx)).2 hy)⟩)
    (fun x y hx hy => dm x ((test A x).mp hx) y ((test A y).mp hy))
    (fun x y hx hy => em x ((test A x).mp hx) y ((test A y).mp hy))
  refine ⟨U,model,?_⟩
  by_contra no
  obtain ⟨f,hf⟩ := permutation model no
  have fixed := upward e f (fun x => by
    have t := counts f hf x
    unfold n at t
    split_ifs at t <;> omega)
  obtain ⟨i,hi,hb⟩ := Set.not_subset.mp notSub
  have t := counts f hf (e.symm i)
  rw [fixed] at t
  unfold n at t
  rw [e.apply_symm_apply,if_pos hi,if_neg hb] at t
  omega

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R4.H2 := by
  intro reflect compare V _ _ G conn _
  exact connected_case reflect compare V G conn

end OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2
