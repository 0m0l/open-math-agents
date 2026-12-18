import OMAStatements.S_mo_496440
import Mathlib

-- Problem: Flag spheres, h-polynomials and log-concavity
-- Statement: statements/mo-496440.lean (declaration OMA.S_mo_496440.main)
-- Credit: @mjkang-estrella
--
-- Proof outline. Faces of the flag complex are the cliques of a graph. We start from the boundary
-- of the 6-dimensional cross-polytope (the join of three 4-cycles), whose realization is
-- homeomorphic to the round 5-sphere, and apply edge subdivisions, each of which preserves the
-- realization up to homeomorphism (explicit maps) and changes the clique counts by an explicit
-- formula in terms of the link of the subdivided edge: first the three 4-cycles are subdivided into
-- 42-cycles, then one edge between two cycles is subdivided, then an edge whose link is the
-- octahedral 3-sphere is subdivided 917 times. The result has 1044 vertices, 13718 edges and
-- 114276 triangles, so h1 = 1038, h2 = 8513, h3 = 69824 and h2^2 < h1 h3.


namespace OMA.S_mo_496440

/-! ## Part A: graphs, adjacency lemmas, isomorphisms -/

section Graphs

variable {V W U : Type*}

/-- The cycle graph on `Fin n` (for `n ≥ 3`). -/
def cyc (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (cyc n).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ _))

theorem cyc_adj {n : ℕ} {i j : Fin n} : (cyc n).Adj i j ↔ i ≠ j ∧ (i.val + 1 = j.val ∨
    j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) := Iff.rfl

/-- The join of two graphs: disjoint union plus all edges between the two sides. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj p q := match p, q with
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by
    intro p q h
    cases p <;> cases q <;> simp_all [G.adj_comm, H.adj_comm]⟩
  loopless := ⟨by
    intro p h
    cases p <;> simp_all⟩

instance (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (join G H).Adj := fun p q =>
  match p, q with
    | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
    | .inr x, .inr y => inferInstanceAs (Decidable (H.Adj x y))
    | .inl _, .inr _ => inferInstanceAs (Decidable True)
    | .inr _, .inl _ => inferInstanceAs (Decidable True)

section JoinAdj
variable (G : SimpleGraph V) (H : SimpleGraph W)
@[simp] theorem join_inl_inl (x y : V) : (join G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] theorem join_inr_inr (x y : W) : (join G H).Adj (.inr x) (.inr y) ↔ H.Adj x y := Iff.rfl
@[simp] theorem join_inl_inr (x : V) (y : W) : (join G H).Adj (.inl x) (.inr y) := trivial
@[simp] theorem join_inr_inl (x : W) (y : V) : (join G H).Adj (.inr x) (.inl y) := trivial
end JoinAdj

/-- Edge subdivision of the edge `ab`: a new vertex `none` adjacent to `a`, `b` and all their
common neighbours; the edge `ab` is removed. -/
def sub (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj p q := match p, q with
    | none, none => False
    | none, some x => x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)
    | some x, none => x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)
    | some x, some y => G.Adj x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)
  symm := ⟨by
    intro p q h
    cases p <;> cases q <;> simp_all [G.adj_comm]
    tauto⟩
  loopless := ⟨by
    intro p h
    cases p <;> simp_all⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (sub G a b).Adj := fun p q =>
  match p, q with
    | none, none => inferInstanceAs (Decidable False)
    | none, some x => inferInstanceAs (Decidable (x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)))
    | some x, none => inferInstanceAs (Decidable (x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)))
    | some x, some y =>
        inferInstanceAs (Decidable (G.Adj x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)))

section SubAdj
variable (G : SimpleGraph V) (a b : V)
@[simp] theorem sub_none_none : ¬ (sub G a b).Adj none none := fun h => h
@[simp] theorem sub_none_some (x : V) :
    (sub G a b).Adj none (some x) ↔ x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x) := Iff.rfl
@[simp] theorem sub_some_none (x : V) :
    (sub G a b).Adj (some x) none ↔ x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x) := Iff.rfl
@[simp] theorem sub_some_some (x y : V) :
    (sub G a b).Adj (some x) (some y) ↔ G.Adj x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a) :=
  Iff.rfl
end SubAdj

/-- The boundary of the `d`-dimensional cross-polytope as a flag complex: vertices `(i, ±)`,
adjacent iff they belong to different coordinates. -/
def cross (d : ℕ) : SimpleGraph (Fin d × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (d : ℕ) : DecidableRel (cross d).Adj := fun p q =>
  inferInstanceAs (Decidable (p.1 ≠ q.1))

@[simp] theorem cross_adj {d : ℕ} (p q : Fin d × Bool) : (cross d).Adj p q ↔ p.1 ≠ q.1 := Iff.rfl

/-! ### Isomorphisms -/

/-- Subdividing an edge of the first factor of a join commutes with the join. -/
def isoSubJoin (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) :
    sub (join G H) (.inl a) (.inl b) ≃g join (sub G a b) H where
  toFun p := match p with
    | none => .inl none
    | some (.inl x) => .inl (some x)
    | some (.inr y) => .inr y
  invFun p := match p with
    | .inl none => none
    | .inl (some x) => some (.inl x)
    | .inr y => some (.inr y)
  left_inv p := by rcases p with _ | (x | y) <;> rfl
  right_inv p := by rcases p with (_ | x) | y <;> rfl
  map_rel_iff' := by
    intro p q
    rcases p with _ | (x | y) <;> rcases q with _ | (x' | y') <;> simp

/-- Join is functorial in isomorphisms. -/
def joinCongr {G : SimpleGraph V} {G' : SimpleGraph U} {H : SimpleGraph W} {V' : Type*}
    {H' : SimpleGraph V'} (e₁ : G ≃g G') (e₂ : H ≃g H') : join G H ≃g join G' H' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    intro p q
    rcases p with x | y <;> rcases q with x' | y' <;> simp
    · exact e₁.map_rel_iff
    · exact e₂.map_rel_iff

/-- Join is commutative. -/
def joinComm (G : SimpleGraph V) (H : SimpleGraph W) : join G H ≃g join H G where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    intro p q
    rcases p with x | y <;> rcases q with x' | y' <;> simp

/-- Exchange the first two factors of a triple join. -/
def joinSwap (A : SimpleGraph V) (B : SimpleGraph W) (C : SimpleGraph U) :
    join A (join B C) ≃g join B (join A C) where
  toFun p := match p with
    | .inl x => .inr (.inl x)
    | .inr (.inl y) => .inl y
    | .inr (.inr z) => .inr (.inr z)
  invFun p := match p with
    | .inl y => .inr (.inl y)
    | .inr (.inl x) => .inl x
    | .inr (.inr z) => .inr (.inr z)
  left_inv p := by rcases p with x | (y | z) <;> rfl
  right_inv p := by rcases p with y | (x | z) <;> rfl
  map_rel_iff' := by
    intro p q
    rcases p with x | (y | z) <;> rcases q with x' | (y' | z') <;> simp

/-- Subdividing the closing edge of an `n`-cycle gives an `(n+1)`-cycle. -/
def isoCycSub (n : ℕ) (hn : 4 ≤ n) :
    sub (cyc n) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ ≃g cyc (n + 1) where
  toEquiv := finSuccEquivLast.symm
  map_rel_iff' := by
    intro p q
    rcases p with _ | i <;> rcases q with _ | j
    · simp
    · simp only [finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, sub_none_some,
        cyc_adj, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, ne_eq, and_true, true_and]
      omega
    · simp only [finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, sub_some_none,
        cyc_adj, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, ne_eq, and_true, true_and]
      omega
    · simp only [finSuccEquivLast_symm_some, sub_some_some, cyc_adj, Fin.ext_iff,
        Fin.val_castSucc, ne_eq, and_true, true_and]
      omega

/-- The cross-polytope `cross 6` is the join of three 4-cycles. -/
def sqv (j : ℕ) (t : Fin 4) : Fin 6 × Bool :=
  (⟨(2 * j + t.val % 2) % 6, Nat.mod_lt _ (by norm_num)⟩, decide (t.val < 2))

def crossInv : Fin 4 ⊕ (Fin 4 ⊕ Fin 4) → Fin 6 × Bool
  | .inl t => sqv 0 t
  | .inr (.inl t) => sqv 1 t
  | .inr (.inr t) => sqv 2 t

def crossFun (p : Fin 6 × Bool) : Fin 4 ⊕ (Fin 4 ⊕ Fin 4) :=
  let t : Fin 4 := ⟨p.1.val % 2 + (if p.2 then 0 else 2), by
    have := Nat.mod_lt p.1.val (show 2 > 0 by norm_num); split <;> omega⟩
  if p.1.val < 2 then .inl t else if p.1.val < 4 then .inr (.inl t) else .inr (.inr t)

def isoCross : cross 6 ≃g join (cyc 4) (join (cyc 4) (cyc 4)) where
  toFun := crossFun
  invFun := crossInv
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro p q
    revert p q
    decide

end Graphs

end OMA.S_mo_496440

namespace OMA.S_mo_496440

/-! ## Part B: realizations and homeomorphisms -/

section Topology

open Set

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Geometric realization of the clique complex of a graph on a finite type. -/
noncomputable def Real' (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ G.IsClique {i | 0 < x i}}

/-- Build a homeomorphism between subsets from maps that are inverse on them. -/
noncomputable def mkHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}
    (f : X → Y) (g : Y → X) (hf : MapsTo f s t) (hg : MapsTo g t s)
    (hgf : ∀ x ∈ s, g (f x) = x) (hfg : ∀ y ∈ t, f (g y) = y)
    (cf : ContinuousOn f s) (cg : ContinuousOn g t) : s ≃ₜ t where
  toFun := hf.restrict f s t
  invFun := hg.restrict g t s
  left_inv x := Subtype.ext (hgf x.1 x.2)
  right_inv y := Subtype.ext (hfg y.1 y.2)
  continuous_toFun := cf.mapsToRestrict hf
  continuous_invFun := cg.mapsToRestrict hg

/-- Isomorphic graphs have homeomorphic realizations. -/
noncomputable def realIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Real' G ≃ₜ Real' H :=
  mkHomeo (fun x w => x (e.symm w)) (fun y v => y (e v))
    (by
      intro x ⟨h0, h1, h2⟩
      refine ⟨fun w => h0 _, ?_, ?_⟩
      · rw [← h1]; exact Equiv.sum_comp e.symm.toEquiv x
      · intro w₁ hw₁ w₂ hw₂ hne
        have := h2 hw₁ hw₂ (fun h => hne (e.symm.injective h))
        exact e.symm.map_adj_iff.mp this)
    (by
      intro y ⟨h0, h1, h2⟩
      refine ⟨fun v => h0 _, ?_, ?_⟩
      · rw [← h1]; exact Equiv.sum_comp e.toEquiv y
      · intro v₁ hv₁ v₂ hv₂ hne
        have := h2 hv₁ hv₂ (fun h => hne (e.injective h))
        exact e.map_adj_iff.mp this)
    (by intro x _; funext v; simp)
    (by intro y _; funext w; simp)
    (continuous_pi fun w => continuous_apply _).continuousOn
    (continuous_pi fun v => continuous_apply _).continuousOn

section Sub

variable [DecidableEq V] (G : SimpleGraph V) (a b : V)

/-- The forward map of an edge subdivision. -/
noncomputable def subF (x : V → ℝ) : Option V → ℝ := fun o =>
  Option.elim o (2 * min (x a) (x b))
    (fun v => x v - if v = a ∨ v = b then min (x a) (x b) else 0)

/-- The backward map of an edge subdivision. -/
noncomputable def subG (y : Option V → ℝ) : V → ℝ := fun v =>
  y (some v) + if v = a ∨ v = b then y none / 2 else 0

theorem sum_ite_ab (hab : a ≠ b) (c : ℝ) :
    ∑ v : V, (if v = a ∨ v = b then c else 0) = 2 * c := by
  have : ∀ v : V, (if v = a ∨ v = b then c else 0) =
      (if v = a then c else 0) + (if v = b then c else 0) := by
    intro v
    by_cases h1 : v = a
    · subst h1; simp [hab]
    · by_cases h2 : v = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  ring

theorem subF_mem (hab : G.Adj a b) {x : V → ℝ} (hx : x ∈ Real' G) :
    subF a b x ∈ Real' (sub G a b) := by
  obtain ⟨h0, h1, h2⟩ := hx
  have hab' : a ≠ b := G.ne_of_adj hab
  have hm0 : 0 ≤ min (x a) (x b) := le_min (h0 a) (h0 b)
  refine ⟨?_, ?_, ?_⟩
  · intro o
    rcases o with _ | v
    · simp only [subF, Option.elim_none]; linarith
    · simp only [subF, Option.elim_some]
      split_ifs with h
      · rcases h with rfl | rfl
        · linarith [min_le_left (x v) (x b)]
        · linarith [min_le_right (x a) (x v)]
      · linarith [h0 v]
  · rw [Fintype.sum_option]
    simp only [subF, Option.elim_none, Option.elim_some]
    rw [Finset.sum_sub_distrib, h1, sum_ite_ab a b hab']
    ring
  · intro o₁ ho₁ o₂ ho₂ hne
    simp only [Set.mem_setOf_eq] at ho₁ ho₂
    -- positivity facts
    have key : ∀ v, 0 < subF a b x (some v) → 0 < x v := by
      intro v hv
      simp only [subF, Option.elim_some] at hv
      split_ifs at hv <;> linarith
    have hnone : 0 < subF a b x none → 0 < x a ∧ 0 < x b := by
      intro h
      simp only [subF, Option.elim_none] at h
      constructor <;> linarith [min_le_left (x a) (x b), min_le_right (x a) (x b)]
    have hnotboth : ¬ (0 < subF a b x (some a) ∧ 0 < subF a b x (some b)) := by
      simp only [subF, Option.elim_some, true_or, or_true, if_true]
      intro ⟨p, q⟩
      rcases min_choice (x a) (x b) with h | h <;> rw [h] at p q <;> linarith
    rcases o₁ with _ | v <;> rcases o₂ with _ | w
    · exact absurd rfl hne
    · obtain ⟨pa, pb⟩ := hnone ho₁
      show w = a ∨ w = b ∨ (G.Adj a w ∧ G.Adj b w)
      by_cases hwa : w = a
      · exact Or.inl hwa
      by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      exact Or.inr (Or.inr ⟨h2 pa (key w ho₂) (Ne.symm hwa), h2 pb (key w ho₂) (Ne.symm hwb)⟩)
    · obtain ⟨pa, pb⟩ := hnone ho₂
      show v = a ∨ v = b ∨ (G.Adj a v ∧ G.Adj b v)
      by_cases hva : v = a
      · exact Or.inl hva
      by_cases hvb : v = b
      · exact Or.inr (Or.inl hvb)
      exact Or.inr (Or.inr ⟨h2 pa (key v ho₁) (Ne.symm hva), h2 pb (key v ho₁) (Ne.symm hvb)⟩)
    · have hvw : v ≠ w := fun h => hne (by rw [h])
      refine ⟨h2 (key v ho₁) (key w ho₂) hvw, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact hnotboth ⟨ho₁, ho₂⟩
      · rintro ⟨rfl, rfl⟩; exact hnotboth ⟨ho₂, ho₁⟩

theorem subG_mem (hab : G.Adj a b) {y : Option V → ℝ} (hy : y ∈ Real' (sub G a b)) :
    subG a b y ∈ Real' G := by
  obtain ⟨h0, h1, h2⟩ := hy
  have hab' : a ≠ b := G.ne_of_adj hab
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [subG]
    split_ifs
    · linarith [h0 (some v), h0 none]
    · linarith [h0 (some v)]
  · simp only [subG]
    rw [Finset.sum_add_distrib, sum_ite_ab a b hab', ← h1, Fintype.sum_option]
    ring
  · -- support of `subG y`
    have hsome : ∀ v, v ≠ a → v ≠ b → 0 < subG a b y v → 0 < y (some v) := by
      intro v hva hvb hv
      simp only [subG, hva, hvb, or_self, if_false, add_zero] at hv
      exact hv
    intro v hv w hw hvw
    simp only [Set.mem_setOf_eq] at hv hw
    -- neighbours of the new vertex are adjacent to both `a` and `b`
    have viaNone : ∀ u, u ≠ a → u ≠ b → 0 < y (some u) → 0 < y none →
        G.Adj a u ∧ G.Adj b u := by
      intro u hua hub hu hn
      have := h2 (show none ∈ {i | 0 < y i} from hn) (show some u ∈ {i | 0 < y i} from hu)
        (by simp)
      simp only [sub_none_some] at this
      rcases this with h | h | h
      · exact absurd h hua
      · exact absurd h hub
      · exact h
    have viaSome : ∀ u u', u ≠ u' → 0 < y (some u) → 0 < y (some u') → G.Adj u u' := by
      intro u u' huu hu hu'
      have := h2 (show some u ∈ {i | 0 < y i} from hu) (show some u' ∈ {i | 0 < y i} from hu')
        (by simpa using huu)
      exact this.1
    have hn0 := h0 none
    by_cases hva : v = a ∨ v = b <;> by_cases hwa : w = a ∨ w = b
    · rcases hva with rfl | rfl <;> rcases hwa with rfl | rfl
      · exact absurd rfl hvw
      · exact hab
      · exact hab.symm
      · exact absurd rfl hvw
    · push_neg at hwa
      have hw' := hsome w hwa.1 hwa.2 hw
      rcases hn0.lt_or_eq with hn | hn
      · obtain ⟨p, q⟩ := viaNone w hwa.1 hwa.2 hw' hn
        rcases hva with rfl | rfl
        · exact p
        · exact q
      · have hv' : 0 < y (some v) := by
          simp only [subG, hva, if_true, ← hn, zero_div, add_zero] at hv
          exact hv
        exact viaSome v w hvw hv' hw'
    · push_neg at hva
      have hv' := hsome v hva.1 hva.2 hv
      rcases hn0.lt_or_eq with hn | hn
      · obtain ⟨p, q⟩ := viaNone v hva.1 hva.2 hv' hn
        rcases hwa with rfl | rfl
        · exact p.symm
        · exact q.symm
      · have hw' : 0 < y (some w) := by
          simp only [subG, hwa, if_true, ← hn, zero_div, add_zero] at hw
          exact hw
        exact viaSome v w hvw hv' hw'
    · push_neg at hva hwa
      exact viaSome v w hvw (hsome v hva.1 hva.2 hv) (hsome w hwa.1 hwa.2 hw)

theorem subG_subF {x : V → ℝ} : subG a b (subF a b x) = x := by
  funext v
  simp only [subG, subF, Option.elim_some, Option.elim_none]
  split_ifs <;> ring

theorem subF_subG (hab : G.Adj a b) {y : Option V → ℝ} (hy : y ∈ Real' (sub G a b)) :
    subF a b (subG a b y) = y := by
  obtain ⟨h0, h1, h2⟩ := hy
  have hab' : a ≠ b := G.ne_of_adj hab
  have hz : min (y (some a)) (y (some b)) = 0 := by
    rcases (h0 (some a)).lt_or_eq with ha | ha
    · rcases (h0 (some b)).lt_or_eq with hb | hb
      · exfalso
        have := h2 (show some a ∈ {i | 0 < y i} from ha) (show some b ∈ {i | 0 < y i} from hb)
          (by simpa using hab')
        simp at this
      · rw [← hb]; exact min_eq_right (h0 _)
    · rw [← ha]; exact min_eq_left (h0 _)
  have hmin : min (subG a b y a) (subG a b y b) = y none / 2 := by
    simp only [subG, true_or, or_true, if_true]
    rw [min_add_add_right, hz, zero_add]
  funext o
  rcases o with _ | v
  · simp only [subF, Option.elim_none, hmin]; ring
  · simp only [subF, Option.elim_some, hmin]
    simp only [subG]
    split_ifs <;> ring

theorem continuous_subF : Continuous (subF (V := V) a b) := by
  apply continuous_pi
  intro o
  rcases o with _ | v
  · simp only [subF, Option.elim_none]
    exact ((continuous_apply a).min (continuous_apply b)).const_mul 2 |>.congr (fun _ => rfl)
  · simp only [subF, Option.elim_some]
    split_ifs
    · exact (continuous_apply v).sub ((continuous_apply a).min (continuous_apply b))
    · exact (continuous_apply v).sub continuous_const

theorem continuous_subG : Continuous (subG (V := V) a b) := by
  apply continuous_pi
  intro v
  simp only [subG]
  split_ifs
  · exact (continuous_apply (some v)).add ((continuous_apply none).div_const 2)
  · exact (continuous_apply (some v)).add continuous_const

/-- Edge subdivision does not change the realization up to homeomorphism. -/
noncomputable def realSub (hab : G.Adj a b) : Real' G ≃ₜ Real' (sub G a b) :=
  mkHomeo (subF a b) (subG a b) (fun _ hx => subF_mem G a b hab hx)
    (fun _ hy => subG_mem G a b hab hy) (fun _ _ => subG_subF a b)
    (fun _ hy => subF_subG G a b hab hy) (continuous_subF a b).continuousOn
    (continuous_subG a b).continuousOn

end Sub

section Cross

variable (d : ℕ)

/-- Coordinate differences `x(i,+) - x(i,-)`, as a vector of Euclidean space. -/
noncomputable def diffE (x : Fin d × Bool → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => x (i, true) - x (i, false))

/-- The `ℓ¹`-norm. -/
noncomputable def l1 (z : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, |z i|

noncomputable def crossF (x : Fin d × Bool → ℝ) : EuclideanSpace ℝ (Fin d) := ‖diffE d x‖⁻¹ • diffE d x

noncomputable def crossG (z : EuclideanSpace ℝ (Fin d)) : Fin d × Bool → ℝ := fun p =>
  (if p.2 then max (z p.1) 0 else max (-(z p.1)) 0) / l1 d z

variable {d}

theorem cross_one_zero {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) (i : Fin d) :
    x (i, true) = 0 ∨ x (i, false) = 0 := by
  obtain ⟨h0, -, h2⟩ := hx
  by_contra h
  push_neg at h
  have := h2 (show (i, true) ∈ {p | 0 < x p} from lt_of_le_of_ne (h0 _) (Ne.symm h.1))
    (show (i, false) ∈ {p | 0 < x p} from lt_of_le_of_ne (h0 _) (Ne.symm h.2)) (by simp)
  simp at this

theorem abs_diff_eq {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) (i : Fin d) :
    |x (i, true) - x (i, false)| = x (i, true) + x (i, false) := by
  have h0 := hx.1
  rcases cross_one_zero hx i with h | h <;> rw [h]
  · rw [zero_sub, abs_neg, abs_of_nonneg (h0 _)]; ring
  · rw [sub_zero, abs_of_nonneg (h0 _)]; ring

theorem l1_diffE {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) : l1 d (diffE d x) = 1 := by
  simp only [l1, diffE, PiLp.toLp_apply]
  rw [Finset.sum_congr rfl (fun i _ => abs_diff_eq hx i), ← hx.2.1, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, add_comm]

theorem l1_pos_of_ne {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) : 0 < l1 d z := by
  have : ∃ i, z i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (by ext i; simp [h i])
  obtain ⟨i, hi⟩ := this
  exact lt_of_lt_of_le (abs_pos.mpr hi)
    (Finset.single_le_sum (f := fun i => |z i|) (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i))

theorem diffE_ne {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) : diffE d x ≠ 0 := by
  intro h
  have := l1_diffE hx
  rw [h] at this
  simp [l1] at this

theorem l1_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) : l1 d (c • z) = |c| * l1 d z := by
  simp only [l1, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem crossF_mem {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) :
    crossF d x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, crossF, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (diffE_ne hx))

theorem crossG_mem {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : crossG d z ∈ Real' (cross d) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
  have hS := l1_pos_of_ne hz0
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [crossG]
    apply div_nonneg _ hS.le
    split_ifs <;> exact le_max_right _ _
  · simp only [crossG]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    rw [div_eq_one_iff_eq hS.ne']
    simp only [l1]
    exact Finset.sum_congr rfl (fun i _ => max_zero_add_max_neg_zero_eq_abs_self (z i))
  · intro p hp q hq hpq
    simp only [Set.mem_setOf_eq, crossG] at hp hq
    show p.1 ≠ q.1
    intro h1
    have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    have hp' := (div_pos_iff_of_pos_right hS).mp hp
    have hq' := (div_pos_iff_of_pos_right hS).mp hq
    rw [h1] at hp'
    cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all [lt_max_iff] <;> linarith

theorem max_aux {c u v : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u = 0 ∨ v = 0) :
    max (c * (u - v)) 0 / c = u ∧ max (-(c * (u - v))) 0 / c = v := by
  rcases h with rfl | rfl
  · constructor
    · rw [max_eq_right (by nlinarith)]; simp
    · rw [max_eq_left (by nlinarith)]; field_simp; ring
  · constructor
    · rw [max_eq_left (by nlinarith)]; field_simp; ring
    · rw [max_eq_right (by nlinarith)]; simp

theorem crossG_crossF {x : Fin d × Bool → ℝ} (hx : x ∈ Real' (cross d)) :
    crossG d (crossF d x) = x := by
  have hn : 0 < ‖diffE d x‖ := norm_pos_iff.mpr (diffE_ne hx)
  have hl : l1 d (crossF d x) = ‖diffE d x‖⁻¹ := by
    rw [crossF, l1_smul, l1_diffE hx, mul_one, abs_of_pos (inv_pos.mpr hn)]
  funext p
  obtain ⟨i, s⟩ := p
  have hc : crossF d x i = ‖diffE d x‖⁻¹ * (x (i, true) - x (i, false)) := by
    simp [crossF, diffE]
  have key := max_aux (inv_pos.mpr hn) (hx.1 (i, true)) (hx.1 (i, false)) (cross_one_zero hx i)
  cases s
  · simp only [crossG, hl, hc, Bool.false_eq_true, if_false]
    exact key.2
  · simp only [crossG, hl, hc, if_true]
    exact key.1

theorem crossF_crossG {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : crossF d (crossG d z) = z := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
  have hS := l1_pos_of_ne hz0
  have hD : diffE d (crossG d z) = (l1 d z)⁻¹ • z := by
    ext i
    simp only [diffE, crossG, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, if_true,
      Bool.false_eq_true, if_false]
    rw [← sub_div, max_zero_sub_max_neg_zero_eq_self]
    field_simp
  rw [crossF, hD, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hS,
    mem_sphere_zero_iff_norm.mp hz, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]

theorem continuousOn_crossF : ContinuousOn (crossF d) (Real' (cross d)) := by
  have hc : Continuous (diffE d) := by
    unfold diffE
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (continuous_apply _).sub (continuous_apply _))
  show ContinuousOn (fun x => ‖diffE d x‖⁻¹ • diffE d x) _
  exact ((hc.norm.continuousOn).inv₀ (fun x hx => norm_ne_zero_iff.mpr (diffE_ne hx))).smul
    hc.continuousOn

theorem continuousOn_crossG :
    ContinuousOn (crossG d) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hl : Continuous (l1 d) := by
    unfold l1
    exact continuous_finsetSum _ (fun i _ => (PiLp.continuous_apply 2 _ i).abs)
  apply continuousOn_pi.mpr
  intro p
  apply ContinuousOn.div _ hl.continuousOn
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
    exact (l1_pos_of_ne hz0).ne'
  · apply Continuous.continuousOn
    split_ifs
    · exact (PiLp.continuous_apply 2 _ p.1).max continuous_const
    · exact (PiLp.continuous_apply 2 _ p.1).neg.max continuous_const

/-- The cross-polytope boundary is homeomorphic to the round sphere. -/
noncomputable def realCross : Real' (cross d) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  mkHomeo (crossF d) (crossG d) (fun _ hx => crossF_mem hx) (fun _ hz => crossG_mem hz)
    (fun _ hx => crossG_crossF hx) (fun _ hz => crossF_crossG hz) continuousOn_crossF
    continuousOn_crossG

end Cross

end Topology

end OMA.S_mo_496440

namespace OMA.S_mo_496440

/-! ## Part C: counting cliques -/

section Counting

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Common neighbourhood of `a` and `b` (the vertex set of the link of the edge `ab`). -/
def lnk (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset V :=
  univ.filter (fun x => G.Adj a x ∧ G.Adj b x)

/-- Number of `j`-cliques in the common neighbourhood of `a` and `b`. -/
def lk (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (j : ℕ) : ℕ :=
  (((lnk G a b).powersetCard j).filter (fun s : Finset V => G.IsClique (↑s : Set V))).card

theorem mem_lnk {G : SimpleGraph V} [DecidableRel G.Adj] {a b x : V} :
    x ∈ lnk G a b ↔ G.Adj a x ∧ G.Adj b x := by
  simp [lnk]

theorem card_cliqueFinset_eq_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    (G.cliqueFinset j).card =
      (((univ : Finset V).powersetCard j).filter (fun s : Finset V => G.IsClique (↑s : Set V))).card := by
  congr 1
  ext s
  simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, and_comm]

theorem lk_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (j : ℕ) :
    lk G a b j = ((G.cliqueFinset j).filter (fun s => s ⊆ lnk G a b)).card := by
  unfold lk
  congr 1
  ext s
  simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, mem_powersetCard]
  tauto

theorem card_cliqueFinset_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 0).card = 1 := by
  have : G.cliqueFinset 0 = {∅} := by
    ext s; simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_zero]
  rw [this, card_singleton]

theorem card_cliqueFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 1).card = Fintype.card V := by
  have : G.cliqueFinset 1 = univ.map ⟨fun x => ({x} : Finset V), singleton_injective⟩ := by
    ext s; simp [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_one, eq_comm]
  rw [this, card_map, card_univ]

theorem lk_zero (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : lk G a b 0 = 1 := by
  simp only [lk, powersetCard_zero]
  rw [filter_singleton, if_pos (by simp)]
  rfl

/-! ### Isomorphism invariance -/

theorem isClique_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {s : Finset V}
    (hs : G.IsClique (s : Set V)) : H.IsClique ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
  intro x hx y hy hne
  simp only [coe_map, Set.mem_image, mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have huv : u ≠ v := fun h => hne (by rw [h])
  exact e.map_adj_iff.mpr (hs hu hv huv)

theorem card_cliqueFinset_iso {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    (G.cliqueFinset k).card = (H.cliqueFinset k).card := by
  apply le_antisymm
  · apply card_le_card_of_injOn (fun s => s.map e.toEquiv.toEmbedding)
    · intro s hs
      simp only [mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs ⊢
      exact ⟨isClique_map_iso e hs.1, by rw [card_map, hs.2]⟩
    · intro s _ t _ h
      exact map_injective _ h
  · apply card_le_card_of_injOn (fun s => s.map e.symm.toEquiv.toEmbedding)
    · intro s hs
      simp only [mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs ⊢
      exact ⟨isClique_map_iso e.symm hs.1, by rw [card_map, hs.2]⟩
    · intro s _ t _ h
      exact map_injective _ h

/-! ### Cliques of an edge subdivision -/

section SubCount

variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

theorem subClique_iff (hab : a ≠ b) (s : Finset (Option V)) :
    (sub G a b).IsClique (s : Set (Option V)) ↔
      G.IsClique (s.eraseNone : Set V) ∧ ¬(a ∈ s.eraseNone ∧ b ∈ s.eraseNone) ∧
        (none ∈ s → ∀ x ∈ s.eraseNone, x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have := h (show some x ∈ (s : Set (Option V)) from mem_eraseNone.mp hx)
        (show some y ∈ (s : Set (Option V)) from mem_eraseNone.mp hy) (by simpa using hxy)
      exact this.1
    · rintro ⟨ha, hb⟩
      have := h (show some a ∈ (s : Set (Option V)) from mem_eraseNone.mp ha)
        (show some b ∈ (s : Set (Option V)) from mem_eraseNone.mp hb) (by simpa using hab)
      simp at this
    · intro hn x hx
      have := h (show none ∈ (s : Set (Option V)) from hn)
        (show some x ∈ (s : Set (Option V)) from mem_eraseNone.mp hx) (by simp)
      exact this
  · rintro ⟨h1, h2, h3⟩
    intro o₁ ho₁ o₂ ho₂ hne
    rcases o₁ with _ | x <;> rcases o₂ with _ | y
    · exact absurd rfl hne
    · exact h3 ho₁ y (mem_eraseNone.mpr ho₂)
    · exact (sub G a b).adj_symm (h3 ho₂ x (mem_eraseNone.mpr ho₁))
    · have hx : x ∈ s.eraseNone := mem_eraseNone.mpr ho₁
      have hy : y ∈ s.eraseNone := mem_eraseNone.mpr ho₂
      have hxy : x ≠ y := fun h => hne (by rw [h])
      refine ⟨h1 hx hy hxy, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact h2 ⟨hx, hy⟩
      · rintro ⟨rfl, rfl⟩; exact h2 ⟨hy, hx⟩

/-- Cliques containing a given vertex `c`, counted by deleting `c`. -/
theorem card_cone (c : V) (j : ℕ) (P : Finset V → Prop) [DecidablePred P] :
    ((G.cliqueFinset (j + 1)).filter (fun t => c ∈ t ∧ P (t.erase c))).card =
      ((G.cliqueFinset j).filter (fun σ => c ∉ σ ∧ (∀ x ∈ σ, G.Adj c x) ∧ P σ)).card := by
  apply card_nbij' (fun t => t.erase c) (fun σ => insert c σ)
  · intro t ht
    simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff] at ht ⊢
    obtain ⟨⟨hcl, hcard⟩, hc, hP⟩ := ht
    refine ⟨⟨hcl.subset (by simp), by rw [card_erase_of_mem hc, hcard]; rfl⟩, by simp, ?_, hP⟩
    intro x hx
    have hxc : x ≠ c := ne_of_mem_erase hx
    exact hcl (mem_coe.mpr hc) (mem_coe.mpr (mem_of_mem_erase hx)) (Ne.symm hxc)
  · intro σ hσ
    simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff] at hσ ⊢
    obtain ⟨⟨hcl, hcard⟩, hc, hadj, hP⟩ := hσ
    refine ⟨⟨?_, by rw [card_insert_of_notMem hc, hcard]⟩, mem_insert_self c σ, ?_⟩
    · rw [coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hcl, fun x hx _ => hadj x hx⟩
    · rwa [erase_insert hc]
  · intro t ht
    simp only [coe_filter, Set.mem_setOf_eq] at ht
    exact insert_erase ht.2.1
  · intro σ hσ
    simp only [coe_filter, Set.mem_setOf_eq] at hσ
    exact erase_insert hσ.2.1

theorem not_mem_lnk_left {x : V} : a ∉ lnk G a b := by
  simp [mem_lnk]

theorem not_mem_lnk_right {x : V} : b ∉ lnk G a b := by
  simp [mem_lnk]

/-- Cliques containing `c ∈ {a, b}` with all other vertices in the link: `lk j` of them. -/
theorem card_cone_lnk (c : V) (hc : c = a ∨ c = b) (j : ℕ) :
    ((G.cliqueFinset (j + 1)).filter (fun t => c ∈ t ∧ t.erase c ⊆ lnk G a b)).card =
      lk G a b j := by
  have h := card_cone G c j (fun t => t ⊆ lnk G a b)
  beta_reduce at h
  rw [h, lk_eq_filter]
  congr 1
  apply filter_congr
  intro σ _
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h
    refine ⟨?_, ?_, h⟩
    · intro hcσ
      have := mem_lnk.mp (h hcσ)
      rcases hc with rfl | rfl
      · exact G.loopless.irrefl _ this.1
      · exact G.loopless.irrefl _ this.2
    · intro x hx
      have := mem_lnk.mp (h hx)
      rcases hc with rfl | rfl
      · exact this.1
      · exact this.2

/-- The subdivision count formula. -/
theorem card_sub (hab : G.Adj a b) (k : ℕ) :
    ((sub G a b).cliqueFinset (k + 2)).card =
      (G.cliqueFinset (k + 2)).card + lk G a b (k + 1) + lk G a b k := by
  have hab' : a ≠ b := G.ne_of_adj hab
  classical
  -- split the cliques of `sub G a b` according to whether they contain the new vertex
  have eA : (((sub G a b).cliqueFinset (k + 2)).filter (fun s => none ∉ s)).card =
      ((G.cliqueFinset (k + 2)).filter (fun t => ¬(a ∈ t ∧ b ∈ t))).card := by
    apply card_nbij' (fun s => s.eraseNone) (fun t => t.map Function.Embedding.some)
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
        SimpleGraph.isNClique_iff] at hs ⊢
      obtain ⟨⟨hcl, hcard⟩, hn⟩ := hs
      rw [subClique_iff G a b hab'] at hcl
      exact ⟨⟨hcl.1, by rw [card_eraseNone_of_not_mem hn, hcard]⟩, hcl.2.1⟩
    · intro t ht
      simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
        SimpleGraph.isNClique_iff] at ht ⊢
      obtain ⟨⟨hcl, hcard⟩, hn⟩ := ht
      refine ⟨⟨?_, by rw [card_map, hcard]⟩, by simp⟩
      rw [subClique_iff G a b hab', eraseNone_map_some]
      exact ⟨hcl, hn, by simp⟩
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq] at hs
      beta_reduce
      rw [map_some_eraseNone, erase_eq_of_notMem hs.2]
    · intro t _
      exact eraseNone_map_some t
  have eB : (((sub G a b).cliqueFinset (k + 2)).filter (fun s => none ∈ s)).card =
      ((G.cliqueFinset (k + 1)).filter (fun t => ¬(a ∈ t ∧ b ∈ t) ∧
        ∀ x ∈ t, x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x))).card := by
    apply card_nbij' (fun s => s.eraseNone) (fun t => insertNone t)
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
        SimpleGraph.isNClique_iff] at hs ⊢
      obtain ⟨⟨hcl, hcard⟩, hn⟩ := hs
      rw [subClique_iff G a b hab'] at hcl
      exact ⟨⟨hcl.1, by rw [card_eraseNone_of_mem hn, hcard]; rfl⟩, hcl.2.1, hcl.2.2 hn⟩
    · intro t ht
      simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_cliqueFinset_iff,
        SimpleGraph.isNClique_iff] at ht ⊢
      obtain ⟨⟨hcl, hcard⟩, hn, hl⟩ := ht
      refine ⟨⟨?_, by rw [card_insertNone, hcard]⟩, none_mem_insertNone⟩
      rw [subClique_iff G a b hab', eraseNone_insertNone]
      exact ⟨hcl, hn, fun _ => hl⟩
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq] at hs
      beta_reduce
      rw [insertNone_eraseNone, insert_eq_of_mem hs.2]
    · intro t _
      exact eraseNone_insertNone t
  -- the cliques of `G` containing both `a` and `b`
  have eAB : ((G.cliqueFinset (k + 2)).filter (fun t => a ∈ t ∧ b ∈ t)).card = lk G a b k := by
    rw [← card_cone_lnk G a b b (Or.inr rfl) k]
    have h1 : (G.cliqueFinset (k + 2)).filter (fun t => a ∈ t ∧ b ∈ t) =
        (G.cliqueFinset (k + 1 + 1)).filter (fun t => a ∈ t ∧ (b ∈ t.erase a ∧
          (t.erase a).erase b ⊆ lnk G a b)) := by
      apply filter_congr
      intro t ht
      simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨ha, mem_erase.mpr ⟨Ne.symm hab', hb⟩, ?_⟩
        intro x hx
        have hxb := ne_of_mem_erase hx
        have hx' := mem_of_mem_erase hx
        have hxa := ne_of_mem_erase hx'
        have hxt := mem_of_mem_erase hx'
        exact mem_lnk.mpr ⟨ht.1 (mem_coe.mpr ha) (mem_coe.mpr hxt) (Ne.symm hxa),
          ht.1 (mem_coe.mpr hb) (mem_coe.mpr hxt) (Ne.symm hxb)⟩
      · rintro ⟨ha, hb, -⟩
        exact ⟨ha, mem_of_mem_erase hb⟩
    have h2 := card_cone G a (k + 1) (fun t => b ∈ t ∧ t.erase b ⊆ lnk G a b)
    beta_reduce at h2
    rw [h1, h2]
    congr 1
    apply filter_congr
    intro σ hσ
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · rintro ⟨hb, hsub⟩
      refine ⟨?_, ?_, hb, hsub⟩
      · intro ha
        have : a ∈ (σ.erase b) := mem_erase.mpr ⟨hab', ha⟩
        exact (G.loopless.irrefl a) (mem_lnk.mp (hsub this)).1
      · intro x hx
        by_cases hxb : x = b
        · rw [hxb]; exact hab
        · exact (mem_lnk.mp (hsub (mem_erase.mpr ⟨hxb, hx⟩))).1
  -- the cliques through the new vertex, split by `a` and `b`
  have eB' : ((G.cliqueFinset (k + 1)).filter (fun t => ¬(a ∈ t ∧ b ∈ t) ∧
        ∀ x ∈ t, x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x))).card =
      lk G a b (k + 1) + lk G a b k + lk G a b k := by
    set B := (G.cliqueFinset (k + 1)).filter (fun t => ¬(a ∈ t ∧ b ∈ t) ∧
        ∀ x ∈ t, x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x)) with hB
    rw [← card_filter_add_card_filter_not (fun t => a ∈ t)]
    rw [← card_filter_add_card_filter_not (s := B.filter (fun t => ¬ a ∈ t))
      (fun t => b ∈ t)]
    have hBa : B.filter (fun t => a ∈ t) =
        (G.cliqueFinset (k + 1)).filter (fun t => a ∈ t ∧ t.erase a ⊆ lnk G a b) := by
      rw [hB, filter_filter]
      apply filter_congr
      intro t _
      constructor
      · rintro ⟨⟨hn, hl⟩, ha⟩
        refine ⟨ha, fun x hx => ?_⟩
        have hxa := ne_of_mem_erase hx
        have hxt := mem_of_mem_erase hx
        rcases hl x hxt with h | h | h
        · exact absurd h hxa
        · exact absurd ⟨ha, h ▸ hxt⟩ hn
        · exact mem_lnk.mpr h
      · rintro ⟨ha, hsub⟩
        refine ⟨⟨fun ⟨_, hb⟩ => ?_, fun x hx => ?_⟩, ha⟩
        · have : b ∈ t.erase a := mem_erase.mpr ⟨Ne.symm hab', hb⟩
          exact G.loopless.irrefl b (mem_lnk.mp (hsub this)).2
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr (Or.inr (mem_lnk.mp (hsub (mem_erase.mpr ⟨hxa, hx⟩))))
    have hBb : (B.filter (fun t => ¬ a ∈ t)).filter (fun t => b ∈ t) =
        (G.cliqueFinset (k + 1)).filter (fun t => b ∈ t ∧ t.erase b ⊆ lnk G a b) := by
      rw [hB, filter_filter, filter_filter]
      apply filter_congr
      intro t _
      constructor
      · rintro ⟨⟨_, hl⟩, ha, hb⟩
        refine ⟨hb, fun x hx => ?_⟩
        have hxb := ne_of_mem_erase hx
        have hxt := mem_of_mem_erase hx
        rcases hl x hxt with h | h | h
        · exact absurd (h ▸ hxt) ha
        · exact absurd h hxb
        · exact mem_lnk.mpr h
      · rintro ⟨hb, hsub⟩
        have ha : a ∉ t := by
          intro ha
          have : a ∈ t.erase b := mem_erase.mpr ⟨hab', ha⟩
          exact G.loopless.irrefl a (mem_lnk.mp (hsub this)).1
        refine ⟨⟨fun ⟨h, _⟩ => ha h, fun x hx => ?_⟩, ha, hb⟩
        by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · exact Or.inr (Or.inr (mem_lnk.mp (hsub (mem_erase.mpr ⟨hxb, hx⟩))))
    have hB0 : (B.filter (fun t => ¬ a ∈ t)).filter (fun t => ¬ b ∈ t) =
        (G.cliqueFinset (k + 1)).filter (fun t => t ⊆ lnk G a b) := by
      rw [hB, filter_filter, filter_filter]
      apply filter_congr
      intro t _
      constructor
      · rintro ⟨⟨_, hl⟩, ha, hb⟩ x hx
        rcases hl x hx with h | h | h
        · exact absurd (h ▸ hx) ha
        · exact absurd (h ▸ hx) hb
        · exact mem_lnk.mpr h
      · intro hsub
        have ha : a ∉ t := fun h => G.loopless.irrefl a (mem_lnk.mp (hsub h)).1
        have hb : b ∉ t := fun h => G.loopless.irrefl b (mem_lnk.mp (hsub h)).2
        exact ⟨⟨fun ⟨h, _⟩ => ha h, fun x hx => Or.inr (Or.inr (mem_lnk.mp (hsub hx)))⟩, ha, hb⟩
    rw [hBa, hBb, hB0, card_cone_lnk G a b a (Or.inl rfl), card_cone_lnk G a b b (Or.inr rfl),
      ← lk_eq_filter]
    ring
  rw [← card_filter_add_card_filter_not (s := (sub G a b).cliqueFinset (k + 2))
    (fun s => none ∈ s), eB, eB', eA]
  rw [← card_filter_add_card_filter_not (s := G.cliqueFinset (k + 2))
    (fun t => a ∈ t ∧ b ∈ t), eAB]
  ring

/-- The link of the new edge `(none, some b)` is the old link of `ab`. -/
theorem lnk_sub (hab : G.Adj a b) : lnk (sub G a b) none (some b) = (lnk G a b).map
    Function.Embedding.some := by
  ext o
  rcases o with _ | y
  · simp [mem_lnk]
  · simp only [mem_lnk, sub_none_some, sub_some_some, mem_map, Function.Embedding.some_apply,
      Option.some.injEq, exists_eq_right]
    constructor
    · rintro ⟨h1, h2, -, h3⟩
      have hya : y ≠ a := by rintro rfl; simp at h3
      have hyb : y ≠ b := fun h => G.loopless.irrefl b (h ▸ h2)
      rcases h1 with h | h | h
      · exact absurd h hya
      · exact absurd h hyb
      · exact h
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr (Or.inr ⟨h1, h2⟩), h2, fun h => G.ne_of_adj hab h.1.symm,
        fun h => G.loopless.irrefl a (h.2 ▸ h1)⟩

theorem lk_sub (hab : G.Adj a b) (j : ℕ) : lk (sub G a b) none (some b) j = lk G a b j := by
  have hab' : a ≠ b := G.ne_of_adj hab
  unfold lk
  rw [lnk_sub G a b hab, powersetCard_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro σ hσ
  simp only [Function.comp_apply, mem_powersetCard] at hσ ⊢
  show (sub G a b).IsClique ((σ.map Function.Embedding.some : Finset (Option V)) :
    Set (Option V)) ↔ _
  rw [subClique_iff G a b hab', eraseNone_map_some]
  have ha : a ∉ σ := fun h => G.loopless.irrefl a (mem_lnk.mp (hσ.1 h)).1
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun ⟨h', _⟩ => ha h', by simp⟩

/-- Clique size bounds pass to an edge subdivision. -/
theorem sub_bound (hab : G.Adj a b) (D : ℕ)
    (hD : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ D) :
    ∀ s : Finset (Option V), (sub G a b).IsClique (s : Set (Option V)) → s.card ≤ D := by
  have hab' : a ≠ b := G.ne_of_adj hab
  intro s hs
  rw [subClique_iff G a b hab'] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  by_cases hn : none ∈ s
  · have hc : s.card = s.eraseNone.card + 1 := by
      rw [card_eraseNone_of_mem hn]
      have : 0 < s.card := card_pos.mpr ⟨none, hn⟩
      omega
    set t := s.eraseNone
    have hcl : G.IsClique ((insert a (insert b t) : Finset V) : Set V) := by
      rw [coe_insert, coe_insert, SimpleGraph.isClique_insert, SimpleGraph.isClique_insert]
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · intro x hx hbx
        rcases h3 hn x hx with h | h | h
        · rw [h]; exact hab.symm
        · exact absurd h.symm hbx
        · exact h.2
      · intro x hx hax
        rcases hx with h | h
        · rw [h]; exact hab
        · rcases h3 hn x h with h' | h' | h'
          · exact absurd h'.symm hax
          · rw [h']; exact hab
          · exact h'.1
    have := hD _ hcl
    have hle : t.card + 1 ≤ (insert a (insert b t)).card := by
      by_cases ha : a ∈ t
      · have hb : b ∉ t := fun hb => h2 ⟨ha, hb⟩
        calc t.card + 1 = (insert b t).card := (card_insert_of_notMem hb).symm
          _ ≤ _ := card_le_card (subset_insert _ _)
      · calc t.card + 1 = (insert a t).card := (card_insert_of_notMem ha).symm
          _ ≤ _ := card_le_card (insert_subset_insert _ (subset_insert _ _))
    omega
  · rw [← card_eraseNone_of_not_mem hn]
    exact hD _ h1

/-- A clique of maximal size `D` survives an edge subdivision. -/
theorem sub_exists (hab : G.Adj a b) (D : ℕ)
    (hD : ∃ s : Finset V, G.IsClique (s : Set V) ∧ s.card = D) :
    ∃ s : Finset (Option V), (sub G a b).IsClique (s : Set (Option V)) ∧ s.card = D := by
  have hab' : a ≠ b := G.ne_of_adj hab
  obtain ⟨s, hs, hcard⟩ := hD
  by_cases h : a ∈ s ∧ b ∈ s
  · refine ⟨insertNone (s.erase b), ?_, ?_⟩
    · rw [subClique_iff G a b hab', eraseNone_insertNone]
      refine ⟨hs.subset (by simp), fun ⟨_, hb⟩ => by simp at hb, fun _ x hx => ?_⟩
      have hxb := ne_of_mem_erase hx
      have hxs := mem_of_mem_erase hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (Or.inr ⟨hs (mem_coe.mpr h.1) (mem_coe.mpr hxs) (Ne.symm hxa),
          hs (mem_coe.mpr h.2) (mem_coe.mpr hxs) (Ne.symm hxb)⟩)
    · rw [card_insertNone, card_erase_of_mem h.2, hcard]
      have : 0 < D := hcard ▸ card_pos.mpr ⟨b, h.2⟩
      omega
  · refine ⟨s.map Function.Embedding.some, ?_, by rw [card_map, hcard]⟩
    rw [subClique_iff G a b hab', eraseNone_map_some]
    exact ⟨hs, h, by simp⟩

end SubCount

/-! ### Cliques of a join -/

theorem joinClique_iff (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset (V ⊕ W)) :
    (join G H).IsClique (s : Set (V ⊕ W)) ↔
      G.IsClique (s.toLeft : Set V) ∧ H.IsClique (s.toRight : Set W) := by
  constructor
  · intro h
    constructor
    · intro x hx y hy hxy
      have := h (show Sum.inl x ∈ (s : Set (V ⊕ W)) by simpa using hx)
        (show Sum.inl y ∈ (s : Set (V ⊕ W)) by simpa using hy) (by simpa using hxy)
      simpa using this
    · intro x hx y hy hxy
      have := h (show Sum.inr x ∈ (s : Set (V ⊕ W)) by simpa using hx)
        (show Sum.inr y ∈ (s : Set (V ⊕ W)) by simpa using hy) (by simpa using hxy)
      simpa using this
  · rintro ⟨h1, h2⟩ p hp q hq hpq
    rcases p with x | x <;> rcases q with y | y
    · exact h1 (show x ∈ (s.toLeft : Set V) by simpa using hp)
        (show y ∈ (s.toLeft : Set V) by simpa using hq) (by simpa using hpq)
    · trivial
    · trivial
    · exact h2 (show x ∈ (s.toRight : Set W) by simpa using hp)
        (show y ∈ (s.toRight : Set W) by simpa using hq) (by simpa using hpq)

theorem card_cliqueFinset_join (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (n : ℕ) :
    ((join G H).cliqueFinset n).card =
      ∑ p ∈ antidiagonal n, (G.cliqueFinset p.1).card * (H.cliqueFinset p.2).card := by
  simp_rw [← card_product]
  rw [← card_sigma]
  apply card_nbij'
    (fun s => (⟨(s.toLeft.card, s.toRight.card), (s.toLeft, s.toRight)⟩ :
      Σ _ : ℕ × ℕ, Finset V × Finset W))
    (fun x => x.2.1.disjSum x.2.2)
  · intro s hs
    rw [mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      joinClique_iff] at hs
    rw [mem_coe, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff]
    exact ⟨by rw [card_toLeft_add_card_toRight, hs.2], ⟨hs.1.1, rfl⟩, ⟨hs.1.2, rfl⟩⟩
  · intro x hx
    rw [mem_coe, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isNClique_iff] at hx
    rw [mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, joinClique_iff,
      toLeft_disjSum, toRight_disjSum, card_disjSum, hx.2.1.2, hx.2.2.2]
    exact ⟨⟨hx.2.1.1, hx.2.2.1⟩, hx.1⟩
  · intro s _
    exact toLeft_disjSum_toRight
  · intro x hx
    rw [mem_coe, mem_sigma, mem_product, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isNClique_iff] at hx
    obtain ⟨⟨i, j⟩, t₁, t₂⟩ := x
    simp only at hx
    simp only [toLeft_disjSum, toRight_disjSum, hx.2.1.2, hx.2.2.2]

end Counting

end OMA.S_mo_496440

namespace OMA.S_mo_496440

/-! ## Part D: assembly -/

section Assembly

open Finset Polynomial

/-- A graph whose clique complex is a `(D-1)`-dimensional flag sphere: every clique has at most
`D` vertices, some clique has `D` vertices, and the realization is homeomorphic to `S^{D-1}`. -/
def Good {V : Type*} [Fintype V] (D : ℕ) (G : SimpleGraph V) : Prop :=
  (∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ D) ∧
  (∃ s : Finset V, G.IsClique (s : Set V) ∧ s.card = D) ∧
  Nonempty (Real' G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)

theorem Good_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {D : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : Good D G) : Good D H := by
  obtain ⟨h1, ⟨s, hs, hc⟩, ⟨φ⟩⟩ := h
  refine ⟨?_, ⟨s.map e.toEquiv.toEmbedding, isClique_map_iso e hs, by rw [card_map, hc]⟩,
    ⟨(realIso e).symm.trans φ⟩⟩
  intro t ht
  have := h1 _ (isClique_map_iso e.symm ht)
  rwa [card_map] at this

theorem Good_sub {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) (h : Good D G) : Good D (sub G a b) := by
  obtain ⟨h1, h2, ⟨φ⟩⟩ := h
  exact ⟨sub_bound G a b hab D h1, sub_exists G a b hab D h2, ⟨(realSub G a b hab).symm.trans φ⟩⟩

theorem Good_cross (d : ℕ) : Good d (cross d) := by
  refine ⟨?_, ?_, ⟨realCross⟩⟩
  · intro s hs
    have hinj : Set.InjOn Prod.fst (s : Set (Fin d × Bool)) := by
      intro p hp q hq hpq
      by_contra hne
      exact (hs hp hq hne) hpq
    rw [← card_image_of_injOn hinj]
    calc (s.image Prod.fst).card ≤ (univ : Finset (Fin d)).card := card_le_univ _
      _ = d := by simp
  · refine ⟨univ.map ⟨fun i => (i, true), fun i j h => by simpa using h⟩, ?_, by simp⟩
    intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    show i ≠ j
    intro h
    exact hpq (by rw [h])

/-- Growing the first cycle of a join, one subdivision at a time. -/
theorem grow {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    {D : ℕ} (h4 : Good D (join (cyc 4) K)) : ∀ n, 4 ≤ n → Good D (join (cyc n) K) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h4
  | succ n hn ih =>
    have hadj : (join (cyc n) K).Adj (.inl ⟨n - 1, by omega⟩) (.inl ⟨0, by omega⟩) := by
      show (cyc n).Adj _ _
      refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
      · intro h
        have := congrArg Fin.val h
        simp only at this
        omega
      · show n - 1 + 1 = n
        omega
    have h1 := Good_sub _ _ _ hadj ih
    have h2 := Good_iso (isoSubJoin (cyc n) K ⟨n - 1, by omega⟩ ⟨0, by omega⟩) h1
    exact Good_iso (joinCongr (isoCycSub n hn) (SimpleGraph.Iso.refl)) h2

abbrev C42 := cyc 42
abbrev J := join C42 (join C42 C42)

theorem Good_J : Good 6 J := by
  have h0 : Good 6 (join (cyc 4) (join (cyc 4) (cyc 4))) := Good_iso isoCross (Good_cross 6)
  have h1 : Good 6 (join C42 (join (cyc 4) (cyc 4))) := grow _ h0 42 (by norm_num)
  have h2 : Good 6 (join (cyc 4) (join C42 (cyc 4))) := Good_iso (joinSwap _ _ _) h1
  have h3 : Good 6 (join C42 (join C42 (cyc 4))) := grow _ h2 42 (by norm_num)
  have h4 : Good 6 (join C42 (join (cyc 4) C42)) :=
    Good_iso (joinCongr SimpleGraph.Iso.refl (joinComm _ _)) h3
  have h5 : Good 6 (join (cyc 4) (join C42 C42)) := Good_iso (joinSwap _ _ _) h4
  exact grow _ h5 42 (by norm_num)

/-! ### Counts -/

theorem cyc_c2 : (C42.cliqueFinset 2).card = 42 := by
  rw [card_cliqueFinset_eq_powersetCard]; decide +kernel

theorem cyc_c3 : (C42.cliqueFinset 3).card = 0 := by
  rw [card_cliqueFinset_eq_powersetCard]; decide +kernel

theorem join_counts {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((join G H).cliqueFinset 1).card = (G.cliqueFinset 0).card * (H.cliqueFinset 1).card +
        (G.cliqueFinset 1).card * (H.cliqueFinset 0).card ∧
    ((join G H).cliqueFinset 2).card = (G.cliqueFinset 0).card * (H.cliqueFinset 2).card +
        (G.cliqueFinset 1).card * (H.cliqueFinset 1).card +
        (G.cliqueFinset 2).card * (H.cliqueFinset 0).card ∧
    ((join G H).cliqueFinset 3).card = (G.cliqueFinset 0).card * (H.cliqueFinset 3).card +
        (G.cliqueFinset 1).card * (H.cliqueFinset 2).card +
        (G.cliqueFinset 2).card * (H.cliqueFinset 1).card +
        (G.cliqueFinset 3).card * (H.cliqueFinset 0).card := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [card_cliqueFinset_join, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]

theorem K_counts : ((join C42 C42).cliqueFinset 1).card = 84 ∧
    ((join C42 C42).cliqueFinset 2).card = 1848 ∧
    ((join C42 C42).cliqueFinset 3).card = 3528 := by
  obtain ⟨h1, h2, h3⟩ := join_counts C42 C42
  have e0 := card_cliqueFinset_zero C42
  have e1 : (C42.cliqueFinset 1).card = 42 := by rw [card_cliqueFinset_one]; simp
  rw [h1, h2, h3, e0, e1, cyc_c2, cyc_c3]
  norm_num

theorem J_counts : (J.cliqueFinset 1).card = 126 ∧ (J.cliqueFinset 2).card = 5418 ∧
    (J.cliqueFinset 3).card = 84672 := by
  obtain ⟨h1, h2, h3⟩ := join_counts C42 (join C42 C42)
  obtain ⟨k1, k2, k3⟩ := K_counts
  have e0 := card_cliqueFinset_zero C42
  have f0 := card_cliqueFinset_zero (join C42 C42)
  have e1 : (C42.cliqueFinset 1).card = 42 := by rw [card_cliqueFinset_one]; simp
  rw [h1, h2, h3, e0, e1, cyc_c2, cyc_c3, k1, k2, k3, f0]
  norm_num

/-! ### The special subdivision and the repeated subdivisions -/

abbrev c1 : Fin 42 ⊕ (Fin 42 ⊕ Fin 42) := .inl 0
abbrev c2 : Fin 42 ⊕ (Fin 42 ⊕ Fin 42) := .inr (.inl 0)
abbrev c3 : Fin 42 ⊕ (Fin 42 ⊕ Fin 42) := .inr (.inr 0)
abbrev G5 := sub J c1 c2

theorem lkJ1 : lk J c1 c2 1 = 46 := by decide +kernel
theorem lkJ2 : lk J c1 c2 2 = 214 := by decide +kernel
theorem adjG5 : G5.Adj none (some c3) := by decide +kernel
theorem lkG51 : lk G5 none (some c3) 1 = 8 := by decide +kernel
theorem lkG52 : lk G5 none (some c3) 2 = 24 := by decide +kernel

/-- The effect of one edge subdivision on the numbers of 1-, 2- and 3-cliques. -/
theorem step_counts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) :
    ((sub G a b).cliqueFinset 1).card = (G.cliqueFinset 1).card + 1 ∧
    ((sub G a b).cliqueFinset 2).card = (G.cliqueFinset 2).card + lk G a b 1 + 1 ∧
    ((sub G a b).cliqueFinset 3).card = (G.cliqueFinset 3).card + lk G a b 2 + lk G a b 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_cliqueFinset_one, card_cliqueFinset_one, Fintype.card_option]
  · have := card_sub G a b hab 0
    rw [lk_zero] at this
    exact this
  · exact card_sub G a b hab 1

theorem G5_counts : (G5.cliqueFinset 1).card = 127 ∧ (G5.cliqueFinset 2).card = 5465 ∧
    (G5.cliqueFinset 3).card = 84932 := by
  obtain ⟨h1, h2, h3⟩ := step_counts J c1 c2 (by simp)
  obtain ⟨j1, j2, j3⟩ := J_counts
  rw [h1, h2, h3, j1, j2, j3, lkJ1, lkJ2]
  norm_num

theorem repeat_sub (D l1 l2 : ℕ) : ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V), G.Adj a b → Good D G →
    lk G a b 1 = l1 → lk G a b 2 = l2 →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (_ : DecidableRel H.Adj), Good D H ∧
      (H.cliqueFinset 1).card = (G.cliqueFinset 1).card + k ∧
      (H.cliqueFinset 2).card = (G.cliqueFinset 2).card + k * (l1 + 1) ∧
      (H.cliqueFinset 3).card = (G.cliqueFinset 3).card + k * (l2 + l1) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G _ a b _ hG _ _
    exact ⟨V, inferInstance, inferInstance, G, inferInstance, hG, by simp, by simp, by simp⟩
  | succ k ih =>
    intro V _ _ G _ a b hab hG hl1 hl2
    have hadj : (sub G a b).Adj none (some b) := by simp
    obtain ⟨W, iW, dW, H, dH, hH, e1, e2, e3⟩ :=
      ih (sub G a b) none (some b) hadj (Good_sub G a b hab hG)
        (by rw [lk_sub G a b hab, hl1]) (by rw [lk_sub G a b hab, hl2])
    obtain ⟨s1, s2, s3⟩ := step_counts G a b hab
    refine ⟨W, iW, dW, H, dH, hH, ?_, ?_, ?_⟩
    · rw [e1, s1]; ring
    · rw [e2, s2, hl1]; ring
    · rw [e3, s3, hl1, hl2]; ring

theorem final_exists : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (_ : DecidableRel H.Adj), Good 6 H ∧
      (H.cliqueFinset 1).card = 1044 ∧ (H.cliqueFinset 2).card = 13718 ∧
      (H.cliqueFinset 3).card = 114276 := by
  have hG5 : Good 6 G5 := Good_sub J c1 c2 (by simp) Good_J
  obtain ⟨W, iW, dW, H, dH, hH, e1, e2, e3⟩ :=
    repeat_sub 6 8 24 917 G5 none (some c3) adjG5 hG5 lkG51 lkG52
  obtain ⟨g1, g2, g3⟩ := G5_counts
  refine ⟨W, iW, dW, H, dH, hH, ?_, ?_, ?_⟩
  · rw [e1, g1]
  · rw [e2, g2]
  · rw [e3, g3]

/-! ### The `h`-polynomial -/

theorem coeff_one_sub_X_pow (m k : ℕ) :
    ((1 - X : ℤ[X]) ^ m).coeff k = (-1) ^ k * (m.choose k : ℤ) := by
  induction m generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, pow_succ]
      push_cast
      ring

theorem coeff_term (f : ℤ) (j m i : ℕ) :
    (C f * X ^ j * (1 - X : ℤ[X]) ^ m).coeff i =
      if j ≤ i then f * ((-1) ^ (i - j) * (m.choose (i - j) : ℤ)) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_sub_X_pow]
  split_ifs <;> simp

theorem card_clique_inst {n : ℕ} (G : SimpleGraph (Fin n)) (i₁ i₂ : DecidableRel G.Adj)
    (k : ℕ) : (@SimpleGraph.cliqueFinset _ G _ _ i₁ k).card =
      (@SimpleGraph.cliqueFinset _ G _ _ i₂ k).card := by
  rw [Subsingleton.elim i₁ i₂]

theorem hPoly_coeff_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : ℕ) :
    (hPoly G 6).coeff i = ∑ j ∈ Finset.range 7, (if j ≤ i then
      ((G.cliqueFinset j).card : ℤ) * ((-1) ^ (i - j) * ((6 - j).choose (i - j) : ℤ)) else 0) := by
  unfold hPoly
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_term, card_clique_inst G _ ‹_› j]

theorem hPoly_coeffs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (hPoly G 6).coeff 1 = ((G.cliqueFinset 1).card : ℤ) - 6 ∧
    (hPoly G 6).coeff 2 = ((G.cliqueFinset 2).card : ℤ) - 5 * (G.cliqueFinset 1).card + 15 ∧
    (hPoly G 6).coeff 3 = ((G.cliqueFinset 3).card : ℤ) - 4 * (G.cliqueFinset 2).card +
      10 * (G.cliqueFinset 1).card - 20 := by
  have h0 := card_cliqueFinset_zero G
  refine ⟨?_, ?_, ?_⟩ <;> rw [hPoly_coeff_eq] <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0] <;> norm_num [Nat.choose] <;>
    ring

theorem main_proof :
    ∃ (d n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) → s.card ≤ d) ∧
      (∃ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) ∧ s.card = d) ∧
      Nonempty (Realization G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ¬ ∀ i : ℕ, 1 ≤ i → i < d →
          (hPoly G d).coeff (i - 1) * (hPoly G d).coeff (i + 1) ≤ (hPoly G d).coeff i ^ 2 := by
  classical
  obtain ⟨W, iW, dW, H, dH, hH, e1, e2, e3⟩ := final_exists
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have iso : H ≃g G' := SimpleGraph.Iso.map e H
  obtain ⟨g1, g2, g3⟩ := Good_iso iso hH
  refine ⟨6, Fintype.card W, G', g1, g2, g3, ?_⟩
  intro hlc
  have h := hlc 2 (by norm_num) (by norm_num)
  obtain ⟨c1', c2', c3'⟩ := hPoly_coeffs G'
  have f1 : (G'.cliqueFinset 1).card = 1044 := by rw [← card_cliqueFinset_iso iso, e1]
  have f2 : (G'.cliqueFinset 2).card = 13718 := by rw [← card_cliqueFinset_iso iso, e2]
  have f3 : (G'.cliqueFinset 3).card = 114276 := by rw [← card_cliqueFinset_iso iso, e3]
  rw [f1] at c1'
  rw [f1, f2] at c2'
  rw [f1, f2, f3] at c3'
  norm_num at h
  rw [c1', c2', c3'] at h
  norm_num at h

end Assembly

end OMA.S_mo_496440

theorem OMA.solution : type_of% @OMA.S_mo_496440.main := OMA.S_mo_496440.main_proof
