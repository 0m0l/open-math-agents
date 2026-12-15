import OMAReductions.R_arxiv_2007_00182_R1

-- Credit: @qixingyiguan
open SimpleGraph

namespace CyclePotential

variable {V : Type} {G : SimpleGraph V} {A : Type} [AddCommGroup A]
    (d : V → V → A) {x y z : V}

def weight (p : G.Walk x y) : A :=
  ∑ i ∈ Finset.range p.length, d (p.getVert i) (p.getVert (i + 1))

lemma zero_walk (x : V) : weight d (Walk.nil : G.Walk x x) = 0 := by
  simp [weight]

lemma step (h : G.Adj x y) (p : G.Walk y z) :
    weight d (.cons h p) = d x y + weight d p := by
  unfold weight
  rw [Walk.length_cons, Finset.sum_range_succ']
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero, Nat.zero_add]
  exact add_comm _ _

lemma join (p : G.Walk x y) (q : G.Walk y z) :
    weight d (p.append q) = weight d p + weight d q := by
  induction p with
  | nil => rw [Walk.nil_append, zero_walk, zero_add]
  | cons h p ih => rw [Walk.cons_append, step, step, ih, add_assoc]

/-- Excise a nonempty closed subwalk of the tail. Both pieces are shorter. -/
lemma closed (anti : ∀ u v, G.Adj u v → d u v = -d v u)
    (cycles : ∀ u (p : G.Walk u u), p.IsCycle → weight d p = 0)
    (x : V) (w : G.Walk x x) : weight d w = 0 := by
  suffices aux : ∀ n : ℕ, ∀ v (p : G.Walk v v), p.length < n → weight d p = 0 from
    aux _ x w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro v p h; omega
  | succ n ih =>
    intro v p hl
    cases p with
    | nil => exact zero_walk d v
    | @cons _ u _ h q =>
      rw [Walk.length_cons] at hl
      by_cases short : q.length ≤ 1
      · have e : q = Walk.cons h.symm .nil :=
          Walk.eq_of_length_le_one short (by simp)
        rw [e, step, step, zero_walk, add_zero, anti _ _ h, neg_add_cancel]
      by_cases simple : q.IsPath
      · apply cycles
        apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        exact ⟨by rw [Walk.tail_cons]; exact (Walk.isPath_copy q (Walk.getVert_zero q).symm rfl).mpr simple,
          by rw [Walk.length_cons]; omega⟩
      rw [Walk.isPath_iff_isSubwalk_imp_nil] at simple
      push Not at simple
      obtain ⟨a, loop, ⟨l, r, rfl⟩, hn⟩ := simple
      have pos := Walk.not_nil_iff_lt_length.mp hn
      simp only [Walk.length_append] at hl
      have hloop := ih a loop (by omega)
      have hrest := ih v (.cons h (l.append r)) (by
        rw [Walk.length_cons, Walk.length_append]; omega)
      rw [step, join, join, hloop, add_zero]
      rwa [step, join] at hrest

end CyclePotential

open CyclePotential in
theorem OMA.solution : OMA.R_arxiv_2007_00182_R1.H2 := by
  classical
  intro m V _ G d anti cycles
  have roots : ∀ c : G.ConnectedComponent, ∃ v, G.connectedComponentMk v = c := by
    intro c
    exact ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  choose root hr using roots
  let r (x : V) := root (G.connectedComponentMk x)
  have reach (x : V) : G.Reachable x (r x) :=
    ConnectedComponent.exact (hr (G.connectedComponentMk x)).symm
  let val (x z : V) := if h : G.Reachable x z then
      weight d (Classical.choice (show Nonempty (G.Walk x z) from h)) else 0
  refine ⟨fun x => val x (r x), ?_⟩
  intro x y h
  have e : r x = r y := congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj h)
  have hx : G.Reachable x (r y) := e ▸ reach x
  have hy := reach y
  change val x (r x) - val y (r y) = d x y
  rw [e]
  dsimp only [val]
  rw [dif_pos hx, dif_pos hy]
  let p : G.Walk x (r y) := Classical.choice hx
  let q : G.Walk y (r y) := Classical.choice hy
  change weight d p - weight d q = d x y
  have h₁ := closed d (G := G) anti cycles x (p.append p.reverse)
  have h₂ := closed d (G := G) anti cycles x ((Walk.cons h q).append p.reverse)
  rw [join] at h₁
  rw [join, step] at h₂
  exact sub_eq_iff_eq_add.mpr (add_right_cancel (h₁.trans h₂.symm))
