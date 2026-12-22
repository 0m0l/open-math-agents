import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1

-- Credit: @longvvy

/-!
A cut argument for digraphs without a pair supporting two different
two-step paths in each direction. Enlarge the out-neighbourhood of a
vertex by all its non-neighbours with at most one two-step path back.
In the reverse digraph these cuts are given by the transpose relation.

As in the parent reduction, compare exits from the forward cuts to
missing pairs across the reverse cuts. Each ordinary exit gives two
distinct missing pairs. The choice of cuts lets us cover the remaining
exits by counting both directions of each non-edge together.
-/

namespace OMA.ThinCuts

open Finset OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open scoped Classical

variable {V : Type}

noncomputable section

def tick (P : Prop) : ℕ := if P then 1 else 0

lemma tick_of {P : Prop} (h : P) : tick P = 1 := if_pos h
lemma tick_not {P : Prop} (h : ¬ P) : tick P = 0 := if_neg h

variable (S : Finset V) (R : V → V → Prop)

def Gap (x y : V) : Prop := x ≠ y ∧ ¬ R x y ∧ ¬ R y x

lemma Gap.rev {x y : V} (h : Gap R x y) : Gap R y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

def middle (x y : V) : ℕ := (S.filter fun t => R x t ∧ R t y).card

def Thin : Prop := ∀ x ∈ S, ∀ y ∈ S, middle S R x y ≤ 1 ∨ middle S R y x ≤ 1

def Side (x y : V) : Prop :=
  R x y ∨ (Gap R x y ∧ middle S R y x ≤ 1)

lemma middle_flip (x y : V) : middle S (flip R) x y = middle S R y x := by
  unfold middle
  congr 1
  apply filter_congr
  intro t _
  exact and_comm

lemma side_flip (x y : V) : Side S (flip R) x y ↔ Side S R y x := by
  rw [Side, Side, middle_flip]
  simp only [flip, Gap, ne_comm (a := x) (b := y), and_comm (a := ¬ R y x) (b := ¬ R x y)]

lemma side_irrefl (asym : ∀ x y, R x y → ¬ R y x) (x : V) : ¬ Side S R x x := by
  rintro (h | h)
  · exact asym x x h h
  · exact h.1.1 rfl

lemma side_back (asym : ∀ x y, R x y → ¬ R y x) {x y : V} (h : R x y) :
    ¬ Side S R y x := by
  rintro (e | e)
  · exact asym x y h e
  · exact e.1.2.2 h

def Exits (a b c : V) : Prop := Side S R a b ∧ ¬ Side S R a c ∧ R b c

def Missing (a b c : V) : Prop := Side S R a b ∧ ¬ Side S R a c ∧ Gap R b c

/-- The ordinary exits, where both endpoints are non-neighbours of the centre. -/
def Ordinary (a b c : V) : Prop := Exits S R a b c ∧ Gap R a b ∧ Gap R a c

/-- A path directed from the centre to a non-neighbour outside its cut. -/
def Short (a b t : V) : Prop := Gap R a b ∧ ¬ Side S R a b ∧ R a t ∧ R t b

/-- A path back to the centre from a non-neighbour inside its cut. -/
def Back (a b t : V) : Prop := Gap R a b ∧ Side S R a b ∧ R b t ∧ R t a

/-- Two sources of missing pairs not already used by ordinary exits. -/
def Via (a b t : V) : Prop := Gap R a b ∧ R a t ∧ R t b

def EndAt (a b t : V) : Prop := Gap R a b ∧ Side S R a b ∧ t = b

lemma split_exit (asym : ∀ x y, R x y → ¬ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬ R z x) (a b c : V) :
    tick (Exits S R a b c) ≤
      tick (Ordinary S R a b c) + tick (Short S R a c b) + tick (Back S R a b c) := by
  by_cases h : Exits S R a b c
  · rw [tick_of h]
    obtain ⟨hab, hout, hbc⟩ := h
    have nac : ¬ R a c := fun e => hout (.inl e)
    rcases hab with e | e
    · have g : Gap R a c := ⟨fun he => asym a b e (he.symm ▸ hbc), nac, tri a b c e hbc⟩
      rw [tick_of (show Short S R a c b from ⟨g, hout, e, hbc⟩)]
      omega
    · by_cases hca : R c a
      · rw [tick_of (show Back S R a b c from ⟨e.1, .inr e, hbc, hca⟩)]
        omega
      · have g : Gap R a c := ⟨fun he => e.1.2.2 (he.symm ▸ hbc), nac, hca⟩
        rw [tick_of (show Ordinary S R a b c from ⟨⟨.inr e, hout, hbc⟩, e.1, g⟩)]
        omega
  · rw [tick_not h]
    exact Nat.zero_le _

/-- The two permutations of ordinary exits use disjoint parts of the reverse
cut. The last two terms count additional missing pairs witnessed
by a two-step path or by taking the centre itself as the second endpoint. -/
lemma missing_lower (asym : ∀ x y, R x y → ¬ R y x) (t a b : V) :
    tick (Ordinary S R b a t) + tick (Ordinary S R a t b) +
      tick (Via R a b t) + tick (EndAt S R a b t) ≤ tick (Missing S (flip R) t a b) := by
  have pay (x : Side S R a t) (y : ¬ Side S R b t) (z : Gap R a b) :
      tick (Missing S (flip R) t a b) = 1 :=
    tick_of ⟨(side_flip S R t a).mpr x, mt (side_flip S R t b).mp y,
      z.1, z.2.2, z.2.1⟩
  by_cases h : Ordinary S R b a t
  · rw [pay (.inl h.1.2.2) h.1.2.1 (Gap.rev R h.2.1), tick_of h,
        tick_not (show ¬ Ordinary S R a t b from fun k => k.2.1.2.1 h.1.2.2),
        tick_not (show ¬ Via R a b t from fun k => h.2.2.2.2 k.2.2),
        tick_not (show ¬ EndAt S R a b t from fun k => h.2.2.1 k.2.2.symm)]
  rw [tick_not h]
  by_cases k : Ordinary S R a t b
  · rw [pay k.1.1 (side_back S R asym k.1.2.2) k.2.2, tick_of k,
        tick_not (show ¬ Via R a b t from fun l => k.2.1.2.1 l.2.1),
        tick_not (show ¬ EndAt S R a b t from fun l => k.1.2.1 l.2.1)]
  rw [tick_not k]
  by_cases m : Via R a b t
  · have hne : t ≠ b := by
      rintro rfl
      exact asym _ _ m.2.2 m.2.2
    rw [pay (.inl m.2.1) (side_back S R asym m.2.2) m.1, tick_of m,
        tick_not (show ¬ EndAt S R a b t from fun l => hne l.2.2)]
  rw [tick_not m]
  by_cases n : EndAt S R a b t
  · obtain ⟨g, e, rfl⟩ := n
    rw [pay e (side_irrefl S R asym _) g, tick_of (show EndAt S R a t t from ⟨g, e, rfl⟩)]
  rw [tick_not n]
  exact Nat.zero_le _

def need (a b : V) : ℕ :=
  (∑ t ∈ S, tick (Short S R a b t)) + ∑ t ∈ S, tick (Back S R a b t)

def supply (a b : V) : ℕ :=
  (∑ t ∈ S, tick (Via R a b t)) + ∑ t ∈ S, tick (EndAt S R a b t)

lemma counts {a b : V} (hb : b ∈ S) (g : Gap R a b) :
    need S R a b = (if middle S R b a ≤ 1 then middle S R b a else middle S R a b) ∧
    supply S R a b = middle S R a b + (if middle S R b a ≤ 1 then 1 else 0) := by
  by_cases h : middle S R b a ≤ 1
  · have side : Side S R a b := .inr ⟨g,h⟩
    rw [if_pos h, if_pos h]
    simp [need, supply, Short, Back, Via, EndAt, side, g, tick, middle, hb]
  · have side : ¬ Side S R a b := fun e => h ((e.resolve_left g.2.1).2)
    rw [if_neg h, if_neg h]
    simp [need, supply, Short, Back, Via, EndAt, side, g, tick, middle]

/-- Let the numbers of paths be r and s. If both are at most one, the
inequality reduces to 2(r+s) ≤ r+s+2. If r ≥ 2 and s ≤ 1, it reduces
to 4s ≤ r+s+1. The third case follows by interchanging r and s. -/
lemma balance (thin : Thin S R) (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) :
    2 * (need S R a b + need S R b a) ≤ supply S R a b + supply S R b a := by
  by_cases g : Gap R a b
  · obtain ⟨n, s⟩ := counts S R hb g
    obtain ⟨n', s'⟩ := counts S R ha (Gap.rev R g)
    rw [n, s, n', s']
    have := thin a ha b hb
    split_ifs <;> omega
  · have g' : ¬ Gap R b a := fun k => g (Gap.rev R k)
    simp [need, supply, Short, Back, Via, EndAt, g, g', tick]

def total (P : V → V → V → Prop) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, tick (P x y z)

lemma swap_front (P : V → V → V → Prop) :
    total S (fun x y z => P y x z) = total S P := by
  unfold total
  rw [sum_comm]

lemma swap_last (P : V → V → V → Prop) :
    total S (fun x y z => P x z y) = total S P := by
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

lemma cycle_left (P : V → V → V → Prop) :
    total S (fun x y z => P y z x) = total S P :=
  (swap_front S (fun x y z => P x z y)).trans (swap_last S P)

lemma reverse_triple (P : V → V → V → Prop) :
    total S (fun x y z => P z y x) = total S P :=
  (swap_last S (fun x y z => P y z x)).trans (cycle_left S P)

lemma budget (thin : Thin S R) :
    2 * (total S (Short S R) + total S (Back S R)) ≤
      total S (Via R) + total S (EndAt S R) := by
  have h : (∑ a ∈ S, ∑ b ∈ S, 2 * (need S R a b + need S R b a)) ≤
      ∑ a ∈ S, ∑ b ∈ S, (supply S R a b + supply S R b a) :=
    sum_le_sum fun a ha => sum_le_sum fun b hb => balance S R thin a ha b hb
  simp only [← mul_sum, sum_add_distrib] at h
  have sym (f : V → V → ℕ) : (∑ x ∈ S, ∑ y ∈ S, f y x) = ∑ x ∈ S, ∑ y ∈ S, f x y :=
    sum_comm
  rw [sym (need S R), sym (supply S R)] at h
  simp only [need, supply, sum_add_distrib] at h
  unfold total
  omega

/-- Two missing pairs per exit, on summing over the reverse cuts. -/
lemma charge (asym : ∀ x y, R x y → ¬ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬ R z x) (thin : Thin S R) :
    2 * total S (Exits S R) ≤ total S (Missing S (flip R)) := by
  have out : total S (Exits S R) ≤ total S (Ordinary S R) +
      total S (fun a b c => Short S R a c b) + total S (Back S R) := by
    unfold total
    simp only [← sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      sum_le_sum fun z _ => split_exit S R asym tri x y z
  rw [swap_last S (Short S R)] at out
  have inc : total S (fun t a b => Ordinary S R b a t) +
      total S (fun t a b => Ordinary S R a t b) +
      total S (fun t a b => Via R a b t) + total S (fun t a b => EndAt S R a b t) ≤
      total S (Missing S (flip R)) := by
    unfold total
    simp only [← sum_add_distrib]
    exact sum_le_sum fun t _ => sum_le_sum fun a _ =>
      sum_le_sum fun b _ => missing_lower S R asym t a b
  rw [reverse_triple S (Ordinary S R), swap_front S (Ordinary S R),
    cycle_left S (Via R), cycle_left S (EndAt S R)] at inc
  have := budget S R thin
  omega

def edges (A B : Finset V) (P : V → V → Prop) : ℕ :=
  ((A ×ˢ B).filter fun p => P p.1 p.2).card

lemma edges_eq (A B : Finset V) (P : V → V → Prop)
    [d : DecidablePred (fun p : V × V => P p.1 p.2)] :
    edges A B P = (@Finset.filter _ (fun p : V × V => P p.1 p.2) d (A ×ˢ B)).card := by
  have e : d = fun p : V × V => Classical.propDecidable (P p.1 p.2) := Subsingleton.elim _ _
  subst d
  rfl

lemma edges_sum (A B : Finset V) (P : V → V → Prop) :
    edges A B P = ∑ x ∈ A, ∑ y ∈ B, tick (P x y) := by
  rw [← sum_product' A B (fun x y => tick (P x y))]
  unfold tick edges
  simp only [sum_boole, Nat.cast_id]

lemma edges_flip (A B : Finset V) (P : V → V → Prop) :
    edges A B (flip P) = edges B A P := by
  rw [edges_sum, edges_sum, sum_comm]
  rfl

variable [DecidableEq V]

lemma across (Q : V → Prop) (P : V → V → Prop) :
    (∑ b ∈ S, ∑ c ∈ S, tick (Q b ∧ ¬ Q c ∧ P b c)) =
      edges (S.filter Q) (S \ S.filter Q) P := by
  rw [edges_sum, show S \ S.filter Q = S.filter (fun c => ¬ Q c) by
    ext c
    simp only [mem_sdiff, mem_filter]
    tauto]
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases h : Q b
  · rw [if_pos h, sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases k : Q c <;> simp [tick, h, k]
  · simp [tick,h]

def Strict : Prop := ∀ A : Finset V, A.Nonempty → A ⊂ S →
  edges A (S \ A) (Gap R) < 2 * min (edges A (S \ A) R) (edges (S \ A) A R)

lemma strict_flip (cut : Strict S R) : Strict S (flip R) := by
  intro A ha hsub
  have e : Gap (flip R) = Gap R := by
    funext u v
    apply propext
    exact and_congr_right fun _ => and_comm
  rw [e, edges_flip, edges_flip, min_comm]
  exact cut A ha hsub

lemma strict_sum (asym : ∀ x y, R x y → ¬ R y x)
    (arc : ∃ x ∈ S, ∃ y ∈ S, R x y) (cut : Strict S R) :
    total S (Missing S R) < 2 * total S (Exits S R) := by
  let A (v : V) := S.filter (Side S R v)
  have step (v : V) (hv : v ∈ S) (hne : (A v).Nonempty) :
      edges (A v) (S \ A v) (Gap R) < 2 * edges (A v) (S \ A v) R := by
    have hs : A v ⊂ S := ⟨filter_subset _ _, fun h => side_irrefl S R asym v
      (mem_filter.mp (h hv)).2⟩
    exact (cut _ hne hs).trans_le (Nat.mul_le_mul_left _ (min_le_left _ _))
  unfold total Missing Exits
  simp only [across, mul_sum]
  apply sum_lt_sum
  · intro v hv
    by_cases h : (A v).Nonempty
    · exact (step v hv h).le
    · have e : S.filter (Side S R v) = ∅ := not_nonempty_iff_eq_empty.mp h
      simp [e, edges]
  · obtain ⟨x,hx,y,hy,e⟩ := arc
    exact ⟨x, hx, step x hx ⟨y, mem_filter.mpr ⟨hy, .inl e⟩⟩⟩

theorem impossible (asym : ∀ x y, R x y → ¬ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬ R z x)
    (arc : ∃ x ∈ S, ∃ y ∈ S, R x y) (cut : Strict S R) (thin : Thin S R) : False := by
  have ar : ∀ x y, flip R x y → ¬ flip R y x := fun x y => asym y x
  have tr : ∀ x y z, flip R x y → flip R y z → ¬ flip R z x :=
    fun x y z h k => tri z y x k h
  have er : ∃ x ∈ S, ∃ y ∈ S, flip R x y := by
    obtain ⟨x, hx, y, hy, e⟩ := arc
    exact ⟨y, hy, x, hx, e⟩
  have hr : Thin S (flip R) := by
    intro x hx y hy
    rw [middle_flip, middle_flip]
    exact thin y hy x hx
  have f := (strict_sum S R asym arc cut).trans_le (charge S R asym tri thin)
  have g := (strict_sum S (flip R) ar er (strict_flip S R cut)).trans_le
    (charge S (flip R) ar tr hr)
  exact (lt_irrefl _) (f.trans g)

end

/-- Extract just the orientation and triangle conditions needed for the cuts. -/
lemma no_short (G : Digraph V)
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    (∀ x y, G.Adj x y → ¬ G.Adj y x) ∧
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) := by
  have ne {x y : V} (e : G.Adj x y) : x ≠ y := by
    rintro rfl
    exact h 1 (fun _ => x) (by decide) ⟨by decide, Function.injective_of_subsingleton _, fun _ => e⟩
  constructor
  · intro x y xy yx
    refine h 2 ![x,y] (by decide) ⟨by decide, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ne xy, ne yx]
    · intro i
      fin_cases i
      · exact xy
      · exact yx
  · intro x y z xy yz zx
    refine h 3 ![x,y,z] (by decide) ⟨by decide, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ne xy, ne yz, ne zx, (ne xy).symm, (ne yz).symm, (ne zx).symm]
    · intro i
      fin_cases i
      · exact xy
      · exact yz
      · exact zx

end OMA.ThinCuts

open OMA.ThinCuts Finset

theorem OMA.solution :
    OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1.H1 := by
  intro V _ _ G dec hs S cut _ excess single
  classical
  obtain ⟨asym, tri⟩ := no_short G hs
  have arc : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
    obtain ⟨⟨⟨a,b⟩,t⟩, h⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) excess)
    obtain ⟨hmem, e, _⟩ := mem_filter.mp h
    obtain ⟨hd,ht⟩ := mem_product.mp hmem
    exact ⟨b, (mem_product.mp (mem_filter.mp hd).1).2, t, ht, e⟩
  have eq : dec = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst dec
  have thin : Thin S G.Adj := by
    intro x hx y hy
    unfold middle
    by_contra! bad
    exact single ⟨x,hx,y,hy,bad.1,bad.2⟩
  have strict : Strict S G.Adj := by
    intro A ha hsub
    have eg : edges A (S \ A) (Gap G.Adj) =
        ((A ×ˢ (S \ A)).filter fun p =>
          p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1).card := by
      exact @edges_eq V A (S \ A)
        (fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x) _
    rw [eg]
    exact cut A ha hsub
  exact (impossible S G.Adj asym tri arc strict thin).elim
