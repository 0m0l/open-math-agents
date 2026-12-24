import FormalConjectures.Wikipedia.SidorenkoConjecture
import Mathlib

/-
Proof of `SidorenkoConjecture.sidorenko_conjecture_graphon` (Sidorenko's conjecture fails for
graphons): a bipartite H and a graphon W with t(H,W) < t(K₂,W)^{e(H)}.

Counterexample: Ruonan Li and Chuandong Xu, Counterexamples to the KNRS Conjecture from
Subdivisions of K₄ (Hexagon 2612.01621, 13 December 2026). The graph H(3,4,5) is the tetrahedron
with its three pairs of opposite edges replaced by paths of lengths 3, 4, 5 (22 vertices,
24 edges, bipartite); a finite completely positive Markov kernel P = B Bᵀ has
t(H,P) < 1 = (∫P)^24, and the step graphon W = p·P (p small) gives t(H,W) < p^24 = t(K₂,W)^24.

Adapted from the Lean 4 formalization by Ruonan Li and Chuandong Xu,
https://github.com/Yazum/knrs-counterexamples
(commit 8040d1b0888d44f3245d10b0447358fd2f624605), licensed under the Apache License,
Version 2.0. You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License.

Modifications (2026-12-21): combined the 122 modules needed for `HG.KNRS.Tetra.strict_kernel`
and `HG.KNRS.Deficit` into this single file (each module wrapped in its own `section`),
removed axiom-printing commands, replaced local notations by their expansions, ported to the pinned Lean/Mathlib (small proof repairs,
mostly `simpa` fallbacks and the `BilinForm.IsSymm` API), and added the final adapter that
transfers the finite kernel to a step graphon on [0,1] and matches the statement.
-/


-- ===== module Support.Sampling.FiniteGraphProfiles =====
section

/-!
# Homomorphism counts and densities of finite ordinary graphs

The count is the cardinality of Mathlib's graph-homomorphism type. The
density divides by the number of all vertex assignments. Hosts are unweighted simple graphs.
-/

open scoped Classical BigOperators

namespace KNRSCounts

variable {V V' W W' U : Type*}

/-- The number of graph homomorphisms; used below for finite vertex types. -/
noncomputable def homCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F →g G)

/-- The fraction of all vertex assignments that are homomorphisms.
For an empty host this uses real division by zero; its boundary values
are recorded explicitly below. -/
noncomputable def homDensity (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

/-- Graph homomorphisms are exactly adjacency-preserving vertex assignments. -/
def homEquivAssignments (F : SimpleGraph V) (G : SimpleGraph W) :
    (F →g G) ≃ {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)} where
  toFun f := ⟨f, fun _ _ h => f.map_adj h⟩
  invFun f := ⟨f.1, fun h => f.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Finite

variable [Fintype V] [Fintype W]

theorem homCount_eq_card (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = Fintype.card (F →g G) :=
  Nat.card_eq_fintype_card

theorem homCount_pos_iff (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homCount F G ↔ Nonempty (F →g G) := by
  rw [homCount_eq_card]
  exact Fintype.card_pos_iff

theorem homCount_eq_card_filter (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      (Finset.univ.filter (fun f : V → W => ∀ u v, F.Adj u v → G.Adj (f u) (f v))).card := by
  rw [homCount, Nat.card_congr (homEquivAssignments F G), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem homCount_eq_sum (F : SimpleGraph V) (G : SimpleGraph W) :
    (homCount F G : ℝ) =
      ∑ f : V → W, if (∀ u v, F.Adj u v → G.Adj (f u) (f v)) then 1 else 0 := by
  rw [homCount_eq_card_filter, Finset.sum_boole]

theorem homCount_le_card_pow (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G ≤ Nat.card W ^ Nat.card V := by
  calc
    _ ≤ Nat.card (V → W) := Nat.card_le_card_of_injective
      (fun f : F →g G => (f : V → W)) DFunLike.coe_injective
    _ = _ := Nat.card_fun

omit [Fintype V] [Fintype W] in
theorem homDensity_nonneg (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ homDensity F G := by
  unfold homDensity
  positivity

theorem homDensity_le_one (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G ≤ 1 := by
  have hbound : (homCount F G : ℝ) ≤ (Nat.card W : ℝ) ^ Nat.card V := by
    exact_mod_cast homCount_le_card_pow F G
  exact div_le_one_of_le₀ hbound (by positivity)

theorem homDensity_pos_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homDensity F G ↔ Nonempty (F →g G) := by
  have hden : 0 < (Nat.card W : ℝ) ^ Nat.card V :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [homDensity, div_pos_iff_of_pos_right hden, Nat.cast_pos, homCount_pos_iff]

theorem homDensity_eq_zero_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G = 0 ↔ IsEmpty (F →g G) := by
  rw [← not_nonempty_iff, ← homDensity_pos_iff]
  exact ⟨fun h => by rw [h]; exact lt_irrefl 0,
    fun h => le_antisymm (not_lt.mp h) (homDensity_nonneg F G)⟩

end Finite

end KNRSCounts

end


-- ===== module Projects.HG.KNRS.Statements =====
section

/-! # The finite versions of the two KNRS conjectures

Bradač–Sudakov–Wigderson, arXiv:2406.12418, Definition 1.1 and
Conjectures 1.2 and 1.8. All regularity conditions are imposed on the host.
-/

namespace HG.KNRS
open SimpleGraph KNRSCounts
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U]

def Local (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ∀ S : Set U, δ * Fintype.card U ≤ S.ncard →
    p * (S.ncard : ℝ)^2 ≤ 2 * ((G.induce S).edgeSet.ncard : ℝ)

def Exceptional (G : SimpleGraph U) (p δ : ℝ) : Set U :=
  {x | ((G.neighborSet x).ncard : ℝ) ∉
    Set.Icc ((p-δ) * Fintype.card U) ((p+δ) * Fintype.card U)}

def NearlyRegular (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ((Exceptional G p δ).ncard : ℝ) ≤ δ * Fintype.card U

def Bound (H : SimpleGraph V) (reg : Bool) : Prop :=
  ∀ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 → ε ∈ Set.Ioo (0:ℝ) 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      Local G p δ → (reg = true → NearlyRegular G p δ) →
      p^H.edgeSet.ncard - ε ≤ homDensity H G

def OrdinaryConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H false
def RegularConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H true

def Witnesses (H : SimpleGraph V) (p ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
    Local G p δ ∧ NearlyRegular G p δ ∧ homDensity H G < p^H.edgeSet.ncard - ε

def Counterexample (H : SimpleGraph V) : Prop :=
  ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧ Witnesses H p ε

omit [Fintype V] in
theorem Counterexample.refutes {H : SimpleGraph V} (h : Counterexample H) (reg : Bool) :
    ¬Bound H reg := by
  obtain ⟨p,ε,hp,he,hw⟩ := h
  intro hb
  obtain ⟨δ,hδ,hg⟩ := hb p ε hp he
  obtain ⟨U,fi,ne,G,hl,hr,hx⟩ := hw δ hδ
  exact hx.not_ge (hg U G hl (fun _ => hr))

theorem Counterexample.both {H : SimpleGraph V} (h : Counterexample H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture :=
  ⟨fun hc => h.refutes false (hc V H),fun hc => h.refutes true (hc V H)⟩

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.Tetrahedron =====
section

/-! # The three matching subdivisions of the tetrahedron

Each original edge has its own summand of internal vertices. The colours of
the four corners are 0,1,0,1. The two edges of length four join like colours.
-/

namespace HG.KNRS.Tetra
open SimpleGraph

abbrev Corner := Fin 4
abbrev Link := Fin 6

def tail : Link → Corner := ![0, 2, 0, 1, 0, 1]
def head : Link → Corner := ![1, 3, 2, 3, 3, 2]
def internal : Link → ℕ := ![2, 2, 3, 3, 4, 4]
def length (e : Link) := internal e + 1

abbrev Node := Corner ⊕ Σ e : Link, Fin (internal e)
abbrev Step := Σ e : Link, Fin (length e)

def inner (e : Link) (i : Fin (internal e)) : Node := .inr ⟨e,i⟩
def src (s : Step) : Node :=
  Fin.cons (α := fun _ => Node) (.inl (tail s.1)) (inner s.1) s.2
def dst (s : Step) : Node :=
  Fin.snoc (α := fun _ => Node) (inner s.1) (.inl (head s.1)) s.2

def edge (s : Step) : Sym2 Node := s(src s, dst s)
def graph := fromEdgeSet (Set.range edge)

def colour : Node → Fin 2
  | .inl v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩
  | .inr ⟨e,i⟩ => ⟨((tail e).val + i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩

theorem opposite : ∀ e : Link, ∀ i : Fin (length e),
    colour (src ⟨e,i⟩) ≠ colour (dst ⟨e,i⟩) := by decide

theorem steps_opposite (s : Step) : colour (src s) ≠ colour (dst s) := opposite s.1 s.2

theorem bipartite : graph.IsBipartite := by
  refine ⟨Coloring.mk colour ?_⟩
  intro v w h
  obtain ⟨s,hs⟩ := ((fromEdgeSet_adj _).mp h).1
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact steps_opposite s
  · exact (steps_opposite s).symm

theorem edges : graph.edgeSet = Set.range edge := by
  rw [graph, edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨s,rfl⟩ := h
  exact fun he => steps_opposite s (congrArg colour (Sym2.mk_isDiag_iff.mp he))

set_option maxHeartbeats 4000000 in
theorem edge_injective : Function.Injective edge := by
  have h : ∀ e : Link, ∀ i : Fin (length e), ∀ f : Link, ∀ j : Fin (length f),
      (src ⟨e,i⟩ = src ⟨f,j⟩ ∧ dst ⟨e,i⟩ = dst ⟨f,j⟩ ∨
        src ⟨e,i⟩ = dst ⟨f,j⟩ ∧ dst ⟨e,i⟩ = src ⟨f,j⟩) →
          (⟨e,i⟩ : Step) = ⟨f,j⟩ := by decide +kernel
  exact fun s t ht => h s.1 s.2 t.1 t.2 (Sym2.eq_iff.mp ht)

theorem order : Fintype.card Node = 22 := by
  simp only [Node, Corner, Link, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem steps : Fintype.card Step = 24 := by
  simp only [Step, Link, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem size : graph.edgeSet.ncard = 24 := by
  rw [edges, Set.ncard_range_of_injective edge_injective, Nat.card_eq_fintype_card, steps]

open scoped Classical in
theorem edge_prod {M : Type*} [CommMonoid M] (f : Sym2 Node → M) :
    ∏ z ∈ graph.edgeFinset, f z = ∏ s : Step, f (edge s) := by
  symm
  apply Finset.prod_bij (fun s _ => edge s)
  · exact fun s _ => mem_edgeFinset.mpr (by rw [edges]; exact ⟨s,rfl⟩)
  · exact fun _ _ _ _ h => edge_injective h
  · intro b hb
    rw [mem_edgeFinset, edges] at hb
    obtain ⟨s,rfl⟩ := hb
    exact ⟨s,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Refinement =====
section

/-! # The four refining questions for the 3,4,5 subdivision

The six classes, in order, are corners, the interiors of 3-paths, the
outside and middle of 4-paths, and the outside and middle of 5-paths.
Count all neighbours, then corner neighbours, then neighbours next to
corners, then neighbours at the middle of a 4-path.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Class := Fin 6
abbrev Round := Fin 4

def layer (e : Link) (i : Fin (internal e)) : Class :=
  if e.val < 2 then 1 else if e.val < 4 then (if i.val = 1 then 3 else 2)
    else if i.val = 0 ∨ i.val = 3 then 4 else 5

def cls : Node → Class
  | .inl _ => 0
  | .inr ⟨e,i⟩ => layer e i

def flag : Round → Class → ℕ :=
  ![![1,1,1,1,1,1], ![1,0,0,0,0,0], ![0,1,1,0,1,0], ![0,0,0,1,0,0]]

def tally : Round → Class → ℕ :=
  ![![3,2,2,2,2,2], ![0,1,1,0,1,0], ![3,1,0,2,0,1], ![0,0,1,0,0,0]]

def readAt (f : Node → ℕ) (x : Node) :=
  ∑ s : Step, ((if src s = x then f (dst s) else 0) +
                (if dst s = x then f (src s) else 0))

set_option maxHeartbeats 4000000 in
theorem tally_correct : ∀ (i : Round) (x : Node),
    readAt (fun y => flag i (cls y)) x = tally i (cls x) := by decide +kernel

theorem flag_determined : ∀ (i : Round) (a b : Class),
    (∀ j : Round, j < i → tally j a = tally j b) → flag i a = flag i b := by decide +kernel

theorem tally_separates : ∀ a b : Class,
    (∀ i, tally i a = tally i b) → a = b := by decide +kernel

theorem tally_bound : ∀ (i : Round) (a : Class), tally i a ≤ 3 := by decide

theorem flag_bound : ∀ (i : Round) (a : Class), flag i a ≤ 1 := by decide

theorem readAt_duality (f : Node → ℕ) (g : Node → ℝ) :
    (∑ s : Step, (g (src s) * f (dst s) + g (dst s) * f (src s))) =
      ∑ x, g x * readAt f x := by
  simp only [readAt,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [mul_add,mul_ite,sum_add_distrib]

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RoundScore =====
section

/-! # A finite version of the colour scoring argument

For one question, add six for equal old flags. This term is constant on
assignments preserving those flags and covers the largest possible diagonal
defect. The remaining loss is exactly a sum of squares.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

structure Score where
  vertex : Class → ℝ
  pair : Class → Class → ℝ
  symm : ∀ a b, pair a b = pair b a
  diag : ∀ a b, 2 * pair a b ≤ pair a a + pair b b

def Score.total (L : Score) (f : Node → Class) :=
  ∑ x, L.vertex (f x) + ∑ s : Step, L.pair (f (src s)) (f (dst s))

def pairNat (i : Round) (a b : Class) :=
  (if flag i a = flag i b then 6 else 0) +
    2*(tally i a * flag i b + tally i b * flag i a)

theorem pair_sym : ∀ (i : Round) (a b : Class), pairNat i a b = pairNat i b a := by
  decide +kernel

theorem pair_diag : ∀ (i : Round) (a b : Class),
    2 * pairNat i a b ≤ pairNat i a a + pairNat i b b := by decide +kernel

def question (i : Round) : Score where
  vertex a := -(tally i a : ℝ)^2
  pair a b := pairNat i a b
  symm a b := congrArg Nat.cast (pair_sym i a b)
  diag a b := by exact_mod_cast pair_diag i a b

def agrees (n : ℕ) (f : Node → Class) : Prop :=
  ∀ x, ∀ i : Round, i.val < n → tally i (f x) = tally i (cls x)

theorem same_flag (i : Round) {f : Node → Class} (hf : agrees i.val f) (x : Node) :
    flag i (f x) = flag i (cls x) :=
  flag_determined i _ _ fun j hj => hf x j hj

def bonus (i : Round) := ∑ s : Step,
  if flag i (cls (src s)) = flag i (cls (dst s)) then (6:ℝ) else 0

theorem question_total (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total f =
      (∑ x, -(tally i (f x) : ℝ)^2) + (bonus i +
        2 * ∑ x, (tally i (f x) : ℝ) * tally i (cls x)) := by
  have hd := readAt_duality (fun x => flag i (cls x)) (fun x => (tally i (f x) : ℝ))
  simp only [tally_correct] at hd
  unfold Score.total
  rw [← hd]
  simp only [question,pairNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat,same_flag i hf,bonus,sum_add_distrib,mul_sum,mul_add]

theorem question_loss (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total cls - (question i).total f =
      ∑ x, ((tally i (f x) : ℝ) - tally i (cls x))^2 := by
  rw [question_total i (f := cls) (fun _ _ _ => rfl), question_total i hf]
  simp only [sub_sq, sum_add_distrib,sum_sub_distrib, ← mul_sum, sum_neg_distrib,
    mul_assoc, ← sq]
  ring

theorem question_refines (i : Round) {f : Node → Class} (hf : agrees i.val f)
    (hn : ¬agrees (i.val + 1) f) : (question i).total f < (question i).total cls := by
  rw [← sub_pos,question_loss i hf]
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_contra! hh
  apply hn
  intro x j hj
  by_cases hj' : j.val < i.val
  · exact hf x j hj'
  have he : j = i := Fin.ext (by omega)
  subst j
  have hz := hh x (mem_univ x)
  have h0 := le_antisymm hz (sq_nonneg _)
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Pinning =====
section

/-! # Strict pinning of the six vertex classes

Combine each exact square loss with a sufficiently large multiple of the
previous score. The finite multiplier is explicit. We add no identity matrix.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def Score.combine (P Q : Score) (r : ℝ) (hr : 0 < r) : Score where
  vertex a := r * P.vertex a + Q.vertex a
  pair a b := r * P.pair a b + Q.pair a b
  symm a b := by rw [P.symm a b, Q.symm a b]
  diag a b := by linarith [mul_le_mul_of_nonneg_left (P.diag a b) hr.le, Q.diag a b]

theorem Score.combine_total (P Q : Score) (r : ℝ) (hr : 0 < r) (f : Node → Class) :
    (P.combine Q r hr).total f = r * P.total f + Q.total f := by
  simp only [total, combine, sum_add_distrib, ← mul_sum]
  ring

theorem priority (P Q : Score) :
    ∃ r : ℝ, 0 < r ∧ ∀ f, P.total f < P.total cls →
      r * P.total f + Q.total f < r * P.total cls + Q.total cls := by
  let cost (f : Node → Class) := (Q.total f - Q.total cls) / (P.total cls - P.total f)
  let r := 1 + ∑ f, |cost f|
  have h : 0 ≤ ∑ f, |cost f| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r, by dsimp [r]; linarith, ?_⟩
  intro f hf
  have hl : cost f ≤ ∑ g, |cost g| := (le_abs_self _).trans
    (single_le_sum (fun g _ => abs_nonneg (cost g)) (mem_univ f))
  have hk : cost f < r := by unfold r; linarith
  have ht := (div_lt_iff₀ (sub_pos.mpr hf)).mp hk
  linarith

def Refines (P : Score) (n : ℕ) : Prop :=
  ∀ f, (agrees n f → P.total f = P.total cls) ∧
    (¬ agrees n f → P.total f < P.total cls)

theorem Refines.next {P : Score} (i : Round) (hp : Refines P i.val) :
    ∃ R : Score, Refines R (i.val + 1) := by
  obtain ⟨r,hr,hprior⟩ := priority P (question i)
  refine ⟨P.combine (question i) r hr, ?_⟩
  intro f
  rw [Score.combine_total,Score.combine_total]
  constructor
  · intro h
    have h' : agrees i.val f := fun x j hj => h x j (by omega)
    have he (x : Node) : tally i (f x) = tally i (cls x) := h x i (by omega)
    have hq := question_loss i h'
    simp only [he,sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hq
    rw [(hp f).1 h',sub_eq_zero.mp hq]
  · intro hn
    by_cases h : agrees i.val f
    · rw [(hp f).1 h]
      exact add_lt_add_right (question_refines i h hn) _
    · exact hprior f ((hp f).2 h)

theorem exists_refining (n : ℕ) (hn : n ≤ 4) : ∃ P : Score, Refines P n := by
  induction n with
  | zero =>
    let P : Score := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => rfl,fun _ _ => by norm_num⟩
    refine ⟨P, ?_⟩
    intro f
    exact ⟨fun _ => rfl, fun h => (h (fun _ _ hi => by omega)).elim⟩
  | succ n ih =>
    obtain ⟨P,hp⟩ := ih (by omega)
    exact Refines.next (P := P) ⟨n,hn⟩ hp

def Pins (P : Score) := ∀ f, f ≠ cls → P.total f < P.total cls

theorem pinning : ∃ P : Score, Pins P := by
  obtain ⟨P,hP⟩ := exists_refining 4 le_rfl
  refine ⟨P, fun f hf => (hP f).2 ?_⟩
  intro h
  exact hf (funext fun x => tally_separates _ _ (fun i => h x i i.isLt))

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Roles =====
section

/-! # The role dichotomy for the corner labels

Number the corners by the two-bit numbers and use the three nonzero XOR
differences as colours. The index of a face is the corner it omits.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Hue := Fin 3
def hue : Link → Hue := ![0,0,1,1,2,2]
def port : Corner → Hue → Link :=
  ![![0,2,4], ![0,3,5], ![1,2,5], ![1,3,4]]
def translate : Corner → Corner → Corner :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]
def move (b : Corner) (e : Link) := port (translate b (tail e)) (hue e)
def dual : Link → Link := ![1,0,3,2,5,4]

def outgoing (v : Corner) (i : Hue) : Bool := decide (tail (port v i) = v)

theorem port_hue : ∀ v i, hue (port v i) = i := by decide
theorem port_tail : ∀ e, port (tail e) (hue e) = e := by decide
theorem port_head : ∀ e, port (head e) (hue e) = e := by decide
theorem port_ends : ∀ v i, v = tail (port v i) ∨ v = head (port v i) := by decide
theorem port_distinct : ∀ e, tail e ≠ head e := by decide
theorem port_sign : ∀ v w i, port v i = port w i →
    (outgoing v i = outgoing w i ↔ v = w) := by decide +kernel

theorem translate_zero : ∀ b, translate b 0 = b := by decide
theorem translate_inv : ∀ b v, translate b (translate b v) = v := by decide
theorem translate_ne : ∀ b, translate b 0 ≠ translate b 1 := by decide
theorem move_head : ∀ b e, port (translate b (head e)) (hue e) = move b e := by decide
theorem move_inv : ∀ b e, move b (move b e) = e := by decide
theorem move_hue : ∀ b e, hue (move b e) = hue e := by decide
theorem move_dual : ∀ b e, dual (move b e) = move b (dual e) := by decide
theorem move_ends : ∀ b e,
    (translate b (tail e) = tail (move b e) ∧ translate b (head e) = head (move b e)) ∨
    (translate b (tail e) = head (move b e) ∧ translate b (head e) = tail (move b e)) := by
  decide +kernel

def roles (r : Corner → Corner) : Prop :=
  ∀ e, port (r (tail e)) (hue e) = port (r (head e)) (hue e)

theorem translation_roles (b : Corner) : roles (translate b) :=
  fun e => (move_head b e).symm

theorem translation_change (b : Corner) (e : Link) :
    translate b (tail e) ≠ translate b (head e) := by
  intro h
  have he := congrArg (translate b) h
  rw [translate_inv,translate_inv] at he
  exact port_distinct e he

set_option maxHeartbeats 2500000 in
theorem roles_dichotomy {r : Corner → Corner} (h : roles r) :
    r = translate (r 0) ∨ r = fun _ => r 0 := by
  have key : ∀ a b c d : Corner,
      (∀ e, port (![a,b,c,d] (tail e)) (hue e) = port (![a,b,c,d] (head e)) (hue e)) →
      (∀ v : Corner, ![a,b,c,d] v = translate a v) ∨ (∀ v : Corner, ![a,b,c,d] v = a) := by
    decide +kernel
  have hr : ![r 0,r 1,r 2,r 3] = r := by
    funext i
    fin_cases i <;> rfl
  have hk := key (r 0) (r 1) (r 2) (r 3)
  rw [hr] at hk
  exact (hk h).imp (fun h₁ => funext h₁) (fun h₂ => funext h₂)

def roleEquiv (b : Corner) : Corner ≃ Corner :=
  ⟨translate b,translate b,translate_inv b,translate_inv b⟩
def linkEquiv (b : Corner) : Link ≃ Link :=
  ⟨move b,move b,move_inv b,move_inv b⟩

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Conservation =====
section

/-! # Oriented conservation and the two ranks of the flow constraints

The three outward currents at a corner are x,y,-x-y. A translation makes
the two outward currents opposite at every link. A constant role makes
them equal. Explicit inverse charts exhibit the dimensions three and two.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Currents (F : Type) := Corner → F × F
variable {F : Type} [Field F]

def current (c : F × F) : Hue → F := ![c.1,c.2,-c.1-c.2]

theorem balanced (c : F × F) : ∑ i, current c i = 0 := by
  simp [current, Fin.sum_univ_succ]

def label (r : Corner) (c : F × F) (i : Hue) : F :=
  if outgoing r i then current c i else -current c i

theorem balance_label (r : Corner) (c : F × F) :
    ∑ i, (if outgoing r i then label r c i else -label r c i) = 0 := by
  refine Eq.trans ?_ (balanced c)
  apply sum_congr rfl
  intro i _
  unfold label
  split <;> simp

def compatible (r : Corner → Corner) (z : Currents F) : Prop :=
  ∀ e, label (r (tail e)) (z (tail e)) (hue e) = label (r (head e)) (z (head e)) (hue e)

def directed (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = -current (z (head e)) (hue e)
def folded (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = current (z (head e)) (hue e)

theorem translation_iff (b : Corner) (z : Currents F) :
    compatible (translate b) z ↔ directed z := by
  unfold compatible directed
  apply forall_congr'
  intro e
  have hn := mt (port_sign _ _ _ (translation_roles b e)).mp (translation_change b e)
  unfold label
  cases ha : outgoing (translate b (tail e)) (hue e) <;>
    cases hc : outgoing (translate b (head e)) (hue e) <;>
    simp [ha,hc,neg_eq_iff_eq_neg] at hn ⊢

theorem constant_iff (b : Corner) (z : Currents F) :
    compatible (fun _ => b) z ↔ folded z := by
  unfold compatible folded
  apply forall_congr'
  intro e
  unfold label
  split <;> simp

def freeFlow (a : F × F × F) : Currents F :=
  let x := a.1
  let y := a.2.1
  let z := a.2.2
  ![(x,y),(-x,z),(x+y-z,-y),(-x-y+z,-z)]

theorem free_directed (a : F × F × F) : directed (freeFlow a) := by
  intro e
  fin_cases e <;> simp [freeFlow,current,tail,head,hue] <;> ring

theorem directed_unique {z : Currents F} (h : directed z) :
    freeFlow ((z 0).1,(z 0).2,(z 1).2) = z := by
  have h0 : (z 0).1 = -(z 1).1 := h 0
  have h1 : (z 2).1 = -(z 3).1 := h 1
  have h2 : (z 0).2 = -(z 2).2 := h 2
  have h3 : (z 1).2 = -(z 3).2 := h 3
  have h4 : -(z 0).1 - (z 0).2 = -(-(z 3).1 - (z 3).2) := h 4
  have ha : -(z 0).1 = (z 1).1 := neg_eq_iff_eq_neg.mpr h0
  have hb : -(z 0).2 = (z 2).2 := neg_eq_iff_eq_neg.mpr h2
  have hc : -(z 1).2 = (z 3).2 := neg_eq_iff_eq_neg.mpr h3
  have hd : -(z 0).1 - (z 0).2 + (z 1).2 = (z 3).1 := by linear_combination h4 + h3
  have he : (z 0).1 + (z 0).2 - (z 1).2 = (z 2).1 := by linear_combination -hd - h1
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext ha rfl
  · exact Prod.ext he hb
  · exact Prod.ext hd hc

theorem folded_unique (h2 : (2:F) ≠ 0) {z : Currents F} (h : folded z) :
    (fun _ : Corner => z 0) = z := by
  have f0 : (z 0).1 = (z 1).1 := h 0
  have f1 : (z 2).1 = (z 3).1 := h 1
  have f2 : (z 0).2 = (z 2).2 := h 2
  have f3 : (z 1).2 = (z 3).2 := h 3
  have f4 : -(z 0).1 - (z 0).2 = -(z 3).1 - (z 3).2 := h 4
  have f5 : -(z 1).1 - (z 1).2 = -(z 2).1 - (z 2).2 := h 5
  have hx : (z 0).1 = (z 2).1 := by
    apply mul_left_cancel₀ h2
    linear_combination f0 - f1 - f2 - f3 - f4 - f5
  have hy : (z 0).2 = (z 1).2 := by linear_combination -f0 + hx + f5 + f2
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext f0 hy
  · exact Prod.ext hx f2
  · exact Prod.ext (hx.trans f1) (hy.trans f3)

def directedEquiv (b : Corner) : (F × F × F) ≃ {z : Currents F // compatible (translate b) z} where
  toFun a := ⟨freeFlow a, (translation_iff _ _).mpr (free_directed a)⟩
  invFun z := ((z.val 0).1,(z.val 0).2,(z.val 1).2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (directed_unique ((translation_iff _ _).mp z.property))

def foldedEquiv (h2 : (2:F) ≠ 0) (b : Corner) :
    (F × F) ≃ {z : Currents F // compatible (fun _ => b) z} where
  toFun a := ⟨fun _ => a,fun _ => rfl⟩
  invFun z := z.val 0
  left_inv _ := rfl
  right_inv z := Subtype.ext (folded_unique h2 ((constant_iff _ _).mp z.property))

theorem directed_count [Fintype F] (b : Corner) :
    Nat.card {z : Currents F // compatible (translate b) z} = Fintype.card F ^ 3 := by
  rw [← Nat.card_congr (directedEquiv b),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_prod]
  ring

theorem folded_count [Fintype F] (h2 : (2:F) ≠ 0) (b : Corner) :
    Nat.card {z : Currents F // compatible (fun _ => b) z} = Fintype.card F ^ 2 := by
  rw [← Nat.card_congr (foldedEquiv h2 b),Nat.card_eq_fintype_card,Fintype.card_prod,sq]

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Types =====
section

/-! # Port types, folded half-path positions and edge tags -/

namespace HG.KNRS.Tetra
open Finset

abbrev Long := {e : Link // hue e ≠ 0}
abbrev Spin (F : Type) := Corner × F × F
abbrev Wire (F : Type) := Link × F
abbrev Tube (F : Type) := Long × F
abbrev Atom (F : Type) := Spin F ⊕ Wire F ⊕ Tube F
abbrev Tag (F : Type) := (Spin F × Hue) ⊕ Tube F

variable {F : Type}

def outerClass : Hue → Class := ![1,2,4]
def deepClass : Hue → Class := ![1,3,5]

def core (x : Spin F) : Atom F := .inl x
def near (w : Wire F) : Atom F := .inr (.inl w)
def deep (w : Tube F) : Atom F := .inr (.inr w)
def wireOf (w : Tube F) : Wire F := (w.1.val,w.2)

def kind : Atom F → Class
  | .inl _ => 0
  | .inr (.inl w) => outerClass (hue w.1)
  | .inr (.inr w) => deepClass (hue w.1.val)

def isDeep (c : Class) : Bool := decide (c = 3 ∨ c = 5)
def atHue : Class → Hue := ![0,0,1,1,2,2]
def serves (i : Hue) (c : Class) : Prop := c = 0 ∨ atHue c = i

theorem outer_props : ∀ i, outerClass i ≠ 0 ∧ atHue (outerClass i) = i ∧
    isDeep (outerClass i) = false := by decide
theorem deep_props : ∀ i, deepClass i ≠ 0 ∧ atHue (deepClass i) = i ∧
    (i ≠ 0 → isDeep (deepClass i) = true ∧ deepClass i ≠ outerClass i) := by decide

theorem layer_props : ∀ e, ∀ j : Fin (internal e), layer e j = outerClass (hue e) ∨
    (hue e ≠ 0 ∧ layer e j = deepClass (hue e)) := by decide +kernel

theorem core_iff (a : Atom F) : kind a = 0 ↔ ∃ x, a = core x := by
  rcases a with x | w | w
  · exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · exact iff_of_false (outer_props _).1 (by simp [core])
  · exact iff_of_false (deep_props _).1 (by simp [core])

def place (c : Class) (w : Wire F) : Atom F :=
  if h : hue w.1 ≠ 0 ∧ isDeep c = true then deep (⟨w.1,h.1⟩,w.2) else near w

theorem place_outer (w : Wire F) : place (outerClass (hue w.1)) w = near w := by
  simp [place,(outer_props _).2.2]

theorem place_deep (w : Tube F) :
    place (deepClass (hue w.1.val)) (wireOf w) = deep w := by
  simp [place,wireOf,w.1.property,((deep_props _).2.2 w.1.property).1]

variable [Field F]

def outlet (x : Spin F) (i : Hue) : Wire F := (port x.1 i, label x.1 x.2 i)
def readWire (i : Hue) : Atom F → Wire F
  | .inl x => outlet x i
  | .inr (.inl w) => w
  | .inr (.inr w) => wireOf w

theorem read_place (i : Hue) (c : Class) (w : Wire F) : readWire i (place c w) = w := by
  unfold place
  split <;> rfl

theorem restore (i : Hue) (a : Atom F) (ha : kind a ≠ 0) :
    place (kind a) (readWire i a) = a := by
  rcases a with x | w | w
  · exact (ha rfl).elim
  · exact place_outer w
  · exact place_deep w

def left : Tag F → Atom F
  | .inl t => core t.1
  | .inr w => near (wireOf w)
def right : Tag F → Atom F
  | .inl t => near (outlet t.1 t.2)
  | .inr w => deep w
def owner : Tag F → Link
  | .inl t => port t.1.1 t.2
  | .inr w => w.1.val

def joins (a b : Atom F) (t : Tag F) : Prop :=
  (a = left t ∧ b = right t) ∨ (a = right t ∧ b = left t)

def allowed (a b : Atom F) := a = b ∨ ∃ t, joins a b t

theorem allowed_symm {a b : Atom F} (h : allowed a b) : allowed b a := by
  rcases h with h|⟨t,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨t,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

theorem different (t : Tag F) : kind (left t) ≠ kind (right t) := by
  rcases t with ⟨x,i⟩|w
  · exact (outer_props _).1.symm
  · exact ((deep_props _).2.2 w.1.property).2.symm

theorem tag_reads (i : Hue) (t : Tag F) (hl : serves i (kind (left t)))
    (hr : serves i (kind (right t))) :
    readWire i (left t) = readWire i (right t) ∧
      (readWire i (left t)).1 = owner t := by
  rcases t with ⟨x,j⟩|w
  · change serves i (outerClass (hue (port x.1 j))) at hr
    rw [port_hue] at hr
    have he : j = i := (outer_props j).2.1.symm.trans (hr.resolve_left (outer_props j).1)
    subst j
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem allowed_read {a b : Atom F} (i : Hue) (h : allowed a b)
    (ha : serves i (kind a)) (hb : serves i (kind b)) : readWire i a = readWire i b := by
  rcases h with rfl|⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rfl
  · exact (tag_reads i t ha hb).1
  · exact (tag_reads i t hb ha).1.symm

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Paths =====
section

/-! # What is carried along each path -/

namespace HG.KNRS.Tetra
open Finset

theorem step_shape : ∀ (e : Link) (i : Fin (length e)),
    (src ⟨e,i⟩ = .inl (tail e) ∧
      ∃ j, dst ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (dst ⟨e,i⟩ = .inl (head e) ∧
      ∃ j, src ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (∃ j k, src ⟨e,i⟩ = inner e j ∧ dst ⟨e,i⟩ = inner e k) := by
  decide +kernel

theorem serves_inner (e : Link) (j : Fin (internal e)) : serves (hue e) (cls (inner e j)) := by
  right
  change atHue (layer e j) = hue e
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h,(outer_props _).2.1]
  · rw [h,(deep_props _).2.1]

theorem serves_step (s : Step) :
    serves (hue s.1) (cls (src s)) ∧ serves (hue s.1) (cls (dst s)) := by
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨h,j,k,_⟩|⟨h,j,k,_⟩|⟨j,l,h,k⟩
  · rw [h,k]
    exact ⟨Or.inl rfl, serves_inner _ _⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, Or.inl rfl⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, serves_inner _ _⟩

theorem layer_ne_zero (e : Link) (j : Fin (internal e)) : layer e j ≠ 0 := by
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h]
    exact (outer_props _).1
  · rw [h]
    exact (deep_props _).1

theorem src0 (e : Link) : src ⟨e,(0 : Fin (internal e+1))⟩ = .inl (tail e) := rfl

theorem src_succ (e : Link) (i : Fin (internal e)) : src ⟨e,i.succ⟩ = inner e i := by
  simp [src,Fin.cons_succ]
theorem dst_cast (e : Link) (i : Fin (internal e)) : dst ⟨e,i.castSucc⟩ = inner e i := by
  simp [dst,Fin.snoc_castSucc]
theorem dst_last (e : Link) : dst ⟨e,Fin.last (internal e)⟩ = .inl (head e) := by
  simp [dst,Fin.snoc_last]

theorem constant_path {Y : Type} (e : Link) (g : Node → Y)
    (h : ∀ i : Fin (length e), g (src ⟨e,i⟩) = g (dst ⟨e,i⟩)) :
    g (.inl (tail e)) = g (.inl (head e)) ∧
    ∀ j : Fin (internal e), g (inner e j) = g (.inl (tail e)) := by
  have go : ∀ i : Fin (internal e + 1), g (src ⟨e,i⟩) = g (.inl (tail e)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [src0]
    | succ i ih =>
      rw [src_succ, ← dst_cast]
      exact (h i.castSucc).symm.trans ih
  constructor
  · exact (go _).symm.trans ((h (Fin.last (internal e))).trans (congrArg g (dst_last e)))
  · intro j
    rw [← src_succ, go]

variable {F : Type} [Field F]

def Pinned (f : Node → Atom F) := ∀ x, kind (f x) = cls x

def Good (f : Node → Atom F) : Prop := Pinned f ∧ ∀ s, allowed (f (src s)) (f (dst s))

theorem Good.read {f : Node → Atom F} (h : Good f) (e : Link) :
    readWire (hue e) (f (.inl (tail e))) = readWire (hue e) (f (.inl (head e))) ∧
    ∀ j, readWire (hue e) (f (inner e j)) = readWire (hue e) (f (.inl (tail e))) := by
  apply constant_path e (fun v => readWire (hue e) (f v))
  intro i
  apply allowed_read _ (h.2 ⟨e,i⟩)
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).1
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).2

omit [Field F] in
theorem kind_place {e : Link} (w : Wire F) (hw : hue w.1 = hue e) (i : Fin (internal e)) :
    kind (place (layer e i) w) = layer e i := by
  rcases layer_props e i with h | ⟨hne,h⟩
  · rw [h,← hw,place_outer]
    rfl
  · have hh : hue w.1 ≠ 0 := hw ▸ hne
    let z : Tube F := (⟨w.1,hh⟩,w.2)
    rw [h,← hw]
    exact congrArg kind (place_deep z)

theorem allowed_layers {e : Link} (w : Wire F) (hw : hue w.1 = hue e)
    (i j : Fin (internal e)) : allowed (place (layer e i) w) (place (layer e j) w) := by
  by_cases hh : hue w.1 = 0
  · simp only [place,hh,ne_eq,not_true_eq_false,false_and,↓reduceDIte]
    exact Or.inl rfl
  let t : Tag F := .inr (⟨w.1,hh⟩,w.2)
  have he (k : Fin (internal e)) :
      place (layer e k) w = left t ∨ place (layer e k) w = right t := by
    rcases layer_props e k with h | ⟨_,h⟩
    · left
      rw [h,← hw,place_outer]
      rfl
    · right
      rw [h,← hw]
      exact place_deep (⟨w.1,hh⟩,w.2)
  rcases he i with hi|hi <;> rcases he j with hj|hj
  · exact Or.inl (hi.trans hj.symm)
  · exact Or.inr ⟨t,Or.inl ⟨hi,hj⟩⟩
  · exact Or.inr ⟨t,Or.inr ⟨hi,hj⟩⟩
  · exact Or.inl (hi.trans hj.symm)

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Assembly =====
section

/-! # Recovering an admissible class-preserving map from its corners -/

namespace HG.KNRS.Tetra
open Finset

variable {F : Type} [Field F]

def pin (r : Corner → Corner) (z : Currents F) (v : Corner) : Spin F := (r v,z v)

def along (r : Corner → Corner) (z : Currents F) (e : Link) :=
  outlet (pin r z (tail e)) (hue e)

theorem along_hue (r : Corner → Corner) (z : Currents F) (e : Link) :
    hue (along r z e).1 = hue e := port_hue _ _

def assemble (r : Corner → Corner) (z : Currents F) : Node → Atom F
  | .inl v => core (pin r z v)
  | .inr ⟨e,i⟩ => place (layer e i) (along r z e)

theorem pinned_assemble (r : Corner → Corner) (z : Currents F) : Pinned (assemble r z) := by
  rintro (v | ⟨e,i⟩)
  · rfl
  · exact kind_place _ (along_hue r z e) i

theorem good_assemble {r : Corner → Corner} {z : Currents F}
    (hr : roles r) (hz : compatible r z) : Good (assemble r z) := by
  refine ⟨pinned_assemble r z,?_⟩
  rintro ⟨e,i⟩
  have ho (j : Fin (internal e)) (hj : layer e j = outerClass (hue e)) :
      assemble r z (inner e j) = near (along r z e) := by
    change place (layer e j) _ = _
    rw [hj,← along_hue r z e]
    exact place_outer _
  rcases step_shape e i with ⟨h,j,h',hj⟩|⟨h,j,h',hj⟩|⟨j,k,h,h'⟩
  · rw [h,h',ho j hj]
    exact Or.inr ⟨.inl (pin r z (tail e),hue e),Or.inl ⟨rfl,rfl⟩⟩
  · have he : along r z e = outlet (pin r z (head e)) (hue e) :=
      Prod.ext (hr e) (hz e)
    rw [h,h',ho j hj,he]
    exact Or.inr ⟨.inl (pin r z (head e),hue e),Or.inr ⟨rfl,rfl⟩⟩
  · rw [h,h']
    exact allowed_layers _ (along_hue r z e) _ _

theorem Good.recover {f : Node → Atom F} (h : Good f) :
    ∃ (r : Corner → Corner) (z : Currents F), roles r ∧ compatible r z ∧ f = assemble r z := by
  have hc (v : Corner) : ∃ x, f (.inl v) = core x := (core_iff _).mp (h.1 _)
  choose x hx using hc
  let r (v : Corner) := (x v).1
  let z (v : Corner) := (x v).2
  have he (e : Link) : outlet (x (tail e)) (hue e) = outlet (x (head e)) (hue e) := by
    have he := (h.read e).1
    rw [hx,hx] at he
    exact he
  refine ⟨r,z,fun e => congrArg Prod.fst (he e),fun e => congrArg Prod.snd (he e),?_⟩
  funext u
  rcases u with v|⟨e,i⟩
  · exact hx v
  · have hi : kind (f (inner e i)) = layer e i := h.1 _
    have hw := (h.read e).2 i
    rw [hx] at hw
    change f (inner e i) = place (layer e i) (along r z e)
    have hk := restore (hue e) (f (inner e i)) (hi ▸ layer_ne_zero e i)
    rw [hi,hw] at hk
    exact hk.symm

theorem assemble_inj {r r' : Corner → Corner} {z z' : Currents F}
    (h : assemble r z = assemble r' z') : r = r' ∧ z = z' := by
  have he (v : Corner) : pin r z v = pin r' z' v :=
    Sum.inl.inj (congrFun h (.inl v))
  exact ⟨funext fun v => congrArg Prod.fst (he v),funext fun v => congrArg Prod.snd (he v)⟩

abbrev Live (F : Type) := Corner × F × F × F
abbrev Fold (F : Type) := Corner × F × F

def liveMap (u : Live F) : Node → Atom F := assemble (translate u.1) (freeFlow u.2)
def foldMap (u : Fold F) : Node → Atom F := assemble (fun _ => u.1) (fun _ => u.2)

theorem live_good (u : Live F) : Good (liveMap u) :=
  good_assemble (translation_roles _) ((translation_iff _ _).mpr (free_directed _))
theorem fold_good (u : Fold F) : Good (foldMap u) :=
  good_assemble (fun _ => rfl) (fun _ => rfl)

theorem live_inj : Function.Injective (liveMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  have he := congrFun hr 0
  rw [translate_zero,translate_zero] at he
  exact Prod.ext he (congrArg (fun z : Currents F => ((z 0).1,(z 0).2,(z 1).2)) hz)

theorem fold_inj : Function.Injective (foldMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  exact Prod.ext (congrFun hr 0) (congrFun hz 0)

theorem live_ne_fold (u : Live F) (v : Fold F) : liveMap u ≠ foldMap v := by
  intro h
  have he := (assemble_inj h).1
  exact translate_ne u.1 ((congrFun he 0).trans (congrFun he 1).symm)

theorem good_iff (h2 : (2:F) ≠ 0) (f : Node → Atom F) :
    Good f ↔ (∃ u, f = liveMap u) ∨ (∃ v, f = foldMap v) := by
  constructor
  · intro h
    obtain ⟨r,z,hr,hz,rfl⟩ := h.recover
    rcases roles_dichotomy hr with he | he
    · left
      rw [he] at hz ⊢
      have ht := directed_unique ((translation_iff _ _).mp hz)
      exact ⟨(r 0,(z 0).1,(z 0).2,(z 1).2),congrArg (assemble _) ht.symm⟩
    · right
      rw [he] at hz ⊢
      have ht := folded_unique h2 ((constant_iff _ _).mp hz)
      exact ⟨(r 0,z 0),congrArg (assemble _) ht.symm⟩
  · rintro (⟨u,rfl⟩ | ⟨v,rfl⟩)
    · exact live_good u
    · exact fold_good v

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Tags =====
section

/-! # Common incident tags in the two-space construction -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

def incident (a : Atom F) (t : Tag F) := a = left t ∨ a = right t
def common (a b : Atom F) (t : Tag F) := incident a t ∧ incident b t

theorem common_joins {a b : Atom F} {t : Tag F} (h : common a b t) (hn : a ≠ b) :
    joins a b t := by
  rcases h with ⟨ha|ha,hb|hb⟩
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

theorem joins_common {a b : Atom F} {t : Tag F} (h : joins a b t) : common a b t := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨Or.inl ha,Or.inr hb⟩
  · exact ⟨Or.inr ha,Or.inl hb⟩

theorem common_allowed {a b : Atom F} {t : Tag F} (h : common a b t) : allowed a b :=
  or_iff_not_imp_left.mpr fun hn => ⟨t,common_joins h hn⟩

theorem identifies {t u : Tag F} (ha : left t = left u) (hb : right t = right u) : t = u := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y
  · have h : x = y := Sum.inl.inj ha
    subst y
    have he : port x.1 i = port x.1 j :=
      congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hb))
    have hi := congrArg hue he
    rw [port_hue,port_hue] at hi
    rw [hi]
  · cases ha
  · cases ha
  · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hb))

theorem no_reverse {t u : Tag F} (ha : left t = right u) (hb : right t = left u) : False := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y <;> first | cases ha | cases hb

theorem off_unique {a b : Atom F} (hn : a ≠ b) {t u : Tag F}
    (ht : common a b t) (hu : common a b u) : t = u := by
  rcases common_joins ht hn with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases common_joins hu hn with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact identifies (ha.symm.trans hc) (hb.symm.trans hd)
  · exact (no_reverse (ha.symm.trans hc) (hb.symm.trans hd)).elim
  · exact (no_reverse (hb.symm.trans hd) (ha.symm.trans hc)).elim
  · exact identifies (hb.symm.trans hd) (ha.symm.trans hc)

theorem deep_incident (w : Tube F) (t : Tag F) : incident (deep w) t ↔ t = .inr w := by
  rcases t with ⟨x,i⟩|z <;> simp [incident,deep,left,right,near,core,eq_comm]

theorem near_incident (w : Wire F) (hw : hue w.1 = 0) (t : Tag F) :
    incident (near w) t ↔ ∃ x : Spin F, t = .inl (x,0) ∧ outlet x 0 = w := by
  rcases t with ⟨x,i⟩|z
  · constructor
    · intro h
      have he : outlet x i = w := (Sum.inl.inj (Sum.inr.inj
        (h.resolve_left (by intro hh; cases hh)))).symm
      have hi : i = 0 := (port_hue x.1 i).symm.trans ((congrArg (fun z : Wire F => hue z.1) he).trans hw)
      subst i
      exact ⟨x,rfl,he⟩
    · rintro ⟨y,h,hy⟩
      rw [h,← hy]
      exact Or.inr rfl
  · constructor
    · intro h
      have he : w = wireOf z := Sum.inl.inj (Sum.inr.inj
        (h.resolve_right (by intro hh; cases hh)))
      exact (z.1.property ((congrArg (fun z : Wire F => hue z.1) he).symm.trans hw)).elim
    · rintro ⟨y,h,_⟩
      cases h

theorem inner_owner (a : Atom F) (ha : kind a ≠ 0) (t : Tag F) (ht : incident a t)
    (i : Hue) : owner t = (readWire i a).1 := by
  rcases ht with rfl | rfl <;> rcases t with ⟨x,j⟩ | w
  · exact (ha rfl).elim
  all_goals rfl

theorem common_owner {a b : Atom F} {t : Tag F} (ht : common a b t) (i : Hue)
    (ha : serves i (kind a)) (hb : serves i (kind b)) (hi : kind a ≠ 0 ∨ kind b ≠ 0) :
    owner t = (readWire i a).1 := by
  rcases hi with h|h
  · exact inner_owner _ h t ht.1 i
  · rw [allowed_read i (common_allowed ht) ha hb]
    exact inner_owner _ h t ht.2 i

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.CentralTags =====
section

/-! # The equal-type step is counted with its full multiplicity -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

abbrev both (a b : Atom F) := {t : Tag F // common a b t}

theorem distinct_count {a b : Atom F} (h : allowed a b) (hne : a ≠ b) :
    Nat.card (both a b) = 1 := by
  obtain ⟨t,ht⟩ := h.resolve_left hne
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨t, joins_common ht⟩, fun u => Subtype.ext (off_unique hne u.property (joins_common ht))⟩

theorem deep_count (w : Tube F) : Nat.card (both (deep w) (deep w)) = 1 := by
  have h := (deep_incident w (.inr w)).mpr rfl
  exact Nat.card_eq_one_iff_exists.mpr
    ⟨⟨.inr w,h,h⟩,fun u => Subtype.ext ((deep_incident w _).mp u.property.1)⟩

def spinAt (w : Wire F) (b : Bool × F) : Spin F :=
  if b.1 then (tail w.1,w.2,b.2) else (head w.1,-w.2,b.2)

theorem tail_zero (e : Link) (h : hue e = 0) :
    port (tail e) 0 = e ∧ outgoing (tail e) 0 = true := by
  rw [← h]
  simp [outgoing,port_tail]

theorem head_zero (e : Link) (h : hue e = 0) :
    port (head e) 0 = e ∧ outgoing (head e) 0 = false := by
  rw [← h]
  simp [outgoing,port_head,port_distinct]

theorem spin_outlet (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) :
    outlet (spinAt w b) 0 = w := by
  rcases b with ⟨_|_,y⟩ <;>
    simp [outlet,spinAt,label,current,(head_zero _ hw).1,(head_zero _ hw).2,
      (tail_zero _ hw).1,(tail_zero _ hw).2]

theorem spin_exists (w : Wire F) (hw : hue w.1 = 0) (x : Spin F) (h : outlet x 0 = w) :
    ∃ b, spinAt w b = x := by
  have he : port x.1 0 = w.1 := congrArg Prod.fst h
  have hx : label x.1 x.2 0 = w.2 := congrArg Prod.snd h
  rcases port_ends x.1 0 with ha|ha <;> rw [he] at ha
  · rw [ha,label,(tail_zero _ hw).2] at hx
    have hc : x.2.1 = w.2 := hx
    exact ⟨(true,x.2.2),Prod.ext ha.symm (Prod.ext hc.symm rfl)⟩
  · rw [ha,label,(head_zero _ hw).2] at hx
    have hc : -x.2.1 = w.2 := hx
    exact ⟨(false,x.2.2),Prod.ext ha.symm (Prod.ext (neg_eq_iff_eq_neg.mpr hc.symm) rfl)⟩

theorem spin_inj (w : Wire F) : Function.Injective (spinAt w) := by
  rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;>
    simp [spinAt,port_distinct w.1,(port_distinct w.1).symm]

def nearTag (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) : both (near w) (near w) :=
  let t : Tag F := .inl (spinAt w b,0)
  let h := (near_incident w hw t).mpr ⟨_,rfl,spin_outlet _ hw b⟩
  ⟨t,h,h⟩

theorem near_bijective (w : Wire F) (hw : hue w.1 = 0) : Function.Bijective (nearTag w hw) := by
  constructor
  · intro a b he
    exact spin_inj w (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he)))
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl,hx⟩ := (near_incident w hw t).mp ht.1
    obtain ⟨b,rfl⟩ := spin_exists w hw x hx
    exact ⟨b,rfl⟩

theorem near_count [Fintype F] (w : Wire F) (hw : hue w.1 = 0) :
    Nat.card (both (near w) (near w)) = 2 * Fintype.card F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (near_bijective w hw)),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_bool]

theorem same_kind : ∀ (e : Link) (i : Fin (length e)),
    cls (src ⟨e,i⟩) = cls (dst ⟨e,i⟩) →
      cls (src ⟨e,i⟩) = 1 ∨ cls (src ⟨e,i⟩) = 5 := by decide +kernel

theorem same_count [Fintype F] (a : Atom F) (ha : kind a = 1 ∨ kind a = 5) :
    Nat.card (both a a) = if kind a = 1 then 2 * Fintype.card F else 1 := by
  have ho : ∀ i, (outerClass i = 1 ∨ outerClass i = 5) → i = 0 := by decide
  have hd : ∀ i, i ≠ 0 → deepClass i ≠ 1 := by decide
  rcases a with x|w|w
  · change (0 : Class) = 1 ∨ (0 : Class) = 5 at ha
    exact (by decide : ¬ ((0 : Class) = 1 ∨ (0 : Class) = 5)) ha |>.elim
  · have hw := ho (hue w.1) ha
    change _ = if outerClass (hue w.1) = 1 then _ else _
    rw [hw,if_pos (by decide)]
    exact near_count w hw
  · change _ = if deepClass (hue w.1.val) = 1 then _ else _
    rw [if_neg (hd _ w.1.property)]
    exact deep_count w

def multiplicity (F : Type) [Fintype F] (s : Step) :=
  if cls (src s) = cls (dst s) ∧ cls (src s) = 1 then 2 * Fintype.card F else 1

theorem Good.count [Fintype F] {f : Node → Atom F} (h : Good f) (s : Step) :
    Nat.card (both (f (src s)) (f (dst s))) = multiplicity F s := by
  unfold multiplicity
  have hs := h.1 (src s)
  have ht := h.1 (dst s)
  by_cases he : f (src s) = f (dst s)
  · have hc := hs.symm.trans ((congrArg kind he).trans ht)
    have hk := same_kind s.1 s.2 hc
    rw [← he,same_count _ (hs.symm ▸ hk),hs]
    simp [hc]
  · rw [distinct_count (h.2 s) he]
    obtain ⟨t,hw⟩ := (h.2 s).resolve_left he
    have hc : cls (src s) ≠ cls (dst s) := by
      rw [← hs,← ht]
      rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
      · exact different t
      · exact (different t).symm
    simp [hc]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Signs =====
section

/-! # One negative corner incidence, including after a role translation -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then -1 else 1
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

def marked {F : Type} (a : Atom F) (i : Hue) : Bool :=
  match a with
  | .inl x => decide (x.1 = 0 ∧ i = 0)
  | .inr _ => false

def markAt (b : Corner) (x : Node) (i : Hue) : Bool :=
  match x with
  | .inl v => decide (translate b v = 0 ∧ i = 0)
  | .inr _ => false

def stepMark (b : Corner) (s : Step) : Bool :=
  xor (markAt b (src s) (hue s.1)) (markAt b (dst s) (hue s.1))

set_option maxHeartbeats 2000000 in
theorem single_mark : ∀ b : Corner, ∃ s : Step, ∀ t : Step,
    stepMark b t = true ↔ t = s := by decide +kernel

theorem product_mark (b : Corner) : ∏ s, sign (stepMark b s) = -1 := by
  obtain ⟨s,hs⟩ := single_mark b
  simp [sign,hs]

theorem no_two_cores : ∀ e : Link, ∀ j : Fin (length e),
    cls (src ⟨e,j⟩) ≠ 0 ∨ cls (dst ⟨e,j⟩) ≠ 0 := by decide +kernel

variable {F : Type} [Field F]

theorem Good.edge_owner {f : Node → Atom F} (h : Good f) (s : Step) {t : Tag F}
    (ht : common (f (src s)) (f (dst s)) t) :
    owner t = (readWire (hue s.1) (f (.inl (tail s.1)))).1 := by
  have he := common_owner ht (hue s.1)
    (by rw [h.1]; exact (serves_step s).1) (by rw [h.1]; exact (serves_step s).2)
    (by rw [h.1,h.1]; exact no_two_cores s.1 s.2)
  rw [he]
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨ha,_⟩|⟨_,j,ha,_⟩|⟨j,_,ha,_⟩
  · rw [ha]
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)

theorem live_owner (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    owner t = move u.1 s.1 := (live_good u).edge_owner s ht

theorem mark_live (u : Live F) (x : Node) (i : Hue) :
    marked (liveMap u x) i = markAt u.1 x i := by
  rcases x with v|⟨e,j⟩
  · rfl
  · change marked (place (layer e j) (along _ _ e)) i = false
    unfold place
    split <;> rfl

def pole (a : Atom F) (t : Tag F) := marked a (hue (owner t))

theorem sign_pair (b c : Bool) : sign b * sign c = sign (xor b c) := by
  cases b <;> cases c <;> norm_num [sign]

theorem live_pair (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    sign (pole (liveMap u (src s)) t) * sign (pole (liveMap u (dst s)) t) =
      sign (stepMark u.1 s) := by
  simp only [pole, live_owner u s ht, move_hue,mark_live,sign_pair,stepMark]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Faces =====
section

/-! # Incidences in the self-dual tetrahedron -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff

def sideA (e : Link) := tail (dual e)
def sideB (e : Link) := head (dual e)

abbrev Mask := Finset Link
abbrev Pattern := Corner → Mask

def boundary : Corner → Mask := ![{1,3,5},{1,2,4},{0,3,4},{0,2,5}]
def cover (e : Link) := boundary (sideA e) ∪ boundary (sideB e)
def fringe (e : Link) := (cover e).erase e
def mask (e : Link) (b : Bool) := if b then fringe e else cover e

theorem boundary_def : ∀ v e, e ∈ boundary v ↔ v ≠ tail e ∧ v ≠ head e := by
  decide +kernel
theorem sides : ∀ v e, e ∈ boundary v ↔ v = sideA e ∨ v = sideB e := by decide +kernel
theorem paired : ∀ a b : Corner, a ≠ b → ∃ e : Link,
    (sideA e = a ∧ sideB e = b) ∨ (sideA e = b ∧ sideB e = a) := by decide +kernel

theorem crosses : ∀ e, boundary (sideA e) ∩ boundary (sideB e) = {e} := by decide +kernel
theorem fringe_eq : ∀ e, boundary (sideA e) ∆ boundary (sideB e) = fringe e := by decide +kernel
theorem in_cover : ∀ e, e ∈ cover e := by decide +kernel
theorem fringe_nonempty : ∀ e, fringe e ≠ ∅ := by decide +kernel
theorem boundary_nonempty : ∀ v, boundary v ≠ ∅ := by decide +kernel
theorem mask_le (e : Link) (b : Bool) : mask e b ⊆ cover e := by
  cases b
  · exact Subset.rfl
  · exact erase_subset _ _

def target (b : Corner) (v : Corner) := boundary (translate b v)

theorem moved_sides : ∀ b e,
    (translate b (sideA e) = sideA (move b e) ∧ translate b (sideB e) = sideB (move b e)) ∨
    (translate b (sideA e) = sideB (move b e) ∧ translate b (sideB e) = sideA (move b e)) := by
  decide +kernel

theorem moved_boundary : ∀ b v e, move b e ∈ target b v ↔ e ∈ boundary v := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem intersections : ∀ b v γ,
    (∀ e, e ∈ boundary v → γ ∈ cover (move b e)) → γ ∈ target b v := by decide +kernel

theorem common_coordinate (b : Corner) (e : Link) :
    target b (sideA e) ∩ target b (sideB e) = {move b e} := by
  unfold target
  rcases moved_sides b e with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k,crosses]
  · rw [h,k,inter_comm,crosses]

def Fits (b : Corner) (β : Pattern) : Prop :=
  ∀ e, β (sideA e) ∪ β (sideB e) ⊆ cover (move b e)
def Linked (β : Pattern) : Prop :=
  ∀ e, Disjoint (β (sideA e)) (β (sideB e)) → β (sideA e) = ∅ ∧ β (sideB e) = ∅

theorem Fits.sub {b : Corner} {β : Pattern} (h : Fits b β) (v : Corner) :
    β v ⊆ target b v := by
  intro γ hγ
  apply intersections
  intro e he
  apply h e
  rcases (sides v e).mp he with rfl|rfl
  · exact mem_union_left _ hγ
  · exact mem_union_right _ hγ

theorem Linked.all {β : Pattern} (h : Linked β) (hne : β ≠ fun _ => ∅) (v : Corner) :
    (β v).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro hv
  apply hne
  funext w
  by_cases hw : v = w
  · exact hw ▸ hv
  obtain ⟨e,he⟩ := paired v w hw
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← hb]
    exact (h e (by rw [ha,hv]; exact disjoint_empty_left _)).2
  · rw [← ha]
    exact (h e (by rw [hb,hv]; exact disjoint_empty_right _)).1

theorem pattern_unique {b : Corner} {β : Pattern} (h : Fits b β) (k : Linked β)
    (hne : β ≠ fun _ => ∅) : β = target b := by
  have both (e : Link) : move b e ∈ β (sideA e) ∩ β (sideB e) := by
    have hn : ¬ Disjoint (β (sideA e)) (β (sideB e)) :=
      fun hd => (k.all hne _).ne_empty (k e hd).1
    obtain ⟨γ,hγ,hγ'⟩ := not_disjoint_iff.mp hn
    have hm : γ ∈ target b (sideA e) ∩ target b (sideB e) :=
      mem_inter.mpr ⟨h.sub _ hγ,h.sub _ hγ'⟩
    rw [common_coordinate,mem_singleton] at hm
    exact hm ▸ mem_inter.mpr ⟨hγ,hγ'⟩
  funext v
  refine Subset.antisymm (h.sub v) ?_
  intro γ hγ
  have he := (moved_boundary b v (move b γ)).mp (by rwa [move_inv])
  have hx := both (move b γ)
  rw [move_inv,mem_inter] at hx
  rcases (sides _ _).mp he with rfl|rfl
  · exact hx.1
  · exact hx.2

theorem pattern_count : Fintype.card Pattern = 2^24 := by
  simp only [Pattern,Mask,Link,Corner,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  rfl

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Walsh =====
section

/-! # The two-branch law on the six signs -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
noncomputable section

abbrev Signs := Link → Bool
abbrev Draw := Bool × Signs

def walsh (s : Mask) (ξ : Signs) := ∏ i ∈ s, sign (ξ i)

theorem walsh_univ (s : Mask) (ξ : Signs) :
    walsh s ξ = ∏ i, if i ∈ s then sign (ξ i) else 1 := by
  simp only [prod_ite_mem_eq,walsh]

theorem walsh_mul (s t : Mask) (ξ : Signs) :
    walsh s ξ * walsh t ξ = walsh (s ∆ t) ξ := by
  rw [walsh_univ,walsh_univ,walsh_univ,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs,ht,mem_symmDiff,← sq,sign_sq]

theorem walsh_sum (s : Mask) :
    ∑ ξ, walsh s ξ = if s = ∅ then (Fintype.card Signs : ℝ) else 0 := by
  by_cases h : s = ∅
  · simp [h,walsh]
  rw [if_neg h]
  simp_rw [walsh_univ]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  apply prod_eq_zero (mem_univ i)
  simp [hi,sign]

theorem walsh_abs (s : Mask) (ξ : Signs) : |walsh s ξ| = 1 := by
  simp [walsh,abs_prod,sign_abs]

theorem signs_pos : (0:ℝ) < Fintype.card Signs := Nat.cast_pos.mpr Fintype.card_pos

/-- At theta = 1/2 the two signs of the modulation have densities 3/2 and 1/2. -/
def bias (e : Link) (σ b : Bool) (ξ : Signs) :=
  1 + sign b * sign σ / 2 * walsh (fringe e) ξ

def drawWeight (e : Link) (σ : Bool) (d : Draw) :=
  bias e σ d.1 d.2 / (2 * Fintype.card Signs)

theorem draw_nonneg (e : Link) (σ : Bool) (d : Draw) : 0 ≤ drawWeight e σ d := by
  apply div_nonneg _ (mul_nonneg (by norm_num) signs_pos.le)
  unfold bias
  have h : |sign d.1 * sign σ / 2 * walsh (fringe e) d.2| = 1/2 := by
    rw [abs_mul,abs_div,abs_mul,sign_abs,sign_abs,walsh_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  linarith [(abs_le.mp h.le).1]

def branchMoment (e : Link) (σ b : Bool) (s : Mask) :=
  (if s = ∅ then (1:ℝ) else 0) + if fringe e = s then sign b * sign σ / 2 else 0

theorem branch_sum (e : Link) (σ b : Bool) (s : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * walsh s ξ = branchMoment e σ b s / 2 := by
  have hd : (Fintype.card Signs : ℝ) ≠ 0 := signs_pos.ne'
  simp only [drawWeight, div_eq_inv_mul]
  simp only [bias,add_mul,one_mul,mul_assoc,
    walsh_mul,sum_add_distrib,← mul_sum,walsh_sum,symmDiff_eq_empty,branchMoment]
  split_ifs <;> field_simp <;> ring

theorem draw_total (e : Link) (σ : Bool) : ∑ d, drawWeight e σ d = 1 := by
  have h (b : Bool) : ∑ ξ, drawWeight e σ (b,ξ) = 1/2 := by
    simpa [walsh,branchMoment,fringe_nonempty] using branch_sum e σ b ∅
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h,h]
  norm_num

end
end HG.KNRS.Tetra

end


-- ===== module Support.Kernels.FiniteKernels =====
section

/-!
# Finite weighted kernels

Weights may vanish. No result here is presented as the arbitrary-space
kernel-testing theorem.
-/

open scoped BigOperators Classical

namespace KNRSKernels

/-- A symmetric real-valued kernel, before any measure is chosen. -/
structure SymmetricKernel (Ω : Type*) where
  val : Ω → Ω → ℝ
  symm : ∀ x y, val x y = val y x

instance {Ω : Type*} : CoeFun (SymmetricKernel Ω) (fun _ => Ω → Ω → ℝ) :=
  ⟨SymmetricKernel.val⟩

namespace SymmetricKernel

variable {Ω V : Type*}

/-- The value of an undirected edge under a vertex assignment. -/
def edgeValue (K : SymmetricKernel Ω) (x : V → Ω) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => K (x u) (x v), fun u v => K.symm (x u) (x v)⟩

@[simp] theorem edgeValue_mk (K : SymmetricKernel Ω) (x : V → Ω) (u v : V) :
    K.edgeValue x s(u, v) = K (x u) (x v) := rfl

theorem edgeValue_nonneg (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (x : V → Ω) (e : Sym2 V) : 0 ≤ K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact hK (x u) (x v)

/-- Constant kernel, including the zero kernel. -/
def const (c : ℝ) : SymmetricKernel Ω := ⟨fun _ _ => c, fun _ _ => rfl⟩

@[simp] theorem const_apply (c : ℝ) (x y : Ω) : const c x y = c := rfl

@[simp] theorem edgeValue_const (c : ℝ) (x : V → Ω) (e : Sym2 V) :
    (const c).edgeValue x e = c := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Multiplication of a kernel by a scalar. -/
def scale (c : ℝ) (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => c * K x y, fun x y => congrArg (c * ·) (K.symm x y)⟩

@[simp] theorem scale_apply (c : ℝ) (K : SymmetricKernel Ω) (x y : Ω) :
    K.scale c x y = c * K x y := rfl

@[simp] theorem edgeValue_scale (c : ℝ) (K : SymmetricKernel Ω)
    (x : V → Ω) (e : Sym2 V) :
    (K.scale c).edgeValue x e = c * K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

/-- Finite probability weights; zero weights are deliberately allowed. -/
structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- Product mass of one vertex assignment. -/
def assignmentMass [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) : ℝ :=
  ∏ v, μ.weight (x v)

theorem assignmentMass_nonneg [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) :
    0 ≤ μ.assignmentMass x :=
  Finset.prod_nonneg fun _ _ => μ.nonneg _

@[simp] theorem sum_assignmentMass [Fintype V] (μ : FiniteProbability Ω) :
    ∑ x : V → Ω, μ.assignmentMass x = 1 := by
  unfold assignmentMass
  rw [← Fintype.prod_sum]
  simp [μ.total]

/-- The edge integral of a finite weighted kernel. -/
def mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∑ x, ∑ y, μ.weight x * μ.weight y * K x y

/-- Markov row normalization on the support of the probability measure. -/
def IsMarkov (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ x, μ.weight x ≠ 0 → ∑ y, μ.weight y * K x y = 1

theorem mean_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ μ.mean K := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (hK x y)

@[simp] theorem mean_const (μ : FiniteProbability Ω) (c : ℝ) :
    μ.mean (SymmetricKernel.const c) = c := by
  simp only [mean, SymmetricKernel.const_apply, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [μ.total]
  ring

theorem mean_eq_one (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) : μ.mean K = 1 := by
  calc
    μ.mean K = ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x, μ.weight x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp [hx]
      · rw [hK x hx, mul_one]
    _ = 1 := μ.total

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- Homomorphism density as a finite expectation over all vertex maps.
The product is over undirected edges, so no edge is counted twice. -/
noncomputable def finiteDensity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) : ℝ := by
  classical
  exact ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e

theorem finiteDensity_nonneg (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ finiteDensity H μ K := by
  classical
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (μ.assignmentMass_nonneg x)
    (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)

@[simp] theorem finiteDensity_const (H : SimpleGraph V) (μ : FiniteProbability Ω) (c : ℝ) :
    finiteDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [← Finset.sum_mul, μ.sum_assignmentMass, one_mul]
  exact congrArg (c ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

@[simp] theorem finiteDensity_bot (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (⊥ : SimpleGraph V) μ K = 1 := by
  classical
  simp [finiteDensity, SimpleGraph.edgeFinset]

theorem finiteDensity_scale (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    finiteDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * finiteDensity H μ K := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Density

end KNRSKernels

end


-- ===== module Projects.HG.KNRS.Activation =====
section

/-! # Exact overlap moments of the half law -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
open KNRSKernels
noncomputable section

def draw (e : Link) (σ : Bool) : FiniteProbability Draw where
  weight := drawWeight e σ
  nonneg := draw_nonneg e σ
  total := draw_total e σ

def active (e : Link) (d : Draw) (γ : Link) := if γ ∈ mask e d.1 then sign (d.2 γ) else 0

def phi (e : Link) (s : Mask) (d : Draw) := ∏ γ ∈ s, active e d γ

def moment (e : Link) (σ : Bool) (s t : Mask) :=
  ∑ d, drawWeight e σ d * (phi e s d * phi e t d)

theorem phi_eq (e : Link) (s : Mask) (d : Draw) :
    phi e s d = if s ⊆ mask e d.1 then walsh s d.2 else 0 := by
  split
  next h =>
    exact prod_congr rfl fun γ hγ => if_pos (h hγ)
  next h =>
    obtain ⟨γ,hγ,hn⟩ := not_subset.mp h
    exact prod_eq_zero hγ (if_neg hn)

theorem phi_le (e : Link) (s : Mask) (d : Draw) : |phi e s d| ≤ 1 := by
  rw [phi_eq]
  split <;> simp [walsh_abs]

theorem moment_le (e : Link) (σ : Bool) (s t : Mask) : |moment e σ s t| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans_eq (draw_total e σ)
  intro d _
  rw [abs_mul,abs_mul,abs_of_nonneg (draw_nonneg e σ d)]
  exact mul_le_of_le_one_right (draw_nonneg _ _ _)
    (mul_le_one₀ (phi_le e _ _) (abs_nonneg _) (phi_le e _ _))

theorem moment_empty (e : Link) (σ : Bool) : moment e σ ∅ ∅ = 1 := by
  simp [moment,phi,draw_total]

theorem branch_calc (e : Link) (σ b : Bool) (s t : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * (phi e s (b,ξ) * phi e t (b,ξ)) =
      if s ∪ t ⊆ mask e b then branchMoment e σ b (s ∆ t) / 2 else 0 := by
  simp only [union_subset_iff]
  by_cases hs : s ⊆ mask e b <;> by_cases ht : t ⊆ mask e b <;>
    simp [phi_eq,hs,ht,walsh_mul,branch_sum]

theorem moment_formula (e : Link) (σ : Bool) (s t : Mask) :
    moment e σ s t =
      (if s ∪ t ⊆ fringe e then branchMoment e σ true (s ∆ t) / 2 else 0) +
      (if s ∪ t ⊆ cover e then branchMoment e σ false (s ∆ t) / 2 else 0) := by
  rw [moment,Fintype.sum_prod_type,Fintype.sum_bool,branch_calc,branch_calc]
  rfl

theorem moment_support {e : Link} {σ : Bool} {s t : Mask} (h : moment e σ s t ≠ 0) :
    s ∪ t ⊆ cover e := by
  by_contra hn
  have hn' : ¬ s ∪ t ⊆ fringe e := fun hs => hn (hs.trans (erase_subset _ _))
  exact h (by rw [moment_formula, if_neg hn', if_neg hn, add_zero])

theorem moment_disjoint (e : Link) (σ : Bool) {s t : Mask} (hd : Disjoint s t)
    (hn : ¬ (s = ∅ ∧ t = ∅)) : moment e σ s t = 0 := by
  have hu : s ∪ t ≠ ∅ := by simpa using hn
  rw [moment_formula,symmDiff_eq_union hd]
  by_cases he : fringe e = s ∪ t
  · rw [← he, if_pos (Subset.rfl),if_pos (show fringe e ⊆ cover e from erase_subset _ _)]
    cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]
  · simp [branchMoment,hu,he]

theorem moment_first (e : Link) (σ : Bool) {s : Mask} (hn : s ≠ ∅) :
    ∑ d, drawWeight e σ d * phi e s d = 0 := by
  simpa [moment,phi] using moment_disjoint e σ (disjoint_empty_right s) (by simp [hn])

theorem moment_symm (e : Link) (σ : Bool) (s t : Mask) : moment e σ s t = moment e σ t s :=
  sum_congr rfl fun d _ => by rw [mul_comm (phi e s d)]

theorem moment_cross (e : Link) (σ : Bool) :
    moment e σ (boundary (sideA e)) (boundary (sideB e)) = sign σ / 4 := by
  have hn : ¬ cover e ⊆ fringe e := fun h => notMem_erase e _ (h (in_cover e))
  rw [moment_formula,fringe_eq]
  change (if cover e ⊆ fringe e then _ else _) + (if cover e ⊆ cover e then _ else _) = _
  rw [if_neg hn,if_pos (Subset.rfl),zero_add]
  cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]

theorem moment_target (b : Corner) (e : Link) (σ : Bool) :
    moment (move b e) σ (target b (sideA e)) (target b (sideB e)) = sign σ / 4 := by
  unfold target
  rcases moved_sides b e with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,moment_cross]
  · rw [ha,hb,moment_symm,moment_cross]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Charges =====
section

/-! # Splitting the score deficit between the two ends

The endpoint in class 1 or 5 pays no penalty. Its equal-type middle
step therefore has precisely the same exponential factor as predicted by
the vertex and edge scores.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def central (c : Class) := c = 1 ∨ c = 5

variable {F : Type} [Field F] (P : Score)

theorem not_both_central (t : Tag F) :
    ¬ (central (kind (left t)) ∧ central (kind (right t))) := by
  rcases t with ⟨x,i⟩|w
  · exact fun h => (by decide : ¬ ((0:Class) = 1 ∨ (0:Class) = 5)) h.1
  · have he : ∀ i, i ≠ (0 : Hue) → ¬ (outerClass i = 1 ∨ outerClass i = 5) := by decide
    exact fun h => he _ w.1.property h.1

def gap (t : Tag F) := P.pair (kind (left t)) (kind (left t)) +
    P.pair (kind (right t)) (kind (right t)) - 2 * P.pair (kind (left t)) (kind (right t))

def charge (a : Atom F) (t : Tag F) :=
  if central (kind a) then 0
  else if central (kind (left t)) ∨ central (kind (right t)) then gap P t else gap P t / 2

theorem charge_nonneg (a : Atom F) (t : Tag F) : 0 ≤ charge P a t := by
  have h : 0 ≤ gap P t := sub_nonneg.mpr (P.diag _ _)
  unfold charge
  split_ifs <;> linarith

theorem charge_sum (t : Tag F) : charge P (left t) t + charge P (right t) t = gap P t := by
  have h := not_both_central t
  unfold charge
  by_cases ha : central (kind (left t)) <;> by_cases hb : central (kind (right t)) <;>
    simp_all

def topScore := ∑ c : Class, |P.pair c c|

theorem diagonal_le (c : Class) : P.pair c c ≤ topScore P :=
  (le_abs_self _).trans (single_le_sum (fun i _ => abs_nonneg (P.pair i i)) (mem_univ c))

def power (a : Atom F) (t : Tag F) := (P.pair (kind a) (kind a) - topScore P - charge P a t)/2

def rate (ρ : ℝ) (a : Atom F) (t : Tag F) :=
  if incident a t then Real.exp (ρ * power P a t) else 0

def attenuation (ρ : ℝ) (a b : Atom F) (t : Tag F) :=
  if a = b then Real.exp (-(ρ * charge P a t)) else 1

theorem rate_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    rate P ρ a t ∈ Set.Icc (0:ℝ) 1 := by
  have h : power P a t ≤ 0 := by
    unfold power
    linarith [diagonal_le P (kind a),charge_nonneg P a t]
  unfold rate
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ h)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem attenuation_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Atom F) (t : Tag F) :
    attenuation P ρ a b t ∈ Set.Icc (0:ℝ) 1 := by
  unfold attenuation
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hρ (charge_nonneg P a t)))⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem attenuation_pinned (ρ : ℝ) {f : Node → Atom F} (hf : Pinned f)
    (s : Step) (t : Tag F) : attenuation P ρ (f (src s)) (f (dst s)) t = 1 := by
  unfold attenuation
  split
  next he =>
    have hx := (hf _).symm.trans ((congrArg kind he).trans (hf _))
    have ha : central (kind (f (src s))) := by
      rw [hf]
      exact same_kind s.1 s.2 hx
    simp [charge,ha]
  · rfl

theorem power_sum {a b : Atom F} {t : Tag F} (ht : joins a b t) :
    power P a t + power P b t = P.pair (kind a) (kind b) - topScore P := by
  have he := charge_sum P t
  unfold gap at he
  unfold power
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linarith
  · rw [P.symm (kind (right t)) (kind (left t))]
    linarith

theorem rate_product (ρ : ℝ) {a b : Atom F} {t : Tag F} (ht : common a b t) :
    rate P ρ a t * rate P ρ b t =
      Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P)) * attenuation P ρ a b t := by
  rw [rate,rate,if_pos ht.1,if_pos ht.2,← Real.exp_add,← mul_add]
  unfold attenuation
  by_cases he : a = b
  · subst b
    rw [if_pos rfl,← Real.exp_add]
    unfold power
    congr 1
    ring
  · rw [if_neg he, mul_one,power_sum P (common_joins ht he)]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Coupling =====
section

/-! # Merging the two half laws at a common tag -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def overlapAt (a b : Atom F) (s t : Mask) (k : Tag F) : ℝ :=
  moment (owner k) (pole a k) s t * moment (owner k) (pole b k) s t

def coupling (a b : Atom F) (s t : Mask) :=
  ∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b s t k.val

def factor (f : Node → Atom F) (β : Pattern) (s : Step) : ℝ :=
  coupling P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

omit [Fintype F] [Field F] in
theorem overlap_bound (a b : Atom F) (s t : Mask) (k : Tag F) :
    |overlapAt a b s t k| ≤ 1 := by
  rw [overlapAt,abs_mul]
  exact mul_le_one₀ (moment_le ..) (abs_nonneg _) (moment_le ..)

theorem coupling_bound (hρ : 0 ≤ ρ) (a b : Atom F) (s t : Mask) :
    |coupling P ρ a b s t| ≤ (Nat.card (both a b) : ℝ) := by
  unfold coupling
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.card_eq_fintype_card]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro k _
  have he := attenuation_range P hρ a b k.val
  rw [abs_mul,abs_of_nonneg he.1]
  exact mul_le_one₀ he.2 (abs_nonneg _) (overlap_bound ..)

theorem coupling_support {a b : Atom F} {s t : Mask}
    (h : coupling P ρ a b s t ≠ 0) :
    ∃ k : Tag F, common a b k ∧ s ∪ t ⊆ cover (owner k) ∧
      (Disjoint s t → s = ∅ ∧ t = ∅) := by
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).2).1
  refine ⟨k.val,k.property,moment_support hm,?_⟩
  intro hd
  by_contra hn
  exact hm (moment_disjoint _ _ hd hn)

theorem coupling_live (u : Live F) (s : Step) :
    factor P ρ (liveMap u) (target u.1) s =
      (multiplicity F s : ℝ) * (sign (stepMark u.1 s) / 16) := by
  let a := liveMap u (src s)
  let b := liveMap u (dst s)
  let f := target u.1 (sideA s.1)
  let g := target u.1 (sideB s.1)
  have he (k : both a b) :
      attenuation P ρ a b k.val * overlapAt a b f g k.val = sign (stepMark u.1 s) / 16 := by
    have hh := live_owner u s k.property
    have hs := live_pair u s k.property
    dsimp only [a,b,f,g,overlapAt]
    rw [attenuation_pinned P ρ (live_good u).1 s, one_mul,hh,moment_target,moment_target,← hs]
    ring
  change (∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b f g k.val) = _
  have hc : Fintype.card (both a b) = multiplicity F s := by
    rw [← Nat.card_eq_fintype_card]
    exact (live_good u).count s
  simp only [he,sum_const,card_univ,hc,nsmul_eq_mul]

def patternTerm (f : Node → Atom F) (β : Pattern) := ∏ s, factor P ρ f β s

theorem term_allowed {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    ∀ s : Step, allowed (f (src s)) (f (dst s)) := by
  intro s
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,hk,_⟩ := coupling_support P ρ hn
  exact common_allowed hk

theorem term_linked {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    Linked β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,_,_,hk⟩ := coupling_support P ρ hn
  exact hk

theorem live_fits {u : Live F} {β : Pattern} (h : patternTerm P ρ (liveMap u) β ≠ 0) :
    Fits u.1 β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨t,ht,hk,_⟩ := coupling_support P ρ hn
  rw [live_owner u s ht] at hk
  exact hk

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.PatternSum =====
section

/-! # Signed leading terms and absolute bounds -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def blank : Pattern := fun _ => ∅
def leading (f : Node → Atom F) :=
  ∑ β : Pattern, if β = blank then 0 else patternTerm P ρ f β

def repetitions (F : Type) [Fintype F] := ∏ s, (multiplicity F s : ℝ)

theorem repetitions_pos : 0 < repetitions F := by
  apply prod_pos
  intro s _
  unfold multiplicity
  split <;> positivity

theorem live_exact (u : Live F) :
    leading P ρ (liveMap u) = -(repetitions F / 16^24) := by
  have ht : target u.1 ≠ blank := fun he => boundary_nonempty _ (congrFun he 0)
  unfold leading
  rw [sum_eq_single (target u.1)]
  · rw [if_neg ht,patternTerm]
    simp only [coupling_live,prod_mul_distrib,prod_div_distrib,product_mark,prod_const,
      card_univ,steps]
    unfold repetitions
    ring
  · intro β _ hne
    split
    · rfl
    next hb =>
      by_contra hn
      exact hne (pattern_unique (live_fits P ρ hn) (term_linked P ρ hn) hb)
  · simp

theorem leading_zero {f : Node → Atom F} (hf : Pinned f) (hg : ¬ Good f) :
    leading P ρ f = 0 := by
  apply sum_eq_zero
  intro β _
  split
  · rfl
  · exact by_contra fun hn => hg ⟨hf,term_allowed P ρ hn⟩

theorem leading_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 *
      ∏ s : Step, (Nat.card (both (f (src s)) (f (dst s))) : ℝ) := by
  let r (s : Step) := (Nat.card (both (f (src s)) (f (dst s))) : ℝ)
  have hb (β : Pattern) : |if β = blank then 0 else patternTerm P ρ f β| ≤ ∏ s, r s := by
    split
    · rw [abs_zero]
      exact prod_nonneg fun _ _ => Nat.cast_nonneg _
    · rw [patternTerm,abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _)
        (fun s _ => coupling_bound P ρ hρ _ _ _ _)
  unfold leading
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun β _ => hb β)).trans_eq ?_)
  rw [sum_const,card_univ,pattern_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem good_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) (hg : Good f) :
    |leading P ρ f| ≤ 2^24 * repetitions F := by
  simpa only [hg.count,repetitions] using leading_bound P ρ (f := f) hρ

theorem all_bound (f : Node → Atom F) (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 * (Fintype.card (Tag F) : ℝ)^24 := by
  refine (leading_bound P ρ hρ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (Fintype.card (Tag F) : ℝ)^24 =
      ∏ _s : Step, (Fintype.card (Tag F) : ℝ) := by rw [prod_const,card_univ,steps]
  rw [he]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro s _
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Dominance =====
section

/-! # The extra free current dominates every folded contribution -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assembleBoth : Live F ⊕ Fold F → {f : Node → Atom F // Good f}
  | .inl u => ⟨liveMap u, live_good u⟩
  | .inr v => ⟨foldMap v, fold_good v⟩

omit [Fintype F] in
theorem assemble_bijective (h2 : (2:F) ≠ 0) : Function.Bijective (assembleBoth (F := F)) := by
  constructor
  · rintro (u|u) (v|v) he
    · exact congrArg Sum.inl (live_inj (congrArg Subtype.val he))
    · exact (live_ne_fold u v (congrArg Subtype.val he)).elim
    · exact (live_ne_fold v u (congrArg Subtype.val he.symm)).elim
    · exact congrArg Sum.inr (fold_inj (congrArg Subtype.val he))
  · rintro ⟨f,hf⟩
    rcases (good_iff h2 f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr v,rfl⟩

theorem good_sum (h2 : (2:F) ≠ 0) (a : (Node → Atom F) → ℝ) :
    ∑ f : {f : Node → Atom F // Good f}, a f.val =
    (∑ u : Live F, a (liveMap u)) + ∑ v : Fold F, a (foldMap v) := by
  rw [← (Equiv.ofBijective _ (assemble_bijective h2)).sum_comp (fun f => a f.val),
    Fintype.sum_sum_type]
  rfl

omit [Field F] in
theorem counts :
    Fintype.card (Live F) = Fintype.card (Fold F) * Fintype.card F := by
  simp only [Live,Fold,Fintype.card_prod,mul_assoc]

def Large (F : Type) [Fintype F] := (2:ℝ)^24 * 16^24 < Fintype.card F

theorem dominance (h2 : (2:F) ≠ 0) (hl : Large F) (hρ : 0 ≤ ρ) :
    ∑ f : {f : Node → Atom F // Good f}, leading P ρ f.val < 0 := by
  rw [good_sum h2 (leading P ρ)]
  have hm := repetitions_pos (F := F)
  have hn : 0 < (Fintype.card (Fold F) : ℝ) := by positivity
  have hf (v : Fold F) : leading P ρ (foldMap v) ≤ 2^24 * repetitions F :=
    (le_abs_self _).trans (good_bound P ρ hρ (fold_good v))
  refine (add_le_add le_rfl (sum_le_sum (fun v _ => hf v))).trans_lt ?_
  simp only [live_exact, sum_const,card_univ,nsmul_eq_mul,counts,Nat.cast_mul]
  have he : (Fintype.card F : ℝ) / 16^24 > 2^24 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 16^24)).mpr hl
  calc
    _ = (Fintype.card (Fold F) : ℝ) * repetitions F *
        (2^24 - (Fintype.card F : ℝ) / 16^24) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hn hm) (sub_neg.mpr he)

theorem auxiliary_field : ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p),
    (2 : ZMod p) ≠ 0 ∧ Large (ZMod p) := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (2^24 * 16^24 + 1)
  letI : Fact (Nat.Prime p) := ⟨hq⟩
  refine ⟨p,inferInstance,?_,?_⟩
  · rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · unfold Large
    rw [ZMod.card]
    exact_mod_cast (show 2^24 * 16^24 < p by omega)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Negative =====
section

/-! # Choosing the auxiliary prime, score and finite pinning strength -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open Filter
open scoped Topology

def relative (f : Node → Atom F) : ℝ :=
  Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) * leading P ρ f

theorem relative_good {f : Node → Atom F} (h : Good f) :
    relative P ρ f = leading P 0 f := by
  have hf : kind ∘ f = cls := funext h.1
  rw [relative,hf,sub_self,mul_zero,Real.exp_zero,one_mul]
  apply sum_congr rfl
  intro β _
  split
  · rfl
  apply prod_congr rfl
  intro s _
  unfold factor coupling
  apply sum_congr rfl
  intro k _
  rw [attenuation_pinned P ρ h.1,attenuation_pinned P 0 h.1]

theorem relative_bad (hp : Pins P) {f : Node → Atom F} (h : ¬ Good f) :
    Tendsto (fun r : ℝ => relative P r f) atTop (𝓝 0) := by
  by_cases hf : Pinned f
  · simp only [relative,leading_zero P _ hf h,mul_zero]
    exact tendsto_const_nhds
  have hn : kind ∘ f ≠ cls := fun he => hf (fun x => congrFun he x)
  let d := P.total (kind ∘ f) - P.total cls
  have hd : d < 0 := sub_neg.mpr (hp _ hn)
  let M := (2:ℝ)^24 * (Fintype.card (Tag F) : ℝ)^24
  have he : Tendsto (fun r : ℝ => Real.exp (r*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg hd).mpr tendsto_id)
  have hl : Tendsto (fun r : ℝ => Real.exp (r*d)*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hl.neg) hl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hb : |relative P r f| ≤ Real.exp (r*d)*M := by
      rw [relative,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (all_bound P r f hr) (Real.exp_pos _).le
    exact (abs_le.mp hb).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (all_bound P r f hr)) (Real.exp_pos _).le

theorem relative_limit (hp : Pins P) :
    Tendsto (fun r : ℝ => ∑ f : Node → Atom F, relative P r f) atTop
      (𝓝 (∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val)) := by
  let S := ∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val
  have hb : Tendsto (fun r : ℝ => ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum
      (univ : Finset {f : Node → Atom F // ¬ Good f}) (fun f _ => relative_bad P hp f.property)
  have ht : Tendsto (fun r : ℝ => S + ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 S) := by simpa only [add_zero] using hb.const_add S
  apply ht.congr'
  filter_upwards with r
  rw [← Fintype.sum_subtype_add_sum_subtype Good (relative P r)]
  exact congrArg (· + _) (sum_congr rfl fun f _ => (relative_good P r f.property).symm)

theorem negative (hp : Pins P) (h2 : (2:F) ≠ 0) (hl : Large F) :
    ∃ r : ℝ, 0 < r ∧ ∑ f : Node → Atom F, relative P r f < 0 := by
  have ht := (relative_limit (F := F) P hp).eventually
    (gt_mem_nhds (dominance P 0 h2 hl le_rfl))
  exact ((eventually_gt_atTop 0).and ht).exists

theorem pinning_parameters :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ ∑ f : Node → Atom (ZMod p), relative L r f < 0 := by
  obtain ⟨p,hp,h2,hl⟩ := auxiliary_field
  obtain ⟨L,hL⟩ := pinning
  exact ⟨p,hp,L,negative L hL h2 hl⟩

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Switches =====
section

/-! # A switch implements the constant part of each half-kernel -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev Setting := Option Bool
abbrev Switch := Option Draw

def signal : Setting → ℝ
  | none => 0
  | some σ => sign σ

def channel (e : Link) (d : Switch) (γ : Link) : Setting :=
  match d with
  | none => none
  | some u => if γ ∈ mask e u.1 then some (u.2 γ) else none

def amplitude (e : Link) (d : Switch) (s : Mask) := ∏ γ ∈ s, signal (channel e d γ)

theorem amplitude_some (e : Link) (d : Draw) (s : Mask) :
    amplitude e (some d) s = phi e s d := by
  apply prod_congr rfl
  intro γ _
  simp only [channel,active]
  split <;> rfl

theorem amplitude_none (e : Link) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    amplitude e none s * amplitude e none t = 0 := by
  by_cases hs : s = ∅
  · have ht : t ≠ ∅ := fun he => h ⟨hs,he⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    exact mul_eq_zero_of_right _ (prod_eq_zero hi rfl)
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    exact mul_eq_zero_of_left (prod_eq_zero hi rfl) _

def gate (e : Link) (σ : Bool) (r : ℝ) : Switch → ℝ
  | none => 1-r
  | some d => r * drawWeight e σ d

theorem gate_total (e : Link) (σ : Bool) (r : ℝ) : ∑ d, gate e σ r d = 1 := by
  rw [Fintype.sum_option]
  simp only [gate,← mul_sum,draw_total,mul_one,sub_add_cancel]

theorem gate_nonneg (e : Link) (σ : Bool) {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) (d : Switch) :
    0 ≤ gate e σ r d := by
  cases d
  · exact sub_nonneg.mpr h.2
  · exact mul_nonneg h.1 (draw_nonneg _ _ _)

theorem gate_moment (e : Link) (σ : Bool) (r : ℝ) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    ∑ d, gate e σ r d * (amplitude e d s * amplitude e d t) = r * moment e σ s t := by
  rw [Fintype.sum_option,amplitude_none e h,mul_zero,zero_add]
  simp only [gate,amplitude_some,moment,mul_assoc,mul_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

abbrev ChoicePair (F : Type) := Tag F × Switch × Switch

def halfWeight (a : Atom F) (k : Tag F) : Switch → ℝ :=
  gate (owner k) (pole a k) (rate P ρ a k)

def edgeWeight (a b : Atom F) (u : ChoicePair F) :=
  (Fintype.card (Tag F) : ℝ)⁻¹ *
    (halfWeight P ρ a u.1 u.2.1 * halfWeight P ρ b u.1 u.2.2)

theorem tag_pos : 0 < (Fintype.card (Tag F) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inl ((0,0,0),0)⟩)

theorem edge_total (a b : Atom F) : ∑ u, edgeWeight P ρ a b u = 1 := by
  simp only [edgeWeight,Fintype.sum_prod_type,halfWeight,← mul_sum,gate_total,mul_one,
    sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel₀ (tag_pos (F := F)).ne'

def word (u : ChoicePair F) (γ : Link) : Setting × Setting :=
  (channel (owner u.1) u.2.1 γ,channel (owner u.1) u.2.2 γ)

def pairSignal (w : Setting × Setting) := signal w.1 * signal w.2
def maskValue (w : Link → Setting × Setting) (s : Mask) := ∏ γ ∈ s, pairSignal (w γ)

omit [Fintype F] [Field F] in
theorem word_value (u : ChoicePair F) (s : Mask) :
    maskValue (word u) s = amplitude (owner u.1) u.2.1 s * amplitude (owner u.1) u.2.2 s := by
  simp only [maskValue,pairSignal,word,prod_mul_distrib,amplitude]

def edgeMoment (a b : Atom F) (s t : Mask) := ∑ u, edgeWeight P ρ a b u *
    (maskValue (word u) s * maskValue (word u) t)

theorem edge_empty (a b : Atom F) : edgeMoment P ρ a b ∅ ∅ = 1 := by
  simp [edgeMoment,maskValue,edge_total]

theorem edge_raw (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = (Fintype.card (Tag F) : ℝ)⁻¹ *
      ∑ k, rate P ρ a k * rate P ρ b k * overlapAt a b s t k := by
  rw [edgeMoment,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro k _
  let m (a : Atom F) (d : Switch) :=
    halfWeight P ρ a k d * (amplitude (owner k) d s * amplitude (owner k) d t)
  have he (a : Atom F) : ∑ d, m a d = rate P ρ a k * moment (owner k) (pole a k) s t :=
    gate_moment _ _ _ h
  calc
    _ = (Fintype.card (Tag F) : ℝ)⁻¹ * ((∑ d, m a d) * ∑ d, m b d) := by
      rw [Fintype.sum_prod_type,Fintype.sum_mul_sum,mul_sum]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [edgeWeight,word_value,m]
      ring
    _ = _ := by rw [he,he,overlapAt]; ring

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FaceMoments =====
section

/-! # Eliminate the independent edge variables from a face-labelled product -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def mixScale (a b : Atom F) := (Fintype.card (Tag F) : ℝ)⁻¹ *
    Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P))

theorem edge_nonempty (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = mixScale P ρ a b * coupling P ρ a b s t := by
  rw [edge_raw P ρ a b h, mixScale, mul_assoc]
  congr 1
  let v (k : Tag F) := rate P ρ a k * rate P ρ b k * overlapAt a b s t k
  have hn : ∑ k : {k : Tag F // ¬ common a b k}, v k.val = 0 := by
    apply sum_eq_zero
    intro k _
    have hh := k.property
    unfold v rate
    split_ifs with ha hb
    · exact (hh ⟨ha,hb⟩).elim
    all_goals simp
  rw [← Fintype.sum_subtype_add_sum_subtype (common a b) v,hn,add_zero]
  unfold coupling
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold v
  rw [rate_product P ρ k.property,mul_assoc]

def weightFactor (f : Node → Atom F) (β : Pattern) (s : Step) :=
  edgeMoment P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

def totalScale (f : Node → Atom F) :=
  ∏ s : Step, mixScale P ρ (f (src s)) (f (dst s))

theorem weight_not_linked (f : Node → Atom F) {β : Pattern} (hn : ¬ Linked β) :
    (∏ s : Step, weightFactor P ρ f β s) = 0 := by
  unfold Linked at hn
  push Not at hn
  obtain ⟨e,hd,hh⟩ := hn
  have h : ¬ (β (sideA e) = ∅ ∧ β (sideB e) = ∅) := fun he => (hh he.1).ne_empty he.2
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  apply prod_eq_zero (mem_univ s)
  unfold weightFactor
  rw [edge_nonempty P ρ _ _ h]
  apply mul_eq_zero_of_right
  unfold coupling
  apply sum_eq_zero
  intro k _
  simp only [overlapAt,moment_disjoint _ _ hd h,mul_zero]

theorem weight_product (f : Node → Atom F) {β : Pattern} (hne : β ≠ blank) :
    (∏ s : Step, weightFactor P ρ f β s) = totalScale P ρ f * patternTerm P ρ f β := by
  by_cases h : Linked β
  · unfold totalScale patternTerm
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro s _
    exact edge_nonempty P ρ _ _ (fun he => (h.all hne _).ne_empty he.1)
  · rw [weight_not_linked P ρ f h,not_ne_iff.mp (mt (term_linked P ρ) h),mul_zero]

theorem weight_blank (f : Node → Atom F) :
    (∏ s : Step, weightFactor P ρ f blank s) = 1 :=
  prod_eq_one fun _ _ => edge_empty _ _ _ _

theorem face_sum (f : Node → Atom F) :
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s) =
      1 + totalScale P ρ f * leading P ρ f := by
  have he (β : Pattern) :
      (∏ s : Step, weightFactor P ρ f β s) =
        (if β = blank then 1 else 0) +
          totalScale P ρ f * (if β = blank then 0 else patternTerm P ρ f β) := by
    by_cases h : β = blank
    · subst β
      simp [weight_blank]
    · rw [if_neg h,if_neg h,zero_add,weight_product P ρ f h]
  simp only [he,sum_add_distrib, ← mul_sum,leading]
  simp

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.TypeLaw =====
section

/-! # Exact normalization of the type sum and strict inequality for the limiting law -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open KNRSKernels

def normalizer (F : Type) [Fintype F] :=
  ∑ a : Atom F, Real.exp (ρ * P.vertex (kind a))

theorem normalizer_pos : 0 < normalizer P ρ F := by
  unfold normalizer
  exact sum_pos (fun _ _ => Real.exp_pos _) (univ_nonempty)

def typeLaw : FiniteProbability (Atom F) where
  weight a := Real.exp (ρ * P.vertex (kind a)) / normalizer P ρ F
  nonneg _ := div_nonneg (Real.exp_pos _).le (normalizer_pos P ρ).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (normalizer_pos P ρ (F := F)).ne'

def commonScale (F : Type) [Fintype F] :=
  (normalizer P ρ F)⁻¹ ^ 22 * (Fintype.card (Tag F) : ℝ)⁻¹ ^ 24 *
    Real.exp (ρ * (P.total cls - 24 * topScore P))

theorem commonScale_pos : 0 < commonScale P ρ F := by
  unfold commonScale
  exact mul_pos (mul_pos (pow_pos (inv_pos.mpr (normalizer_pos P ρ)) _)
    (pow_pos (inv_pos.mpr tag_pos) _)) (Real.exp_pos _)

theorem scale_assignment (f : Node → Atom F) :
    (typeLaw P ρ).assignmentMass f * totalScale P ρ f =
      commonScale P ρ F * Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
  simp only [FiniteProbability.assignmentMass,typeLaw,div_eq_mul_inv,totalScale,mixScale,
    prod_mul_distrib,prod_const,card_univ,order,steps,← Real.exp_sum,← mul_sum,
    sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_ofNat,commonScale]
  let v := ∑ x, P.vertex (kind (f x))
  let m := ∑ s : Step, P.pair (kind (f (src s))) (kind (f (dst s)))
  have he : Real.exp (ρ * v) * Real.exp (ρ * (m - 24 * topScore P)) =
      Real.exp (ρ * (P.total cls - 24 * topScore P)) *
        Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
    rw [← Real.exp_add,← Real.exp_add]
    change Real.exp _ = Real.exp (_ + ρ * (v+m - P.total cls))
    congr 1
    ring
  rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), ← he]
  ring

def limitValue (F : Type) [Field F] [Fintype F] : ℝ :=
  ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s)

theorem limit_formula :
    limitValue P ρ F = 1 + commonScale P ρ F *
      ∑ f : Node → Atom F, relative P ρ f := by
  unfold limitValue
  simp only [face_sum,mul_add,mul_one,sum_add_distrib]
  rw [mul_sum]
  congr 1
  · unfold FiniteProbability.assignmentMass
    rw [← Fintype.prod_sum]
    simp only [FiniteProbability.total,prod_const_one]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc,scale_assignment,mul_assoc,relative]

theorem negative_limit (h : ∑ f : Node → Atom F, relative P ρ f < 0) :
    limitValue P ρ F < 1 := by
  rw [limit_formula]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (commonScale_pos P ρ) h)

theorem exists_negative_limit :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ limitValue L r (ZMod p) < 1 := by
  obtain ⟨p,hp,L,r,hr,h⟩ := pinning_parameters
  exact ⟨p,hp,L,r,hr,negative_limit L r h⟩

end
end HG.KNRS.Tetra

end


-- ===== module Support.Kernels.FinitePositivity =====
section

/-!
# Positivity of finite weighted kernels

Positive semidefiniteness uses the matrix of the weighted quadratic form.
Consequently zero-mass states impose no extra restrictions on the kernel.
-/

open scoped BigOperators
open Matrix

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant-one kernel. -/
def centered (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => K x y - 1, fun x y => by
    change K x y - 1 = K y x - 1
    rw [K.symm x y]⟩

@[simp] theorem centered_apply (K : SymmetricKernel Ω) (x y : Ω) :
    K.centered x y = K x y - 1 := rfl

theorem isHermitian (K : SymmetricKernel Ω) : Matrix.IsHermitian K.val := by
  apply Matrix.IsHermitian.ext
  intro x y
  simpa only [star_trivial] using K.symm y x

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Integration of a real function against the finite probability weights. -/
def integral (μ : FiniteProbability Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

@[simp] theorem integral_one (μ : FiniteProbability Ω) :
    μ.integral (fun _ => 1) = 1 := by
  simpa only [integral, mul_one] using μ.total

/-- The matrix representing the weighted kernel quadratic form. -/
def weightedMatrix (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Matrix Ω Ω ℝ :=
  fun x y => μ.weight x * K x y * μ.weight y

theorem weightedMatrix_isHermitian (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    (μ.weightedMatrix K).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [weightedMatrix, star_trivial]
  rw [K.symm y x]
  ring

/-- Operator PSD for finite probability weights, including weights equal to zero. -/
def IsPSD (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  (μ.weightedMatrix K).PosSemidef

/-- The finite weighted bilinear form of a kernel. -/
def bilinear (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (f g : Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, μ.weight x * f x * K x y * μ.weight y * g y

theorem weightedMatrix_quadratic (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f : Ω → ℝ) :
    star f ⬝ᵥ (μ.weightedMatrix K *ᵥ f) = μ.bilinear K f f := by
  simp only [dotProduct, Matrix.mulVec, weightedMatrix, bilinear, Pi.star_apply,
    star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_iff_bilinear_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.IsPSD K ↔ ∀ f : Ω → ℝ, 0 ≤ μ.bilinear K f f := by
  simp only [IsPSD, Matrix.posSemidef_iff_dotProduct_mulVec,
    μ.weightedMatrix_isHermitian K, true_and, μ.weightedMatrix_quadratic K]

theorem bilinear_symm (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : μ.bilinear K f g = μ.bilinear K g f := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [K.symm y x]
  ring

theorem bilinear_sub_const_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K (fun x => f x - c) g =
      μ.bilinear K f g - c * μ.bilinear K (fun _ => 1) g := by
  simp only [bilinear, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_sub_const_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K f (fun x => g x - c) =
      μ.bilinear K f g - c * μ.bilinear K f (fun _ => 1) := by
  rw [μ.bilinear_symm K f, μ.bilinear_sub_const_left,
    μ.bilinear_symm K g f, μ.bilinear_symm K (fun _ => 1) f]

theorem bilinear_one_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K f (fun _ => 1) = μ.integral f := by
  calc
    μ.bilinear K f (fun _ => 1) =
        ∑ x, μ.weight x * f x * (∑ y, μ.weight y * K x y) := by
      simp only [bilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = μ.integral f := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp only [hx, zero_mul]
      · rw [hK x hx, mul_one]

theorem bilinear_one_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K (fun _ => 1) f = μ.integral f := by
  rw [μ.bilinear_symm, μ.bilinear_one_right K hK]

theorem bilinear_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K.centered f g = μ.bilinear K f g - μ.integral f * μ.integral g := by
  have hprod : μ.integral f * μ.integral g =
      ∑ x, ∑ y, μ.weight x * f x * μ.weight y * g y := by
    unfold integral
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod]
  simp only [bilinear, SymmetricKernel.centered_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_centered_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K.centered f f =
      μ.bilinear K (fun x => f x - μ.integral f) (fun x => f x - μ.integral f) := by
  rw [μ.bilinear_centered, μ.bilinear_sub_const_left,
    μ.bilinear_sub_const_right, μ.bilinear_sub_const_right,
    μ.bilinear_one_right K hK, μ.bilinear_one_left K hK,
    μ.bilinear_one_right K hK, μ.integral_one]
  ring

/-- A PSD Markov kernel remains PSD after subtracting the constant-one kernel.
Only rows on the support of the probability measure are normalized. -/
theorem isPSD_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hPSD : μ.IsPSD K) (hMarkov : μ.IsMarkov K) : μ.IsPSD K.centered := by
  apply (μ.isPSD_iff_bilinear_nonneg K.centered).2
  intro f
  rw [μ.bilinear_centered_diagonal K hMarkov]
  exact (μ.isPSD_iff_bilinear_nonneg K).1 hPSD _

theorem bilinear_eq_weighted_dotProduct (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K f g =
      (fun x => μ.weight x * f x) ⬝ᵥ (K.val *ᵥ fun y => μ.weight y * g y) := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_of_posSemidef (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : Matrix.PosSemidef K.val) : μ.IsPSD K := by
  apply (μ.isPSD_iff_bilinear_nonneg K).2
  intro f
  rw [μ.bilinear_eq_weighted_dotProduct]
  simpa only [star_trivial] using
    hK.dotProduct_mulVec_nonneg (fun x => μ.weight x * f x)

/-- With positive weight at every state, weighted operator PSD is ordinary matrix PSD. -/
theorem isPSD_iff_posSemidef_of_positive (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hμ : ∀ x, 0 < μ.weight x) : μ.IsPSD K ↔ Matrix.PosSemidef K.val := by
  refine ⟨fun hK => ?_, μ.isPSD_of_posSemidef K⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg K.isHermitian
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * f x
  have hg : (fun x => μ.weight x * g x) = f := by
    funext x
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hμ x)), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  simpa only [star_trivial] using h

end FiniteProbability


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteMeasure =====
section

/-!
# Finite probabilities as Mathlib measures

The measure is constructed through `PMF.ofFintype`. On a finite measurable
space with measurable singletons, every real function has exactly the
weighted integral used by the finite-kernel layer. Zero weights are allowed.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels
namespace FiniteProbability

variable {Ω Λ : Type*} [Fintype Ω]

/-- The Mathlib probability mass function associated to the real weights. -/
noncomputable def toPMF (μ : FiniteProbability Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (μ.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.total]
    exact ENNReal.ofReal_one)

@[simp] theorem toPMF_apply (μ : FiniteProbability Ω) (x : Ω) :
    μ.toPMF x = ENNReal.ofReal (μ.weight x) := rfl

/-- The probability measure associated to the finite weights. -/
noncomputable def toMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) : Measure Ω :=
  μ.toPMF.toMeasure

instance toMeasure_isProbabilityMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) :
    IsProbabilityMeasure μ.toMeasure := by
  change IsProbabilityMeasure μ.toPMF.toMeasure
  infer_instance

section Discrete

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

@[simp] theorem toMeasure_singleton (μ : FiniteProbability Ω) (x : Ω) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weight x) := by
  exact μ.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)

theorem toMeasure_eq_sum_dirac (μ : FiniteProbability Ω) :
    μ.toMeasure = ∑ x, ENNReal.ofReal (μ.weight x) • Measure.dirac x := by
  simpa only [Measure.sum_fintype, μ.toMeasure_singleton] using
    (Measure.sum_smul_dirac μ.toMeasure).symm

theorem integrable_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    Integrable f μ.toMeasure := Integrable.of_finite

/-- The Bochner integral is exactly the finite weighted integral. -/
theorem integral_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.integral f := by
  simp only [toMeasure, PMF.integral_eq_sum, toPMF_apply,
    ENNReal.toReal_ofReal (μ.nonneg _), smul_eq_mul, integral]

section Product

variable [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

@[simp] theorem toMeasure_prod_singleton (μ : FiniteProbability Ω)
    (ν : FiniteProbability Λ) (x : Ω) (y : Λ) :
    (μ.toMeasure.prod ν.toMeasure) {(x, y)} =
      ENNReal.ofReal (μ.weight x * ν.weight y) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    μ.toMeasure_singleton, ν.toMeasure_singleton, ENNReal.ofReal_mul (μ.nonneg x)]

/-- Integration over the product measure is the double weighted sum. -/
theorem integral_prod_toMeasure (μ : FiniteProbability Ω) (ν : FiniteProbability Λ)
    (f : Ω × Λ → ℝ) :
    ∫ z, f z ∂(μ.toMeasure.prod ν.toMeasure) =
      ∑ x, ∑ y, μ.weight x * ν.weight y * f (x, y) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, measureReal_def, toMeasure_prod_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (μ.nonneg _) (ν.nonneg _)), smul_eq_mul]

end Product

/-- The finite kernel mean agrees with its integral on the host square. -/
theorem integral_kernel_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    ∫ z : Ω × Ω, K z.1 z.2 ∂(μ.toMeasure.prod μ.toMeasure) = μ.mean K := by
  rw [μ.integral_prod_toMeasure μ]
  rfl

end Discrete

end FiniteProbability


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteTensor =====
section

/-!
# Tensor products of finite weighted kernels

The density identity is algebraic and retains zero-mass states, empty target
vertex types, and all simple graphs. Markov normalization is only required
on the support of each probability measure.
-/

open scoped BigOperators

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- The tensor product multiplies the kernel values in the two coordinates. -/
def tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    SymmetricKernel (Ω × Ξ) where
  val x y := K x.1 y.1 * L x.2 y.2
  symm x y := by rw [K.symm x.1 y.1, L.symm x.2 y.2]

@[simp] theorem tensor_apply (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x y : Ω × Ξ) : K.tensor L x y = K x.1 y.1 * L x.2 y.2 := rfl

theorem tensor_nonneg (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : ∀ x y, 0 ≤ K x y) (hL : ∀ x y, 0 ≤ L x y) (x y : Ω × Ξ) :
    0 ≤ K.tensor L x y :=
  mul_nonneg (hK x.1 y.1) (hL x.2 y.2)

@[simp] theorem edgeValue_tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x : V → Ω × Ξ) (e : Sym2 V) :
    (K.tensor L).edgeValue x e =
      K.edgeValue (fun v => (x v).1) e * L.edgeValue (fun v => (x v).2) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ]

/-- Independent product of finite probability weights. -/
def prod (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) :
    FiniteProbability (Ω × Ξ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ν.total, mul_one, μ.total]

@[simp] theorem prod_weight (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (x : Ω × Ξ) : (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := rfl

@[simp] theorem assignmentMass_prod [Fintype V]
    (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) (x : V → Ω × Ξ) :
    (μ.prod ν).assignmentMass x =
      μ.assignmentMass (fun v => (x v).1) * ν.assignmentMass (fun v => (x v).2) := by
  simp only [assignmentMass, prod_weight, Finset.prod_mul_distrib]

/-- Every tensor row integral is the product of its two row integrals. -/
theorem tensor_row (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) (x : Ω × Ξ) :
    (∑ y, (μ.prod ν).weight y * K.tensor L x y) =
      (∑ y, μ.weight y * K x.1 y) * (∑ y, ν.weight y * L x.2 y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [prod_weight, SymmetricKernel.tensor_apply]
  ring

theorem mean_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    (μ.prod ν).mean (K.tensor L) = μ.mean K * ν.mean L := by
  calc
    (μ.prod ν).mean (K.tensor L) =
        ∑ x, (μ.prod ν).weight x * (∑ y, (μ.prod ν).weight y * K.tensor L x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : Ω × Ξ,
        (μ.weight x.1 * (∑ y, μ.weight y * K x.1 y)) *
          (ν.weight x.2 * (∑ y, ν.weight y * L x.2 y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [prod_weight, tensor_row]
      ring
    _ = (∑ x, μ.weight x * (∑ y, μ.weight y * K x y)) *
        (∑ x, ν.weight x * (∑ y, ν.weight y * L x y)) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : Ω => μ.weight x * (∑ y, μ.weight y * K x y))
        (fun x : Ξ => ν.weight x * (∑ y, ν.weight y * L x y))).symm
    _ = μ.mean K * ν.mean L := by
      simp only [mean, Finset.mul_sum, mul_assoc]

theorem isMarkov_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : μ.IsMarkov K) (hL : ν.IsMarkov L) :
    (μ.prod ν).IsMarkov (K.tensor L) := by
  intro x hx
  rw [prod_weight] at hx
  rw [tensor_row, hK x.1 (mul_ne_zero_iff.mp hx).1,
    hL x.2 (mul_ne_zero_iff.mp hx).2, mul_one]

end FiniteProbability

/-- Finite homomorphism densities multiply under independent tensor products. -/
theorem finiteDensity_tensor {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    finiteDensity H (μ.prod ν) (K.tensor L) = finiteDensity H μ K * finiteDensity H ν L := by
  classical
  unfold finiteDensity
  calc
    (∑ x : V → Ω × Ξ, (μ.prod ν).assignmentMass x *
        ∏ e ∈ H.edgeFinset, (K.tensor L).edgeValue x e) =
        ∑ x : (V → Ω) × (V → Ξ),
          (μ.assignmentMass x.1 * ∏ e ∈ H.edgeFinset, K.edgeValue x.1 e) *
            (ν.assignmentMass x.2 * ∏ e ∈ H.edgeFinset, L.edgeValue x.2 e) := by
      apply Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow V (fun _ => Ω) (fun _ => Ξ))
      intro x
      simp only [FiniteProbability.assignmentMass_prod, SymmetricKernel.edgeValue_tensor,
        Finset.prod_mul_distrib, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
      ring
    _ = (∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e) *
        (∑ x : V → Ξ, ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : V → Ω => μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)
        (fun x : V → Ξ => ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e)).symm

end KNRSKernels

end


-- ===== module Support.Kernels.FinitePowers =====
section

/-!
# Finite tensor powers

Independent powers are indexed by an arbitrary finite type, including the
empty type. All identities and positivity statements retain zero-mass states.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- The independent kernel power with one coordinate for each element of `I`. -/
def power (K : SymmetricKernel Ω) (I : Type*) [Fintype I] :
    SymmetricKernel (I → Ω) where
  val x y := ∏ i, K (x i) (y i)
  symm x y := by
    apply Finset.prod_congr rfl
    intro i _
    exact K.symm (x i) (y i)

@[simp] theorem power_apply (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (x y : I → Ω) : K.power I x y = ∏ i, K (x i) (y i) := rfl

theorem power_nonneg (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (hK : ∀ x y, 0 ≤ K x y) (x y : I → Ω) : 0 ≤ K.power I x y :=
  Finset.prod_nonneg fun i _ => hK (x i) (y i)

@[simp] theorem edgeValue_power (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    {V : Type*} (x : V → I → Ω) (e : Sym2 V) :
    (K.power I).edgeValue x e = ∏ i, K.edgeValue (fun v => x v i) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Independent product probability on all assignments of `I` to the state space. -/
noncomputable def power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    FiniteProbability (I → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [μ.total, Finset.prod_const_one]

@[simp] theorem power_weight (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    (x : I → Ω) : (μ.power I).weight x = ∏ i, μ.weight (x i) := rfl

@[simp] theorem assignmentMass_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    {V : Type*} [Fintype V] (x : V → I → Ω) :
    (μ.power I).assignmentMass x = ∏ i, μ.assignmentMass (fun v => x v i) := by
  simp only [assignmentMass, power_weight]
  exact Finset.prod_comm

/-- Row integrals multiply over every coordinate, before imposing Markov normalization. -/
theorem power_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (x : I → Ω) :
    (∑ y, (μ.power I).weight y * K.power I x y) =
      ∏ i, ∑ y, μ.weight y * K (x i) y := by
  simp only [power_weight, SymmetricKernel.power_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => μ.weight y * K (x i) y)).symm

theorem mean_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).mean (K.power I) = μ.mean K ^ Fintype.card I := by
  calc
    (μ.power I).mean (K.power I) =
        ∑ x, (μ.power I).weight x * (∑ y, (μ.power I).weight y * K.power I x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : I → Ω, ∏ i, μ.weight (x i) * (∑ y, μ.weight y * K (x i) y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [power_weight, power_row, Finset.prod_mul_distrib]
    _ = ∏ _ : I, ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) :=
      (Fintype.prod_sum (fun (_ : I) x => μ.weight x * (∑ y, μ.weight y * K x y))).symm
    _ = ∏ _ : I, μ.mean K := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = μ.mean K ^ Fintype.card I := by simp only [Finset.prod_const, Finset.card_univ]

theorem isMarkov_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsMarkov K) :
    (μ.power I).IsMarkov (K.power I) := by
  intro x hx
  rw [power_weight] at hx
  rw [power_row]
  apply Finset.prod_eq_one
  intro i hi
  exact hK (x i) ((Finset.prod_ne_zero_iff.mp hx) i hi)

theorem weightedMatrix_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).weightedMatrix (K.power I) =
      fun x y => ∏ i, μ.weightedMatrix K (x i) (y i) := by
  ext x y
  simp only [weightedMatrix, power_weight, SymmetricKernel.power_apply,
    Finset.prod_mul_distrib]

/-- Weighted PSD is preserved by all finite independent powers.
The proof applies Schur products to coordinate lifts of the weighted matrix. -/
theorem isPSD_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsPSD K) :
    (μ.power I).IsPSD (K.power I) := by
  change Matrix.PosSemidef ((μ.power I).weightedMatrix (K.power I))
  rw [weightedMatrix_power]
  have hcoord (i : I) : Matrix.PosSemidef
      (fun x y : I → Ω => μ.weightedMatrix K (x i) (y i)) :=
    (show (μ.weightedMatrix K).PosSemidef from hK).submatrix (fun x : I → Ω => x i)
  have hprod (s : Finset I) : Matrix.PosSemidef
      (fun x y : I → Ω => ∏ i ∈ s, μ.weightedMatrix K (x i) (y i)) := by
    induction s using Finset.induction_on with
    | empty =>
        have h1 := Matrix.posSemidef_vecMulVec_self_star (fun _ : I → Ω => (1 : ℝ))
        have e : (fun x y : I → Ω => ∏ i ∈ (∅ : Finset I), μ.weightedMatrix K (x i) (y i)) =
            Matrix.vecMulVec (fun _ : I → Ω => (1 : ℝ)) (star fun _ : I → Ω => (1 : ℝ)) := by
          funext x y
          simp [Matrix.vecMulVec]
        rw [e]
        exact h1
    | @insert i s hi ih =>
        have h2 := (hcoord i).hadamard ih
        have e : (fun x y : I → Ω => ∏ i ∈ insert i s, μ.weightedMatrix K (x i) (y i)) =
            Matrix.hadamard (fun x y : I → Ω => μ.weightedMatrix K (x i) (y i))
              (fun x y : I → Ω => ∏ i ∈ s, μ.weightedMatrix K (x i) (y i)) := by
          funext x y
          rw [Finset.prod_insert hi]
          rfl
        rw [e]
        exact h2
  exact hprod Finset.univ

end FiniteProbability

/-- Every finite homomorphism density is multiplicative over all power coordinates. -/
theorem finiteDensity_power {Ω V : Type*} [Fintype Ω] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    finiteDensity H (μ.power I) (K.power I) = finiteDensity H μ K ^ Fintype.card I := by
  calc
    finiteDensity H (μ.power I) (K.power I) =
        ∑ x : V → I → Ω, ∏ i,
          μ.assignmentMass (fun v => x v i) * ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => x v i) e := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      simp only [FiniteProbability.assignmentMass_power, SymmetricKernel.edgeValue_power]
      rw [Finset.prod_comm (s := H.edgeFinset) (t := Finset.univ), Finset.prod_mul_distrib]
    _ = ∑ x : I → V → Ω, ∏ i,
        μ.assignmentMass (x i) * ∏ e ∈ H.edgeFinset, K.edgeValue (x i) e := by
      apply Fintype.sum_equiv (Equiv.piComm (fun (_ : V) (_ : I) => Ω))
      intro x
      rfl
    _ = ∏ _ : I, ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e :=
      (Fintype.prod_sum (fun (_ : I) (x : V → Ω) =>
        μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)).symm
    _ = finiteDensity H μ K ^ Fintype.card I := by
      simp only [finiteDensity, Finset.prod_const, Finset.card_univ]

end KNRSKernels

end


-- ===== module Support.Kernels.KernelDensity =====
section

/-!
# Homomorphism density on measurable probability spaces

The definition uses a genuine finite product measure on an arbitrary measurable
host space. The finite-space theorem below identifies it with the weighted
finite sum, including zero weights and the empty target vertex type.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Homomorphism density as a Bochner integral over all vertex assignments.
The definition itself does not require a probability measure or kernel regularity. -/
noncomputable def kernelDensity (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) : ℝ :=
  ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, K.edgeValue x e ∂Measure.pi (fun _ : V => μ)

@[simp] theorem kernelDensity_const (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) :
    kernelDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  simp

@[simp] theorem kernelDensity_bot (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) : kernelDensity (⊥ : SimpleGraph V) μ K = 1 := by
  simp [kernelDensity, SimpleGraph.edgeFinset]

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- The measure associated to the finite independent power is Mathlib's product measure. -/
theorem toMeasure_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    (μ.power I).toMeasure = Measure.pi (fun _ : I => μ.toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [(μ.power I).toMeasure_singleton, power_weight, Measure.pi_singleton]
  simp only [μ.toMeasure_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg (x i))

end FiniteProbability

/-- On finite discrete probability spaces the integral density is exactly the
previous finite weighted density. No positivity or Markov hypothesis on the kernel is needed. -/
theorem kernelDensity_toMeasure [Fintype Ω] [MeasurableSingletonClass Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelDensity H μ.toMeasure K = finiteDensity H μ K := by
  unfold kernelDensity
  rw [← μ.toMeasure_power V, (μ.power V).integral_toMeasure]
  rfl


end KNRSKernels

end


-- ===== module Support.Kernels.KernelAnalytic =====
section

/-!
# Kernel quadratic forms on probability spaces

These definitions use arbitrary measurable probability spaces and an already
chosen pointwise symmetric kernel representative. `KernelRepresentatives.lean`
constructs this representative from an almost-everywhere symmetric kernel.
The finite comparison theorems below assume measurable singletons and allow
zero probability weights.
-/

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral of a symmetric kernel over the host square. -/
noncomputable def kernelMean (μ : Measure Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∫ z : Ω × Ω, K z.1 z.2 ∂μ.prod μ

/-- Nonnegativity of the kernel quadratic form on real `L²` functions. -/
def KernelPSD (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ f : Ω → ℝ, MemLp f 2 μ →
    0 ≤ ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ

/-- Row integrals are one almost everywhere with respect to the host measure. -/
def KernelMarkov (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = 1

/-- Bounded, nonnegative, PSD kernels in the chosen symmetric representative. -/
structure AdmissibleKernel (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop where
  bounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)
  nonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2
  psd : KernelPSD μ K

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Essential boundedness makes the kernel integrable; Fubini then uses the Markov rows. -/
theorem kernelMean_eq_one (K : SymmetricKernel Ω)
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) : kernelMean μ K = 1 := by
  have hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hbounded
  rw [kernelMean, MeasureTheory.integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae hMarkov
    _ = 1 := by simp

@[simp] theorem kernelMean_const (c : ℝ) :
    kernelMean μ (SymmetricKernel.const c) = c := by
  simp only [kernelMean, SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- A nonnegative constant kernel has a nonnegative quadratic form. -/
theorem kernelPSD_const (c : ℝ) (hc : 0 ≤ c) :
    KernelPSD μ (SymmetricKernel.const c) := by
  intro f _
  simp only [SymmetricKernel.const_apply]
  have hfun : (fun z : Ω × Ω => f z.1 * c * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * f z.2)) := by
    funext z
    ring
  rw [hfun, integral_const_mul, integral_prod_mul]
  exact mul_nonneg hc (mul_self_nonneg _)

theorem admissibleKernel_const (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (SymmetricKernel.const c) where
  bounded := memLp_const c
  nonneg := Filter.Eventually.of_forall fun _ => hc
  psd := kernelPSD_const μ c hc

theorem kernelMarkov_one : KernelMarkov μ (SymmetricKernel.const 1) := by
  unfold KernelMarkov
  filter_upwards [] with x
  simp only [SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

end Probability

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- Every real function on the finite discrete host belongs to every `Lᵖ` space. -/
theorem memLp_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ x, ‖f x‖)
  apply Filter.Eventually.of_forall
  intro x
  exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

/-- The integral quadratic form is exactly the finite weighted bilinear form. -/
theorem integral_quadratic_toMeasure (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (f : Ω → ℝ) :
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.toMeasure.prod μ.toMeasure) =
      μ.bilinear K f f := by
  rw [μ.integral_prod_toMeasure μ]
  unfold bilinear
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Analytic PSD and finite weighted PSD coincide without positive-weight assumptions. -/
theorem kernelPSD_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelPSD μ.toMeasure K ↔ μ.IsPSD K := by
  rw [μ.isPSD_iff_bilinear_nonneg K]
  constructor
  · intro h f
    have hf := h f (μ.memLp_toMeasure f 2)
    rwa [μ.integral_quadratic_toMeasure K f] at hf
  · intro h f _
    rw [μ.integral_quadratic_toMeasure K f]
    exact h f

@[simp] theorem kernelMean_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelMean μ.toMeasure K = μ.mean K :=
  μ.integral_kernel_toMeasure K

/-- Almost-everywhere Markov normalization is exactly normalization on positive-mass states. -/
theorem kernelMarkov_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelMarkov μ.toMeasure K ↔ μ.IsMarkov K := by
  unfold KernelMarkov
  rw [ae_iff_of_countable]
  simp only [μ.toMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
  constructor
  · intro h x hx
    have hi := h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))
    rw [μ.integral_toMeasure] at hi
    exact hi
  · intro h x hx
    rw [μ.integral_toMeasure]
    exact h x (ne_of_gt hx)

end FiniteProbability

end KNRSKernels

end


-- ===== module Support.Kernels.KernelScaling =====
section

/-!
# Scaling kernels and subtracting constant kernels

Density scaling holds for every real scalar, including zero and for graphs
without edges. Subtraction of a constant kernel subtracts a rank-one form.
-/

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant kernel `pJ`. -/
def subConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω where
  val x y := K x y - p
  symm x y := congrArg (fun a => a - p) (K.symm x y)

@[simp] theorem subConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.subConst p x y = K x y - p := rfl

/-- Add the constant kernel `pJ`. -/
def addConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω := K.subConst (-p)

@[simp] theorem addConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.addConst p x y = K x y + p := by simp only [addConst, subConst_apply, sub_neg_eq_add]

end SymmetricKernel

variable {Ω V : Type*} [MeasurableSpace Ω]

theorem kernelMean_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (c : ℝ) :
    kernelMean μ (K.scale c) = c * kernelMean μ K := by
  simp only [kernelMean, SymmetricKernel.scale_apply, integral_const_mul]

theorem kernelDensity_scale [Fintype V] (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    kernelDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * kernelDensity H μ K := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const, integral_const_mul]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]

theorem memLp_kernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) p (μ.prod μ)) (c : ℝ) :
    MemLp (fun z : Ω × Ω => K.scale c z.1 z.2) p (μ.prod μ) := hK.const_mul c

theorem kernelPSD_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : KernelPSD μ K) (c : ℝ) (hc : 0 ≤ c) : KernelPSD μ (K.scale c) := by
  intro f hf
  have hfun : (fun z : Ω × Ω => f z.1 * K.scale c z.1 z.2 * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * f z.2)) := by
    funext z
    simp only [SymmetricKernel.scale_apply]
    ring
  rw [hfun, integral_const_mul]
  exact mul_nonneg hc (hK f hf)

theorem admissibleKernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : AdmissibleKernel μ K) (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (K.scale c) where
  bounded := memLp_kernel_scale μ K ∞ hK.bounded c
  nonneg := hK.nonneg.mono fun _ hz => mul_nonneg hc hz
  psd := kernelPSD_scale μ K hK.psd c hc

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem memLp_kernel_subConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.subConst p z.1 z.2) q (μ.prod μ) :=
  hK.sub (memLp_const p)

theorem memLp_kernel_addConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.addConst p z.1 z.2) q (μ.prod μ) :=
  memLp_kernel_subConst μ K q hK (-p)

theorem kernelMean_subConst (K : SymmetricKernel Ω)
    (hK : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (p : ℝ) :
    kernelMean μ (K.subConst p) = kernelMean μ K - p := by
  simp only [kernelMean, SymmetricKernel.subConst_apply]
  rw [integral_sub hK (integrable_const p)]
  simp

omit [IsProbabilityMeasure μ] in
/-- Bounded kernels act integrably on pairs of integrable test functions. -/
theorem integrable_bilinear_of_bounded (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hi := (hf.mul_prod hg).mul_of_top_left hK
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Subtracting `pJ` subtracts `p` times the product of the two test integrals. -/
theorem integral_bilinear_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ z : Ω × Ω, f z.1 * K.subConst p z.1 z.2 * g z.2 ∂μ.prod μ) =
      (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) -
        p * (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := by
  have hfun : (fun z : Ω × Ω => f z.1 * K.subConst p z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - p * (f z.1 * g z.2)) := by
    funext z
    simp only [SymmetricKernel.subConst_apply]
    ring
  rw [hfun, integral_sub (integrable_bilinear_of_bounded μ K hK f g hf hg)
    ((hf.mul_prod hg).const_mul p), integral_const_mul, integral_prod_mul]
  ring

/-- Adding a nonnegative constant to a bounded PSD kernel preserves PSD. -/
theorem kernelPSD_addConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (p : ℝ) (hp : 0 ≤ p) : KernelPSD μ (K.addConst p) := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  rw [SymmetricKernel.addConst, integral_bilinear_subConst μ K hK (-p) f f hf1 hf1]
  simpa only [neg_mul, sub_neg_eq_add, mul_assoc] using
    add_nonneg (hPSD f hf) (mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ)))

/-- Centered positivity implies positivity after restoring a nonnegative constant. -/
theorem kernelPSD_of_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (hp : 0 ≤ p) (hPSD : KernelPSD μ (K.subConst p)) : KernelPSD μ K := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hi := hPSD f hf
  rw [integral_bilinear_subConst μ K hK p f f hf1 hf1] at hi
  have hn : 0 ≤ p * (∫ x, f x ∂μ) * (∫ y, f y ∂μ) := by
    simpa only [mul_assoc] using mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ))
  exact hn.trans (sub_nonneg.mp hi)

end Probability


end KNRSKernels

end


-- ===== module Support.Kernels.Graphons =====
section

/-!
# Graphons and the regular-KNRS property

These definitions follow the fixed source's introduction (equations `local`
and `rknrs`). Regularity concerns the host graphon, not the degrees of the
finite graph. We use the already chosen symmetric representative and express
measurability and the graphon range up to almost-everywhere equality.

The implication from centered PSD to local density is indicator testing. The
reverse implication is not asserted in this module.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- The host kernel has row integral `p` almost everywhere. -/
def KernelRegular (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = p

/-- Every measurable host subset has the prescribed internal kernel density. -/
def LocallyDense (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ s : Set Ω, MeasurableSet s →
    p * (μ.real s) ^ 2 ≤ ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ

/-- A graphon on the canonical Lebesgue probability space `[0,1]`. -/
structure IsGraphon (W : SymmetricKernel unitInterval) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (fun z : unitInterval × unitInterval =>
    W z.1 z.2) (volume.prod volume)
  bounds : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume,
    0 ≤ W z.1 z.2 ∧ W z.1 z.2 ≤ 1

/-- The target graph lower bound tested on regular, locally dense graphon hosts. -/
def RegularKNRS [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ W : SymmetricKernel unitInterval,
    IsGraphon W → KernelRegular volume W p → LocallyDense volume W p →
      p ^ H.edgeSet.ncard ≤ kernelDensity H volume W

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem nonneg (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ W z.1 z.2 :=
  hW.bounds.mono fun _ hz => hz.1

theorem le_one (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, W z.1 z.2 ≤ 1 :=
  hW.bounds.mono fun _ hz => hz.2

theorem bounded (hW : IsGraphon W) :
    MemLp (fun z : unitInterval × unitInterval => W z.1 z.2) ∞ (volume.prod volume) := by
  apply MemLp.of_bound hW.aestronglyMeasurable 1
  filter_upwards [hW.bounds] with z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2

theorem integrable (hW : IsGraphon W) :
    Integrable (fun z : unitInterval × unitInterval => W z.1 z.2) (volume.prod volume) :=
  MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hW.bounded

end IsGraphon

theorem kernelRegular_one_iff (μ : Measure Ω) (K : SymmetricKernel Ω) :
    KernelRegular μ K 1 ↔ KernelMarkov μ K := Iff.rfl

namespace KernelRegular

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : KernelRegular μ K p) (c : ℝ) :
    KernelRegular μ (K.scale c) (c * p) := by
  filter_upwards [hK] with x hx
  simp only [SymmetricKernel.scale_apply, integral_const_mul, hx]

theorem markov_scale_inv (hK : KernelRegular μ K p) (hp : p ≠ 0) :
    KernelMarkov μ (K.scale p⁻¹) := by
  have hi := hK.scale p⁻¹
  rw [inv_mul_cancel₀ hp] at hi
  exact hi

variable [IsProbabilityMeasure μ]

theorem mean_eq (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    kernelMean μ K = p := by
  rw [kernelMean, integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, p ∂μ := integral_congr_ae hK
    _ = p := by simp

theorem subConst (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (c : ℝ) :
    KernelRegular μ (K.subConst c) (p - c) := by
  filter_upwards [hK, hint.prod_right_ae] with x hx hi
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hi (integrable_const c), hx]
  simp

/-- Centering a regular host gives zero row integrals. -/
theorem subConst_self (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    KernelRegular μ (K.subConst p) 0 := by
  simpa only [sub_self] using hK.subConst hint p

/-- A nonnegative integrable kernel with zero row integrals vanishes almost everywhere. -/
theorem ae_eq_zero_of_nonneg (hK : KernelRegular μ K 0)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hnonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 (hK.mean_eq hint)

end KernelRegular

namespace LocallyDense

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : LocallyDense μ K p) (c : ℝ) (hc : 0 ≤ c) :
    LocallyDense μ (K.scale c) (c * p) := by
  intro s hs
  simp only [SymmetricKernel.scale_apply, integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK s hs) hc

/-- Local density says precisely that the centered internal integrals are nonnegative. -/
theorem subConst_nonneg [IsProbabilityMeasure μ] (hK : LocallyDense μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (s : Set Ω) (hs : MeasurableSet s) :
    0 ≤ ∫ z in s ×ˢ s, K.subConst p z.1 z.2 ∂μ.prod μ := by
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hint.integrableOn (integrable_const p), setIntegral_const,
    measureReal_prod_prod, smul_eq_mul]
  apply sub_nonneg.mpr
  convert hK s hs using 1
  ring

end LocallyDense

/-- The kernel quadratic form of a set indicator is its internal integral. -/
theorem integral_kernel_indicator (μ : Measure Ω) (K : SymmetricKernel Ω)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ z : Ω × Ω, s.indicator (fun _ => (1 : ℝ)) z.1 * K z.1 z.2 *
      s.indicator (fun _ => (1 : ℝ)) z.2 ∂μ.prod μ) =
      ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ := by
  rw [← integral_indicator (hs.prod hs)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ s <;>
    simp [hx, hy, Set.mem_prod]

/-- Centered PSD implies local density by testing measurable set indicators. -/
theorem LocallyDense_of_kernelPSD_subConst (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (p : ℝ)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ (K.subConst p)) : LocallyDense μ K p := by
  intro s hs
  have hi := hPSD (s.indicator (fun _ => (1 : ℝ))) ((memLp_const (1 : ℝ)).indicator hs)
  have hf : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hsint : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real s := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_bilinear_subConst μ K hK p _ _ hf hf,
    integral_kernel_indicator μ K s hs, hsint] at hi
  simpa only [pow_two, mul_assoc] using sub_nonneg.mp hi

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem ae_eq_zero (hW : IsGraphon W) (hreg : KernelRegular volume W 0) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 0 :=
  hreg.ae_eq_zero_of_nonneg hW.integrable hW.nonneg

theorem ae_eq_one (hW : IsGraphon W) (hreg : KernelRegular volume W 1) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 1 := by
  have hint : Integrable (fun z : unitInterval × unitInterval => 1 - W z.1 z.2)
      (volume.prod volume) := (integrable_const (1 : ℝ)).sub hW.integrable
  have hn : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ 1 - W z.1 z.2 :=
    hW.le_one.mono fun _ hz => sub_nonneg.mpr hz
  have hi : (∫ z : unitInterval × unitInterval, 1 - W z.1 z.2 ∂volume.prod volume) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hW.integrable]
    have hm := hreg.mean_eq hW.integrable
    change (∫ _ : unitInterval × unitInterval, (1 : ℝ) ∂volume.prod volume) -
      kernelMean volume W = 0
    simp [hm]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hint).1 hi
  filter_upwards [hz] with z hz
  exact (sub_eq_zero.mp hz).symm

end IsGraphon


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteIntervalRealization =====
section

/-!
# Realizing finite probabilities on the unit interval

Mathlib equips `unitInterval` with the restriction of real Lebesgue measure
to the closed unit interval, of total mass one. Its probability representation
theorem applies to finite spaces because their measurable singletons make
them discrete standard Borel spaces. Nonemptiness follows from total mass one;
zero weights require no special treatment.
-/

open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Every finite probability is the law of a measurable label on the standard unit interval. -/
theorem exists_measurePreserving_from_unitInterval (μ : FiniteProbability Ω) :
    ∃ f : unitInterval → Ω, MeasurePreserving f volume μ.toMeasure := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨f, hf, hmap⟩ := μ.toMeasure.exists_measurable_map_eq
  exact ⟨f, hf, hmap⟩

end KNRSKernels

end


-- ===== module Support.Kernels.CoordinateMeasure =====
section

/-!
# Two distinct coordinates of a finite product probability

No countable-generation, standard Borel, or atomlessness assumption is imposed
on the host measurable space. The coordinate projections are independent
under the finite product measure.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Two distinct coordinates have exactly the product law of the host measure. -/
theorem measurePreserving_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) :
    MeasurePreserving (fun x : V → Ω => (x u, x v))
      (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
  have hindep : iIndepFun (fun i (x : V → Ω) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply u).prodMk (measurable_pi_apply v), ?_⟩
  have hmap := (hindep.indepFun huv).map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : V => μ) u).map_eq,
    (measurePreserving_eval (fun _ : V => μ) v).map_eq] using hmap

/-- Any almost-everywhere property on the host square pulls back to distinct coordinates. -/
theorem ae_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {p : Ω × Ω → Prop}
    (hp : ∀ᵐ z ∂μ.prod μ, p z) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ), p (x u, x v) :=
  (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving.ae hp

theorem aestronglyMeasurable_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {f : Ω × Ω → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => f (x u, x v))
      (Measure.pi (fun _ : V => μ)) :=
  hf.comp_quasiMeasurePreserving
    (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving

/-- The pullback along two distinct coordinates preserves the integral. -/
theorem integral_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) (f : Ω × Ω → ℝ)
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    ∫ x : V → Ω, f (x u, x v) ∂Measure.pi (fun _ : V => μ) =
      ∫ z, f z ∂μ.prod μ := by
  have hcoord := measurePreserving_coordinatePair μ u v huv
  have hfmap : AEStronglyMeasurable f
      ((Measure.pi (fun _ : V => μ)).map (fun x : V → Ω => (x u, x v))) := by
    rwa [hcoord.map_eq]
  simpa only [hcoord.map_eq] using
    (MeasureTheory.integral_map hcoord.measurable.aemeasurable hfmap).symm


end KNRSKernels

end


-- ===== module Support.Kernels.KernelDensityBounds =====
section

/-!
# Almost-everywhere invariance and boundedness of graph densities

Every edge uses two distinct vertex variables. This is why an a.e. statement
on the host square suffices, without any assumptions about the diagonal.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem ae_edgeValue_congr (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    (fun x : V → Ω => K.edgeValue x e) =ᵐ[Measure.pi (fun _ : V => μ)]
      (fun x => L.edgeValue x e) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hKL

theorem aestronglyMeasurable_edgeValue (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    AEStronglyMeasurable (fun x : V → Ω => K.edgeValue x e) (Measure.pi (fun _ : V => μ)) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact aestronglyMeasurable_coordinatePair μ u v huv hK

theorem aestronglyMeasurable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) :=
  H.edgeFinset.aestronglyMeasurable_fun_prod (fun e he =>
    aestronglyMeasurable_edgeValue H μ K hK e he)

theorem kernelDensity_congr_ae (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2)) :
    kernelDensity H μ K = kernelDensity H μ L := by
  apply integral_congr_ae
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_congr H μ K L hKL e he)] with x hx
  exact Finset.prod_congr rfl hx

theorem ae_edgeValue_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M)
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), |K.edgeValue x e| ≤ M := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hK

theorem ae_edgeProduct_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      |∏ e ∈ H.edgeFinset, K.edgeValue x e| ≤ M ^ H.edgeSet.ncard := by
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_bound H μ K M hK e he)] with x hx
  rw [Finset.abs_prod]
  calc
    (∏ e ∈ H.edgeFinset, |K.edgeValue x e|) ≤ ∏ _e ∈ H.edgeFinset, M :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) hx
    _ = M ^ H.edgeSet.ncard := by
      rw [Finset.prod_const]
      exact congrArg (M ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

theorem integrable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (M : ℝ) (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    Integrable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) := by
  apply (MemLp.of_bound (p := 1) (aestronglyMeasurable_edgeProduct H μ K hK)
    (M ^ H.edgeSet.ncard) ?_).integrable le_rfl
  simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound

theorem kernelDensity_nonneg (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    0 ≤ kernelDensity H μ K := by
  apply integral_nonneg_of_ae
  have he (e : Sym2 V) (he : e ∈ H.edgeFinset) :
      ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), 0 ≤ K.edgeValue x e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := H.ne_of_adj (by simpa using he)
      exact ae_coordinatePair μ u v huv hK
  filter_upwards [(H.edgeFinset.eventually_all).2 he] with x hx
  exact Finset.prod_nonneg hx

theorem abs_kernelDensity_le (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    |kernelDensity H μ K| ≤ M ^ H.edgeSet.ncard := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : V => μ))
    (show ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      ‖∏ e ∈ H.edgeFinset, K.edgeValue x e‖ ≤ M ^ H.edgeSet.ncard by
        simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound)
  simpa only [kernelDensity, Real.norm_eq_abs, probReal_univ, mul_one] using h

end KNRSKernels

end


-- ===== module Support.Kernels.KernelPullback =====
section

/-!
# Pulling kernels back along measure-preserving maps

The host and target measurable spaces are arbitrary. In particular, the map
need not be injective, and no countability or atomlessness hypothesis is used.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- Pull a symmetric kernel back along a map of host spaces. -/
def pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ) : SymmetricKernel Ω where
  val x y := K (f x) (f y)
  symm x y := K.symm (f x) (f y)

@[simp] theorem pullback_apply (K : SymmetricKernel Ξ) (f : Ω → Ξ) (x y : Ω) :
    K.pullback f x y = K (f x) (f y) := rfl

@[simp] theorem edgeValue_pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ)
    (x : V → Ω) (e : Sym2 V) :
    (K.pullback f).edgeValue x e = K.edgeValue (fun v => f (x v)) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

variable {Ω Ξ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A.e. strong measurability is preserved under a measure-preserving pullback. -/
theorem aestronglyMeasurable_kernel_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    AEStronglyMeasurable (fun z : Ω × Ω => K.pullback f z.1 z.2) (μ.prod μ) :=
  hK.comp_quasiMeasurePreserving (hf.prod hf).quasiMeasurePreserving

/-- The mean depends only on the law of the host map. -/
theorem kernelMean_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelMean μ (K.pullback f) = kernelMean ν K := by
  have hprod := hf.prod hf
  have hmap : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2)
      ((μ.prod μ).map (Prod.map f f)) := by rwa [hprod.map_eq]
  have h := (integral_map hprod.measurable.aemeasurable hmap).symm
  rw [hprod.map_eq] at h
  exact h

/-- Every finite graph density is invariant under a measure-preserving host map. -/
theorem kernelDensity_pullback [Fintype V] (H : SimpleGraph V)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelDensity H μ (K.pullback f) = kernelDensity H ν K := by
  have hpi := measurePreserving_pi (fun _ : V => μ) (fun _ : V => ν) (fun _ => hf)
  have hmap : AEStronglyMeasurable (fun x : V → Ξ => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      ((Measure.pi (fun _ : V => μ)).map (fun x v => f (x v))) := by
    rw [hpi.map_eq]
    exact aestronglyMeasurable_edgeProduct H ν K hK
  simpa only [kernelDensity, SymmetricKernel.edgeValue_pullback, hpi.map_eq] using
    (integral_map hpi.measurable.aemeasurable hmap).symm

/-- Finite weighted kernels can be evaluated on any host with the prescribed label law. -/
theorem kernelDensity_pullback_finite [Fintype V] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) :
    kernelDensity H μ (K.pullback f) = finiteDensity H ν K := by
  rw [kernelDensity_pullback H μ ν.toMeasure hf K
    (measurable_of_countable _).aestronglyMeasurable, kernelDensity_toMeasure]


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteAveraging =====
section

/-!
# L¹ approximation by finite fiber averages

Labels of zero measure are retained. Division by their mass uses the ordinary
real inverse at zero, and their contribution to every integral is zero.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace KNRSKernels

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  [Fintype ι] [MeasurableSingletonClass ι]

/-- Integration can be split over all fibers of a finite measurable label map. -/
theorem integral_eq_sum_fibers (μ : Measure α) {c : α → ι} (hc : Measurable c)
    (f : α → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i : ι, ∫ x in c ⁻¹' {i}, f x ∂μ := by
  have hcover : (⋃ i : ι, c ⁻¹' {i}) = Set.univ := by ext x; simp
  have h := integral_iUnion (fun i : ι => hc (measurableSet_singleton i))
    (pairwise_disjoint_fiber c)
    (show IntegrableOn f (⋃ i : ι, c ⁻¹' {i}) μ by simpa only [hcover, integrableOn_univ] using hf)
  simpa only [hcover, Measure.restrict_univ, tsum_fintype] using h

/-- Every real function of finitely many measurable labels is integrable in finite measure. -/
theorem integrable_comp_finite (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (a : ι → ℝ) :
    Integrable (fun x => a (c x)) μ := by
  apply (MemLp.of_bound (p := 1) ((measurable_of_finite a).comp hc).aestronglyMeasurable
    (∑ i : ι, ‖a i‖) ?_).integrable le_rfl
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ (c x))

/-- The average over the fiber containing a point, with value zero on null fibers. -/
noncomputable def fiberAverage (μ : Measure α) (c : α → ι) (f : α → ℝ) (x : α) : ℝ :=
  (∫ y in c ⁻¹' {c x}, f y ∂μ) / μ.real (c ⁻¹' {c x})

theorem integrable_fiberAverage (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) :
    Integrable (fiberAverage μ c f) μ :=
  integrable_comp_finite μ hc (fun i => (∫ y in c ⁻¹' {i}, f y ∂μ) / μ.real (c ⁻¹' {i}))

omit [Fintype ι] in
/-- On a single cell, averaging contracts the distance to any fixed constant. -/
theorem fiberAverage_cell_abs_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ)
    (a : ι → ℝ) (i : ι) :
    (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) ≤
      ∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ := by
  have hs := hc (measurableSet_singleton i)
  have hleft : (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) =
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [fiberAverage, hx']
  have hright : (∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ) =
      ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [hx']
  rw [hleft, hright]
  by_cases hz : μ.real (c ⁻¹' {i}) = 0
  · rw [hz, zero_mul]
    exact integral_nonneg (fun x => abs_nonneg _)
  · have hnonneg : 0 ≤ μ.real (c ⁻¹' {i}) := measureReal_nonneg
    calc
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| =
          |(∫ x in c ⁻¹' {i}, f x ∂μ) - μ.real (c ⁻¹' {i}) * a i| := by
        conv_lhs => lhs; rw [← abs_of_nonneg hnonneg]
        rw [← abs_mul]
        congr 1
        rw [mul_sub, mul_div_cancel₀ _ hz]
      _ = |∫ x in c ⁻¹' {i}, f x - a i ∂μ| := by
        rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - a i)

/-- Averaging contracts the L¹ distance to every function of the same labels. -/
theorem integral_abs_fiberAverage_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |fiberAverage μ c f x - a (c x)| ∂μ) ≤ ∫ x, |f x - a (c x)| ∂μ := by
  rw [integral_eq_sum_fibers μ hc (fun x => |fiberAverage μ c f x - a (c x)|)
    ((integrable_fiberAverage μ hc f).sub (integrable_comp_finite μ hc a)).abs,
    integral_eq_sum_fibers μ hc (fun x => |f x - a (c x)|)
      (hf.sub (integrable_comp_finite μ hc a)).abs]
  exact Finset.sum_le_sum fun i _ => fiberAverage_cell_abs_sub_le μ hc f hf a i

/-- A good finite-grid approximant makes the corresponding averages good as well. -/
theorem integral_abs_sub_fiberAverage_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
  have ha := integrable_comp_finite μ hc a
  have hA := integrable_fiberAverage μ hc f
  calc
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤
        ∫ x, |f x - a (c x)| + |fiberAverage μ c f x - a (c x)| ∂μ := by
      apply integral_mono (hf.sub hA).abs ((hf.sub ha).abs.add (hA.sub ha).abs)
      intro x
      have h := abs_add_le (f x - a (c x)) (a (c x) - fiberAverage μ c f x)
      rw [sub_add_sub_cancel, abs_sub_comm (a (c x))] at h
      exact h
    _ = (∫ x, |f x - a (c x)| ∂μ) + ∫ x, |fiberAverage μ c f x - a (c x)| ∂μ :=
      integral_add (hf.sub ha).abs (hA.sub ha).abs
    _ ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
      have h := integral_abs_fiberAverage_sub_le μ hc f hf a
      linarith


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteKernelPullback =====
section

/-!
# Pulling finite weighted kernels back to arbitrary probability spaces

The integral of a test function over each label fiber, divided by that label's
weight, gives a finite test vector. Null fibers have zero integral, so this
construction preserves weighted quadratic forms without positive-weight
assumptions.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype Ξ] [MeasurableSingletonClass Ξ]

/-- Every finite kernel has a bounded pullback, for every finite `Lᵖ` exponent or `∞`. -/
theorem memLp_kernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (p : ℝ≥0∞) :
    MemLp (fun z : Ω × Ω => K.pullback f z.1 z.2) p (μ.prod μ) := by
  apply MemLp.of_bound
    (aestronglyMeasurable_kernel_pullback μ ν.toMeasure hf K
      (measurable_of_finite _).aestronglyMeasurable)
    (∑ i : Ξ × Ξ, ‖K i.1 i.2‖)
  exact Filter.Eventually.of_forall fun z =>
    Finset.single_le_sum (fun i _ => norm_nonneg (K i.1 i.2))
      (Finset.mem_univ (f z.1, f z.2))

/-- A pair of integrable test functions can be multiplied against a finite pullback. -/
theorem integrable_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun z : Ω × Ω => g z.1 * K.pullback f z.1 z.2 * h z.2) (μ.prod μ) := by
  have hi := (hg.mul_prod hh).mul_of_top_left (memLp_kernel_pullback_finite μ ν hf K ∞)
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Fiber means of a test function, retaining the coordinates of weight zero. -/
noncomputable def fiberTestVector (μ : Measure Ω) (ν : FiniteProbability Ξ)
    (f : Ω → Ξ) (g : Ω → ℝ) (i : Ξ) : ℝ :=
  (∫ x in f ⁻¹' {i}, g x ∂μ) / ν.weight i

theorem weight_mul_fiberTestVector (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (g : Ω → ℝ) (i : Ξ) :
    ν.weight i * fiberTestVector μ ν f g i = ∫ x in f ⁻¹' {i}, g x ∂μ := by
  by_cases hi : ν.weight i = 0
  · have hn : μ (f ⁻¹' {i}) = 0 := by
      rw [hf.measure_preimage (measurableSet_singleton i).nullMeasurableSet,
        ν.toMeasure_singleton, hi,
        ENNReal.ofReal_zero]
    simp only [fiberTestVector, hi, zero_mul, Measure.restrict_eq_zero.2 hn,
      integral_zero_measure]
  · exact mul_div_cancel₀ _ hi

/-- The pullback bilinear form equals the finite weighted form on fiber means. -/
theorem integral_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ z : Ω × Ω, g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
      ν.bilinear K (fiberTestVector μ ν f g) (fiberTestVector μ ν f h) := by
  rw [integral_eq_sum_fibers (μ.prod μ) (c := Prod.map f f)
    (hf.measurable.prodMap hf.measurable) _
    (integrable_bilinear_pullback_finite μ ν hf K g h hg hh), Fintype.sum_prod_type]
  unfold FiniteProbability.bilinear
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hcell : (Prod.map f f) ⁻¹' {(i, j)} = (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}) := by
    ext z
    simp [Prod.map, Prod.mk.injEq]
  rw [hcell]
  calc
    (∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}),
        g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
        ∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}), (g z.1 * K i j) * h z.2 ∂μ.prod μ := by
      apply setIntegral_congr_fun ((hf.measurable (measurableSet_singleton i)).prod
        (hf.measurable (measurableSet_singleton j)))
      intro z hz
      simp only [SymmetricKernel.pullback_apply, show f z.1 = i from hz.1,
        show f z.2 = j from hz.2]
    _ = (∫ x in f ⁻¹' {i}, g x ∂μ) * K i j * (∫ y in f ⁻¹' {j}, h y ∂μ) := by
      rw [← Measure.prod_restrict, integral_prod_mul (fun x => g x * K i j) h,
        integral_mul_const]
    _ = ν.weight i * fiberTestVector μ ν f g i * K i j *
        ν.weight j * fiberTestVector μ ν f h j := by
      rw [← weight_mul_fiberTestVector μ ν hf g i,
        ← weight_mul_fiberTestVector μ ν hf h j]
      ring

/-- Finite weighted PSD is preserved by a measure-preserving pullback. -/
theorem kernelPSD_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hPSD : ν.IsPSD K) : KernelPSD μ (K.pullback f) := by
  intro g hg
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg
  rw [integral_bilinear_pullback_finite μ ν hf K g g hg1 hg1]
  exact ((ν.isPSD_iff_bilinear_nonneg K).1 hPSD) _

/-- Support-wise finite Markov normalization becomes almost-everywhere normalization. -/
theorem kernelMarkov_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hMarkov : ν.IsMarkov K) : KernelMarkov μ (K.pullback f) := by
  have hrows := hf.quasiMeasurePreserving.ae ((ν.kernelMarkov_toMeasure_iff K).2 hMarkov)
  filter_upwards [hrows] with x hx
  have hm : AEStronglyMeasurable (fun j => K (f x) j) (μ.map f) :=
    (measurable_of_finite _).aestronglyMeasurable
  have hi := (integral_map hf.measurable.aemeasurable hm).symm
  rw [hf.map_eq] at hi
  exact hi.trans hx

omit [MeasurableSingletonClass Ξ] in
/-- Nonnegativity transfers even when it is assumed only almost everywhere on the finite host. -/
theorem kernel_nonneg_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ)
    (hK : ∀ᵐ z : Ξ × Ξ ∂ν.toMeasure.prod ν.toMeasure, 0 ≤ K z.1 z.2) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K.pullback f z.1 z.2 :=
  (hf.prod hf).quasiMeasurePreserving.ae hK

/-- A finite nonnegative PSD kernel gives an admissible kernel on any prescribed host law. -/
theorem admissibleKernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : ∀ i j, 0 ≤ K i j) (hPSD : ν.IsPSD K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := Filter.Eventually.of_forall fun z => hK (f z.1) (f z.2)
  psd := kernelPSD_pullback_finite μ ν hf K hPSD

/-- The analytic admissible-kernel interface also pulls back from a finite host. -/
theorem admissibleKernel_pullback_of_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : AdmissibleKernel ν.toMeasure K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := kernel_nonneg_pullback_finite μ ν hf K hK.nonneg
  psd := kernelPSD_pullback_finite μ ν hf K ((ν.kernelPSD_toMeasure_iff K).1 hK.psd)


end KNRSKernels

end


-- ===== module Support.Kernels.KernelCentered =====
section

/-!
# Centering bounded PSD Markov kernels

All kernels and test functions are controlled almost everywhere. Integrability
is proved before using linearity or Fubini, on arbitrary probability spaces.
The centered kernel is PSD but is not asserted to be nonnegative.
-/

open scoped ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real bilinear integral associated to a kernel. -/
noncomputable def kernelBilinear (μ : Measure Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : ℝ :=
  ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)

/-- Bounded kernels give integrable bilinear integrands for all `L²` tests. -/
theorem kernelBilinear_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num) hf
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num) hg
  have hprod := (hf1.mul_prod hg1).mul_of_top_right hbounded
  apply hprod.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]
    ring

theorem kernelQuadratic_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * f z.2) (μ.prod μ) :=
  kernelBilinear_integrable μ K hbounded hf hf

theorem kernelBilinear_symm (f g : Ω → ℝ) :
    kernelBilinear μ K f g = kernelBilinear μ K g f := by
  unfold kernelBilinear
  calc
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) =
        ∫ z : Ω × Ω,
          (fun w : Ω × Ω => g w.1 * K w.1 w.2 * f w.2) z.swap ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change f z.1 * K z.1 z.2 * g z.2 = g z.2 * K z.2 z.1 * f z.1
        rw [K.symm z.2 z.1]
        ring
    _ = ∫ z : Ω × Ω, g z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ :=
      integral_prod_swap (μ := μ) (ν := μ) (fun z : Ω × Ω => g z.1 * K z.1 z.2 * f z.2)

theorem kernelBilinear_sub_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K (fun x => f x - g x) h =
      kernelBilinear μ K f h - kernelBilinear μ K g h := by
  have hfun : (fun z : Ω × Ω => (f z.1 - g z.1) * K z.1 z.2 * h z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * h z.2 - g z.1 * K z.1 z.2 * h z.2) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hh)
    (kernelBilinear_integrable μ K hbounded hg hh)]

theorem kernelBilinear_sub_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K f (fun x => g x - h x) =
      kernelBilinear μ K f g - kernelBilinear μ K f h := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_left μ K hbounded hg hh hf,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K h f]

omit [IsProbabilityMeasure μ] in
theorem kernelBilinear_const_mul_left (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K (fun x => c * f x) g = c * kernelBilinear μ K f g := by
  have hfun : (fun z : Ω × Ω => (c * f z.1) * K z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * g z.2)) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_const_mul]

theorem kernelBilinear_const_mul_right (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K f (fun x => c * g x) = c * kernelBilinear μ K f g := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_const_mul_left,
    kernelBilinear_symm μ K g f]

theorem kernelBilinear_sub_const_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K (fun x => f x - c) g =
      kernelBilinear μ K f g - c * kernelBilinear μ K (fun _ => 1) g := by
  rw [kernelBilinear_sub_left μ K hbounded hf (memLp_const c) hg]
  have hc := kernelBilinear_const_mul_left μ K c (fun _ => 1) g
  first | (simpa only [mul_one] using congrArg (fun t => kernelBilinear μ K f g - t) hc) | (exact congrArg (fun t => kernelBilinear μ K f g - t) hc) | (have h__ := (congrArg (fun t => kernelBilinear μ K f g - t) hc); simp only [mul_one] at h__ ⊢; exact h__) | (have h__ := (congrArg (fun t => kernelBilinear μ K f g - t) hc); simp only [mul_one] at h__; exact h__)

theorem kernelBilinear_sub_const_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K f (fun x => g x - c) =
      kernelBilinear μ K f g - c * kernelBilinear μ K f (fun _ => 1) := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_const_left μ K hbounded hg hf c,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K (fun _ => 1) f]

/-- The Markov identity is used only almost everywhere in the outer integral. -/
theorem kernelBilinear_one_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K f (fun _ => 1) = ∫ x, f x ∂μ := by
  have hint : Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2) (μ.prod μ) := by
    first | (simpa only [mul_one] using kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))) | (exact kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))) | (have h__ := (kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))); simp only [mul_one] at h__ ⊢; exact h__) | (have h__ := (kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))); simp only [mul_one] at h__; exact h__)
  simp only [kernelBilinear, mul_one]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hMarkov] with x hx
  rw [hx, mul_one]

theorem kernelBilinear_one_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    kernelBilinear μ K (fun _ => 1) g = ∫ x, g x ∂μ := by
  rw [kernelBilinear_symm μ K (fun _ => 1) g, kernelBilinear_one_right μ K hbounded hMarkov hg]

theorem kernelCentered_memLp
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)) :
    MemLp (fun z : Ω × Ω => K.centered z.1 z.2) ∞ (μ.prod μ) := by
  first | (simpa only [SymmetricKernel.centered_apply, Pi.sub_apply] using hbounded.sub (memLp_const (1 : ℝ))) | (exact hbounded.sub (memLp_const (1 : ℝ))) | (have h__ := (hbounded.sub (memLp_const (1 : ℝ))); simp only [SymmetricKernel.centered_apply, Pi.sub_apply] at h__ ⊢; exact h__) | (have h__ := (hbounded.sub (memLp_const (1 : ℝ))); simp only [SymmetricKernel.centered_apply, Pi.sub_apply] at h__; exact h__)

/-- Centering the kernel subtracts the product of the test-function integrals. -/
theorem kernelBilinear_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kernelBilinear μ K.centered f g =
      kernelBilinear μ K f g - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hprod := (MemLp.integrable (by norm_num) hf).mul_prod
    (MemLp.integrable (by norm_num) hg)
  have hfun : (fun z : Ω × Ω => f z.1 * (K z.1 z.2 - 1) * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - f z.1 * g z.2) := by
    funext z
    ring
  simp only [kernelBilinear, SymmetricKernel.centered_apply]
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hg) hprod,
    integral_prod_mul]

/-- Centering the kernel is the same quadratic form as centering the test function. -/
theorem kernelBilinear_centered_diagonal
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K.centered f f =
      kernelBilinear μ K (fun x => f x - ∫ y, f y ∂μ) (fun x => f x - ∫ y, f y ∂μ) := by
  let c : ℝ := ∫ y, f y ∂μ
  have hshift : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  change kernelBilinear μ K.centered f f =
    kernelBilinear μ K (fun x => f x - c) (fun x => f x - c)
  rw [kernelBilinear_centered μ K hbounded hf hf,
    kernelBilinear_sub_const_left μ K hbounded hf hshift c,
    kernelBilinear_sub_const_right μ K hbounded hf hf c,
    kernelBilinear_sub_const_right μ K hbounded (memLp_const (1 : ℝ)) hf c,
    kernelBilinear_one_right μ K hbounded hMarkov hf,
    kernelBilinear_one_left μ K hbounded hMarkov hf,
    kernelBilinear_one_right μ K hbounded hMarkov (memLp_const (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp only [c]
  ring

/-- A bounded PSD Markov kernel remains PSD after subtracting the constant-one kernel. -/
theorem kernelPSD_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (hMarkov : KernelMarkov μ K) : KernelPSD μ K.centered := by
  intro f hf
  change 0 ≤ kernelBilinear μ K.centered f f
  rw [kernelBilinear_centered_diagonal μ K hbounded hMarkov hf]
  exact hPSD (fun x => f x - ∫ y, f y ∂μ) (hf.sub (memLp_const _))

end KNRSKernels

end


-- ===== module Support.Kernels.TypeClasses =====
section

/-!
# Coordinate types

A word is classified by the multiplicity of each symbol. There are at
most `(r + 1)^k` possible profiles for length `r` over `k` symbols, and
any two words of the same type differ by a coordinate permutation.
-/

open scoped BigOperators Classical

namespace KNRSKernels
namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I]

/-- A coordinate type records each symbol multiplicity, with its elementary bound. -/
noncomputable def profile (x : I → Ω) : Ω → Fin (Fintype.card I + 1) :=
  fun a => ⟨Fintype.card {i // x i = a},
    Nat.lt_succ_of_le (Fintype.card_subtype_le (fun i => x i = a))⟩

@[simp] theorem profile_val (x : I → Ω) (a : Ω) :
    (profile x a).val = Fintype.card {i // x i = a} := rfl

/-- Permuting coordinates preserves the type. -/
theorem profile_comp_perm (x : I → Ω) (e : Equiv.Perm I) :
    profile (x ∘ e) = profile x := by
  funext a
  apply Fin.ext
  exact Fintype.card_congr (e.subtypeEquiv (fun i => Iff.rfl))

/-- Equality of types is realized by an actual coordinate permutation. -/
theorem exists_perm_of_profile_eq {x y : I → Ω} (h : profile x = profile y) :
    ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  have hc (a : Ω) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    exact (congrArg (fun p => (p a).val) h).symm
  let ef (a : Ω) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (hc a)
  let e : Equiv.Perm I :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨e, fun i => ?_⟩
  exact (ef (y i) ⟨i, rfl⟩).property

theorem profile_eq_iff_exists_perm (x y : I → Ω) :
    profile x = profile y ↔ ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  refine ⟨exists_perm_of_profile_eq, ?_⟩
  rintro ⟨e, he⟩
  have hxy : x ∘ e = y := funext he
  rw [← hxy, profile_comp_perm]

/-- Product weights are constant within a coordinate type. -/
theorem prod_eq_of_profile_eq {M : Type*} [CommMonoid M] (w : Ω → M)
    {x y : I → Ω} (h : profile x = profile y) :
    (∏ i, w (x i)) = ∏ i, w (y i) := by
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq h
  calc
    (∏ i, w (x i)) = ∏ i, w (x (e i)) := (Equiv.prod_comp e _).symm
    _ = ∏ i, w (y i) := by simp_rw [he]

/-- The ambient profile space has the following polynomial cardinality. -/
theorem card_profile_space [Fintype Ω] :
    Fintype.card (Ω → Fin (Fintype.card I + 1)) =
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  simp

/-- In particular the set of nonempty coordinate types has at most that size. -/
theorem card_realized_profiles_le [Fintype Ω] :
    Fintype.card (Set.range (profile : (I → Ω) → Ω → Fin (Fintype.card I + 1))) ≤
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  rw [← card_profile_space]
  exact Fintype.card_subtype_le _

end CoordinateTypes
end KNRSKernels

end


-- ===== module Support.Kernels.FiniteReweighting =====
section

/-!
# Reweighting and restriction of finite kernels

Reweighting requires only inclusion of measure supports. Restrictions use the
conditional probability on a finite subset of positive mass. The density bound
allows every finite simple target, including empty targets and isolated vertices.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω V : Type*}

/-- Restrict a kernel to a finite subset of states. -/
def restrict (K : SymmetricKernel Ω) (s : Finset Ω) : SymmetricKernel s :=
  ⟨fun x y => K x.val y.val, fun x y => K.symm x.val y.val⟩

@[simp] theorem restrict_apply (K : SymmetricKernel Ω) (s : Finset Ω) (x y : s) :
    K.restrict s x y = K x.val y.val := rfl

theorem restrict_nonneg (K : SymmetricKernel Ω) (s : Finset Ω)
    (hK : ∀ x y, 0 ≤ K x y) : ∀ x y, 0 ≤ K.restrict s x y :=
  fun x y => hK x.val y.val

@[simp] theorem edgeValue_restrict (K : SymmetricKernel Ω) (s : Finset Ω)
    (x : V → s) (e : Sym2 V) :
    (K.restrict s).edgeValue x e = K.edgeValue (fun v => (x v).val) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- PSD is preserved by a new measure whose support lies in the old support. -/
theorem isPSD_reweight (μ ν : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K)
    (hsupport : ∀ x, ν.weight x ≠ 0 → μ.weight x ≠ 0) : ν.IsPSD K := by
  apply (ν.isPSD_iff_bilinear_nonneg K).2
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * (ν.weight x * f x)
  have hg : (fun x => μ.weight x * g x) = (fun x => ν.weight x * f x) := by
    funext x
    by_cases hx : ν.weight x = 0
    · simp only [g, hx, zero_mul, mul_zero]
    · dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ (hsupport x hx), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  rw [ν.bilinear_eq_weighted_dotProduct]
  exact h

/-- Probability mass of a finite set of states. -/
def mass (μ : FiniteProbability Ω) (s : Finset Ω) : ℝ :=
  ∑ x ∈ s, μ.weight x

theorem mass_nonneg (μ : FiniteProbability Ω) (s : Finset Ω) : 0 ≤ μ.mass s :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem mass_le_one (μ : FiniteProbability Ω) (s : Finset Ω) : μ.mass s ≤ 1 := by
  calc
    μ.mass s ≤ ∑ x, μ.weight x := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.total

/-- The normalized conditional probability on a subset of positive mass. -/
noncomputable def condition (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : FiniteProbability s where
  weight x := μ.weight x.val / μ.mass s
  nonneg x := div_nonneg (μ.nonneg x.val) (le_of_lt hs)
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_coe_sort]
    exact mul_inv_cancel₀ (ne_of_gt hs)

@[simp] theorem condition_weight (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) (x : s) :
    (μ.condition s hs).weight x = μ.weight x.val / μ.mass s := rfl

/-- Restricting to a subset and normalizing its measure preserves PSD. -/
theorem isPSD_condition (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (s : Finset Ω) (hs : 0 < μ.mass s) :
    (μ.condition s hs).IsPSD (K.restrict s) := by
  have hsub := (show (μ.weightedMatrix K).PosSemidef from hK).submatrix
    (fun x : s => x.val)
  have hmatrix : (μ.condition s hs).weightedMatrix (K.restrict s) =
      (μ.mass s)⁻¹ ^ 2 • (μ.weightedMatrix K).submatrix
        (fun x : s => x.val) (fun x : s => x.val) := by
    ext x y
    simp only [weightedMatrix, condition_weight, SymmetricKernel.restrict_apply,
      Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  change ((μ.condition s hs).weightedMatrix (K.restrict s)).PosSemidef
  rw [hmatrix]
  exact hsub.smul (sq_nonneg ((μ.mass s)⁻¹))

theorem condition_assignmentMass [Fintype V] (μ : FiniteProbability Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) (x : V → s) :
    μ.mass s ^ Fintype.card V * (μ.condition s hs).assignmentMass x =
      μ.assignmentMass (fun v => (x v).val) := by
  simp only [assignmentMass, condition_weight, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  calc
    μ.mass s ^ Fintype.card V * ((∏ v, μ.weight (x v).val) / μ.mass s ^ Fintype.card V) =
        (∏ v, μ.weight (x v).val) * (μ.mass s ^ Fintype.card V / μ.mass s ^ Fintype.card V) := by
      ring
    _ = ∏ v, μ.weight (x v).val := by
      rw [div_self (pow_ne_zero _ (ne_of_gt hs)), mul_one]

/-- The edge integral under conditional probability, before selecting any partition. -/
theorem condition_mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
      ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) = (μ.mass s / μ.mass s) ^ 2 *
            (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- The mass-normalized restricted density is the original sum over assignments
whose values all lie in the selected subset. -/
theorem finiteDensity_condition_identity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) =
      ∑ x : V → s, μ.assignmentMass (fun v => (x v).val) *
        ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => (x v).val) e := by
  simp only [finiteDensity, Finset.mul_sum, SymmetricKernel.edgeValue_restrict]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, μ.condition_assignmentMass s hs x]

/-- Restricting a nonnegative kernel costs at most the vertex power of the mass.
No nonemptiness, connectedness, or edge assumption is imposed on the target. -/
theorem finiteDensity_condition_le (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) ≤
      finiteDensity H μ K := by
  let extend : (V → s) → (V → Ω) := fun x v => (x v).val
  let term : (V → Ω) → ℝ := fun x =>
    μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e
  have hinj : Function.Injective extend := by
    intro x y hxy
    funext v
    apply Subtype.ext
    exact congrFun hxy v
  have hnonneg : ∀ x, 0 ≤ term x := by
    intro x
    exact mul_nonneg (μ.assignmentMass_nonneg x)
      (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)
  rw [finiteDensity_condition_identity H μ K s hs]
  change (∑ x : V → s, term (extend x)) ≤ ∑ x : V → Ω, term x
  calc
    ∑ x : V → s, term (extend x) =
        ∑ x ∈ Finset.univ.image extend, term x :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ x : V → Ω, term x := Finset.sum_le_univ_sum_of_nonneg hnonneg

end Density


end KNRSKernels

end


-- ===== module Support.Kernels.FiniteSymmetries =====
section

/-!
# Finite transitive kernel tests

This proves the row-normalization part of the coordinate-type argument.
Transitivity is expressed by actual permutations preserving the kernel.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Uniform probability on a finite nonempty set. -/
noncomputable def uniform [Nonempty Ω] : FiniteProbability Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp [Fintype.card_ne_zero]

@[simp] theorem uniform_weight [Nonempty Ω] (x : Ω) :
    (uniform : FiniteProbability Ω).weight x = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- One row integral with respect to a finite probability measure. -/
def row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (x : Ω) : ℝ :=
  ∑ y, μ.weight y * K x y

theorem mean_eq_sum_weight_mul_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.mean K = ∑ x, μ.weight x * μ.row K x := by
  simp only [mean, row, Finset.mul_sum, mul_assoc]

theorem row_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (c : ℝ) (x : Ω) :
    μ.row (K.scale c) x = c * μ.row K x := by
  simp only [row, SymmetricKernel.scale_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

end FiniteProbability

namespace SymmetricKernel

variable {Ω : Type*} [Fintype Ω]

/-- The full kernel automorphism group acts transitively on the states. -/
def IsTransitive (K : SymmetricKernel Ω) : Prop :=
  ∀ x y, ∃ e : Ω ≃ Ω, e x = y ∧ ∀ a b, K (e a) (e b) = K a b

theorem IsTransitive.uniform_rows_eq [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x y : Ω) :
    FiniteProbability.uniform.row K x = FiniteProbability.uniform.row K y := by
  obtain ⟨e, he, hpres⟩ := hK x y
  calc
    FiniteProbability.uniform.row K x =
        ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K x z := rfl
    _ = ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K y (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← he, hpres]
    _ = FiniteProbability.uniform.row K y :=
      Equiv.sum_comp e (fun z => (Fintype.card Ω : ℝ)⁻¹ * K y z)

theorem IsTransitive.uniform_mean_eq_row [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x : Ω) :
    FiniteProbability.uniform.mean K = FiniteProbability.uniform.row K x := by
  rw [FiniteProbability.mean_eq_sum_weight_mul_row]
  calc
    (∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K y) =
        ∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K x := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hK.uniform_rows_eq y x]
    _ = FiniteProbability.uniform.row K x := by
      rw [← Finset.sum_mul, FiniteProbability.total, one_mul]

theorem IsTransitive.normalize_isMarkov [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (hm : FiniteProbability.uniform.mean K ≠ 0) :
    FiniteProbability.uniform.IsMarkov
      (K.scale (FiniteProbability.uniform.mean K)⁻¹) := by
  intro x _
  change FiniteProbability.uniform.row
    (K.scale (FiniteProbability.uniform.mean K)⁻¹) x = 1
  rw [FiniteProbability.row_scale, ← hK.uniform_mean_eq_row x, inv_mul_cancel₀ hm]

omit [Fintype Ω] in
theorem IsTransitive.scale {K : SymmetricKernel Ω} (hK : K.IsTransitive) (c : ℝ) :
    (K.scale c).IsTransitive := by
  intro x y
  obtain ⟨e, he, hpres⟩ := hK x y
  exact ⟨e, he, fun a b => congrArg (c * ·) (hpres a b)⟩

end SymmetricKernel

end KNRSKernels

end


-- ===== module Support.Kernels.TypeClassTests =====
section

/-!
# Uniform transitive kernels on coordinate types

The conditional product probability is uniform on a positive-mass type.
Coordinate permutations are actual automorphisms of the restricted tensor
kernel; normalization by its positive mean then gives a Markov test.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

theorem ext_weights {μ ν : FiniteProbability Ω} (h : ∀ x, μ.weight x = ν.weight x) :
    μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem eq_uniform_of_weights_eq [Nonempty Ω] (μ : FiniteProbability Ω)
    (h : ∀ x y, μ.weight x = μ.weight y) : μ = uniform := by
  apply ext_weights
  intro x
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card Ω : ℝ) * μ.weight x = 1 := by
    calc
      (Fintype.card Ω : ℝ) * μ.weight x = ∑ _y : Ω, μ.weight x := by simp
      _ = ∑ y, μ.weight y := Finset.sum_congr rfl (fun y _ => h x y)
      _ = 1 := μ.total
  change μ.weight x = (Fintype.card Ω : ℝ)⁻¹
  rw [← one_div]
  exact (eq_div_iff hc).2 (by simpa only [mul_comm] using ht)

theorem nonempty_of_mass_pos (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : Nonempty s := by
  have hne : s.Nonempty := by
    by_contra h
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [mass, hz] at hs
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩⟩

theorem isPSD_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (c : ℝ) (hc : 0 ≤ c) : μ.IsPSD (K.scale c) := by
  have heq : μ.weightedMatrix (K.scale c) = c • μ.weightedMatrix K := by
    ext x y
    simp only [weightedMatrix, SymmetricKernel.scale_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (μ.weightedMatrix (K.scale c)).PosSemidef
  rw [heq]
  exact hK.smul hc

end FiniteProbability

namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- All words realizing one specified profile; unrealized profiles give the empty set. -/
noncomputable def typeClass (c : Ω → Fin (Fintype.card I + 1)) : Finset (I → Ω) :=
  Finset.univ.filter (fun x => profile x = c)

@[simp] theorem mem_typeClass (c : Ω → Fin (Fintype.card I + 1)) (x : I → Ω) :
    x ∈ typeClass c ↔ profile x = c := by simp [typeClass]

/-- Precomposition by a coordinate permutation on the full word space. -/
def permuteWords (e : Equiv.Perm I) : (I → Ω) ≃ (I → Ω) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [Fintype I] [Fintype Ω] in
@[simp] theorem permuteWords_apply (e : Equiv.Perm I) (x : I → Ω) (i : I) :
    permuteWords e x i = x (e i) := rfl

/-- The same permutation restricted to a type class. -/
noncomputable def permuteClass (c : Ω → Fin (Fintype.card I + 1)) (e : Equiv.Perm I) :
    typeClass c ≃ typeClass c :=
  (permuteWords e).subtypeEquiv (fun x => by simp [permuteWords, profile_comp_perm])

theorem typeClass_isTransitive (K : SymmetricKernel Ω)
    (c : Ω → Fin (Fintype.card I + 1)) :
    ((K.power I).restrict (typeClass c)).IsTransitive := by
  intro x y
  have hxy : profile x.val = profile y.val :=
    (mem_typeClass c x.val).1 x.property |>.trans ((mem_typeClass c y.val).1 y.property).symm
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq hxy
  refine ⟨permuteClass c e, ?_, ?_⟩
  · apply Subtype.ext
    exact funext he
  · intro a b
    change (∏ i, K (a.val (e i)) (b.val (e i))) = ∏ i, K (a.val i) (b.val i)
    exact Equiv.prod_comp e (fun i => K (a.val i) (b.val i))

theorem condition_typeClass_eq_uniform (μ : FiniteProbability Ω)
    (c : Ω → Fin (Fintype.card I + 1))
    (hc : 0 < (μ.power I).mass (typeClass c)) :
    letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
    (μ.power I).condition (typeClass c) hc = FiniteProbability.uniform := by
  letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
  apply FiniteProbability.eq_uniform_of_weights_eq
  intro x y
  apply congrArg (fun a => a / (μ.power I).mass (typeClass c))
  change (∏ i, μ.weight (x.val i)) = ∏ i, μ.weight (y.val i)
  exact prod_eq_of_profile_eq μ.weight
    (((mem_typeClass c x.val).1 x.property).trans ((mem_typeClass c y.val).1 y.property).symm)

end CoordinateTypes
end KNRSKernels

end


-- ===== module Support.Kernels.TypeLimit =====
section

/-!
# Removing the polynomial loss from type-class testing

The type-class argument compares every positive
tensor power up to a polynomial factor. The lemmas below remove that factor.
They allow zero bases and, in the first form, any fixed nonnegative prefactor.
-/

namespace KNRSKernels

open Filter
open scoped Topology

/-- The mass of a type class does not cost anything after isolated vertices
are removed: its vertex exponent is at most twice its edge exponent. -/
theorem type_mass_power_bound {u c d : ℝ} {n m : ℕ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hc : 0 ≤ c) (hnm : n ≤ 2 * m)
    (hcd : c ^ m ≤ d) : (u ^ 2 * c) ^ m ≤ u ^ n * d := by
  rw [mul_pow, ← pow_mul]
  calc
    u ^ (2 * m) * c ^ m ≤ u ^ n * c ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu hu₁ hnm) (pow_nonneg hc m)
    _ ≤ u ^ n * d := mul_le_mul_of_nonneg_left hcd (pow_nonneg hu n)

/-- A fixed polynomial loss cannot reverse the order of exponential bases.
The estimate need only hold eventually. No positivity of `a` is required. -/
theorem le_of_eventually_pow_le_polynomial_mul_pow
    {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a ^ n ≤ C * ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hratio₀ : 0 ≤ b / a := div_nonneg hb ha.le
  have hratio₁ : b / a < 1 := (div_lt_one ha).2 hba
  have hlim : Tendsto
      (fun n : ℕ => C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one d hratio₀ hratio₁).const_mul (C * 2 ^ d)
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 ≤ C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
    have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    have hshift : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hnormalized : 1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := by
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos ha n)).2
      simpa only [one_mul] using hn
    calc
      1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := hnormalized
      _ ≤ C * (2 * (n : ℝ)) ^ d * (b / a) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hshift d) hC)
          (pow_nonneg hratio₀ n)
      _ = C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
        rw [mul_pow]
        ring
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hbound
  norm_num at hbad

/-- The all-positive-integer version used after taking coordinate type classes. -/
theorem le_of_pow_le_polynomial_mul_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  apply le_of_eventually_pow_le_polynomial_mul_pow hb (show (0 : ℝ) ≤ 1 by norm_num) d
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [one_mul] using h n (lt_of_lt_of_le Nat.zero_lt_one hn)

/-- The denominator form occurring in the source's type-class estimate. -/
theorem le_of_pow_div_polynomial_le_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n / ((n : ℝ) + 1) ^ d ≤ b ^ n) :
    a ≤ b := by
  apply le_of_pow_le_polynomial_mul_pow hb d
  intro n hn
  have hdenom : 0 < ((n : ℝ) + 1) ^ d := pow_pos (by positivity) d
  simpa only [mul_comm] using (div_le_iff₀ hdenom).1 (h n hn)

end KNRSKernels

end


-- ===== module Support.Kernels.FiniteTesting =====
section

/-!
# Finite kernel testing predicates

These are explicitly finite-space statements. They do not define the
source's regular-KNRS property, which is a property of graphons on `[0,1]`.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

/-- The finite uniform vertex-transitive Markov tests for finite kernels. -/
def FiniteTransitiveTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] [Nonempty Ω] (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → FiniteProbability.uniform.IsPSD K →
    FiniteProbability.uniform.IsMarkov K → K.IsTransitive →
    1 ≤ finiteDensity H FiniteProbability.uniform K

/-- All finite weighted nonnegative PSD kernels, without Markov normalization. -/
def FinitePSDTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K →
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K

/-- All finite weighted nonnegative PSD Markov kernels. -/
def FiniteMarkovTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K → μ.IsMarkov K →
    1 ≤ finiteDensity H μ K

theorem FinitePSDTesting.markov {H : SimpleGraph V} (hH : FinitePSDTesting.{u} H) :
    FiniteMarkovTesting.{u} H := by
  intro Ω _ μ K hnonneg hpsd hmarkov
  simpa only [μ.mean_eq_one K hmarkov, one_pow] using hH Ω μ K hnonneg hpsd

theorem FiniteMarkovTesting.transitive {H : SimpleGraph V} (hH : FiniteMarkovTesting.{u} H) :
    FiniteTransitiveTesting.{u} H := by
  intro Ω _ _ K hnonneg hpsd hmarkov _
  exact hH Ω FiniteProbability.uniform K hnonneg hpsd hmarkov

/-- A transitive Markov test yields the mean-power bound on the corresponding
unnormalized transitive kernel. Zero mean is handled without division. -/
theorem FiniteTransitiveTesting.mean_lower_bound {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (K : SymmetricKernel Ω) (hnonneg : ∀ x y, 0 ≤ K x y)
    (hpsd : FiniteProbability.uniform.IsPSD K) (htrans : K.IsTransitive) :
    FiniteProbability.uniform.mean K ^ H.edgeSet.ncard ≤
      finiteDensity H FiniteProbability.uniform K := by
  let μ : FiniteProbability Ω := FiniteProbability.uniform
  change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
  have hm : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hz : μ.mean K = 0
  · by_cases he : H.edgeSet.ncard = 0
    · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
        ((Set.ncard_eq_zero (Set.toFinite _)).mp he)
      simp [hbot]
    · simpa only [hz, zero_pow he] using finiteDensity_nonneg H μ K hnonneg
  · have hp : 0 < μ.mean K := lt_of_le_of_ne hm (Ne.symm hz)
    have hscaled : ∀ x y, 0 ≤ K.scale (μ.mean K)⁻¹ x y :=
      fun x y => mul_nonneg (inv_nonneg.mpr hm) (hnonneg x y)
    have ht := hH Ω (K.scale (μ.mean K)⁻¹) hscaled
      (μ.isPSD_scale K hpsd _ (inv_nonneg.mpr hm))
      (htrans.normalize_isMarkov hz) (htrans.scale _)
    rw [finiteDensity_scale] at ht
    change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
    calc
      μ.mean K ^ H.edgeSet.ncard = μ.mean K ^ H.edgeSet.ncard * 1 := (mul_one _).symm
      _ ≤ μ.mean K ^ H.edgeSet.ncard *
          ((μ.mean K)⁻¹ ^ H.edgeSet.ncard * finiteDensity H μ K) :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg hm _)
      _ = finiteDensity H μ K := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hp), one_pow, one_mul]

end KNRSKernels

end


-- ===== module Support.Kernels.FiniteMass =====
section

/-!
# Diagonal mass retained by a finite PSD compression

The coordinate-type argument only needs the following elementary matrix
estimate. We obtain it from positivity on differences of two coordinate
vectors, avoiding any choice of square roots.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem twice_entry_le_diagonal_sum {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (i j : ι) : 2 * A i j ≤ A i i + A j j := by
  have h := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -1]
  have hs : A j i = A i j := by simpa using hA.isHermitian.apply i j
  simp [dotProduct, Matrix.mulVec, Matrix.submatrix, Fin.sum_univ_two, hs] at h
  linarith

/-- Some diagonal entry retains at least the square-of-cardinality fraction
of the total matrix mass. This does not require entrywise nonnegativity. -/
theorem exists_diagonal_mass [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ i, (∑ j, ∑ k, A j k) ≤ (Fintype.card ι : ℝ) ^ 2 * A i i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => A j j)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    (∑ j, ∑ k, A j k) ≤ ∑ _j : ι, ∑ _k : ι, A i i := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have hj := hi j (Finset.mem_univ j)
      have hk := hi k (Finset.mem_univ k)
      have hjk := twice_entry_le_diagonal_sum hA j k
      linarith
    _ = (Fintype.card ι : ℝ) ^ 2 * A i i := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The selected type has strictly positive internal mass whenever the
total mass is positive, including in the presence of empty/null classes. -/
theorem exists_positive_diagonal_mass {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hpos : 0 < ∑ j, ∑ k, A j k) :
    ∃ i, 0 < A i i ∧
      (∑ j, ∑ k, A j k) / (Fintype.card ι : ℝ) ^ 2 ≤ A i i := by
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at hpos
  obtain ⟨i, hi⟩ := exists_diagonal_mass hA
  have hc : 0 < (Fintype.card ι : ℝ) ^ 2 := by positivity
  refine ⟨i, ?_, (div_le_iff₀ hc).2 ?_⟩
  · exact (mul_pos_iff_of_pos_left hc).1 (lt_of_lt_of_le hpos hi)
  · simpa only [mul_comm] using hi

end KNRSKernels

end


-- ===== module Support.Kernels.FiniteCompression =====
section

/-!
# Finite partition compression

The block matrix records unnormalized edge mass. Empty cells and cells of
zero probability are allowed throughout.
-/

open scoped BigOperators Classical
open Matrix

namespace KNRSKernels
namespace FiniteProbability

variable {Ω T : Type*} [Fintype Ω]

/-- Indicator matrix of the cells of a finite partition map. -/
noncomputable def indicatorMatrix (c : Ω → T) : Matrix T Ω ℝ :=
  fun i x => if c x = i then 1 else 0

/-- Total kernel mass between two cells of a finite partition. -/
noncomputable def blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : Matrix T T ℝ :=
  fun i j => ∑ x, ∑ y,
    if c x = i ∧ c y = j then μ.weight x * K x y * μ.weight y else 0

theorem blockMass_eq_compression (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) :
    μ.blockMass K c = indicatorMatrix c * μ.weightedMatrix K * (indicatorMatrix c)ᴴ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [blockMass, Matrix.mul_apply, Matrix.conjTranspose_apply,
    indicatorMatrix, weightedMatrix, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : c x = i
  · by_cases hy : c y = j <;> simp [hx, hy]
  · simp [hx]

/-- Compression by a partition preserves operator PSD. -/
theorem blockMass_posSemidef [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) :
    (μ.blockMass K c).PosSemidef := by
  rw [μ.blockMass_eq_compression K c]
  exact (show (μ.weightedMatrix K).PosSemidef from hK).mul_mul_conjTranspose_same
    (indicatorMatrix c)

theorem blockMass_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (hK : ∀ x y, 0 ≤ K x y) (i j : T) :
    0 ≤ μ.blockMass K c i j := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hxy : c x = i ∧ c y = j
  · simp only [if_pos hxy]
    exact mul_nonneg (mul_nonneg (μ.nonneg x) (hK x y)) (μ.nonneg y)
  · simp only [if_neg hxy, le_refl]

/-- The compression retains all edge mass, including mass in cross-cell entries. -/
theorem sum_blockMass [Fintype T] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : ∑ i, ∑ j, μ.blockMass K c i j = μ.mean K := by
  unfold blockMass mean
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset T))
    (t := (Finset.univ : Finset Ω))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_and, mul_assoc, mul_left_comm, mul_comm]

theorem blockMass_eq_sum_filter (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i j : T) :
    μ.blockMass K c i j =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = j),
          μ.weight x * μ.weight y * K x y := by
  simp only [blockMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : c x = i
  · simp only [hx, true_and, if_true]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : c y = j
    · simp only [hy, if_true]
      ring
    · simp only [hy, if_false]
  · simp [hx]

theorem blockMass_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) :
    μ.blockMass K c i i =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = i),
          μ.weight x * μ.weight y * K x y :=
  μ.blockMass_eq_sum_filter K c i i

/-- Positive internal kernel mass implies positive probability mass of the cell.
No sign condition on the kernel is needed. -/
theorem mass_pos_of_blockMass_pos (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) (hpos : 0 < μ.blockMass K c i i) :
    0 < μ.mass (Finset.univ.filter (fun x => c x = i)) := by
  by_contra h
  have hzero : μ.mass (Finset.univ.filter (fun x => c x = i)) = 0 :=
    le_antisymm (le_of_not_gt h) (μ.mass_nonneg _)
  have hweights : ∀ x ∈ Finset.univ.filter (fun x => c x = i), μ.weight x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).1 hzero
  have hblock : μ.blockMass K c i i = 0 := by
    rw [μ.blockMass_diagonal K c i]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [hweights x hx, zero_mul, Finset.sum_const_zero]
  exact (ne_of_gt hpos) hblock

/-- The conditional mean equals internal mass divided by the square of cell mass. -/
theorem condition_mean_eq_blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T)
    (hs : 0 < μ.mass (Finset.univ.filter (fun x => c x = i))) :
    μ.mass (Finset.univ.filter (fun x => c x = i)) ^ 2 *
        (μ.condition (Finset.univ.filter (fun x => c x = i)) hs).mean
          (K.restrict (Finset.univ.filter (fun x => c x = i))) =
      μ.blockMass K c i i := by
  let s := Finset.univ.filter (fun x => c x = i)
  change μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) = μ.blockMass K c i i
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) =
            (μ.mass s / μ.mass s) ^ 2 *
              (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)
    _ = μ.blockMass K c i i := (μ.blockMass_diagonal K c i).symm

/-- A positive total edge mass yields a positive internal cell retaining at
least the square-of-cell-count fraction. No cell-mass positivity is assumed. -/
theorem exists_positive_block [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) (hq : 0 < μ.mean K) :
    ∃ i, 0 < μ.blockMass K c i i ∧
      μ.mean K / (Fintype.card T : ℝ) ^ 2 ≤ μ.blockMass K c i i := by
  have htotal : 0 < ∑ i, ∑ j, μ.blockMass K c i j := by
    rwa [μ.sum_blockMass K c]
  simpa only [μ.sum_blockMass K c] using
    exists_positive_diagonal_mass (μ.blockMass_posSemidef K c hK) htotal

end FiniteProbability


end KNRSKernels

end


-- ===== module Support.Kernels.IsolatedVertices =====
section

/-!
# Removing isolated vertices

Restricting to any vertex set containing the graph support preserves the
finite weighted kernel density. All probability weights, including zero,
and all finite simple graphs, including the empty graph, are allowed.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {V Ω : Type*}

namespace FiniteProbability

variable [Fintype V] [Fintype Ω]

/-- Product mass splits over a vertex subset and its complement. -/
theorem assignmentMass_subtype_mul_compl (μ : FiniteProbability Ω)
    (s : Set V) (x : V → Ω) :
    μ.assignmentMass (fun v : s => x v.val) *
      μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val) = μ.assignmentMass x :=
  Fintype.prod_subtype_mul_prod_subtype (· ∈ s) (fun v => μ.weight (x v))

/-- Summing coordinates outside a specified vertex subset contributes mass one. -/
theorem sum_assignmentMass_restrict (μ : FiniteProbability Ω)
    (s : Set V) (f : (s → Ω) → ℝ) :
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
      ∑ y : s → Ω, μ.assignmentMass y * f y := by
  classical
  calc
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
        ∑ p : (s → Ω) × ((sᶜ : Set V) → Ω),
          (μ.assignmentMass p.1 * f p.1) * μ.assignmentMass p.2 := by
      apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Ω))
      intro x
      change μ.assignmentMass x * f (fun v : s => x v.val) =
        (μ.assignmentMass (fun v : s => x v.val) * f (fun v : s => x v.val)) *
          μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val)
      rw [← μ.assignmentMass_subtype_mul_compl s x]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hsum : (∑ y : (sᶜ : Set V) → Ω, μ.assignmentMass y) = 1 := by
        convert! (μ.sum_assignmentMass (V := (sᶜ : Set V))) using 1
        apply Finset.sum_congr (by ext y; simp)
        intro y _
        rfl
      simp only [← Finset.mul_sum, hsum, mul_one]

end FiniteProbability

/-- The edge product is unchanged by restricting assignments to a set containing the support. -/
theorem edgeProduct_induce_of_support_subset [Fintype V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (K : SymmetricKernel Ω) (x : V → Ω) :
    (∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e) =
      ∏ e ∈ H.edgeFinset, K.edgeValue x e := by
  classical
  rw [← SimpleGraph.map_edgeFinset_induce_of_support_subset hs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Removing any isolated vertices leaves the finite kernel density unchanged. -/
theorem finiteDensity_induce_of_support_subset [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce s) μ K = finiteDensity H μ K := by
  classical
  calc
    finiteDensity (H.induce s) μ K =
        ∑ x : V → Ω, μ.assignmentMass x *
          ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e := by
      unfold finiteDensity
      calc
        _ = ∑ y : s → Ω, μ.assignmentMass y *
            ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e := by
          apply Finset.sum_congr (by ext y; simp)
          intro y _
          rfl
        _ = _ :=
          (μ.sum_assignmentMass_restrict s
            (fun y => ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e)).symm
    _ = finiteDensity H μ K := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      rw [edgeProduct_induce_of_support_subset H hs K x]

/-- Deleting all isolated vertices preserves finite kernel density, including for an empty graph. -/
theorem finiteDensity_induce_support [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce H.support) μ K = finiteDensity H μ K := by
  refine Eq.trans ?_ (finiteDensity_induce_of_support_subset H Set.Subset.rfl μ K)
  exact congrArg (fun i : Fintype H.support =>
    @finiteDensity Ω H.support _ i (H.induce H.support) μ K) (Subsingleton.elim _ _)

/-- Restricting to a vertex set containing the support preserves the number of edges. -/
theorem ncard_edges_induce_of_support_subset [Finite V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s) :
    (H.induce s).edgeSet.ncard = H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
    (SimpleGraph.card_edgeFinset_induce_of_support_subset hs)

/-- Deleting all isolated vertices preserves the number of edges. -/
theorem ncard_edges_induce_support [Finite V] (H : SimpleGraph V) :
    (H.induce H.support).edgeSet.ncard = H.edgeSet.ncard :=
  ncard_edges_induce_of_support_subset H Set.Subset.rfl

/-- Each vertex in the graph support accounts for at least one in the degree sum. -/
theorem ncard_support_le_twice_ncard_edges [Finite V] (H : SimpleGraph V) :
    H.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  calc
    H.support.ncard = ∑ _v ∈ H.support.toFinset, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    _ ≤ ∑ v ∈ H.support.toFinset, H.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (H.degree_pos_iff_mem_support v).mpr (Set.mem_toFinset.mp hv)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_support_eq_twice_card_edges
    _ = 2 * H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      rfl

/-- The induced graph on the support has at most twice as many vertices as the original has edges. -/
theorem card_vertices_induce_support_le [Fintype V] (H : SimpleGraph V) :
    Fintype.card H.support ≤ 2 * H.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_support_le_twice_ncard_edges H

end KNRSKernels

end


-- ===== module Support.Kernels.FiniteTestingEquivalence =====
section

/-!
# The finite-space testing equivalence

Uniform transitive
Markov tests imply every finite weighted PSD test. Passing to arbitrary
probability spaces and identifying graphon regular-KNRS remain separate.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

theorem FiniteTransitiveTesting.psd_of_card_le_twice_edges {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H)
    (hvertices : Fintype.card V ≤ 2 * H.edgeSet.ncard) :
    FinitePSDTesting.{u} H := by
  classical
  intro Ω _ μ K hnonneg hpsd
  have hq : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hm : H.edgeSet.ncard = 0
  · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
      ((Set.ncard_eq_zero (Set.toFinite _)).mp hm)
    simp [hbot]
  by_cases hzero : μ.mean K = 0
  · simpa only [hzero, zero_pow hm] using finiteDensity_nonneg H μ K hnonneg
  have hqpos : 0 < μ.mean K := lt_of_le_of_ne hq (Ne.symm hzero)
  apply le_of_pow_le_polynomial_mul_pow (finiteDensity_nonneg H μ K hnonneg)
    (2 * Fintype.card Ω * H.edgeSet.ncard)
  intro r _hr
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let μr := μ.power (Fin r)
  let L := K.power (Fin r)
  let T := Ω → Fin (Fintype.card (Fin r) + 1)
  letI : DecidableEq T := fun a b => Classical.propDecidable (a = b)
  let c : (Fin r → Ω) → T := CoordinateTypes.profile
  have hL : μr.IsPSD L := μ.isPSD_power K (Fin r) hpsd
  have hLnonneg : ∀ x y, 0 ≤ L x y := K.power_nonneg (Fin r) hnonneg
  have hLmean : μr.mean L = μ.mean K ^ r := by
    simp only [μr, L, FiniteProbability.mean_power, Fintype.card_fin]
  obtain ⟨i, hEi, hmass⟩ := μr.exists_positive_block L c hL
    (hLmean.symm ▸ pow_pos hqpos r)
  let s := CoordinateTypes.typeClass i
  have hcell : s = Finset.univ.filter (fun x => c x = i) := by
    ext x
    simp [s, CoordinateTypes.typeClass, c]
  have hs' := μr.mass_pos_of_blockMass_pos L c i hEi
  have hs : 0 < μr.mass s := by simpa only [← hcell] using hs'
  letI : Nonempty s := μr.nonempty_of_mass_pos s hs
  let ν := μr.condition s hs
  let R := L.restrict s
  have huniform : ν = FiniteProbability.uniform :=
    CoordinateTypes.condition_typeClass_eq_uniform μ i hs
  have hRpsd : ν.IsPSD R := μr.isPSD_condition L hL s hs
  have hRnonneg : ∀ x y, 0 ≤ R x y := L.restrict_nonneg s hLnonneg
  have hRtest : ν.mean R ^ H.edgeSet.ncard ≤ finiteDensity H ν R := by
    rw [huniform] at hRpsd ⊢
    exact hH.mean_lower_bound R hRnonneg hRpsd (CoordinateTypes.typeClass_isTransitive K i)
  have hdiag : μr.mass s ^ 2 * ν.mean R = μr.blockMass L c i i := by
    change μr.mass s ^ 2 * (μr.condition s hs).mean (L.restrict s) = _
    rw [μr.condition_mean L s hs, hcell]
    exact (μr.blockMass_diagonal L c i).symm
  have hretained : μr.blockMass L c i i ^ H.edgeSet.ncard ≤ finiteDensity H μr L := by
    rw [← hdiag]
    exact (type_mass_power_bound (μr.mass_nonneg s) (μr.mass_le_one s)
      (ν.mean_nonneg R hRnonneg) hvertices hRtest).trans
        (finiteDensity_condition_le H μr L hLnonneg s hs)
  have hT : Fintype.card T = (r + 1) ^ Fintype.card Ω := by
    simp [T]
  have hTpos : 0 < (Fintype.card T : ℝ) ^ 2 := by
    rw [hT]
    positivity
  have hmass' : μ.mean K ^ r ≤
      (Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i := by
    rw [hLmean] at hmass
    simpa only [mul_comm] using (div_le_iff₀ hTpos).1 hmass
  calc
    (μ.mean K ^ H.edgeSet.ncard) ^ r = (μ.mean K ^ r) ^ H.edgeSet.ncard := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i) ^ H.edgeSet.ncard :=
      pow_le_pow_left₀ (pow_nonneg hq r) hmass' _
    _ = (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) *
        μr.blockMass L c i i ^ H.edgeSet.ncard := by rw [mul_pow, ← pow_mul]
    _ ≤ (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) * finiteDensity H μr L :=
      mul_le_mul_of_nonneg_left hretained (by positivity)
    _ = ((r : ℝ) + 1) ^ (2 * Fintype.card Ω * H.edgeSet.ncard) *
        finiteDensity H μ K ^ r := by
      simp only [hT, Nat.cast_pow, Nat.cast_add, Nat.cast_one, μr, L,
        finiteDensity_power, Fintype.card_fin, ← pow_mul]
      congr 2
      ring

/-- Finite uniform transitive Markov kernels suffice for all finite weighted
PSD kernels. Isolated vertices are removed only within this proof and restored
by exact density and edge-count identities. -/
theorem FiniteTransitiveTesting.psd {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) : FinitePSDTesting.{u} H := by
  classical
  have hs : FiniteTransitiveTesting.{u} (H.induce H.support) := by
    intro Ω _ _ K hnonneg hpsd hmarkov htrans
    rw [finiteDensity_induce_support]
    exact hH Ω K hnonneg hpsd hmarkov htrans
  have hcard : Fintype.card H.support ≤ 2 * (H.induce H.support).edgeSet.ncard := by
    rw [ncard_edges_induce_support]
    exact card_vertices_induce_support_le H
  intro Ω _ μ K hnonneg hpsd
  have h := hs.psd_of_card_le_twice_edges hcard Ω μ K hnonneg hpsd
  simpa only [ncard_edges_induce_support, finiteDensity_induce_support] using h

end KNRSKernels

end


-- ===== module Projects.HG.KNRS.KernelWitness =====
section

/-! # From a strict finite Markov deficit to a regular locally dense graphon

The finite testing lemma lets us pass to uniform
weights. We keep a factor of two of spare range for the finite transfer.
-/

namespace HG.KNRS
open KNRSKernels MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] {H : SimpleGraph V}

structure Deficit (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  psd : μ.IsPSD K
  markov : μ.IsMarkov K
  strict : finiteDensity H μ K < 1

def StrictKernel (H : SimpleGraph V) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    Deficit H μ K

theorem StrictKernel.uniform (h : StrictKernel H) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (K : SymmetricKernel Ω),
      Deficit H FiniteProbability.uniform K := by
  obtain ⟨Ω,fi,μ,K,hK⟩ := h
  by_contra hf
  have ht : FiniteTransitiveTesting.{0} H := by
    intro T ft nt L hn hs hm _
    exact le_of_not_gt fun hl => hf ⟨T,ft,nt,L,hn,hs,hm,hl⟩
  exact hK.strict.not_ge (ht.psd.markov Ω μ K hK.nonneg hK.psd hK.markov)

def GraphonDeficit (H : SimpleGraph V) (p : ℝ) : Prop :=
  ∃ W : SymmetricKernel unitInterval, IsGraphon W ∧ KernelRegular volume W p ∧
    LocallyDense volume W p ∧ kernelDensity H volume W < p ^ H.edgeSet.ncard

def Spare (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  p ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ x y, 2 * p * K x y ≤ 1

variable {μ : FiniteProbability Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.spare (h : Deficit H μ K) : ∃ p, Spare K p := by
  let t := ∑ x, ∑ y, K x y
  have ht : 0 ≤ t := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h.nonneg x y
  have hd : 0 < 2 * (1+t) := by linarith
  refine ⟨1 / (2 * (1+t)), ⟨one_div_pos.mpr hd,(div_lt_iff₀ hd).mpr (by linarith)⟩,?_⟩
  intro x y
  have hx : K x y ≤ t :=
    (Finset.single_le_sum (fun i _ => h.nonneg x i) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => h.nonneg j i))
        (Finset.mem_univ x))
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith

theorem Deficit.graphon (h : Deficit H μ K) (hp : Spare K p) : GraphonDeficit H p := by
  letI : MeasurableSpace Ω := ⊤
  obtain ⟨f, hf⟩ := exists_measurePreserving_from_unitInterval μ
  let L := K.pullback f
  have hL : AdmissibleKernel volume L :=
    admissibleKernel_pullback_finite volume μ hf K h.nonneg h.psd
  have hM : KernelMarkov volume L := kernelMarkov_pullback_finite volume μ hf K h.markov
  let W := L.scale p
  have hW : IsGraphon W := by
    refine ⟨(memLp_kernel_scale volume L ∞ hL.bounded p).aestronglyMeasurable, ?_⟩
    filter_upwards with z
    change p * K (f z.1) (f z.2) ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg hp.1.1.le (h.nonneg _ _), by linarith [hp.2 (f z.1) (f z.2)]⟩
  refine ⟨W,hW,?_,?_,?_⟩
  · simpa only [mul_one] using (show KernelRegular volume L 1 from hM).scale p
  · apply LocallyDense_of_kernelPSD_subConst volume W p hW.bounded
    have heq : W.subConst p = L.centered.scale p := by
      dsimp only [W]
      cases L
      unfold SymmetricKernel.scale SymmetricKernel.subConst SymmetricKernel.centered
      congr 1
      funext x y
      ring
    rw [heq]
    exact kernelPSD_scale volume L.centered
      (kernelPSD_centered volume L hL.bounded hL.psd hM) p hp.1.1.le
  · have hd : kernelDensity H volume L = finiteDensity H μ K :=
      kernelDensity_pullback_finite H volume μ hf K
    rw [show W = L.scale p from rfl, kernelDensity_scale, hd]
    exact mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict

/-- The density target and deficit are fixed first. The small increase in
the sampling probability may then depend on the requested regularity. -/
theorem Deficit.slack (h : Deficit H μ K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ q : ℝ,
      p < q ∧ q ≤ p + δ/2 ∧ q ≤ 2*p ∧ finiteDensity H μ (K.scale q) < p^H.edgeSet.ncard - ε := by
  let m := H.edgeSet.ncard
  let a := finiteDensity H μ K
  have ha : 0 ≤ a := finiteDensity_nonneg H μ K h.nonneg
  have hlt : p^m * a < p^m := mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict
  have hu : p^m ≤ 1 := pow_le_one₀ hp.1.1.le hp.1.2.le
  let ε := (p^m - p^m*a)/2
  have hε : ε ∈ Set.Ioo (0:ℝ) 1 := by
    dsimp [ε]
    constructor <;> linarith [mul_nonneg (pow_pos hp.1.1 m).le ha]
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  have hc : Continuous (fun q : ℝ => q^m*a) := by fun_prop
  have he : ∀ᶠ q in 𝓝[>] p, q^m*a < p^m - ε :=
    (hc.continuousWithinAt (s := Set.Ioi p) (x := p)).eventually
      (gt_mem_nhds (show p^m*a < p^m - ε by dsimp [ε]; linarith))
  have h₁ : ∀ᶠ q in 𝓝[>] p, p < q := self_mem_nhdsWithin
  have h₂ : ∀ᶠ q in 𝓝[>] p, q < p+δ/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  have h₃ : ∀ᶠ q in 𝓝[>] p, q < 2*p :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [hp.1.1]))
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := (he.and (h₁.and (h₂.and h₃))).exists
  refine ⟨q,hq₁,hq₂.le,hq₃.le,?_⟩
  rw [finiteDensity_scale]
  exact hq

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.CompletelyPositive =====
section

/-! # The two probability spaces for the completely positive factorization

The two sides may have different sizes and different probability weights.
All rows and columns are normalized, even at states with zero weight.
-/

namespace HG.KNRS
open Finset KNRSKernels
noncomputable section

variable {X Y I J V : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype V]

structure BiMarkov (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ B x y
  row : ∀ x, ∑ y, ν.weight y * B x y = 1
  col : ∀ y, ∑ x, μ.weight x * B x y = 1

def gram (ν : FiniteProbability Y) (B : X → Y → ℝ) : SymmetricKernel X where
  val x y := ∑ z, ν.weight z * (B x z * B y z)
  symm x y := sum_congr rfl fun z _ => by rw [mul_comm (B x z)]

variable {μ : FiniteProbability X} {ν : FiniteProbability Y} {B : X → Y → ℝ}

theorem BiMarkov.nonneg_gram (h : BiMarkov μ ν B) (x y : X) : 0 ≤ gram ν B x y :=
  sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (mul_nonneg (h.nonneg x z) (h.nonneg y z))

theorem BiMarkov.markov_gram (h : BiMarkov μ ν B) : μ.IsMarkov (gram ν B) := by
  intro x _
  simp only [gram, mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (h.row x)
  apply sum_congr rfl
  intro z _
  calc
    _ = ν.weight z * B x z * ∑ y, μ.weight y * B y z := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h.col, mul_one]

theorem gram_energy (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) (f : X → ℝ) :
    μ.bilinear (gram ν B) f f = ∑ z, ν.weight z * (∑ x, μ.weight x * f x * B x z)^2 := by
  simp only [FiniteProbability.bilinear, gram, sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem gram_psd (μ : FiniteProbability X) (ν : FiniteProbability Y) (B : X → Y → ℝ) :
    μ.IsPSD (gram ν B) := by
  apply (μ.isPSD_iff_bilinear_nonneg _).mpr
  intro f
  rw [gram_energy]
  exact sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (sq_nonneg _)

theorem BiMarkov.strict {H : SimpleGraph V} (h : BiMarkov μ ν B)
    (hl : finiteDensity H μ (gram ν B) < 1) : StrictKernel H :=
  ⟨X,inferInstance,μ,gram ν B,h.nonneg_gram,gram_psd _ _ _,h.markov_gram,hl⟩

def dilute (r : ℝ) (B : X → Y → ℝ) (x : X) (y : Y) := 1 + r*(B x y - 1)

theorem BiMarkov.dilution {r : ℝ} (h : BiMarkov μ ν B) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    BiMarkov μ ν (dilute r B) := by
  constructor
  · intro x y
    unfold HG.KNRS.dilute
    linarith [hr.2,mul_nonneg hr.1 (h.nonneg x y)]
  · intro x
    have he (y : Y) : ν.weight y * HG.KNRS.dilute r B x y =
        ν.weight y + r*(ν.weight y * B x y - ν.weight y) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,ν.total,h.row]
    ring
  · intro y
    have he (x : X) : μ.weight x * HG.KNRS.dilute r B x y =
        μ.weight x + r*(μ.weight x * B x y - μ.weight x) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,μ.total,h.col]
    ring

def block (B : I → J → X → Y → ℝ) (u : I × X) (v : J × Y) :=
  B u.1 v.1 u.2 v.2

theorem BiMarkov.blocks (π : FiniteProbability I) (ρ : FiniteProbability J)
    {B : I → J → X → Y → ℝ} (h : ∀ i j, BiMarkov μ ν (B i j)) :
    BiMarkov (π.prod μ) (ρ.prod ν) (block B) := by
  constructor
  · exact fun u v => (h _ _).nonneg u.2 v.2
  · intro u
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun j => (h u.1 j).row u.2,mul_one] using
      (show ∑ j, ρ.weight j * 1 = 1 by simp [ρ.total])
  · intro v
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun i => (h i v.1).col v.2,mul_one] using
      (show ∑ i, π.weight i * 1 = 1 by simp [π.total])

def overlap (ν : FiniteProbability Y) (B C : X → Y → ℝ) (x y : X) :=
  ∑ z, ν.weight z * (B x z * C y z)

theorem BiMarkov.overlap_dilute {C : X → Y → ℝ} (h : BiMarkov μ ν B)
    (k : BiMarkov μ ν C) (r s : ℝ) (x y : X) :
    overlap ν (dilute r B) (dilute s C) x y =
      1 + r*s*(overlap ν B C x y - 1) := by
  have he (z : Y) : ν.weight z * (HG.KNRS.dilute r B x z * HG.KNRS.dilute s C y z) =
      ν.weight z + r * (ν.weight z * B x z - ν.weight z) +
      s * (ν.weight z * C y z - ν.weight z) + r*s*(ν.weight z*(B x z*C y z) -
        ν.weight z*B x z - ν.weight z*C y z + ν.weight z) := by
    unfold HG.KNRS.dilute
    ring
  simp only [overlap, he, sum_add_distrib, ← mul_sum, sum_sub_distrib,ν.total,h.row,k.row]
  ring

omit [Fintype X] [Fintype I] in
theorem gram_block (ρ : FiniteProbability J) (ν : FiniteProbability Y)
    (B : I → J → X → Y → ℝ) (u v : I × X) :
    gram (ρ.prod ν) (block B) u v =
      ∑ j, ρ.weight j * overlap ν (B u.1 j) (B v.1 j) u.2 v.2 := by
  simp only [gram, Fintype.sum_prod_type, block, FiniteProbability.prod_weight, overlap,
    mul_sum,mul_assoc]

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.HalfKernels =====
section

/-! # Independent matrix coordinates and mixtures of half-kernels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I]

structure Half (X : Type) [Fintype X] where
  μ : FiniteProbability X
  k : Setting → X → X → ℝ
  off : ∀ x y, k none x y = 1
  normalized : ∀ σ, BiMarkov μ μ (k σ)

def mix (w : I → ℝ) (K : I → X → X → ℝ) (x y : X) := ∑ i, w i * K i x y

theorem mix_normalized {μ : FiniteProbability X} {K : I → X → X → ℝ}
    {w : I → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hk : ∀ i, BiMarkov μ μ (K i)) : BiMarkov μ μ (mix w K) := by
  constructor
  · exact fun x y => sum_nonneg fun i _ => mul_nonneg (h0 i) ((hk i).nonneg x y)
  · intro x
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).row,mul_one]
  · intro y
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).col,mul_one]

theorem mix_overlap (μ : FiniteProbability X) (K L : I → X → X → ℝ)
    (w v : I → ℝ) (x y : X) :
    overlap μ (mix w K) (mix v L) x y =
      ∑ i, ∑ j, w i * v j * overlap μ (K i) (L j) x y := by
  conv_rhs => rw [sum_comm]
  simp only [overlap,mix,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring

variable (L : Half X)

def Half.coords : FiniteProbability (Link → X) where
  weight x := ∏ γ, L.μ.weight (x γ)
  nonneg _ := prod_nonneg fun _ _ => L.μ.nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [L.μ.total,prod_const_one]

@[simp] theorem Half.coords_weight (x : Link → X) :
    L.coords.weight x = ∏ γ, L.μ.weight (x γ) := rfl

def tensorHalf (e : Link) (d : Switch) (x y : Link → X) :=
  ∏ γ, L.k (channel e d γ) (x γ) (y γ)

theorem tensor_normalized (e : Link) (d : Switch) :
    BiMarkov L.coords L.coords (tensorHalf L e d) := by
  constructor
  · exact fun _ _ => prod_nonneg fun _ _ => (L.normalized _).nonneg _ _
  · intro x
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) (x γ) z)]
    exact prod_eq_one fun γ _ => (L.normalized _).row (x γ)
  · intro y
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) z (y γ))]
    exact prod_eq_one fun γ _ => (L.normalized _).col (y γ)

def Half.joint (α : Setting × Setting) := overlap L.μ (L.k α.1) (L.k α.2)

theorem tensor_overlap (e : Link) (d d' : Switch) (x y : Link → X) :
    overlap L.coords (tensorHalf L e d) (tensorHalf L e d') x y =
      ∏ γ, L.joint (channel e d γ,channel e d' γ) (x γ) (y γ) := by
  simp only [overlap,Half.coords_weight,tensorHalf,← prod_mul_distrib,Half.joint]
  rw [Fintype.prod_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def sideKernel (a : Atom F) (t : Tag F) := mix (halfWeight P ρ a t) (tensorHalf L (owner t))

omit [Fintype F] in
theorem side_normalized (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    BiMarkov L.coords L.coords (sideKernel L P ρ a t) :=
  mix_normalized (gate_nonneg _ _ (rate_range P hρ a t)) (gate_total ..) (tensor_normalized L _)

local instance tagNonempty : Nonempty (Tag F) := ⟨.inl ((0,0,0),0)⟩

def auxLaw (F : Type) [Field F] [Fintype F] := (FiniteProbability.uniform (Ω := Tag F)).prod
  L.coords

def mainLaw : FiniteProbability (Atom F × (Link → X)) :=
  (typeLaw P ρ).prod L.coords

def assembled (F : Type) [Field F] [Fintype F] :=
  gram (auxLaw L F) (block (sideKernel L P ρ))

theorem assembled_normalized (hρ : 0 ≤ ρ) :
    BiMarkov (mainLaw L P ρ (F := F)) (auxLaw L F) (block (sideKernel L P ρ)) :=
  BiMarkov.blocks _ _ (side_normalized L P ρ hρ)

theorem assembled_apply (a b : Atom F) (x y : Link → X) :
    assembled L P ρ F (a,x) (b,y) =
      ∑ u : ChoicePair F, edgeWeight P ρ a b u * ∏ γ, L.joint (word u γ) (x γ) (y γ) := by
  rw [assembled,auxLaw,gram_block]
  simp only [sideKernel,mix_overlap,tensor_overlap,FiniteProbability.uniform_weight,
    Fintype.sum_prod_type,edgeWeight,word,mul_sum,mul_assoc]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FourierTransition =====
section

/-! # The random increment construction on the character group

Working on the dual of the frequency group avoids any choice of a basis
for a symmetric form. The Fourier transform here is the expectation of
evaluation at a frequency, with the positive sign in the exponent.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

abbrev Spatial (M : Type) [AddCommGroup M] := AddChar M ℂ
abbrev Law (M : Type) [AddCommGroup M] [Fintype M] := FiniteProbability (Spatial M)

def coef (μ : Law M) (m : M) := ∑ x, (μ.weight x : ℂ) * x m

theorem coef_uniform (m : M) : coef uniform m = if m = 0 then 1 else 0 := by
  simp only [coef,uniform_weight,AddChar.card_eq, ← mul_sum, AddChar.sum_apply_eq_ite,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · exact mul_zero _

def transition (μ : Law M) (x y : Spatial M) := Fintype.card M * μ.weight (y-x)

theorem weighted_transition (μ : Law M) (x y : Spatial M) :
    uniform.weight y * transition μ x y = μ.weight (y-x) := by
  rw [transition,uniform_weight,AddChar.card_eq,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card M : ℝ) ≠ 0),one_mul]

theorem uniform_transition (x y : Spatial M) : transition uniform x y = 1 := by
  rw [transition,uniform_weight,AddChar.card_eq]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem transition_normalized (μ : Law M) : BiMarkov uniform uniform (transition μ) := by
  constructor
  · exact fun x y => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg _)
  · intro x
    simp_rw [weighted_transition]
    exact ((Equiv.subRight x).sum_comp μ.weight).trans μ.total
  · intro y
    have he (x : Spatial M) : uniform.weight x * transition μ x y = μ.weight (y-x) :=
      weighted_transition μ x y
    simp_rw [he]
    exact ((Equiv.subLeft y).sum_comp μ.weight).trans μ.total

theorem transition_eigen (μ : Law M) (y : Spatial M) (m : M) :
    ∑ z, (uniform.weight z : ℂ) * (transition μ y z : ℂ) * z m = coef μ m * y m := by
  simp only [← Complex.ofReal_mul,weighted_transition]
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun z => (μ.weight (z-y) : ℂ) * z m)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,AddChar.add_apply,coef,sum_mul,mul_assoc]

theorem transition_fourier (μ : Law M) (x z : Spatial M) :
    (transition μ x z : ℂ) = ∑ m, coef μ m * (x m * z (-m)) := by
  simp only [coef,sum_mul]
  rw [sum_comm]
  have he (y : Spatial M) : (∑ m, (μ.weight y : ℂ) * y m * (x m * z (-m))) =
      (μ.weight y : ℂ) * (if y = z-x then (Fintype.card M : ℂ) else 0) := by
    have hi : (y+x-z = 0) ↔ y = z-x := by rw [sub_eq_zero,eq_sub_iff_add_eq]
    calc
      _ = (μ.weight y : ℂ) * ∑ m, (y+x-z) m := by
        simp only [mul_sum,AddChar.sub_apply,AddChar.add_apply,mul_assoc]
      _ = _ := by simp only [AddChar.sum_eq_ite,hi]
  simp_rw [he]
  simp [transition,mul_comm]

theorem overlap_fourier (μ ν : Law M) (x y : Spatial M) :
    (overlap uniform (transition μ) (transition ν) x y : ℂ) =
      ∑ m, coef μ m * coef ν (-m) * (x m * y (-m)) := by
  simp only [overlap,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [transition_fourier μ x, sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  calc
    _ = (coef μ m * x m) *
        ∑ z, (uniform.weight z : ℂ) * (transition ν y z : ℂ) * z (-m) := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by rw [transition_eigen]; ring

def walkLaw (μ : Bool → Law M) : Setting → Law M
  | none => uniform
  | some σ => μ σ

def walkHalf (μ : Bool → Law M) : Half (Spatial M) where
  μ := uniform
  k σ := transition (walkLaw μ σ)
  off := uniform_transition
  normalized _ := transition_normalized _

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.SymmetricSpace =====
section

/-! # The frequency space of symmetric bilinear forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def symmetricSpace (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    AddSubgroup (LinearMap.BilinForm K V) where
  carrier := {B | B.IsSymm}
  zero_mem' := LinearMap.BilinForm.isSymm_zero
  add_mem' := by
    intro a b h g
    change a.IsSymm at h
    change b.IsSymm at g
    exact LinearMap.BilinForm.IsSymm.add h g
  neg_mem' := by
    intro B h
    change B.IsSymm at h
    refine ⟨fun x y => ?_⟩
    change - (B x y) = - (B y x)
    exact congrArg Neg.neg (show B x y = B y x from h.eq x y)

abbrev Sym (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  ↥(symmetricSpace K V)

theorem symmetric (B : Sym K V) : B.val.IsSymm := B.property

instance instSymFintype [Fintype V] [Fintype K] : Fintype (Sym K V) :=
  Fintype.ofInjective (fun B : Sym K V => fun x y => B.val x y) (by
    intro A B he
    exact Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y =>
      congrFun (congrFun he x) y))

def rk (B : Sym K V) := finrank K (LinearMap.range B.val)

@[simp] theorem rk_neg (B : Sym K V) : rk (-B) = rk B := by
  change finrank K (LinearMap.range (-B.val)) = _
  rw [LinearMap.range_neg]
  rfl

theorem rk_nullity [FiniteDimensional K V] (B : Sym K V) :
    rk B + finrank K (LinearMap.ker B.val) = finrank K V :=
  B.val.finrank_range_add_finrank_ker

@[simp] theorem rk_zero_iff [FiniteDimensional K V] (B : Sym K V) :
    rk B = 0 ↔ B = 0 := by
  rw [rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable {ι : Type} [Fintype ι] {b : Basis ι K V} {B : Sym K V}

theorem diagonal_coord (hb : B.val.IsOrthoᵢ b) (x : V) (i : ι) :
    B.val x (b i) = b.equivFun x i * B.val (b i) (b i) := by
  conv => lhs; rw [← b.sum_equivFun x]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single i]
  · rw [LinearMap.map_smul₂, smul_eq_mul]
  · intro j _ hj
    rw [LinearMap.map_smul₂, show B.val (b j) (b i) = 0 from hb hj, smul_zero]
  · simp

theorem diagonal_form (hb : B.val.IsOrthoᵢ b) (x : V) :
    B.val x x = ∑ i, B.val (b i) (b i) * (b.equivFun x i)^2 := by
  calc
    _ = B.val x (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, diagonal_coord hb, smul_eq_mul]
      ring

theorem diagonal_ker (hb : B.val.IsOrthoᵢ b) (x : V) :
    x ∈ LinearMap.ker B.val ↔ ∀ i, b.equivFun x i * B.val (b i) (b i) = 0 := by
  simp_rw [← diagonal_coord hb, LinearMap.mem_ker]
  exact ⟨fun h i => by rw [h]; rfl, fun h => b.ext h⟩

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.SymmetricCoordinates =====
section

/-! # Independent coefficients of a symmetric form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def tri (n : ℕ) := (n+1).choose 2

theorem twice_tri (n : ℕ) : 2 * tri n = n * (n+1) := by
  rw [tri,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (n+1)]
  have he := Nat.even_mul_succ_self n
  exact Nat.mul_div_cancel' he.two_dvd

theorem sym_ext {A B : Sym K V} (h : ∀ x y, A.val x y = B.val x y) : A = B :=
  Subtype.ext (LinearMap.ext fun x => LinearMap.ext (h x))

variable {ι : Type} [Fintype ι] (b : Basis ι K V)

def formCoordinates (A : Sym K V) : Sym2 ι → K :=
  Sym2.lift ⟨fun i j => A.val (b i) (b j), fun i j => (symmetric A).eq (b i) (b j)⟩

omit [Fintype ι] in
theorem coordinates_value (A : Sym K V) (i j : ι) :
    formCoordinates b A s(i,j) = A.val (b i) (b j) := rfl

def unpack (f : Sym2 ι → K) : LinearMap.BilinForm K V :=
  Matrix.toBilin b (Matrix.of fun i j => f s(i,j))

theorem unpack_apply (f : Sym2 ι → K) (i j : ι) :
    unpack b f (b i) (b j) = f s(i,j) := by
  rw [unpack,← LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_toBilin]
  rfl

theorem unpack_symm (f : Sym2 ι → K) : (unpack b f).IsSymm := by
  have he : unpack b f = (unpack b f).flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change unpack b f (b i) (b j) = unpack b f (b j) (b i)
    rw [unpack_apply,unpack_apply,Sym2.eq_swap]
  exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩

def asSym (B : LinearMap.BilinForm K V) (h : B.IsSymm) : Sym K V :=
  ⟨B,⟨fun x y => h.eq x y⟩⟩

def symEquiv : Sym K V ≃ (Sym2 ι → K) where
  toFun := formCoordinates b
  invFun f := asSym (unpack b f) (unpack_symm b f)
  left_inv A := by
    refine Subtype.ext (b.ext fun i => b.ext fun j => ?_)
    exact unpack_apply b (formCoordinates b A) i j
  right_inv f := by
    funext e
    induction e using Sym2.ind with
    | _ i j => exact unpack_apply b f i j

theorem card_sym [Finite V] [Fintype K] :
    Nat.card (Sym K V) = (Fintype.card K)^tri (finrank K V) := by
  rw [Nat.card_congr (symEquiv (Module.finBasis K V)),Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Sym2.card,Fintype.card_fin,tri]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Pullback =====
section

/-! # Symmetric forms on quotients and subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type} [AddCommGroup W] [Module K W]

def pull (f : V →ₗ[K] W) : Sym K W →+ Sym K V where
  toFun B := asSym (B.val.compl₁₂ f f) ⟨fun x y => (symmetric B).eq (f x) (f y)⟩
  map_zero' := by apply sym_ext; intros; rfl
  map_add' := by intros; apply sym_ext; intros; rfl

@[simp] theorem pull_eval (f : V →ₗ[K] W) (B : Sym K W) (x y : V) :
    (pull f B).val x y = B.val (f x) (f y) := rfl

theorem swap (B : Sym K V) (x y : V) : B.val x y = B.val y x :=
  (symmetric B).eq x y

theorem pull_cancel {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    (B : Sym K W) : pull g (pull f B) = B := by
  have he (x : W) : f (g x) = x := DFunLike.congr_fun h x
  apply sym_ext
  intro x y
  simp only [pull_eval,he]

theorem pull_onto {f : V →ₗ[K] W} (hf : Function.Injective f) :
    Function.Surjective (pull f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact fun B => ⟨pull g B,pull_cancel hg B⟩

theorem pull_ker (f : V →ₗ[K] W) (B : Sym K W) :
    LinearMap.ker f ≤ LinearMap.ker (pull f B).val := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  simp [hx]

theorem pull_recover {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    {B : Sym K V} (hb : LinearMap.ker f ≤ LinearMap.ker B.val) :
    pull f (pull g B) = B := by
  have he (x : V) : B.val (g (f x)) = B.val x := by
    have hh : g (f x) - x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun h (f x)
    have hz := hb hh
    rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  apply sym_ext
  intro x y
  rw [pull_eval,pull_eval,he,swap B x,he,swap]

def supportedEquiv (A : Submodule K V) :
    Sym K (V ⧸ A) ≃ {B : Sym K V // A ≤ LinearMap.ker B.val} := by
  let h := A.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.mkQ_surjective)
  let g := h.choose
  have hg : A.mkQ.comp g = LinearMap.id := h.choose_spec
  exact {
    toFun := fun B => ⟨pull A.mkQ B,by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B⟩
    invFun := fun B => pull g B.val
    left_inv := pull_cancel hg
    right_inv := fun B => Subtype.ext (pull_recover hg (by rw [Submodule.ker_mkQ]; exact B.property)) }

theorem supported_count [Finite V] [Fintype K] (A : Submodule K V) :
    Nat.card {B : Sym K V // A ≤ LinearMap.ker B.val} =
      (Fintype.card K) ^ tri (finrank K V - finrank K A) := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← Nat.card_congr (supportedEquiv A),card_sym,he]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Frames =====
section

/-! # Packing ordered independent frames in a subspace interval -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Finite V] [Fintype K]

omit [Fintype K] in
theorem quotient_dim {A S : Submodule K V} (h : A ≤ S) :
    finrank K (S.map A.mkQ) + finrank K A = finrank K S := by
  have he := (A.mkQ.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at he
  exact he

abbrev Frame (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {s : Fin k → V // LinearIndependent K s}

omit [Fintype K] in
theorem frame_span {k : ℕ} {S : Submodule K V} (hs : finrank K S = k)
    (f : Frame K S k) :
    Submodule.span K (Set.range (S.subtype ∘ f.val)) = S := by
  rw [Set.range_comp,← Submodule.map_span,
    f.property.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin k).trans hs.symm),
    Submodule.map_subtype_top]

def frameNumber (q k : ℕ) := ∏ i : Fin k, (q^k - q^i.val)

theorem frame_pack {ι : Type} [Finite ι] {S : ι → Submodule K V} {B : Submodule K V}
    (hs : Function.Injective S) (h : ∀ i, S i ≤ B) {k : ℕ} (hk : ∀ i, finrank K (S i) = k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^(finrank K B*k) := by
  letI := Fintype.ofFinite ι
  let T := Σ i, Frame K (S i) k
  let send (x : T) : Fin k → B := fun j => Submodule.inclusion (h x.1) (x.2.val j)
  have recS (x : T) : Submodule.span K (Set.range (B.subtype ∘ send x)) = S x.1 :=
    frame_span (hk x.1) x.2
  have hinj : Function.Injective send := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    have hS : S i = S j := (recS ⟨i,f⟩).symm.trans
      ((congrArg (fun s => Submodule.span K (Set.range (B.subtype ∘ s))) he).trans
        (recS ⟨j,g⟩))
    obtain rfl := hs hS
    have e : f = g := Subtype.ext (funext fun l =>
      Submodule.inclusion_injective (h i) (congrFun he l))
    rw [e]
  have hf (i : ι) : Nat.card (Frame K (S i) k) = frameNumber (Fintype.card K) k := by
    rw [Frame,card_linearIndependent (hk i).ge, hk i,frameNumber]
  have hcard : Nat.card T = Nat.card ι * frameNumber (Fintype.card K) k := by
    rw [show T = (Σ i, Frame K (S i) k) from rfl,Nat.card_sigma]
    simp only [hf,sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
  have hu := Nat.card_le_card_of_injective send hinj
  rw [hcard,Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := B),
    Nat.card_fin,Nat.card_eq_fintype_card (α := K),← pow_mul] at hu
  exact hu

theorem interval_pack {ι : Type} [Finite ι] {S : ι → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) (hab : A ≤ B) {k : ℕ}
    (hk : ∀ i, finrank K (S i) = finrank K A + k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^((finrank K B - finrank K A)*k) := by
  let U (i : ι) := (S i).map A.mkQ
  have hi : Function.Injective U := by
    intro i j he
    have he' := congrArg (Submodule.comap A.mkQ) he
    simp only [U,Submodule.comap_map_mkQ,sup_eq_right.mpr (ha i),
      sup_eq_right.mpr (ha j)] at he'
    exact hs he'
  have hu (i : ι) : finrank K (U i) = k := by
    unfold U
    have hl := quotient_dim (ha i)
    rw [hk i] at hl
    omega
  have hd : finrank K B - finrank K A = finrank K (B.map A.mkQ) := by
    have := quotient_dim hab
    omega
  rw [hd]
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  exact frame_pack hi (fun i => Submodule.map_mono (hb i)) hu

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Grassmann =====
section

/-! # Grassmann interval bound with leading constant one -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]


def margin (q : ℕ) : ℝ := 1 - (q : ℝ)⁻¹

theorem margin_pos {q : ℕ} (hq : 1 < q) : 0 < margin q := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))

theorem margin_le (q : ℕ) : margin q ≤ 1 :=
  sub_le_self _ (by positivity)

theorem frame_lower {q k n : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    (q : ℝ)^(n*k) * margin q ^ k ≤ (↑(∏ i : Fin k, (q^n - q^i.val) : ℕ) : ℝ) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hi (i : Fin k) : q ^ (i.val + 1) ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk)
  have hj (i : Fin k) : q ^ i.val ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk).le
  rw [Nat.cast_prod, pow_mul,← mul_pow]
  have h : ((q:ℝ)^n * margin q)^k = ∏ _i : Fin k, ((q:ℝ)^n * margin q) := by simp
  rw [h]
  refine prod_le_prod (fun _ _ => mul_nonneg (by positivity) (margin_pos hq).le) ?_
  intro i _
  rw [Nat.cast_sub (hj i),Nat.cast_pow,Nat.cast_pow,margin,mul_sub,mul_one]
  apply sub_le_sub_left
  rw [← div_eq_mul_inv,le_div_iff₀ hq0,← pow_succ]
  exact_mod_cast hi i

theorem frame_count_lower [Finite V] [Fintype K] {k : ℕ} (hk : k ≤ finrank K V) :
    (Fintype.card K : ℝ) ^ (finrank K V*k) * margin (Fintype.card K)^k ≤
      (Nat.card (Frame K V k) : ℝ) := by
  unfold Frame
  rw [card_linearIndependent hk]
  exact frame_lower Fintype.one_lt_card hk

theorem interval_count [Finite V] [Fintype K] {ι : Type} [Finite ι]
    {S : ι → Submodule K V} {A B : Submodule K V} (hs : Function.Injective S)
    (ha : ∀ i, A ≤ S i) (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    (Nat.card ι : ℝ) * margin (Fintype.card K)^(s - finrank K A) ≤
      (Fintype.card K : ℝ)^((s-finrank K A)*(finrank K B-s)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr h =>
    obtain ⟨j⟩ := h
    have h1 : finrank K A ≤ s := (Submodule.finrank_mono (ha j)).trans_eq (hk j)
    have h2 : s ≤ finrank K B := (hk j).symm.trans_le (Submodule.finrank_mono (hb j))
    let k := s - finrank K A
    have hu := interval_pack hs ha hb ((ha j).trans (hb j)) (k := k)
      (fun i => (hk i).trans (Nat.add_sub_of_le h1).symm)
    have he : (finrank K B - finrank K A)*k = k*(finrank K B-s) + k*k := by
      rw [show finrank K B - finrank K A = (finrank K B-s)+k by unfold k; omega,
        add_mul, mul_comm (finrank K B-s)]
    rw [he,pow_add] at hu
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card K : ℝ)^(k*k))
    calc
      _ = (Nat.card ι : ℝ) * ((Fintype.card K : ℝ)^(k*k) * margin (Fintype.card K)^k) := by
        rw [mul_assoc, mul_comm (margin _ ^ _)]
      _ ≤ (Nat.card ι : ℝ) * (frameNumber (Fintype.card K) k : ℝ) :=
        mul_le_mul_of_nonneg_left (frame_lower Fintype.one_lt_card le_rfl) (by positivity)
      _ ≤ _ := by exact_mod_cast hu

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Planes =====
section

/-! # Sharp counts for subspaces, including the zero and full spaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_le {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, (Nat.card {x // f x = b} : ℝ) ≤ R) :
    (Nat.card α : ℝ) ≤ Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  first | (simpa only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card (α := β)] using sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)) | (exact sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)) | (have h__ := (sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)); simp only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card (α := β)] at h__ ⊢; exact h__) | (have h__ := (sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)); simp only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card (α := β)] at h__; exact h__)

theorem fibre_card_eq {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℕ}
    (h : ∀ b, Nat.card {x // f x = b} = R) :
    Nat.card α = Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [h,sum_const,card_univ,Nat.card_eq_fintype_card (α := β), smul_eq_mul]

abbrev Planes (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : ℕ) :=
  {A : Submodule K V // finrank K A = s}

variable [Finite V] [Fintype K]

instance instFinitePlanes (s : ℕ) : Finite (Planes K V s) :=
  Finite.of_injective (fun A : Planes K V s => (A.val : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

theorem planes_upper (s : ℕ) :
    (Nat.card (Planes K V s) : ℝ) * margin (Fintype.card K)^s ≤
      (Fintype.card K : ℝ)^(s*(finrank K V-s)) := by
  have h := interval_count (K := K) (V := V) (A := ⊥) (B := ⊤) (s := s)
    (S := fun S : Planes K V s => S.val) Subtype.val_injective
    (fun _ => bot_le) (fun _ => le_top) (fun S => S.property)
  first | (simpa using h) | (exact h) | (have h__ := (h); simp  at h__ ⊢; exact h__) | (have h__ := (h); simp  at h__; exact h__)

omit [Fintype K] [Finite V] in
def framePlane {s : ℕ} (f : Frame K V s) : Planes K V s :=
  ⟨Submodule.span K (Set.range f.val), by rw [finrank_span_eq_card f.property,Fintype.card_fin]⟩

omit [Fintype K] [Finite V] in
theorem frame_mem {s : ℕ} (S : Planes K V s) (f : Frame K V s)
    (he : framePlane f = S) (i : Fin s) : f.val i ∈ S.val := by
  rw [← he]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem planes_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^(s*(finrank K V-s)) * margin (Fintype.card K)^s ≤
      Nat.card (Planes K V s) := by
  have hc (S : Planes K V s) : (Nat.card {f : Frame K V s // framePlane f = S} : ℝ) ≤
      (Fintype.card K : ℝ)^(s*s) := by
    let g (f : {f : Frame K V s // framePlane f = S}) (i : Fin s) : S.val :=
      ⟨f.val.val i,frame_mem S f.val f.property i⟩
    have h : Function.Injective g := by
      intro f f' he
      exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))
    have hu := Nat.card_le_card_of_injective g h
    rw [Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := S.val),Nat.card_fin,
      Nat.card_eq_fintype_card (α := K),S.property,← pow_mul] at hu
    exact_mod_cast hu
  have h := (frame_count_lower hs).trans (fibre_card_le framePlane hc)
  rw [show finrank K V * s = s*(finrank K V-s) + s*s by
    rw [← mul_add,Nat.sub_add_cancel hs,mul_comm],pow_add,mul_right_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FormFibres =====
section

/-! # Uniform fibres of restriction of symmetric forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def shiftFibre (f : X →+ Y) (hf : Function.Surjective f) (y z : Y) :
    {x // f x = y} ≃ {x // f x = z} :=
  let a := (hf (z-y)).choose
  have ha : f a = z-y := (hf (z-y)).choose_spec
  { toFun x := ⟨x.val + a, by rw [map_add,x.property,ha]; abel⟩
    invFun x := ⟨x.val - a, by rw [map_sub,x.property,ha]; abel⟩
    left_inv x := Subtype.ext (add_sub_cancel_right _ _)
    right_inv x := Subtype.ext (sub_add_cancel _ _) }

theorem onto_card [Finite X] [Finite Y] (f : X →+ Y) (hf : Function.Surjective f) (y : Y) :
    Nat.card Y * Nat.card {x // f x = y} = Nat.card X :=
  (fibre_card_eq f (fun z => Nat.card_congr (shiftFibre f hf z y))).symm

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype K] [Fintype V] [Fintype W]

theorem restriction_count {f : W →ₗ[K] V} (hf : Function.Injective f)
    (C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B = C} = (Fintype.card K)^tri (finrank K V) := by
  rw [← card_sym,← card_sym,onto_card _ (pull_onto hf)]

theorem affine_count {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B - A = C} = (Fintype.card K)^tri (finrank K V) := by
  simp only [sub_eq_iff_eq_add]
  exact restriction_count hf _

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RadicalBound =====
section

/-! # The radical cost, with the leading constant retained -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem small_plane {s : ℕ} (A : Submodule K V) (hs : s ≤ finrank K A) :
    ∃ S : Planes K V s, S.val ≤ A := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hs
  have hg := hf.map' A.subtype (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  refine ⟨framePlane ⟨_,hg⟩,Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)⟩
  intro i
  exact (f i).property

def nullity (B : Sym K V) := finrank K (LinearMap.ker B.val)

theorem tri_split {s n : ℕ} (hs : s ≤ n) :
    s*(n-s) + tri (n-s) + tri s = tri n := by
  have he := twice_tri n
  have hf := twice_tri (n-s)
  have hg := twice_tri s
  have hu : n*(n+1) = (n-s)*(n-s+1) + s*(s+1) + 2*(s*(n-s)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hs]
    ring
  omega

variable [Fintype K] [Fintype V]

theorem nullity_plane_bound (s : ℕ) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) ≤
      Nat.card (Planes K V s) * (Fintype.card K : ℝ) ^ tri (finrank K V-s) := by
  let S (B : {B : Sym K V // s ≤ nullity B}) :=
    (small_plane (LinearMap.ker B.val.val) B.property).choose
  apply fibre_card_le S
  intro T
  let F (B : {B // S B = T}) : {B : Sym K V // T.val ≤ LinearMap.ker B.val} :=
    ⟨B.val.val, by
      refine le_trans (le_of_eq (congrArg Subtype.val B.property.symm)) ?_
      exact (small_plane (LinearMap.ker B.val.val.val) B.val.property).choose_spec⟩
  have hF : Function.Injective F := by
    intro a b he
    have hu := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hu)
  have h := Nat.card_le_card_of_injective F hF
  rw [supported_count T.val,T.property] at h
  exact_mod_cast h

theorem nullity_bound {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  have hm := pow_nonneg (margin_pos (Fintype.one_lt_card (α := K))).le s
  have h := mul_le_mul_of_nonneg_right (nullity_plane_bound (K := K) (V := V) s) hm
  rw [mul_right_comm (Nat.card (Planes K V s) : ℝ)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (planes_upper s) (by positivity))
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (Fintype.card K : ℝ)^tri s)).trans ?_
  rw [← pow_add,← pow_add,tri_split hs]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RadicalCount =====
section

/-! # Nonsingular forms and a prescribed radical -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def nonsingMargin (q : ℕ) : ℝ := 1 - ((q:ℝ)-1)⁻¹

theorem nonsingMargin_nonneg {q : ℕ} (h : 1 < q) : 0 ≤ nonsingMargin q := by
  have ht : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q from h)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))

variable [Fintype K] [Fintype V]

omit [Fintype K] in
theorem nullity_eq_zero (B : Sym K V) : nullity B = 0 ↔ LinearMap.ker B.val = ⊥ :=
  Submodule.finrank_eq_zero

theorem singular_bound :
    (Nat.card {B : Sym K V // 1 ≤ nullity B} : ℝ) * ((Fintype.card K : ℝ)-1) ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  by_cases h : 1 ≤ finrank K V
  · have he := nullity_bound h
    have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
    rw [show tri 1 = 1 by decide, pow_one,pow_one,mul_assoc,margin,sub_mul,one_mul,
      inv_mul_cancel₀ hq] at he
    exact he
  · haveI : IsEmpty {B : Sym K V // 1 ≤ nullity B} := by
      constructor
      intro B
      exact h (B.property.trans (LinearMap.ker B.val.val).finrank_le)
    simp

theorem nonsing_lower :
    (Fintype.card K : ℝ)^tri (finrank K V) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // ¬ 1 ≤ nullity B} := by
  let bad (B : Sym K V) := 1 ≤ nullity B
  have hcard : Nat.card {B : Sym K V // ¬bad B} + Nat.card {B : Sym K V // bad B} =
      Nat.card (Sym K V) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have he := congrArg (Nat.cast (R := ℝ)) hcard
  rw [Nat.cast_add,card_sym,Nat.cast_pow] at he
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hb := (le_div_iff₀ (sub_pos.mpr hq)).mpr (singular_bound (K := K) (V := V))
  rw [nonsingMargin,mul_sub,mul_one,← div_eq_mul_inv]
  unfold bad at he
  linarith

omit [Fintype V] [Fintype K] in
theorem quotient_radical (A : Submodule K V) (B : Sym K (V ⧸ A))
    (h : LinearMap.ker B.val = ⊥) :
    LinearMap.ker (pull A.mkQ B).val = A := by
  refine le_antisymm ?_ (by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B)
  intro x hx
  have he : A.mkQ x ∈ LinearMap.ker B.val := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := A.mkQ_surjective y
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) z
  rw [h,Submodule.mem_bot] at he
  exact (Submodule.Quotient.mk_eq_zero A).mp he

theorem fixed_radical_lower (A : Submodule K V) :
    (Fintype.card K : ℝ)^tri (finrank K V-finrank K A) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // LinearMap.ker B.val = A} := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  letI : Fintype (V ⧸ A) := Fintype.ofFinite _
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← he]
  refine nonsing_lower.trans ?_
  let f (B : {B : Sym K (V ⧸ A) // ¬ 1 ≤ nullity B}) :
      {B : Sym K V // LinearMap.ker B.val = A} :=
    ⟨pull A.mkQ B.val,quotient_radical A B.val ((nullity_eq_zero B.val).mp
      (Nat.eq_zero_of_not_pos B.property))⟩
  apply Nat.cast_le.mpr
  refine Nat.card_le_card_of_injective f ?_
  intro B C h
  have hu := congrArg Subtype.val h
  exact Subtype.ext ((supportedEquiv A).injective (Subtype.ext hu))

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RadicalDistribution =====
section

/-! # Dimension of the radical of a uniform symmetric form, Lemma 5.1(i) -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_ge {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, R ≤ (Nat.card {x // f x = b} : ℝ)) :
    Nat.card β * R ≤ (Nat.card α : ℝ) := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  first | (simpa only [nsmul_eq_mul,sum_const,card_univ,Nat.card_eq_fintype_card (α := β)] using (sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ)) (fun b _ => h b))) | (exact (sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ)) (fun b _ => h b))) | (have h__ := ((sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ)) (fun b _ => h b))); simp only [nsmul_eq_mul,sum_const,card_univ,Nat.card_eq_fintype_card (α := β)] at h__ ⊢; exact h__) | (have h__ := ((sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ)) (fun b _ => h b))); simp only [nsmul_eq_mul,sum_const,card_univ,Nat.card_eq_fintype_card (α := β)] at h__; exact h__)

variable [Fintype K] [Fintype V]

theorem nullity_exact_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^tri (finrank K V) * margin (Fintype.card K)^s *
      nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // nullity B = s} * (Fintype.card K : ℝ)^tri s := by
  let rad (B : {B : Sym K V // nullity B = s}) : Planes K V s :=
    ⟨LinearMap.ker B.val.val,B.property⟩
  have hf (A : Planes K V s) : (Fintype.card K : ℝ)^tri (finrank K V-s) *
      nonsingMargin (Fintype.card K) ≤ Nat.card {B // rad B = A} := by
    have hl := fixed_radical_lower A.val
    rw [A.property] at hl
    refine hl.trans (Nat.cast_le.mpr ?_)
    let f (B : {B : Sym K V // LinearMap.ker B.val = A.val}) : {B // rad B = A} :=
      ⟨⟨B.val,by rw [nullity,B.property,A.property]⟩,Subtype.ext B.property⟩
    refine Nat.card_le_card_of_injective f ?_
    intro a b h
    have he := congrArg (fun B : {B // rad B = A} => B.val.val) h
    exact Subtype.ext he
  have hu := fibre_card_ge rad hf
  have hw := (mul_le_mul_of_nonneg_right (planes_lower hs) (mul_nonneg
    (by positivity : (0:ℝ) ≤ (Fintype.card K : ℝ)^tri (finrank K V-s))
    (nonsingMargin_nonneg Fintype.one_lt_card))).trans hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [← tri_split hs,pow_add,pow_add]
  ring

theorem nullity_exact_upper {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // nullity B = s} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  refine le_trans ?_ (nullity_bound hs)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (margin_pos Fintype.one_lt_card).le _)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun B => ⟨B.val,B.property.ge⟩) (fun _ _ h => by have he := congrArg Subtype.val h; exact Subtype.ext he))

theorem rank_count {k : ℕ} (hk : k ≤ finrank K V) :
    (Nat.card {B : Sym K V // rk B = k} : ℝ) * margin (Fintype.card K)^(finrank K V-k) ≤
      (Fintype.card K : ℝ)^(finrank K V*k) := by
  let s := finrank K V - k
  have he : (fun B : Sym K V => rk B = k) = (fun B => nullity B = s) := by
    funext B
    have h := rk_nullity B
    unfold nullity s
    exact propext (by omega)
  have hs : s ≤ finrank K V := Nat.sub_le _ _
  have h := nullity_exact_upper hs
  rw [← tri_split hs,pow_add] at h
  change (Nat.card (Subtype (fun B : Sym K V => rk B = k)) : ℝ) * _ ≤ _
  rw [he]
  refine (le_of_mul_le_mul_right h (by positivity)).trans ?_
  apply pow_le_pow_right₀ (by exact_mod_cast Fintype.one_lt_card.le)
  have h1 : finrank K V-s = k := by unfold s; omega
  have h2 : finrank K V = s+k := by omega
  have h3 := twice_tri k
  rw [h1,h2,add_mul]
  have h4 : k ≤ k*k := Nat.le_mul_self _
  rw [mul_add,mul_one] at h3
  omega

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.InverseForm =====
section

/-! # A symmetric form encoded by its radical and its inverse form

The ambient matrix chart suffices. For fixed radical R the inverse is an
ordinary symmetric form on the annihilator of R. Keeping the space fixed
makes it possible to count joint restrictions without transport of bases.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev AtRad (R : Submodule K V) := {B : Sym K V // LinearMap.ker B.val = R}

theorem range_eq_annihilator [FiniteDimensional K V] (B : Sym K V) :
    LinearMap.range B.val = (LinearMap.ker B.val).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    rw [swap,LinearMap.mem_ker.mp hy]
    rfl
  · have h1 := rk_nullity B
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B.val)
    unfold rk at h1
    exact Nat.add_right_cancel ((h1.trans h2.symm).trans (Nat.add_comm _ _))

namespace AtRad

variable {R : Submodule K V} [FiniteDimensional K V]

theorem full_range (B : AtRad R) :
    LinearMap.range B.val.val = R.dualAnnihilator := by
  rw [range_eq_annihilator,B.property]

def onto (B : AtRad R) : V →ₗ[K] R.dualAnnihilator :=
  B.val.val.codRestrict _ fun x => by
    rw [← full_range B]
    exact ⟨x,rfl⟩

theorem onto_surjective (B : AtRad R) : Function.Surjective (onto B) := by
  intro f
  have hf : f.val ∈ LinearMap.range B.val.val := (full_range B).symm.le f.property
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,Subtype.ext hx⟩

omit [FiniteDimensional K V] in
theorem exists_section {W : Type} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) : ∃ g : W →ₗ[K] V, f.comp g = LinearMap.id :=
  f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)

def sectionMap (B : AtRad R) : R.dualAnnihilator →ₗ[K] V :=
  (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose

theorem section_spec (B : AtRad R) (f : R.dualAnnihilator) :
    B.val.val (sectionMap B f) = f.val := by
  have he : (onto B).comp (sectionMap B) = LinearMap.id :=
    (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose_spec
  have h : onto B (sectionMap B f) = f := DFunLike.congr_fun he f
  exact congrArg Subtype.val h

def inverseForm (B : AtRad R) : Sym K R.dualAnnihilator := pull (sectionMap B) B.val

theorem inverse_apply (B : AtRad R) (f g : R.dualAnnihilator) :
    (inverseForm B).val f g = f.val (sectionMap B g) := by
  rw [inverseForm,pull_eval,section_spec]

theorem inverse_image (B : AtRad R) (x : V) (f : R.dualAnnihilator) :
    (inverseForm B).val (onto B x) f = f.val x := by
  rw [inverse_apply]
  change B.val.val x (sectionMap B f) = _
  rw [swap,section_spec]

theorem image_of_inverse {B : AtRad R} {x : V} {g : R.dualAnnihilator}
    (h : ∀ f : R.dualAnnihilator, (inverseForm B).val g f = f.val x) :
    g = onto B x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have he := h (onto B y)
  rw [swap,inverse_image] at he
  exact he.trans (swap B.val y x)

theorem inverse_injective : Function.Injective (inverseForm (R := R)) := by
  intro B C he
  apply Subtype.ext
  apply sym_ext
  intro x y
  have h : onto B x = onto C x := by
    apply image_of_inverse
    intro f
    rw [← he,inverse_image]
  exact DFunLike.congr_fun (congrArg Subtype.val h) y

end AtRad
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Agreement =====
section

/-! # How a small rank of a difference restricts the two inverse forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [FiniteDimensional K V]

abbrev Common (R S : Submodule K V) := (R ⊔ S).dualAnnihilator

def fstIn (R S : Submodule K V) : Common R S →ₗ[K] R.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_left)

def sndIn (R S : Submodule K V) : Common R S →ₗ[K] S.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_right)

def sharedDiff (B : AtRad R) (C : AtRad S) : Sym K (Common R S) :=
  pull (fstIn R S) B.inverseForm - pull (sndIn R S) C.inverseForm

abbrev agreement (B : AtRad R) (C : AtRad S) := LinearMap.ker (B.val - C.val).val

omit [FiniteDimensional K V] in
theorem agree_iff (B : AtRad R) (C : AtRad S) (x : V) :
    x ∈ agreement B C ↔ B.val.val x = C.val.val x := by
  change B.val.val x - C.val.val x = 0 ↔ _
  exact sub_eq_zero

omit [FiniteDimensional K V] in
theorem shared_radical (B : AtRad R) (C : AtRad S) : R ⊓ S ≤ agreement B C := by
  intro x hx
  rw [agree_iff]
  have hb : x ∈ LinearMap.ker B.val.val := B.property.symm.le hx.1
  have hc : x ∈ LinearMap.ker C.val.val := C.property.symm.le hx.2
  exact (LinearMap.mem_ker.mp hb).trans (LinearMap.mem_ker.mp hc).symm

def sharedImage (B : AtRad R) (C : AtRad S) : agreement B C →ₗ[K] Common R S :=
  LinearMap.codRestrict _ (LinearMap.comp B.val.val (agreement B C).subtype) fun x => by
    rw [Common,Submodule.dualAnnihilator_sup_eq]
    change B.val.val x.val ∈ R.dualAnnihilator ⊓ S.dualAnnihilator
    refine ⟨(B.onto x).property,?_⟩
    rw [(agree_iff B C _).mp x.property]
    exact (C.onto x).property

theorem sharedImage_ker (B : AtRad R) (C : AtRad S) :
    LinearMap.ker (B.sharedImage C) = (R ⊓ S).comap (agreement B C).subtype := by
  rw [sharedImage,LinearMap.ker_codRestrict,LinearMap.ker_comp]
  ext x
  rw [Submodule.mem_comap,Submodule.mem_comap,Submodule.mem_inf]
  have hb (v : V) : v ∈ R ↔ B.val.val v = 0 := by rw [← LinearMap.mem_ker,B.property]
  have hc (v : V) : v ∈ S ↔ C.val.val v = 0 := by rw [← LinearMap.mem_ker,C.property]
  rw [hb,hc]
  change B.val.val x.val = 0 ↔ B.val.val x.val = 0 ∧ C.val.val x.val = 0
  rw [(agree_iff B C _).mp x.property,and_self]

theorem sharedImage_range (B : AtRad R) (C : AtRad S) :
    LinearMap.range (B.sharedImage C) ≤ LinearMap.ker (B.sharedDiff C).val := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro f
  let z := B.sharedImage C x
  have hb : fstIn R S z = B.onto x := Subtype.ext rfl
  have hc : sndIn R S z = C.onto x := Subtype.ext ((agree_iff B C _).mp x.property)
  change B.inverseForm.val (fstIn R S z) (fstIn R S f) -
    C.inverseForm.val (sndIn R S z) (sndIn R S f) = 0
  rw [hb,hc,inverse_image,inverse_image,sub_eq_zero]
  rfl

theorem difference_dim (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) = finrank K (LinearMap.range (B.sharedImage C)) + finrank K ↥(R ⊓ S) := by
  have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(B.agreement C)) (V₂ := ↥(Common R S)) (B.sharedImage C)
  rw [sharedImage_ker,(Submodule.comapSubtypeEquivOfLe (B.shared_radical C)).finrank_eq] at he
  exact he.symm

theorem difference_cost (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) - finrank K ↥(R ⊓ S) ≤ nullity (B.sharedDiff C) := by
  rw [difference_dim,Nat.add_sub_cancel]
  exact Submodule.finrank_mono (B.sharedImage_range C)

end AtRad
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DimensionLimits =====
section

/-! # Leading coefficients in the subspace and radical counts -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Filter Topology
variable {ι : Type} {l : Filter ι} {q : ι → ℕ}

theorem margin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => margin (q i)) l (𝓝 1) := by
  first | (simpa only [Function.comp_def, sub_zero,margin] using (tendsto_inv_atTop_zero.comp h).const_sub 1) | (exact (tendsto_inv_atTop_zero.comp h).const_sub 1) | (have h__ := ((tendsto_inv_atTop_zero.comp h).const_sub 1); simp only [Function.comp_def, sub_zero,margin] at h__ ⊢; exact h__) | (have h__ := ((tendsto_inv_atTop_zero.comp h).const_sub 1); simp only [Function.comp_def, sub_zero,margin] at h__; exact h__)

theorem nonsingMargin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => nonsingMargin (q i)) l (𝓝 1) := by
  have h' : Tendsto (fun i => (q i : ℝ)-1) l atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [h.eventually (eventually_ge_atTop (r+1))] with i hi
    linarith
  first | (simpa only [Function.comp_def, sub_zero,nonsingMargin] using (tendsto_inv_atTop_zero.comp h').const_sub 1) | (exact (tendsto_inv_atTop_zero.comp h').const_sub 1) | (have h__ := ((tendsto_inv_atTop_zero.comp h').const_sub 1); simp only [Function.comp_def, sub_zero,nonsingMargin] at h__ ⊢; exact h__) | (have h__ := ((tendsto_inv_atTop_zero.comp h').const_sub 1); simp only [Function.comp_def, sub_zero,nonsingMargin] at h__; exact h__)

theorem asymptotic_one {a b m : ι → ℝ} (hb : ∀ i, 0 < b i) (hm : ∀ i, 0 < m i)
    (ht : Tendsto m l (𝓝 1)) {c : ι → ℝ} (hc : Tendsto c l (𝓝 1))
    (lo : ∀ i, b i * c i ≤ a i) (hi : ∀ i, a i * m i ≤ b i) :
    Tendsto (fun i => a i / b i) l (𝓝 1) := by
  have ht' : Tendsto (fun i => (m i)⁻¹) l (𝓝 1) := by
    first | (simpa only [inv_one] using ht.inv₀ one_ne_zero) | (exact ht.inv₀ one_ne_zero) | (have h__ := (ht.inv₀ one_ne_zero); simp only [inv_one] at h__ ⊢; exact h__) | (have h__ := (ht.inv₀ one_ne_zero); simp only [inv_one] at h__; exact h__)
  refine hc.squeeze ht' (fun i => (le_div_iff₀ (hb i)).mpr ?_) (fun i => ?_)
  · rw [mul_comm]
    exact lo i
  · rw [← one_div,div_le_div_iff₀ (hb i) (hm i),one_mul]
    exact hi i

variable (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]

theorem planes_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card (Planes (F i) (W i) s) : ℝ) /
      (Fintype.card (F i) : ℝ)^(s*(finrank (F i) (W i)-s))) l (𝓝 1) := by
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    first | (simpa only [one_pow] using (margin_limit h).pow s) | (exact (margin_limit h).pow s) | (have h__ := ((margin_limit h).pow s); simp only [one_pow] at h__ ⊢; exact h__) | (have h__ := ((margin_limit h).pow s); simp only [one_pow] at h__; exact h__)
  exact asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hm
    (fun i => planes_lower (hs i)) (fun i => planes_upper s)

theorem radical_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card {B : Sym (F i) (W i) // nullity B = s} : ℝ) *
      (Fintype.card (F i) : ℝ)^tri s / (Nat.card (Sym (F i) (W i)) : ℝ)) l (𝓝 1) := by
  simp only [card_sym,Nat.cast_pow]
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    first | (simpa only [one_pow] using (margin_limit h).pow s) | (exact (margin_limit h).pow s) | (have h__ := ((margin_limit h).pow s); simp only [one_pow] at h__ ⊢; exact h__) | (have h__ := ((margin_limit h).pow s); simp only [one_pow] at h__; exact h__)
  have hc := hm.mul (nonsingMargin_limit h)
  rw [one_mul] at hc
  refine asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hc ?_ ?_
  · intro i
    rw [← mul_assoc]
    exact nullity_exact_lower (hs i)
  · intro i
    rw [mul_right_comm]
    exact nullity_exact_upper (hs i)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Counting =====
section

/-! # Cardinal upper bounds with explicit error factors

All exponents refer to the size of the base field. The error factor is a
power of q/(q−1) and therefore retains the leading coefficient as q grows.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def budget (q r : ℕ) (a : ℝ) : ℝ := (q : ℝ)^a / margin q ^ r
def AtMost (q : ℕ) (X : Type) (r : ℕ) (a : ℝ) := (Nat.card X : ℝ) ≤ budget q r a

variable {q r t : ℕ} {a b : ℝ} {X Y : Type}

theorem budget_pos (hq : 1 < q) (r : ℕ) (a : ℝ) : 0 < budget q r a :=
  div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hq) a)
    (pow_pos (margin_pos hq) r)

theorem budget_mul (hq : 1 < q) (r t : ℕ) (a b : ℝ) :
    budget q (r+t) (a+b) = budget q r a * budget q t b := by
  rw [budget,budget,budget,Real.rpow_add (by exact_mod_cast Nat.zero_lt_of_lt hq),
    pow_add,div_mul_div_comm]

namespace AtMost

theorem nat_iff (hq : 1 < q) (n : ℕ) :
    AtMost q X r n ↔ (Nat.card X : ℝ) * margin q^r ≤ (q:ℝ)^n := by
  rw [AtMost,budget,Real.rpow_natCast,le_div_iff₀ (pow_pos (margin_pos hq) r)]

theorem inj [Finite Y] (f : X → Y) (hf : Function.Injective f)
    (hy : AtMost q Y r a) : AtMost q X r a :=
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hy

theorem mono (hq : 1 < q) (h : AtMost q X r a) (hr : r ≤ t) (ha : a ≤ b) :
    AtMost q X t b := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  exact h.trans (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hq'.le ha)
    (pow_pos (margin_pos hq) t) (pow_le_pow_of_le_one (margin_pos hq).le (margin_le q) hr))

theorem fibres [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y)
    (hy : AtMost q Y r a) (h : ∀ y, AtMost q {x // f x = y} t b) :
    AtMost q X (r+t) (a+b) := by
  rw [AtMost,budget_mul hq]
  exact (fibre_card_le f h).trans (mul_le_mul_of_nonneg_right hy (budget_pos hq _ _).le)

theorem prod [Finite X] [Finite Y] (hq : 1 < q)
    (hx : AtMost q X r a) (hy : AtMost q Y t b) : AtMost q (X × Y) (r+t) (a+b) := by
  rw [AtMost,budget_mul hq,Nat.card_prod,Nat.cast_mul]
  exact mul_le_mul hx hy (Nat.cast_nonneg _) (budget_pos hq _ _).le

theorem interval [Finite V] [Fintype K] [Finite X] {S : X → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    AtMost (Fintype.card K) X (s - finrank K A)
      (((s - finrank K A)*(finrank K B-s) : ℕ) : ℝ) :=
  (nat_iff Fintype.one_lt_card _).mpr (interval_count hs ha hb hk)

theorem sym [Finite V] [Fintype K] :
    AtMost (Fintype.card K) (Sym K V) 0 (tri (finrank K V)) := by
  rw [nat_iff Fintype.one_lt_card,card_sym,Nat.cast_pow,pow_zero,mul_one]

end AtMost
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.AffineRestriction =====
section

/-! # A nullity condition after restriction to any fixed subspace -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable [Fintype K] [Fintype V] {W : Type} [AddCommGroup W] [Module K W] [Fintype W]

theorem partial_form {s : ℕ} (hs : s ≤ finrank K W) :
    AtMost (Fintype.card K) {B : Sym K W // s ≤ nullity B} s
      ((tri (finrank K W) : ℝ) - tri s) := by
  rw [AtMost,budget,Real.rpow_sub (by positivity),Real.rpow_natCast,Real.rpow_natCast,
    le_div_iff₀ (pow_pos (margin_pos Fintype.one_lt_card) _),le_div_iff₀ (by positivity)]
  exact nullity_bound hs

theorem fixed_pull {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    AtMost (Fintype.card K) {B : Sym K V // pull f B - A = C} 0
      ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
  rw [AtMost,budget,pow_zero,div_one,Real.rpow_sub (by positivity),Real.rpow_natCast,
    Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_eq (by exact_mod_cast affine_count hf A C)

theorem affine {f : W →ₗ[K] V} (hf : Function.Injective f) (A : Sym K W)
    {s : ℕ} (hs : s ≤ finrank K W) {X : Type} [Finite X] {g : X → Sym K V}
    (hg : Function.Injective g) (ht : ∀ x, s ≤ nullity (pull f (g x) - A)) :
    AtMost (Fintype.card K) X s ((tri (finrank K V) : ℝ) - tri s) := by
  let d (x : X) : {B : Sym K W // s ≤ nullity B} := ⟨pull f (g x)-A,ht x⟩
  have h (C : {B : Sym K W // s ≤ nullity B}) :
      AtMost (Fintype.card K) {x // d x = C} 0 ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
    let e (x : {x // d x = C}) : {B : Sym K V // pull f B - A = C.val} :=
      ⟨g x.val,congrArg Subtype.val x.property⟩
    refine inj e ?_ (fixed_pull hf _ _)
    intro x y he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (hg he')
  have hn := fibres Fintype.one_lt_card d (partial_form hs) h
  rw [Nat.add_zero,show (tri (finrank K W) : ℝ) - tri s +
    ((tri (finrank K V) : ℝ) - tri (finrank K W)) = tri (finrank K V) - (tri s : ℝ) by ring] at hn
  exact hn

end AtMost
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.InverseCount =====
section

/-! # Counting a form subject to a rank constraint relative to a fixed form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [Fintype K] [Fintype V]

abbrev dualEnum : Fintype (Dual K V) :=
  Fintype.ofInjective (fun f : Dual K V => (f : V → K)) DFunLike.coe_injective

local instance : Fintype (Dual K V) := dualEnum

theorem free_bound (R : Submodule K V) :
    AtMost (Fintype.card K) (AtRad R) 0 (tri (finrank K V-finrank K R)) := by
  have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    omega
  rw [h]
  exact AtMost.inj inverseForm inverse_injective
    (AtMost.sym (K := K) (V := ↥R.dualAnnihilator))

def excess (B : AtRad R) (C : AtRad S) :=
  nullity (B.val-C.val) - finrank K ↥(R ⊓ S)

omit [Fintype K] in
theorem excess_le (B : AtRad R) (C : AtRad S) :
    B.excess C ≤ finrank K (Common R S) :=
  (B.difference_cost C).trans (LinearMap.ker (B.sharedDiff C).val).finrank_le

omit [Fintype K] in
theorem excess_add (B : AtRad R) (C : AtRad S) :
    B.excess C + finrank K ↥(R ⊓ S) = nullity (B.val-C.val) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (B.shared_radical C))

set_option maxHeartbeats 950000 in
theorem relative_bound (C : AtRad S) (t : ℕ) (R : Submodule K V) :
    AtMost (Fintype.card K) {B : AtRad R // t ≤ B.excess C} t
      ((tri (finrank K V-finrank K R) : ℝ) - tri t) := by
  by_cases ht : t ≤ finrank K (Common R S)
  · have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
      omega
    rw [h]
    let g (B : {B : AtRad R // t ≤ B.excess C}) := B.val.inverseForm
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (inverse_injective he)
    have hf : Function.Injective (fstIn R S) :=
      Submodule.inclusion_injective (Submodule.dualAnnihilator_anti le_sup_left)
    exact AtMost.affine (K := K) (V := ↥R.dualAnnihilator) (W := ↥(Common R S))
      hf (pull (sndIn R S) C.inverseForm) ht hg
      (by
        intro B
        change t ≤ nullity (B.val.sharedDiff C)
        exact B.property.trans (B.val.difference_cost C))
  · haveI : IsEmpty {B : AtRad R // t ≤ B.excess C} :=
      ⟨fun B => ht (B.property.trans (B.val.excess_le C))⟩
    rw [AtMost]
    first | (simpa using (budget_pos (Fintype.one_lt_card (α := K)) t ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le) | (exact (budget_pos (Fintype.one_lt_card (α := K)) t ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le) | (have h__ := ((budget_pos (Fintype.one_lt_card (α := K)) t ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le); simp  at h__ ⊢; exact h__) | (have h__ := ((budget_pos (Fintype.one_lt_card (α := K)) t ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le); simp  at h__; exact h__)

end AtRad
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FactorCount =====
section

/-! # Counting by successive choices, with constraints checked on actual fibres -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable {q r t w : ℕ} {a b c : ℝ} {X Y Z W : Type}

theorem empty [IsEmpty X] (hq : 1 < q) : AtMost q X r a := by
  letI := Fintype.ofFinite X
  rw [AtMost, Nat.card_eq_fintype_card, Fintype.card_eq_zero,Nat.cast_zero]
  exact (budget_pos hq r a).le

theorem split [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y) (hy : AtMost q Y r a)
    (h : ∀ x, AtMost q {y // f y = f x} t b) : AtMost q X (r+t) (a+b) := by
  apply fibres hq f hy
  intro y
  by_cases he : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := he
    exact h x
  · haveI : IsEmpty {x // f x = y} := ⟨fun x => he ⟨x.val,x.property⟩⟩
    exact empty hq

theorem triple [Finite Y] [Finite Z] [Finite W] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (h : X → W)
    (hf : AtMost q Y r a) (hg : AtMost q Z t b) (hh : AtMost q W w c)
    (hi : ∀ x y, f x = f y → g x = g y → h x = h y → x = y) :
    AtMost q X (r+(t+w)) (a+(b+c)) := by
  refine inj (fun x => (f x,g x,h x)) ?_ (prod hq hf (prod hq hg hh))
  intro x y he
  simp only [Prod.mk.injEq] at he
  exact hi x y he.1 he.2.1 he.2.2

theorem pair [Finite Y] [Finite Z] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (hf : AtMost q Y r a) (hg : AtMost q Z t b)
    (hi : ∀ x y, f x = f y → g x = g y → x = y) :
    AtMost q X (r+t) (a+b) := by
  refine inj (fun x => (f x,g x)) ?_ (prod hq hf hg)
  intro x y he
  exact hi x y (congrArg Prod.fst he) (congrArg Prod.snd he)

end AtMost
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.TripleRadical =====
section

/-! # Two independent rank constraints once one form is fixed -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {R S T : Submodule K V}

def allowance (R : Submodule K V) (s : ℕ) : ℝ :=
  (tri (finrank K V-finrank K R) : ℝ) - tri s

theorem triple_bound (A : X → AtRad R) (B : X → AtRad S) (C : X → AtRad T)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    {s t : ℕ} (hb : ∀ x, s ≤ (B x).excess (A x)) (hc : ∀ x, t ≤ (C x).excess (A x)) :
    AtMost (Fintype.card K) X (s+t) (allowance R 0 + (allowance S s + allowance T t)) := by
  have hp : 1 < Fintype.card K := Fintype.one_lt_card
  have ha : AtMost (Fintype.card K) (AtRad R) 0 (allowance R 0) := by
    rw [allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
    exact free_bound R
  rw [← Nat.zero_add (s+t)]
  apply AtMost.split hp A ha
  intro x
  let Y := {y // A y = A x}
  let b (y : Y) : {b : AtRad S // s ≤ b.excess (A x)} :=
    ⟨B y.val,by have hh := hb y.val; rw [y.property] at hh; exact hh⟩
  let c (y : Y) : {c : AtRad T // t ≤ c.excess (A x)} :=
    ⟨C y.val,by have hh := hc y.val; rw [y.property] at hh; exact hh⟩
  apply AtMost.pair hp b c (relative_bound (A x) s S) (relative_bound (A x) t T)
  intro y z h₁ h₂
  have he₁ := congrArg Subtype.val h₁
  have he₂ := congrArg Subtype.val h₂
  exact Subtype.ext (hi _ _ (y.property.trans z.property.symm) he₁ he₂)

end AtRad
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FourProfile =====
section

/-! # A pinned four-point pattern in the symmetric matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Profile where
  u : ℕ
  spanDim : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  bc : ℕ
  ca : ℕ
  ab : ℕ
  t₁ : ℕ
  t₂ : ℕ
  t₃ : ℕ
  deriving DecidableEq

def Profile.rot (p : Profile) : Profile :=
  ⟨p.u,p.spanDim,p.b,p.c,p.a,p.ca,p.ab,p.bc,p.t₂,p.t₃,p.t₁⟩

abbrev rad (A : Sym K V) := LinearMap.ker A.val

abbrev core (R S T : Submodule K V) := R ⊓ S ⊓ T
abbrev hull (R S T : Submodule K V) := R ⊔ S ⊔ T

def excess (A B : Sym K V) := nullity (A-B) - finrank K ↥(rad A ⊓ rad B)

def pattern (A B C : Sym K V) : Profile :=
  ⟨finrank K (core (rad A) (rad B) (rad C)),finrank K (hull (rad A) (rad B) (rad C)),
    nullity A,nullity B,nullity C,finrank K ↥(rad B ⊓ rad C),finrank K ↥(rad C ⊓ rad A),
    finrank K ↥(rad A ⊓ rad B),excess B C,excess C A,excess A B⟩

theorem pattern_rotate (A B C : Sym K V) : pattern B C A = (pattern A B C).rot := by
  unfold pattern Profile.rot
  rw [show core (rad B) (rad C) (rad A) = core (rad A) (rad B) (rad C) by unfold core; ac_rfl,
    show hull (rad B) (rad C) (rad A) = hull (rad A) (rad B) (rad C) by unfold hull; ac_rfl]

theorem nullity_comm (A B : Sym K V) : nullity (A-B) = nullity (B-A) := by
  rw [← neg_sub B A]
  change finrank K (LinearMap.ker (-(B-A).val)) = _
  rw [LinearMap.ker_neg]
  rfl

theorem excess_comm (A B : Sym K V) : excess A B = excess B A := by
  rw [excess,excess,nullity_comm A B,inf_comm]

variable [Fintype V]

theorem excess_sum (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊓ rad B) = nullity (A-B) :=
  AtRad.excess_add (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩

theorem excess_cap (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊔ rad B) ≤ finrank K V := by
  have h := AtRad.excess_le (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩
  rw [add_comm]
  exact (Nat.add_le_add_left h _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq (rad A ⊔ rad B))

theorem excess_dim (A B : Sym K V) : excess A B ≤ finrank K V :=
  (Nat.le_add_right _ _).trans (excess_cap A B)

def Profile.formExp (p : Profile) (D : ℕ) : ℝ :=
  tri (D-p.a) + (((tri (D-p.b) : ℝ) - tri p.t₃) +
    ((tri (D-p.c) : ℝ) - tri p.t₂))

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.SubspaceChoices =====
section

/-! # Choosing a subspace between two previously specified subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Slice (A B : Submodule K V) (s : ℕ) :=
  {S : Submodule K V // A ≤ S ∧ S ≤ B ∧ finrank K S = s}

def spaceExp (a s b : ℕ) : ℝ := ((s:ℝ)-a) * ((b:ℝ)-s)

variable [Fintype V] [Fintype K]

theorem slice_bound (A B : Submodule K V) (s : ℕ) :
    AtMost (Fintype.card K) (Slice A B s) (finrank K V)
      (spaceExp (finrank K A) s (finrank K B)) := by
  cases isEmpty_or_nonempty (Slice A B s) with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨S⟩ := h
    have ha := (Submodule.finrank_mono S.property.1).trans_eq S.property.2.2
    have hb := S.property.2.2.symm.trans_le (Submodule.finrank_mono S.property.2.1)
    have hh := AtMost.interval (S := fun S : Slice A B s => S.val)
      Subtype.val_injective (fun S => S.property.1) (fun S => S.property.2.1)
      (fun S => S.property.2.2)
    rw [Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb] at hh
    exact AtMost.mono Fintype.one_lt_card hh
      ((Nat.sub_le _ _).trans (hb.trans B.finrank_le)) le_rfl

theorem choose_space {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B : Submodule K V) (f : X → Submodule K V) {s : ℕ}
    (bounds : ∀ x, A ≤ f x ∧ f x ≤ B ∧ finrank K (f x) = s)
    (rest : ∀ x, AtMost (Fintype.card K) {y // f y = f x} r e) :
    AtMost (Fintype.card K) X (finrank K V + r)
      (spaceExp (finrank K A) s (finrank K B) + e) := by
  let F (x : X) : Slice A B s := ⟨f x,bounds x⟩
  apply AtMost.split Fintype.one_lt_card F (slice_bound A B s)
  intro x
  let g (y : {y // F y = F x}) : {y // f y = f x} :=
    ⟨y.val,congrArg Subtype.val y.property⟩
  refine AtMost.inj g ?_ (rest x)
  intro y z he
  have hu := congrArg Subtype.val he
  exact Subtype.ext hu

theorem choose_three {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B C D : Submodule K V) (f g h : X → Submodule K V) {a b c : ℕ}
    (hf : ∀ x, A ≤ f x ∧ f x ≤ D ∧ finrank K (f x) = a)
    (hg : ∀ x, B ≤ g x ∧ g x ≤ D ∧ finrank K (g x) = b)
    (hh : ∀ x, C ≤ h x ∧ h x ≤ D ∧ finrank K (h x) = c)
    (rest : ∀ x, AtMost (Fintype.card K)
      {y // f y = f x ∧ g y = g x ∧ h y = h x} r e) :
    AtMost (Fintype.card K) X (3 * finrank K V + r)
      (spaceExp (finrank K A) a (finrank K D) +
        spaceExp (finrank K B) b (finrank K D) + spaceExp (finrank K C) c (finrank K D) + e) := by
  let F (x : X) : Slice A D a × Slice B D b × Slice C D c :=
    (⟨f x,hf x⟩,⟨g x,hg x⟩,⟨h x,hh x⟩)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hu := AtMost.prod hq (slice_bound A D a)
    (AtMost.prod hq (slice_bound B D b) (slice_bound C D c))
  rw [← Nat.add_assoc,show finrank K V + finrank K V + finrank K V = 3 * finrank K V by omega,
    ← add_assoc] at hu
  apply AtMost.split hq F hu
  intro x
  let G (y : {y // F y = F x}) : {y // f y = f x ∧ g y = g x ∧ h y = h x} :=
    ⟨y.val,by
      have he := y.property
      simpa only [F,Prod.mk.injEq,Subtype.mk.injEq] using he⟩
  refine AtMost.inj G ?_ (rest x)
  intro y z he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Position =====
section

/-! # Subspace choices for the three radicals and their intersections -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Position (p : Profile) (R S T : Submodule K V) : Prop where
  core_dim : finrank K (core R S T) = p.u
  hull_dim : finrank K (hull R S T) = p.spanDim
  dim_a : finrank K R = p.a
  dim_b : finrank K S = p.b
  dim_c : finrank K T = p.c
  dim_bc : finrank K ↥(S ⊓ T) = p.bc
  dim_ca : finrank K ↥(T ⊓ R) = p.ca
  dim_ab : finrank K ↥(R ⊓ S) = p.ab

theorem position_of_pattern (A B C : Sym K V) :
    Position (pattern A B C) (rad A) (rad B) (rad C) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {R S T : Submodule K V} {p : Profile}

theorem Position.rot (h : Position p R S T) : Position p.rot S T R := by
  refine ⟨?_,?_,h.dim_b,h.dim_c,h.dim_a,h.dim_ca,h.dim_ab,h.dim_bc⟩
  · rw [show core S T R = core R S T by unfold core; ac_rfl]
    exact h.core_dim
  · rw [show hull S T R = hull R S T by unfold hull; ac_rfl]
    exact h.hull_dim

theorem Position.pair_dim [FiniteDimensional K V] (h : Position p R S T) :
    finrank K ↥((T ⊓ R) ⊔ (R ⊓ S)) = p.ca + p.ab - p.u := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have h0 : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  rw [h0,h.core_dim,h.dim_ca,h.dim_ab] at he
  exact Nat.eq_sub_of_add_eq he

def Profile.lastExp (p : Profile) : ℝ :=
  spaceExp (p.ca+p.ab-p.u) p.a p.spanDim + spaceExp (p.ab+p.bc-p.u) p.b p.spanDim +
    spaceExp (p.bc+p.ca-p.u) p.c p.spanDim

def Profile.pairExp (p : Profile) : ℝ :=
  spaceExp p.u p.bc p.spanDim + spaceExp p.u p.ca p.spanDim + spaceExp p.u p.ab p.spanDim

def Profile.positionExp (p : Profile) (D : ℕ) : ℝ :=
  spaceExp 0 p.u D + (spaceExp p.u p.spanDim D + (p.pairExp + p.lastExp))

variable [Fintype V] [Fintype K] {X : Type} [Finite X] {e : ℝ} {n : ℕ}

theorem position_last (A B C : X → Submodule K V)
    (hp : ∀ x, Position p (A x) (B x) (C x))
    (hs : ∀ x y, hull (A x) (B x) (C x) = hull (A y) (B y) (C y))
    (hbc : ∀ x y, B x ⊓ C x = B y ⊓ C y)
    (hca : ∀ x y, C x ⊓ A x = C y ⊓ A y)
    (hab : ∀ x y, A x ⊓ B x = A y ⊓ B y)
    (endBound : ∀ x, AtMost (Fintype.card K)
      {y // A y = A x ∧ B y = B x ∧ C y = C x} n e) :
    AtMost (Fintype.card K) X (3 * finrank K V + n) (p.lastExp + e) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let L := hull (A o) (B o) (C o)
    let U := B o ⊓ C o
    let V' := C o ⊓ A o
    let W := A o ⊓ B o
    have ha (x : X) : V' ⊔ W ≤ A x ∧ A x ≤ L ∧ finrank K (A x) = p.a := by
      unfold V' W L
      rw [hca o x,hab o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_left.trans le_sup_left,(hp x).dim_a⟩
    have hb (x : X) : W ⊔ U ≤ B x ∧ B x ≤ L ∧ finrank K (B x) = p.b := by
      unfold W U L
      rw [hab o x,hbc o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right.trans le_sup_left,(hp x).dim_b⟩
    have hc (x : X) : U ⊔ V' ≤ C x ∧ C x ≤ L ∧ finrank K (C x) = p.c := by
      unfold U V' L
      rw [hbc o x,hca o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right,(hp x).dim_c⟩
    have hu := choose_three _ _ _ _ A B C ha hb hc endBound
    unfold U V' W L at hu
    rw [(hp o).pair_dim,(hp o).rot.pair_dim,(hp o).rot.rot.pair_dim,(hp o).hull_dim] at hu
    exact hu

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Feasible =====
section

/-! # Dimension constraints in the pinned matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Feasible (p : Profile) (D : ℕ) : Prop where
  core_bc : p.u ≤ p.bc
  core_ca : p.u ≤ p.ca
  core_ab : p.u ≤ p.ab
  hull_le : p.spanDim ≤ D
  balance : p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u
  sum_bc : p.b + p.c ≤ p.spanDim + p.bc
  sum_ca : p.c + p.a ≤ p.spanDim + p.ca
  sum_ab : p.a + p.b ≤ p.spanDim + p.ab
  cap_bc : p.t₁ + p.b + p.c ≤ D + p.bc
  cap_ca : p.t₂ + p.c + p.a ≤ D + p.ca
  cap_ab : p.t₃ + p.a + p.b ≤ D + p.ab

variable {R S T : Submodule K V} {p : Profile} [FiniteDimensional K V]

theorem Position.sum_bc (h : Position p R S T) : p.b + p.c ≤ p.spanDim + p.bc := by
  rw [← h.dim_b,← h.dim_c,← h.hull_dim,← h.dim_bc,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono
    (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) le_rfl

theorem Position.balance (h : Position p R S T) :
    p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq R (S ⊔ T)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have hh : R ⊔ (S ⊔ T) = hull R S T := (sup_assoc _ _ _).symm
  have hc : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  have hl : (T ⊓ R) ⊔ (R ⊓ S) ≤ R ⊓ (S ⊔ T) :=
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_right))
      (le_inf inf_le_left (inf_le_right.trans le_sup_left))
  have h4 := Submodule.finrank_mono hl
  rw [h.dim_bc,h.dim_b,h.dim_c] at h1
  rw [hh,h.hull_dim,h.dim_a] at h2
  rw [hc,h.core_dim,h.dim_ca,h.dim_ab] at h3
  omega

omit [FiniteDimensional K V] in
theorem pair_cap [Fintype V] (A B : Sym K V) :
    excess A B + nullity A + nullity B ≤ finrank K V + finrank K ↥(rad A ⊓ rad B) := by
  have h1 := excess_cap A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rad A) (rad B)
  unfold nullity
  unfold rad at *
  omega

omit [FiniteDimensional K V] in
theorem pattern_feasible [Fintype V] (A B C : Sym K V) :
    Feasible (pattern A B C) (finrank K V) := by
  have h := position_of_pattern A B C
  exact ⟨Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_left)),
    Submodule.finrank_mono inf_le_left,(hull (rad A) (rad B) (rad C)).finrank_le,
    h.balance,h.sum_bc,h.rot.sum_bc,h.rot.rot.sum_bc,pair_cap B C,pair_cap C A,pair_cap A B⟩

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Shape =====
section

/-! # Nonnegative parameters for the rank distances -/

namespace HG.KNRS.Tetra.Four

structure Shape where
  u : ℕ
  v : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Profile.shape (p : Profile) (D : ℕ) : Shape where
  u := p.u
  v := D - p.spanDim
  w := p.a+p.b+p.c+p.u - (p.spanDim+p.ab+p.bc+p.ca)
  a := p.bc - p.u
  b := p.ca - p.u
  c := p.ab - p.u
  i := p.spanDim + p.bc - (p.b+p.c)
  j := p.spanDim + p.ca - (p.c+p.a)
  k := p.spanDim + p.ab - (p.a+p.b)
  x := D + p.bc - (p.b+p.c+p.t₁)
  y := D + p.ca - (p.c+p.a+p.t₂)
  z := D + p.ab - (p.a+p.b+p.t₃)

namespace Shape

def d (s : Shape) := s.a+s.b+s.c+s.i+s.j+s.k+s.v+2*s.w
def size (s : Shape) := s.u+s.d
def Valid (s : Shape) := s.x ≤ s.v+s.i ∧ s.y ≤ s.v+s.j ∧ s.z ≤ s.v+s.k

def data (s : Shape) : Profile where
  u := s.u
  spanDim := s.u+s.a+s.b+s.c+s.i+s.j+s.k+2*s.w
  a := s.u+s.b+s.c+s.w+s.i
  b := s.u+s.c+s.a+s.w+s.j
  c := s.u+s.a+s.b+s.w+s.k
  bc := s.u+s.a
  ca := s.u+s.b
  ab := s.u+s.c
  t₁ := s.v+s.i-s.x
  t₂ := s.v+s.j-s.y
  t₃ := s.v+s.k-s.z

def rot (s : Shape) : Shape :=
  ⟨s.u,s.v,s.w,s.b,s.c,s.a,s.j,s.k,s.i,s.y,s.z,s.x⟩

theorem rot_data (s : Shape) : s.rot.data = s.data.rot := by
  unfold data rot Profile.rot
  simp only
  congr 1
  omega

theorem rot_d (s : Shape) : s.rot.d = s.d := by
  unfold rot d
  simp only
  omega

theorem rot_size (s : Shape) : s.rot.size = s.size := by rw [size,rot_d]; rfl

theorem Valid.rot {s : Shape} (h : s.Valid) : s.rot.Valid := ⟨h.2.1,h.2.2,h.1⟩

end Shape

namespace Feasible
variable {p : Profile} {D : ℕ}

theorem valid (h : Feasible p D) : (p.shape D).Valid := by
  obtain ⟨_,_,_,h4,_,h6,h7,h8,h9,h10,h11⟩ := h
  simp only [Shape.Valid,Profile.shape]
  exact ⟨by omega,by omega,by omega⟩

theorem size_eq (h : Feasible p D) : (p.shape D).size = D := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_,_,_⟩ := h
  simp only [Shape.size,Shape.d,Profile.shape]
  omega

theorem data_eq (h : Feasible p D) : (p.shape D).data = p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  cases p
  simp only [Shape.data, Profile.shape] at *
  congr 1 <;> omega

end Feasible
end HG.KNRS.Tetra.Four

end


-- ===== module Projects.HG.KNRS.FormStage =====
section

/-! # Four-point pattern counts after the three radicals have been chosen -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {p : Profile}

theorem fixed_radicals (A B C : X → Sym K V)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    (hp : ∀ x, pattern (A x) (B x) (C x) = p)
    (ha : ∀ x y, rad (A x) = rad (A y)) (hb : ∀ x y, rad (B x) = rad (B y))
    (hc : ∀ x y, rad (C x) = rad (C y)) :
    AtMost (Fintype.card K) X (2 * finrank K V) (p.formExp (finrank K V)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let a (x : X) : AtRad (rad (A o)) := ⟨A x,ha x o⟩
    let b (x : X) : AtRad (rad (B o)) := ⟨B x,hb x o⟩
    let c (x : X) : AtRad (rad (C o)) := ⟨C x,hc x o⟩
    have h1 (x : X) : p.t₃ ≤ (b x).excess (a x) := by
      change _ ≤ nullity (B x-A x) - finrank K ↥(rad (B o) ⊓ rad (A o))
      rw [hb o x,ha o x,← hp x]
      exact (excess_comm (A x) (B x)).le
    have h2 (x : X) : p.t₂ ≤ (c x).excess (a x) := by
      change _ ≤ nullity (C x-A x) - finrank K ↥(rad (C o) ⊓ rad (A o))
      rw [hc o x,ha o x,← hp x]
      exact le_rfl
    have hu := AtRad.triple_bound a b c (fun x y h₁ h₂ h₃ =>
      hi x y (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) (congrArg Subtype.val h₃))
      h1 h2
    refine AtMost.mono Fintype.one_lt_card hu ?_ ?_
    · rw [← hp o,two_mul]
      exact Nat.add_le_add (excess_dim _ _) (excess_dim _ _)
    · rw [← hp o]
      simp only [AtRad.allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
      exact le_rfl

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FixedPattern =====
section

/-! # Families of pinned triples of a fixed pattern -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
structure Batch (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (p : Profile) (X : Type) where
  a : X → Sym K V
  b : X → Sym K V
  c : X → Sym K V
  inj : ∀ x y, a x = a y → b x = b y → c x = c y → x = y
  pat : ∀ x, pattern (a x) (b x) (c x) = p

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)

abbrev R (x : X) := rad (L.a x)
abbrev S (x : X) := rad (L.b x)
abbrev T (x : X) := rad (L.c x)
abbrev U (x : X) := core (L.R x) (L.S x) (L.T x)
abbrev H (x : X) := hull (L.R x) (L.S x) (L.T x)
abbrev P (x : X) := L.S x ⊓ L.T x
abbrev Q (x : X) := L.T x ⊓ L.R x
abbrev J (x : X) := L.R x ⊓ L.S x

def rot : Batch K V p.rot X where
  a := L.b
  b := L.c
  c := L.a
  inj x y h₁ h₂ h₃ := L.inj x y h₃ h₁ h₂
  pat x := (pattern_rotate _ _ _).trans (congrArg Profile.rot (L.pat x))

def restrict (f : X → Prop) : Batch K V p {x // f x} where
  a x := L.a x.val
  b x := L.b x.val
  c x := L.c x.val
  inj x y ha hb hc := Subtype.ext (L.inj x.val y.val ha hb hc)
  pat x := L.pat x.val

theorem position (x : X) : Position p (L.R x) (L.S x) (L.T x) := by
  have h := position_of_pattern (L.a x) (L.b x) (L.c x)
  rw [L.pat] at h
  exact h

variable [Fintype K] [Fintype V] [Finite X]

theorem forms (h₁ : ∀ x y, L.R x = L.R y) (h₂ : ∀ x y, L.S x = L.S y)
    (h₃ : ∀ x y, L.T x = L.T y) :
    AtMost (Fintype.card K) X (2*(finrank K V)) (p.formExp (finrank K V)) :=
  fixed_radicals L.a L.b L.c L.inj L.pat h₁ h₂ h₃

theorem after_pairs (hs : ∀ x y, L.H x = L.H y)
    (h₁ : ∀ x y, L.P x = L.P y) (h₂ : ∀ x y, L.Q x = L.Q y)
    (h₃ : ∀ x y, L.J x = L.J y) :
    AtMost (Fintype.card K) X (5*(finrank K V)) (p.lastExp + p.formExp (finrank K V)) := by
  rw [show 5*(finrank K V) = 3*(finrank K V)+2*(finrank K V) by omega]
  apply position_last L.R L.S L.T L.position hs h₁ h₂ h₃
  intro x
  exact (L.restrict (fun y => L.R y = L.R x ∧ L.S y = L.S x ∧ L.T y = L.T x)).forms
    (fun y z => y.property.1.trans z.property.1.symm)
    (fun y z => y.property.2.1.trans z.property.2.1.symm)
    (fun y z => y.property.2.2.trans z.property.2.2.symm)

theorem after_hull (hu : ∀ x y, L.U x = L.U y) (hs : ∀ x y, L.H x = L.H y) :
    AtMost (Fintype.card K) X (8*(finrank K V)) (p.pairExp + (p.lastExp + p.formExp (finrank K V))) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.P x ∧ L.P x ≤ L.H o ∧ finrank K (L.P x) = p.bc := by
      rw [hu o x,hs o x]
      exact ⟨le_inf (inf_le_left.trans inf_le_right) inf_le_right,
        inf_le_right.trans le_sup_right,(L.position x).dim_bc⟩
    have h₂ (x : X) : L.U o ≤ L.Q x ∧ L.Q x ≤ L.H o ∧ finrank K (L.Q x) = p.ca := by
      rw [hu o x,hs o x]
      exact ⟨le_inf inf_le_right (inf_le_left.trans inf_le_left),
        inf_le_left.trans le_sup_right,(L.position x).dim_ca⟩
    have h₃ (x : X) : L.U o ≤ L.J x ∧ L.J x ≤ L.H o ∧ finrank K (L.J x) = p.ab := by
      rw [hu o x,hs o x]
      exact ⟨inf_le_left,inf_le_left.trans (le_sup_left.trans le_sup_left),(L.position x).dim_ab⟩
    have he (x : X) := (L.restrict (fun y => L.P y = L.P x ∧ L.Q y = L.Q x ∧
      L.J y = L.J x)).after_pairs (fun y z => hs y.val z.val)
        (fun y z => y.property.1.trans z.property.1.symm)
        (fun y z => y.property.2.1.trans z.property.2.1.symm)
        (fun y z => y.property.2.2.trans z.property.2.2.symm)
    have hf := choose_three _ _ _ _ L.P L.Q L.J h₁ h₂ h₃ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    have hH : finrank K (L.H o) = p.spanDim := (L.position o).hull_dim
    rw [hU,hH,show 3*(finrank K V)+5*(finrank K V) = 8*(finrank K V) by omega] at hf
    exact hf

end Batch
end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.PatternBound =====
section

/-! # A joint count with one freely chosen inverse form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Profile.countExp (p : Profile) (D : ℕ) : ℝ :=
  p.positionExp D + p.formExp D

def Profile.best (p : Profile) (D : ℕ) : ℝ :=
  min (p.countExp D) (min (p.rot.countExp D) (p.rot.rot.countExp D))

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)
variable [Fintype K] [Fintype V] [Finite X]

theorem after_core (hu : ∀ x y, L.U x = L.U y) :
    AtMost (Fintype.card K) X (9*(finrank K V)) (spaceExp p.u p.spanDim (finrank K V) +
      (p.pairExp + (p.lastExp + p.formExp (finrank K V)))) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.H x ∧ L.H x ≤ ⊤ ∧ finrank K (L.H x) = p.spanDim := by
      rw [hu o x]
      exact ⟨inf_le_right.trans le_sup_right,le_top,(L.position x).hull_dim⟩
    have he (x : X) := (L.restrict (fun y => L.H y = L.H x)).after_hull
      (fun y z => hu y.val z.val) (fun y z => y.property.trans z.property.symm)
    have hf := choose_space _ _ L.H h₁ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    rw [hU,finrank_top,show (finrank K V)+8*(finrank K V) = 9*(finrank K V) by omega] at hf
    exact hf

include L in
theorem upper : AtMost (Fintype.card K) X (10*(finrank K V)) (p.countExp (finrank K V)) := by
  have h₁ (x : X) : ⊥ ≤ L.U x ∧ L.U x ≤ ⊤ ∧ finrank K (L.U x) = p.u :=
    ⟨bot_le,le_top,(L.position x).core_dim⟩
  have he (x : X) := (L.restrict (fun y => L.U y = L.U x)).after_core
    (fun y z => y.property.trans z.property.symm)
  have hf := choose_space _ _ L.U h₁ he
  rw [finrank_bot,finrank_top,show (finrank K V)+9*(finrank K V) = 10*(finrank K V) by omega] at hf
  first | (simpa only [Profile.countExp,Profile.positionExp,add_assoc] using hf) | (exact hf) | (have h__ := (hf); simp only [Profile.countExp,Profile.positionExp,add_assoc] at h__ ⊢; exact h__) | (have h__ := (hf); simp only [Profile.countExp,Profile.positionExp,add_assoc] at h__; exact h__)

include L in
theorem best_upper : AtMost (Fintype.card K) X (10*(finrank K V)) (p.best (finrank K V)) := by
  unfold Profile.best
  rcases le_total (p.rot.countExp (finrank K V)) (p.rot.rot.countExp (finrank K V)) with h|h
  · rw [min_eq_left h]
    rcases le_total (p.countExp (finrank K V)) (p.rot.countExp (finrank K V)) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.upper
  · rw [min_eq_right h]
    rcases le_total (p.countExp (finrank K V)) (p.rot.rot.countExp (finrank K V)) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.rot.upper

end Batch
end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.BoundarySaving =====
section

/-! # A sum-of-squares identity at a boundary weight

In the matrix chart we can keep the same pattern for the equal and
boundary weights. The two charged inverse forms correspond to the two
opposite-edge pairs of weight one half.
-/

namespace HG.KNRS.Tetra.Four
noncomputable section

theorem tri_real (n : ℕ) : (tri n : ℝ) = (n:ℝ)*(n+1)/2 := by
  have h : (2:ℝ) * tri n = (n:ℝ)*(n+1) := by exact_mod_cast twice_tri n
  linarith

def Profile.pairSum (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) - p.a + ((D:ℝ) - p.bc - p.t₁)

def Profile.boundary (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) * (p.rot.pairSum D + p.rot.rot.pairSum D) / 2

namespace Shape
variable {s : Shape}

def mainTerm (s : Shape) : ℝ :=
  ((s.a:ℝ)^2 + (s.b:ℝ)^2 + (s.c:ℝ)^2)/2 + (s.v:ℝ)^2/4 +
  3*(s.w:ℝ)^2/2 + (s.i:ℝ)^2 +
  (s.u:ℝ)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2)

def remainderTerm (s : Shape) : ℝ :=
  ((s.j:ℝ)-s.k)^2/4 +
  ((2*(s.y:ℝ)-s.v-s.j+s.k)^2+(2*(s.z:ℝ)-s.v-s.k+s.j)^2)/8 +
  ((s.a:ℝ)+s.b+s.c)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2) +
  2*(s.w:ℝ)*s.i + (2*(s.w:ℝ)+s.i)*((s.y:ℝ)+s.z)/2

def loss (s : Shape) : ℝ :=
  ((s.a:ℝ)+s.b+s.c+s.i+s.j+s.k+s.i+3*s.w+s.v+s.y+s.z)/2

set_option maxHeartbeats 2400000 in
theorem boundary_identity (h : s.Valid) :
    s.data.boundary s.size - s.data.countExp s.size = s.mainTerm + s.remainderTerm - s.loss := by
  have h₁ : s.data.a ≤ s.size := by simp only [data,size,d]; omega
  have h₂ : s.data.b ≤ s.size := by simp only [data,size,d]; omega
  have h₃ : s.data.c ≤ s.size := by simp only [data,size,d]; omega
  have h₄ : s.data.u ≤ s.data.ca + s.data.ab := by simp only [data]; omega
  have h₅ : s.data.u ≤ s.data.ab + s.data.bc := by simp only [data]; omega
  have h₆ : s.data.u ≤ s.data.bc + s.data.ca := by simp only [data]; omega
  simp only [Profile.boundary,Profile.pairSum,Profile.rot,Profile.countExp,Profile.positionExp,
    Profile.formExp,Profile.pairExp,Profile.lastExp,spaceExp,tri_real,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub h₅,Nat.cast_sub h₆]
  simp only [data,size,d,mainTerm,remainderTerm,loss,Nat.cast_sub h.2.1,Nat.cast_sub h.2.2,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def gain (s : Shape) : ℝ :=
  ((s.a:ℝ)^2+(s.i:ℝ)^2+(s.v:ℝ)^2+(s.w:ℝ)^2)/4 +
    (s.u:ℝ)*((s.w:ℝ)+s.i+s.y/2)

theorem gain_nonneg (s : Shape) : 0 ≤ s.gain := by unfold gain; positivity

theorem gain_le (s : Shape) : s.gain ≤ s.mainTerm := by
  unfold gain mainTerm
  linarith [sq_nonneg (s.a:ℝ),sq_nonneg (s.b:ℝ),sq_nonneg (s.c:ℝ),sq_nonneg (s.w:ℝ),
    sq_nonneg (s.i:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.z)]

theorem loss_le (h : s.Valid) : s.loss ≤ 2*(s.d:ℝ) := by
  have h₁ : (s.y:ℝ) ≤ s.v + (s.j:ℝ) := by exact_mod_cast h.2.1
  have h₂ : (s.z:ℝ) ≤ s.v + (s.k:ℝ) := by exact_mod_cast h.2.2
  unfold loss d
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) s.a,Nat.cast_nonneg (α := ℝ) s.b,
    Nat.cast_nonneg (α := ℝ) s.c,Nat.cast_nonneg (α := ℝ) s.i,Nat.cast_nonneg (α := ℝ) s.j,
    Nat.cast_nonneg (α := ℝ) s.k,Nat.cast_nonneg (α := ℝ) s.v,Nat.cast_nonneg (α := ℝ) s.w]

theorem boundary_saving (h : s.Valid) :
    s.gain - 2*(s.d:ℝ) ≤ s.data.boundary s.size - s.data.countExp s.size := by
  rw [boundary_identity h]
  have hr : 0 ≤ s.remainderTerm := by unfold remainderTerm; positivity
  linarith [gain_le s,loss_le h]

end Shape
end
end HG.KNRS.Tetra.Four

end


-- ===== module Projects.HG.KNRS.TriangleWeights =====
section

/-! # The three boundary weights span all strict triangle weights -/

namespace HG.KNRS.Tetra.Four
noncomputable section

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  total : a+b+c = 1
  short_a : 2*a < 1
  short_b : 2*b < 1
  short_c : 2*c < 1

namespace Weights

variable (l : Weights)

def price (p : Profile) (D : ℕ) :=
  (D:ℝ)*(l.a*p.pairSum D + l.b*p.rot.pairSum D + l.c*p.rot.rot.pairSum D)

def slack := min (1-2*l.a) (min (1-2*l.b) (1-2*l.c))

theorem slack_pos : 0 < l.slack :=
  lt_min (sub_pos.mpr l.short_a) (lt_min (sub_pos.mpr l.short_b) (sub_pos.mpr l.short_c))

theorem convex (p : Profile) (D : ℕ) (e : ℝ) :
    l.price p D - e = (1-2*l.a)*(p.boundary D-e) +
      (1-2*l.b)*(p.rot.boundary D-e) + (1-2*l.c)*(p.rot.rot.boundary D-e) := by
  have hc : l.c = 1-l.a-l.b := by linarith [l.total]
  have hr : p.rot.rot.rot = p := rfl
  rw [price,Profile.boundary,Profile.boundary,Profile.boundary,hr,hc]
  ring

theorem weighted_gain {p : Profile} {D : ℕ} {g₁ g₂ g₃ z : ℝ}
    (ha : g₁ - z ≤ p.boundary D - p.countExp D)
    (hb : g₂ - z ≤ p.rot.boundary D - p.rot.countExp D)
    (hc : g₃ - z ≤ p.rot.rot.boundary D - p.rot.rot.countExp D)
    (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) (h₃ : 0 ≤ g₃) :
    l.slack*(g₁+g₂+g₃) - z ≤ l.price p D - p.best D := by
  have hm₁ : l.slack ≤ 1-2*l.a := min_le_left _ _
  have hm₂ : l.slack ≤ 1-2*l.b := min_le_of_right_le (min_le_left _ _)
  have hm₃ : l.slack ≤ 1-2*l.c := min_le_of_right_le (min_le_right _ _)
  have hu₁ : p.best D ≤ p.countExp D := min_le_left _ _
  have hu₂ : p.best D ≤ p.rot.countExp D := min_le_of_right_le (min_le_left _ _)
  have hu₃ : p.best D ≤ p.rot.rot.countExp D := min_le_of_right_le (min_le_right _ _)
  rw [l.convex]
  have hsum : (1-2*l.a)+(1-2*l.b)+(1-2*l.c) = 1 := by linarith [l.total]
  linarith only [congrArg (· * z) hsum,
    mul_le_mul_of_nonneg_left (ha.trans (sub_le_sub_left hu₁ _)) (sub_pos.mpr l.short_a).le,
    mul_le_mul_of_nonneg_left (hb.trans (sub_le_sub_left hu₂ _)) (sub_pos.mpr l.short_b).le,
    mul_le_mul_of_nonneg_left (hc.trans (sub_le_sub_left hu₃ _)) (sub_pos.mpr l.short_c).le,
    mul_le_mul_of_nonneg_right hm₁ h₁, mul_le_mul_of_nonneg_right hm₂ h₂,
    mul_le_mul_of_nonneg_right hm₃ h₃]

theorem three_gains {s : Shape} (h : s.Valid) :
    l.slack*(s.gain+s.rot.gain+s.rot.rot.gain) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size := by
  have h₂ := Shape.boundary_saving h.rot
  have h₃ := Shape.boundary_saving h.rot.rot
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at h₂ h₃
  exact l.weighted_gain (Shape.boundary_saving h) h₂ h₃
    s.gain_nonneg s.rot.gain_nonneg s.rot.rot.gain_nonneg

end Weights
end
end HG.KNRS.Tetra.Four

end


-- ===== module Projects.HG.KNRS.Savings =====
section

/-! # Only centred configurations can have a nonvanishing contribution -/

namespace HG.KNRS.Tetra.Four
noncomputable section

namespace Shape

def noise (s : Shape) := s.w + s.i + s.j + s.k + s.x + s.y + s.z

private theorem square_bound (a b c i j k v w : ℝ) :
    (a+b+c+i+j+k+v+2*w)^2 ≤
      11*(a^2+b^2+c^2+i^2+j^2+k^2+v^2+w^2) := by
  let r := a+b+c+i+j+k+v+2*w
  have h : 0 ≤ (11*a-r)^2+(11*b-r)^2+(11*c-r)^2+(11*i-r)^2+
      (11*j-r)^2+(11*k-r)^2+(11*v-r)^2+(11*w-2*r)^2 := by positivity
  unfold r at h
  linarith only [h]

theorem total_gain (s : Shape) :
    (s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2 ≤ s.gain+s.rot.gain+s.rot.rot.gain := by
  have h := square_bound s.a s.b s.c s.i s.j s.k s.v s.w
  simp only [d,noise,gain,rot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h, sq_nonneg (s.v:ℝ),sq_nonneg (s.w:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.w),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.i),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.j),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.k)]

end Shape

namespace Weights
variable (l : Weights) {s : Shape}

theorem saving (h : s.Valid) :
    l.slack * ((s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size :=
  (sub_le_sub (mul_le_mul_of_nonneg_left s.total_gain l.slack_pos.le) le_rfl).trans
    (l.three_gains h)

def threshold := 88 / l.slack + 352 / l.slack ^ 2

theorem centred (h : s.Valid) (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.noise = 0 := by
  have hs := l.saving h
  have hs0 : 0 < l.slack := l.slack_pos
  have ha : l.slack * (s.d:ℝ)^2 ≤ 88 * (s.d:ℝ) := by
    linarith [mul_nonneg hs0.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.noise))]
  have hb : (s.d:ℝ) ≤ 88 / l.slack := by
    rw [le_div_iff₀ hs0]
    rcases (Nat.cast_nonneg (α := ℝ) s.d).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; norm_num
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha]
  by_contra hn
  have h1 : (1:ℝ) ≤ s.noise := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hu : l.slack * s.u ≤ 4 * (s.d:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h1
      (mul_nonneg hs0.le (Nat.cast_nonneg (α := ℝ) s.u)), mul_nonneg hs0.le (sq_nonneg (s.d:ℝ))]
  have hc : (s.u:ℝ) ≤ 352 / l.slack ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hs0] at hb
    linarith [mul_le_mul_of_nonneg_right hu hs0.le]
  rw [threshold,Shape.size,Nat.cast_add] at hd
  linarith

end Weights
end
end HG.KNRS.Tetra.Four

end


-- ===== module Projects.HG.KNRS.CentredProfiles =====
section

/-! # Exact cost of the centred types and identification of surviving dimensions -/

namespace HG.KNRS.Tetra.Four
noncomputable section

def central (u v a b c : ℕ) : Shape := ⟨u,v,0,a,b,c,0,0,0,0,0,0⟩

theorem central_of_noise {s : Shape} (h : s.noise = 0) :
    s = central s.u s.v s.a s.b s.c := by
  cases s
  simp only [Shape.noise] at h
  unfold central
  simp only
  congr 1 <;> omega

theorem central_rot (u v a b c : ℕ) :
    (central u v a b c).rot = central u v b c a := rfl

theorem central_pair (u v a b c : ℕ) :
    (central u v a b c).data.pairSum (central u v a b c).size =
      ((central u v a b c).d : ℝ) := by
  simp only [Profile.pairSum,Shape.data,Shape.size,Shape.d,central,Nat.sub_zero,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def pairs (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => simp [pairs]
  | succ n => simp [pairs]; positivity

theorem pairs_pos {n : ℕ} (h : 1 < n) : 0 < pairs n := by
  have h' : (1:ℝ) < n := by exact_mod_cast h
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h')) (by norm_num)

theorem central_boundary {s : Shape} (h : s.noise = 0) :
    s.data.boundary s.size = (s.size:ℝ) * s.d := by
  have hp (z : Shape) (hz : z.noise = 0) : z.data.pairSum z.size = (z.d : ℝ) := by
    rw [central_of_noise hz]
    exact central_pair _ _ _ _ _
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := hp _ h₁
  have hb := hp _ h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  rw [Profile.boundary,ha,hb]
  ring

theorem central_gap {s : Shape} (h : s.noise = 0) :
    (s.size:ℝ) * s.d - s.data.countExp s.size =
      pairs s.a + pairs s.b + pairs s.c + pairs s.v := by
  have hv : s.Valid := by unfold Shape.noise at h; unfold Shape.Valid; omega
  rw [← central_boundary h,Shape.boundary_identity hv,central_of_noise h]
  simp only [Shape.mainTerm,Shape.remainderTerm,Shape.loss,central,pairs,Nat.cast_zero]
  ring

theorem central_price (l : Weights) {s : Shape} (h : s.noise = 0) :
    l.price s.data s.size = (s.size:ℝ)*s.d := by
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := central_boundary h₁
  have hb := central_boundary h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  have he := l.convex s.data s.size 0
  rw [central_boundary h,ha,hb] at he
  linarith [congrArg (· * ((s.size:ℝ)*s.d)) l.total]

def Shape.Small (s : Shape) := s.noise = 0 ∧ s.v ≤ 1 ∧ s.a ≤ 1 ∧ s.b ≤ 1 ∧ s.c ≤ 1

theorem Weights.survivor (l : Weights) {s : Shape} (h : s.Valid)
    (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.Small := by
  have hn := l.centred h hd hbad
  have hh : l.price s.data s.size ≤ s.data.countExp s.size := hbad.trans (min_le_left _ _)
  rw [central_price l hn] at hh
  have hp := central_gap hn
  refine ⟨hn,?_,?_,?_,?_⟩ <;> by_contra! hg <;>
    linarith [pairs_pos hg,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,pairs_nonneg s.v]

end
end HG.KNRS.Tetra.Four

end


-- ===== module Projects.HG.KNRS.DualFrame =====
section

/-! # Independent functionals and vectors evaluating them to the identity -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev RowFrame (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Frame K (Dual K V) 4

theorem dual_rows [FiniteDimensional K V] (f : RowFrame K V) :
    ∃ z : Fin 4 → V, ∀ i j, f.val i (z j) = if i = j then 1 else 0 := by
  let u := Fintype.linearCombination K f.val
  have hu : Function.Injective u := f.property.fintypeLinearCombination_injective
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective
    (K := K) (V := Fin 4 → K) (V' := Dual K V) u (LinearMap.ker_eq_bot.mpr hu)
  let d (i : Fin 4) : Dual K (Dual K V) := (LinearMap.proj i).comp g
  let z (i : Fin 4) := (Module.evalEquiv K V).symm (d i)
  refine ⟨z,fun i j => ?_⟩
  have he : f.val i (z j) = d j (f.val i) :=
    DFunLike.congr_fun ((Module.evalEquiv K V).apply_symm_apply (d j)) (f.val i)
  let w (i k : Fin 4) : K := if i = k then 1 else 0
  have hw : u (w i) = f.val i := by
    change (∑ k, w i k • f.val k) = _
    simp [w,ite_smul]
  rw [he]
  change g (f.val i) j = _
  rw [← hw,show g (u (w i)) = w i from DFunLike.congr_fun hg (w i)]

def rankOne (f : Dual K V) (r : K) : Sym K V :=
  asSym (r • f.smulRight f) ⟨fun x y => by
    change r * (f x * f y) = r * (f y * f x)
    rw [mul_comm (f x)]⟩

theorem rankOne_apply (f : Dual K V) (r : K) (x y : V) :
    (rankOne f r).val x y = r * (f x * f y) := rfl

theorem rankOne_row (f : Dual K V) (r : K) (x : V) :
    (rankOne f r).val x = (r * f x) • f := by
  apply LinearMap.ext
  intro y
  rw [rankOne_apply,← mul_assoc]
  rfl

theorem rankOne_vanish (f : Dual K V) : rankOne f 0 = 0 := by
  apply sym_ext
  intro x y
  rw [rankOne_apply,zero_mul]
  rfl

theorem rankOne_support (f : Dual K V) (r : K) :
    LinearMap.range (rankOne f r).val ≤ Submodule.span K {f} := by
  rintro _ ⟨x,rfl⟩
  rw [rankOne_row]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Increments =====
section

/-! # Independent rank-one contributions with optional zero radii -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Draw (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  RowFrame K V × (Fin 4 → Kˣ)
abbrev Radii := Fin 4 → Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
def mass (r : Radii) := ∑ i, bit (r i)

def chip (w : Draw K V) (r : Radii) (i : Fin 4) : Sym K V :=
  rankOne (w.1.val i) (if r i then (w.2 i : K) else 0)

abbrev line (w : Draw K V) (i : Fin 4) := Submodule.span K {w.1.val i}
abbrev rows (B : Sym K V) := LinearMap.range B.val

variable (w : Draw K V) (r : Radii)

theorem chip_in (i : Fin 4) : rows (chip w r i) ≤ line w i :=
  rankOne_support _ _

theorem row_mem (i : Fin 4) (f : Dual K V) (h : f ∈ line w i) :
    ∃ a : K, a • w.1.val i = f := Submodule.mem_span_singleton.mp h

variable [FiniteDimensional K V]

theorem chip_rank (i : Fin 4) : rk (chip w r i) = bit (r i) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  by_cases hi : r i = true
  · have hr : rows (chip w r i) = line w i := by
      refine le_antisymm (chip_in _ _ _) (Submodule.span_le.mpr ?_)
      rintro f (rfl : f = w.1.val i)
      refine ⟨(↑(w.2 i) : K)⁻¹ • z i,?_⟩
      rw [chip,rankOne_row,map_smul,hz,if_pos hi,if_pos rfl,smul_eq_mul,mul_one,
        mul_inv_cancel₀ (w.2 i).ne_zero,one_smul]
    rw [bit,if_pos hi]
    have he := congrArg (fun W : Submodule K (Dual K V) => finrank K W) hr
    exact he.trans (finrank_span_singleton (w.1.property.ne_zero i))
  · rw [chip,if_neg hi,rankOne_vanish,bit,if_neg hi]
    exact (rk_zero_iff _).mpr rfl

theorem chip_left {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i) ≤ rows (chip w r i - chip w r j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rintro _ ⟨x,rfl⟩
  refine ⟨w.1.val i x • z i,?_⟩
  change (chip w r i).val _ - (chip w r j).val _ = (chip w r i).val x
  simp [chip,rankOne_row,hz,hij.symm,smul_smul,mul_comm (w.1.val i x)]

theorem rows_diff {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i - chip w r j) = rows (chip w r i) ⊔ rows (chip w r j) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show (chip w r i).val x ∈
      rows (chip w r i) from ⟨x,rfl⟩)) (Submodule.mem_sup_right (show (chip w r j).val x ∈
        rows (chip w r j) from ⟨x,rfl⟩))
  refine sup_le (chip_left w r hij) ?_
  rw [← neg_sub]
  change _ ≤ LinearMap.range (-(chip w r j-chip w r i).val)
  rw [LinearMap.range_neg]
  exact chip_left w r hij.symm

theorem line_disjoint {i j : Fin 4} (hij : i ≠ j) : Disjoint (line w i) (line w j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rw [Submodule.disjoint_def]
  intro f hi hj
  obtain ⟨a,rfl⟩ := row_mem w _ _ hi
  obtain ⟨b,he⟩ := row_mem w _ _ hj
  have hh := DFunLike.congr_fun he (z i)
  simp [hz,hij.symm] at hh
  rw [← hh,zero_smul]

theorem rank_diff {i j : Fin 4} (hij : i ≠ j) :
    rk (chip w r i - chip w r j) = bit (r i) + bit (r j) := by
  have hd := (line_disjoint w hij).mono (chip_in w r i) (chip_in w r j)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rows (chip w r i)) (rows (chip w r j))
  rw [hd.eq_bot,finrank_bot,add_zero,← rows_diff w r hij] at he
  rw [← chip_rank w r i,← chip_rank w r j]
  exact he

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Divergence =====
section

/-! # The divergence equations on all 22 vertices -/

namespace HG.KNRS.Tetra
open Finset

def exits (v : Node) := univ.filter (fun s => src s = v)
def enters (v : Node) := univ.filter (fun s => dst s = v)
def firstStep (e : Link) : Step := ⟨e,(0 : Fin (internal e+1))⟩
def lastStep (e : Link) : Step := ⟨e,Fin.last (internal e)⟩

theorem inner_incidence : ∀ (e : Link) (j : Fin (internal e)),
    exits (inner e j) = {⟨e,j.succ⟩} ∧ enters (inner e j) = {⟨e,j.castSucc⟩} := by
  decide +kernel

theorem corner_exits : ∀ v : Corner,
    exits (.inl v) = ![{firstStep 0,firstStep 2,firstStep 4},
      {firstStep 3,firstStep 5}, {firstStep 1}, ∅] v := by decide +kernel

theorem corner_enters : ∀ v : Corner,
    enters (.inl v) = ![∅,{lastStep 0},{lastStep 2,lastStep 5},
      {lastStep 1,lastStep 3,lastStep 4}] v := by decide +kernel

variable {M : Type} [AddCommGroup M]

def divergence (a : Step → M) (x : Node) :=
  (∑ s ∈ exits x, a s) - ∑ s ∈ enters x, a s

def Conserved (a : Step → M) := ∀ x, divergence a x = 0

theorem inner_div (a : Step → M) (e : Link) (j : Fin (internal e)) :
    divergence a (inner e j) = a ⟨e,j.succ⟩ - a ⟨e,j.castSucc⟩ := by
  rw [divergence,(inner_incidence e j).1,(inner_incidence e j).2,sum_singleton,sum_singleton]

def onPath (b : Link → M) (s : Step) := b s.1

theorem Conserved.paths {a : Step → M} (h : Conserved a) :
    a = onPath (fun e => a (firstStep e)) := by
  funext s
  obtain ⟨e,j⟩ := s
  change a ⟨e,j⟩ = a (firstStep e)
  change Fin (internal e + 1) at j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := h (inner e j)
    rw [inner_div,sub_eq_zero] at he
    exact he.trans ih

theorem corner_div (b : Link → M) (v : Corner) :
    divergence (onPath b) (.inl v) =
      ![b 0 + (b 2 + b 4), b 3 + b 5 - b 0, b 1 - (b 2 + b 5), -(b 1 + (b 3 + b 4))] v := by
  have h (i j : Link) : firstStep i = firstStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg firstStep h⟩
  have k (i j : Link) : lastStep i = lastStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg lastStep h⟩
  have f (i : Link) : onPath b (firstStep i) = b i := rfl
  have g (i : Link) : onPath b (lastStep i) = b i := rfl
  rw [divergence,corner_exits,corner_enters]
  fin_cases v <;> norm_num [h,k,f,g,Fin.ext_iff]

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DualFlow =====
section

/-! # Pinned dual potentials are exactly the conserved frequencies -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
variable {M : Type} [AddCommGroup M]

abbrev Potentials (M : Type) := M × M × M

def potential (p : Potentials M) : Corner → M := ![0,p.1,p.2.1,p.2.2]

def oriented (p : Potentials M) : Link → M :=
  ![p.2.1 - p.2.2,-p.1,p.2.2 - p.1,p.2.1,p.1 - p.2.1,-p.2.2]

def flow (p : Potentials M) : Step → M := onPath (oriented p)

theorem oriented_eq (p : Potentials M) (e : Link) :
    oriented p e = potential p (sideA e) - potential p (sideB e) ∨
    oriented p e = -(potential p (sideA e) - potential p (sideB e)) := by
  fin_cases e <;> simp [oriented,potential,sideA,sideB,dual,tail,head,neg_sub]

theorem flow_conserved (p : Potentials M) : Conserved (flow p) := by
  rintro (v|⟨e,j⟩)
  · rw [flow,corner_div]
    fin_cases v <;> simp [oriented]
    abel
  · change divergence (onPath (oriented p)) (inner e j) = 0
    rw [inner_div]
    exact sub_self _

def recoverFlow (a : Step → M) : Potentials M :=
  (-(a (firstStep 1)),a (firstStep 3),-(a (firstStep 5)))

theorem recover_flow (p : Potentials M) : recoverFlow (flow p) = p := by
  simp [recoverFlow,flow,onPath,oriented,firstStep]

theorem flow_recover {a : Step → M} (ha : Conserved a) : flow (recoverFlow a) = a := by
  let b (e : Link) := a (firstStep e)
  have h (v : Corner) := ha (.inl v)
  have hc (v : Corner) : divergence (onPath b) (.inl v) = 0 := by
    rw [← ha.paths]
    exact h v
  have h₀ : b 0 + (b 2 + b 4) = 0 := (corner_div b 0).symm.trans (hc 0)
  have h₁ : b 3 + b 5 - b 0 = 0 := (corner_div b 1).symm.trans (hc 1)
  have h₂ : b 1 - (b 2 + b 5) = 0 := (corner_div b 2).symm.trans (hc 2)
  have he₀ : b 3 - -b 5 = b 0 := by rw [sub_neg_eq_add]; exact sub_eq_zero.mp h₁
  have he₂ : -b 5 - -b 1 = b 2 := by rw [sub_eq_zero.mp h₂]; abel
  have he₄ : -b 1 - b 3 = b 4 := by
    apply sub_eq_zero.mp
    calc
      _ = -(b 0 + (b 2 + b 4)) - (b 3 + b 5 - b 0) - (b 1 - (b 2 + b 5)) := by abel
      _ = 0 := by rw [h₀,h₁,h₂]; simp
  have he : oriented (recoverFlow a) = b := by
    funext e
    fin_cases e
    · exact he₀
    · exact neg_neg _
    · exact he₂
    · rfl
    · exact he₄
    · exact neg_neg _
  exact (congrArg onPath he).trans ha.paths.symm

def flowEquiv : Potentials M ≃ {a : Step → M // Conserved a} where
  toFun p := ⟨flow p,flow_conserved p⟩
  invFun a := recoverFlow a.val
  left_inv := recover_flow
  right_inv a := Subtype.ext (flow_recover a.property)

theorem flow_sum [Fintype M] {R : Type} [AddCommMonoid R] (f : (Step → M) → R) :
    (∑ a, if Conserved a then f a else 0) = ∑ p : Potentials M, f (flow p) := by
  rw [← sum_filter, sum_subtype (p := Conserved) _ (by simp)]
  exact ((flowEquiv (M := M)).sum_comp (fun a => f a.val)).symm

end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.PinnedIncrements =====
section

/-! # The independent increments are uniquely determined by the pinned tuple -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def pin (A : Corner → Sym K V) : Potentials (Sym K V) :=
  (A 1-A 0,A 2-A 0,A 3-A 0)

theorem potential_pin (A : Corner → Sym K V) (i : Corner) :
    potential (pin A) i = A i-A 0 := by
  fin_cases i <;> simp [potential,pin]

theorem pin_diff {A B : Corner → Sym K V} (he : pin A = pin B) (i j : Corner) :
    A i-A j = B i-B j := by
  have h : ∀ i, A i-A 0 = B i-B 0 := fun i => by rw [← potential_pin,he,potential_pin]
  rw [← sub_sub_sub_cancel_right (A i) (A j) (A 0),h,h,sub_sub_sub_cancel_right]

variable [FiniteDimensional K V] {w w' : Draw K V} {r : Radii}

omit [FiniteDimensional K V] in
theorem avoid (i j k : Corner) (hi : i ≠ k) (hj : j ≠ k)
    {z : V} (hz : ∀ l, w.1.val l z = if l = k then 1 else 0)
    {f : Dual K V} (h : f ∈ line w i ⊔ line w j) : f z = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz,hi,hj]

theorem triangle_zero {f : Dual K V}
    (h01 : f ∈ line w 0 ⊔ line w 1) (h02 : f ∈ line w 0 ⊔ line w 2)
    (h12 : f ∈ line w 1 ⊔ line w 2) : f = 0 := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  have h0 := avoid 1 2 0 (by decide) (by decide) (fun i => hz i 0) h12
  have h1 := avoid 0 2 1 (by decide) (by decide) (fun i => hz i 1) h02
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h01
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz] at h0 h1
  rw [h0,h1,zero_smul,zero_smul,zero_add]

theorem pin_chip_injective (he : pin (chip w r) = pin (chip w' r)) :
    chip w r = chip w' r := by
  let D := chip w r 0 - chip w' r 0
  have hd (i : Corner) : D = chip w r i - chip w' r i := by
    unfold D
    have hi := pin_diff he i 0
    calc
      _ = chip w r i - chip w' r i - ((chip w r i - chip w r 0) -
          (chip w' r i - chip w' r 0)) := by abel
      _ = _ := by rw [hi,sub_self,sub_zero]
  have hf (x : V) (i j : Corner) (hij : i ≠ j) : D.val x ∈ line w i ⊔ line w j := by
    have h : rows (chip w r i - chip w r j) ≤ line w i ⊔ line w j := by
      rw [rows_diff w r hij]
      exact sup_le_sup (chip_in w r i) (chip_in w r j)
    have hh : rows (chip w' r i) ≤ line w i ⊔ line w j := by
      rw [pin_diff he i j] at h
      exact (chip_left w' r hij).trans h
    rw [hd i]
    exact Submodule.sub_mem _
      ((chip_in w r i).trans le_sup_left (show (chip w r i).val x ∈ rows (chip w r i) from ⟨x,rfl⟩))
      (hh (show (chip w' r i).val x ∈ rows (chip w' r i) from ⟨x,rfl⟩))
  have h0 : D = 0 := by
    apply Subtype.ext
    exact LinearMap.ext fun x => triangle_zero (hf x 0 1 (by decide))
      (hf x 0 2 (by decide)) (hf x 1 2 (by decide))
  funext i
  exact sub_eq_zero.mp ((hd i).symm.trans h0)

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RankDistances =====
section

/-! # The six distances in dual-edge order -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Distances := Link → ℕ

def dist (A : Potentials (Sym K V)) : Distances := fun e => rk (oriented A e)
def radial (r : Radii) : Distances := fun e => bit (r (sideA e)) + bit (r (sideB e))
def Profile.distances (p : Profile) (D : ℕ) : Distances :=
  ![D-(p.t₁+p.bc),D-p.a,D-(p.t₂+p.ca),D-p.b,D-(p.t₃+p.ab),D-p.c]

def info (A : Potentials (Sym K V)) : Profile := pattern A.1 A.2.1 A.2.2

theorem oriented_rank (A : Potentials (Sym K V)) (e : Link) :
    dist A e = rk (potential A (sideA e) - potential A (sideB e)) := by
  unfold dist
  rcases oriented_eq A e with h|h
  · rw [h]
  · rw [h,rk_neg]

theorem distinct_sides : ∀ e, sideA e ≠ sideB e := by decide +kernel

theorem dist_pin [FiniteDimensional K V] (w : Draw K V) (r : Radii) :
    dist (pin (chip w r)) = radial r := by
  funext e
  rw [oriented_rank,potential_pin,potential_pin,sub_sub_sub_cancel_right]
  exact rank_diff w r (distinct_sides e)

theorem rank_null [FiniteDimensional K V] (A : Sym K V) :
    rk A = finrank K V - nullity A := Nat.eq_sub_of_add_eq (rk_nullity A)

theorem dist_info [Fintype V] (A : Potentials (Sym K V)) :
    dist A = (info A).distances (finrank K V) := by
  have h (B C : Sym K V) :
      rk (B-C) = finrank K V - (excess B C + finrank K ↥(rad B ⊓ rad C)) := by
    rw [rank_null,excess_sum]
  funext e
  fin_cases e
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)
  · exact h _ _
  · exact rank_null _
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)

theorem radial_inj : Function.Injective radial := by
  have h : ∀ r s : Radii, radial r = radial s → r = s := by decide +kernel
  exact fun r s => h r s

theorem radial_mass (r : Radii) : radial r 0 + radial r 1 = mass r := by
  rw [mass,Fin.sum_univ_four]
  change bit (r 2) + bit (r 3) + (bit (r 0) + bit (r 1)) =
    bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
  omega

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FinitePatterns =====
section

/-! # Uniform finite lists of patterns and distances for a fixed dimension -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def decode (D : ℕ) (v : Fin 11 → Fin (D+1)) : Profile :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10⟩

def profiles (D : ℕ) : Finset Profile := univ.image (decode D)
def distances (D : ℕ) : Finset Distances :=
  univ.image (fun v : Link → Fin (D+1) => fun e => (v e).val)

theorem info_mem [Fintype V] (A : Potentials (Sym K V)) :
    info A ∈ profiles (finrank K V) := by
  let D := finrank K V
  let cod (S : Submodule K V) : Fin (D+1) := ⟨finrank K S,Nat.lt_succ_of_le S.finrank_le⟩
  let gap (B C : Sym K V) : Fin (D+1) := ⟨excess B C,Nat.lt_succ_of_le (excess_dim B C)⟩
  let R := rad A.1
  let S := rad A.2.1
  let T := rad A.2.2
  let v : Fin 11 → Fin (D+1) := ![cod (core R S T),cod (hull R S T),cod R,cod S,cod T,
    cod (S ⊓ T),cod (T ⊓ R),cod (R ⊓ S),gap A.2.1 A.2.2,gap A.2.2 A.1,gap A.1 A.2.1]
  exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem dist_mem [FiniteDimensional K V] (A : Potentials (Sym K V)) :
    dist A ∈ distances (finrank K V) := by
  have hr (e : Link) : dist A e ≤ finrank K V := by
    unfold dist
    rw [rank_null]
    exact Nat.sub_le _ _
  exact mem_image.mpr ⟨fun e => ⟨dist A e,Nat.lt_succ_of_le (hr e)⟩,mem_univ _,rfl⟩

theorem radial_mem {D : ℕ} (hd : 2 ≤ D) (r : Radii) : radial r ∈ distances D := by
  have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
  have h (e : Link) : radial r e ≤ D := (Nat.add_le_add (hb _) (hb _)).trans hd
  exact mem_image.mpr ⟨fun e => ⟨radial r e,Nat.lt_succ_of_le (h e)⟩,mem_univ _,rfl⟩

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DistancePrice =====
section

/-! # Price and uniqueness of the surviving rank patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Weights.exponent (l : Weights) (D : ℕ) (k : Distances) : ℝ :=
  (D:ℝ) * (l.a * ((k 0:ℝ)+k 1) + l.b * ((k 2:ℝ)+k 3) + l.c * ((k 4:ℝ)+k 5))

theorem profile_exponent [Fintype V] (l : Weights) (A : Potentials (Sym K V)) :
    l.exponent (finrank K V) (dist A) = l.price (info A) (finrank K V) := by
  rw [dist_info]
  have h (B C : Sym K V) : excess B C + finrank K ↥(rad B ⊓ rad C) ≤ finrank K V := by
    rw [excess_sum]
    exact (LinearMap.ker _).finrank_le
  have h' (B : Sym K V) : nullity B ≤ finrank K V := (LinearMap.ker _).finrank_le
  have he (B C E : Sym K V) :
      ((finrank K V - (excess C E + finrank K ↥(rad C ⊓ rad E)) : ℕ) : ℝ) +
        ((finrank K V - nullity B : ℕ) : ℝ) = (pattern B C E).pairSum (finrank K V) := by
    rw [Nat.cast_sub (h C E),Nat.cast_sub (h' B),Nat.cast_add,Profile.pairSum]
    simp only [pattern]
    ring
  rw [Weights.exponent,Weights.price]
  apply congrArg (fun x => (finrank K V:ℝ)*x)
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · exact congrArg (fun x => l.a * x) (he A.1 A.2.1 A.2.2)
    · exact congrArg (fun x => l.b * x) (he A.2.1 A.2.2 A.1)
  · exact congrArg (fun x => l.c * x) (he A.2.2 A.1 A.2.1)

theorem radial_exponent (l : Weights) (D : ℕ) (r : Radii) :
    l.exponent D (radial r) = ((D*mass r:ℕ) : ℝ) := by
  have h₁ : radial r 2 + radial r 3 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 3) + (bit (r 0) + bit (r 2)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  have h₂ : radial r 4 + radial r 5 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 2) + (bit (r 0) + bit (r 3)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  rw [Weights.exponent,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,radial_mass,h₁,h₂,
    ← add_mul,← add_mul,l.total,one_mul,Nat.cast_mul]

def candidate (D : ℕ) (r : Radii) : Profile :=
  (central (D-mass r) (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))).data

theorem bit_eq {n : ℕ} (h : n ≤ 1) : bit (decide (n = 1)) = n := by
  interval_cases n <;> rfl

theorem central_distances (u : ℕ) (r : Radii) :
    let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
    s.data.distances s.size = radial r := by
  dsimp only
  funext e
  let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
  fin_cases e
  · change s.size - (s.data.t₁ + s.data.bc) = bit (r 2) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.a = bit (r 0) + bit (r 1)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₂ + s.data.ca) = bit (r 1) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.b = bit (r 0) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₃ + s.data.ab) = bit (r 1) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.c = bit (r 0) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega

theorem small_candidate {s : Shape} (h : s.Small) :
    ∃ r : Radii, s.data.distances s.size = radial r ∧ s.data = candidate s.size r := by
  let r : Radii := ![decide (s.v=1),decide (s.a=1),decide (s.b=1),decide (s.c=1)]
  have h0 : bit (r 0) = s.v := bit_eq h.2.1
  have h1 : bit (r 1) = s.a := bit_eq h.2.2.1
  have h2 : bit (r 2) = s.b := bit_eq h.2.2.2.1
  have h3 : bit (r 3) = s.c := bit_eq h.2.2.2.2
  have hc : central s.u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3)) = s := by
    rw [h0,h1,h2,h3,← central_of_noise h.1]
  have hd : s.size - mass r = s.u := by
    rw [mass,Fin.sum_univ_four,h0,h1,h2,h3,Shape.size,Shape.d]
    have hn := h.1
    unfold Shape.noise at hn
    omega
  have he := central_distances s.u r
  dsimp only at he
  rw [hc] at he
  exact ⟨r,he,by rw [candidate,hd,hc]⟩

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.ScaleRecord =====
section

/-! # Recording the scale of each independent functional -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Inactive (r : Radii) := {i : Fin 4 // ¬r i = true}

theorem inactive_count (r : Radii) : Nat.card (Inactive r) = 4 - mass r := by
  unfold Inactive mass bit
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
    Fintype.card_subtype,sum_boole,Nat.cast_id]

def encode (r : Radii) (z : Fin 4 → V) (w : Draw K V) :
    (Fin 4 → K) × (Inactive r → Dual K V) :=
  (fun i => if r i then w.1.val i (z i) else (w.2 i : K),fun i => w.1.val i.val)

theorem recover_row {f g : Dual K V} {a b : Kˣ} {z : V}
    (h : rankOne f (a : K) = rankOne g (b : K))
    (hz : f z = g z) (hn : f z ≠ 0) : f = g ∧ a = b := by
  have he (x : V) := congrArg (fun B : Sym K V => B.val z x) h
  simp only [rankOne_apply] at he
  have hd := he z
  rw [← hz] at hd
  have hc := mul_right_cancel₀ (mul_ne_zero hn hn) hd
  refine ⟨?_,Units.ext hc⟩
  apply LinearMap.ext
  intro x
  have hx := he x
  rw [← hz,← hc] at hx
  exact mul_left_cancel₀ hn (mul_left_cancel₀ a.ne_zero hx)

theorem encode_inj {r : Radii} {w w' : Draw K V} {z : Fin 4 → V}
    (hw : chip w r = chip w' r) (hn : ∀ i, r i = true → w.1.val i (z i) ≠ 0)
    (he : encode r z w = encode r z w') : w = w' := by
  have h (i : Fin 4) : w.1.val i = w'.1.val i ∧ w.2 i = w'.2 i := by
    have hi := congrFun (congrArg Prod.fst he) i
    by_cases hr : r i = true
    · have hc := congrFun hw i
      simp only [chip,hr,if_true] at hc
      simp only [encode,hr,if_true] at hi
      exact recover_row hc hi (hn i hr)
    · simp only [encode,hr] at hi
      exact ⟨congrFun (congrArg Prod.snd he) ⟨i,hr⟩,Units.ext hi⟩
  exact Prod.ext (Subtype.ext (funext fun i => (h i).1)) (funext fun i => (h i).2)

theorem chip_scale {r : Radii} {w w' : Draw K V} {i : Fin 4} {x : V}
    (hw : chip w r = chip w' r) (hi : r i = true) (hx : w'.1.val i x = 1) :
    w.1.val i x ≠ 0 := by
  have he := congrArg (fun A : Sym K V => A.val x x) (congrFun hw i)
  intro hz
  simp [chip,hi,rankOne_apply,hx,hz] at he
  exact (w'.2 i).ne_zero he.symm

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.RadialLower =====
section

/-! # Matching lower bound for each of the sixteen radial patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]
local instance : Fintype (Dual K V) := AtRad.dualEnum

theorem draw_card (h : 4 ≤ (finrank K V)) :
    ((Fintype.card K):ℝ)^((finrank K V)*4) * margin (Fintype.card K) ^ 8 * ((Fintype.card K):ℝ)^4 ≤ Nat.card (Draw K V) := by
  have hd : 4 ≤ finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact h
  have hl := frame_count_lower hd
  rw [Subspace.dual_finrank_eq] at hl
  rw [Draw,Nat.card_prod,Nat.card_fun,Nat.card_units,Nat.card_eq_fintype_card (α := K),
    Nat.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl (by positivity))
  have he : ((Fintype.card K):ℝ)-1 = margin (Fintype.card K) * (Fintype.card K) := by
    rw [margin,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
  rw [he,mul_pow]
  ring

theorem scale_card (r : Radii) :
    Nat.card ((Fin 4 → K) × (Inactive r → Dual K V)) =
      (Fintype.card K)^4 * (Fintype.card K)^((finrank K V)*(4-mass r)) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,inactive_count,
    Module.natCard_eq_pow_finrank (V := Dual K V) (K := K),
    Subspace.dual_finrank_eq,Nat.card_eq_fintype_card (α := K),← pow_mul]

theorem scale_fibre {r : Radii} {X : Type} {w : X → Draw K V} (hi : Function.Injective w)
    (hp : ∀ x y, pin (chip (w x) r) = pin (chip (w y) r)) :
    (Nat.card X : ℝ) ≤ ((Fintype.card K):ℝ)^4 * ((Fintype.card K):ℝ)^((finrank K V)*(4-mass r)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp; positivity
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨z,hz⟩ := dual_rows (w o).1
    let f (x : X) := encode r z (w x)
    have hf : Function.Injective f := by
      intro x y he
      apply hi
      refine encode_inj (pin_chip_injective (hp x y)) ?_ he
      intro i hri
      exact chip_scale (pin_chip_injective (hp x o)) hri (by simp [hz])
    have hu := Nat.card_le_card_of_injective f hf
    rw [scale_card] at hu
    exact_mod_cast hu

abbrev Matches (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : Distances) :=
  {A : Potentials (Sym K V) // dist A = k}

theorem radial_count_lower (h : 4 ≤ (finrank K V)) (r : Radii) :
    ((Fintype.card K):ℝ)^((finrank K V)*mass r) * margin (Fintype.card K) ^ 8 ≤ Nat.card (Matches K V (radial r)) := by
  let f (w : Draw K V) : Matches K V (radial r) := ⟨pin (chip w r),dist_pin w r⟩
  have he (b : Matches K V (radial r)) (x y : {x // f x = b}) :
      pin (chip x.val r) = pin (chip y.val r) := by
    have hu := congrArg Subtype.val (x.property.trans y.property.symm)
    exact hu
  have hf := fibre_card_le f (fun b => scale_fibre Subtype.val_injective (he b))
  have hm : mass r ≤ 4 := by
    rw [← radial_mass]
    have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
    unfold radial
    exact Nat.add_le_add (Nat.add_le_add (hb _) (hb _)) (Nat.add_le_add (hb _) (hb _))
  have hs := (draw_card h).trans hf
  rw [show (finrank K V)*4 = (finrank K V)*mass r + (finrank K V)*(4-mass r) by rw [← Nat.mul_add,Nat.add_sub_of_le hm],
    pow_add] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((Fintype.card K):ℝ)^4 * ((Fintype.card K):ℝ)^((finrank K V)*(4-mass r)))
  exact le_trans (le_of_eq (by ring)) hs

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.PatternEnvelope =====
section

/-! # A finite envelope for each weighted distance class -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def eligible (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : Prop :=
  Feasible p D ∧ p.distances D = k ∧ l.price p D = l.exponent D k

def entry (l : Weights) (D : ℕ) (k : Distances) (p : Profile) (q : ℕ) : ℝ :=
  if eligible l D k p then budget q (10*D) (p.best D - l.exponent D k) else 0

def cover (l : Weights) (D : ℕ) (k : Distances) (q : ℕ) : ℝ :=
  ∑ p : ↥(profiles D), entry l D k p q

variable [Fintype K] [Fintype V]

def weighted (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (k : Distances) : ℝ :=
  (Nat.card (Matches K V k) : ℝ) / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)

def record {k : Distances} (x : Matches K V k) : ↥(profiles (finrank K V)) :=
  ⟨info x.val, info_mem x.val⟩

theorem class_upper (k : Distances) (p : ↥(profiles (finrank K V))) :
    AtMost (Fintype.card K) {x : Matches K V k // record x = p} (10*(finrank K V)) (p.val.best (finrank K V)) := by
  let X := {x : Matches K V k // record x = p}
  let L : Batch K V p.val X := {
    a x := x.val.val.1
    b x := x.val.val.2.1
    c x := x.val.val.2.2
    inj := fun x y h₁ h₂ h₃ => Subtype.ext (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))
    pat := fun x => congrArg Subtype.val x.property }
  exact L.best_upper

theorem entry_upper (l : Weights) (k : Distances) (p : ↥(profiles (finrank K V))) :
    (Nat.card {x : Matches K V k // record x = p} : ℝ) / ((Fintype.card K):ℝ)^(l.exponent (finrank K V) k) ≤
      entry l (finrank K V) k p (Fintype.card K) := by
  rw [entry]
  split
  · have hu := class_upper (K := K) k p
    have hq : 0 < ((Fintype.card K):ℝ) := by positivity
    refine (div_le_div_of_nonneg_right hu (Real.rpow_nonneg hq.le _)).trans ?_
    rw [budget,budget,Real.rpow_sub hq,div_right_comm]
  · rename_i h
    haveI : IsEmpty {x : Matches K V k // record x = p} := by
      constructor
      intro x
      apply h
      have hr : info x.val.val = p.val := congrArg Subtype.val x.property
      rw [eligible,← hr]
      exact ⟨pattern_feasible _ _ _, (dist_info x.val.val).symm.trans x.val.property,
        (profile_exponent l x.val.val).symm.trans (congrArg (l.exponent (finrank K V)) x.val.property)⟩
    simp

theorem weighted_upper (l : Weights) (k : Distances) :
    weighted K V l k ≤ cover l (finrank K V) k (Fintype.card K) := by
  rw [weighted,cover,← Nat.card_congr (Equiv.sigmaFiberEquiv (record (K := K) (V := V)
    (k := k))),Nat.card_sigma,Nat.cast_sum,sum_div]
  exact sum_le_sum fun p _ => entry_upper l k p

theorem weighted_lower (l : Weights) (h : 4 ≤ (finrank K V)) (r : Radii) :
    margin (Fintype.card K) ^ 8 ≤ weighted K V l (radial r) := by
  rw [weighted,radial_exponent,Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact radial_count_lower h r

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.LeadingPatterns =====
section

/-! # At most one leading pattern at each six-tuple of distances -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

namespace Four
variable {l : Weights} {D : ℕ} {p : Profile} {k : Distances}

theorem eligible.leading (h : eligible l D k p) (hd : l.threshold < D)
    (he : l.exponent D k ≤ p.best D) :
    p.best D = l.exponent D k ∧ ∃ r : Radii, k = radial r ∧ p = candidate D r := by
  let s := p.shape D
  have hs : s.size = D := h.1.size_eq
  have hp : s.data = p := h.1.data_eq
  have hv : s.Valid := h.1.valid
  have hb : s.Small := l.survivor hv (by rwa [hs]) (by rw [hs,hp,h.2.2]; exact he)
  obtain ⟨r,hk,hr⟩ := small_candidate hb
  rw [hp,hs,h.2.1] at hk
  rw [hp,hs] at hr
  refine ⟨le_antisymm ((min_le_left _ _).trans ?_) he,r,hk,hr⟩
  have hu : s.data.countExp s.size ≤ l.price s.data s.size := by
    rw [central_price l hb.1]
    linarith [central_gap hb.1,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,
      pairs_nonneg s.v]
  rwa [hp,hs,h.2.2] at hu

def leading (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : ℝ :=
  if eligible l D k p ∧ l.exponent D k ≤ p.best D then 1 else 0

def expected (k : Distances) : ℝ := if ∃ r : Radii, k = radial r then 1 else 0

theorem leading_sum (hd : l.threshold < D) (k : Distances) :
    ∑ p : ↥(profiles D), leading l D k p.val ≤ expected k := by
  unfold leading expected
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h
    let P (p : ↥(profiles D)) := eligible l D (radial r) p.val ∧
      l.exponent D (radial r) ≤ p.val.best D
    have hu (p : ↥(profiles D)) (hp : P p) : p.val = candidate D r := by
      obtain ⟨_,s,hs,he⟩ := hp.1.leading hd hp.2
      rw [radial_inj hs]
      exact he
    rw [sum_boole]
    exact_mod_cast card_le_one.mpr (fun p hp q hq => Subtype.ext
      ((hu p (mem_filter.mp hp).2).trans (hu q (mem_filter.mp hq).2).symm))
  · rename_i h
    apply le_of_eq
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨hp,he⟩
    obtain ⟨_,r,hr,_⟩ := hp.leading hd he
    exact h ⟨r,hr⟩

open Filter Topology
variable {ι : Type} {f : Filter ι} {q : ι → ℕ}

theorem entry_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) (p : Profile) :
    Tendsto (fun i => entry l D k p (q i)) f (𝓝 (leading l D k p)) := by
  have hm : Tendsto (fun i => margin (q i)^(10*D)) f (𝓝 1) := by
    first | (simpa only [one_pow] using (margin_limit hq).pow (10*D)) | (exact (margin_limit hq).pow (10*D)) | (have h__ := ((margin_limit hq).pow (10*D)); simp only [one_pow] at h__ ⊢; exact h__) | (have h__ := ((margin_limit hq).pow (10*D)); simp only [one_pow] at h__; exact h__)
  by_cases h : eligible l D k p
  · by_cases he : l.exponent D k ≤ p.best D
    · have hb := (h.leading hd he).1
      simp only [entry,leading,h,true_and,budget,hb,sub_self,Real.rpow_zero,
        le_refl,if_true,one_div]
      first | (simpa only [inv_one] using hm.inv₀ one_ne_zero) | (exact hm.inv₀ one_ne_zero) | (have h__ := (hm.inv₀ one_ne_zero); simp only [inv_one] at h__ ⊢; exact h__) | (have h__ := (hm.inv₀ one_ne_zero); simp only [inv_one] at h__; exact h__)
    · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr (lt_of_not_ge he))).comp hq
      first | (simpa only [entry,leading,if_pos h,if_neg (show ¬(eligible l D k p ∧ l.exponent D k ≤ p.best D) from fun hu => he hu.2),budget,Function.comp_def, neg_sub,zero_div] using ht.div hm one_ne_zero) | (exact ht.div hm one_ne_zero) | (have h__ := (ht.div hm one_ne_zero); simp only [entry,leading,if_pos h,if_neg (show ¬(eligible l D k p ∧ l.exponent D k ≤ p.best D) from fun hu => he hu.2),budget,Function.comp_def, neg_sub,zero_div] at h__ ⊢; exact h__) | (have h__ := (ht.div hm one_ne_zero); simp only [entry,leading,if_pos h,if_neg (show ¬(eligible l D k p ∧ l.exponent D k ≤ p.best D) from fun hu => he hu.2),budget,Function.comp_def, neg_sub,zero_div] at h__; exact h__)
  · simp only [entry,leading,h,false_and,if_false]
    exact tendsto_const_nhds

theorem cover_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => max (cover l D k (q i)) (expected k)) f (𝓝 (expected k)) := by
  have hl : Tendsto (fun i => cover l D k (q i)) f
      (𝓝 (∑ p : ↥(profiles D), leading l D k p.val)) :=
    tendsto_finsetSum _ fun p _ => entry_limit hd hq k p.val
  first | (simpa only [max_eq_right (leading_sum hd k)] using hl.max (tendsto_const_nhds (x := expected k))) | (exact hl.max (tendsto_const_nhds (x := expected k))) | (have h__ := (hl.max (tendsto_const_nhds (x := expected k))); simp only [max_eq_right (leading_sum hd k)] at h__ ⊢; exact h__) | (have h__ := (hl.max (tendsto_const_nhds (x := expected k))); simp only [max_eq_right (leading_sum hd k)] at h__; exact h__)

theorem weighted_limit (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    (hdim : ∀ i, Module.finrank (F i) (W i) = D) (hD : 4 ≤ D) (hd : l.threshold < D)
    (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => weighted (F i) (W i) l k) f (𝓝 (expected k)) := by
  have hlo := ((margin_limit hq).pow 8).const_mul (expected k)
  rw [one_pow,mul_one] at hlo
  refine hlo.squeeze (cover_limit hd hq k) (fun i => ?_) (fun i => ?_)
  · rw [expected]
    split
    · rename_i h
      obtain ⟨r,rfl⟩ := h
      beta_reduce
      rw [one_mul]
      exact weighted_lower l (by rwa [hdim]) r
    · beta_reduce
      rw [zero_mul,weighted]
      positivity
  · apply le_max_of_le_left
    rw [← hdim i]
    exact weighted_upper l k

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Expansion =====
section

/-! # Expanding the six face products and integrating the random labels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev PairState := Setting × Setting

def facial (w : Step → PairState) (v : Corner) :=
  ∏ s : Step, if s.1 ∈ boundary v then pairSignal (w s) else 1
def faceProduct (w : Step → PairState) := ∏ v : Corner, (1 + facial w v)

def placement (w : Step → Link → PairState) (v : Corner) (s : Mask) :=
  ∏ γ ∈ s, facial (fun a => w a γ) v

theorem pick_masks (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ v, placement w v (β v) := by
  unfold faceProduct
  rw [prod_comm,← Fintype.prod_sum (placement w)]
  apply prod_congr rfl
  intro v _
  rw [prod_one_add,powerset_univ]
  rfl

theorem placement_prod (w : Step → Link → PairState) (v : Corner) (s : Mask) :
    placement w v s = ∏ a : Step, if a.1 ∈ boundary v then maskValue (w a) s else 1 := by
  unfold placement facial
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  by_cases h : a.1 ∈ boundary v <;> simp [h,maskValue]

theorem boundary_prod (e : Link) (g : Corner → ℝ) :
    (∏ v, if e ∈ boundary v then g v else 1) = g (sideA e) * g (sideB e) := by
  have h (v : Corner) : (if e ∈ boundary v then g v else 1) =
      (if v = sideA e then g v else 1) * (if v = sideB e then g v else 1) := by
    have he : sideA e ≠ sideB e := port_distinct _
    simp only [sides]
    split_ifs <;> simp_all
  simp only [h,prod_mul_distrib]
  simp

theorem expansion (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ s : Step, maskValue (w s) (β (sideA s.1)) *
        maskValue (w s) (β (sideB s.1)) := by
  rw [pick_masks]
  apply sum_congr rfl
  intro β _
  simp_rw [placement_prod]
  rw [prod_comm]
  exact prod_congr rfl fun s _ => boundary_prod s.1 (fun v => maskValue (w s) (β v))

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assignmentWeight (f : Node → Atom F) (u : Step → ChoicePair F) :=
  ∏ s, edgeWeight P ρ (f (src s)) (f (dst s)) (u s)

def observed (u : Step → ChoicePair F) (γ : Link) (s : Step) := word (u s) γ

theorem integrated_expansion (f : Node → Atom F) :
    (∑ u, assignmentWeight P ρ f u * ∏ γ, faceProduct (observed u γ)) =
      ∑ β : Pattern, ∏ s, weightFactor P ρ f β s := by
  have he (u : Step → ChoicePair F) := expansion (fun s => word (u s))
  unfold observed
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  unfold weightFactor edgeMoment
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [prod_mul_distrib]
  rfl

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FourPoint =====
section

/-! # The four-point limit for arbitrary real edge markers, including zero -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]

def monomial (w : Link → ℝ) (k : Distances) : ℝ := ∏ e, w e ^ k e

def rankSum (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (w : Link → ℝ) : ℝ :=
  ∑ A : Potentials (Sym K V), monomial w (dist A) /
    (Fintype.card K : ℝ)^(l.exponent (finrank K V) (dist A))

theorem rankSum_eq (l : Weights) (w : Link → ℝ) :
    rankSum K V l w = ∑ k ∈ distances (finrank K V), monomial w k * weighted K V l k := by
  let c (k : Distances) := monomial w k / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)
  have hf (k : Distances) : monomial w k * weighted K V l k =
      ∑ A : Potentials (Sym K V), if dist A = k then c k else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,weighted,Matches,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    unfold c
    ring
  simp_rw [hf]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by simp only [sum_ite_eq,if_pos (dist_mem A),c]

theorem radial_expansion (w : Link → ℝ) :
    ∑ r : Radii, monomial w (radial r) = ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  let g (v : Corner) (b : Bool) := ∏ e : Link, if e ∈ boundary v then w e ^ bit b else 1
  have hg (v : Corner) : 1 + ∏ e ∈ boundary v, w e = ∑ b : Bool, g v b := by
    simp [g,bit,add_comm]
  simp_rw [hg]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  unfold g
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [boundary_prod e (fun v => w e ^ bit (r v)),← pow_add]
  rfl

theorem expected_sum {D : ℕ} (hd : 2 ≤ D) (w : Link → ℝ) :
    ∑ k ∈ distances D, monomial w k * expected k =
      ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  simp only [expected,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,← radial_expansion]
  symm
  apply sum_bij (fun r _ => radial r)
  · exact fun r _ => mem_filter.mpr ⟨radial_mem hd r,r,rfl⟩
  · exact fun _ _ _ _ h => radial_inj h
  · intro k hk
    obtain ⟨r,hr⟩ := (mem_filter.mp hk).2
    exact ⟨r,mem_univ _,hr.symm⟩
  · exact fun _ _ => rfl

open Filter Topology

theorem four_point {ι : Type} {f : Filter ι} (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    {l : Weights} {D : ℕ} (hdim : ∀ i, finrank (F i) (W i) = D) (hD : 4 ≤ D)
    (hd : l.threshold < D) (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop)
    (w : Link → ℝ) :
    Tendsto (fun i => rankSum (F i) (W i) l w) f
      (𝓝 (∏ v : Corner, (1 + ∏ e ∈ boundary v, w e))) := by
  simp_rw [rankSum_eq,hdim]
  rw [← expected_sum (D := D) (by omega) w]
  exact tendsto_finsetSum _ fun k _ => (weighted_limit F W hdim hD hd hq k).const_mul _

end Four
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DiagonalRank =====
section

/-! # Counting nonzero entries of an orthogonal diagonal -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V] {ι : Type} [Fintype ι]
  {b : Basis ι K V} {B : Sym K V}

theorem coordinate_count (a : ι → K) :
    (∑ x : ι → K, if ∀ i, x i * a i = 0 then 1 else 0 : ℕ) =
      Fintype.card K ^ #{i | a i = 0} := by
  have h (i : ι) : (∑ x : K, if x * a i = 0 then 1 else 0 : ℕ) =
      if a i = 0 then Fintype.card K else 1 := by
    by_cases hi : a i = 0 <;> simp [mul_eq_zero,hi]
  calc
    _ = ∏ i : ι, ∑ x : K, if x * a i = 0 then (1:ℕ) else 0 := by
      rw [Fintype.prod_sum (fun i x => if x * a i = 0 then (1:ℕ) else 0)]
      simp only [prod_boole,mem_univ,forall_const]
    _ = _ := by simp_rw [h]; rw [← prod_filter,prod_const]

theorem diagonal_nullity (hb : B.val.IsOrthoᵢ b) :
    finrank K (LinearMap.ker B.val) = #{i | B.val (b i) (b i) = 0} := by
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := K))
  letI : Fintype (LinearMap.ker B.val) := Fintype.ofFinite _
  calc
    _ = Fintype.card (LinearMap.ker B.val) := Module.card_eq_pow_finrank.symm
    _ = ∑ x : V, if x ∈ LinearMap.ker B.val then (1:ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
      exact Fintype.card_subtype (fun x => x ∈ LinearMap.ker B.val)
    _ = ∑ x : ι → K, if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0 := by
      rw [← Equiv.sum_comp b.equivFun.toEquiv
        (fun x => if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0)]
      simp only [diagonal_ker hb,LinearEquiv.coe_toEquiv]
      try (apply sum_congr rfl
           intro x _
           split <;> simp_all only)
    _ = _ := coordinate_count (fun i => B.val (b i) (b i))

theorem diagonal_rank (hb : B.val.IsOrthoᵢ b) :
    #{i | B.val (b i) (b i) ≠ 0} = rk B := by
  have h := rk_nullity B
  rw [diagonal_nullity hb, finrank_eq_card_basis b] at h
  have ht := card_filter_add_card_filter_not (s := univ) (fun i => B.val (b i) (b i) = 0)
  rw [card_univ] at ht
  exact Nat.add_left_cancel (ht.trans ((Nat.add_comm _ _).trans h).symm)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.ScalarSums =====
section

/-! # A pair of scalar quadratic sums, for either sign

Pair the phases with their negatives, so no choice of square root or sign
of a Gauss sum is needed. A nonsquare twist reverses precisely one factor.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def quadSum (ψ : AddChar K ℂ) (a : K) := ∑ x : K, ψ (a * x^2)

theorem square_fibres (hK : ringChar K ≠ 2) (f : K → ℂ) :
    (∑ x : K, f (x^2)) = ∑ z, ((quadraticChar K z : ℂ) + 1) * f z := by
  calc
    _ = ∑ x : K, ∑ z, if x^2 = z then f z else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      congr 1
      have h := congrArg (fun n : ℤ => (n:ℂ)) (quadraticChar_card_sqrts hK z)
      first | (simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Set.toFinset_setOf] using h) | (exact h) | (have h__ := (h); simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Set.toFinset_setOf] at h__ ⊢; exact h__) | (have h__ := (h); simp only [Int.cast_natCast,Int.cast_add,Int.cast_one,Set.toFinset_setOf] at h__; exact h__)

theorem scaled_cancel (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {a : K} (ha : a ≠ 0) :
    ∑ x, ψ (a*x) = 0 := by
  rw [show (∑ x, ψ (a*x)) = ∑ x, ψ x from
    Equiv.sum_comp (Equiv.mulLeft₀ a ha) ψ,AddChar.sum_eq_ite,if_neg hψ]

theorem nonsquare_twist (hK : ringChar K ≠ 2) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {u : K} (hu : quadraticChar K u = -1) {a : K} (ha : a ≠ 0) :
    quadSum ψ (a*u) = -quadSum ψ a := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have h := square_fibres hK (fun z => ψ (a*u*z))
  have k := square_fibres hK (fun z => ψ (a*z))
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu0)
    (fun z => ((quadraticChar K z : ℂ) + 1) * ψ (a*z))] at k
  apply eq_neg_of_add_eq_zero_left
  unfold quadSum
  rw [h,k,← sum_add_distrib]
  calc
    _ = ∑ z, (2:ℂ) * ψ (a*u*z) := by
      apply sum_congr rfl
      intro z _
      change _ + (((quadraticChar K (u*z)) : ℂ) + 1) * ψ (a*(u*z)) = _
      rw [map_mul (quadraticChar K) u z,hu,Int.cast_mul,Int.cast_neg,Int.cast_one,← mul_assoc a u z]
      ring
    _ = 0 := by rw [← mul_sum,scaled_cancel ψ hψ (mul_ne_zero ha hu0),mul_zero]

def plusMinus (h2 : (2:K) ≠ 0) : (K × K) ≃ (K × K) where
  toFun x := (x.1+x.2,x.1-x.2)
  invFun x := ((x.1+x.2)/2,(x.1-x.2)/2)
  left_inv x := by ext <;> dsimp <;> field_simp <;> ring
  right_inv x := by ext <;> dsimp <;> field_simp <;> ring

theorem opposite_product (h2 : (2:K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a) = Fintype.card K := by
  let f (z : K × K) := ψ (a*z.1*z.2)
  have he : quadSum ψ a * quadSum ψ (-a) = ∑ p, f p := by
    rw [← Equiv.sum_comp (plusMinus h2) f,Fintype.sum_prod_type]
    unfold quadSum
    rw [Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← AddChar.map_add_eq_mul]
    change ψ _ = ψ (a*(x+y)*(x-y))
    congr 1
    ring
  rw [he,Fintype.sum_prod_type,sum_eq_single (0:K)]
  · simp [f]
  · intro x _ hx
    exact scaled_cancel ψ hψ (mul_ne_zero ha hx)
  · simp

theorem twisted_product (h2 : (2:K) ≠ 0) (hK : ringChar K ≠ 2)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {u : K} (hu : quadraticChar K u = -1)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a*u) = -(Fintype.card K : ℂ) := by
  rw [nonsquare_twist hK ψ hψ hu (neg_ne_zero.mpr ha), mul_neg,
    opposite_product h2 ψ hψ ha]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DrawLaw =====
section

/-! # Uniform finite draws on a character group -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {M X Y : Type} [AddCommGroup M] [Fintype M]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def drawLaw (f : X → Spatial M) : Law M where
  weight z := (Fintype.card X : ℝ)⁻¹ * ∑ x, if f x = z then (1:ℝ) else 0
  nonneg _ := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by split <;> simp)
  total := by
    rw [← mul_sum,sum_comm]
    simp [Fintype.card_ne_zero]

theorem drawLaw_coef (f : X → Spatial M) (m : M) :
    coef (drawLaw f) m = (Fintype.card X : ℂ)⁻¹ * ∑ x, f x m := by
  simp only [coef,drawLaw,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum,apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_zero,Complex.ofReal_one,
    mul_assoc,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem drawLaw_add (f : X → Spatial M) (g : Y → Spatial M) (m : M) :
    coef (drawLaw (fun p : X × Y => f p.1 + g p.2)) m =
      coef (drawLaw f) m * coef (drawLaw g) m := by
  simp only [drawLaw_coef,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
    Fintype.sum_prod_type,AddChar.add_apply,← mul_sum,← sum_mul]
  ring

theorem drawLaw_replicate (f : X → Spatial M) (m : M) (n : ℕ) :
    coef (drawLaw (fun xs : Fin n → X => ∑ i, f (xs i))) m =
      coef (drawLaw f) m ^ n := by
  simp only [drawLaw_coef,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,
    AddChar.sum_apply, mul_pow]
  congr 1
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => f x m),prod_const,card_univ,
    Fintype.card_fin]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.QuadraticPair =====
section

/-! # Signed quadratic increments on the dual of the symmetric frequency space

Use two independent uniform vectors for each pair. The first pair can be
twisted by a nonsquare. This gives the required sign in every rank, without
a congruence restriction modulo four on the odd characteristic.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

structure Phase (K : Type) [Field K] [Fintype K] where
  odd : (2 : K) ≠ 0
  ψ : AddChar K ℂ
  nontrivial : ψ ≠ 0
  u : K
  twist : quadraticChar K u = -1

omit [Fintype K] in
theorem phase_sum {ι : Type} (s : Finset ι) (f : ι → K) (ψ : AddChar K ℂ) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

namespace Phase

theorem exists_of_odd (h2 : (2 : K) ≠ 0) : Nonempty (Phase K) := by
  have hK : ringChar K ≠ 2 := by
    intro h
    have hz := CharP.cast_eq_zero K (ringChar K)
    rw [h, Nat.cast_ofNat] at hz
    exact h2 hz
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one hK
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := K))
  exact ⟨h2,ψ,fun h => hψ (by rw [h]; rfl),u,hu⟩

variable (φ : Phase K)

def scale (σ : Bool) : K := if σ then -φ.u else -1

theorem scalar (σ : Bool) (a : K) :
    quadSum φ.ψ a * quadSum φ.ψ (a * φ.scale σ) =
      (Fintype.card K : ℂ)^2 *
        (if a ≠ 0 then (sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹ else 1) := by
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases ha : a = 0
  · simp [ha,quadSum,pow_two]
  rw [if_pos ha]
  cases σ
  · simp only [scale,Bool.false_eq_true,if_false,mul_neg_one,sign,Complex.ofReal_one,
      opposite_product φ.odd φ.ψ φ.nontrivial ha]
    field_simp
  · have hK : ringChar K ≠ 2 := fun h => φ.odd
      (by simpa only [h,Nat.cast_ofNat] using CharP.cast_eq_zero K (ringChar K))
    rw [show a * φ.scale true = -a * φ.u by simp [scale],
      twisted_product φ.odd hK φ.ψ φ.nontrivial φ.twist ha]
    simp only [sign,if_true,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp

theorem factor {ι : Type} [Fintype ι] (B : Sym K V) {b : Basis ι K V}
    (hb : B.val.IsOrthoᵢ b) (c : K) :
    (∑ x : V, φ.ψ (B.val x x * c)) = ∏ i, quadSum φ.ψ (B.val (b i) (b i) * c) := by
  unfold quadSum
  rw [Fintype.prod_sum (fun i x => φ.ψ (B.val (b i) (b i) * c * x^2))]
  refine Fintype.sum_equiv b.equivFun.toEquiv _ _ ?_
  intro x
  rw [diagonal_form hb, sum_mul, phase_sum]
  apply prod_congr rfl
  intro i _
  rw [mul_right_comm,LinearEquiv.coe_toEquiv]

def pair (σ : Bool) (z : V × V) : Spatial (Sym K V) where
  toFun B := φ.ψ (B.val z.1 z.1 + B.val z.2 z.2 * φ.scale σ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro A B
    rw [← AddChar.map_add_eq_mul]
    apply congrArg φ.ψ
    simp only [AddSubgroup.coe_add,LinearMap.add_apply]
    ring

theorem pair_coef (σ : Bool) (B : Sym K V) :
    coef (drawLaw (φ.pair σ)) B =
      ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
  letI : Invertible (2:K) := invertibleOfNonzero φ.odd
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 (symmetric B))
  have h1 := φ.factor B hb 1
  simp only [mul_one] at h1
  have he : (∑ z : V × V, φ.pair σ z B) =
      (Fintype.card V : ℂ)^2 * ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
    rw [Fintype.sum_prod_type]
    simp only [pair,AddChar.coe_mk,AddChar.map_add_eq_mul,← mul_sum,← sum_mul]
    rw [h1, φ.factor B hb,← prod_mul_distrib]
    simp_rw [φ.scalar]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← prod_filter,
      prod_const,diagonal_rank hb,Module.card_eq_pow_finrank (K := K) (V := V),
      Nat.cast_pow,← pow_mul,← pow_mul,mul_comm 2]
  rw [drawLaw_coef,he,Fintype.card_prod,Nat.cast_mul,← pow_two,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)),one_mul]

end Phase
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.DensityExpansion =====
section

/-! # Exact finite density expansion before passing to the field-size limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (L : Half X)

def sampleProduct (w : Step → PairState) (x : Node → X) :=
  ∏ s : Step, L.joint (w s) (x (src s)) (x (dst s))

def Half.test (w : Step → PairState) :=
  ∑ x : Node → X, L.μ.assignmentMass x * sampleProduct L w x

theorem coordinate_test (w : Link → Step → PairState) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x *
      ∏ γ, sampleProduct L (w γ) (fun v => x v γ)) = ∏ γ, L.test (w γ) := by
  unfold Half.test
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Node) (_ : Link) => X))
  intro x
  rw [prod_mul_distrib]
  change _ = (∏ γ, L.μ.assignmentMass (fun v => x v γ)) *
    ∏ γ, sampleProduct L (w γ) (fun v => x v γ)
  have he : L.coords.assignmentMass x = ∏ γ, L.μ.assignmentMass (fun v => x v γ) := by
    simp only [FiniteProbability.assignmentMass,Half.coords_weight]
    exact prod_comm
  rw [he]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def pathProduct (f : Node → Atom F) (x : Node → Link → X) :=
  ∏ s : Step, assembled L P ρ F (f (src s), x (src s)) (f (dst s), x (dst s))

theorem path_expansion (f : Node → Atom F) (x : Node → Link → X) :
    pathProduct L P ρ f x =
      ∑ u, assignmentWeight P ρ f u *
        ∏ γ, sampleProduct L (observed u γ) (fun v => x v γ) := by
  unfold pathProduct
  simp_rw [assembled_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib]
  apply congrArg (assignmentWeight P ρ f u * ·)
  rw [prod_comm]
  rfl

theorem integrated_path (f : Node → Atom F) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x) =
    ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  simp_rw [path_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← coordinate_test L (observed u),mul_sum]
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem density_types :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x := by
  unfold finiteDensity
  let Y := (Node → Atom F) × (Node → Link → X)
  let A (y : Y) := (typeLaw P ρ).assignmentMass y.1 *
      (L.coords.assignmentMass y.2 * pathProduct L P ρ y.1 y.2)
  trans ∑ y : Y, A y
  · apply Finset.sum_equiv (Equiv.arrowProdEquivProdArrow Node
      (fun _ => Atom F) (fun _ => Link → X))
    · intro x
      simp only [mem_univ]
    intro x _
    rw [edge_prod]
    simp only [A,mainLaw,FiniteProbability.assignmentMass_prod,Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_mk, mul_assoc, pathProduct,edge,SymmetricKernel.edgeValue_mk]
  · rw [Fintype.sum_prod_type]
    simp only [A,mul_sum]

theorem density_expansion :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  rw [density_types]
  simp_rw [integrated_path]

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.CharacterBalance =====
section

/-! # Averaging a frequency assignment tests conservation at every vertex -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

omit [Fintype M] in
theorem char_sum {I : Type} (χ : Spatial M) (f : I → M) (s : Finset I) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

omit [Fintype M] in
theorem char_div (a : Step → M) (v : Node) (χ : Spatial M) :
    χ (divergence a v) =
      (∏ s, if src s = v then χ (a s) else 1) *
      (∏ s, if dst s = v then χ (-(a s)) else 1) := by
  rw [divergence,sub_eq_add_neg,← sum_neg_distrib,AddChar.map_add_eq_mul,char_sum,char_sum]
  simp only [exits,enters,prod_filter]

omit [Fintype M] in
theorem collect_nodes (a : Step → M) (x : Node → Spatial M) :
    (∏ s, x (src s) (a s) * x (dst s) (-(a s))) =
      ∏ v, x v (divergence a v) := by
  simp only [char_div,prod_mul_distrib]
  congr 1
  · conv_rhs => rw [prod_comm]
    simp
  · conv_rhs => rw [prod_comm]
    simp

theorem character_mean (m : M) :
    ∑ χ : Spatial M, (uniform.weight χ : ℂ) * χ m = if m = 0 then 1 else 0 :=
  coef_uniform _

theorem average_nodes (a : Step → M) :
    (∑ x : Node → Spatial M, (uniform.assignmentMass x : ℂ) *
      ∏ s, x (src s) (a s) * x (dst s) (-(a s))) = if Conserved a then 1 else 0 := by
  simp only [collect_nodes,assignmentMass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (χ : Spatial M) => (uniform.weight χ : ℂ) * χ (divergence a v))]
  simp only [character_mean]
  by_cases h : Conserved a
  · rw [if_pos h]
    exact prod_eq_one fun v _ => if_pos (h v)
  · rw [if_neg h]
    unfold Conserved at h
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ v) (if_neg hv)

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.FourierTest =====
section

/-! # The exact pinned frequency sum for all choices of the two half laws -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

variable (μ : Bool → Law M) (w : Step → PairState)

def spectrum (d : PairState) (m : M) : ℂ :=
  coef (walkLaw μ d.1) m * coef (walkLaw μ d.2) (-m)

theorem walk_product (x : Node → Spatial M) :
    (sampleProduct (walkHalf μ) w x : ℂ) =
      ∑ a : Step → M, (∏ s, spectrum μ (w s) (a s)) *
        ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
  simp only [sampleProduct,Complex.ofReal_prod,Half.joint,walkHalf,overlap_fourier]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  rfl

theorem test_frequency_sum :
    ((walkHalf μ).test w : ℂ) = ∑ a : Step → M,
      if Conserved a then ∏ s, spectrum μ (w s) (a s) else 0 := by
  rw [Half.test,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,walk_product,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∏ s, spectrum μ (w s) (a s)) * ∑ x : Node → Spatial M,
        (uniform.assignmentMass x : ℂ) * ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      exact mul_left_comm _ _ _
    _ = _ := by rw [average_nodes]; split <;> simp

theorem test_pinned :
    ((walkHalf μ).test w : ℂ) =
      ∑ p : Potentials M, ∏ s : Step, spectrum μ (w s) (oriented p s.1) := by
  rw [test_frequency_sum,flow_sum (fun a => ∏ s, spectrum μ (w s) (a s))]
  rfl

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.HalfSpectrum =====
section

/-! # Fourier coefficients of the two half layers, including inactive steps -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

namespace Phase
variable (φ : Phase K)

def law (n : ℕ) (σ : Bool) : Law (Sym K V) :=
  drawLaw fun z : (V × V) × (Fin n → V × V) =>
    φ.pair σ z.1 + ∑ i, φ.pair false (z.2 i)

theorem law_coef (n : ℕ) (σ : Bool) (B : Sym K V) :
    coef (φ.law n σ) B =
      (sign σ : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  rw [law, drawLaw_add (φ.pair σ) (fun xs : Fin n → V × V => ∑ i, φ.pair false (xs i)),
    drawLaw_replicate, pair_coef, pair_coef, show sign false = 1 from rfl,
    Complex.ofReal_one, one_mul, mul_pow, pow_mul, pow_right_comm _ (rk B) n, pow_succ,
    mul_pow]
  ring

theorem walk_coef (n : ℕ) (d : Setting) (B : Sym K V) :
    coef (walkLaw (φ.law n) d) B =
      (signal d : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  cases d with
  | none =>
    by_cases h : B = 0
    · rw [(rk_zero_iff B).mpr h]; simp [walkLaw,coef_uniform,h]
    · simp [walkLaw,coef_uniform,h,signal,zero_pow (show rk B ≠ 0 from mt (rk_zero_iff B).mp h)]
  | some σ => exact φ.law_coef n σ B

theorem spectrum_rank (n : ℕ) (d : PairState) (B : Sym K V) :
    spectrum (φ.law n) d B =
      ((pairSignal d ^ rk B * ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk B) : ℝ) : ℂ) := by
  simp only [spectrum,walk_coef,rk_neg,pairSignal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast,mul_pow, mul_assoc 2, pow_mul _ 2, pow_right_comm _ 2]
  ring

theorem test_rank (n : ℕ) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w =
      ∑ p : Potentials (Sym K V), ∏ s : Step,
        pairSignal (w s) ^ rk (oriented p s.1) *
          ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk (oriented p s.1)) := by
  apply Complex.ofReal_injective
  rw [test_pinned,Complex.ofReal_sum]
  simp only [spectrum_rank,Complex.ofReal_prod]

end Phase
end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.PathPrice =====
section

/-! # Grouping the 24 steps by the six paths of lengths 3, 4 and 5 -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Four

def proportions : Weights :=
  ⟨3/12,4/12,5/12,by norm_num,by norm_num,by norm_num,by norm_num⟩

def pathMarker (w : Step → PairState) (e : Link) : ℝ :=
  ∏ j : Fin (length e), pairSignal (w ⟨e,j⟩)

theorem path_boundary (w : Step → PairState) (v : Corner) :
    ∏ e ∈ boundary v, pathMarker w e = facial w v := by
  rw [facial,Fintype.prod_sigma,← show univ.filter (· ∈ boundary v) = boundary v by ext; simp,prod_filter]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ boundary v <;> simp [he,pathMarker]

theorem path_rank (w : Step → PairState) (k : Distances) :
    ∏ s : Step, pairSignal (w s) ^ k s.1 = monomial (pathMarker w) k := by
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun e _ => prod_pow univ (k e) (fun j => pairSignal (w ⟨e,j⟩))

theorem path_price (n : ℕ) (k : Distances) :
    proportions.exponent (24*(n+1)) k = ((∑ s : Step, 2*(n+1)*k s.1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Weights.exponent]
  simp only [Link,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty]
  change (↑(24*(n+1) : ℕ) : ℝ) *
    (3/12*((k 0:ℝ)+k 1) + 4/12*((k 2:ℝ)+k 3) + 5/12*((k 4:ℝ)+k 5)) =
      ((3*(2*(n+1)*k 0)+(3*(2*(n+1)*k 1)+(4*(2*(n+1)*k 2)+
        (4*(2*(n+1)*k 3)+(5*(2*(n+1)*k 4)+(5*(2*(n+1)*k 5)+0))))) : ℕ) : ℝ)
  push_cast
  ring

theorem Phase.test_four [Fintype K] [Fintype V] (φ : Phase K) (n : ℕ)
    (hd : finrank K V = 24*(n+1)) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w = rankSum K V proportions (pathMarker w) := by
  rw [φ.test_rank,rankSum,hd]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,path_price,Real.rpow_natCast,inv_pow,
    div_eq_mul_inv,← path_rank]
  rfl

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.Discrepancy =====
section

/-! # A deterministic fourth moment bound for all cuts at once -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section
variable {U : Type} [Fintype U]

def adj (G : SimpleGraph U) (x y : U) : ℝ := if G.Adj x y then 1 else 0

theorem adj_row (G : SimpleGraph U) (x : U) :
    ∑ y, adj G x y = ((G.neighborSet x).ncard : ℝ) := by
  have he : univ.filter (fun y => G.Adj x y) = (G.neighborSet x).toFinset := by
    ext y
    simp
  simp only [adj, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

theorem adj_square (G : SimpleGraph U) (S : Set U) :
    ∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, adj G x y =
      2 * ((G.induce S).edgeSet.ncard : ℝ) := by
  rw [← sum_set_coe, Set.ncard_eq_toFinset_card']
  change _ = 2 * ((G.induce S).edgeFinset.card : ℝ)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_set_coe, ← SimpleGraph.card_neighborSet_eq_degree]
  have he : ∑ y : S, adj G x y = ∑ y : S, adj (G.induce S) x y := by
    apply sum_congr rfl
    intro y _
    simp [adj]
  rw [he, adj_row, Set.ncard_eq_toFinset_card', Set.toFinset_card]

def fourth (R : U → U → ℝ) : ℝ := ∑ x, ∑ y, (∑ z, R x z * R y z)^2

theorem fourth_nonneg (R : U → U → ℝ) : 0 ≤ fourth R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem square_partial (s : Finset U) (f : U → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (Fintype.card U : ℝ) * ∑ x, (f x)^2 := by
  have h : (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x)^2 := by
    first | (simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f) | (exact sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f) | (have h__ := (sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f); simp  at h__ ⊢; exact h__) | (have h__ := (sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f); simp  at h__; exact h__)
  exact h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

private theorem square_rectangle (s : Finset U) (F : U → U → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, F x y)^2 ≤
      (Fintype.card U : ℝ)^2 * ∑ x, ∑ y, (F x y)^2 := by
  refine (square_partial s (fun x => ∑ y ∈ s, F x y)).trans ?_
  rw [sq (Fintype.card U : ℝ), mul_assoc, mul_sum (f := fun x => ∑ y, (F x y)^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => square_partial s (F x)) (by positivity)

theorem fourth_controls (R : U → U → ℝ) (A B : Finset U) :
    (∑ x ∈ A, ∑ z ∈ B, R x z)^4 ≤ (Fintype.card U : ℝ)^4 * fourth R := by
  have he : (∑ z, (∑ x ∈ A, R x z)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z, R x z * R y z := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm]
  rw [sum_comm, show 4 = 2*2 from rfl, pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (square_partial B (fun z => ∑ x ∈ A, R x z)) 2).trans ?_
  rw [mul_pow,he,sq ((Fintype.card U : ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (square_rectangle A (fun x y => ∑ z, R x z * R y z))
    (sq_nonneg _)

def CutBound (R : U → U → ℝ) (τ : ℝ) : Prop :=
  ∀ A B : Finset U, |∑ x ∈ A, ∑ y ∈ B, R x y| ≤ τ * (Fintype.card U : ℝ)^2

theorem cutBound_of_fourth {R : U → U → ℝ} {τ : ℝ} (ht : 0 ≤ τ)
    (h : fourth R ≤ τ^4 * (Fintype.card U : ℝ)^4) : CutBound R τ := by
  intro A B
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [Even.pow_abs (by decide : Even 4)]
  refine (fourth_controls R A B).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card U : ℝ)^4)).trans ?_
  exact le_of_eq (by ring)

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.SamplingCriteria =====
section

/-! # Simultaneous local density and regularity from a single discrepancy bound -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] {G : SimpleGraph U} {W : U → U → ℝ} {p q δ τ : ℝ}

def residual (G : SimpleGraph U) (W : U → U → ℝ) (x y : U) := adj G x y - W x y

def DenseBlocks (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ A : Finset U, q * (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, W x y

def ExactRows (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ x, ∑ y, W x y = q * Fintype.card U

theorem CutBound.local_of_dense (h : CutBound (residual G W) τ) (hd : DenseBlocks W q)
    (hp : p < q) (hδ : 0 < δ) (ht : τ ≤ (q-p)*δ^2) : Local G p δ := by
  intro S hS
  have hcut := (abs_le.mp (h S.toFinset S.toFinset)).1
  simp only [residual, sum_sub_distrib, adj_square] at hcut
  have hb := hd S.toFinset
  rw [← Set.ncard_eq_toFinset_card'] at hb
  have hx : τ * (Fintype.card U : ℝ)^2 ≤ (q-p)*(S.ncard : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS 2) (sub_nonneg.mpr hp.le)
  linarith

private theorem size_bound [Nonempty U] (A : Set U) (hδ : 0 < δ) (ht : τ ≤ δ^2/4)
    (h : (A.ncard : ℝ) * (δ/2 * Fintype.card U) ≤ τ * (Fintype.card U : ℝ)^2) :
    (A.ncard : ℝ) ≤ δ/2 * Fintype.card U := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ/2 * (Fintype.card U : ℝ))
  exact h.trans ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_of_eq (by ring)))

theorem CutBound.regular_of_rows [Nonempty U] (h : CutBound (residual G W) τ)
    (hr : ExactRows W q) (hp : p < q) (hq : q ≤ p + δ/2) (hδ : 0 < δ)
    (ht : τ ≤ δ^2/4) : NearlyRegular G p δ := by
  unfold ExactRows at hr
  let n : ℝ := Fintype.card U
  let d (x : U) : ℝ := (G.neighborSet x).ncard
  let A : Set U := {x | d x < (p-δ)*n}
  let B : Set U := {x | (p+δ)*n < d x}
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc (S : Set U) : |∑ x ∈ S.toFinset, (d x - q*n)| ≤ τ*n^2 := by
    first | (simpa only [residual, sum_sub_distrib, adj_row, hr, d, n] using h S.toFinset univ) | (exact h S.toFinset univ) | (have h__ := (h S.toFinset univ); simp only [residual, sum_sub_distrib, adj_row, hr, d, n] at h__ ⊢; exact h__) | (have h__ := (h S.toFinset univ); simp only [residual, sum_sub_distrib, adj_row, hr, d, n] at h__; exact h__)
  have ha : (A.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound A hδ ht
    calc
      _ = ∑ _x ∈ A.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ A.toFinset, -(d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have ha' : d x < (p-δ)*n := (show x ∈ A from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show p-δ ≤ q-δ/2 by linarith) hn]
      _ ≤ τ*n^2 := by rw [sum_neg_distrib]; exact neg_le.mp (abs_le.mp (hc A)).1
  have hb : (B.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound B hδ ht
    calc
      _ = ∑ _x ∈ B.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ B.toFinset, (d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have hb' : (p+δ)*n < d x := (show x ∈ B from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show q+δ/2 ≤ p+δ by linarith) hn]
      _ ≤ τ*n^2 := (abs_le.mp (hc B)).2
  have hs : Exceptional G p δ ⊆ A ∪ B := by
    intro x hx
    change d x < (p-δ)*n ∨ (p+δ)*n < d x
    by_cases hl : (p-δ)*n ≤ d x
    · exact Or.inr (lt_of_not_ge fun hh => hx ⟨hl,hh⟩)
    · exact Or.inl (lt_of_not_ge hl)
  have hc' : ((Exceptional G p δ).ncard : ℝ) ≤ ((A.ncard + B.ncard : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((Set.ncard_le_ncard hs).trans (Set.ncard_union_le A B))
  rw [Nat.cast_add] at hc'
  change ((Exceptional G p δ).ncard : ℝ) ≤ δ*n
  linarith

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.Clones =====
section

/-! # Equal blow-ups of uniform finite kernels -/

namespace HG.KNRS
open Finset KNRSKernels KNRSKernels.FiniteProbability
open scoped Classical
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p q : ℝ}

def clone (K : SymmetricKernel Ω) (T : Type) : SymmetricKernel (Ω × T) :=
  K.pullback Prod.fst

omit [Fintype Ω] [Nonempty Ω] in
@[simp] theorem clone_apply (K : SymmetricKernel Ω) (T : Type) (x y : Ω × T) :
    clone K T x y = K x.1 y.1 := rfl

theorem Deficit.clone_rows (h : Deficit H uniform K) (q : ℝ) (T : Type) [Fintype T] :
    ExactRows (clone (K.scale q) T).val q := by
  intro x
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm := h.markov x.1 (by rw [uniform_weight]; positivity)
  simp only [uniform_weight] at hm
  rw [← mul_sum, inv_mul_eq_div, div_eq_iff hn.ne', one_mul] at hm
  simp only [Fintype.sum_prod_type, clone_apply, SymmetricKernel.scale_apply, sum_const,
    card_univ,nsmul_eq_mul, ← mul_sum, hm, Fintype.card_prod, Nat.cast_mul]
  ring

theorem Deficit.clone_dense (h : Deficit H uniform K) (hq : 0 ≤ q) (T : Type) [Fintype T] :
    DenseBlocks (clone (K.scale q) T).val q := by
  intro A
  have hm := (uniform.isPSD_iff_posSemidef_of_positive K.centered
    (fun _ => by rw [uniform_weight]; positivity)).mp
      (uniform.isPSD_centered K h.psd h.markov)
  have hc := (hm.submatrix (fun x : A => x.val.1)).dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
    one_mul, mul_one, SymmetricKernel.centered_apply] at hc
  change 0 ≤ ∑ x : A, ∑ y : A, K.centered x.val.1 y.val.1 at hc
  simp only [SymmetricKernel.centered_apply] at hc
  have hi : (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
    have he : (∑ x : A, ∑ y : A, K x.val.1 y.val.1) = ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
      conv_rhs => rw [← sum_coe_sort A]
      apply sum_congr rfl
      intro x _
      exact sum_coe_sort A (fun y => K x.val.1 y.1)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,he] at hc
    rw [sq]
    exact sub_nonneg.mp hc
  first | (simpa only [clone_apply, SymmetricKernel.scale_apply, mul_sum] using mul_le_mul_of_nonneg_left hi hq) | (exact mul_le_mul_of_nonneg_left hi hq) | (have h__ := (mul_le_mul_of_nonneg_left hi hq); simp only [clone_apply, SymmetricKernel.scale_apply, mul_sum] at h__ ⊢; exact h__) | (have h__ := (mul_le_mul_of_nonneg_left hi hq); simp only [clone_apply, SymmetricKernel.scale_apply, mul_sum] at h__; exact h__)

theorem Deficit.clone_range (h : Deficit H uniform K) (hp : Spare K p)
    (hq : 0 ≤ q) (hu : q ≤ 2*p) (T : Type) (x y : Ω × T) :
    clone (K.scale q) T x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hq (h.nonneg _ _),
    (mul_le_mul_of_nonneg_right hu (h.nonneg _ _)).trans (hp.2 _ _)⟩

private theorem prob_ext {U : Type} [Fintype U] {μ ν : FiniteProbability U}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem clone_density (H : SimpleGraph V) (K : SymmetricKernel Ω)
    (T : Type) [Fintype T] [Nonempty T] :
    finiteDensity H uniform (clone K T) = finiteDensity H uniform K := by
  have hp : (uniform : FiniteProbability (Ω × T)) = uniform.prod uniform := by
    apply prob_ext
    intro x
    simp [Fintype.card_prod, mul_comm]
  have hk : clone K T = K.tensor (.const 1) := by
    unfold clone SymmetricKernel.pullback SymmetricKernel.tensor
    congr 1
    funext x y
    simp
  rw [hp,hk,finiteDensity_tensor,finiteDensity_const,one_pow,mul_one]

end
end HG.KNRS

end


-- ===== module Support.Sampling.CommonMomentBounds =====
section

/-! # Finite weighted expectations -/

open scoped BigOperators Classical

namespace KNRSCounts

variable {Ω I : Type*} [Fintype Ω]

/-- Expectation with respect to finite real weights. Probability assumptions are
stated on the lemmas, rather than included in a new probability structure. -/
def finiteExpectation (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

theorem finiteExpectation_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hfg : ∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)

@[simp] theorem finiteExpectation_const (w : Ω → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    finiteExpectation w (fun _ => c) = c := by
  simp only [finiteExpectation, ← Finset.sum_mul, hw, one_mul]

theorem finiteExpectation_add (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x + g x) =
      finiteExpectation w f + finiteExpectation w g := by
  simp only [finiteExpectation, mul_add, Finset.sum_add_distrib]

theorem finiteExpectation_const_mul (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => c * f x) = c * finiteExpectation w f := by
  simp only [finiteExpectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteExpectation_sum [Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ i, f i x) = ∑ i, finiteExpectation w (f i) := by
  simp only [finiteExpectation, Finset.mul_sum]
  exact Finset.sum_comm

end KNRSCounts

end


-- ===== module Support.Sampling.GraphonSamplingWeights =====
section

/-! # Exact finite independent Bernoulli weights for graphon sampling -/

open scoped BigOperators Classical

namespace KNRSCounts

noncomputable section

/-- Both endpoints are allowed: the Bernoulli law can have zero atom weights. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b = true then p else 1 - p

@[simp] theorem sum_bernoulliWeight (p : ℝ) : ∑ b, bernoulliWeight p b = 1 := by
  simp [bernoulliWeight]

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliWeight p b := by
  cases b <;> simp [bernoulliWeight] <;> linarith

theorem bernoulliWeight_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliWeight p b ≤ 1 := by
  cases b <;> simp [bernoulliWeight] <;> linarith

variable {E : Type*} [Fintype E]

def bernoulliProductWeight (p : E → ℝ) (b : E → Bool) : ℝ :=
  ∏ e, bernoulliWeight (p e) (b e)

@[simp] theorem sum_bernoulliProductWeight (p : E → ℝ) :
    ∑ b, bernoulliProductWeight p b = 1 := by
  unfold bernoulliProductWeight
  rw [← Fintype.prod_sum]
  simp only [sum_bernoulliWeight, Finset.prod_const_one]

theorem bernoulliProductWeight_nonneg {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    0 ≤ bernoulliProductWeight p b :=
  Finset.prod_nonneg (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))

theorem bernoulliProductWeight_le_one {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    bernoulliProductWeight p b ≤ 1 :=
  Finset.prod_le_one (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))
    (fun e _ => bernoulliWeight_le_one (hp0 e) (hp1 e) (b e))

/-- Exact factorization for arbitrary tests in the finite product law. -/
theorem bernoulliProduct_expect_product (p : E → ℝ) (f : E → Bool → ℝ) :
    finiteExpectation (bernoulliProductWeight p) (fun b => ∏ e, f e (b e)) =
      ∏ e, ∑ b, bernoulliWeight (p e) b * f e b := by
  unfold finiteExpectation bernoulliProductWeight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun e b => bernoulliWeight (p e) b * f e b)).symm

/-- The probability that all edges in a prescribed finite set are present. -/
theorem bernoulliProduct_all_true (p : E → ℝ) (s : Finset E) :
    finiteExpectation (bernoulliProductWeight p)
      (fun b => if ∀ e ∈ s, b e = true then 1 else 0) = ∏ e ∈ s, p e := by
  have hh := bernoulliProduct_expect_product p
    (fun e b => if e ∈ s then (if b = true then 1 else 0) else 1)
  have hl (b : E → Bool) :
      (∏ e, if e ∈ s then (if b e = true then (1 : ℝ) else 0) else 1) =
        if ∀ e ∈ s, b e = true then 1 else 0 := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_boole]
    split_ifs <;> rfl
  have hr (e : E) :
      (∑ b, bernoulliWeight (p e) b *
        (if e ∈ s then (if b = true then (1 : ℝ) else 0) else 1)) =
        if e ∈ s then p e else 1 := by
    by_cases he : e ∈ s <;> simp [bernoulliWeight, he]
  simp_rw [hl, hr] at hh
  first | (simpa only [Finset.prod_ite_mem_eq] using hh) | (exact hh) | (have h__ := (hh); simp only [Finset.prod_ite_mem_eq] at h__ ⊢; exact h__) | (have h__ := (hh); simp only [Finset.prod_ite_mem_eq] at h__; exact h__)


end

end KNRSCounts

end


-- ===== module Support.Sampling.RandomGraphCounting =====
section

/-!
# Uniform finite random graphs and fixed edge prescriptions

A graph is encoded by the subset of its nondiagonal unordered pairs. Uniform
counting on these codes is the independent fair-edge model. All sample points
remain ordinary unweighted loop-free graphs.
-/

open scoped Classical BigOperators

namespace KNRSCounts
namespace UniformRandomGraph

variable {V E : Type*}

abbrev EdgeCoordinate (V : Type*) := ↥((Sym2.diagSet : Set (Sym2 V))ᶜ)

/-- The complete set of independent binary edge coordinates of a simple graph. -/
noncomputable def graphCodesEquiv (V : Type*) : SimpleGraph V ≃ Set (EdgeCoordinate V) where
  toFun G := {e | e.val ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    have h : Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet} = G.edgeSet := by
      ext e
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet}) = G
    rw [h, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv s := by
    ext e
    change e.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' s)).edgeSet ↔ e ∈ s
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨a, ha, he⟩, _⟩
      exact (Subtype.ext he) ▸ ha
    · intro he
      exact ⟨⟨e, he, rfl⟩, e.property⟩

end UniformRandomGraph
end KNRSCounts

end


-- ===== module Support.Sampling.GraphonSampling =====
section

/-! # Finite edge sampling and injective assignments -/

open scoped BigOperators Classical

namespace KNRSCounts
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonSamplingEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U V : Type*}

abbrev Bits (V : Type*) := UniformRandomGraph.EdgeCoordinate V → Bool

/-- Every sample is an ordinary unweighted simple graph. -/
def graph (b : Bits V) : SimpleGraph V :=
  (UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}

@[simp] theorem graph_edge (b : Bits V) (e : UniformRandomGraph.EdgeCoordinate V) :
    e.1 ∈ (graph b).edgeSet ↔ b e = true := by
  change e ∈ UniformRandomGraph.graphCodesEquiv V
    ((UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}) ↔ b e = true
  rw [Equiv.apply_symm_apply]
  rfl

variable [Fintype V]

variable [Fintype U]

/-- An injective vertex assignment sends different source edges to different
potential edges, including when the source has isolates or no edges. -/
def homEdgeEmbedding (H : SimpleGraph U) (f : U ↪ V) : H.edgeSet ↪ UniformRandomGraph.EdgeCoordinate V where
  toFun e := ⟨Sym2.map f e.1,
    (Sym2.isDiag_map f.injective).not.mpr (H.not_isDiag_of_mem_edgeSet e.2)⟩
  inj' _ _ h := Subtype.ext (f.sym2Map.injective (congrArg Subtype.val h))

def requiredEdges (H : SimpleGraph U) (f : U ↪ V) : Finset (UniformRandomGraph.EdgeCoordinate V) :=
  Finset.univ.map (homEdgeEmbedding H f)

omit [Fintype V] in
theorem hom_iff_all_required (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    (∀ u v, H.Adj u v → (graph b).Adj (f u) (f v)) ↔
      ∀ e ∈ requiredEdges H f, b e = true := by
  constructor
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    rcases a with ⟨a, ha⟩
    induction a using Sym2.inductionOn with
    | hf u v =>
      have ht := h u v ha
      exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), ha⟩)).mp ht
  · intro h u v huv
    have he := h (homEdgeEmbedding H f ⟨s(u, v), huv⟩)
      (Finset.mem_map.mpr ⟨⟨s(u, v), huv⟩, Finset.mem_univ _, rfl⟩)
    exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), huv⟩)).mpr he

end
end GraphonSampling
end KNRSCounts

end


-- ===== module Support.Sampling.InjectiveHomDensity =====
section

/-! # Injective densities and the vanishing repeated-vertex error -/

open Filter
open scoped BigOperators Classical Topology

namespace KNRSCounts

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

def embeddingsEquivInjective : (U ↪ V) ≃ {f : U → V // Function.Injective f} where
  toFun f := ⟨f, f.injective⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All repeated-vertex assignments account for exactly the missing injections. -/
theorem sum_assignment_sub_embedding_bounds (a : (U → V) → ℝ)
    (ha0 : ∀ f, 0 ≤ a f) (ha1 : ∀ f, a f ≤ 1) :
    0 ≤ (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ∧
      (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ≤
        (Fintype.card (U → V) : ℝ) - Fintype.card (U ↪ V) := by
  have he := (embeddingsEquivInjective (U := U) (V := V)).sum_comp
    (fun f => a f.1)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f) a
  rw [← he] at hs
  change (∑ f : U ↪ V, a f) + (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) = ∑ f : U → V, a f at hs
  have h0 : 0 ≤ ∑ f : {f : U → V // ¬Function.Injective f}, a f.1 :=
    Finset.sum_nonneg (fun f _ => ha0 f.1)
  have h1 : (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) ≤
      Fintype.card {f : U → V // ¬Function.Injective f} := by
    first | (simpa using Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)) | (exact Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)) | (have h__ := (Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)); simp  at h__ ⊢; exact h__) | (have h__ := (Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)); simp  at h__; exact h__)
  have hc := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f)
    (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
  rw [← Fintype.card_congr (embeddingsEquivInjective (U := U) (V := V))] at hc
  constructor <;> linarith

def embeddingFraction (U V : Type*) [Fintype U] [Fintype V] : ℝ :=
  (Fintype.card (U ↪ V) : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U

def injectiveHomDensity (H : SimpleGraph U) (G : SimpleGraph V) : ℝ :=
  (∑ f : U ↪ V, if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then 1 else 0) /
    (Fintype.card V : ℝ) ^ Fintype.card U

theorem embeddingFraction_nonneg : 0 ≤ embeddingFraction U V := by
  unfold embeddingFraction
  positivity

theorem embeddingFraction_le_one [Nonempty V] : embeddingFraction U V ≤ 1 := by
  have hc : Fintype.card (U ↪ V) ≤ Fintype.card (U → V) :=
    Fintype.card_le_of_injective (fun f : U ↪ V => (f : U → V)) DFunLike.coe_injective
  rw [embeddingFraction, div_le_one (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  first | (simpa only [Fintype.card_fun, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hc) | (exact (Nat.cast_le (α := ℝ)).mpr hc) | (have h__ := ((Nat.cast_le (α := ℝ)).mpr hc); simp only [Fintype.card_fun, Nat.cast_pow] at h__ ⊢; exact h__) | (have h__ := ((Nat.cast_le (α := ℝ)).mpr hc); simp only [Fintype.card_fun, Nat.cast_pow] at h__; exact h__)

/-- Uniformly for every finite simple host, noninjective maps have vanishing weight. -/
theorem homDensity_sub_injective_bounds (H : SimpleGraph U) (G : SimpleGraph V) [Nonempty V] :
    0 ≤ homDensity H G - injectiveHomDensity H G ∧
      homDensity H G - injectiveHomDensity H G ≤ 1 - embeddingFraction U V := by
  have hb := sum_assignment_sub_embedding_bounds
    (fun f : U → V => if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then (1 : ℝ) else 0)
    (fun f => by (try dsimp only); split_ifs <;> norm_num) (fun f => by (try dsimp only); split_ifs <;> norm_num)
  have hd : 0 < (Fintype.card V : ℝ) ^ Fintype.card U :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  simp only [homDensity, Nat.card_eq_fintype_card, homCount_eq_sum, injectiveHomDensity,
    embeddingFraction, ← sub_div]
  constructor
  · exact div_nonneg hb.1 hd.le
  · conv_rhs => rw [← div_self hd.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hd.le
    first | (simpa only [Fintype.card_fun, Nat.cast_pow] using hb.2) | (exact hb.2) | (have h__ := (hb.2); simp only [Fintype.card_fun, Nat.cast_pow] at h__ ⊢; exact h__) | (have h__ := (hb.2); simp only [Fintype.card_fun, Nat.cast_pow] at h__; exact h__)

/-- The exact injection fraction tends to one, including the empty source. -/
theorem tendsto_embeddingFraction (U : Type*) [Fintype U] :
    Tendsto (fun n : ℕ => embeddingFraction U (Fin (n + 1))) atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ Fintype.card U) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp
    (isEquivalent_descFactorial (Fintype.card U))
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  first | (simpa only [embeddingFraction, Fintype.card_embedding_eq, Fintype.card_fin] using hs) | (exact hs) | (have h__ := (hs); simp only [embeddingFraction, Fintype.card_embedding_eq, Fintype.card_fin] at h__ ⊢; exact h__) | (have h__ := (hs); simp only [embeddingFraction, Fintype.card_embedding_eq, Fintype.card_fin] at h__; exact h__)


end

end KNRSCounts

end


-- ===== module Projects.HG.KNRS.EdgeSampling =====
section

/-! # Independent edge sampling with specified, possibly unequal probabilities -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) edgeDecEq (U : Type) :
    DecidableEq (EdgeCoordinate U) := fun a b => Classical.propDecidable (a = b)

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

def prob (W : SymmetricKernel U) (e : EdgeCoordinate U) := W.edgeValue id e.val

def law (W : SymmetricKernel U) (b : Bits U) : ℝ := bernoulliProductWeight (prob W) b

@[simp] theorem total (W : SymmetricKernel U) : ∑ b, law W b = 1 :=
  sum_bernoulliProductWeight _

def Bounded (W : SymmetricKernel U) := ∀ x y, W x y ∈ Set.Icc (0:ℝ) 1

omit [Fintype U] [Fintype V] in
theorem Bounded.edge {W : SymmetricKernel U} (h : Bounded W) (f : V → U) (e : Sym2 V) :
    W.edgeValue f e ∈ Set.Icc (0:ℝ) 1 := by
  induction e using Sym2.inductionOn with
  | hf x y => exact h _ _

theorem Bounded.nonneg (h : Bounded W) (b : Bits U) : 0 ≤ law W b :=
  bernoulliProductWeight_nonneg (p := prob W) (fun e => (h.edge id e.val).1)
    (fun e => (h.edge id e.val).2) b

theorem assignment (W : SymmetricKernel U) (H : SimpleGraph V) (f : V ↪ U) :
    finiteExpectation (law W)
      (fun b => if ∀ x y, H.Adj x y → (graph b).Adj (f x) (f y) then 1 else 0) =
    ∏ e ∈ H.edgeFinset, W.edgeValue f e := by
  have he (e : Sym2 V) : W.edgeValue id (Sym2.map f e) = W.edgeValue f e := by
    induction e using Sym2.inductionOn with
    | hf x y => rfl
  simp_rw [hom_iff_all_required H f]
  unfold law
  rw [bernoulliProduct_all_true]
  simp only [requiredEdges, prod_map, prob, homEdgeEmbedding]
  change ∏ x : H.edgeSet, W.edgeValue id (Sym2.map f x.1) = _
  simp only [he]
  exact prod_set_coe H.edgeSet

theorem mean_injective [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W := by
  let a (f : V → U) := ∏ e ∈ H.edgeFinset, W.edgeValue f e
  have h0 (f : V → U) : 0 ≤ a f := prod_nonneg fun e _ => (h.edge f e).1
  have h1 (f : V → U) : a f ≤ 1 :=
    prod_le_one (fun e _ => (h.edge f e).1) (fun e _ => (h.edge f e).2)
  have hb := (sum_assignment_sub_embedding_bounds a h0 h1).1
  have he : finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) =
      (∑ f : V ↪ U, a f) / (Fintype.card U : ℝ)^Fintype.card V := by
    unfold injectiveHomDensity
    simp_rw [div_eq_inv_mul]
    rw [finiteExpectation_const_mul,finiteExpectation_sum]
    simp only [assignment,a]
  rw [he]
  simp only [finiteDensity, FiniteProbability.assignmentMass,FiniteProbability.uniform_weight,
    prod_const,card_univ, ← mul_sum, ← inv_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hb) (by positivity)

theorem mean_hom [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => homDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W + (1 - embeddingFraction V U) := by
  calc
    _ ≤ finiteExpectation (law W) (fun b =>
        injectiveHomDensity H (graph b) + (1 - embeddingFraction V U)) := by
      apply finiteExpectation_mono h.nonneg
      intro b
      linarith [(homDensity_sub_injective_bounds H (graph b)).2]
    _ ≤ _ := by
      rw [finiteExpectation_add, finiteExpectation_const _ (total W)]
      exact add_le_add_left (mean_injective h H) _

end
end HG.KNRS.Sample

end


-- ===== module Projects.HG.KNRS.LargeClones =====
section

/-! # Vanishing errors on equal blow-ups -/

namespace HG.KNRS
open Filter KNRSCounts
open scoped Topology Classical
noncomputable section

theorem large_clones (V Ω : Type) [Fintype V] [Fintype Ω] [Nonempty Ω]
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 - embeddingFraction V (Ω × Fin (n+1)) +
      C * (1 / (Fintype.card (Ω × Fin (n+1)) : ℝ)) < η := by
  have h : Tendsto (fun n : ℕ => 1 - embeddingFraction V (Fin (n+1)) +
      C * (1 / ((n:ℝ) + 1))) atTop (𝓝 (1 - 1 + C * 0)) :=
    (tendsto_const_nhds.sub (tendsto_embeddingFraction V)).add
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show 1 - 1 + C * 0 < η by simpa)))
  let U := Ω × Fin (N+1)
  have hu : N+1 ≤ Fintype.card U := by
    rw [show Fintype.card U = Fintype.card Ω * (N+1) by
      rw [Fintype.card_prod,Fintype.card_fin]]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card U ≠ 0 by omega)
  have ht := hN k (by omega)
  refine ⟨N,?_⟩
  change 1 - embeddingFraction V U + C * (1 / (Fintype.card U : ℝ)) < η
  first | (simpa only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk, Nat.cast_add, Nat.cast_one,Nat.succ_eq_add_one] using ht) | (exact ht) | (have h__ := (ht); simp only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk, Nat.cast_add, Nat.cast_one,Nat.succ_eq_add_one] at h__ ⊢; exact h__) | (have h__ := (ht); simp only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk, Nat.cast_add, Nat.cast_one,Nat.succ_eq_add_one] at h__; exact h__)

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.CycleSampling =====
section

/-! # Fourth moment of the centered adjacency matrix

Only tuples with repeated vertices can contribute. Loops have deterministic
error and are included among the exceptional tuples.
-/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) edgeDecEqCycleSampling (U : Type) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate U) := edgeDecEq U

variable {U : Type} [Fintype U] {W : SymmetricKernel U}

def bitErr (p : ℝ) (b : Bool) := (if b then (1:ℝ) else 0) - p

theorem centered_product (W : SymmetricKernel U) (s : Finset (EdgeCoordinate U))
    (hs : s.Nonempty) :
    finiteExpectation (law W) (fun b => ∏ e ∈ s, bitErr (prob W e) (b e)) = 0 := by
  have he := bernoulliProduct_expect_product (prob W)
    (fun e b => if e ∈ s then bitErr (prob W e) b else 1)
  simp only [prod_ite_mem_eq] at he
  unfold law
  rw [he]
  obtain ⟨e,he'⟩ := hs
  apply prod_eq_zero (mem_univ e)
  simp [he',bernoulliWeight,bitErr]
  ring

omit [Fintype U] in
theorem centered_edge (W : SymmetricKernel U) (b : Bits U) {x y : U} (hn : x ≠ y) :
    bitErr (prob W ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩)
      (b ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩) = residual (graph b) W.val x y := by
  let e : EdgeCoordinate U := ⟨s(x,y),mt Sym2.mk_isDiag_iff.mp hn⟩
  have he : (graph b).Adj x y ↔ b e = true := graph_edge b e
  simp only [residual,adj,he,bitErr,prob,e,SymmetricKernel.edgeValue_mk,id_eq]

def cycle (W : SymmetricKernel U) (x y z w : U) (b : Bits U) : ℝ :=
  let R := residual (graph b) W.val
  R x z * R y z * (R x w * R y w)

theorem mean_zero (W : SymmetricKernel U) {x y z w : U}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    finiteExpectation (law W) (cycle W x y z w) = 0 := by
  let a : EdgeCoordinate U := ⟨s(x,z),mt Sym2.mk_isDiag_iff.mp hxz⟩
  let b : EdgeCoordinate U := ⟨s(y,z),mt Sym2.mk_isDiag_iff.mp hyz⟩
  let c : EdgeCoordinate U := ⟨s(x,w),mt Sym2.mk_isDiag_iff.mp hxw⟩
  let d : EdgeCoordinate U := ⟨s(y,w),mt Sym2.mk_isDiag_iff.mp hyw⟩
  have ha : a ∉ ({b,c,d} : Finset _) := by
    simp [a,b,c,d,hxy,hxz,hxw,hzw,hxz.symm,hyz.symm]
  have hb : b ∉ ({c,d} : Finset _) := by
    simp [b,c,d,hxy.symm,hyw,hzw]
  have hc : c ∉ ({d} : Finset _) := by
    simp [c,d,hxy,hxw]
  have he : cycle W x y z w = fun t : Bits U =>
      ∏ e ∈ ({a,b,c,d} : Finset _), bitErr (prob W e) (t e) := by
    funext t
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
    simp only [a,b,c,d,centered_edge W t hxz, centered_edge W t hyz, centered_edge W t hxw,
      centered_edge W t hyw,cycle,mul_assoc]
  rw [he]
  exact centered_product W _ (insert_nonempty _ _)

omit [Fintype U] in
theorem abs_err (h : Bounded W) (x y : U) (b : Bits U) :
    |residual (graph b) W.val x y| ≤ 1 := by
  rw [abs_le]
  unfold residual adj
  split <;> constructor <;> linarith [(h x y).1, (h x y).2]

theorem mean_le_one (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤ 1 := by
  refine (finiteExpectation_mono (g := fun _ => 1) h.nonneg ?_).trans_eq
    (finiteExpectation_const _ (total W) 1)
  intro b
  apply (le_abs_self _).trans
  simp only [cycle, abs_mul]
  exact mul_le_one₀
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))
    (by positivity)
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))

def collision (x y : U) : ℝ := if x = y then 1 else 0

theorem mean_le_collisions (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤
      collision x y + collision x z + collision x w + collision y z +
        collision y w + collision z w := by
  have h0 (a b : U) : 0 ≤ collision a b := by unfold collision; split <;> norm_num
  have h1 (a b : U) (he : a = b) : collision a b = 1 := by simp [collision,he]
  have hl := mean_le_one h x y z w
  have a := h0 x y
  have b := h0 x z
  have c := h0 x w
  have d := h0 y z
  have e := h0 y w
  have f := h0 z w
  by_cases xy : x = y
  · linarith [h1 _ _ xy]
  by_cases xz : x = z
  · linarith [h1 _ _ xz]
  by_cases xw : x = w
  · linarith [h1 _ _ xw]
  by_cases yz : y = z
  · linarith [h1 _ _ yz]
  by_cases yw : y = w
  · linarith [h1 _ _ yw]
  by_cases zw : z = w
  · linarith [h1 _ _ zw]
  rw [mean_zero W xy xz xw yz yw zw]
  linarith

theorem fourth_mean (h : Bounded W) :
    finiteExpectation (law W) (fun b => fourth (residual (graph b) W.val)) ≤
      6 * (Fintype.card U : ℝ)^3 := by
  have he (b : Bits U) : fourth (residual (graph b) W.val) =
      ∑ x, ∑ y, ∑ z, ∑ w, cycle W x y z w b := by
    unfold fourth
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [sq, Fintype.sum_mul_sum]
    rfl
  simp_rw [he, finiteExpectation_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    sum_le_sum fun w _ => mean_le_collisions h x y z w).trans ?_
  have hs (x : U) : ∑ y, collision x y = 1 := by simp [collision]
  simp only [sum_add_distrib,hs,sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  ring_nf
  exact le_rfl

end
end HG.KNRS.Sample

end


-- ===== module Projects.HG.KNRS.SampleSelection =====
section

/-! # Simultaneous selection by adding a nonnegative penalty to the density -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) edgeDecEqSampleSelection (U : Type) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate U) := edgeDecEq U

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

theorem selection [Nonempty U] (h : Bounded W) (H : SimpleGraph V) {τ c : ℝ}
    (ht : 0 < τ) (hc : c ≤ 1)
    (hslack : 1 - embeddingFraction V U + 6 / τ^4 * (1 / (Fintype.card U : ℝ)) <
      c - finiteDensity H FiniteProbability.uniform W) :
    ∃ G : SimpleGraph U, CutBound (residual G W.val) τ ∧ homDensity H G < c := by
  let n : ℝ := Fintype.card U
  let r := τ^4 * n^4
  have hn : 0 < n := by unfold n; positivity
  have hr : 0 < r := by unfold r; positivity
  let Z (b : Bits U) := fourth (residual (graph b) W.val)
  let X (b : Bits U) := homDensity H (graph b)
  have he : finiteExpectation (law W) (fun b => X b + r⁻¹ * Z b) < c := by
    rw [finiteExpectation_add,finiteExpectation_const_mul]
    have hm : finiteExpectation (law W) Z ≤ 6 * n^3 := fourth_mean h
    have heq : r⁻¹ * (6*n^3) = 6 / τ^4 * (1/n) := by
      dsimp [r]
      field_simp
    refine (add_le_add (mean_hom h H) (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hr.le))).trans_lt ?_
    rw [heq]
    change 1 - embeddingFraction V U + 6 / τ^4 * (1 / n) < _ at hslack
    linarith
  have hex : ∃ b : Bits U, X b + r⁻¹ * Z b < c := by
    by_contra! hf
    have hle := finiteExpectation_mono (f := fun _ => c)
      (g := fun b => X b + r⁻¹ * Z b) h.nonneg hf
    rw [finiteExpectation_const _ (total W)] at hle
    exact he.not_ge hle
  obtain ⟨b,hb⟩ := hex
  have hz : 0 ≤ Z b := fourth_nonneg _
  have hx : 0 ≤ X b := homDensity_nonneg _ _
  refine ⟨graph b,cutBound_of_fourth ht.le ?_,?_⟩
  · have hu : r⁻¹ * Z b ≤ 1 := by linarith
    rw [inv_mul_eq_div, div_le_iff₀ hr,one_mul] at hu
    exact hu
  · change X b < c
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) hz]

end
end HG.KNRS.Sample

end


-- ===== module Projects.HG.KNRS.Transfer =====
section

/-! # From strict deficit to one pair of finite parameters for both conjectures -/

namespace HG.KNRS
open KNRSKernels KNRSKernels.FiniteProbability
  KNRSCounts
open scoped Classical
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.finite (h : Deficit H uniform K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, Witnesses H p ε := by
  obtain ⟨ε,hε,he⟩ := h.slack hp
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  obtain ⟨q,hpq,hq,hu,hc⟩ := he δ hδ
  let c := p^H.edgeSet.ncard - ε
  have hc1 : c ≤ 1 := (sub_le_self _ hε.1.le).trans (pow_le_one₀ hp.1.1.le hp.1.2.le)
  let τ := min ((q-p)*δ^2) (δ^2/4)
  have ht : 0 < τ := lt_min (mul_pos (sub_pos.mpr hpq) (sq_pos_of_pos hδ))
    (by positivity)
  obtain ⟨n,hn⟩ := large_clones V Ω (6 / τ^4) (sub_pos.mpr hc)
  let T := Fin (n+1)
  let W := clone (K.scale q) T
  have hq0 := (hp.1.1.trans hpq).le
  have hb : Sample.Bounded W := h.clone_range hp hq0 hu T
  have hslack : 1 - embeddingFraction V (Ω × T) +
      6 / τ^4 * (1 / (Fintype.card (Ω × T) : ℝ)) < c - finiteDensity H uniform W := by
    rw [show W = clone (K.scale q) T from rfl, clone_density]
    exact hn
  obtain ⟨G,hcut,hstrict⟩ := Sample.selection hb H ht hc1 hslack
  exact ⟨Ω × T,inferInstance,inferInstance,G,
    hcut.local_of_dense (h.clone_dense hq0 T) hpq hδ (min_le_left _ _),
    hcut.regular_of_rows (h.clone_rows q T) hpq hq hδ (min_le_right _ _),hstrict⟩

theorem StrictKernel.transfer (h : StrictKernel H) :
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit H p ∧ Witnesses H p ε := by
  obtain ⟨Ω,fi,ne,K,hK⟩ := h.uniform
  obtain ⟨p,hp⟩ := hK.spare
  obtain ⟨ε,hε,hf⟩ := hK.finite hp
  exact ⟨p,ε,hp.1,hε,hK.graphon hp,hf⟩

theorem StrictKernel.counterexample (h : StrictKernel H) : Counterexample H := by
  obtain ⟨p,ε,hp,hε,_,hG⟩ := h.transfer
  exact ⟨p,ε,hp,hε,hG⟩

theorem StrictKernel.refutes_both (h : StrictKernel H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture := h.counterexample.both

end
end HG.KNRS

end


-- ===== module Projects.HG.KNRS.HalfLimit =====
section

/-! # Reduction to the one-coordinate face limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {X : A → Type} [∀ a, Fintype (X a)]
  (L : ∀ a, Half (X a))
  (ht : ∀ w, Tendsto (fun a => (L a).test w) l (𝓝 (faceProduct w)))

include ht in
theorem assembled_limit {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ) :
    Tendsto (fun a => finiteDensity graph (mainLaw (F := F) (L a) P ρ)
      (assembled (L a) P ρ F)) l (𝓝 (limitValue P ρ F)) := by
  simp_rw [density_expansion]
  unfold limitValue
  apply tendsto_finsetSum
  intro f _
  rw [← integrated_expansion]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro u _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ (fun γ _ => ht (observed u γ))

include ht in
theorem kernel_of_half_limit [l.NeBot] : StrictKernel graph := by
  obtain ⟨p,hp,P,ρ,hρ,hn⟩ := exists_negative_limit
  have hh := assembled_limit (F := ZMod p) L ht P ρ
  obtain ⟨a,ha⟩ := (hh.eventually (gt_mem_nhds hn)).exists
  exact (assembled_normalized (F := ZMod p) (L a) P ρ hρ.le).strict ha

end
end HG.KNRS.Tetra

end


-- ===== module Projects.HG.KNRS.OddFields =====
section

/-! # Realizing all one-coordinate limits along odd primes -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

open Module Filter Topology

namespace OddFields

def prime (i : ℕ) := (Nat.exists_infinite_primes (i+3)).choose
theorem large (i : ℕ) : i+3 ≤ prime i := (Nat.exists_infinite_primes (i+3)).choose_spec.1
instance primeFact (i : ℕ) : Fact (prime i).Prime :=
  ⟨(Nat.exists_infinite_primes (i+3)).choose_spec.2⟩

abbrev FieldAt (i : ℕ) := ZMod (prime i)
abbrev SpaceAt (D i : ℕ) := Fin D → FieldAt i

theorem odd (i : ℕ) : (2 : FieldAt i) ≠ 0 := by
  intro h
  have h2 : prime i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (prime i)).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  have := large i
  omega

def phase (i : ℕ) : Phase (FieldAt i) := (Phase.exists_of_odd (odd i)).some

theorem grows : Tendsto (fun i => (Fintype.card (FieldAt i) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  unfold FieldAt
  rw [ZMod.card]
  exact Nat.cast_le.mpr ((Nat.le_add_right i 3).trans (large i))

theorem dim (D i : ℕ) : finrank (FieldAt i) (SpaceAt D i) = D := by
  unfold SpaceAt
  rw [Module.finrank_pi,Fintype.card_fin]

abbrev Points (D i : ℕ) := Spatial (Sym (FieldAt i) (SpaceAt D i))

def layer (n i : ℕ) : Half (Points (24*(n+1)) i) :=
  walkHalf ((phase i).law (V := SpaceAt (24*(n+1)) i) n)

theorem layer_limit {n : ℕ} (hn : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ))
    (w : Step → PairState) :
    Tendsto (fun i => (layer n i).test w) atTop (𝓝 (faceProduct w)) := by
  have ht := Four.four_point FieldAt (SpaceAt (24*(n+1))) (dim _) (by omega) hn grows
    (pathMarker w)
  simp_rw [path_boundary] at ht
  simp_rw [layer,Phase.test_four _ n (dim _ _) w]
  exact ht

end OddFields

theorem strict_kernel : StrictKernel graph := by
  obtain ⟨n,hn⟩ := exists_nat_gt proportions.threshold
  have h : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by omega))
  exact kernel_of_half_limit (OddFields.layer n) (OddFields.layer_limit h)

end
end HG.KNRS.Tetra

end


-- ===== adapter =====

open MeasureTheory KNRSKernels

namespace OMA.SidAdapter
open LimitObjects

theorem homDensity_comap {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (e : V' ≃ V) (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (H.comap e).Adj]
    (W : Graphon) :
    graphonHomDensity (H.comap e) W = graphonHomDensity H W ∧
      (H.comap e).edgeFinset.card = H.edgeFinset.card := by
  have hmem : ∀ s ∈ (H.comap e).edgeFinset, Sym2.map e s ∈ H.edgeFinset := by
    intro s hs
    induction s using Sym2.inductionOn with
    | hf u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj,
        Sym2.map_mk] at hs ⊢
      exact hs
  have hmem' : ∀ s ∈ H.edgeFinset, Sym2.map e.symm s ∈ (H.comap e).edgeFinset := by
    intro s hs
    induction s using Sym2.inductionOn with
    | hf u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj,
        Sym2.map_mk, Equiv.apply_symm_apply] at hs ⊢
      exact hs
  have hleft : ∀ s ∈ (H.comap e).edgeFinset, Sym2.map e.symm (Sym2.map e s) = s := by
    intro s _
    rw [Sym2.map_map]
    simp
  have hright : ∀ s ∈ H.edgeFinset, Sym2.map e (Sym2.map e.symm s) = s := by
    intro s _
    rw [Sym2.map_map]
    simp
  refine ⟨?_, Finset.card_nbij' (Sym2.map e) (Sym2.map e.symm) hmem hmem' hleft hright⟩
  unfold graphonHomDensity graphonHomIntegrand
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : V => (volume : Measure UnitInterval)) e
  have hfun : ∀ x : V' → UnitInterval,
      (MeasurableEquiv.piCongrLeft (fun _ : V => UnitInterval) e x) = fun v => x (e.symm v) := by
    intro x
    funext v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp
  have key := hmp.integral_comp'
    (g := fun y : V → UnitInterval => ∏ s ∈ H.edgeFinset, W.evalEdge y s)
  simp only [hfun] at key
  have hprod : ∀ x : V' → UnitInterval,
      (∏ s ∈ (H.comap e).edgeFinset, W.evalEdge x s) =
        ∏ s ∈ H.edgeFinset, W.evalEdge (fun v => x (e.symm v)) s := by
    intro x
    apply Finset.prod_nbij' (Sym2.map e) (Sym2.map e.symm) hmem hmem' hleft hright
    intro s _
    induction s using Sym2.inductionOn with
    | hf u v => simp [Graphon.evalEdge]
  simp_rw [hprod]
  exact key

end OMA.SidAdapter

theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_conjecture_graphon := by
  intro hS
  classical
  obtain ⟨Ω, fi, μ, K, hK⟩ := HG.KNRS.Tetra.strict_kernel
  obtain ⟨p, hp⟩ := hK.spare
  letI : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  obtain ⟨f, hf⟩ := exists_measurePreserving_from_unitInterval μ
  let L : SymmetricKernel unitInterval := K.pullback f
  have hL : AdmissibleKernel volume L :=
    admissibleKernel_pullback_finite volume μ hf K hK.nonneg hK.psd
  have hM : KernelMarkov volume L := kernelMarkov_pullback_finite volume μ hf K hK.markov
  have hd : kernelDensity HG.KNRS.Tetra.graph volume L =
      finiteDensity HG.KNRS.Tetra.graph μ K :=
    kernelDensity_pullback_finite HG.KNRS.Tetra.graph volume μ hf K
  have hval : ∀ x y : Ω, p * K x y ∈ Set.Icc (0 : ℝ) 1 := fun x y =>
    ⟨mul_nonneg hp.1.1.le (hK.nonneg x y), by
      have h1 := hp.2 x y
      have h2 : 0 ≤ p * K x y := mul_nonneg hp.1.1.le (hK.nonneg x y)
      linarith⟩
  have hmeasR : Measurable (fun z : unitInterval × unitInterval => p * K (f z.1) (f z.2)) := by
    have h1 : Measurable (fun q : Ω × Ω => p * K q.1 q.2) := measurable_of_countable _
    exact h1.comp (hf.measurable.prodMap hf.measurable)
  let W : LimitObjects.Graphon :=
    { toFun := fun z => ⟨p * K (f z.1) (f z.2), hval _ _⟩
      measurable := hmeasR.subtype_mk
      symmetric := fun x y => by
        apply Subtype.ext
        show p * K (f x) (f y) = p * K (f y) (f x)
        rw [K.symm] }
  have hdens : LimitObjects.graphonHomDensity HG.KNRS.Tetra.graph W =
      kernelDensity HG.KNRS.Tetra.graph volume (L.scale p) := by
    unfold LimitObjects.graphonHomDensity kernelDensity LimitObjects.graphonHomIntegrand
    congr 1
    all_goals
      funext x
      apply Finset.prod_congr (by first | rfl | (congr 1; done) | (congr 1; exact Subsingleton.elim _ _))
      intro e _
      induction e using Sym2.inductionOn with
      | hf u v => rfl
  have hedge : LimitObjects.graphonEdgeDensity W = p := by
    have hint : Integrable (fun z : unitInterval × unitInterval => L z.1 z.2)
        (volume.prod volume) := hL.bounded.integrable le_top
    have hm := KernelRegular.mean_eq (show KernelRegular volume L 1 from hM) hint
    rw [kernelMean] at hm
    unfold LimitObjects.graphonEdgeDensity
    have : (fun z : LimitObjects.UnitInterval × LimitObjects.UnitInterval => ((W z : ℝ))) =
        fun z => p * L z.1 z.2 := rfl
    rw [this, integral_const_mul]
    change p * ∫ z : unitInterval × unitInterval, L z.1 z.2 ∂(volume.prod volume) = p
    rw [hm, mul_one]
  have hcard : HG.KNRS.Tetra.graph.edgeFinset.card = HG.KNRS.Tetra.graph.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let e : ULift.{u_1} HG.KNRS.Tetra.Node ≃ HG.KNRS.Tetra.Node := Equiv.ulift
  have hbip : (HG.KNRS.Tetra.graph.comap e).IsBipartite :=
    HG.KNRS.Tetra.bipartite.of_hom (SimpleGraph.Hom.comap e HG.KNRS.Tetra.graph)
  obtain ⟨hdc, hcc⟩ := OMA.SidAdapter.homDensity_comap e HG.KNRS.Tetra.graph W
  have h := hS (HG.KNRS.Tetra.graph.comap e) hbip W
  rw [hdc, hcc, hdens, hedge, kernelDensity_scale, hd, hcard] at h
  have hpos : 0 < p ^ HG.KNRS.Tetra.graph.edgeSet.ncard := pow_pos hp.1.1 _
  have hlt := mul_lt_of_lt_one_right hpos hK.strict
  linarith
