import OMAStatements.S_arxiv_1905_08683
import Mathlib

/-!
# Port of Qiyuan (Alex) Gu's counterexample to Graham's pebbling conjecture

The construction and the Lean proof below are adapted from Qiyuan Gu,
A counterexample to Graham’s pebbling conjecture, Hexagon 2612.02445.
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/2273d1cd1ffff8ccd9230c350328d8c99f511945/graham-pebbling/lean
Source and this port are licensed under Apache-2.0, see LICENSE.
The original project credits GPT-6.3 Astra, Claude Opus 5.5 and Claude Fable 5.2.
The definitions from Formal Conjectures are copyright 2025 The Formal Conjectures Authors.

Changes in this version include consolidating modules into one file, adapting to the pinned
Lean and Mathlib, and proving the equivalence with the local formulation in terms of
conservation equations and the reflexive transitive closure of moves.
-/

/- Ported from GrahamPebbling.FC -/
noncomputable section
/-!
# Pebbling definitions

Copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean` (Apache-2.0, Copyright 2025 The
Formal Conjectures Authors); the same text as in `Challenge.lean`.
-/



variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

namespace PebblingNumberConjecture

/--
A Pebble distribution is an assignment of zero or more pebbles to each of the vertices.
-/
def PebbleDistribution (V : Type) := V → ℕ

/--
The number of pebbles of a distribution is the total number summed over all vertices.
-/
def NumberOfPebbles [Fintype V] : (PebbleDistribution V) → ℕ := fun D => ∑ v, D v

/--
A pebbling move on a graph consists of choosing a vertex with at least two pebbles, removing
two pebbles from it, and adding one to an adjacent vertex (the second removed pebble is discarded
from play).
-/
def IsPebblingMove (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
    ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u)

/--
A pebble path is a series of pebbling moves.
-/
inductive PebblePath {α : Type} (r : α → α → Prop) : α → α → Type
  | refl (a : α) : PebblePath r a a
  | step {a b c : α} (p : PebblePath r a b) (h : r b c) : PebblePath r a c

/--
Indicates whether there exists a sequence of pebbling moves transforming one pebble distribution
to another.
-/
def ExistsPebblePath {α : Type} (r : α → α → Prop) (a b : α) : Prop :=
  Nonempty (PebblePath r a b)

/--
A pebble distribution `B` is reachable from another pebble distribution `A`, if there exists a
sequence of pebbling moves transforming the first into the second.
-/
def IsReachable (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
  ExistsPebblePath (IsPebblingMove G) A B

/--
The pebbling number of a graph `G`, is the lowest natural number `n` that satisfies the
following condition: Given any target or 'root' vertex in the graph and any initial
pebbles distribution with `n` pebbles on the graph, another pebble distribution is reachable
in which the designated root vertex has one or more pebbles.
-/
noncomputable def PebblingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }

theorem IsPebblingMove.refl (G : SimpleGraph V) (A : PebbleDistribution V) {v w : V} (hv : 2 ≤ A v)
    (hvw : G.Adj v w) :
    IsPebblingMove G A fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u :=
  ⟨v, w, hv, hvw, rfl⟩

@[simp]
theorem IsReachable.refl (G : SimpleGraph V) (A : PebbleDistribution V) : IsReachable G A A := by
  tauto

end PebblingNumberConjecture
end


/- Ported from GrahamPebbling.Graph -/
noncomputable section
/-!
# The graph H of the counterexample (Section 1 of COUNTEREXAMPLE.md)

Levels: x (level 0); one v for v in P, R, Z (level 1); low l j for a low line label
l in {u_p, u_z, k_qp} at level j + 2 (levels 2 .. L-1); high g j for a gate g at level
L + j (levels L .. D-1); s (level D).
-/

namespace PebblingLean

/-- The numerical parameters of the construction. They are kept as fields with equations so that
nothing ever tries to evaluate 2 ^ D. -/
structure Params where
  m : ℕ
  t : ℕ
  y : ℕ
  n : ℕ
  L : ℕ
  D : ℕ
  hm : m = 20
  ht : t = 10
  hy : y = 10 ^ 20
  hn : n = 10 ^ 9 * y
  hL : L = 100 * n
  hD : D = 10 * L

namespace Params
variable (P : Params)
/-- |Z| = n - 2m -/
def z : ℕ := P.n - 2 * P.m
/-- b = y - m -/
def b : ℕ := P.y - P.m
/-- r = n + b -/
def r : ℕ := P.n + P.b
/-- c = 0.36 y (exact, since y = 10^20). -/
def c : ℕ := 36 * P.y / 100
/-- c' = b - 1 - c -/
def c' : ℕ := P.b - 1 - P.c
/-- Q = 2 ^ D -/
def Q : ℕ := 2 ^ P.D

lemma n_pos : 0 < P.n := by rw [P.hn, P.hy]; positivity
lemma y_pos : 0 < P.y := by rw [P.hy]; positivity
lemma three_le_L : 3 ≤ P.L := by rw [P.hL, P.hn, P.hy]; norm_num
lemma L_lt_D : P.L < P.D := by rw [P.hD]; have := P.three_le_L; omega
lemma c_eq : P.c = 36 * 10 ^ 18 := by rw [c, P.hy]; norm_num
end Params

/-- The concrete parameters m = 20, t = 10, y = 10^20, n = 10^9 y, L = 100 n, D = 10 L.
(Chosen through Classical.choice so that the kernel never unfolds the fields and evaluates 2 ^ D;
all fields are fixed by the equations in Params.) -/
noncomputable def P0 : Params :=
  Classical.choice ⟨⟨20, 10, 10 ^ 20, 10 ^ 9 * 10 ^ 20, 100 * (10 ^ 9 * 10 ^ 20),
    10 * (100 * (10 ^ 9 * 10 ^ 20)), rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

variable (P : Params)

/-- Level-1 vertices: P (p i), R (q i), Z (z i). -/
inductive Base (P : Params) : Type
  | p (i : Fin P.n)
  | q (i : Fin P.y)
  | z (i : Fin P.z)
  deriving DecidableEq, Fintype

/-- Labels of the low vertical lines (levels 2 .. L-1): u_p, u_z, k_qp. -/
inductive Line (P : Params) : Type
  | up (i : Fin P.n)
  | uz (i : Fin P.z)
  | k (q : Fin P.y) (p : Fin P.n)
  deriving DecidableEq, Fintype

/-- The distinguished element p_* of P. -/
def pstar : Fin P.n := ⟨0, P.n_pos⟩

/-- The conditions on a gate (A, I, B): p_* ∈ A, (1), and type 1 or type 2. -/
def GateCond (g : Finset (Fin P.n) × Finset (Fin P.y) × Finset (Fin P.z)) : Prop :=
  pstar P ∈ g.1 ∧ g.1.card + 3 * g.2.1.card + 2 * g.2.2.card ≤ P.r - 1 ∧
  ((g.2.1.card ≤ P.c ∧ g.1.card + g.2.1.card + P.t ≤ P.n) ∨
   (2 * g.1.card ≤ P.n - P.m - 1 ∧ (g.2.1.card ≤ P.c' ∨ g.1.card + g.2.1.card ≤ P.b + P.t)))

instance : DecidablePred (GateCond P) := fun g => by unfold GateCond; infer_instance

/-- Gates. -/
def Gate : Type := {g : Finset (Fin P.n) × Finset (Fin P.y) × Finset (Fin P.z) // GateCond P g}

instance : DecidableEq (Gate P) := by unfold Gate; infer_instance
instance : Fintype (Gate P) := by unfold Gate; infer_instance

namespace Gate
variable {P}
def A (g : Gate P) : Finset (Fin P.n) := g.1.1
def I (g : Gate P) : Finset (Fin P.y) := g.1.2.1
def B (g : Gate P) : Finset (Fin P.z) := g.1.2.2
lemma pstar_mem (g : Gate P) : pstar P ∈ g.A := g.2.1
lemma card_le (g : Gate P) : g.A.card + 3 * g.I.card + 2 * g.B.card ≤ P.r - 1 := g.2.2.1
lemma cls (g : Gate P) :
    (g.I.card ≤ P.c ∧ g.A.card + g.I.card + P.t ≤ P.n) ∨
    (2 * g.A.card ≤ P.n - P.m - 1 ∧ (g.I.card ≤ P.c' ∨ g.A.card + g.I.card ≤ P.b + P.t)) :=
  g.2.2.2
/-- Build a gate from data and proofs. -/
def mk' (A : Finset (Fin P.n)) (I : Finset (Fin P.y)) (B : Finset (Fin P.z))
    (h : GateCond P (A, I, B)) : Gate P := ⟨(A, I, B), h⟩
@[simp] lemma mk'_A (A I B h) : (mk' (P := P) A I B h).A = A := rfl
@[simp] lemma mk'_I (A I B h) : (mk' (P := P) A I B h).I = I := rfl
@[simp] lemma mk'_B (A I B h) : (mk' (P := P) A I B h).B = B := rfl
end Gate

variable {P}

/-- v ∈ P ∪ Z (the level-1 clique). -/
def Base.inPZ : Base P → Prop
  | .p _ => True
  | .q _ => False
  | .z _ => True

/-- The level-1 neighbours of a low line (its level-2 vertex is adjacent to them). -/
def Line.base : Line P → Base P → Prop
  | .up i, v => v = .p i
  | .uz i, v => v = .z i
  | .k q p, v => v = .q q ∨ v = .p p

/-- The line passes through the gate (its level-(L-1) vertex is adjacent to the gate's level-L
vertex): u_v for v ∈ A ∪ B, k_qp for q ∈ I, p ∈ A. -/
def Line.through : Line P → Gate P → Prop
  | .up i, g => i ∈ g.A
  | .uz i, g => i ∈ g.B
  | .k q p, g => q ∈ g.I ∧ p ∈ g.A

variable (P)

/-- Vertices of H. low l j is at level j + 2, high g j at level L + j. -/
inductive Vtx (P : Params) : Type
  | x
  | one (v : Base P)
  | low (l : Line P) (j : Fin (P.L - 2))
  | high (g : Gate P) (j : Fin (P.D - P.L))
  | s
  deriving DecidableEq, Fintype

variable {P}

/-- The level. -/
def Vtx.lev : Vtx P → ℕ
  | .x => 0
  | .one _ => 1
  | .low _ j => j.val + 2
  | .high _ j => P.L + j.val
  | .s => P.D

/-- One orientation of every edge of H (symmetrised by SimpleGraph.fromRel). -/
def Edge : Vtx P → Vtx P → Prop
  | .x, .one _ => True
  | .one a, .one b => a.inPZ ∧ b.inPZ
  | .one a, .low l j => j.val = 0 ∧ l.base a
  | .low l j, .low l' j' => (l = l' ∧ j'.val = j.val + 1) ∨ j = j'
  | .low l j, .high g j' => j.val + 3 = P.L ∧ j'.val = 0 ∧ l.through g
  | .high g j, .high g' j' => (g = g' ∧ j'.val = j.val + 1) ∨ j = j'
  | .high _ j, .s => j.val + 1 = P.D - P.L
  | _, _ => False

variable (P)

/-- The graph H. -/
def H : SimpleGraph (Vtx P) := SimpleGraph.fromRel (Edge (P := P))

/-- K₂. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

variable {P}

lemma H_adj {u v : Vtx P} : (H P).Adj u v ↔ u ≠ v ∧ (Edge u v ∨ Edge v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Adjacency lemmas -/

lemma adj_x_one (v : Base P) : (H P).Adj .x (.one v) := H_adj.2 ⟨by simp, Or.inl trivial⟩

lemma adj_one_one {a b : Base P} (ha : a.inPZ) (hb : b.inPZ) (hab : a ≠ b) :
    (H P).Adj (.one a) (.one b) :=
  H_adj.2 ⟨by simpa using hab, Or.inl ⟨ha, hb⟩⟩

lemma adj_one_low {a : Base P} {l : Line P} (h : l.base a) (j : Fin (P.L - 2)) (hj : j.val = 0) :
    (H P).Adj (.one a) (.low l j) :=
  H_adj.2 ⟨by simp, Or.inl ⟨hj, h⟩⟩

lemma adj_low_succ (l : Line P) (j j' : Fin (P.L - 2)) (h : j'.val = j.val + 1) :
    (H P).Adj (.low l j) (.low l j') :=
  H_adj.2 ⟨by intro e; cases e; omega, Or.inl (Or.inl ⟨rfl, h⟩)⟩

lemma adj_low_same {l l' : Line P} (hl : l ≠ l') (j : Fin (P.L - 2)) :
    (H P).Adj (.low l j) (.low l' j) :=
  H_adj.2 ⟨by intro e; cases e; exact hl rfl, Or.inl (Or.inr rfl)⟩

lemma adj_low_high {l : Line P} {g : Gate P} (h : l.through g) (j : Fin (P.L - 2))
    (hj : j.val + 3 = P.L) (j' : Fin (P.D - P.L)) (hj' : j'.val = 0) :
    (H P).Adj (.low l j) (.high g j') :=
  H_adj.2 ⟨by simp, Or.inl ⟨hj, hj', h⟩⟩

lemma adj_high_succ (g : Gate P) (j j' : Fin (P.D - P.L)) (h : j'.val = j.val + 1) :
    (H P).Adj (.high g j) (.high g j') :=
  H_adj.2 ⟨by intro e; cases e; omega, Or.inl (Or.inl ⟨rfl, h⟩)⟩

lemma adj_high_same {g g' : Gate P} (hg : g ≠ g') (j : Fin (P.D - P.L)) :
    (H P).Adj (.high g j) (.high g' j) :=
  H_adj.2 ⟨by intro e; cases e; exact hg rfl, Or.inl (Or.inr rfl)⟩

lemma adj_high_s (g : Gate P) (j : Fin (P.D - P.L)) (hj : j.val + 1 = P.D - P.L) :
    (H P).Adj (.high g j) .s :=
  H_adj.2 ⟨by simp, Or.inl hj⟩

end PebblingLean
end


/- Ported from GrahamPebbling.Tokens -/
noncomputable section
/-!
# Pebble provenance tokens

If a distribution D is reachable from C0, every pebble of D can be traced back to a set of
initial pebbles (a "token" (v, L) with L ≤ C0, the leaves of its merge tree). Any predicate
Good on tokens that holds for single initial pebbles and is preserved by merging two tokens at u
into one at a neighbour v holds for some token at every occupied vertex of D.
-/

namespace PebblingLean
open PebblingNumberConjecture

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem token_invariant (C₀ : V → ℕ) (Good : V → (V → ℕ) → Prop)
    (hleaf : ∀ v, 1 ≤ C₀ v → Good v (Pi.single v 1))
    (hstep : ∀ u v L₁ L₂, G.Adj u v → Good u L₁ → Good u L₂ → L₁ + L₂ ≤ C₀ →
      Good v (L₁ + L₂))
    {D : PebbleDistribution V} (hD : IsReachable G C₀ D) {v : V} (hv : 1 ≤ D v) :
    ∃ L, L ≤ C₀ ∧ Good v L := by
  obtain ⟨p⟩ := hD
  have key : ∀ {D : PebbleDistribution V}, PebblePath (IsPebblingMove G) C₀ D →
      ∃ T : Multiset (V × (V → ℕ)), (∀ a ∈ T, Good a.1 a.2) ∧ (T.map Prod.snd).sum ≤ C₀ ∧
        ∀ w, (T.map Prod.fst).count w = D w := by
    intro D p
    induction p with
    | refl =>
      refine ⟨Finset.univ.val.bind (fun w => Multiset.replicate (C₀ w) (w, Pi.single w 1)),
        ?_, ?_, ?_⟩
      · intro a ha
        simp only [Multiset.mem_bind, Multiset.mem_replicate] at ha
        obtain ⟨w, -, hw, rfl⟩ := ha
        exact hleaf w (Nat.one_le_iff_ne_zero.2 hw)
      · apply le_of_eq
        ext w
        simp [Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
          Multiset.sum_replicate, Finset.sum_apply, Pi.single_apply]
      · intro w
        simp [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
          Multiset.count_replicate]
    | step p h ih =>
      obtain ⟨T, hgood, hsum, hcount⟩ := ih
      obtain ⟨a, w, ha2, hadj, rfl⟩ := h
      have haw : a ≠ w := G.ne_of_adj hadj
      have h1 : a ∈ T.map Prod.fst := by
        rw [← Multiset.count_pos, hcount]; omega
      obtain ⟨t1, ht1, ht1a⟩ := Multiset.mem_map.1 h1
      obtain ⟨T1, rfl⟩ : ∃ T1, T = t1 ::ₘ T1 := ⟨T.erase t1, (Multiset.cons_erase ht1).symm⟩
      have h2 : a ∈ T1.map Prod.fst := by
        have := hcount a
        rw [Multiset.map_cons, ht1a, Multiset.count_cons_self] at this
        rw [← Multiset.count_pos]; omega
      obtain ⟨t2, ht2, ht2a⟩ := Multiset.mem_map.1 h2
      obtain ⟨T2, rfl⟩ : ∃ T2, T1 = t2 ::ₘ T2 := ⟨T1.erase t2, (Multiset.cons_erase ht2).symm⟩
      have hs : (((t1 ::ₘ t2 ::ₘ T2).map Prod.snd).sum) = t1.2 + t2.2 + (T2.map Prod.snd).sum := by
        simp [add_assoc]
      refine ⟨(w, t1.2 + t2.2) ::ₘ T2, ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · have g1 := hgood t1 (Multiset.mem_cons_self _ _)
          have g2 := hgood t2 (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          rw [ht1a] at g1; rw [ht2a] at g2
          refine hstep a w t1.2 t2.2 hadj g1 g2 ?_
          refine le_trans ?_ hsum
          rw [hs]; intro u; simp
        · exact hgood x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
      · simpa [hs, add_assoc] using hsum
      · intro u
        have := hcount u
        simp only [Multiset.map_cons, Multiset.count_cons, ht1a, ht2a] at this ⊢
        rcases eq_or_ne u w with rfl | huw <;> rcases eq_or_ne u a with rfl | hua <;>
          simp_all <;> omega
  obtain ⟨T, hgood, hsum, hcount⟩ := key p
  have hmem : v ∈ T.map Prod.fst := by rw [← Multiset.count_pos, hcount]; omega
  obtain ⟨t, ht, htv⟩ := Multiset.mem_map.1 hmem
  refine ⟨t.2, ?_, htv ▸ hgood t ht⟩
  obtain ⟨T1, rfl⟩ : ∃ T1, T = t ::ₘ T1 := ⟨T.erase t, (Multiset.cons_erase ht).symm⟩
  refine le_trans ?_ hsum
  intro u
  simp

end PebblingLean
end


/- Ported from GrahamPebbling.Sec2 -/
noncomputable section
/-!
# Section 2: an unsolvable distribution of 2Q pebbles on K₂ □ H
-/

namespace PebblingLean
open PebblingNumberConjecture
open scoped Classical

section

variable {P : Params}

/-! ### Numerical values -/

namespace Params
variable (P : Params)
lemma m_val : P.m = 20 := P.hm
lemma t_val : P.t = 10 := P.ht
lemma y_val : P.y = 100000000000000000000 := by rw [P.hy]; norm_num
lemma n_val : P.n = 100000000000000000000000000000 := by rw [P.hn, P.hy]; norm_num
lemma z_val : P.z = 99999999999999999999999999960 := by rw [z, P.n_val, P.m_val]
lemma b_val : P.b = 99999999999999999980 := by rw [b, P.y_val, P.m_val]
lemma r_val : P.r = 100000000099999999999999999980 := by rw [r, P.n_val, P.b_val]
lemma c_val : P.c = 36000000000000000000 := by rw [c, P.y_val]
lemma c'_val : P.c' = 63999999999999999979 := by rw [c', P.b_val, P.c_val]
lemma L_eq : P.L = 100 * P.n := P.hL
lemma D_eq : P.D = 10 * P.L := P.hD

/-- 16 n < 2 ^ L -/
lemma sixteen_n_lt : 16 * P.n < 2 ^ P.L := by
  have h1 : P.n < 2 ^ P.n := Nat.lt_two_pow_self
  have h2 : 2 ^ (P.n + 4) ≤ 2 ^ P.L := Nat.pow_le_pow_right (by norm_num) (by rw [P.hL]; have := P.n_pos; omega)
  rw [pow_add] at h2; omega

lemma two_pow_L_le_D (j : ℕ) (hj : P.L + j ≤ P.D) : 2 ^ P.L ≤ 2 ^ P.D :=
  Nat.pow_le_pow_right (by norm_num) (by omega)
end Params

/-! ### Sums over Base and Vtx -/

/-- Base P ≃ Fin n ⊕ Fin y ⊕ Fin z -/
def Base.equiv : Base P ≃ Fin P.n ⊕ Fin P.y ⊕ Fin P.z where
  toFun
    | .p i => .inl i
    | .q i => .inr (.inl i)
    | .z i => .inr (.inr i)
  invFun
    | .inl i => .p i
    | .inr (.inl i) => .q i
    | .inr (.inr i) => .z i
  left_inv b := by cases b <;> rfl
  right_inv s := by rcases s with i | i | i <;> rfl

lemma sum_base {M : Type*} [AddCommMonoid M] (f : Base P → M) :
    ∑ b, f b = ∑ i, f (.p i) + ∑ i, f (.q i) + ∑ i, f (.z i) := by
  rw [← (Base.equiv (P := P)).symm.sum_comp f]
  simp [Fintype.sum_sum_type, Base.equiv, add_assoc]

lemma sum_vtx_of_supp {M : Type*} [AddCommMonoid M] (f : Vtx P → M)
    (hf : ∀ v, (∀ b, v ≠ .one b) → v ≠ .x → f v = 0) :
    ∑ v, f v = f .x + ∑ b, f (.one b) := by
  let e : Option (Base P) → Vtx P := fun o => o.elim .x .one
  have he : Function.Injective e := by
    intro a b h; cases a <;> cases b <;> simp_all [e]
  rw [← Fintype.sum_of_injective e he (fun o => f (e o)) f ?_ (fun _ => rfl)]
  · simp [Fintype.sum_option, e]
  · intro v hv
    apply hf
    · intro b hb; exact hv ⟨some b, hb.symm⟩
    · intro hx; exact hv ⟨none, hx.symm⟩

lemma sum_ite_card' {α : Type*} [Fintype α] (p : α → Prop) {inst : DecidablePred p}
    (A : Finset α) (hA : ∀ i, p i ↔ i ∈ A) (c : ℕ) :
    (∑ i, @ite ℕ (p i) (inst i) c 0) = c * A.card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext i; simp [Finset.mem_filter, hA]

/-! ### The product graph, prices, the distribution C0 -/

/-- Vertices of K₂ □ H. -/
abbrev V2 (P : Params) := Fin 2 × Vtx P

/-- K₂ □ H -/
abbrev G2 (P : Params) : SimpleGraph (V2 P) := K2 □ H P

/-- price 2 ^ (ε + ℓ(v)) -/
def pr (w : V2 P) : ℕ := 2 ^ (w.1.val + w.2.lev)

/-- the source (0, x) -/
def src : V2 P := (0, .x)
/-- the target (1, s) -/
def tgt : V2 P := (1, .s)

/-- the positions of the helpers -/
def helperB : Fin 2 → Base P → Prop
  | ε, .p _ => ε = 0
  | _, .q _ => True
  | ε, .z _ => ε = 1

/-- The unsolvable distribution: 2Q - 2r on (0,x), one on each of {0}×(P ∪ R) and {1}×(R ∪ Z). -/
noncomputable def C0 (w : V2 P) : ℕ :=
  match w.2 with
  | .x => if w.1 = 0 then 2 * P.Q - 2 * P.r else 0
  | .one b => if helperB w.1 b then 1 else 0
  | _ => 0

@[simp] lemma C0_src : C0 (src : V2 P) = 2 * P.Q - 2 * P.r := by simp [C0, src]
@[simp] lemma C0_x0 : C0 (((0 : Fin 2), Vtx.x) : V2 P) = 2 * P.Q - 2 * P.r := by simp [C0]
@[simp] lemma C0_x1 : C0 ((1, .x) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_one (ε : Fin 2) (b : Base P) : C0 ((ε, .one b) : V2 P) = if helperB ε b then 1 else 0 := by
  simp [C0]
@[simp] lemma C0_low (ε : Fin 2) (l : Line P) (j) : C0 ((ε, .low l j) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_high (ε : Fin 2) (g : Gate P) (j) : C0 ((ε, .high g j) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_s (ε : Fin 2) : C0 ((ε, .s) : V2 P) = 0 := by simp [C0]

lemma r_le_Q : P.r ≤ P.Q := by
  have h1 : P.r ≤ 2 * P.n := by rw [P.r_val, P.n_val]; norm_num
  have h2 : 2 * P.n < 2 ^ P.L := by have := P.sixteen_n_lt; omega
  have h3 := P.two_pow_L_le_D 0 (by have := P.L_lt_D; omega)
  unfold Params.Q; omega

lemma sum_C0 : ∑ w : V2 P, C0 w = 2 * P.Q := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [sum_vtx_of_supp (fun v => C0 ((0 : Fin 2), v)), sum_vtx_of_supp (fun v => C0 ((1 : Fin 2), v))]
  · simp only [C0_one, C0_x0, C0_x1]
    rw [sum_base, sum_base]
    simp [helperB, Finset.card_univ, Fintype.card_fin]
    have := (r_le_Q (P := P))
    have hr : P.r = P.n + P.y - P.m := by rw [Params.r, Params.b]; have := P.y_val; have := P.m_val; omega
    have hz : P.z = P.n - 2 * P.m := rfl
    have := P.y_val; have := P.m_val; have := P.n_val
    omega
  all_goals
    intro v h1 h2
    rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp_all


/-! ### Cones -/

/-- the base vertices whose helpers can advance to a vertex -/
def GB (g : Gate P) : Base P → Prop
  | .p i => i ∈ g.A
  | .q i => i ∈ g.I
  | .z i => i ∈ g.B

/-- base set of a vertex of H -/
def Bset : Vtx P → Base P → Prop
  | .x, _ => False
  | .one a, b => b = a
  | .low l _, b => l.base b
  | .high g _, b => GB g b
  | .s, _ => True

/-- the helper positions (ε', one b) with ε' ≤ ε and B b -/
def coneP (ε : Fin 2) (B : Base P → Prop) (w : V2 P) : Prop :=
  match w.2 with
  | .one b => w.1 ≤ ε ∧ B b
  | _ => False

/-- the cone of a vertex -/
def inCone (u : V2 P) : V2 P → Prop := coneP u.1 (Bset u.2)

lemma not_coneP_src (ε : Fin 2) (B : Base P → Prop) : ¬ coneP ε B (src : V2 P) := by
  simp [coneP, src]

/-- price of a distribution -/
def price (L : V2 P → ℕ) : ℕ := ∑ w, L w * pr w

/-- price of the part inside a cone -/
def sumIn (K : V2 P → Prop) (L : V2 P → ℕ) : ℕ := ∑ w, if K w then L w * pr w else 0

/-- price of the helpers outside a cone -/
def sumOut (K : V2 P → Prop) (L : V2 P → ℕ) : ℕ := ∑ w, if w ≠ src ∧ ¬ K w then L w * pr w else 0

lemma pr_src : pr (src : V2 P) = 1 := by simp [pr, src, Vtx.lev]

lemma price_add (L₁ L₂ : V2 P → ℕ) : price (L₁ + L₂) = price L₁ + price L₂ := by
  simp [price, add_mul, Finset.sum_add_distrib]

lemma sumOut_add (K : V2 P → Prop) (L₁ L₂ : V2 P → ℕ) :
    sumOut K (L₁ + L₂) = sumOut K L₁ + sumOut K L₂ := by
  simp only [sumOut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [add_mul]

lemma sumIn_add (K : V2 P → Prop) (L₁ L₂ : V2 P → ℕ) :
    sumIn K (L₁ + L₂) = sumIn K L₁ + sumIn K L₂ := by
  simp only [sumIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [add_mul]

lemma sumIn_mono (K : V2 P → Prop) {L L' : V2 P → ℕ} (h : L ≤ L') : sumIn K L ≤ sumIn K L' := by
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · exact Nat.mul_le_mul_right _ (h w)
  · exact le_rfl

lemma sumIn_mono_K {K K' : V2 P → Prop} (hK : ∀ w, K w → K' w) (L : V2 P → ℕ) :
    sumIn K L ≤ sumIn K' L := by
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : K w
  · simp [h, hK w h]
  · simp [h]

lemma price_split (K : V2 P → Prop) (hK : ¬ K src) (L : V2 P → ℕ) :
    price L = L src + sumIn K L + sumOut K L := by
  have : ∀ w, L w * pr w = (if w = src then L w * pr w else 0) + (if K w then L w * pr w else 0)
      + (if w ≠ src ∧ ¬ K w then L w * pr w else 0) := by
    intro w
    by_cases h1 : w = src
    · subst h1; simp [hK]
    · by_cases h2 : K w <;> simp [h1, h2]
  rw [price, Finset.sum_congr rfl (fun w _ => this w), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [pr_src, sumIn, sumOut]

lemma sumOut_le (K K' : V2 P → Prop) (L : V2 P → ℕ) :
    sumOut K' L ≤ sumOut K L + sumIn (fun w => K w ∧ ¬ K' w) L := by
  rw [sumOut, sumOut, sumIn, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h1 : w ≠ src <;> by_cases h2 : K w <;> by_cases h3 : K' w <;> simp [h1, h2, h3]

/-- the per-base weight of the helpers in columns ≤ ε -/
noncomputable def bw (ε : Fin 2) (b : Base P) : ℕ :=
  ∑ ε' : Fin 2, if ε' ≤ ε then C0 ((ε', .one b) : V2 P) * pr ((ε', .one b) : V2 P) else 0

lemma sumIn_coneP_C0 (ε : Fin 2) (B : Base P → Prop) :
    sumIn (coneP ε B) C0 = ∑ b, if B b then bw ε b else 0 := by
  rw [sumIn, Fintype.sum_prod_type]
  have h : ∀ ε' : Fin 2, (∑ v : Vtx P, if coneP ε B ((ε', v) : V2 P) then C0 ((ε', v) : V2 P) * pr ((ε', v) : V2 P) else 0)
      = ∑ b, if ε' ≤ ε ∧ B b then C0 ((ε', .one b) : V2 P) * pr ((ε', .one b) : V2 P) else 0 := by
    intro ε'
    rw [sum_vtx_of_supp]
    · simp [coneP]
    · intro v h1 h2
      rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp_all [coneP]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : B b <;> simp [hb, bw]

lemma bw_p (ε : Fin 2) (i : Fin P.n) : bw ε (.p i) = 2 := by
  fin_cases ε <;> simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_q0 (i : Fin P.y) : bw 0 (.q i) = 2 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_q1 (i : Fin P.y) : bw 1 (.q i) = 6 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_z0 (i : Fin P.z) : bw 0 (.z i) = 0 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_z1 (i : Fin P.z) : bw 1 (.z i) = 4 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]

lemma bw_le (ε : Fin 2) (b : Base P) : bw ε b ≤ 6 := by
  fin_cases ε <;> rcases b with i | i | i <;>
    simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]

lemma bw_mono (b : Base P) (ε : Fin 2) : bw ε b ≤ bw 1 b := by
  fin_cases ε <;> rcases b with i | i | i <;>
    simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]

/-- total price of all helpers -/
def Wt (P : Params) : ℕ := 2 * P.n + 6 * P.y + 4 * P.z

lemma sum_bw1 : ∑ b : Base P, bw 1 b = Wt P := by
  rw [sum_base]; simp [bw_p, bw_q1, bw_z1, Wt]; ring

lemma Wt_lt : Wt P < 2 ^ P.L := by
  have := P.sixteen_n_lt
  have := P.n_val; have := P.y_val; have := P.z_val
  unfold Wt; omega

lemma sumIn_coneP_C0_le_Wt (ε : Fin 2) (B : Base P → Prop) : sumIn (coneP ε B) C0 ≤ Wt P := by
  rw [sumIn_coneP_C0, ← sum_bw1]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs
  · exact bw_mono b ε
  · exact Nat.zero_le _

/-- every helper is in the full cone of column 1 -/
lemma sumOut_le_Wt (K : V2 P → Prop) {L : V2 P → ℕ} (hL : L ≤ C0) : sumOut K L ≤ Wt P := by
  refine le_trans ?_ (sumIn_coneP_C0_le_Wt 1 (fun _ => True))
  refine le_trans ?_ (sumIn_mono _ hL)
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : w ≠ src ∧ ¬ K w
  · rw [if_pos h]
    rcases w with ⟨ε, v⟩
    rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
    · fin_cases ε
      · exact absurd rfl h.1
      · have := hL (1, .x); simp at this; simp [this]
    · simp only [coneP]; fin_cases ε <;> simp
    · have := hL (ε, .low l j); simp at this; simp [this]
    · have := hL (ε, .high g j); simp at this; simp [this]
    · have := hL (ε, .s); simp at this; simp [this]
  · rw [if_neg h]; exact Nat.zero_le _


/-! ### Cone weights of single vertices -/

lemma inCone_C0_eq (u : V2 P) :
    sumIn (inCone u) C0 = ∑ b, if Bset u.2 b then bw u.1 b else 0 :=
  sumIn_coneP_C0 _ _

lemma cone_x (ε : Fin 2) : sumIn (inCone ((ε, .x) : V2 P)) C0 = 0 := by
  rw [inCone_C0_eq]; simp [Bset]

lemma cone_one (ε : Fin 2) (a : Base P) : sumIn (inCone ((ε, .one a) : V2 P)) C0 = bw ε a := by
  rw [inCone_C0_eq, Fintype.sum_eq_single a (fun b hb => by simp [Bset, hb])]
  simp [Bset]

lemma cone_low (ε : Fin 2) (l : Line P) (j : Fin (P.L - 2)) :
    sumIn (inCone ((ε, .low l j) : V2 P)) C0 ≤ 4 * 2 ^ ε.val := by
  rw [inCone_C0_eq]
  rcases l with i | i | ⟨q, p⟩
  · rw [Fintype.sum_eq_single (Base.p i) (fun b hb => by simp [Bset, Line.base, hb])]
    simp only [Bset, Line.base, if_true, bw_p]
    fin_cases ε <;> simp
  · rw [Fintype.sum_eq_single (Base.z i) (fun b hb => by simp [Bset, Line.base, hb])]
    simp only [Bset, Line.base, if_true]
    fin_cases ε <;> simp [bw_z0, bw_z1]
  · rw [Fintype.sum_eq_add (Base.q q) (Base.p p) (by simp)
      (fun b hb => by simp [Bset, Line.base, hb.1, hb.2])]
    simp only [Bset, Line.base, true_or, or_true, if_true, bw_p]
    fin_cases ε <;> simp [bw_q0, bw_q1]

lemma cone_high (ε : Fin 2) (g : Gate P) (j : Fin (P.D - P.L)) :
    sumIn (inCone ((ε, .high g j) : V2 P)) C0 ≤ Wt P :=
  sumIn_coneP_C0_le_Wt _ _

lemma pr_mk (ε : Fin 2) (v : Vtx P) : pr ((ε, v) : V2 P) = 2 ^ (ε.val + v.lev) := rfl

/-- (VB1) cone weight ≤ 3/2 of the price -/
lemma VB1 (ε : Fin 2) (a : Vtx P) (ha : a ≠ .s) :
    2 * sumIn (inCone ((ε, a) : V2 P)) C0 ≤ 3 * pr ((ε, a) : V2 P) := by
  rw [pr_mk]
  rcases a with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rw [cone_x]; omega
  · rw [cone_one]; simp only [Vtx.lev]
    fin_cases ε <;> rcases b with i | i | i <;> simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]
  · have h1 := cone_low ε l j
    have h2 : 2 ^ ε.val * 4 ≤ 2 ^ (ε.val + (j.val + 2)) := by
      rw [pow_add, pow_add]; have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow; nlinarith
    simp only [Vtx.lev]; omega
  · have h1 := cone_high ε g j
    have h2 := (Wt_lt (P := P))
    have h3 : 2 ^ P.L ≤ 2 ^ (ε.val + (P.L + j.val)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Vtx.lev]; omega
  · exact absurd rfl ha

/-- (VB2) cone weight ≤ the price, away from R -/
lemma VB2 (ε : Fin 2) (a : Vtx P) (ha : a ≠ .s) (hq : ∀ i, a ≠ .one (.q i)) :
    sumIn (inCone ((ε, a) : V2 P)) C0 ≤ pr ((ε, a) : V2 P) := by
  rw [pr_mk]
  rcases a with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rw [cone_x]; exact Nat.zero_le _
  · rw [cone_one]; simp only [Vtx.lev]
    rcases b with i | i | i
    · fin_cases ε <;> simp [bw_p]
    · exact absurd rfl (hq i)
    · fin_cases ε <;> simp [bw_z0, bw_z1]
  · have h1 := cone_low ε l j
    have h2 : 2 ^ ε.val * 4 ≤ 2 ^ (ε.val + (j.val + 2)) := by
      rw [pow_add, pow_add]; have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow; nlinarith
    simp only [Vtx.lev]; omega
  · have h1 := cone_high ε g j
    have h2 := (Wt_lt (P := P))
    have h3 : 2 ^ P.L ≤ 2 ^ (ε.val + (P.L + j.val)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Vtx.lev]; omega
  · exact absurd rfl ha

/-! ### Edges of H -/

lemma base_through {l : Line P} {g : Gate P} (h : l.through g) {c : Base P} (hc : l.base c) :
    GB g c := by
  rcases l with i | i | ⟨q, p⟩ <;> simp only [Line.base, Line.through] at h hc
  · subst hc; exact h
  · subst hc; exact h
  · rcases hc with rfl | rfl
    · exact h.1
    · exact h.2

lemma edge_fwd {a b : Vtx P} (h : Edge a b) (hb : b ≠ .s) :
    (b.lev = a.lev + 1 ∧ ∀ c, Bset a c → Bset b c) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) := by
  rcases a with _ | a | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> rcases b with _ | b | ⟨l', j'⟩ | ⟨g', j'⟩ | _ <;>
    simp only [Edge] at h
  · exact Or.inl ⟨rfl, fun c hc => hc.elim⟩
  · refine Or.inr ⟨rfl, fun i hi => ?_⟩
    cases hi; exact h.1
  · refine Or.inl ⟨by simp [Vtx.lev, h.1], fun c hc => ?_⟩
    simp only [Bset] at hc ⊢; subst hc; exact h.2
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl ⟨by simp [Vtx.lev, hj], fun c hc => hc⟩
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · refine Or.inl ⟨by simp only [Vtx.lev]; omega, fun c hc => base_through h.2.2 hc⟩
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl ⟨by simp only [Vtx.lev]; omega, fun c hc => hc⟩
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact absurd rfl hb

lemma edge_bwd {a b : Vtx P} (h : Edge b a) (ha : a ≠ .s) :
    (b.lev + 1 = a.lev) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) := by
  rcases b with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> rcases a with _ | a | ⟨l', j'⟩ | ⟨g', j'⟩ | _ <;>
    simp only [Edge] at h
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun i hi => ?_⟩
    cases hi; exact h.2
  · exact Or.inl (by simp [Vtx.lev, h.1])
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl (by simp [Vtx.lev, hj])
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact Or.inl (by simp only [Vtx.lev]; omega)
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl (by simp only [Vtx.lev]; omega)
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact absurd rfl ha

lemma edge_class {a b : Vtx P} (h : (H P).Adj a b) (ha : a ≠ .s) (hb : b ≠ .s) :
    (b.lev = a.lev + 1 ∧ ∀ c, Bset a c → Bset b c) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) ∨
      b.lev + 1 = a.lev := by
  rcases (H_adj.1 h).2 with h | h
  · rcases edge_fwd h hb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases edge_bwd h ha with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- the top index of the high part -/
def topJ (P : Params) : Fin (P.D - P.L) := ⟨P.D - P.L - 1, by have := P.L_lt_D; omega⟩

lemma adj_to_s {a : Vtx P} (h : (H P).Adj a .s) : ∃ g, a = .high g (topJ P) := by
  rcases (H_adj.1 h).2 with h | h
  · rcases a with _ | a | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp only [Edge] at h
    refine ⟨g, ?_⟩
    congr 1; ext; simp only [topJ]; omega
  · simp [Edge] at h

lemma lev_topJ (g : Gate P) : (Vtx.high g (topJ P)).lev + 1 = P.D := by
  simp only [Vtx.lev, topJ]; have := P.L_lt_D; omega

/-! ### Two gates: inequality (3) -/

lemma gate_union (g₁ g₂ : Gate P) : (g₁.A ∪ g₂.A).card + (g₁.I ∪ g₂.I).card ≤ P.r - 1 := by
  have hAU : (g₁.A ∪ g₂.A).card ≤ P.n := by
    simpa using Finset.card_le_univ (g₁.A ∪ g₂.A)
  have hIU : (g₁.I ∪ g₂.I).card ≤ P.y := by
    simpa using Finset.card_le_univ (g₁.I ∪ g₂.I)
  have hA : (g₁.A ∪ g₂.A).card + 1 ≤ g₁.A.card + g₂.A.card := by
    rw [← Finset.card_union_add_card_inter]
    have : 0 < (g₁.A ∩ g₂.A).card :=
      Finset.card_pos.2 ⟨pstar P, Finset.mem_inter.2 ⟨g₁.pstar_mem, g₂.pstar_mem⟩⟩
    omega
  have hI : (g₁.I ∪ g₂.I).card ≤ g₁.I.card + g₂.I.card := Finset.card_union_le _ _
  have c1 := g₁.cls; have c2 := g₂.cls
  simp only [P.r_val, P.c_val, P.n_val, P.m_val, P.t_val, P.c'_val, P.b_val, P.y_val] at c1 c2 hAU hIU ⊢
  omega

/-! ### The invariant -/

/-- (0, s) -/
def s0 : V2 P := (0, .s)

/-- The invariant on tokens. -/
def Good (u : V2 P) (L : V2 P → ℕ) : Prop :=
  if u = tgt then False
  else if u = s0 then
    ∃ g : Gate P, pr (s0 : V2 P) + sumOut (inCone ((0, .high g (topJ P)) : V2 P)) L ≤ price L
  else pr u + sumOut (inCone u) L ≤ price L

lemma not_inCone_src (u : V2 P) : ¬ inCone u src := not_coneP_src _ _

lemma good_leaf (w : V2 P) (hw : 1 ≤ C0 w) : Good w (Pi.single w 1) := by
  have hprice : price (Pi.single w 1) = pr w := by
    simp [price, Pi.single_apply]
  have hout : sumOut (inCone w) (Pi.single w 1) = 0 := by
    rw [sumOut, Finset.sum_eq_single w]
    · rcases w with ⟨ε, v⟩
      rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
      · fin_cases ε
        · simp [src]
        · simp at hw
      · simp [inCone, coneP, Bset]
      · simp at hw
      · simp at hw
      · simp at hw
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h1 : w ≠ tgt := by rintro rfl; simp [tgt] at hw
  have h2 : w ≠ s0 := by rintro rfl; simp [s0] at hw
  simp [Good, h1, h2, hprice, hout]

lemma cone_gate1 (g : Gate P) (j : Fin (P.D - P.L)) :
    sumIn (inCone ((1, .high g j) : V2 P)) C0 = 2 * g.A.card + 6 * g.I.card + 4 * g.B.card := by
  rw [inCone_C0_eq, sum_base]
  simp only [bw_p, bw_q1, bw_z1]
  rw [sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.p i)) g.A (fun _ => Iff.rfl),
    sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.q i)) g.I (fun _ => Iff.rfl),
    sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.z i)) g.B (fun _ => Iff.rfl)]

lemma cone_gates0 (g₁ g₂ : Gate P) :
    sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) C0 =
      2 * (g₁.A ∪ g₂.A).card + 2 * (g₁.I ∪ g₂.I).card := by
  rw [sumIn_coneP_C0, sum_base]
  simp only [bw_p, bw_q0, bw_z0, ite_self, Finset.sum_const_zero, add_zero]
  rw [sum_ite_card' (fun i => GB g₁ (Base.p i) ∨ GB g₂ (Base.p i)) (g₁.A ∪ g₂.A)
      (fun _ => Finset.mem_union.symm),
    sum_ite_card' (fun i => GB g₁ (Base.q i) ∨ GB g₂ (Base.q i)) (g₁.I ∪ g₂.I)
      (fun _ => Finset.mem_union.symm)]

lemma one_le_r : 1 ≤ P.r := by rw [P.r_val]; norm_num

lemma pr_high_top (ε : Fin 2) (g : Gate P) :
    2 * pr ((ε, .high g (topJ P)) : V2 P) = 2 ^ (ε.val + P.D) := by
  rw [pr_mk, ← lev_topJ g, ← pow_succ']; congr 1

lemma good_step {u v : V2 P} {L₁ L₂ : V2 P → ℕ} (hadj : (G2 P).Adj u v) (h1 : Good u L₁)
    (h2 : Good u L₂) (hle : L₁ + L₂ ≤ C0) : Good v (L₁ + L₂) := by
  have hL : ∀ w, L₁ w + L₂ w ≤ C0 w := fun w => hle w
  have hL1 : L₁ ≤ C0 := fun w => le_trans (Nat.le_add_right _ _) (hL w)
  have hL2 : L₂ ≤ C0 := fun w => le_trans (Nat.le_add_left _ _) (hL w)
  have hsrc : L₁ src + L₂ src ≤ 2 * P.Q - 2 * P.r := by have := hL src; simpa using this
  have hrQ := (r_le_Q (P := P)); have hr1 := (one_le_r (P := P))
  have hQ : P.Q = 2 ^ P.D := rfl
  rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
  rcases u with ⟨εu, a⟩; rcases v with ⟨εv, b⟩
  simp only at hadj
  by_cases hut : ((εu, a) : V2 P) = tgt
  · simp [Good, hut] at h1
  by_cases hus : ((εu, a) : V2 P) = s0
  · -- u = (0, s)
    simp only [Good, hut, hus, if_false, if_true] at h1 h2
    obtain ⟨g₁, hg₁⟩ := h1; obtain ⟨g₂, hg₂⟩ := h2
    simp only [s0, Prod.mk.injEq] at hus; obtain ⟨rfl, rfl⟩ := hus
    have hp1 := price_split _ (not_inCone_src ((0, .high g₁ (topJ P)) : V2 P)) L₁
    have hp2 := price_split _ (not_inCone_src ((0, .high g₂ (topJ P)) : V2 P)) L₂
    have hprs0 : pr (s0 : V2 P) = 2 ^ P.D := by simp [pr, s0, Vtx.lev]
    by_cases hvt : ((εv, b) : V2 P) = tgt
    · exfalso
      have hK : sumIn (inCone ((0, .high g₁ (topJ P)) : V2 P)) L₁ +
          sumIn (inCone ((0, .high g₂ (topJ P)) : V2 P)) L₂ ≤ 2 * (P.r - 1) := by
        have e1 : sumIn (inCone ((0, .high g₁ (topJ P)) : V2 P)) L₁ ≤
            sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) L₁ :=
          sumIn_mono_K (fun w hw => by
            simp only [inCone, coneP, Bset] at hw ⊢
            split at hw <;> simp_all) _
        have e2 : sumIn (inCone ((0, .high g₂ (topJ P)) : V2 P)) L₂ ≤
            sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) L₂ :=
          sumIn_mono_K (fun w hw => by
            simp only [inCone, coneP, Bset] at hw ⊢
            split at hw <;> simp_all) _
        have e3 := sumIn_mono (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) hle
        rw [sumIn_add, cone_gates0] at e3
        have := gate_union g₁ g₂
        omega
      have : 2 * 2 ^ P.D ≤ 2 * P.Q - 2 * P.r + 2 * (P.r - 1) := by
        rw [hprs0] at hg₁ hg₂; omega
      omega
    · have hvs : ((εv, b) : V2 P) ≠ s0 := by
        rintro h; simp only [s0, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
        · exact h rfl
        · exact SimpleGraph.irrefl _ h
      simp only [Good, hvt, hvs, if_false]
      have hb : b ≠ .s := by
        rintro rfl
        rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
        · fin_cases εv
          · exact h rfl
          · exact hvt rfl
        · exact SimpleGraph.irrefl _ h
      obtain ⟨g, rfl⟩ : ∃ g, b = .high g (topJ P) := by
        rcases hadj with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h.symm hb
        · exact adj_to_s h.symm
      have hεv : εv = 0 := by
        rcases hadj with ⟨-, h⟩ | ⟨-, h⟩
        · simp at h
        · exact h.symm
      subst hεv
      have hpr := pr_high_top 0 g
      have hout := sumOut_le_Wt (inCone ((0, .high g (topJ P)) : V2 P)) hle
      have hW := (Wt_lt (P := P))
      have hLD := P.two_pow_L_le_D 0 (by have := P.L_lt_D; omega)
      rw [price_add]
      simp only [Fin.val_zero, zero_add] at hpr
      rw [hprs0] at hg₁ hg₂
      omega
  · -- u generic
    have ha : a ≠ .s := by
      rintro rfl
      fin_cases εu
      · exact hus rfl
      · exact hut rfl
    simp only [Good, hut, hus, if_false] at h1 h2
    have hp1 := price_split _ (not_inCone_src ((εu, a) : V2 P)) L₁
    have hp2 := price_split _ (not_inCone_src ((εu, a) : V2 P)) L₂
    by_cases hvt : ((εv, b) : V2 P) = tgt
    · exfalso
      simp only [tgt, Prod.mk.injEq] at hvt; obtain ⟨rfl, rfl⟩ := hvt
      rcases hadj with ⟨-, h⟩ | ⟨h, hε⟩
      · exact ha h
      obtain ⟨g, rfl⟩ := adj_to_s h
      subst hε
      have hpr := pr_high_top 1 g
      have hc := cone_gate1 g (topJ P)
      have hcard := g.card_le
      have e3 := sumIn_mono (inCone ((1, .high g (topJ P)) : V2 P)) hle
      rw [sumIn_add, hc] at e3
      simp only [Fin.val_one] at hpr
      have : 2 ^ (1 + P.D) = 2 * P.Q := by rw [hQ, pow_add]; norm_num
      omega
    by_cases hvs : ((εv, b) : V2 P) = s0
    · simp only [s0, Prod.mk.injEq] at hvs; obtain ⟨rfl, rfl⟩ := hvs
      rcases hadj with ⟨-, h⟩ | ⟨h, hε⟩
      · exact absurd h ha
      obtain ⟨g, rfl⟩ := adj_to_s h
      subst hε
      simp only [Good, s0, tgt, if_true, Prod.mk.injEq, Fin.zero_eq_one_iff, false_and, if_false]
      refine ⟨g, ?_⟩
      have hpr := pr_high_top 0 g
      have hprs0 : pr ((0, .s) : V2 P) = 2 ^ P.D := by simp [pr, Vtx.lev]
      simp only [Fin.val_zero, zero_add] at hpr
      rw [sumOut_add, price_add]
      omega
    · have hb : b ≠ .s := by
        rintro rfl
        fin_cases εv
        · exact hvs rfl
        · exact hvt rfl
      simp only [Good, hvt, hvs, if_false]
      -- the edge condition
      have hdiff := sumOut_le (inCone ((εu, a) : V2 P)) (inCone ((εv, b) : V2 P)) (L₁ + L₂)
      have hdiff2 := sumIn_mono (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) hle
      have hsub := sumIn_mono_K (L := C0) (K := fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w)
        (K' := inCone ((εu, a) : V2 P)) (fun w hw => hw.1)
      have EC : pr ((εv, b) : V2 P) +
          sumIn (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) C0 ≤
          2 * pr ((εu, a) : V2 P) := by
        have hzero : (∀ w, inCone ((εu, a) : V2 P) w → inCone ((εv, b) : V2 P) w) →
            sumIn (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) C0 = 0 := by
          intro hsub
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [if_neg]; exact fun h => h.2 (hsub w h.1)
        have v1 := VB1 εu a ha
        rcases hadj with ⟨hne, rfl⟩ | ⟨h, rfl⟩
        · rcases (show εu = 0 ∨ εu = 1 by fin_cases εu <;> simp) with rfl | rfl <;>
            rcases (show εv = 0 ∨ εv = 1 by fin_cases εv <;> simp) with rfl | rfl
          · exact absurd rfl hne
          · rw [hzero]
            · simp only [pr_mk, Fin.val_zero, Fin.val_one, zero_add]
              rw [pow_add]; omega
            · intro w hw
              simp only [inCone, coneP] at hw ⊢
              split at hw
              · exact ⟨Fin.le_def.2 (by have := w.1.isLt; simp; omega), hw.2⟩
              · exact hw.elim
          · simp only [pr_mk, Fin.val_zero, Fin.val_one, zero_add] at v1 ⊢
            have : 2 ^ (1 + a.lev) = 2 * 2 ^ a.lev := by rw [pow_add]; norm_num
            omega
          · exact absurd rfl hne
        · rcases edge_class h ha hb with ⟨hlev, hB⟩ | ⟨hlev, hq⟩ | hlev
          · rw [hzero]
            · simp only [pr_mk, hlev, add_zero]
              rw [← add_assoc, pow_succ]; omega
            · intro w hw
              simp only [inCone, coneP] at hw ⊢
              split at hw
              · exact ⟨hw.1, hB _ hw.2⟩
              · exact hw.elim
          · have v2 := VB2 εu a ha hq
            simp only [pr_mk, hlev] at v2 ⊢
            omega
          · simp only [pr_mk] at v1 ⊢
            rw [← hlev] at v1 ⊢
            have : 2 ^ (εu.val + (b.lev + 1)) = 2 * 2 ^ (εu.val + b.lev) := by
              rw [← add_assoc, pow_succ]; ring
            omega
      rw [price_add]
      have := sumOut_add (inCone ((εu, a) : V2 P)) L₁ L₂
      omega

/-! ### Section 2 main result -/

theorem C0_unsolvable {D : PebbleDistribution (V2 P)} (h : IsReachable (G2 P) C0 D) :
    D tgt = 0 := by
  by_contra hD
  obtain ⟨L, -, hg⟩ := token_invariant (G := G2 P) C0 Good good_leaf
    (fun u v L₁ L₂ hadj h1 h2 hle => good_step hadj h1 h2 hle) h (Nat.one_le_iff_ne_zero.2 hD)
  simp [Good] at hg

end

end PebblingLean
end


/- Ported from GrahamPebbling.Generic -/
noncomputable section
/-!
# Generic facts about the formal-conjectures pebbling definitions
-/

namespace PebblingNumberConjecture

/-- The statement of `pebbling_number_conjecture` in formal-conjectures, as a proposition. -/
def PebblingNumberConjectureStatement : Prop :=
  ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H

end PebblingNumberConjecture

namespace PebblingLean
open PebblingNumberConjecture

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

lemma IsReachable.trans' {A B C : PebbleDistribution V} (h1 : IsReachable G A B)
    (h2 : IsReachable G B C) : IsReachable G A C := by
  obtain ⟨p⟩ := h1; obtain ⟨q⟩ := h2
  refine ⟨?_⟩
  induction q with
  | refl => exact p
  | step _ h ih => exact .step ih h

lemma IsReachable.single {A B : PebbleDistribution V} (h : IsPebblingMove G A B) :
    IsReachable G A B :=
  ⟨.step (.refl A) h⟩

lemma move_add {A B : PebbleDistribution V} (E : V → ℕ) (h : IsPebblingMove G A B) :
    IsPebblingMove G (fun u => A u + E u) (fun u => B u + E u) := by
  obtain ⟨v, w, hv, hadj, rfl⟩ := h
  refine ⟨v, w, by simp only; omega, hadj, ?_⟩
  funext u
  have hvw : v ≠ w := G.ne_of_adj hadj
  by_cases huw : u = w
  · subst huw; simp <;> ring
  · by_cases huv : u = v
    · subst huv; simp [huw]; omega
    · simp [huw, huv]

lemma reach_add {A B : PebbleDistribution V} (E : V → ℕ) (h : IsReachable G A B) :
    IsReachable G (fun u => A u + E u) (fun u => B u + E u) := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => exact IsReachable.refl _ _
  | step _ h ih => exact IsReachable.trans' ih (IsReachable.single (move_add E h))

lemma reach_mono {C D D' : PebbleDistribution V} (hDC : ∀ v, D v ≤ C v)
    (h : IsReachable G D D') : ∃ C', IsReachable G C C' ∧ ∀ v, D' v ≤ C' v := by
  have h' := reach_add (fun u => C u - D u) h
  have hC : (fun u => D u + (C u - D u)) = C := funext fun u => by have := hDC u; omega
  rw [hC] at h'
  exact ⟨_, h', fun v => Nat.le_add_right _ _⟩

lemma exists_sub [Fintype V] (C : V → ℕ) (k : ℕ) (hk : k ≤ ∑ v, C v) :
    ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k := by
  suffices H : ∀ n (C : V → ℕ) k, ∑ v, C v = k + n →
      ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k by
    exact H (∑ v, C v - k) C k (by omega)
  intro n
  induction n with
  | zero => intro C k h; exact ⟨C, fun _ => le_rfl, by simpa using h⟩
  | succ n ih =>
    intro C k h
    have : ∃ v, 0 < C v := by
      by_contra hc; push Not at hc
      have : ∑ v, C v = 0 := Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (hc v)
      omega
    obtain ⟨v, hv⟩ := this
    let C' : V → ℕ := fun u => if u = v then C u - 1 else C u
    have hpt : ∀ u, C u = C' u + (if u = v then 1 else 0) := by
      intro u; by_cases huv : u = v
      · subst huv; simp [C']; omega
      · simp [C', huv]
    have hsum : ∑ u, C u = ∑ u, C' u + 1 := by
      rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    obtain ⟨D, hD, hDs⟩ := ih C' k (by omega)
    refine ⟨D, fun u => le_trans (hD u) ?_, hDs⟩
    rw [hpt u]; exact Nat.le_add_right _ _

/-- an unsolvable distribution gives a strict lower bound -/
lemma lt_pebblingNumber [Fintype V] (C0 : PebbleDistribution V) (r : V)
    (hC0 : ∀ D', IsReachable G C0 D' → D' r = 0)
    (hne : { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }.Nonempty) :
    NumberOfPebbles C0 < PebblingNumber G := by
  unfold PebblingNumber
  have hmem := Nat.sInf_mem hne
  by_contra hle; push Not at hle
  obtain ⟨D, hDC, hDsum⟩ := exists_sub C0 _ hle
  obtain ⟨D', hD', h1⟩ := hmem D hDsum r
  obtain ⟨C', hC', hle'⟩ := reach_mono hDC hD'
  have := hC0 C' hC'
  have := hle' r
  omega

lemma reach_moves (D : PebbleDistribution V) {u v : V} (hadj : G.Adj u v) :
    ∀ k, 2 * k ≤ D u → ∃ D', IsReachable G D D' ∧ D' v = D v + k ∧ D' u = D u - 2 * k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨D, IsReachable.refl _ _, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D', hD', hv, hu⟩ := ih (by omega)
    have huv : u ≠ v := G.ne_of_adj hadj
    refine ⟨_, IsReachable.trans' hD' (IsReachable.single
      (IsPebblingMove.refl G D' (v := u) (w := v) (by omega) hadj)), ?_, ?_⟩
    · simp [hv]; ring
    · simp [huv, hu]; omega

lemma reach_walk : ∀ {u r : V} (p : G.Walk u r) (D : PebbleDistribution V), 2 ^ p.length ≤ D u →
    ∃ D', IsReachable G D D' ∧ 1 ≤ D' r := by
  intro u r p
  induction p with
  | nil => intro D h; exact ⟨D, IsReachable.refl _ _, by simpa using h⟩
  | cons hadj p ih =>
    intro D h
    rw [SimpleGraph.Walk.length_cons, pow_succ] at h
    obtain ⟨D', hD', hv, -⟩ := reach_moves D hadj (2 ^ p.length) (by omega)
    obtain ⟨D'', hD'', h1⟩ := ih D' (by omega)
    exact ⟨D'', IsReachable.trans' hD' hD'', h1⟩

lemma pebbling_set_nonempty [Fintype V] (hG : G.Connected) :
    { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }.Nonempty := by
  refine ⟨Fintype.card V * 2 ^ Fintype.card V, ?_⟩
  intro D hD r
  have : ∃ u, 2 ^ Fintype.card V ≤ D u := by
    by_contra hc; push Not at hc
    have : ∑ v, D v < Fintype.card V * 2 ^ Fintype.card V := by
      calc ∑ v, D v < ∑ _v : V, 2 ^ Fintype.card V :=
            Finset.sum_lt_sum_of_nonempty ⟨r, Finset.mem_univ _⟩ (fun v _ => hc v)
        _ = _ := by simp [Finset.card_univ]
    unfold NumberOfPebbles at hD; omega
  obtain ⟨u, hu⟩ := this
  obtain ⟨p⟩ := hG.preconnected u r
  have hlen : (p.toPath : G.Walk u r).length < Fintype.card V := p.toPath.2.length_lt
  exact reach_walk (p.toPath : G.Walk u r) D
    (le_trans (Nat.pow_le_pow_right (by norm_num) hlen.le) hu)

/-- 2 pebbles suffice on K₂ -/
lemma two_mem_K2 : 2 ∈ { n | ∀ D, NumberOfPebbles D = n →
    ∀ v, ∃ D', IsReachable (⊤ : SimpleGraph (Fin 2)) D D' ∧ 1 ≤ D' v } := by
  intro D hD v
  unfold NumberOfPebbles at hD
  have hD2 : D 0 + D 1 = 2 := (Fin.sum_univ_two (fun i => D i)).symm.trans hD
  by_cases hv : 1 ≤ D v
  · exact ⟨D, IsReachable.refl _ _, hv⟩
  · obtain ⟨w, hw, hwv⟩ : ∃ w, 2 ≤ D w ∧ w ≠ v := by
      fin_cases v
      · exact ⟨1, by simp at hv ⊢; omega, by decide⟩
      · exact ⟨0, by simp at hv ⊢; omega, by decide⟩
    exact ⟨_, IsReachable.single (IsPebblingMove.refl _ D hw (by simpa using hwv)), by simp⟩

lemma pebblingNumber_K2_le : PebblingNumber (⊤ : SimpleGraph (Fin 2)) ≤ 2 :=
  Nat.sInf_le two_mem_K2

/-- from a distribution with at most one pebble on each vertex nothing moves -/
lemma reach_of_le_one {A B : PebbleDistribution V} (hA : ∀ v, A v ≤ 1) (h : IsReachable G A B) :
    B = A := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => rfl
  | step _ h ih =>
    subst ih
    obtain ⟨v, w, hv, -, -⟩ := h
    have := hA v; omega

lemma pebblingNumber_K2 : PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm pebblingNumber_K2_le ?_
  have hne : { n | ∀ D, NumberOfPebbles D = n →
      ∀ v, ∃ D', IsReachable (⊤ : SimpleGraph (Fin 2)) D D' ∧ 1 ≤ D' v }.Nonempty :=
    ⟨2, two_mem_K2⟩
  have := lt_pebblingNumber (G := (⊤ : SimpleGraph (Fin 2)))
    (fun v => if v = 0 then 1 else 0) 1
    (fun D' h => by
      have := reach_of_le_one (fun v => by split_ifs <;> omega) h
      subst this; simp) hne
  have h1 : NumberOfPebbles (V := Fin 2) (fun v => if v = 0 then 1 else 0) = 1 := by
    simp [NumberOfPebbles, Fin.sum_univ_two]
  omega

lemma K2_connected : (⊤ : SimpleGraph (Fin 2)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨0⟩⟩
  by_cases h : u = v
  · subst h; rfl
  · exact (SimpleGraph.top_adj u v |>.2 h).reachable

end PebblingLean
end


/- Ported from GrahamPebbling.Main -/
noncomputable section
/-!
# Assembly: connectivity of H, the lower bound for K₂ □ H, and the disproof given π(H) ≤ Q
-/

namespace PebblingLean
open PebblingNumberConjecture

variable {P : Params}

/-- the gate ({p_*}, ∅, ∅) -/
def gate0 (P : Params) : Gate P :=
  Gate.mk' {pstar P} ∅ ∅ (by
    refine ⟨Finset.mem_singleton_self _, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [P.r_val, P.t_val, P.n_val])

lemma reach_low (l : Line P) (j : Fin (P.L - 2)) : (H P).Reachable .x (.low l j) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    obtain ⟨b, hb⟩ : ∃ b, l.base b := by
      rcases l with i | i | ⟨q, p⟩
      · exact ⟨.p i, rfl⟩
      · exact ⟨.z i, rfl⟩
      · exact ⟨.q q, Or.inl rfl⟩
    exact (adj_x_one b).reachable.trans (adj_one_low hb ⟨0, hj⟩ rfl).reachable
  | succ j ih =>
    exact (ih (by omega)).trans (adj_low_succ l ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl).reachable

lemma reach_high (g : Gate P) (j : Fin (P.D - P.L)) : (H P).Reachable .x (.high g j) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    have h3 := P.three_le_L
    exact (reach_low (.up (pstar P)) ⟨P.L - 3, by omega⟩).trans
      (adj_low_high (l := .up (pstar P)) (g := g) g.pstar_mem ⟨P.L - 3, by omega⟩ (by simp; omega)
        ⟨0, hj⟩ rfl).reachable
  | succ j ih =>
    exact (ih (by omega)).trans (adj_high_succ g ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl).reachable

lemma reach_x (v : Vtx P) : (H P).Reachable .x v := by
  rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rfl
  · exact (adj_x_one b).reachable
  · exact reach_low l j
  · exact reach_high g j
  · exact (reach_high (gate0 P) (topJ P)).trans
      (adj_high_s (gate0 P) (topJ P) (by simp only [topJ]; have := P.L_lt_D; omega)).reachable

theorem H_connected (P : Params) : (H P).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach_x u).symm.trans (reach_x v), ⟨.x⟩⟩

/-- π(K₂ □ H) > 2Q -/
theorem prod_lower (P : Params) : 2 * P.Q < PebblingNumber (K2 □ H P) := by
  have := lt_pebblingNumber (G := K2 □ H P) (C0 (P := P)) tgt
    (fun D' h => C0_unsolvable h)
    (pebbling_set_nonempty (K2_connected.boxProd (H_connected P)))
  unfold NumberOfPebbles at this
  rwa [sum_C0] at this

/-- The disproof, given the upper bound π(H) ≤ Q of Sections 3–6. -/
theorem disproof_of_upper (hH : PebblingNumber (H P0) ≤ P0.Q) :
    ¬ PebblingNumberConjectureStatement := by
  intro h
  have h1 := h K2 (H P0) K2_connected (H_connected P0)
  have h2 := pebblingNumber_K2_le
  have h3 := prod_lower P0
  have h4 : PebblingNumber K2 * PebblingNumber (H P0) ≤ 2 * P0.Q := Nat.mul_le_mul h2 hH
  omega

end PebblingLean
end


/- Ported from GrahamPebbling.Sec3.Core -/
noncomputable section
/-!
# Section 3, generic pebbling tools

Step and Reach have exactly the shape of IsPebblingMove and IsReachable in
google-deepmind/formal-conjectures (namespace PebblingNumberConjecture).
Gen G A B means: from A one can reach a distribution that is pointwise at least B.
-/

open Finset

namespace Peb3



variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- One pebbling move (same expression as FC's IsPebblingMove). -/
def Step (A B : V → ℕ) : Prop :=
  ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)

/-- Reachability by finitely many moves. -/
def Reach : (V → ℕ) → (V → ℕ) → Prop := Relation.ReflTransGen (Step G)

/-- From A one can reach some distribution pointwise at least B. -/
def Gen (A B : V → ℕ) : Prop := ∃ B', Reach G A B' ∧ B ≤ B'

/-- A can put a pebble on t. -/
def Solves (A : V → ℕ) (t : V) : Prop := ∃ B, Reach G A B ∧ 1 ≤ B t

variable {G}

theorem Step.add_right {A B : V → ℕ} (h : Step G A B) (C : V → ℕ) :
    Step G (A + C) (B + C) := by
  obtain ⟨v, w, hv, hadj, rfl⟩ := h
  refine ⟨v, w, ?_, hadj, ?_⟩
  · simp only [Pi.add_apply]; omega
  · funext u
    simp only [Pi.add_apply]
    by_cases h1 : u = w
    · subst h1; simp only [↓reduceIte]; omega
    · by_cases h2 : u = v
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp [h1, h2]

theorem Reach.add_right {A B : V → ℕ} (h : Reach G A B) (C : V → ℕ) :
    Reach G (A + C) (B + C) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.add_right C)

theorem Reach.trans {A B C : V → ℕ} (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h1 h2

theorem fadd_sub_of_le {B B' : V → ℕ} (h : B ≤ B') : B + (B' - B) = B' := by
  funext v; have h' : B v ≤ B' v := h v; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem Gen.refl (A : V → ℕ) : Gen G A A := ⟨A, Relation.ReflTransGen.refl, le_rfl⟩

theorem Gen.of_le {A B : V → ℕ} (h : B ≤ A) : Gen G A B := ⟨A, Relation.ReflTransGen.refl, h⟩

theorem Gen.trans {A B C : V → ℕ} (h1 : Gen G A B) (h2 : Gen G B C) : Gen G A C := by
  obtain ⟨B', hAB', hBB'⟩ := h1
  obtain ⟨C', hBC', hCC'⟩ := h2
  refine ⟨C' + (B' - B), ?_, le_trans hCC' le_self_add⟩
  have h3 := hBC'.add_right (B' - B)
  rw [fadd_sub_of_le hBB'] at h3
  exact hAB'.trans h3

theorem Gen.add {A B C D : V → ℕ} (h1 : Gen G A B) (h2 : Gen G C D) :
    Gen G (A + C) (B + D) := by
  obtain ⟨B', h1, hB⟩ := h1
  obtain ⟨D', h2, hD⟩ := h2
  refine ⟨B' + D', ?_, add_le_add hB hD⟩
  have a := h1.add_right C
  have b := h2.add_right B'
  rw [add_comm D' B', add_comm C B'] at b
  exact a.trans b

theorem Gen.mono_left {A A' B : V → ℕ} (hA : A ≤ A') (h : Gen G A B) : Gen G A' B :=
  (Gen.of_le hA).trans h

theorem Gen.mono_right {A B B' : V → ℕ} (hB : B' ≤ B) (h : Gen G A B) : Gen G A B' :=
  h.trans (Gen.of_le hB)

theorem Gen.sum {ι : Type*} (s : Finset ι) (A B : ι → V → ℕ)
    (h : ∀ i ∈ s, Gen G (A i) (B i)) : Gen G (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Gen.nsmul {A B : V → ℕ} (h : Gen G A B) (k : ℕ) : Gen G (k • A) (k • B) := by
  induction k with
  | zero => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem nsmul_single (a : V) (k c : ℕ) : k • Pi.single a c = (Pi.single a (k * c) : V → ℕ) := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_add' (a : V) (c d : ℕ) :
    (Pi.single a (c + d) : V → ℕ) = Pi.single a c + Pi.single a d := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_mono (a : V) {c d : ℕ} (h : c ≤ d) : (Pi.single a c : V → ℕ) ≤ Pi.single a d := by
  intro u; simp only [Pi.single_apply]; split_ifs <;> omega

theorem Gen.step {v w : V} (h : G.Adj v w) : Gen G (Pi.single v 2) (Pi.single w 1) := by
  refine ⟨_, Relation.ReflTransGen.single ⟨v, w, by simp, h, rfl⟩, ?_⟩
  intro u
  have hvw : v ≠ w := h.ne
  by_cases h1 : u = w
  · subst h1; simp [Pi.single_apply]
  · simp [Pi.single_apply, h1]

/-- Several pebbles at once along one edge. -/
theorem Gen.step_mul {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v (2 * c)) (Pi.single w c) := by
  have := (Gen.step h).nsmul c
  rwa [nsmul_single, nsmul_single, mul_comm, mul_one] at this

/-- Move c/2 pebbles across an edge from a pile of c. -/
theorem Gen.step_half {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v c) (Pi.single w (c / 2)) :=
  (Gen.step_mul h (c / 2)).mono_left (single_mono v (Nat.mul_div_le c 2))

/-- Along a walk of length m, 2^m * c pebbles at the start give c at the end. -/
theorem Gen.path (p : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (p i) (p (i + 1))) (c : ℕ) :
    Gen G (Pi.single (p 0) (2 ^ m * c)) (Pi.single (p m) c) := by
  induction m generalizing c with
  | zero => simpa using Gen.refl (G := G) (Pi.single (p 0) c)
  | succ m ih =>
    have h1 := ih (fun i hi => hadj i (by omega)) (2 * c)
    have h2 := Gen.step_mul (hadj m (by omega)) c
    rw [show 2 ^ (m + 1) * c = 2 ^ m * (2 * c) by ring]
    exact h1.trans h2

/-- Supply along a walk of length m when one pebble already sits at position i. -/
theorem Gen.path_with (p : ℕ → V) (m i : ℕ) (hi : i ≤ m)
    (hadj : ∀ j < m, G.Adj (p j) (p (j + 1))) :
    Gen G (Pi.single (p 0) (2 ^ m - 2 ^ i) + Pi.single (p i) 1) (Pi.single (p m) 1) := by
  have e : 2 ^ m - 2 ^ i = 2 ^ i * (2 ^ (m - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi]
  have h1 := Gen.path (G := G) p i (fun j hj => hadj j (by omega)) (2 ^ (m - i) - 1)
  have h2 := Gen.path (G := G) (fun j => p (i + j)) (m - i)
    (fun j hj => by simpa [Nat.add_assoc] using hadj (i + j) (by omega)) 1
  simp only [add_zero, Nat.add_sub_cancel' hi, mul_one] at h2
  have h3 : (Pi.single (p i) (2 ^ (m - i) - 1) + Pi.single (p i) 1 : V → ℕ)
      = Pi.single (p i) (2 ^ (m - i)) := by
    rw [← single_add']; congr 1; have := Nat.one_le_two_pow (n := m - i); omega
  rw [e]
  have h4 := h1.add (Gen.refl (G := G) (Pi.single (p i) 1))
  rw [h3] at h4
  exact h4.trans h2

/-- Path collection: weight 2^(m-i) at position i, target at position 0. -/
theorem Gen.collect (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (c : ℕ → ℕ) (hc : 2 ^ m ≤ ∑ i ∈ range (m + 1), c i * 2 ^ (m - i)) :
    Gen G (∑ i ∈ range (m + 1), Pi.single (q i) (c i)) (Pi.single (q 0) 1) := by
  induction m generalizing c with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, Nat.sub_self] at hc ⊢
    exact Gen.of_le (single_mono _ hc)
  | succ m ih =>
    set c' : ℕ → ℕ := fun i => c i + if i = m then c (m + 1) / 2 else 0 with hc'
    have hsum : ∑ i ∈ range (m + 1), (Pi.single (q i) (c' i) : V → ℕ)
        = ∑ i ∈ range (m + 1), Pi.single (q i) (c i) + Pi.single (q m) (c (m + 1) / 2) := by
      simp only [hc', single_add', Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    have hmove : Gen G (∑ i ∈ range (m + 1 + 1), Pi.single (q i) (c i))
        (∑ i ∈ range (m + 1), Pi.single (q i) (c' i)) := by
      rw [Finset.sum_range_succ, hsum]
      exact (Gen.refl _).add (Gen.step_half (hadj m (by omega)) _)
    refine hmove.trans (ih (fun i hi => hadj i (by omega)) c' ?_)
    have hS : ∑ i ∈ range (m + 1), c i * 2 ^ (m + 1 - i)
        = 2 * ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
    have hS' : ∑ i ∈ range (m + 1), c' i * 2 ^ (m - i)
        = ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) + c (m + 1) / 2 := by
      simp only [hc', add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    rw [Finset.sum_range_succ, hS, Nat.sub_self, pow_zero, mul_one, pow_succ] at hc
    rw [hS']
    omega

/-- Restriction of a distribution to an injective walk. -/
theorem sum_single_le (B : V → ℕ) (q : ℕ → V) (m : ℕ)
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j) :
    (∑ i ∈ range (m + 1), Pi.single (q i) (B (q i)) : V → ℕ) ≤ B := by
  intro u
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [← Finset.sum_filter]
  by_cases h : ∃ i ∈ range (m + 1), u = q i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · intro b hb hbi
      simp only [Finset.mem_filter] at hb
      exact absurd (hq i hi b hb.1 hb.2) (Ne.symm hbi)
    · intro h; simp at h; exact absurd hi (by simpa using h)
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi; simp only [Finset.mem_filter] at hi; exact absurd hi.2 (h i hi.1)

/-- Potential of a distribution along a walk with target q 0. -/
def pot (q : ℕ → V) (m : ℕ) (B : V → ℕ) : ℕ := ∑ i ∈ range (m + 1), B (q i) * 2 ^ (m - i)

theorem solves_of_pot (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j)
    (B : V → ℕ) (h : 2 ^ m ≤ pot q m B) : Gen G B (Pi.single (q 0) 1) :=
  (Gen.collect q m hadj (fun i => B (q i)) h).mono_left (sum_single_le B q m hq)

theorem pot_add (q : ℕ → V) (m : ℕ) (A B : V → ℕ) : pot q m (A + B) = pot q m A + pot q m B := by
  simp [pot, add_mul, Finset.sum_add_distrib]

theorem pot_sum {ι : Type*} (s : Finset ι) (q : ℕ → V) (m : ℕ) (A : ι → V → ℕ) :
    pot q m (∑ i ∈ s, A i) = ∑ i ∈ s, pot q m (A i) := by
  unfold pot
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pot_single_ge (q : ℕ → V) (m i : ℕ) (hi : i ≤ m) (c : ℕ) :
    c * 2 ^ (m - i) ≤ pot q m (Pi.single (q i) c) := by
  unfold pot
  have := Finset.single_le_sum (f := fun j => (Pi.single (q i) c : V → ℕ) (q j) * 2 ^ (m - j))
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa using this

theorem gen_single_iff_solves (A : V → ℕ) (t : V) : Gen G A (Pi.single t 1) ↔ Solves G A t := by
  constructor
  · rintro ⟨B, h, hB⟩; exact ⟨B, h, by simpa using hB t⟩
  · rintro ⟨B, h, hB⟩
    refine ⟨B, h, fun u => ?_⟩
    by_cases hu : u = t
    · subst hu; simpa using hB
    · simp [hu]

end Peb3
end


/- Ported from GrahamPebbling.Sec3.Main -/
noncomputable section
/-!
# Section 3: the factor graph H, every root

Abstract hypotheses (Hyp) on a finite graph with a level function, which the
concrete graph H of COUNTEREXAMPLE.md satisfies:
* levels 0..D, level 0 is only x, level D is only s;
* adjacent vertices: lev v ≤ lev u + 1;
* on each level 2..D-1 distinct vertices are adjacent;
* every vertex lies on a layered x-s walk;
* hub (u_{p*} on level L-1): every vertex on levels L..D-1 lies on a layered x-s walk through hub;
* 3 N^2 < 2^(L-1), 2 ≤ L, 2L ≤ D.
-/

open Finset

namespace Peb3



variable {V : Type} [Fintype V] [DecidableEq V]

/-- p j is on level j for j ≤ D, and consecutive vertices are adjacent. -/
def IsLayered (G : SimpleGraph V) (lev : V → ℕ) (D : ℕ) (p : ℕ → V) : Prop :=
  (∀ j, j ≤ D → lev (p j) = j) ∧ (∀ j, j < D → G.Adj (p j) (p (j + 1)))

structure Hyp (G : SimpleGraph V) (lev : V → ℕ) (x s hub : V) (D L : ℕ) : Prop where
  lev_x : lev x = 0
  lev_s : lev s = D
  lev_le : ∀ v, lev v ≤ D
  eq_x : ∀ v, lev v = 0 → v = x
  eq_s : ∀ v, lev v = D → v = s
  adj_lev : ∀ u v, G.Adj u v → lev v ≤ lev u + 1
  clique : ∀ u v, 2 ≤ lev u → lev u < D → lev u = lev v → u ≠ v → G.Adj u v
  path : ∀ v, ∃ p, IsLayered G lev D p ∧ p (lev v) = v
  hub_lev : lev hub = L - 1
  hub_path : ∀ v, L ≤ lev v → lev v < D →
    ∃ p, IsLayered G lev D p ∧ p (lev v) = v ∧ p (L - 1) = hub
  two_le_L : 2 ≤ L
  twoL_le_D : 2 * L ≤ D
  card_bound : 3 * (Fintype.card V) ^ 2 < 2 ^ (L - 1)

/-- Where the pebbles of u are sent, relative to a layered walk p. -/
def route (lev : V → ℕ) (p : ℕ → V) (toX : Bool) (C : V → ℕ) (u : V) : V → ℕ :=
  if p (lev u) = u then Pi.single u (C u)
  else if 2 ≤ lev u then Pi.single (p (lev u)) (C u / 2)
  else if toX then Pi.single (p 0) (C u / 2)
  else Pi.single (p 2) (C u / 4)

theorem key_arith (C ψ e E a : ℕ) (ha : a ≤ 2) (hE : e + a ≤ E) (h : C / 2 ^ a * 2 ^ E ≤ ψ) :
    2 ^ e * C ≤ ψ + 3 * 2 ^ e := by
  have h1 : C / 2 ^ a * 2 ^ (e + a) ≤ ψ :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hE)) h
  have hpos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have h2 : C ≤ 2 ^ a * (C / 2 ^ a) + (2 ^ a - 1) := by
    have := Nat.div_add_mod C (2 ^ a)
    have := Nat.mod_lt C hpos
    omega
  have h3 : 2 ^ a ≤ 4 := by
    calc 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ha
      _ = 4 := by norm_num
  have h4 : 2 ^ e * C ≤ 2 ^ e * (2 ^ a * (C / 2 ^ a) + (2 ^ a - 1)) := Nat.mul_le_mul_left _ h2
  rw [pow_add] at h1
  have h5 : 2 ^ e * (2 ^ a - 1) ≤ 2 ^ e * 3 := Nat.mul_le_mul_left _ (by omega)
  nlinarith [h1, h4, h5]

variable {G : SimpleGraph V} {lev : V → ℕ} {x s hub : V} {D L : ℕ}

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem D_ge : 4 ≤ D := by have := H.two_le_L; have := H.twoL_le_D; omega

theorem p_zero {p : ℕ → V} (hp : IsLayered G lev D p) : p 0 = x :=
  H.eq_x _ (hp.1 0 (Nat.zero_le _))

theorem p_D {p : ℕ → V} (hp : IsLayered G lev D p) : p D = s := H.eq_s _ (hp.1 D le_rfl)

theorem card_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩

theorem three_N_lt : 3 * Fintype.card V < 2 ^ (L - 1) := by
  have h1 := H.card_bound
  have h2 := H.card_pos
  have : Fintype.card V ≤ Fintype.card V ^ 2 := by nlinarith
  omega

theorem twelve_N_le : 12 * Fintype.card V ≤ 2 ^ D := by
  have h := H.three_N_lt
  have : 2 ^ (L - 1) * 4 ≤ 2 ^ D := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by have := H.two_le_L; have := H.twoL_le_D; omega)
  omega

theorem lev_one_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u)
    (h2 : lev u < 2) : lev u = 1 := by
  by_contra hne
  have h0 : lev u = 0 := by omega
  apply hu
  rw [h0, H.p_zero hp, H.eq_x u h0]

theorem lev_lt_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u) :
    lev u < D := by
  rcases (H.lev_le u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu; rw [h, H.p_D hp, H.eq_s u h]

theorem route_gen {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) (u : V) :
    Gen G (Pi.single u (C u)) (route lev p toX C u) := by
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]; exact Gen.refl _
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have hadj : G.Adj u (p (lev u)) :=
      H.clique u (p (lev u)) h2 hlt (hp.1 _ (H.lev_le u)).symm (Ne.symm h1)
    exact Gen.step_half hadj _
  simp only [h2, ↓reduceIte]
  have hl1 : lev u = 1 := H.lev_one_of_off hp h1 (by omega)
  obtain ⟨pu, hpu, hpuu⟩ := H.path u
  rw [hl1] at hpuu
  have hD := H.D_ge
  cases toX
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have huw : G.Adj u (pu 2) := by rw [← hpuu]; exact hpu.2 1 (by omega)
    have hw2 : lev (pu 2) = 2 := hpu.1 2 (by omega)
    have hp2 : lev (p 2) = 2 := hp.1 2 (by omega)
    have g1 : Gen G (Pi.single u (C u)) (Pi.single (pu 2) (C u / 2)) := Gen.step_half huw _
    by_cases hw : pu 2 = p 2
    · rw [← hw]; exact g1.mono_right (single_mono _ (by omega))
    · have hadj : G.Adj (pu 2) (p 2) :=
        H.clique (pu 2) (p 2) (by omega) (by omega) (by rw [hw2, hp2]) hw
      have g2 := Gen.step_half hadj (C u / 2)
      rw [show C u / 2 / 2 = C u / 4 by omega] at g2
      exact g1.trans g2
  · simp only [↓reduceIte]
    have hux : G.Adj u (p 0) := by
      rw [H.p_zero hp, ← H.p_zero hpu, ← hpuu]; exact (hpu.2 0 (by omega)).symm
    exact Gen.step_half hux _

theorem gen_routes {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) :
    Gen G C (∑ u, route lev p toX C u) := by
  have := Gen.sum (G := G) Finset.univ (fun u => Pi.single u (C u)) (route lev p toX C)
    (fun u _ => H.route_gen hp toX C u)
  rwa [Finset.univ_sum_single] at this

end Hyp

/-! ## 3.1: roots on levels 1..D-1 -/

/-- Two-sided potential around position k of a layered walk p. -/
def psi (p : ℕ → V) (D k : ℕ) (B : V → ℕ) : ℕ :=
  2 ^ (D - k) * pot (fun i => p (k - i)) k B + 2 ^ k * pot (fun i => p (k + i)) (D - k) B

theorem psi_sum (p : ℕ → V) (D k : ℕ) {ι : Type*} (S : Finset ι) (A : ι → V → ℕ) :
    psi p D k (∑ i ∈ S, A i) = ∑ i ∈ S, psi p D k (A i) := by
  simp only [psi, pot_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem psi_single_left (p : ℕ → V) (D k j c : ℕ) (hj : j ≤ k) :
    c * 2 ^ (D - k + j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k - i)) k (k - j) (by omega) c
  simp only [show k - (k - j) = j by omega] at h
  calc c * 2 ^ (D - k + j) = 2 ^ (D - k) * (c * 2 ^ j) := by rw [pow_add]; ring
    _ ≤ 2 ^ (D - k) * pot (fun i => p (k - i)) k (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_right _ _

theorem psi_single_right (p : ℕ → V) (D k j c : ℕ) (hkj : k ≤ j) (hjD : j ≤ D) :
    c * 2 ^ (D + k - j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k + i)) (D - k) (j - k) (by omega) c
  simp only [show k + (j - k) = j by omega, show D - k - (j - k) = D - j by omega] at h
  calc c * 2 ^ (D + k - j) = 2 ^ k * (c * 2 ^ (D - j)) := by
        rw [show D + k - j = k + (D - j) by omega, pow_add]; ring
    _ ≤ 2 ^ k * pot (fun i => p (k + i)) (D - k) (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_left _ _

/-- A pebble pile on position j counts with exponent at least e + (gap) in psi. -/
theorem psi_single_ge (p : ℕ → V) (D k j c E : ℕ) (hjD : j ≤ D)
    (hl : j ≤ k → E ≤ D - k + j) (hr : k ≤ j → E ≤ D + k - j) :
    c * 2 ^ E ≤ psi p D k (Pi.single (p j) c) := by
  rcases le_total j k with h | h
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hl h)))
      (psi_single_left p D k j c h)
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hr h)))
      (psi_single_right p D k j c h hjD)

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem psi_route {p : ℕ → V} (hp : IsLayered G lev D p) (k : ℕ) (hk1 : 1 ≤ k) (_hkD : k ≤ D - 1)
    (toX : Bool) (hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k)) (C : V → ℕ) (u : V) :
    2 ^ (min k (D - k)) * C u ≤ psi p D k (route lev p toX C u) + 3 * 2 ^ (min k (D - k)) := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := psi_single_ge p D k (lev u) (C u) (min k (D - k)) hle (by omega) (by omega)
    rw [h1] at h
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k)) 0 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := psi_single_ge p D k (lev u) (C u / 2) (min k (D - k) + 1) hle (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h2, ↓reduceIte]
  rcases hmode with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · simp only [↓reduceIte]
    have h := psi_single_ge p D k 0 (C u / 2) (min k (D - k) + 1) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := psi_single_ge p D k 2 (C u / 4) (min k (D - k) + 2) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 2) 2 (by norm_num) (by omega)
      (by simpa using h)

/-- Section 3.1: with 2^D pebbles any root on levels 1..D-1 can be reached. -/
theorem solves_mid (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) (ht1 : 1 ≤ lev t)
    (ht2 : lev t ≤ D - 1) : Solves G C t := by
  obtain ⟨p, hp, hpt⟩ := H.path t
  have hD := H.D_ge
  have h12 := H.twelve_N_le
  have hN := H.card_pos
  generalize hk : lev t = k at hpt ht1 ht2
  set toX : Bool := decide (k = 1) with htoX
  have hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k) := by
    by_cases h : k = 1
    · left; simp [htoX, h]
    · right; simp [htoX, h]; omega
  set B := ∑ u, route lev p toX C u with hB
  have hgen : Gen G C B := H.gen_routes hp toX C
  have hsum : 2 ^ (min k (D - k)) * 2 ^ D
      ≤ psi p D k B + 3 * 2 ^ (min k (D - k)) * Fintype.card V := by
    have h := Finset.sum_le_sum
      (fun u (_ : u ∈ Finset.univ) => H.psi_route hp k ht1 ht2 toX hmode C u)
    rw [← Finset.mul_sum, hC, Finset.sum_add_distrib, ← psi_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at h
    linarith
  have hadjL : ∀ i < k, G.Adj ((fun i => p (k - i)) (i + 1)) ((fun i => p (k - i)) i) := by
    intro i hi
    have := hp.2 (k - (i + 1)) (by omega)
    rw [show k - (i + 1) + 1 = k - i by omega] at this
    exact this
  have hinjL : ∀ i ∈ range (k + 1), ∀ j ∈ range (k + 1),
      (fun i => p (k - i)) i = (fun i => p (k - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k - i) (by omega)
    have h2 := hp.1 (k - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hadjR : ∀ i < D - k, G.Adj ((fun i => p (k + i)) (i + 1)) ((fun i => p (k + i)) i) := by
    intro i hi
    have := hp.2 (k + i) (by omega)
    exact this.symm
  have hinjR : ∀ i ∈ range (D - k + 1), ∀ j ∈ range (D - k + 1),
      (fun i => p (k + i)) i = (fun i => p (k + i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k + i) (by omega)
    have h2 := hp.1 (k + j) (by omega)
    simp only at h
    rw [h] at h1; omega
  by_cases hL : 2 ^ k ≤ pot (fun i => p (k - i)) k B
  · have := solves_of_pot (fun i => p (k - i)) k hadjL hinjL B hL
    simp only [Nat.sub_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  by_cases hR : 2 ^ (D - k) ≤ pot (fun i => p (k + i)) (D - k) B
  · have := solves_of_pot (fun i => p (k + i)) (D - k) hadjR hinjR B hR
    simp only [Nat.add_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  exfalso
  push Not at hL hR
  set a := pot (fun i => p (k - i)) k B
  set b := pot (fun i => p (k + i)) (D - k) B
  set N := Fintype.card V
  have hpsi : psi p D k B = 2 ^ (D - k) * a + 2 ^ k * b := rfl
  rw [hpsi] at hsum
  have hQ : 2 ^ D = 2 ^ (D - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ha : 2 ^ (D - k) * (a + 1) ≤ 2 ^ D := by rw [hQ]; exact Nat.mul_le_mul_left _ hL
  have hb : 2 ^ k * (b + 1) ≤ 2 ^ D := by rw [hQ, mul_comm (2 ^ (D - k))]; exact Nat.mul_le_mul_left _ hR
  rcases (show k = 1 ∨ k = D - 1 ∨ (2 ≤ k ∧ k ≤ D - 2) by omega) with hk1 | hk1 | ⟨hk2, hk3⟩
  · -- root on level 1
    subst hk1
    have he : min 1 (D - 1) = 1 := by omega
    rw [he] at hsum
    have ha1 : a ≤ 1 := by simpa using Nat.lt_succ_iff.mp (by simpa using hL)
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ (D - 1) * a ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ ha1
    nlinarith
  · -- root on level D-1
    subst hk1
    have he : min (D - 1) (D - (D - 1)) = 1 := by omega
    rw [he] at hsum
    have hb1 : b ≤ 1 := by
      have : D - (D - 1) = 1 := by omega
      rw [this] at hR; omega
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hDD : D - (D - 1) = 1 := by omega
    rw [hDD] at hsum ha
    have h3 : 2 ^ (D - 1) * b ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ hb1
    nlinarith
  · -- middle levels
    have he : 2 ≤ min k (D - k) := by omega
    have hE : 4 ≤ 2 ^ (min k (D - k)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (min k (D - k)) := Nat.pow_le_pow_right (by norm_num) he
    obtain ⟨R, hRQ⟩ : ∃ R, 2 ^ D = R + 3 * N := ⟨2 ^ D - 3 * N, by omega⟩
    rw [hRQ] at hsum ha hb h12
    have h5 : 4 * R ≤ 2 ^ (min k (D - k)) * R := Nat.mul_le_mul_right R hE
    nlinarith

end Hyp

/-! ## 3.2: the two ends -/

theorem sum_single_const {ι : Type*} (S : Finset ι) (a : V) (f : ι → ℕ) :
    ∑ i ∈ S, (Pi.single a (f i) : V → ℕ) = Pi.single a (∑ i ∈ S, f i) := by
  funext u
  rw [Finset.sum_apply]
  by_cases h : u = a
  · subst h; simp
  · simp [h]

theorem potS_single (p : ℕ → V) (D j c : ℕ) (hj : j ≤ D) :
    c * 2 ^ j ≤ pot (fun i => p (D - i)) D (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (D - i)) D (D - j) (by omega) c
  simpa only [show D - (D - j) = j by omega] using h

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem potS_route {p : ℕ → V} (_hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ lev v - 1) * C v else 0)
      ≤ pot (fun i => p (D - i)) D (route lev p false C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := potS_single p D (lev u) (C u) hle
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ lev u := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ lev u := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ lev u - 1) * C u = C u * 2 ^ lev u := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ lev u)]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have h := potS_single p D (lev u) (C u / 2) hle
    have := key_arith (C u) _ 0 (lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have h := potS_single p D 2 (C u / 4) (by omega)
  have := key_arith (C u) _ 0 2 2 (by norm_num) (by omega) (by simpa using h)
  simpa using this

theorem potX_route {p : ℕ → V} (hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ (D - lev v) - 1) * C v else 0)
      ≤ pot p D (route lev p true C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := pot_single_ge p D (lev u) hle (C u)
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ (D - lev u) := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ (D - lev u) := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ (D - lev u) - 1) * C u = C u * 2 ^ (D - lev u) := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ (D - lev u))]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := pot_single_ge p D (lev u) hle (C u / 2)
    have := key_arith (C u) _ 0 (D - lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, ↓reduceIte]
  have h := pot_single_ge p D 0 (by omega) (C u / 2)
  have := key_arith (C u) _ 0 D 1 (by norm_num) (by omega) (by simpa using h)
  simpa using this

/-- Section 3.2, root s: every vertex v satisfies (2^lev v - 1) C(v) < 3N. -/
theorem bound_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) (v : V) :
    (2 ^ lev v - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp false C
  have hadj : ∀ i < D, G.Adj ((fun i => p (D - i)) (i + 1)) ((fun i => p (D - i)) i) := by
    intro i hi
    have := hp.2 (D - (i + 1)) (by omega)
    rw [show D - (i + 1) + 1 = D - i by omega] at this
    exact this
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1),
      (fun i => p (D - i)) i = (fun i => p (D - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (D - i) (by omega)
    have h2 := hp.1 (D - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hlt : pot (fun i => p (D - i)) D (∑ u, route lev p false C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hns
    have := solves_of_pot _ D hadj hinj _ h
    simp only [Nat.sub_zero, H.p_D hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potS_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

/-- Section 3.2, root x: every vertex v satisfies (2^(D - lev v) - 1) C(v) < 3N. -/
theorem bound_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hnx : ¬ Solves G C x) (v : V) :
    (2 ^ (D - lev v) - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp true C
  have hadj : ∀ i < D, G.Adj (p (i + 1)) (p i) := fun i hi => (hp.2 i hi).symm
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1), p i = p j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 i (by omega)
    have h2 := hp.1 j (by omega)
    rw [h] at h1; omega
  have hlt : pot p D (∑ u, route lev p true C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hnx
    have := solves_of_pot p D hadj hinj _ h
    rw [H.p_zero hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potX_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

theorem sum_erase_lt (C : V → ℕ) (a : V) (hb : ∀ v, v ≠ a → C v < 3 * Fintype.card V) :
    ∑ v ∈ Finset.univ.erase a, C v < 3 * Fintype.card V ^ 2 := by
  have hN := H.card_pos
  have h1 : ∑ v ∈ Finset.univ.erase a, C v ≤ ∑ v ∈ Finset.univ.erase a, 3 * Fintype.card V :=
    Finset.sum_le_sum fun v hv => (hb v (Finset.ne_of_mem_erase hv)).le
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    smul_eq_mul] at h1
  have h2 : (Fintype.card V - 1) * (3 * Fintype.card V) < 3 * Fintype.card V ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]; nlinarith
  omega

/-- Section 3.2 for the root s: an unsolvable distribution of 2^D pebbles has fewer than
3N^2 pebbles off x, and all of them on levels at most L-2. -/
theorem reduce_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) :
    (∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2) ∧
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) := by
  have hb := H.bound_s C hC hns
  have h3N := H.three_N_lt
  have hlev1 : ∀ v, v ≠ x → 1 ≤ 2 ^ lev v - 1 := by
    intro v hv
    have : lev v ≠ 0 := fun h => hv (H.eq_x v h)
    have : 2 ≤ 2 ^ lev v := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ lev v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨H.sum_erase_lt C x fun v hv => ?_, fun v hv hpos => ?_⟩
  · have := hb v
    have h1 : C v ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_left _ (hlev1 v hv)
    omega
  · have := hb v
    have h1 : 2 ^ lev v - 1 ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ lev v < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have := H.two_le_L
    omega

/-- Section 3.2 for the root x: 2^D pebbles always reach x. -/
theorem solves_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) : Solves G C x := by
  by_contra hnx
  have hb := H.bound_x C hC hnx
  have h3N := H.three_N_lt
  have hD := H.D_ge
  have hL2 := H.two_le_L
  have hLD := H.twoL_le_D
  have hcv : ∀ v, v ≠ s → C v < 3 * Fintype.card V := by
    intro v hv
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have : 2 ≤ 2 ^ (D - lev v) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (D - lev v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hb v
    have h1 : C v ≤ (2 ^ (D - lev v) - 1) * C v := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlev : ∀ v, v ≠ s → 0 < C v → L ≤ lev v ∧ lev v < D := by
    intro v hv hpos
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have := hb v
    have h1 : 2 ^ (D - lev v) - 1 ≤ (2 ^ (D - lev v) - 1) * C v :=
      Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ (D - lev v) < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  set N := Fintype.card V with hNdef
  set S := Finset.univ.erase s with hS
  set M := ∑ v ∈ S, C v with hMdef
  have hM : M < 3 * N ^ 2 := H.sum_erase_lt C s hcv
  have hM2 : M ≤ 2 ^ (L - 1) := by
    have hcb : 3 * N ^ 2 < 2 ^ (L - 1) := H.card_bound
    omega
  set F := 2 ^ (D - L + 1) with hF
  have hFL : F * 2 ^ (L - 1) = 2 ^ D := by
    rw [hF, ← pow_add]; congr 1; omega
  -- a layered walk through hub, read backwards from s
  have hwalk : ∀ p : ℕ → V, IsLayered G lev D p →
      ∀ j < D - L + 1, G.Adj ((fun j => p (D - j)) j) ((fun j => p (D - j)) (j + 1)) := by
    intro p hp j hj
    have := hp.2 (D - (j + 1)) (by omega)
    rw [show D - (j + 1) + 1 = D - j by omega] at this
    exact this.symm
  -- one supply per pebble off s
  have hsup : ∀ v ∈ S, Gen G (C v • (Pi.single s (F - 2 ^ (D - lev v)) + Pi.single v 1))
      (C v • Pi.single hub 1) := by
    intro v hv
    by_cases h0 : C v = 0
    · rw [h0, zero_smul, zero_smul]; exact Gen.refl _
    obtain ⟨hL1, hL2⟩ := hlev v (Finset.ne_of_mem_erase hv) (Nat.pos_of_ne_zero h0)
    obtain ⟨p, hp, hpv, hph⟩ := H.hub_path v hL1 hL2
    have := Gen.path_with (G := G) (fun j => p (D - j)) (D - L + 1) (D - lev v) (by omega)
      (hwalk p hp)
    simp only [Nat.sub_zero, H.p_D hp, show D - (D - lev v) = lev v by omega, hpv,
      show D - (D - L + 1) = L - 1 by omega, hph] at this
    exact this.nsmul _
  have g1 := Gen.sum S _ _ hsup
  simp only [smul_add, nsmul_single, mul_one, Finset.sum_add_distrib, sum_single_const] at g1
  -- the remaining supplies use s only
  obtain ⟨ph, hph, hphh⟩ := H.path hub
  rw [H.hub_lev] at hphh
  have g2 := Gen.path (G := G) (fun j => ph (D - j)) (D - L + 1) (hwalk ph hph) (2 ^ (L - 1) - M)
  simp only [Nat.sub_zero, H.p_D hph, show D - (D - L + 1) = L - 1 by omega, hphh] at g2
  rw [← hF] at g2
  -- from hub down to x
  have g3 := Gen.path (G := G) (fun j => ph (L - 1 - j)) (L - 1) (fun j hj => by
      have := hph.2 (L - 1 - (j + 1)) (by omega)
      rw [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at this
      exact this.symm) 1
  simp only [Nat.sub_zero, hphh, Nat.sub_self, H.p_zero hph, mul_one] at g3
  have g12 := g1.add g2
  rw [add_assoc, ← single_add', Nat.add_sub_cancel' hM2] at g12
  have hfin := g12.trans g3
  -- the distribution used is below C
  have hsplit : Pi.single s (C s) + ∑ v ∈ S, Pi.single v (C v) = C := by
    have := Finset.add_sum_erase Finset.univ (fun v => (Pi.single v (C v) : V → ℕ))
      (Finset.mem_univ s)
    rw [hS, this, Finset.univ_sum_single]
  have hCs : C s + M = 2 ^ D := by
    rw [hMdef, hS, Finset.add_sum_erase _ _ (Finset.mem_univ s), hC]
  have hT1 : ∑ v ∈ S, C v * (F - 2 ^ (D - lev v)) + M ≤ M * F := by
    rw [hMdef, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : 1 ≤ 2 ^ (D - lev v) := Nat.one_le_two_pow
    have h2 : 1 ≤ F := Nat.one_le_two_pow
    have h3 : F - 2 ^ (D - lev v) + 1 ≤ F := by omega
    calc C v * (F - 2 ^ (D - lev v)) + C v = C v * (F - 2 ^ (D - lev v) + 1) := by ring
      _ ≤ C v * F := Nat.mul_le_mul_left _ h3
  have hT2 : M * F + F * (2 ^ (L - 1) - M) = 2 ^ D := by
    rw [mul_comm M F, ← mul_add, Nat.add_sub_cancel' hM2, hFL]
  have hle : Pi.single s (∑ v ∈ S, C v * (F - 2 ^ (D - lev v)))
      + (∑ v ∈ S, Pi.single v (C v) + Pi.single s (F * (2 ^ (L - 1) - M))) ≤ C := by
    intro u
    have hu := congrFun hsplit u
    simp only [Pi.add_apply] at hu ⊢
    by_cases h : u = s
    · subst h; simp only [Pi.single_eq_same] at hu ⊢; omega
    · simp only [Pi.single_eq_of_ne h] at hu ⊢; omega
  exact hnx ((gen_single_iff_solves _ _).mp (hfin.mono_left hle))

/-! ## Lower bound -/

end Hyp

/-- Weighted count with weight 2^lev. -/
def wsum (lev : V → ℕ) (B : V → ℕ) : ℕ := ∑ v, B v * 2 ^ lev v

theorem wsum_add (lev : V → ℕ) (A B : V → ℕ) : wsum lev (A + B) = wsum lev A + wsum lev B := by
  simp [wsum, add_mul, Finset.sum_add_distrib]

theorem wsum_single (lev : V → ℕ) (a : V) (c : ℕ) : wsum lev (Pi.single a c) = c * 2 ^ lev a := by
  unfold wsum
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem step_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Step G A B) : wsum lev B ≤ wsum lev A := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  have hne : v ≠ w := hvw.ne
  have e : (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)
      + Pi.single v 2 = A + Pi.single w 1 := by
    funext u
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases h1 : u = w
    · subst h1; simp [Ne.symm hne]
    · by_cases h2 : u = v
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
  have := congrArg (wsum lev) e
  rw [wsum_add, wsum_add, wsum_single, wsum_single] at this
  have hl := hadj v w hvw
  have h2 : 2 ^ lev w ≤ 2 * 2 ^ lev v := by
    calc 2 ^ lev w ≤ 2 ^ (lev v + 1) := Nat.pow_le_pow_right (by norm_num) hl
      _ = 2 * 2 ^ lev v := by ring
  omega

theorem reach_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Reach G A B) : wsum lev B ≤ wsum lev A := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (step_wsum hadj hs) ih

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

/-- Fewer than 2^D pebbles on x never reach s. -/
theorem not_solves_lt (n : ℕ) (hn : n < 2 ^ D) : ¬ Solves G (Pi.single x n) s := by
  rintro ⟨B, hR, hB⟩
  have h1 := reach_wsum H.adj_lev hR
  rw [wsum_single, H.lev_x, pow_zero, mul_one] at h1
  have h2 : B s * 2 ^ lev s ≤ wsum lev B :=
    Finset.single_le_sum (f := fun v => B v * 2 ^ lev v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  rw [H.lev_s] at h2
  have h3 : 2 ^ D ≤ B s * 2 ^ D := Nat.le_mul_of_pos_left _ hB
  omega

/-- Every root, given the statement of Sections 4-6 for the root s. -/
theorem solves_all
    (hS : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → Solves G C s)
    (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) : Solves G C t := by
  rcases Nat.eq_zero_or_pos (lev t) with h0 | hpos
  · rw [H.eq_x t h0]; exact H.solves_x C hC
  by_cases hD : lev t = D
  · rw [H.eq_s t hD]
    by_contra hns
    obtain ⟨h1, h2⟩ := H.reduce_s C hC hns
    exact hns (hS C hC h1 h2)
  · exact H.solves_mid C hC t hpos (by have := H.lev_le t; omega)

end Hyp

end Peb3
end


/- Ported from GrahamPebbling.Sec3.Bridge -/
noncomputable section
/-!
# Section 3 in the formal-conjectures vocabulary

IsReachable (formal-conjectures) is the same relation as Peb3.Reach, and under the
abstract hypotheses Hyp the pebbling number is 2^D, given the statement of
Sections 4-6 for the root s (hypothesis hS).
-/

namespace Peb3



open PebblingNumberConjecture

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem isReachable_iff {A B : V → ℕ} : IsReachable G A B ↔ Reach G A B := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | step p h ih => exact ih.tail h
  · intro h
    induction h with
    | refl => exact ⟨PebblePath.refl _⟩
    | tail _ h ih => obtain ⟨p⟩ := ih; exact ⟨PebblePath.step p h⟩

theorem solves_iff {A : V → ℕ} {t : V} :
    Solves G A t ↔ ∃ B, IsReachable G A B ∧ 1 ≤ B t := by
  constructor
  · rintro ⟨B, h, hB⟩; exact ⟨B, isReachable_iff.2 h, hB⟩
  · rintro ⟨B, h, hB⟩; exact ⟨B, isReachable_iff.1 h, hB⟩

variable {lev : V → ℕ} {x s hub : V} {D L : ℕ}

/-- pi(H) = 2^D, given the statement of Sections 4-6 for the root s. -/
theorem Hyp.pebblingNumber_eq (H : Hyp G lev x s hub D L)
    (hS : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → ∃ B, IsReachable G C B ∧ 1 ≤ B s) :
    PebblingNumber G = 2 ^ D := by
  have hS' : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → Solves G C s :=
    fun C h1 h2 h3 => solves_iff.2 (hS C h1 h2 h3)
  have hmem : 2 ^ D ∈ { n | ∀ D : PebbleDistribution V, NumberOfPebbles D = n →
      ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v } := by
    intro C hC t
    exact solves_iff.1 (H.solves_all hS' C hC t)
  unfold PebblingNumber
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro n hn
  by_contra hlt
  push Not at hlt
  have hnum : NumberOfPebbles (Pi.single x n : V → ℕ) = n := by
    simp [NumberOfPebbles]
  exact H.not_solves_lt n hlt (solves_iff.2 (hn (Pi.single x n) hnum s))

end Peb3
end


/- Ported from GrahamPebbling.Sec3.Concrete -/
noncomputable section
/-!
# The concrete graph H satisfies Peb3.Hyp

lev = Vtx.lev, x = .x, s = .s, hub = the level-(L-1) vertex of the line u_{p*}.
-/

namespace Peb3.Concrete

open PebblingLean

variable {P : Params}

lemma L3 (P : Params) : 3 ≤ P.L := P.three_le_L

lemma n_ge (P : Params) : 107 ≤ P.n := by rw [P.hn, P.hy]; norm_num

lemma r_ge (P : Params) : 7 ≤ P.r - 1 := by
  simp only [Params.r, Params.b, P.hn, P.hy, P.hm]; norm_num

lemma c_ge (P : Params) : 1 ≤ P.c := by rw [P.c_eq]; norm_num

lemma t_le (P : Params) : P.t + 3 ≤ P.n := by rw [P.ht, P.hn, P.hy]; norm_num

/-- A small gate of type 1. -/
def gate1 (A : Finset (Fin P.n)) (I : Finset (Fin P.y)) (B : Finset (Fin P.z))
    (hA : pstar P ∈ A) (hAc : A.card ≤ 2) (hI : I.card ≤ 1) (hB : B.card ≤ 1) : Gate P :=
  ⟨(A, I, B), hA, by have := r_ge P; simp only; omega,
    Or.inl ⟨by have := c_ge P; simp only; omega, by have := t_le P; simp only; omega⟩⟩

lemma card_pair (a b : Fin P.n) : ({a, b} : Finset (Fin P.n)).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

/-- A gate through a given low line. -/
def lineGate : Line P → Gate P
  | .up i => gate1 {pstar P, i} ∅ ∅ (by simp) (card_pair _ _) (by simp) (by simp)
  | .uz i => gate1 {pstar P} ∅ {i} (by simp) (by simp) (by simp) (by simp)
  | .k q p => gate1 {pstar P, p} {q} ∅ (by simp) (card_pair _ _) (by simp) (by simp)

/-- A level-1 neighbour of a low line. -/
def lineBase : Line P → Base P
  | .up i => .p i
  | .uz i => .z i
  | .k q _ => .q q

/-- A low line starting at a given level-1 vertex. -/
def baseLine : Base P → Line P
  | .p i => .up i
  | .q i => .k i (pstar P)
  | .z i => .uz i

lemma lineBase_ok (l : Line P) : l.base (lineBase l) := by
  cases l <;> simp [Line.base, lineBase]

lemma baseLine_ok (b : Base P) : (baseLine b).base b := by
  cases b <;> simp [Line.base, baseLine]

lemma lineGate_ok (l : Line P) : l.through (lineGate l) := by
  cases l <;> simp [Line.through, lineGate, gate1, Gate.A, Gate.I, Gate.B]

lemma up_through (g : Gate P) : (Line.up (pstar P)).through g := g.pstar_mem

lemma up_base : (Line.up (pstar P)).base (.p (pstar P)) := rfl

/-- The layered walk x, b, the line l (levels 2..L-1), the gate g (levels L..D-1), s. -/
def mkPath (b : Base P) (l : Line P) (g : Gate P) (j : ℕ) : Vtx P :=
  if h0 : j = 0 then .x
  else if h1 : j = 1 then .one b
  else if h : j < P.L then .low l ⟨j - 2, by omega⟩
  else if h' : j < P.D then .high g ⟨j - P.L, by omega⟩
  else .s

lemma mkPath_lev (b : Base P) (l : Line P) (g : Gate P) (j : ℕ) (hj : j ≤ P.D) :
    (mkPath b l g j).lev = j := by
  have := L3 P
  unfold mkPath
  split_ifs <;> simp only [Vtx.lev] <;> omega

lemma mkPath_adj (b : Base P) (l : Line P) (g : Gate P) (hb : l.base b) (hg : l.through g)
    (j : ℕ) (hj : j < P.D) : (H P).Adj (mkPath b l g j) (mkPath b l g (j + 1)) := by
  have := L3 P
  have hD := P.hD
  unfold mkPath
  split_ifs <;> first
    | contradiction
    | omega
    | exact adj_x_one _
    | (refine adj_one_low hb _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_low_succ _ _ _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_low_high hg _ ?_ _ ?_ <;> (try simp only [Fin.val_mk]) <;> omega)
    | (refine adj_high_succ _ _ _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_high_s _ _ ?_; (try simp only [Fin.val_mk]); omega)

lemma mkPath_layered (b : Base P) (l : Line P) (g : Gate P) (hb : l.base b) (hg : l.through g) :
    IsLayered (H P) Vtx.lev P.D (mkPath b l g) :=
  ⟨fun j hj => mkPath_lev b l g j hj, fun j hj => mkPath_adj b l g hb hg j hj⟩

lemma mkPath_low (b : Base P) (l : Line P) (g : Gate P) (j : Fin (P.L - 2)) :
    mkPath b l g (j.val + 2) = .low l j := by
  have := j.isLt
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1

lemma mkPath_high (b : Base P) (l : Line P) (g : Gate P) (j : Fin (P.D - P.L)) :
    mkPath b l g (P.L + j.val) = .high g j := by
  have := j.isLt
  have := L3 P
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1
  ext; simp

lemma mkPath_D (b : Base P) (l : Line P) (g : Gate P) : mkPath b l g P.D = .s := by
  have := L3 P
  have := P.L_lt_D
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

lemma path_exists (v : Vtx P) :
    ∃ p, IsLayered (H P) Vtx.lev P.D p ∧ p v.lev = v := by
  have := L3 P
  cases v with
  | x =>
    exact ⟨_, mkPath_layered _ _ _ up_base (lineGate_ok _), by simp [Vtx.lev, mkPath]⟩
  | one b =>
    exact ⟨_, mkPath_layered _ _ _ (baseLine_ok b) (lineGate_ok _), by simp [Vtx.lev, mkPath]⟩
  | low l j =>
    exact ⟨_, mkPath_layered _ _ _ (lineBase_ok l) (lineGate_ok l), mkPath_low _ _ _ j⟩
  | high g j =>
    exact ⟨_, mkPath_layered _ _ _ up_base (up_through g), mkPath_high _ _ _ j⟩
  | s =>
    exact ⟨_, mkPath_layered _ _ _ up_base (lineGate_ok (.up (pstar P))), mkPath_D _ _ _⟩

/-- The hub: u_{p*} on level L-1. -/
def hub (P : Params) : Vtx P := .low (.up (pstar P)) ⟨P.L - 3, by have := L3 P; omega⟩

lemma hub_path (v : Vtx P) (h1 : P.L ≤ v.lev) (h2 : v.lev < P.D) :
    ∃ p, IsLayered (H P) Vtx.lev P.D p ∧ p v.lev = v ∧ p (P.L - 1) = hub P := by
  have := L3 P
  cases v with
  | high g j =>
    refine ⟨_, mkPath_layered _ _ _ up_base (up_through g), mkPath_high _ _ _ j, ?_⟩
    have e := mkPath_low (.p (pstar P)) (.up (pstar P)) g ⟨P.L - 3, by omega⟩
    rw [show P.L - 3 + 2 = P.L - 1 by omega] at e
    exact e
  | x => simp [Vtx.lev] at h1; omega
  | one => simp [Vtx.lev] at h1; omega
  | low l j => simp only [Vtx.lev] at h1; have := j.isLt; omega
  | s => simp [Vtx.lev] at h2

lemma lev_le (v : Vtx P) : v.lev ≤ P.D := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => simp [Vtx.lev]
  | one => simp only [Vtx.lev]; omega
  | low l j => simp only [Vtx.lev]; have := j.isLt; omega
  | high g j => simp only [Vtx.lev]; have := j.isLt; omega
  | s => simp [Vtx.lev]

lemma eq_x (v : Vtx P) (h : v.lev = 0) : v = .x := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => rfl
  | one => simp [Vtx.lev] at h
  | low l j => simp [Vtx.lev] at h
  | high g j => simp only [Vtx.lev] at h; omega
  | s => simp only [Vtx.lev] at h; omega

lemma eq_s (v : Vtx P) (h : v.lev = P.D) : v = .s := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => simp only [Vtx.lev] at h; omega
  | one => simp only [Vtx.lev] at h; omega
  | low l j => simp only [Vtx.lev] at h; have := j.isLt; omega
  | high g j => simp only [Vtx.lev] at h; have := j.isLt; omega
  | s => rfl

lemma edge_lev {u v : Vtx P} (h : Edge u v) : v.lev ≤ u.lev + 1 ∧ u.lev ≤ v.lev + 1 := by
  have := L3 P
  have := P.L_lt_D
  cases u <;> cases v <;> simp only [Edge] at h <;> simp only [Vtx.lev]
  all_goals omega

lemma adj_lev (u v : Vtx P) (h : (H P).Adj u v) : v.lev ≤ u.lev + 1 := by
  rcases (H_adj.1 h).2 with h | h
  · exact (edge_lev h).1
  · exact (edge_lev h).2

lemma clique (u v : Vtx P) (h2 : 2 ≤ u.lev) (hD : u.lev < P.D) (he : u.lev = v.lev)
    (hne : u ≠ v) : (H P).Adj u v := by
  have := L3 P
  have := P.L_lt_D
  cases u with
  | x => simp [Vtx.lev] at h2
  | one => simp [Vtx.lev] at h2
  | s => simp [Vtx.lev] at hD
  | low l j =>
    cases v with
    | low l' j' =>
      have hj : j = j' := Fin.ext (by simp only [Vtx.lev] at he; omega)
      subst hj
      exact adj_low_same (fun e => hne (by rw [e])) j
    | x => simp only [Vtx.lev] at he; omega
    | one => simp only [Vtx.lev] at he; omega
    | high g j' => simp only [Vtx.lev] at he; have := j.isLt; omega
    | s => simp only [Vtx.lev] at he; have := j.isLt; omega
  | high g j =>
    cases v with
    | high g' j' =>
      have hj : j = j' := Fin.ext (by simp only [Vtx.lev] at he; omega)
      subst hj
      exact adj_high_same (fun e => hne (by rw [e])) j
    | x => simp only [Vtx.lev] at he; omega
    | one => simp only [Vtx.lev] at he; omega
    | low l j' => simp only [Vtx.lev] at he; have := j'.isLt; omega
    | s => simp only [Vtx.lev] at he; have := j.isLt; omega

/-! ## The vertex count: 3 N^2 < 2^(L-1) -/

def toSum : Vtx P → Unit ⊕ (Base P ⊕ ((Line P × Fin (P.L - 2)) ⊕ ((Gate P × Fin (P.D - P.L)) ⊕ Unit)))
  | .x => .inl ()
  | .one b => .inr (.inl b)
  | .low l j => .inr (.inr (.inl (l, j)))
  | .high g j => .inr (.inr (.inr (.inl (g, j))))
  | .s => .inr (.inr (.inr (.inr ())))

lemma toSum_inj : Function.Injective (toSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

def baseSum : Base P → Fin P.n ⊕ (Fin P.y ⊕ Fin P.z)
  | .p i => .inl i
  | .q i => .inr (.inl i)
  | .z i => .inr (.inr i)

lemma baseSum_inj : Function.Injective (baseSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [baseSum]

def lineSum : Line P → Fin P.n ⊕ (Fin P.z ⊕ (Fin P.y × Fin P.n))
  | .up i => .inl i
  | .uz i => .inr (.inl i)
  | .k q p => .inr (.inr (q, p))

lemma lineSum_inj : Function.Injective (lineSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [lineSum]

lemma card_Vtx_le : Fintype.card (Vtx P) ≤ 1 + (Fintype.card (Base P) +
    (Fintype.card (Line P) * (P.L - 2) + (Fintype.card (Gate P) * (P.D - P.L) + 1))) := by
  have := Fintype.card_le_of_injective _ (toSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] using this

lemma card_Base_le : Fintype.card (Base P) ≤ P.n + (P.y + P.z) := by
  have := Fintype.card_le_of_injective _ (baseSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_fin] using this

lemma card_Line_le : Fintype.card (Line P) ≤ P.n + (P.z + P.y * P.n) := by
  have := Fintype.card_le_of_injective _ (lineSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this

lemma card_Gate_le : Fintype.card (Gate P) ≤ 2 ^ P.n * (2 ^ P.y * 2 ^ P.z) := by
  have := Fintype.card_le_of_injective (fun g : Gate P => g.1) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] using this

lemma card_bound (P : Params) : 3 * Fintype.card (Vtx P) ^ 2 < 2 ^ (P.L - 1) := by
  set K := 2 ^ P.n with hK
  have hn107 := n_ge P
  have hnK : P.n ≤ K := (Nat.lt_two_pow_self).le
  have hyn : P.y ≤ P.n := by rw [P.hn, P.hy]; norm_num
  have hzn : P.z ≤ P.n := Nat.sub_le _ _
  have hDK : P.D ≤ K := by
    have h1 : P.D < 2 ^ 107 := by rw [P.hD, P.hL, P.hn, P.hy]; norm_num
    have h2 : 2 ^ 107 ≤ K := Nat.pow_le_pow_right (by norm_num) hn107
    omega
  have hLD := P.L_lt_D
  have hyK : 2 ^ P.y ≤ K := Nat.pow_le_pow_right (by norm_num) hyn
  have hzK : 2 ^ P.z ≤ K := Nat.pow_le_pow_right (by norm_num) hzn
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hB := card_Base_le (P := P)
  have hLi := card_Line_le (P := P)
  have hG := card_Gate_le (P := P)
  have hV := card_Vtx_le (P := P)
  have e1 : Fintype.card (Base P) ≤ 3 * K := by omega
  have e2 : Fintype.card (Line P) ≤ 2 * K + K * K := by
    have := Nat.mul_le_mul (hyn.trans hnK) hnK
    omega
  have e3 : Fintype.card (Line P) * (P.L - 2) ≤ (2 * K + K * K) * K :=
    Nat.mul_le_mul e2 (by omega)
  have e4 : Fintype.card (Gate P) * (P.D - P.L) ≤ K * (K * K) * K :=
    Nat.mul_le_mul (hG.trans (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hyK hzK))) (by omega)
  have k2 : K ≤ K * K := Nat.le_mul_of_pos_left _ hK1
  have k3 : K * K ≤ K * K * K := Nat.le_mul_of_pos_right _ hK1
  have k4 : K * K * K ≤ K * K * K * K := Nat.le_mul_of_pos_right _ hK1
  have hN : Fintype.card (Vtx P) ≤ 9 * (K * K * K * K) := by nlinarith
  have hN2 : Fintype.card (Vtx P) ^ 2 ≤ (9 * (K * K * K * K)) ^ 2 := Nat.pow_le_pow_left hN 2
  have hK8 : (K * K * K * K) ^ 2 = 2 ^ (8 * P.n) := by
    rw [hK, ← pow_add, ← pow_add, ← pow_add, ← pow_mul]; ring_nf
  have hpos : 0 < 2 ^ (8 * P.n) := by positivity
  have h3 : 3 * Fintype.card (Vtx P) ^ 2 < 2 ^ 8 * 2 ^ (8 * P.n) := by
    have : (9 * (K * K * K * K)) ^ 2 = 81 * 2 ^ (8 * P.n) := by rw [mul_pow, hK8]; norm_num
    rw [this] at hN2
    omega
  have h4 : 2 ^ 8 * 2 ^ (8 * P.n) ≤ 2 ^ (P.L - 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [P.hL]; omega)
  omega

/-! ## The instance -/

theorem hyp (P : Params) : Peb3.Hyp (H P) Vtx.lev .x .s (hub P) P.D P.L where
  lev_x := rfl
  lev_s := rfl
  lev_le := lev_le
  eq_x := eq_x
  eq_s := eq_s
  adj_lev := adj_lev
  clique := clique
  path := path_exists
  hub_lev := by have := L3 P; simp only [hub, Vtx.lev]; omega
  hub_path := hub_path
  two_le_L := by have := L3 P; omega
  twoL_le_D := by rw [P.hD]; omega
  card_bound := card_bound P

end Peb3.Concrete

namespace Peb3.Concrete

open PebblingLean PebblingNumberConjecture

/-- pi(H) = 2^D for the concrete H, given the statement of Sections 4-6 for the root s. -/
theorem pebblingNumber_H (P : Params)
    (hS : ∀ C : Vtx P → ℕ, ∑ v, C v = 2 ^ P.D →
      ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P) ^ 2 →
      (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P.L - 2) → ∃ B, IsReachable (H P) C B ∧ 1 ≤ B Vtx.s) :
    PebblingNumber (H P) = 2 ^ P.D :=
  (hyp P).pebblingNumber_eq hS

end Peb3.Concrete
end


/- Ported from GrahamPebbling.Sec4.Basic -/
noncomputable section
/-!
# Pebbling moves

`Move` has the same shape as `IsPebblingMove` in google-deepmind/formal-conjectures
(FormalConjectures/Wikipedia/PebblingNumberConjecture.lean); `Reach` is its reflexive-transitive
closure.  `CanGet G A v k`: from `A` one can reach a distribution with at least `k` pebbles on `v`.
-/

namespace Sec4

variable {V : Type*} [DecidableEq V]

def Move (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  ∃ v w : V, 2 ≤ A v ∧ G.Adj v w ∧
    B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u

def Reach (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop := Relation.ReflTransGen (Move G)

def CanGet (G : SimpleGraph V) (A : V → ℕ) (v : V) (k : ℕ) : Prop :=
  ∃ B, Reach G A B ∧ k ≤ B v

/-- there is a walk of length exactly `j` from `a` to `b` -/
def WL (G : SimpleGraph V) (a b : V) (j : ℕ) : Prop :=
  ∃ p : G.Walk a b, p.length = j

variable {G : SimpleGraph V}

theorem Move.add_right {A B : V → ℕ} (h : Move G A B) (E : V → ℕ) :
    Move G (A + E) (B + E) := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  refine ⟨v, w, ?_, hvw, ?_⟩
  · simp only [Pi.add_apply]; omega
  · funext u
    simp only [Pi.add_apply]
    by_cases hw : u = w
    · subst hw; simp; omega
    · by_cases hu : u = v
      · subst hu; simp only [hw, ite_false, ite_true]; omega
      · simp [hw, hu]

theorem Reach.refl' (A : V → ℕ) : Reach G A A := Relation.ReflTransGen.refl

theorem Reach.trans {A B C : V → ℕ} (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h1 h2

theorem Reach.add_right {A B : V → ℕ} (h : Reach G A B) (E : V → ℕ) :
    Reach G (A + E) (B + E) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (hm.add_right E)

theorem Reach.add_left {A B : V → ℕ} (h : Reach G A B) (E : V → ℕ) :
    Reach G (E + A) (E + B) := by
  simpa [add_comm] using h.add_right E

theorem Reach.add {A B A' B' : V → ℕ} (h : Reach G A B) (h' : Reach G A' B') :
    Reach G (A + A') (B + B') :=
  (h.add_right A').trans (h'.add_left B)

theorem CanGet.zero (A : V → ℕ) (v : V) : CanGet G A v 0 := ⟨A, Reach.refl' A, Nat.zero_le _⟩

theorem CanGet.self (A : V → ℕ) (v : V) : CanGet G A v (A v) := ⟨A, Reach.refl' A, le_rfl⟩

theorem CanGet.of_reach {A B : V → ℕ} {v : V} {k : ℕ} (hAB : Reach G A B) (h : CanGet G B v k) :
    CanGet G A v k := by
  obtain ⟨C, hC, hk⟩ := h
  exact ⟨C, hAB.trans hC, hk⟩

theorem CanGet.mono {A A' : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (hA : A ≤ A')
    (hk : k' ≤ k) : CanGet G A' v k' := by
  obtain ⟨B, hB, hkB⟩ := h
  have e : A + (A' - A) = A' := by
    funext u; have h' : A u ≤ A' u := hA u; simp only [Pi.add_apply, Pi.sub_apply]; omega
  have h2 := hB.add_right (A' - A)
  rw [e] at h2
  refine ⟨B + (A' - A), h2, ?_⟩
  simp only [Pi.add_apply]; omega

theorem CanGet.le {A : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (hk : k' ≤ k) :
    CanGet G A v k' := h.mono le_rfl hk

theorem CanGet.add {A A' : V → ℕ} {v : V} {k k' : ℕ} (h : CanGet G A v k) (h' : CanGet G A' v k') :
    CanGet G (A + A') v (k + k') := by
  obtain ⟨B, hB, hk⟩ := h
  obtain ⟨B', hB', hk'⟩ := h'
  refine ⟨B + B', hB.add hB', ?_⟩
  simp only [Pi.add_apply]; omega

theorem CanGet.single (v : V) (k : ℕ) : CanGet G (Pi.single v k) v k := by
  simpa using CanGet.self (G := G) (Pi.single v k) v

theorem Reach.move_many {A : V → ℕ} {v w : V} (hvw : G.Adj v w) :
    ∀ k : ℕ, 2 * k ≤ A v → ∃ B, Reach G A B ∧ A w + k ≤ B w := by
  intro k
  induction k generalizing A with
  | zero => intro _; exact ⟨A, Reach.refl' A, le_refl _⟩
  | succ k ih =>
    intro hk
    have hne : v ≠ w := hvw.ne
    let A1 : V → ℕ := fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u
    have hm : Move G A A1 := ⟨v, w, by omega, hvw, rfl⟩
    have h1v : A1 v = A v - 2 := by simp [A1, hne]
    have h1w : A1 w = A w + 1 := by simp [A1]
    obtain ⟨B, hB, hBw⟩ := ih (A := A1) (by omega)
    exact ⟨B, Relation.ReflTransGen.head hm hB, by omega⟩

theorem CanGet.step {A : V → ℕ} {v w : V} {k : ℕ} (h : CanGet G A v (2 * k)) (hvw : G.Adj v w) :
    CanGet G A w k := by
  obtain ⟨B, hB, hk⟩ := h
  obtain ⟨B', hB', hw⟩ := Reach.move_many (A := B) hvw k hk
  exact ⟨B', hB.trans hB', by omega⟩

theorem CanGet.walk {A : V → ℕ} {v w : V} (p : G.Walk v w) :
    ∀ {k : ℕ}, CanGet G A v (2 ^ p.length * k) → CanGet G A w k := by
  induction p with
  | nil => intro k h; simpa using h
  | cons hadj p ih =>
    intro k h
    apply ih
    apply CanGet.step _ hadj
    have e : 2 ^ (SimpleGraph.Walk.cons hadj p).length * k = 2 * (2 ^ p.length * k) := by
      rw [SimpleGraph.Walk.length_cons, pow_succ]; ring
    rwa [e] at h

theorem CanGet.wl {A : V → ℕ} {v w : V} {j k : ℕ} (hw : WL G v w j)
    (h : CanGet G A v (2 ^ j * k)) : CanGet G A w k := by
  obtain ⟨p, rfl⟩ := hw
  exact CanGet.walk p h

/-- use pebbles first gathered on `w` together with further pebbles `E` -/
theorem CanGet.chain {A E : V → ℕ} {w v : V} {j k : ℕ} (h1 : CanGet G A w j)
    (h2 : CanGet G (Pi.single w j + E) v k) : CanGet G (A + E) v k := by
  obtain ⟨B, hB, hj⟩ := h1
  have hle : Pi.single w j + E ≤ B + E := by
    intro u
    simp only [Pi.add_apply]
    by_cases hu : u = w
    · subst hu; simp; omega
    · simp [hu]
  exact CanGet.of_reach (hB.add_right E) (h2.mono hle le_rfl)

omit [DecidableEq V] in
theorem WL.refl (a : V) : WL G a a 0 := ⟨SimpleGraph.Walk.nil, rfl⟩

omit [DecidableEq V] in
theorem WL.adj {a b : V} (h : G.Adj a b) : WL G a b 1 :=
  ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, rfl⟩

omit [DecidableEq V] in
theorem WL.trans {a b c : V} {i j : ℕ} (h1 : WL G a b i) (h2 : WL G b c j) : WL G a c (i + j) := by
  obtain ⟨p, rfl⟩ := h1
  obtain ⟨q, rfl⟩ := h2
  exact ⟨p.append q, SimpleGraph.Walk.length_append p q⟩

omit [DecidableEq V] in
theorem WL.cast {a b : V} {i j : ℕ} (h : WL G a b i) (e : i = j) : WL G a b j := e ▸ h

/-- bridge to the formal-conjectures notion of reachability -/
theorem Reach.toFC {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : V → ℕ}
    (h : Reach G A B) : PebblingNumberConjecture.IsReachable G A B := by
  induction h with
  | refl => exact ⟨PebblingNumberConjecture.PebblePath.refl _⟩
  | tail _ hm ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨v, w, h1, h2, h3⟩ := hm
    exact ⟨p.step ⟨v, w, h1, h2, h3⟩⟩

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Params -/
noncomputable section
/-!
# Constants of the construction (COUNTEREXAMPLE.md §1)

Names use doubled letters so that they do not clash with binders.
-/

namespace Sec4

def mm : ℕ := 20
def tt : ℕ := 10
irreducible_def yy : ℕ := 10 ^ 20
irreducible_def nn : ℕ := 10 ^ 9 * yy
irreducible_def zz : ℕ := nn - 2 * mm
def bb : ℕ := yy - mm
def rr : ℕ := nn + bb
/-- `c = 0.36 y` -/
def cc : ℕ := 36 * 10 ^ 18
/-- `c' = b - 1 - c` -/
def cc' : ℕ := bb - 1 - cc
irreducible_def LL : ℕ := 100 * nn
irreducible_def DD : ℕ := 10 * LL

theorem nn_pos : 0 < nn := by rw [nn_def, yy_def]; norm_num
theorem yy_pos : 0 < yy := by rw [yy_def]; norm_num
theorem zz_pos : 0 < zz := by rw [zz_def, nn_def, yy_def]; norm_num [mm]

instance : NeZero nn := ⟨nn_pos.ne'⟩
instance : NeZero yy := ⟨yy_pos.ne'⟩
instance : NeZero zz := ⟨zz_pos.ne'⟩

/-- the fixed element `p_* ∈ P` -/
def pstar : Fin nn := ⟨0, nn_pos⟩

/-- the two classes of gates (with `a ≥ 1`, `a + i + t ≤ n` is `a ≤ n - i - t`) -/
def GateClass (a i : ℕ) : Prop :=
  (i ≤ cc ∧ a + i + tt ≤ nn) ∨ (a ≤ (nn - mm - 1) / 2 ∧ (i ≤ cc' ∨ a + i ≤ bb + tt))

/-- a gate `(A, I, B)`: condition (1) and one of the two classes -/
def ValidGate (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) : Prop :=
  pstar ∈ A ∧ A.card + 3 * I.card + 2 * B.card ≤ rr - 1 ∧ GateClass A.card I.card

end Sec4
end


/- Ported from GrahamPebbling.Sec56.Defs -/
noncomputable section
/-!
# 第 5、6 节：选行引理 (6) 与各情形下门的构造

本文件只陈述第 4.3 节末留给第 5、6 节的抽象问题：
在第 4.3 节的消去之后，给定 P 上的三类位置（普通 X、有标记 V、空 U）、
行集 R 中标记数至少为 2 的行集 J 及其 k_{qp} 标记、双石行集 H2 与 Z_0，
选出符合门的定义且满足 (5) 的 A ⊆ P、I ⊆ R，以及捐给双石行的普通位置 Don 与接受的行 DR。
-/

open Finset

namespace Pebbling.Sec56

/-! ## 第 1 节的常数 -/

def m : ℕ := 20
def t : ℕ := 10
def y : ℕ := 10 ^ 20
def n : ℕ := 10 ^ 9 * y
def b : ℕ := y - m
def r : ℕ := n + b
/-- c = 0.36 y -/
def c : ℕ := 36 * 10 ^ 18
/-- c' = b - 1 - c -/
def c' : ℕ := b - 1 - c

/-- 第 4.3 节末的数据。列（P 的元素）取值于 α，行（R 的元素）取值于 β。
`Mk` 是 J 中各行的 k_{qp} 标记，记作 (q, p)。空位置 U 取为 P 中除普通、有标记位置外的其余位置。 -/
structure Data (α β : Type*) where
  P : Finset α
  R : Finset β
  pstar : α
  Xs : Finset α
  Vs : Finset α
  J : Finset β
  H2 : Finset β
  Mk : Finset (β × α)
  Z0 : ℕ
  card_P : P.card = n
  card_R : R.card = y
  pstar_mem : pstar ∈ P
  Xs_sub : Xs ⊆ P
  Vs_sub : Vs ⊆ P
  XV_disj : Disjoint Xs Vs
  J_sub : J ⊆ R
  H2_sub : H2 ⊆ R
  H2_J : Disjoint H2 J
  Mk_sub : Mk ⊆ J ×ˢ P
  J_two : ∀ q ∈ J, ∃ p₁ p₂, p₁ ≠ p₂ ∧ (q, p₁) ∈ Mk ∧ (q, p₂) ∈ Mk

namespace Data

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 空位置 U -/
def Us : Finset α := D.P \ (D.Xs ∪ D.Vs)

/-- 行 q 的标记数 k_q -/
def kq (q : β) : ℕ := (D.Mk.filter (fun x => x.1 = q)).card

/-- E = K - l -/
def E : ℤ := (D.Mk.card : ℤ) - D.J.card

/-- 门 (A, I, ·) 连同捐出的普通位置 Don 与接受捐助的双石行 DR 满足门的定义中与 B 无关的条件、
选 B 的前提，以及不等式 (5)。其中
d = |Don|，e = |(X \ A) \ Don|，f = |V \ A|，w = |A ∩ U|，i₀ = |I ∩ H2|，
κ = #{(q,p) ∈ Mk : q ∈ I, p ∈ A}。 -/
def Good (A : Finset α) (I : Finset β) (Don : Finset α) (DR : Finset β) : Prop :=
  A ⊆ D.P ∧ I ⊆ D.R ∧ D.pstar ∈ A ∧
  Don ⊆ D.Xs \ A ∧ DR ⊆ D.H2 \ I ∧ DR.card = Don.card ∧
  A.card + 3 * I.card ≤ r - 1 ∧
  (5 * y ≤ D.Z0 ∨ y + m ≤ A.card) ∧
  ((I.card ≤ c ∧ A.card + I.card + t ≤ n) ∨
    (A.card ≤ (n - m - 1) / 2 ∧ (I.card ≤ c' ∨ A.card + I.card ≤ b + t))) ∧
  (D.H2.card : ℤ) + D.E ≤
    (m : ℤ) - 2 + 2 * D.Vs.card + Don.card - ((D.Xs \ A) \ Don).card
      - 4 * (D.Vs \ A).card + 4 * (I ∩ D.H2).card
      + 4 * (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ A)).card
      - 3 * I.card - (A ∩ D.Us).card

end Data

end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec4.Interface -/
noncomputable section
/-!
# Interface of §4 (COUNTEREXAMPLE.md §4.1–4.3)

* `HFacts`: the adjacency facts about the graph `H` that §4 uses (to be provided for the concrete `H`).
* `Helpers`: the non-source stones of a configuration, listed by label:
  level-1 vertices `P, R, Z` and the low vertical lines `u_p, u_v, k_{qp}` at levels `2 … L-1`.
* `sec4_main`: if the source `x` carries `2^D - M` stones and the `M < 2^(D-L)` helpers are as
  above, then `s` is reachable, given the §5–6 result in the form of `Sec56.Data.Good`.
-/

namespace Sec4

open Finset

structure HFacts where
  V : Type
  [dec : DecidableEq V]
  G : SimpleGraph V
  x : V
  s : V
  vP : Fin nn → V
  vR : Fin yy → V
  vZ : Fin zz → V
  /-- `uP p j`: the vertex `u_p` on level `j` (`2 ≤ j ≤ L-1`) -/
  uP : Fin nn → ℕ → V
  uZ : Fin zz → ℕ → V
  /-- `kk q p j`: the vertex `k_{qp}` on level `j` -/
  kk : Fin yy → Fin nn → ℕ → V
  /-- `gv A I B`: the vertex of the gate `(A, I, B)` on level `L` -/
  gv : Finset (Fin nn) → Finset (Fin yy) → Finset (Fin zz) → V
  adj_xP : ∀ p, G.Adj x (vP p)
  adj_xR : ∀ q, G.Adj x (vR q)
  adj_xZ : ∀ v, G.Adj x (vZ v)
  adj_PP : ∀ p, p ≠ pstar → G.Adj (vP p) (vP pstar)
  adj_ZP : ∀ v, G.Adj (vZ v) (vP pstar)
  adj_PuP : ∀ p, G.Adj (vP p) (uP p 2)
  adj_ZuZ : ∀ v, G.Adj (vZ v) (uZ v 2)
  adj_Rk : ∀ q p, G.Adj (vR q) (kk q p 2)
  adj_Pk : ∀ q p, G.Adj (vP p) (kk q p 2)
  adj_uP : ∀ p j, 2 ≤ j → j + 2 ≤ LL → G.Adj (uP p j) (uP p (j + 1))
  adj_uZ : ∀ v j, 2 ≤ j → j + 2 ≤ LL → G.Adj (uZ v j) (uZ v (j + 1))
  adj_kk : ∀ q p j, 2 ≤ j → j + 2 ≤ LL → G.Adj (kk q p j) (kk q p (j + 1))
  adj_uP_h : ∀ p j, p ≠ pstar → 2 ≤ j → j + 1 ≤ LL → G.Adj (uP p j) (uP pstar j)
  adj_uZ_h : ∀ v j, 2 ≤ j → j + 1 ≤ LL → G.Adj (uZ v j) (uP pstar j)
  adj_kk_h : ∀ q p j, 2 ≤ j → j + 1 ≤ LL → G.Adj (kk q p j) (uP pstar j)
  adj_gP : ∀ A I B, ValidGate A I B → ∀ p ∈ A, G.Adj (uP p (LL - 1)) (gv A I B)
  adj_gZ : ∀ A I B, ValidGate A I B → ∀ v ∈ B, G.Adj (uZ v (LL - 1)) (gv A I B)
  adj_gk : ∀ A I B, ValidGate A I B → ∀ q ∈ I, ∀ p ∈ A, G.Adj (kk q p (LL - 1)) (gv A I B)
  gate_s : ∀ A I B, ValidGate A I B → WL G (gv A I B) s (DD - LL)

instance (F : HFacts) : DecidableEq F.V := F.dec

structure Helpers where
  hP : Fin nn → ℕ
  hR : Fin yy → ℕ
  hZ : Fin zz → ℕ
  huP : Fin nn → ℕ → ℕ
  huZ : Fin zz → ℕ → ℕ
  hk : Fin yy → Fin nn → ℕ → ℕ
  supp_uP : ∀ p j, huP p j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL
  supp_uZ : ∀ v j, huZ v j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL
  supp_kk : ∀ q p j, hk q p j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL

/-- the number `M` of helpers -/
def Helpers.total (h : Helpers) : ℕ :=
  ∑ p, h.hP p + ∑ q, h.hR q + ∑ v, h.hZ v + ∑ p, ∑ j ∈ range LL, h.huP p j
    + ∑ v, ∑ j ∈ range LL, h.huZ v j + ∑ q, ∑ p, ∑ j ∈ range LL, h.hk q p j

/-- the helpers as a distribution on `H` -/
def HFacts.cfg (F : HFacts) (h : Helpers) : F.V → ℕ :=
  ∑ p, Pi.single (F.vP p) (h.hP p) + ∑ q, Pi.single (F.vR q) (h.hR q)
    + ∑ v, Pi.single (F.vZ v) (h.hZ v) + ∑ p, ∑ j ∈ range LL, Pi.single (F.uP p j) (h.huP p j)
    + ∑ v, ∑ j ∈ range LL, Pi.single (F.uZ v j) (h.huZ v j)
    + ∑ q, ∑ p, ∑ j ∈ range LL, Pi.single (F.kk q p j) (h.hk q p j)

/-- the statement that §5–6 provide (`Pebbling.Sec56.Data.exists_good`) -/
def Sec56Result : Prop :=
  ∀ Dt : Pebbling.Sec56.Data (Fin nn) (Fin yy),
    (10 ^ 4 * Pebbling.Sec56.y ≤ Dt.Xs.card ∨ 10 ^ 4 * Pebbling.Sec56.y ≤ Dt.Vs.card ∨
      5 * Pebbling.Sec56.y ≤ Dt.Z0) →
    ∃ A I Don DR, Dt.Good A I Don DR

end Sec4
end


/- Ported from GrahamPebbling.Sec3.HFacts -/
noncomputable section
/-!
# The concrete graph H (with P0) as an instance of Sec4.HFacts
-/



namespace Peb3.HF

open PebblingLean Sec4

lemma hn : nn = P0.n := by rw [nn_def, yy_def, P0.hn, P0.hy]
lemma hy : yy = P0.y := by rw [yy_def, P0.hy]
lemma hm : mm = P0.m := by rw [P0.hm]; rfl
lemma ht : tt = P0.t := by rw [P0.ht]; rfl
lemma hz : zz = P0.z := by rw [zz_def, hn, hm]; rfl
lemma hL : LL = P0.L := by rw [LL_def, hn, P0.hL]
lemma hD : DD = P0.D := by rw [DD_def, hL, P0.hD]
lemma hb : bb = P0.b := by unfold bb; rw [hy, hm]; rfl
lemma hr : rr = P0.r := by unfold rr; rw [hn, hb]; rfl
lemma hc : cc = P0.c := by rw [Params.c_eq]; rfl
lemma hc' : cc' = P0.c' := by unfold cc'; rw [hb, hc]; rfl

lemma L3 : 3 ≤ P0.L := P0.three_le_L
lemma LD : P0.L < P0.D := P0.L_lt_D

def eN : Fin nn ≃ Fin P0.n := finCongr hn
def eY : Fin yy ≃ Fin P0.y := finCongr hy
def eZ : Fin zz ≃ Fin P0.z := finCongr hz

lemma eN_pstar : eN Sec4.pstar = PebblingLean.pstar P0 := Fin.ext rfl

/-- The vertex of a low line on level j (junk outside levels 2..L-1). -/
def lowV (l : Line P0) (j : ℕ) : Vtx P0 :=
  if h : j - 2 < P0.L - 2 then .low l ⟨j - 2, h⟩ else .x

lemma lowV_eq (l : Line P0) (j : ℕ) (h : j - 2 < P0.L - 2) : lowV l j = .low l ⟨j - 2, h⟩ :=
  dif_pos h

/-- The gate of a triple, as a gate of H. -/
def tri (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) :
    Finset (Fin P0.n) × Finset (Fin P0.y) × Finset (Fin P0.z) :=
  (A.map eN.toEmbedding, I.map eY.toEmbedding, B.map eZ.toEmbedding)

lemma valid_cond {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}
    (h : ValidGate A I B) : GateCond P0 (tri A I B) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold GateClass at h3
  refine ⟨?_, ?_, ?_⟩
  · simp only [tri]
    rw [← eN_pstar]
    exact Finset.mem_map_of_mem _ h1
  · simp only [tri, Finset.card_map]
    rw [← hr]; exact h2
  · simp only [tri, Finset.card_map]
    rw [← hc, ← hn, ← ht, ← hm, ← hc', ← hb]
    omega

/-- The level-L vertex of a gate (junk if the triple is not a gate). -/
def gateOf (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) : Vtx P0 :=
  if h : GateCond P0 (tri A I B) then .high ⟨_, h⟩ ⟨0, by have := LD; omega⟩ else .x

lemma gateOf_eq {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}
    (h : ValidGate A I B) :
    gateOf A I B = .high ⟨_, valid_cond h⟩ ⟨0, by have := LD; omega⟩ :=
  dif_pos (valid_cond h)

/-- Along a gate line up to s. -/
lemma high_walk (g : Gate P0) :
    ∀ k (hk : k < P0.D - P0.L), WL (H P0) (Vtx.high g ⟨P0.D - P0.L - 1 - k, by omega⟩) Vtx.s (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact WL.adj (adj_high_s g _ (by simp only [Fin.val_mk] <;> omega))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : (H P0).Adj (Vtx.high g ⟨P0.D - P0.L - 1 - (k + 1), by omega⟩)
        (Vtx.high g ⟨P0.D - P0.L - 1 - k, by omega⟩) :=
      adj_high_succ g _ _ (by simp only [Fin.val_mk] <;> omega)
    exact (WL.adj h2).trans h1 |>.cast (by omega)

lemma lineNe {l l' : Line P0} (h : l ≠ l') (j : ℕ) (hj : j - 2 < P0.L - 2) :
    (H P0).Adj (lowV l j) (lowV l' j) := by
  rw [lowV_eq l j hj, lowV_eq l' j hj]
  exact adj_low_same h _

abbrev hfacts : HFacts where
  V := Vtx P0
  G := H P0
  x := .x
  s := .s
  vP p := .one (.p (eN p))
  vR q := .one (.q (eY q))
  vZ v := .one (.z (eZ v))
  uP p j := lowV (.up (eN p)) j
  uZ v j := lowV (.uz (eZ v)) j
  kk q p j := lowV (.k (eY q) (eN p)) j
  gv A I B := gateOf A I B
  adj_xP p := adj_x_one _
  adj_xR q := adj_x_one _
  adj_xZ v := adj_x_one _
  adj_PP p hp := adj_one_one trivial trivial (by simpa using hp)
  adj_ZP v := adj_one_one trivial trivial (by simp)
  adj_PuP p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_ZuZ v := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_Rk q p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_Pk q p := by
    have := L3
    show (H P0).Adj _ (lowV _ 2)
    rw [lowV_eq _ 2 (by omega)]
    refine adj_one_low ?_ _ rfl
    simp [Line.base]
  adj_uP p j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_uZ v j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_kk q p j h2 hj := by
    rw [hL] at hj
    show (H P0).Adj (lowV _ j) (lowV _ (j + 1))
    rw [lowV_eq _ j (by omega), lowV_eq _ (j + 1) (by omega)]
    exact adj_low_succ _ _ _ (by simp only [Fin.val_mk] <;> omega)
  adj_uP_h p j hp h2 hj := by
    rw [hL] at hj
    refine lineNe ?_ j (by omega)
    intro e
    apply hp
    have : eN p = eN Sec4.pstar := by
      rw [eN_pstar]; exact Line.up.inj e
    exact eN.injective this
  adj_uZ_h v j h2 hj := by
    rw [hL] at hj
    exact lineNe (by simp) j (by omega)
  adj_kk_h q p j h2 hj := by
    rw [hL] at hj
    exact lineNe (by simp) j (by omega)
  adj_gP A I B hv p hp := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.A, tri]
    exact Finset.mem_map_of_mem _ hp
  adj_gZ A I B hv v hv' := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.B, tri]
    exact Finset.mem_map_of_mem _ hv'
  adj_gk A I B hv q hq p hp := by
    have := L3
    show (H P0).Adj (lowV _ (LL - 1)) (gateOf A I B)
    rw [hL, lowV_eq _ (P0.L - 1) (by omega), gateOf_eq hv]
    refine adj_low_high ?_ _ (by simp only [Fin.val_mk] <;> omega) _ rfl
    simp only [Line.through, Gate.A, Gate.I, tri]
    exact ⟨Finset.mem_map_of_mem _ hq, Finset.mem_map_of_mem _ hp⟩
  gate_s A I B hv := by
    have := LD
    show WL (H P0) (gateOf A I B) Vtx.s (DD - LL)
    rw [gateOf_eq hv, hD, hL]
    have h := high_walk ⟨_, valid_cond hv⟩ (P0.D - P0.L - 1) (by omega)
    have e : P0.D - P0.L - 1 - (P0.D - P0.L - 1) = 0 := by omega
    simp only [e] at h
    exact h.cast (by omega)

end Peb3.HF
end


/- Ported from GrahamPebbling.Sec4.Sav -/
noncomputable section
/-!
# §4.1: additive savings

`Sav G x g Lv c k σ`: the helpers `c`, together with `k·2^Lv - σ` stones on the source `x`, put `k`
stones on the gate vertex `g`.  `Grp … c m v`: the `m` helpers `c` give such a supply with
`k ≤ m` and `σ - m ≥ v`.  Both are additive.
-/

namespace Sec4

open Finset

section generic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x g : V} {Lv : ℕ}

def Sav (G : SimpleGraph V) (x g : V) (Lv : ℕ) (c : V → ℕ) (k σ : ℕ) : Prop :=
  σ ≤ k * 2 ^ Lv ∧ CanGet G (c + Pi.single x (k * 2 ^ Lv - σ)) g k

theorem Sav.add {c1 c2 : V → ℕ} {k1 k2 σ1 σ2 : ℕ} (h1 : Sav G x g Lv c1 k1 σ1)
    (h2 : Sav G x g Lv c2 k2 σ2) : Sav G x g Lv (c1 + c2) (k1 + k2) (σ1 + σ2) := by
  obtain ⟨hs1, hc1⟩ := h1
  obtain ⟨hs2, hc2⟩ := h2
  refine ⟨by rw [add_mul]; omega, ?_⟩
  have e1 : (k1 + k2) * 2 ^ Lv - (σ1 + σ2) = (k1 * 2 ^ Lv - σ1) + (k2 * 2 ^ Lv - σ2) := by
    rw [add_mul]; omega
  have e : c1 + c2 + Pi.single x ((k1 + k2) * 2 ^ Lv - (σ1 + σ2)) =
      (c1 + Pi.single x (k1 * 2 ^ Lv - σ1)) + (c2 + Pi.single x (k2 * 2 ^ Lv - σ2)) := by
    rw [e1, Pi.single_add]; abel
  rw [e]; exact hc1.add hc2

theorem Sav.mono {c c' : V → ℕ} {k σ σ' : ℕ} (h : Sav G x g Lv c k σ) (hc : c ≤ c')
    (hσ : σ' ≤ σ) : Sav G x g Lv c' k σ' := by
  obtain ⟨hs, hcg⟩ := h
  refine ⟨le_trans hσ hs, hcg.mono ?_ le_rfl⟩
  intro u
  simp only [Pi.add_apply]
  have h1 : c u ≤ c' u := hc u
  have h2 : (Pi.single x (k * 2 ^ Lv - σ) : V → ℕ) u ≤ (Pi.single x (k * 2 ^ Lv - σ') : V → ℕ) u := by
    by_cases hu : u = x
    · subst hu; simp; omega
    · simp [hu]
  omega

theorem Sav.zero (c : V → ℕ) : Sav G x g Lv c 0 0 := ⟨by simp, CanGet.zero _ _⟩

def Grp (G : SimpleGraph V) (x g : V) (Lv : ℕ) (c : V → ℕ) (m : ℕ) (v : ℤ) : Prop :=
  ∃ k σ, k ≤ m ∧ Sav G x g Lv c k σ ∧ v ≤ (σ : ℤ) - m

theorem Grp.add {c1 c2 : V → ℕ} {m1 m2 : ℕ} {v1 v2 : ℤ} (h1 : Grp G x g Lv c1 m1 v1)
    (h2 : Grp G x g Lv c2 m2 v2) : Grp G x g Lv (c1 + c2) (m1 + m2) (v1 + v2) := by
  obtain ⟨k1, σ1, hk1, hs1, hv1⟩ := h1
  obtain ⟨k2, σ2, hk2, hs2, hv2⟩ := h2
  refine ⟨k1 + k2, σ1 + σ2, by omega, hs1.add hs2, ?_⟩
  push_cast; linarith

theorem Grp.unused (c : V → ℕ) (m : ℕ) : Grp G x g Lv c m (-(m : ℤ)) :=
  ⟨0, 0, Nat.zero_le _, Sav.zero c, by simp⟩

theorem Grp.zero (c : V → ℕ) : Grp G x g Lv c 0 0 := by
  simpa using (Grp.unused (G := G) (x := x) (g := g) (Lv := Lv) c 0)

theorem Grp.mono_v {c : V → ℕ} {m : ℕ} {v v' : ℤ} (h : Grp G x g Lv c m v) (hv : v' ≤ v) :
    Grp G x g Lv c m v' := by
  obtain ⟨k, σ, hk, hs, hv0⟩ := h
  exact ⟨k, σ, hk, hs, le_trans hv hv0⟩

theorem Grp.mono_c {c c' : V → ℕ} {m : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) (hc : c ≤ c') :
    Grp G x g Lv c' m v := by
  obtain ⟨k, σ, hk, hs, hv0⟩ := h
  exact ⟨k, σ, hk, hs.mono hc le_rfl, hv0⟩

theorem Grp.congr {c c' : V → ℕ} {m m' : ℕ} {v v' : ℤ} (h : Grp G x g Lv c m v) (hc : c = c')
    (hm : m = m') (hv : v' = v) : Grp G x g Lv c' m' v' := by
  subst hc hm hv; exact h

/-- `m'` extra helpers that are not used cost `m'` -/
theorem Grp.extra {c c' : V → ℕ} {m m' : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) :
    Grp G x g Lv (c + c') (m + m') (v - m') := by
  have := h.add (Grp.unused (G := G) (x := x) (g := g) (Lv := Lv) c' m')
  exact this.mono_v (by linarith)

theorem Grp.of_sav {c : V → ℕ} {k σ m : ℕ} (h : Sav G x g Lv c k σ) (hk : k ≤ m) :
    Grp G x g Lv c m ((σ : ℤ) - m) := ⟨k, σ, hk, h, le_rfl⟩

theorem Grp.sum {ι : Type*} (s : Finset ι) (c : ι → V → ℕ) (m : ι → ℕ) (v : ι → ℤ)
    (h : ∀ i ∈ s, Grp G x g Lv (c i) (m i) (v i)) :
    Grp G x g Lv (∑ i ∈ s, c i) (∑ i ∈ s, m i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Grp.zero (G := G) (x := x) (g := g) (Lv := Lv) 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Grp.nsmul {c : V → ℕ} {m : ℕ} {v : ℤ} (h : Grp G x g Lv c m v) (k : ℕ) :
    Grp G x g Lv (k • c) (k * m) (k * v) := by
  induction k with
  | zero => simpa using Grp.zero (G := G) (x := x) (g := g) (Lv := Lv) 0
  | succ k ih =>
    have := ih.add h
    refine this.congr ?_ ?_ ?_
    · rw [succ_nsmul]
    · ring
    · push_cast; ring

/-- with `2^j` stones per supply one can place a pebble `a` at distance `i` -/
theorem canGet_mid {a b : V} {i j : ℕ} (hij : i ≤ j) (hxa : WL G x a i) (hab : WL G a b (j - i)) :
    CanGet G (Pi.single a 1 + Pi.single x (2 ^ j - 2 ^ i)) b 1 := by
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
  have hpos : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
  have e : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hpow, Nat.mul_sub, mul_one]
  have h1 : CanGet G (Pi.single x (2 ^ j - 2 ^ i)) a (2 ^ (j - i) - 1) := by
    rw [e]; exact CanGet.wl hxa (CanGet.single x _)
  have h2 := (CanGet.single (G := G) a 1).add h1
  have h3 : CanGet G (Pi.single a 1 + Pi.single x (2 ^ j - 2 ^ i)) a (2 ^ (j - i) * 1) :=
    h2.le (by omega)
  exact CanGet.wl hab h3

/-- a supply that reaches a vertex `w` with `j ≤ Lv` (`x` to `w` in `j` steps, `w` to `g` in
`Lv - j` steps) using `u` source stones saves `2^j - u` -/
theorem sav_fwd {w : V} {j u : ℕ} {c : V → ℕ} (hj : j ≤ Lv) (hxw : WL G x w j)
    (hwg : WL G w g (Lv - j)) (hu : u ≤ 2 ^ j) (h : CanGet G (c + Pi.single x u) w 1) :
    Sav G x g Lv c 1 (2 ^ j - u) := by
  have hjL : 2 ^ j ≤ 2 ^ Lv := Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨by omega, ?_⟩
  have e1 : 1 * 2 ^ Lv - (2 ^ j - u) = u + (2 ^ Lv - 2 ^ j) := by omega
  have e : c + Pi.single x (1 * 2 ^ Lv - (2 ^ j - u)) =
      (c + Pi.single x u) + Pi.single x (2 ^ Lv - 2 ^ j) := by
    rw [e1, Pi.single_add, add_assoc]
  rw [e]
  refine CanGet.chain h ?_
  exact canGet_mid hj hxw hwg

theorem CanGet.horiz {A : V → ℕ} {a b : V} (h : CanGet G A a 2) (hab : a = b ∨ G.Adj a b) :
    CanGet G A b 1 := by
  rcases hab with rfl | hab
  · exact h.le (by norm_num)
  · exact CanGet.step (by simpa using h) hab

/-- the final supply: `2^(Dv-Lv)` stones on `g`, then along the gate line to `s` -/
theorem final_reach {s : V} {Dv : ℕ} (hLD : Lv ≤ Dv) (hxg : WL G x g Lv)
    (hgs : WL G g s (Dv - Lv)) {c : V → ℕ} {M : ℕ} (hM : M ≤ 2 ^ (Dv - Lv))
    (h : Grp G x g Lv c M 0) : CanGet G (c + Pi.single x (2 ^ Dv - M)) s 1 := by
  obtain ⟨k, σ, hk, hs, hv⟩ := h
  have hσ : M ≤ σ := by exact_mod_cast (by linarith : (M : ℤ) ≤ σ)
  have base : ∀ K : ℕ, Sav G x g Lv 0 K 0 := by
    intro K
    refine ⟨Nat.zero_le _, ?_⟩
    have := CanGet.wl (k := K) hxg (CanGet.single (G := G) x (2 ^ Lv * K))
    simpa [mul_comm] using this
  have hs2 := hs.add (base (2 ^ (Dv - Lv) - k))
  rw [add_zero, add_zero, Nat.add_sub_cancel' (by omega)] at hs2
  obtain ⟨hs2a, hs2b⟩ := hs2
  have hpow : 2 ^ (Dv - Lv) * 2 ^ Lv = 2 ^ Dv := by rw [← pow_add, Nat.sub_add_cancel hLD]
  rw [hpow] at hs2b
  have h3 : CanGet G (c + Pi.single x (2 ^ Dv - M)) g (2 ^ (Dv - Lv) * 1) := by
    refine hs2b.mono ?_ (by omega)
    intro u
    simp only [Pi.add_apply]
    by_cases hu : u = x
    · subst hu; simp; omega
    · simp [hu]
  exact CanGet.wl hgs h3

end generic

/-! ## Walks in `H` -/

theorem LL_ge : 4 ≤ LL := by rw [LL_def, nn_def, yy_def]; norm_num
theorem LL_le_DD : LL ≤ DD := by rw [DD_def]; omega

namespace HFacts

variable (F : HFacts)

theorem line_wl (ℓ : ℕ → F.V) (hℓ : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1))) :
    ∀ d i, 2 ≤ i → i + d + 1 ≤ LL → WL F.G (ℓ i) (ℓ (i + d)) d := by
  intro d
  induction d with
  | zero => intro i _ _; exact WL.refl _
  | succ d ih =>
    intro i hi hid
    exact (ih i hi (by omega)).trans (WL.adj (hℓ (i + d) (by omega) (by omega)))

theorem line_wl' (ℓ : ℕ → F.V) (hℓ : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1)))
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j + 1 ≤ LL) : WL F.G (ℓ i) (ℓ j) (j - i) := by
  have := F.line_wl ℓ hℓ (j - i) i hi (by omega)
  rwa [Nat.add_sub_cancel' hij] at this

/-- `w` lies on a forward `x`–`g` path at level `j` -/
def Fwd (g : F.V) (j : ℕ) (w : F.V) : Prop :=
  j ≤ LL ∧ WL F.G F.x w j ∧ WL F.G w g (LL - j)

theorem sav (F : HFacts) {g w : F.V} {j u : ℕ} {c : F.V → ℕ} (hf : F.Fwd g j w) (hu : u ≤ 2 ^ j)
    (h : CanGet F.G (c + Pi.single F.x u) w 1) : Sav F.G F.x g LL c 1 (2 ^ j - u) :=
  sav_fwd hf.1 hf.2.1 hf.2.2 hu h

theorem wl_x_uP (p : Fin nn) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G F.x (F.uP p j) j := by
  have h1 := (WL.adj (F.adj_xP p)).trans (WL.adj (F.adj_PuP p))
  have h2 := F.line_wl' (F.uP p) (F.adj_uP p) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

theorem wl_x_uZ (v : Fin zz) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G F.x (F.uZ v j) j := by
  have h1 := (WL.adj (F.adj_xZ v)).trans (WL.adj (F.adj_ZuZ v))
  have h2 := F.line_wl' (F.uZ v) (F.adj_uZ v) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

theorem wl_x_kk (q : Fin yy) (p : Fin nn) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    WL F.G F.x (F.kk q p j) j := by
  have h1 := (WL.adj (F.adj_xR q)).trans (WL.adj (F.adj_Rk q p))
  have h2 := F.line_wl' (F.kk q p) (F.adj_kk q p) (le_refl 2) hj hjL
  exact (h1.trans h2).cast (by omega)

section gate

variable {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

theorem wl_uP_g (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : WL F.G (F.uP p j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.uP p) (F.adj_uP p) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gP A I B hv p hp))).cast (by omega)

theorem wl_uZ_g (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : WL F.G (F.uZ v j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.uZ v) (F.adj_uZ v) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gZ A I B hv v hp))).cast (by omega)

theorem wl_kk_g (hv : ValidGate A I B) {q : Fin yy} {p : Fin nn} (hq : q ∈ I) (hp : p ∈ A)
    {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : WL F.G (F.kk q p j) (F.gv A I B) (LL - j) := by
  have h1 := F.line_wl' (F.kk q p) (F.adj_kk q p) hj (show j ≤ LL - 1 by omega) (by omega)
  exact (h1.trans (WL.adj (F.adj_gk A I B hv q hq p hp))).cast (by omega)

theorem fwd_uP (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.uP p j) :=
  ⟨by omega, F.wl_x_uP p hj hjL, F.wl_uP_g hv hp hj hjL⟩

theorem fwd_uZ (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) {j : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.uZ v j) :=
  ⟨by omega, F.wl_x_uZ v hj hjL, F.wl_uZ_g hv hp hj hjL⟩

theorem fwd_kk (hv : ValidGate A I B) {q : Fin yy} {p : Fin nn} (hq : q ∈ I) (hp : p ∈ A)
    {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) : F.Fwd (F.gv A I B) j (F.kk q p j) :=
  ⟨by omega, F.wl_x_kk q p hj hjL, F.wl_kk_g hv hq hp hj hjL⟩

theorem fwd_star (hv : ValidGate A I B) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    F.Fwd (F.gv A I B) j (F.uP pstar j) := F.fwd_uP hv hv.1 hj hjL

theorem fwd_vP (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) :
    F.Fwd (F.gv A I B) 1 (F.vP p) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xP p), ?_⟩
  exact ((WL.adj (F.adj_PuP p)).trans (F.wl_uP_g hv hp (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vZ (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) :
    F.Fwd (F.gv A I B) 1 (F.vZ v) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xZ v), ?_⟩
  exact ((WL.adj (F.adj_ZuZ v)).trans (F.wl_uZ_g hv hp (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vR (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.Fwd (F.gv A I B) 1 (F.vR q) := by
  have hL := LL_ge
  refine ⟨by omega, WL.adj (F.adj_xR q), ?_⟩
  exact ((WL.adj (F.adj_Rk q pstar)).trans
    (F.wl_kk_g hv hq hv.1 (le_refl 2) (by omega))).cast (by omega)

theorem fwd_vPstar (hv : ValidGate A I B) : F.Fwd (F.gv A I B) 1 (F.vP pstar) := F.fwd_vP hv hv.1

theorem wl_x_g (hv : ValidGate A I B) : WL F.G F.x (F.gv A I B) LL := by
  have h := (F.fwd_vPstar hv)
  exact (h.2.1.trans h.2.2).cast (by have := LL_ge; omega)

end gate

end HFacts

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Groups -/
noncomputable section
/-!
# §4.1: the individual groups of helpers and their savings
-/

namespace Sec4

open Finset

section ms

variable {V : Type*} [DecidableEq V]

/-- stones on a line at the levels listed in `S` -/
def msCfg (ℓ : ℕ → V) (S : Multiset ℕ) : V → ℕ := (S.map fun j => (Pi.single (ℓ j) 1 : V → ℕ)).sum

/-- stones on a line, `f j` of them on level `j` -/
def lineCfg (ℓ : ℕ → V) (f : ℕ → ℕ) : V → ℕ := ∑ j ∈ range LL, Pi.single (ℓ j) (f j)

def lineMs (f : ℕ → ℕ) : Multiset ℕ := (range LL).val.bind fun j => Multiset.replicate (f j) j

theorem lineCfg_eq (ℓ : ℕ → V) (f : ℕ → ℕ) : lineCfg ℓ f = msCfg ℓ (lineMs f) := by
  unfold lineCfg msCfg lineMs
  rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro j _
  rw [Multiset.map_replicate, Multiset.sum_replicate]
  funext u
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hu : u = ℓ j
  · subst hu; simp
  · simp [hu]

theorem lineMs_card (f : ℕ → ℕ) : (lineMs f).card = ∑ j ∈ range LL, f j := by
  unfold lineMs
  rw [Multiset.card_bind, Finset.sum_eq_multiset_sum]
  simp

theorem mem_lineMs {f : ℕ → ℕ} {j : ℕ} (h : j ∈ lineMs f) : f j ≠ 0 := by
  unfold lineMs at h
  rw [Multiset.mem_bind] at h
  obtain ⟨i, _, hi⟩ := h
  rw [Multiset.mem_replicate] at hi
  obtain ⟨h1, rfl⟩ := hi
  exact h1

end ms

namespace HFacts

variable (F : HFacts) {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

/-- shorthand for savings towards the gate `(A, I, B)` -/
abbrev GrpG (F : HFacts) (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz))
    (c : F.V → ℕ) (m : ℕ) (v : ℤ) : Prop :=
  Grp F.G F.x (F.gv A I B) LL c m v

theorem four_le_pow {a : ℕ} (ha : 2 ≤ a) : (4 : ℕ) ≤ 2 ^ a :=
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha

/-- a "line": the facts used about the vertical lines `u_p, u_v, k_{qp}` -/
structure IsLine (ℓ : ℕ → F.V) : Prop where
  hx : ∀ j, 2 ≤ j → j + 1 ≤ LL → WL F.G F.x (ℓ j) j
  hl : ∀ j, 2 ≤ j → j + 2 ≤ LL → F.G.Adj (ℓ j) (ℓ (j + 1))
  hh : ∀ j, 2 ≤ j → j + 1 ≤ LL → ℓ j = F.uP pstar j ∨ F.G.Adj (ℓ j) (F.uP pstar j)

theorem isLine_uP (p : Fin nn) : F.IsLine (F.uP p) where
  hx j hj hjL := F.wl_x_uP p hj hjL
  hl := F.adj_uP p
  hh j hj hjL := by
    by_cases hp : p = pstar
    · exact Or.inl (by rw [hp])
    · exact Or.inr (F.adj_uP_h p j hp hj hjL)

theorem isLine_uZ (v : Fin zz) : F.IsLine (F.uZ v) where
  hx j hj hjL := F.wl_x_uZ v hj hjL
  hl := F.adj_uZ v
  hh j hj hjL := Or.inr (F.adj_uZ_h v j hj hjL)

theorem isLine_kk (q : Fin yy) (p : Fin nn) : F.IsLine (F.kk q p) where
  hx j hj hjL := F.wl_x_kk q p hj hjL
  hl := F.adj_kk q p
  hh j hj hjL := Or.inr (F.adj_kk_h q p j hj hjL)

/-- two helpers on one line: bring the lower one up and send one across to `u_{p*}` -/
theorem pair_line (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) {a b : ℕ}
    (ha : 2 ≤ a ∧ a + 1 ≤ LL) (hb : 2 ≤ b ∧ b + 1 ≤ LL) :
    F.GrpG A I B (Pi.single (ℓ a) 1 + Pi.single (ℓ b) 1) 2 0 := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (by omega)
    rwa [add_comm] at this
  have hm := canGet_mid hab (hℓ.hx a ha.1 ha.2) (F.line_wl' ℓ hℓ.hl ha.1 hab hb.2)
  have h2 := hm.add (CanGet.single (G := F.G) (ℓ b) 1)
  have h3 := h2.horiz (hℓ.hh b hb.1 hb.2)
  have hpa : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h4 := four_le_pow ha.1
  have hs := F.sav (c := Pi.single (ℓ a) 1 + Pi.single (ℓ b) 1) (F.fwd_star hv hb.1 hb.2)
    (u := 2 ^ b - 2 ^ a) (by omega) (by
      have e : (Pi.single (ℓ a) 1 : F.V → ℕ) + Pi.single (ℓ b) 1 + Pi.single F.x (2 ^ b - 2 ^ a) =
          (Pi.single (ℓ a) 1 : F.V → ℕ) + Pi.single F.x (2 ^ b - 2 ^ a) + Pi.single (ℓ b) 1 := by
        abel
      rw [e]; exact h3)
  refine (Grp.of_sav hs (by norm_num)).mono_v ?_
  have e2 : 2 ^ b - (2 ^ b - 2 ^ a) = 2 ^ a := by omega
  rw [e2]
  have : (4 : ℤ) ≤ 2 ^ a := by exact_mod_cast h4
  push_cast; linarith

theorem pairs_ms (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) :
    ∀ S : Multiset ℕ, (∀ j ∈ S, 2 ≤ j ∧ j + 1 ≤ LL) →
      ∃ S' S0 : Multiset ℕ, S = S' + S0 ∧ S0.card = S.card % 2 ∧
        F.GrpG A I B (msCfg ℓ S') S'.card 0 := by
  suffices H : ∀ N (S : Multiset ℕ), S.card = N → (∀ j ∈ S, 2 ≤ j ∧ j + 1 ≤ LL) →
      ∃ S' S0 : Multiset ℕ, S = S' + S0 ∧ S0.card = S.card % 2 ∧
        F.GrpG A I B (msCfg ℓ S') S'.card 0 by
    intro S hS; exact H _ S rfl hS
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hN hS
    by_cases h2 : N < 2
    · refine ⟨0, S, by simp, by omega, ?_⟩
      simpa [msCfg] using Grp.zero (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL) 0
    · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < S.card by omega)
      obtain ⟨S1, rfl⟩ := Multiset.exists_cons_of_mem ha
      have h1 : 0 < S1.card := by simp only [Multiset.card_cons] at hN; omega
      obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp h1
      obtain ⟨S2, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp only [Multiset.card_cons] at hN
      obtain ⟨S', S0, hS2, hc, hg⟩ :=
        ih S2.card (by omega) S2 rfl (fun j hj => hS j (by simp [hj]))
      refine ⟨a ::ₘ b ::ₘ S', S0, by simp [hS2], by simp only [Multiset.card_cons]; omega, ?_⟩
      have hp := F.pair_line hv hℓ (hS a (by simp)) (hS b (by simp))
      refine (hp.add hg).congr ?_ ?_ ?_
      · simp [msCfg, add_assoc]
      · simp only [Multiset.card_cons]; ring
      · simp

/-- the helpers on one line pair up; at most one (a *mark*) is left, on level `j0` -/
theorem line_pairs (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) (f : ℕ → ℕ)
    (hf : ∀ j, f j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL) :
    ∃ (c' : F.V → ℕ) (j0 : ℕ), lineCfg ℓ f = c' + Pi.single (ℓ j0) ((∑ j ∈ range LL, f j) % 2) ∧
      2 ≤ j0 ∧ j0 + 1 ≤ LL ∧
      F.GrpG A I B c' (∑ j ∈ range LL, f j - (∑ j ∈ range LL, f j) % 2) 0 := by
  have hL := LL_ge
  obtain ⟨S', S0, hS, hc, hg⟩ := F.pairs_ms hv hℓ (lineMs f) (fun j hj => hf j (mem_lineMs hj))
  rw [lineMs_card] at hc
  have hcard : (lineMs f).card = S'.card + S0.card := by rw [hS]; simp
  rw [lineMs_card] at hcard
  have hle : S0.card ≤ 1 := by rw [hc]; omega
  rcases Nat.lt_or_ge S0.card 1 with h0 | h1
  · have hS0 : S0 = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨msCfg ℓ S', 2, ?_, le_rfl, by omega, ?_⟩
    · rw [lineCfg_eq, hS, ← hc, hS0]; simp [msCfg]
    · exact hg.congr rfl (by omega) rfl
  · obtain ⟨j0, hj0⟩ := Multiset.card_eq_one.mp (show S0.card = 1 by omega)
    have hmem : j0 ∈ lineMs f := by rw [hS, hj0]; simp
    obtain ⟨hj1, hj2⟩ := hf j0 (mem_lineMs hmem)
    refine ⟨msCfg ℓ S', j0, ?_, hj1, hj2, ?_⟩
    · rw [lineCfg_eq, hS, ← hc, hj0]; simp [msCfg]
    · exact hg.congr rfl (by omega) rfl

/-! ### groups on level 1 -/

theorem grp_P2 (hv : ValidGate A I B) (p : Fin nn) :
    F.GrpG A I B (Pi.single (F.vP p) 2) 2 0 := by
  have h : CanGet F.G (Pi.single (F.vP p) 2 + Pi.single F.x 0) (F.vP pstar) 1 := by
    rw [Pi.single_zero, add_zero]
    refine (CanGet.single (G := F.G) (F.vP p) 2).horiz ?_
    by_cases hp : p = pstar
    · exact Or.inl (by rw [hp])
    · exact Or.inr (F.adj_PP p hp)
  have hs := F.sav (F.fwd_vPstar hv) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

theorem grp_Z2 (hv : ValidGate A I B) (v : Fin zz) :
    F.GrpG A I B (Pi.single (F.vZ v) 2) 2 0 := by
  have h : CanGet F.G (Pi.single (F.vZ v) 2 + Pi.single F.x 0) (F.vP pstar) 1 := by
    rw [Pi.single_zero, add_zero]
    exact (CanGet.single (G := F.G) (F.vZ v) 2).horiz (Or.inr (F.adj_ZP v))
  have hs := F.sav (F.fwd_vPstar hv) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

theorem grp_R4 (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vR q) 4) 4 0 := by
  have hL := LL_ge
  have h : CanGet F.G (Pi.single (F.vR q) 4 + Pi.single F.x 0) (F.uP pstar 2) 1 := by
    rw [Pi.single_zero, add_zero]
    have h1 : CanGet F.G (Pi.single (F.vR q) 4) (F.kk q pstar 2) 2 :=
      CanGet.step (k := 2) (CanGet.single (G := F.G) (F.vR q) 4) (F.adj_Rk q pstar)
    exact h1.horiz (Or.inr (F.adj_kk_h q pstar 2 le_rfl (by omega)))
  have hs := F.sav (F.fwd_star hv le_rfl (by omega)) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-! ### selected single helpers -/

theorem grp_vP1 (hv : ValidGate A I B) {p : Fin nn} (hp : p ∈ A) :
    F.GrpG A I B (Pi.single (F.vP p) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vP p) 1 + Pi.single F.x 0) (F.vP p) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vP hv hp) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

theorem grp_vZ1 (hv : ValidGate A I B) {v : Fin zz} (hp : v ∈ B) :
    F.GrpG A I B (Pi.single (F.vZ v) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vZ v) 1 + Pi.single F.x 0) (F.vZ v) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vZ hv hp) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

theorem grp_vR1 (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.GrpG A I B (Pi.single (F.vR q) 1) 1 1 := by
  have h : CanGet F.G (Pi.single (F.vR q) 1 + Pi.single F.x 0) (F.vR q) 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav (F.fwd_vR hv hq) (by norm_num) h
  exact (Grp.of_sav hs le_rfl).mono_v (by norm_num)

/-- a single helper on a forward vertex at level `j ≥ 2` saves `2^j ≥ 4` -/
theorem grp_mark {g w : F.V} {j : ℕ} (hf : F.Fwd g j w) (hj : 2 ≤ j) :
    Grp F.G F.x g LL (Pi.single w 1) 1 3 := by
  have h : CanGet F.G (Pi.single w 1 + Pi.single F.x 0) w 1 := by
    rw [Pi.single_zero, add_zero]; exact CanGet.single _ _
  have hs := F.sav hf (by norm_num) h
  refine (Grp.of_sav hs le_rfl).mono_v ?_
  have h4 := four_le_pow hj
  have : (4 : ℤ) ≤ 2 ^ j := by exact_mod_cast h4
  simp only [Nat.sub_zero]; push_cast; linarith

/-- a double row in `I`: two stones on `q` go to `k_{q p*}` -/
theorem grp_R2sel (hv : ValidGate A I B) {q : Fin yy} (hq : q ∈ I) :
    F.GrpG A I B (Pi.single (F.vR q) 2) 2 2 := by
  have hL := LL_ge
  have h : CanGet F.G (Pi.single (F.vR q) 2 + Pi.single F.x 0) (F.kk q pstar 2) 1 := by
    rw [Pi.single_zero, add_zero]
    exact CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q pstar)
  have hs := F.sav (F.fwd_kk hv hq hv.1 le_rfl (by omega)) (by norm_num) h
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- an ordinary position `p` given to a double row `q` -/
theorem grp_don (hv : ValidGate A I B) (p : Fin nn) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2) 3 (-1) := by
  have hL := LL_ge
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vP p) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xP p)
  have h2 : CanGet F.G (Pi.single F.x 2 + Pi.single (F.vP p) 1) (F.kk q p 2) 1 :=
    CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vP p) 1)) (F.adj_Pk q p)
  have h3 : CanGet F.G (Pi.single (F.vR q) 2) (F.kk q p 2) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q p)
  have h4 := (h2.add h3).horiz (Or.inr (F.adj_kk_h q p 2 le_rfl (by omega)))
  have hs := F.sav (c := Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2)
    (F.fwd_star hv le_rfl (by omega)) (u := 2) (by norm_num) (by
      have e : (Pi.single (F.vP p) 1 : F.V → ℕ) + Pi.single (F.vR q) 2 + Pi.single F.x 2 =
          (Pi.single F.x 2 : F.V → ℕ) + Pi.single (F.vP p) 1 + Pi.single (F.vR q) 2 := by abel
      rw [e]; exact h4)
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- merging a pebble brought to level 2 of a line with the mark on level `j` of that line -/
theorem sav_merge (hv : ValidGate A I B) {ℓ : ℕ → F.V} (hℓ : F.IsLine ℓ) {j u : ℕ}
    (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) (hu : u ≤ 4) {c : F.V → ℕ}
    (h : CanGet F.G (c + Pi.single F.x u) (ℓ 2) 1) :
    Sav F.G F.x (F.gv A I B) LL (c + Pi.single (ℓ j) 1) 1 (4 - u) := by
  have hL := LL_ge
  have h4 := four_le_pow hj
  have hm := canGet_mid hj (hℓ.hx 2 le_rfl (by omega)) (F.line_wl' ℓ hℓ.hl le_rfl hj hjL)
  have h1 := CanGet.chain h hm
  have h2 := (h1.add (CanGet.single (G := F.G) (ℓ j) 1)).horiz (hℓ.hh j hj hjL)
  have hs := F.sav (c := c + Pi.single (ℓ j) 1) (F.fwd_star hv hj hjL) (u := u + (2 ^ j - 2 ^ 2))
    (by norm_num at h4 ⊢; omega) (by
      have e : c + (Pi.single (ℓ j) 1 : F.V → ℕ) + (Pi.single F.x (u + (2 ^ j - 2 ^ 2)) : F.V → ℕ) =
          c + (Pi.single F.x u : F.V → ℕ) + (Pi.single F.x (2 ^ j - 2 ^ 2) : F.V → ℕ) +
            (Pi.single (ℓ j) 1 : F.V → ℕ) := by
        rw [Pi.single_add]; abel
      rw [e]; exact h2)
  have e2 : 2 ^ j - (u + (2 ^ j - 2 ^ 2)) = 4 - u := by norm_num at h4 ⊢; omega
  rwa [e2] at hs

/-- a `Z` position with both a stone and a mark on `u_v` -/
theorem grp_Zboth (hv : ValidGate A I B) (v : Fin zz) {j : ℕ} (hj : 2 ≤ j) (hjL : j + 1 ≤ LL) :
    F.GrpG A I B (Pi.single (F.vZ v) 1 + Pi.single (F.uZ v j) 1) 2 0 := by
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vZ v) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xZ v)
  have h2 : CanGet F.G (Pi.single (F.vZ v) 1 + Pi.single F.x 2) (F.uZ v 2) 1 := by
    rw [add_comm]
    exact CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vZ v) 1)) (F.adj_ZuZ v)
  have hs := F.sav_merge hv (F.isLine_uZ v) hj hjL (by norm_num) h2
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- a row with `s ≥ 1` stones and a mark on `k_{q p0}` -/
theorem grp_Rmark (hv : ValidGate A I B) (q : Fin yy) (p0 : Fin nn) {j s : ℕ} (hj : 2 ≤ j)
    (hjL : j + 1 ≤ LL) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    F.GrpG A I B (Pi.single (F.vR q) s + Pi.single (F.kk q p0 j) 1) (s + 1) 0 := by
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    have h1 : CanGet F.G (Pi.single F.x 2) (F.vR q) 1 :=
      CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xR q)
    have h2 : CanGet F.G (Pi.single (F.vR q) 1 + Pi.single F.x 2) (F.kk q p0 2) 1 := by
      rw [add_comm]
      exact CanGet.step (k := 1) (h1.add (CanGet.single (G := F.G) (F.vR q) 1)) (F.adj_Rk q p0)
    have hs := F.sav_merge hv (F.isLine_kk q p0) hj hjL (by norm_num) h2
    exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)
  · have h1 : CanGet F.G (Pi.single (F.vR q) 2 + Pi.single F.x 0) (F.kk q p0 2) 1 := by
      rw [Pi.single_zero, add_zero]
      exact CanGet.step (k := 1) (CanGet.single (G := F.G) (F.vR q) 2) (F.adj_Rk q p0)
    have hs := F.sav_merge hv (F.isLine_kk q p0) hj hjL (by norm_num) h1
    have hs' := hs.mono (c' := Pi.single (F.vR q) s + Pi.single (F.kk q p0 j) 1) (by
      intro u
      simp only [Pi.add_apply]
      have : (Pi.single (F.vR q) 2 : F.V → ℕ) u ≤ (Pi.single (F.vR q) s : F.V → ℕ) u := by
        by_cases hu : u = F.vR q
        · subst hu; simp; omega
        · simp [hu]
      omega) le_rfl
    refine (Grp.of_sav hs' (by omega)).mono_v ?_
    push_cast; omega

/-- a row with three stones and no mark -/
theorem grp_R3 (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (Pi.single (F.vR q) 3) 3 (-1) := by
  have hL := LL_ge
  have h1 : CanGet F.G (Pi.single F.x 2) (F.vR q) 1 :=
    CanGet.step (k := 1) (CanGet.single (G := F.G) F.x 2) (F.adj_xR q)
  have h2 : CanGet F.G (Pi.single (F.vR q) 3 + Pi.single F.x 2) (F.kk q pstar 2) 2 := by
    rw [add_comm]
    exact CanGet.step (k := 2) (h1.add (CanGet.single (G := F.G) (F.vR q) 3)) (F.adj_Rk q pstar)
  have h3 := h2.horiz (Or.inr (F.adj_kk_h q pstar 2 le_rfl (by omega)))
  have hs := F.sav (F.fwd_star hv le_rfl (by omega)) (by norm_num) h3
  exact (Grp.of_sav hs (by norm_num)).mono_v (by norm_num)

/-- at most one helper on `w`, saving as a selected single -/
theorem grp_le1 {g w : F.V} {s : ℕ} {v : ℤ} (hs : s ≤ 1) (h : Grp F.G F.x g LL (Pi.single w 1) 1 v) :
    Grp F.G F.x g LL (Pi.single w s) s (s * v) := by
  rcases Nat.lt_or_ge s 1 with h0 | h1
  · obtain rfl : s = 0 := by omega
    simpa using Grp.zero (G := F.G) (x := F.x) (g := g) (Lv := LL) 0
  · obtain rfl : s = 1 := by omega
    simpa using h

end HFacts

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Items -/
noncomputable section
/-!
# §4.1–4.3: the helpers position by position

Every helper belongs to one *item*: a position `p ∈ P` (its level-1 stones and the line `u_p`),
a position `v ∈ Z` (likewise), or a row `q ∈ R` (its level-1 stones and all lines `k_{qp}`).
After the gate-independent pairings of §4.1 an item keeps at most one level-1 stone (three for a
row) and at most one mark per line.
-/

namespace Sec4

open Finset

theorem single_nsmul {V : Type*} [DecidableEq V] (w : V) (k a : ℕ) :
    k • (Pi.single w a : V → ℕ) = Pi.single w (k * a) := by
  funext u
  by_cases hu : u = w
  · subst hu; simp
  · simp [hu]

section counts

variable (h : Helpers)

def TP (p : Fin nn) : ℕ := ∑ j ∈ range LL, h.huP p j
def TZ (v : Fin zz) : ℕ := ∑ j ∈ range LL, h.huZ v j
def Tk (q : Fin yy) (p : Fin nn) : ℕ := ∑ j ∈ range LL, h.hk q p j

def mP (p : Fin nn) : ℕ := h.hP p + TP h p
def mZ (v : Fin zz) : ℕ := h.hZ v + TZ h v
def mR (q : Fin yy) : ℕ := h.hR q + ∑ p, Tk h q p

/-- positions of the marks in row `q` (lines `k_{qp}` with an odd number of helpers) -/
def Mq (q : Fin yy) : Finset (Fin nn) := univ.filter fun p => Tk h q p % 2 = 1

/-- §4.3: the row has a mark and a stone on `q`; they are used together -/
def Elim (q : Fin yy) : Prop := (Mq h q).Nonempty ∧ 1 ≤ h.hR q % 4

instance (q : Fin yy) : Decidable (Elim h q) := by unfold Elim; infer_instance

/-- the marks of row `q` after §4.3 removed one of them together with the stones on `q` -/
def Mq' (q : Fin yy) : Finset (Fin nn) :=
  if hc : Elim h q then (Mq h q).erase ((Mq h q).min' hc.1) else Mq h q

theorem total_split : h.total = ∑ p, mP h p + ∑ v, mZ h v + ∑ q, mR h q := by
  unfold Helpers.total mP mZ mR TP TZ Tk
  simp only [sum_add_distrib]
  ring

end counts

namespace HFacts

variable (F : HFacts) (h : Helpers)

def itemP (p : Fin nn) : F.V → ℕ := Pi.single (F.vP p) (h.hP p) + lineCfg (F.uP p) (h.huP p)
def itemZ (v : Fin zz) : F.V → ℕ := Pi.single (F.vZ v) (h.hZ v) + lineCfg (F.uZ v) (h.huZ v)
def itemR (q : Fin yy) : F.V → ℕ :=
  Pi.single (F.vR q) (h.hR q) + ∑ p, lineCfg (F.kk q p) (h.hk q p)

theorem cfg_split : F.cfg h = ∑ p, F.itemP h p + ∑ v, F.itemZ h v + ∑ q, F.itemR h q := by
  unfold HFacts.cfg itemP itemZ itemR lineCfg
  simp only [sum_add_distrib]
  abel

variable {F} {A : Finset (Fin nn)} {I : Finset (Fin yy)} {B : Finset (Fin zz)}

theorem stage1P (hv : ValidGate A I B) (p : Fin nn) :
    ∃ (c1 : F.V → ℕ) (m1 j0 : ℕ), F.itemP h p =
      c1 + Pi.single (F.vP p) (h.hP p % 2) + Pi.single (F.uP p j0) (TP h p % 2) ∧
      m1 + h.hP p % 2 + TP h p % 2 = mP h p ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧ F.GrpG A I B c1 m1 0 := by
  obtain ⟨c', j0, hl, hj1, hj2, hg⟩ := F.line_pairs hv (F.isLine_uP p) (h.huP p) (h.supp_uP p)
  have g2 := (F.grp_P2 hv p).nsmul (h.hP p / 2)
  refine ⟨(h.hP p / 2) • Pi.single (F.vP p) 2 + c', h.hP p / 2 * 2 +
    (TP h p - TP h p % 2), j0, ?_, ?_, hj1, hj2, ?_⟩
  · unfold itemP
    rw [hl, single_nsmul]
    have e : (Pi.single (F.vP p) (h.hP p) : F.V → ℕ) =
        Pi.single (F.vP p) (h.hP p / 2 * 2) + Pi.single (F.vP p) (h.hP p % 2) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold TP; abel
  · unfold mP; have := Nat.mod_le (TP h p) 2; have := Nat.div_add_mod (h.hP p) 2; omega
  · exact (g2.add hg).congr rfl rfl (by simp)

theorem stage1Z (hv : ValidGate A I B) (v : Fin zz) :
    ∃ (c1 : F.V → ℕ) (m1 j0 : ℕ), F.itemZ h v =
      c1 + Pi.single (F.vZ v) (h.hZ v % 2) + Pi.single (F.uZ v j0) (TZ h v % 2) ∧
      m1 + h.hZ v % 2 + TZ h v % 2 = mZ h v ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧ F.GrpG A I B c1 m1 0 := by
  obtain ⟨c', j0, hl, hj1, hj2, hg⟩ := F.line_pairs hv (F.isLine_uZ v) (h.huZ v) (h.supp_uZ v)
  have g2 := (F.grp_Z2 hv v).nsmul (h.hZ v / 2)
  refine ⟨(h.hZ v / 2) • Pi.single (F.vZ v) 2 + c', h.hZ v / 2 * 2 +
    (TZ h v - TZ h v % 2), j0, ?_, ?_, hj1, hj2, ?_⟩
  · unfold itemZ
    rw [hl, single_nsmul]
    have e : (Pi.single (F.vZ v) (h.hZ v) : F.V → ℕ) =
        Pi.single (F.vZ v) (h.hZ v / 2 * 2) + Pi.single (F.vZ v) (h.hZ v % 2) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold TZ; abel
  · unfold mZ; have := Nat.mod_le (TZ h v) 2; have := Nat.div_add_mod (h.hZ v) 2; omega
  · exact (g2.add hg).congr rfl rfl (by simp)

theorem stage1R (hv : ValidGate A I B) (q : Fin yy) :
    ∃ (c1 : F.V → ℕ) (m1 : ℕ) (jk : Fin nn → ℕ), F.itemR h q =
      c1 + Pi.single (F.vR q) (h.hR q % 4) + ∑ p, Pi.single (F.kk q p (jk p)) (Tk h q p % 2) ∧
      m1 + h.hR q % 4 + ∑ p, Tk h q p % 2 = mR h q ∧ (∀ p, 2 ≤ jk p ∧ jk p + 1 ≤ LL) ∧
      F.GrpG A I B c1 m1 0 := by
  have hl : ∀ p, ∃ (c' : F.V → ℕ) (j0 : ℕ), lineCfg (F.kk q p) (h.hk q p) =
      c' + Pi.single (F.kk q p j0) ((∑ j ∈ range LL, h.hk q p j) % 2) ∧ 2 ≤ j0 ∧ j0 + 1 ≤ LL ∧
      F.GrpG A I B c' (∑ j ∈ range LL, h.hk q p j - (∑ j ∈ range LL, h.hk q p j) % 2) 0 :=
    fun p => F.line_pairs hv (F.isLine_kk q p) (h.hk q p) (h.supp_kk q p)
  choose c' j0 hcfg hj1 hj2 hg using hl
  have g4 := (F.grp_R4 hv q).nsmul (h.hR q / 4)
  have gs := Grp.sum univ c' (fun p => Tk h q p - Tk h q p % 2) (fun _ => (0 : ℤ))
    (fun p _ => hg p)
  refine ⟨(h.hR q / 4) • Pi.single (F.vR q) 4 + ∑ p, c' p,
    h.hR q / 4 * 4 + ∑ p, (Tk h q p - Tk h q p % 2), j0, ?_, ?_,
    fun p => ⟨hj1 p, hj2 p⟩, ?_⟩
  · unfold itemR
    rw [single_nsmul]
    simp only [hcfg, sum_add_distrib]
    have e : (Pi.single (F.vR q) (h.hR q) : F.V → ℕ) =
        Pi.single (F.vR q) (h.hR q / 4 * 4) + Pi.single (F.vR q) (h.hR q % 4) := by
      rw [← Pi.single_add]; congr 1; omega
    rw [e]; unfold Tk; abel
  · unfold mR
    have e2 : ∑ p, (Tk h q p - Tk h q p % 2) + ∑ p, Tk h q p % 2 = ∑ p, Tk h q p := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ => Nat.sub_add_cancel (Nat.mod_le _ _)
    have := Nat.div_add_mod (h.hR q) 4
    omega
  · exact (g4.add gs).congr rfl rfl (by simp)

/-- the marks of a row, as a sum over the mark positions -/
theorem marks_sum (q : Fin yy) (jk : Fin nn → ℕ) :
    (∑ p, Pi.single (F.kk q p (jk p)) (Tk h q p % 2) : F.V → ℕ) =
      ∑ p ∈ Mq h q, Pi.single (F.kk q p (jk p)) 1 := by
  unfold Mq
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [hp]
  · have : Tk h q p % 2 = 0 := by omega
    rw [this, Pi.single_zero]

theorem marks_card (q : Fin yy) : ∑ p, Tk h q p % 2 = (Mq h q).card := by
  unfold Mq
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · exact hp
  · omega

/-! ### the items for a given gate -/

theorem le1_of_mod2 (a : ℕ) : a % 2 ≤ 1 := by omega

/-- a `P` item: a selected position saves its stone (net `1`) and its mark (net `≥ 3`) -/
theorem itemP_grp (hv : ValidGate A I B) (p : Fin nn) :
    F.GrpG A I B (F.itemP h p) (mP h p)
      (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
  obtain ⟨c1, m1, j0, hcfg, hm, hj1, hj2, g1⟩ := stage1P h hv p
  rw [hcfg, ← hm]
  split_ifs with hp
  · have gs := F.grp_le1 (le1_of_mod2 (h.hP p)) (F.grp_vP1 hv hp)
    have gt := F.grp_le1 (le1_of_mod2 (TP h p)) (F.grp_mark (F.fwd_uP hv hp hj1 hj2) hj1)
    exact ((g1.add gs).add gt).congr rfl rfl (by ring)
  · have gu := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vP p) (h.hP p % 2) + Pi.single (F.uP p j0) (TP h p % 2))
      (h.hP p % 2 + TP h p % 2)
    exact (g1.add gu).congr (by abel) (by ring) (by push_cast; ring)

/-- a `Z` item -/
theorem itemZ_grp (hv : ValidGate A I B) (v : Fin zz) :
    F.GrpG A I B (F.itemZ h v) (mZ h v)
      (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
  obtain ⟨c1, m1, j0, hcfg, hm, hj1, hj2, g1⟩ := stage1Z h hv v
  rw [hcfg, ← hm]
  split_ifs with hb hvB
  · rw [hb.1, hb.2]
    have g2 := F.grp_Zboth hv v hj1 hj2
    exact (g1.add g2).congr (by abel) (by ring) (by simp)
  · have gs := F.grp_le1 (le1_of_mod2 (h.hZ v)) (F.grp_vZ1 hv hvB)
    have gt := F.grp_le1 (le1_of_mod2 (TZ h v)) (F.grp_mark (F.fwd_uZ hv hvB hj1 hj2) hj1)
    exact ((g1.add gs).add gt).congr rfl rfl (by ring)
  · have gu := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vZ v) (h.hZ v % 2) + Pi.single (F.uZ v j0) (TZ h v % 2))
      (h.hZ v % 2 + TZ h v % 2)
    exact (g1.add gu).congr (by abel) (by ring) (by push_cast; ring)

/-- the value of a mark of row `q` on line `k_{qp}` -/
def markV (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (p : Fin nn) : ℤ :=
  if q ∈ I ∧ p ∈ A then 3 else -1

theorem marks_grp (hv : ValidGate A I B) (q : Fin yy) (jk : Fin nn → ℕ)
    (hjk : ∀ p, 2 ≤ jk p ∧ jk p + 1 ≤ LL) (S : Finset (Fin nn)) :
    F.GrpG A I B (∑ p ∈ S, Pi.single (F.kk q p (jk p)) 1) S.card (∑ p ∈ S, markV A I q p) := by
  rw [card_eq_sum_ones]
  refine Grp.sum S _ _ _ fun p _ => ?_
  unfold markV
  split_ifs with hp
  · exact F.grp_mark (F.fwd_kk hv hp.1 hp.2 (hjk p).1 (hjk p).2) (hjk p).1
  · exact Grp.unused _ 1

/-- the stones left on `q` when no mark is used with them (§4.3) -/
def stoneV (I : Finset (Fin yy)) (q : Fin yy) (s : ℕ) : ℤ :=
  if s = 2 then (if q ∈ I then 2 else -2) else if s = 3 then -1 else
    if s = 1 then (if q ∈ I then 1 else -1) else 0

theorem stones_grp (hv : ValidGate A I B) (q : Fin yy) {s : ℕ} (hs : s ≤ 3) :
    F.GrpG A I B (Pi.single (F.vR q) s) s (stoneV I q s) := by
  unfold stoneV
  split_ifs with h2 hq h3 h1 hq1
  · subst h2; exact F.grp_R2sel hv hq
  · subst h2; exact Grp.unused _ 2
  · subst h3; exact F.grp_R3 hv q
  · subst h1; exact F.grp_vR1 hv hq1
  · subst h1; exact Grp.unused _ 1
  · obtain rfl : s = 0 := by omega
    simpa using Grp.zero (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL) 0

/-- the value of a row in §4.3 -/
def rowV (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) : ℤ :=
  (if Elim h q then 0 else stoneV I q (h.hR q % 4)) + ∑ p ∈ Mq' h q, markV A I q p

theorem itemR43_grp (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (F.itemR h q) (mR h q) (rowV h A I q) := by
  obtain ⟨c1, m1, jk, hcfg, hm, hjk, g1⟩ := stage1R h hv q
  rw [hcfg, ← hm, marks_sum, marks_card]
  have hs3 : h.hR q % 4 ≤ 3 := by omega
  unfold rowV Mq'
  by_cases hc : Elim h q
  · rw [dif_pos hc, if_pos hc]
    set p0 := (Mq h q).min' hc.1
    have hp0 : p0 ∈ Mq h q := min'_mem _ _
    have ge := F.grp_Rmark hv q p0 (hjk p0).1 (hjk p0).2 hc.2 hs3
    have gm := F.marks_grp hv q jk hjk ((Mq h q).erase p0)
    have esum : (∑ p ∈ Mq h q, Pi.single (F.kk q p (jk p)) 1 : F.V → ℕ) =
        Pi.single (F.kk q p0 (jk p0)) 1 + ∑ p ∈ (Mq h q).erase p0, Pi.single (F.kk q p (jk p)) 1 :=
      (add_sum_erase _ _ hp0).symm
    have ecard : (Mq h q).card = 1 + ((Mq h q).erase p0).card := by
      rw [card_erase_of_mem hp0]; have := card_pos.mpr hc.1; omega
    rw [esum, ecard]
    exact ((g1.add ge).add gm).congr (by abel) (by ring) (by ring)
  · rw [dif_neg hc, if_neg hc]
    have gs := F.stones_grp hv q hs3
    have gm := F.marks_grp hv q jk hjk (Mq h q)
    exact ((g1.add gs).add gm).congr (by abel) (by ring) (by ring)

/-- the value of a row in §4.2 (no use of marks together with stones) -/
def rowV42 (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) : ℤ :=
  (if q ∈ I then ((h.hR q % 4 : ℕ) : ℤ) else -((h.hR q % 4 : ℕ) : ℤ)) +
    ∑ p ∈ Mq h q, markV A I q p

theorem itemR42_grp (hv : ValidGate A I B) (q : Fin yy) :
    F.GrpG A I B (F.itemR h q) (mR h q) (rowV42 h A I q) := by
  obtain ⟨c1, m1, jk, hcfg, hm, hjk, g1⟩ := stage1R h hv q
  rw [hcfg, ← hm, marks_sum, marks_card]
  have gm := F.marks_grp hv q jk hjk (Mq h q)
  unfold rowV42
  split_ifs with hq
  · have gs := (F.grp_vR1 hv hq).nsmul (h.hR q % 4)
    rw [single_nsmul] at gs
    exact ((g1.add gs).add gm).congr (by simp) (by ring) (by ring)
  · have gs := Grp.unused (G := F.G) (x := F.x) (g := F.gv A I B) (Lv := LL)
      (Pi.single (F.vR q) (h.hR q % 4)) (h.hR q % 4)
    exact ((g1.add gs).add gm).congr rfl (by ring) (by ring)

/-- an ordinary position `p` given to a double row `q` -/
theorem itemDon_grp (hv : ValidGate A I B) (p : Fin nn) (q : Fin yy)
    (hp1 : h.hP p % 2 = 1) (hp2 : TP h p % 2 = 0) (hq1 : Mq h q = ∅) (hq2 : h.hR q % 4 = 2) :
    F.GrpG A I B (F.itemP h p + F.itemR h q) (mP h p + mR h q) (-1) := by
  obtain ⟨c1, m1, j0, hcfg, hm, -, -, g1⟩ := stage1P h hv p
  obtain ⟨c1', m1', jk, hcfg', hm', -, g1'⟩ := stage1R h hv q
  rw [hcfg, hcfg', ← hm, ← hm', marks_sum, marks_card, hq1, hp1, hp2, hq2]
  have gd := F.grp_don hv p q
  refine ((g1.add g1').add gd).congr ?_ (by simp; ring) (by ring)
  simp only [Pi.single_zero, sum_empty, add_zero]
  abel

end HFacts

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Sec43 -/
noncomputable section
/-!
# §4.3: the data handed to §5–6, the choice of `B`, and (5) ⇒ enough savings
-/

namespace Sec4

open Finset HFacts

/-! ## constants of `Sec56/Defs.lean` -/

theorem m_eq : Pebbling.Sec56.m = mm := rfl
theorem t_eq : Pebbling.Sec56.t = tt := rfl
theorem c_eq : Pebbling.Sec56.c = cc := rfl
theorem y_eq : Pebbling.Sec56.y = yy := by rw [yy_def]; rfl
theorem n_eq : Pebbling.Sec56.n = nn := by rw [nn_def, ← y_eq]; rfl
theorem b_eq : Pebbling.Sec56.b = bb := by unfold Pebbling.Sec56.b bb; rw [y_eq]; rfl
theorem r_eq : Pebbling.Sec56.r = rr := by unfold Pebbling.Sec56.r rr; rw [n_eq, b_eq]
theorem c'_eq : Pebbling.Sec56.c' = cc' := by unfold Pebbling.Sec56.c' cc'; rw [b_eq, c_eq]

theorem yy_val : yy = 10 ^ 20 := yy_def
theorem nn_val : nn = 10 ^ 29 := by rw [nn_def, yy_def]; norm_num
theorem zz_val : zz = nn - 40 := by rw [zz_def]; rfl
theorem rr_val : rr = nn + yy - 20 := by
  unfold rr bb mm; have : 20 ≤ yy := by rw [yy_def]; norm_num
  omega

/-! ## the data after the eliminations of §4.1–4.3 -/

section data

variable (h : Helpers)

/-- ordinary positions: one stone on `p`, no mark on `u_p` -/
def Xset : Finset (Fin nn) := univ.filter fun p => h.hP p % 2 = 1 ∧ TP h p % 2 = 0
/-- positions with a mark on `u_p` -/
def Vset : Finset (Fin nn) := univ.filter fun p => TP h p % 2 = 1
/-- `Z` positions with exactly one of a stone and a mark -/
def Z0set : Finset (Fin zz) := univ.filter fun v => h.hZ v % 2 + TZ h v % 2 = 1
def Jset : Finset (Fin yy) := univ.filter fun q => 2 ≤ (Mq' h q).card
/-- double rows: no mark and exactly two stones -/
def H2set : Finset (Fin yy) := univ.filter fun q => Mq h q = ∅ ∧ h.hR q % 4 = 2
def Mkset : Finset (Fin yy × Fin nn) := (Jset h ×ˢ univ).filter fun e => e.2 ∈ Mq' h e.1

theorem Mq'_sub (q : Fin yy) : Mq' h q ⊆ Mq h q := by
  unfold Mq'; split_ifs
  · exact erase_subset _ _
  · exact Subset.rfl

def toData : Pebbling.Sec56.Data (Fin nn) (Fin yy) where
  P := univ
  R := univ
  pstar := pstar
  Xs := Xset h
  Vs := Vset h
  J := Jset h
  H2 := H2set h
  Mk := Mkset h
  Z0 := (Z0set h).card
  card_P := by rw [card_univ, Fintype.card_fin, n_eq]
  card_R := by rw [card_univ, Fintype.card_fin, y_eq]
  pstar_mem := mem_univ _
  Xs_sub := subset_univ _
  Vs_sub := subset_univ _
  XV_disj := by
    unfold Xset Vset
    rw [disjoint_filter]
    intro p _ h1 h2; omega
  J_sub := subset_univ _
  H2_sub := subset_univ _
  H2_J := by
    unfold H2set Jset
    rw [disjoint_filter]
    intro q _ hq hJ
    have hs := card_le_card (Mq'_sub h q)
    rw [hq.1, card_empty] at hs
    omega
  Mk_sub := by
    intro e he
    unfold Mkset at he
    exact (mem_filter.mp he).1
  J_two := by
    intro q hq
    have hq' := hq
    unfold Jset at hq'
    rw [mem_filter] at hq'
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hq'.2
    refine ⟨a, b, hab, ?_, ?_⟩
    · unfold Mkset; rw [mem_filter, mem_product]; exact ⟨⟨hq, mem_univ _⟩, ha⟩
    · unfold Mkset; rw [mem_filter, mem_product]; exact ⟨⟨hq, mem_univ _⟩, hb⟩

end data

/-! ## counting -/

theorem sum_ind {α : Type*} [DecidableEq α] (s t : Finset α) (c : ℤ) :
    ∑ i ∈ s, (if i ∈ t then c else 0) = c * (s ∩ t).card := by
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]; ring

theorem P_bound (h : Helpers) (A Don : Finset (Fin nn)) (hDon : Don ⊆ Xset h \ A) :
    ((Xset h ∩ A).card : ℤ) + 3 * (Vset h ∩ A).card - ((Xset h \ A) \ Don).card -
        2 * (Vset h \ A).card ≤
      ∑ p ∈ univ \ Don, (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
  have hpt : ∀ p, (if p ∈ Xset h ∩ A then (1 : ℤ) else 0) + (if p ∈ Vset h ∩ A then 3 else 0)
      - (if p ∈ Xset h \ A then 1 else 0) - (if p ∈ Vset h \ A then 2 else 0) ≤
      (if p ∈ A then ((h.hP p % 2 : ℕ) : ℤ) + 3 * ((TP h p % 2 : ℕ) : ℤ)
        else -((h.hP p % 2 : ℕ) : ℤ) - ((TP h p % 2 : ℕ) : ℤ)) := by
    intro p
    rcases Nat.mod_two_eq_zero_or_one (h.hP p) with hX | hX <;>
    rcases Nat.mod_two_eq_zero_or_one (TP h p) with hT | hT <;>
    by_cases hA : p ∈ A <;>
    simp [Xset, Vset, hA, hX, hT]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => hpt p)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ind]
  have e1 : (univ \ Don) ∩ (Xset h ∩ A) = Xset h ∩ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp; exact ⟨fun hd => (mem_sdiff.mp (hDon hd)).2 hp.2, hp⟩
  have e2 : (univ \ Don) ∩ (Vset h ∩ A) = Vset h ∩ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp; exact ⟨fun hd => (mem_sdiff.mp (hDon hd)).2 hp.2, hp⟩
  have e3 : (univ \ Don) ∩ (Xset h \ A) = (Xset h \ A) \ Don := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
  have e4 : (univ \ Don) ∩ (Vset h \ A) = Vset h \ A := by
    ext p; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hp => hp.2
    · intro hp
      refine ⟨fun hd => ?_, hp⟩
      have hx := (mem_sdiff.mp (hDon hd)).1
      have hvv := hp.1
      simp only [Xset, Vset, mem_filter, mem_univ, true_and] at hx hvv
      omega
  rw [e1, e2, e3, e4]; ring

theorem stoneV_ge (I : Finset (Fin yy)) (q : Fin yy) (s : ℕ) (hs : s ≠ 2) : -1 ≤ stoneV I q s := by
  unfold stoneV; split_ifs <;> omega

theorem markV_ge (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (p : Fin nn) :
    -1 ≤ markV A I q p := by unfold markV; split_ifs <;> norm_num

theorem sum_markV_ge (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) (S : Finset (Fin nn))
    (hS : S.card ≤ 1) : -1 ≤ ∑ p ∈ S, markV A I q p := by
  have := sum_le_sum (s := S) fun p _ => markV_ge A I q p
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at this
  have : (S.card : ℤ) ≤ 1 := by exact_mod_cast hS
  linarith

theorem row_pt (h : Helpers) (A : Finset (Fin nn)) (I : Finset (Fin yy)) (q : Fin yy) :
    (if q ∈ Jset h then ∑ p ∈ Mq' h q, markV A I q p else 0) +
      (if q ∈ H2set h then (if q ∈ I then (2 : ℤ) else -2) else 0) -
      (if q ∈ univ \ (Jset h ∪ H2set h) then 1 else 0) ≤ rowV h A I q := by
  have hsub := Mq'_sub h q
  unfold rowV
  by_cases hJ : q ∈ Jset h
  · have hJ' := hJ
    simp only [Jset, mem_filter, mem_univ, true_and] at hJ'
    have hne : (Mq h q).Nonempty := by
      rw [← card_pos]; have := card_le_card hsub; omega
    have hH : q ∉ H2set h := by
      simp only [H2set, mem_filter, mem_univ, true_and]
      rintro ⟨h1, -⟩; rw [h1] at hne; simp at hne
    rw [if_pos hJ, if_neg hH, if_neg (by simp [hJ])]
    by_cases hc : Elim h q
    · rw [if_pos hc]; simp
    · rw [if_neg hc]
      have hs0 : h.hR q % 4 = 0 := by
        unfold Elim at hc; push Not at hc; have := hc hne; omega
      rw [hs0]; simp [stoneV]
  · by_cases hH : q ∈ H2set h
    · have hH' := hH
      simp only [H2set, mem_filter, mem_univ, true_and] at hH'
      have hc : ¬ Elim h q := by
        unfold Elim; rw [hH'.1]; simp
      have hM : Mq' h q = ∅ := by unfold Mq'; rw [dif_neg hc]; exact hH'.1
      have hO : q ∉ univ \ (Jset h ∪ H2set h) := by simp [hH]
      rw [if_neg hJ, if_pos hH, if_neg hO, if_neg hc, hM, hH'.2]
      simp [stoneV]
    · have hO : q ∈ univ \ (Jset h ∪ H2set h) := by simp [hJ, hH]
      rw [if_neg hJ, if_neg hH, if_pos hO]
      have hJ' : (Mq' h q).card ≤ 1 := by
        simp only [Jset, mem_filter, mem_univ, true_and] at hJ; omega
      have hm := sum_markV_ge A I q (Mq' h q) hJ'
      by_cases hc : Elim h q
      · rw [if_pos hc]; linarith
      · rw [if_neg hc]
        by_cases hne : (Mq h q).Nonempty
        · have hs0 : h.hR q % 4 = 0 := by
            unfold Elim at hc; push Not at hc; have := hc hne; omega
          rw [hs0]; simp only [stoneV]; norm_num; linarith
        · have he : Mq h q = ∅ := not_nonempty_iff_eq_empty.mp hne
          have hM : Mq' h q = ∅ := by unfold Mq'; rw [dif_neg hc]; exact he
          have hs2 : h.hR q % 4 ≠ 2 := by
            intro h2; apply hH; simp only [H2set, mem_filter, mem_univ, true_and]; exact ⟨he, h2⟩
          rw [hM, sum_empty]
          have := stoneV_ge I q (h.hR q % 4) hs2
          linarith

theorem R_bound (h : Helpers) (A : Finset (Fin nn)) (I DR : Finset (Fin yy))
    (hDR : DR ⊆ H2set h \ I) :
    4 * ((Mkset h).filter fun e => e.1 ∈ I ∧ e.2 ∈ A).card - ((Mkset h).card : ℤ) +
      4 * (I ∩ H2set h).card - 2 * ((H2set h).card - DR.card) -
      (yy - (Jset h).card - (H2set h).card) ≤ ∑ q ∈ univ \ DR, rowV h A I q := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun q _ => row_pt h A I q)
  have hJH : Disjoint (Jset h) (H2set h) := (toData h).H2_J.symm
  have hDRH : DR ⊆ H2set h := fun q hq => (mem_sdiff.mp (hDR hq)).1
  simp only [sum_add_distrib, sum_sub_distrib, sum_ind]
  -- the J part
  have eJ : ∑ q ∈ univ \ DR, (if q ∈ Jset h then ∑ p ∈ Mq' h q, markV A I q p else 0) =
      ∑ e ∈ Mkset h, markV A I e.1 e.2 := by
    rw [sum_ite_mem]
    have : (univ \ DR) ∩ Jset h = Jset h := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      constructor
      · exact fun hq => hq.2
      · intro hq; exact ⟨fun hd => disjoint_left.mp hJH hq (hDRH hd), hq⟩
    rw [this, Mkset, sum_filter, sum_product]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter]; congr 1; ext p; simp
  have eMk : ∑ e ∈ Mkset h, markV A I e.1 e.2 =
      4 * ((Mkset h).filter fun e => e.1 ∈ I ∧ e.2 ∈ A).card - (Mkset h).card := by
    have : ∀ e : Fin yy × Fin nn, markV A I e.1 e.2 =
        4 * (if e.1 ∈ I ∧ e.2 ∈ A then (1 : ℤ) else 0) - 1 := by
      intro e; unfold markV; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
  -- the double rows
  have eH : ∑ q ∈ univ \ DR, (if q ∈ H2set h then (if q ∈ I then (2 : ℤ) else -2) else 0) =
      4 * (I ∩ H2set h).card - 2 * ((H2set h).card - DR.card) := by
    rw [sum_ite_mem]
    have : ∀ q, (if q ∈ I then (2 : ℤ) else -2) = 4 * (if q ∈ I then 1 else 0) - 2 := by
      intro q; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, nsmul_eq_mul]
    have e1 : (univ \ DR) ∩ H2set h ∩ I = I ∩ H2set h := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨fun hd => (mem_sdiff.mp (hDR hd)).2 h2, h1⟩, h2⟩
    have e2 : ((univ \ DR) ∩ H2set h).card = (H2set h).card - DR.card := by
      have : (univ \ DR) ∩ H2set h = H2set h \ DR := by
        ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [this, card_sdiff_of_subset hDRH]
    rw [e1, e2, Nat.cast_sub (card_le_card hDRH)]; ring
  have eO : ((univ \ DR) ∩ (univ \ (Jset h ∪ H2set h))).card = yy - (Jset h).card - (H2set h).card := by
    have : (univ \ DR) ∩ (univ \ (Jset h ∪ H2set h)) = univ \ (Jset h ∪ H2set h) := by
      ext q; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · exact fun hq => hq.2
      · intro hq; exact ⟨fun hd => hq (Or.inr (hDRH hd)), hq⟩
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hJH]
    omega
  rw [eJ, eMk, eH, eO]
  have hle : (Jset h).card + (H2set h).card ≤ yy := by
    rw [← card_union_of_disjoint hJH]
    calc _ ≤ (univ : Finset (Fin yy)).card := card_le_card (subset_univ _)
      _ = yy := by rw [card_univ, Fintype.card_fin]
  have ecast : (((yy - (Jset h).card - (H2set h).card : ℕ)) : ℤ) =
      (yy : ℤ) - (Jset h).card - (H2set h).card := by omega
  rw [ecast]; ring

theorem Z_bound (h : Helpers) (B : Finset (Fin zz)) (hB : B ⊆ Z0set h) :
    2 * (B.card : ℤ) - (Z0set h).card ≤
      ∑ v, (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
  have hpt : ∀ v, (if v ∈ B then (1 : ℤ) else 0) - (if v ∈ Z0set h \ B then 1 else 0) ≤
      (if h.hZ v % 2 = 1 ∧ TZ h v % 2 = 1 then 0
        else if v ∈ B then ((h.hZ v % 2 : ℕ) : ℤ) + 3 * ((TZ h v % 2 : ℕ) : ℤ)
        else -((h.hZ v % 2 : ℕ) : ℤ) - ((TZ h v % 2 : ℕ) : ℤ)) := by
    intro v
    have hBv : v ∈ B → h.hZ v % 2 + TZ h v % 2 = 1 := fun hv => by
      have := hB hv; simp only [Z0set, mem_filter, mem_univ, true_and] at this; exact this
    rcases Nat.mod_two_eq_zero_or_one (h.hZ v) with hX | hX <;>
    rcases Nat.mod_two_eq_zero_or_one (TZ h v) with hT | hT <;>
    by_cases hv : v ∈ B <;>
    simp [Z0set, hv, hX, hT] <;>
    have := hBv hv <;> omega
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
  simp only [sum_sub_distrib, sum_ind, univ_inter]
  rw [card_sdiff_of_subset hB, Nat.cast_sub (card_le_card hB)]; ring

/-! ## pairing `Don` with `DR` -/

theorem regroup {β : Type*} [AddCommMonoid β] (Don : Finset (Fin nn)) (DR : Finset (Fin yy))
    (φ : Don ≃ DR) (f : Fin nn → β) (g : Fin yy → β) :
    ∑ p, f p + ∑ q, g q = ∑ p ∈ univ \ Don, f p + ∑ q ∈ univ \ DR, g q +
      ∑ i : Don, (f i + g (φ i)) := by
  rw [sum_add_distrib, Equiv.sum_comp φ (fun j : DR => g j), sum_coe_sort, sum_coe_sort,
    ← sum_sdiff (subset_univ Don), ← sum_sdiff (subset_univ DR)]
  abel

/-! ## §4.3 -/

theorem sec43 (F : HFacts) (h : Helpers) {A : Finset (Fin nn)} {I : Finset (Fin yy)}
    {Don : Finset (Fin nn)} {DR : Finset (Fin yy)} (hG : (toData h).Good A I Don DR) :
    ∃ B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  unfold Pebbling.Sec56.Data.Good at hG
  simp only [toData, Pebbling.Sec56.Data.Us, Pebbling.Sec56.Data.E, r_eq, y_eq, m_eq, t_eq, c_eq,
    n_eq, b_eq, c'_eq] at hG
  obtain ⟨-, -, hpA, hDon, hDR, hcard, hai, hcase, hcls, h5⟩ := hG
  -- choice of B
  set Z0 := (Z0set h).card with hZ0
  set j := min Z0 ((rr - 1 - A.card - 3 * I.card) / 2) with hj
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (show j ≤ (Z0set h).card from min_le_left _ _)
  have hnn := nn_val
  have hyy := yy_val
  have hrr := rr_val
  have hzz := zz_val
  have hZ0z : Z0 ≤ zz := by
    calc Z0 ≤ (univ : Finset (Fin zz)).card := card_le_card (subset_univ _)
      _ = zz := by rw [card_univ, Fintype.card_fin]
  have hvalid : ValidGate A I B := ⟨hpA, by rw [hBcard]; omega, hcls⟩
  refine ⟨B, hvalid, ?_⟩
  have h2j : (yy : ℤ) + mm - 2 - A.card - 3 * I.card ≤ 2 * (B.card : ℤ) - Z0 := by
    rw [hBcard]; unfold mm at hcase ⊢; omega
  -- the pairing
  have hφ : Nonempty (Don ≃ DR) := ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  obtain ⟨φ⟩ := hφ
  -- savings of each part
  have gP := Grp.sum (univ \ Don) (F.itemP h) (mP h) _ fun p _ => F.itemP_grp h hvalid p
  have gR := Grp.sum (univ \ DR) (F.itemR h) (mR h) _ fun q _ => F.itemR43_grp h hvalid q
  have gZ := Grp.sum univ (F.itemZ h) (mZ h) _ fun v _ => F.itemZ_grp h hvalid v
  have gD := Grp.sum (univ : Finset Don) (fun i => F.itemP h i + F.itemR h (φ i))
    (fun i => mP h i + mR h (φ i)) (fun _ => (-1 : ℤ)) fun i _ => by
      have hp := hDon i.2
      have hq := hDR (φ i).2
      simp only [Xset, H2set, mem_sdiff, mem_filter, mem_univ, true_and] at hp hq
      exact F.itemDon_grp h hvalid i (φ i) hp.1.1 hp.1.2 hq.1.1 hq.1.2
  have gall := ((gP.add gR).add gD).add gZ
  refine (gall.congr ?_ ?_ rfl).mono_v ?_
  · rw [F.cfg_split h, add_right_comm (∑ p, F.itemP h p) (∑ v, F.itemZ h v) (∑ q, F.itemR h q),
      regroup Don DR φ (F.itemP h) (F.itemR h)]
    try abel
  · rw [total_split h, add_right_comm (∑ p, mP h p) (∑ v, mZ h v) (∑ q, mR h q),
      regroup Don DR φ (mP h) (mR h)]
    try ring
  · -- the arithmetic of (5)
    have bP := P_bound h A Don hDon
    have bR := R_bound h A I DR hDR
    have bZ := Z_bound h B hBsub
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_neg, mul_one] at gD ⊢
    -- cardinalities
    have hXs : ((Xset h ∩ A).card : ℤ) + Don.card + ((Xset h \ A) \ Don).card = (Xset h).card := by
      have e1 := card_inter_add_card_sdiff (Xset h) A
      have hDs : Don ⊆ Xset h \ A := hDon
      have e2 := card_sdiff_add_card_eq_card hDs
      push_cast [← e1, ← e2]; ring
    have hVs : ((Vset h ∩ A).card : ℤ) + (Vset h \ A).card = (Vset h).card := by
      exact_mod_cast card_inter_add_card_sdiff (Vset h) A
    have hA : (A.card : ℤ) = (Xset h ∩ A).card + (Vset h ∩ A).card +
        (A ∩ (univ \ (Xset h ∪ Vset h))).card := by
      have hd := (toData h).XV_disj
      have e : A = (Xset h ∩ A) ∪ (Vset h ∩ A) ∪ (A ∩ (univ \ (Xset h ∪ Vset h))) := by
        ext p
        by_cases hx : p ∈ Xset h <;> by_cases hv : p ∈ Vset h <;> by_cases ha : p ∈ A <;>
          simp [hx, hv, ha]
      have d1 : Disjoint (Xset h ∩ A) (Vset h ∩ A) :=
        Disjoint.mono inter_subset_left inter_subset_left hd
      have d2 : Disjoint ((Xset h ∩ A) ∪ (Vset h ∩ A)) (A ∩ (univ \ (Xset h ∪ Vset h))) := by
        rw [disjoint_left]; intro p hp hq
        simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and] at hp hq
        rcases hp with ⟨hx, -⟩ | ⟨hv, -⟩
        · exact hq.2 (Or.inl hx)
        · exact hq.2 (Or.inr hv)
      conv_lhs => rw [e]
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1]; push_cast; ring
    have hcardZ : (Don.card : ℤ) = DR.card := by exact_mod_cast hcard.symm
    have hcast : ((((Xset h \ A) \ Don).card : ℤ)) = (((Xset h \ A) \ Don).card : ℤ) := rfl
    push_cast at h5 h2j
    linarith

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Sec42 -/
noncomputable section
/-!
# §4.2: few active positions on both sides

When `X, V < 10^4 y` and `Z_0 < 5y`, take `A` = all non-empty `P` positions, `p_*` and a window of
`0.499 n` columns, `I` = a window of `0.639 y` rows, `B` = all `Z_0` positions.  Averaging over the
`y · n` cyclic windows gives one gate whose savings cover all helpers.
-/

namespace Sec4

open Finset HFacts

section window

variable {N : ℕ} [NeZero N]

/-- the cyclic window `{s, s+1, …, s+k-1}` -/
def win (k : ℕ) (s : Fin N) : Finset (Fin N) := univ.filter fun q => ((q - s : Fin N) : ℕ) < k

theorem card_val_lt (k : ℕ) (hk : k ≤ N) :
    (univ.filter fun u : Fin N => (u : ℕ) < k).card = k := by
  have := Fin.card_filter_val_lt (n := N) (m := k)
  rw [min_eq_right hk] at this
  simpa using this

theorem card_win (k : ℕ) (hk : k ≤ N) (s : Fin N) : (win k s).card = k := by
  refine Eq.trans ?_ (card_val_lt k hk)
  unfold win
  refine card_nbij' (fun q => q - s) (fun u => u + s) ?_ ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hq ⊢
    exact hq
  · intro u hu; simp only [mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hu ⊢
    rwa [add_sub_cancel_right]
  · intro q _; exact sub_add_cancel q s
  · intro u _; exact add_sub_cancel_right u s

theorem count_win (k : ℕ) (hk : k ≤ N) (q : Fin N) :
    (univ.filter fun s => q ∈ win k s).card = k := by
  refine Eq.trans ?_ (card_val_lt k hk)
  refine card_nbij' (fun s => q - s) (fun u => q - u) ?_ ?_ ?_ ?_
  · intro s hs; simp only [win, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hs ⊢
    exact hs
  · intro u hu; simp only [win, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hu ⊢
    rwa [sub_sub_cancel]
  · intro s _; exact sub_sub_cancel q s
  · intro u _; exact sub_sub_cancel q u

theorem sum_ind_win (k : ℕ) (hk : k ≤ N) (q : Fin N) :
    ∑ s : Fin N, (if q ∈ win k s then (1 : ℤ) else 0) = k := by
  rw [sum_boole, count_win k hk]

end window

def i0 : ℕ := 639 * 10 ^ 17
def w0 : ℕ := 499 * 10 ^ 26

theorem yy_num : yy = 100000000000000000000 := by rw [yy_def]; norm_num
theorem nn_num : nn = 100000000000000000000000000000 := by rw [nn_def, yy_def]; norm_num
theorem i0_le : i0 ≤ yy := by rw [yy_num]; norm_num [i0]
theorem w0_le : w0 ≤ nn := by rw [nn_num]; norm_num [w0]

/-- the part of a row's value in §4.2 that is averaged -/
def psi (h : Helpers) (I : Finset (Fin yy)) (W : Finset (Fin nn)) (q : Fin yy) : ℤ :=
  ((h.hR q % 4 : ℕ) : ℤ) * (2 * (if q ∈ I then 1 else 0) - 1) +
    ∑ p ∈ Mq h q, (4 * (if q ∈ I then 1 else 0) * (if p ∈ W then 1 else 0) - 1)

theorem psi_le (h : Helpers) (A W : Finset (Fin nn)) (I : Finset (Fin yy)) (hW : W ⊆ A)
    (q : Fin yy) : psi h I W q ≤ rowV42 h A I q := by
  unfold psi rowV42
  apply add_le_add
  · by_cases hq : q ∈ I <;> simp [hq]
  · apply sum_le_sum
    intro p _
    unfold markV
    by_cases hq : q ∈ I <;> by_cases hp : p ∈ W
    · simp [hq, hp, hW hp]
    · simp only [hq, hp, if_true, if_false]; split_ifs <;> norm_num
    · simp only [hq, hp, if_true, if_false, false_and]; norm_num
    · simp only [hq, hp, if_true, if_false, false_and]; norm_num

theorem psi_avg_row (h : Helpers) (q : Fin yy) :
    ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q =
      ((h.hR q % 4 : ℕ) : ℤ) * (nn * (2 * i0 - yy)) +
        ∑ p ∈ Mq h q, (4 * (i0 : ℤ) * w0 - yy * nn) := by
  unfold psi
  simp only [sum_add_distrib]
  congr 1
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_ind_win i0 i0_le q]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  · calc _ = ∑ s : Fin yy, ∑ p ∈ Mq h q, ∑ t : Fin nn, (4 * (if q ∈ win i0 s then (1 : ℤ) else 0) *
            (if p ∈ win w0 t then 1 else 0) - 1) := sum_congr rfl fun s _ => sum_comm
      _ = ∑ p ∈ Mq h q, ∑ s : Fin yy, ∑ t : Fin nn, (4 * (if q ∈ win i0 s then (1 : ℤ) else 0) *
            (if p ∈ win w0 t then 1 else 0) - 1) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun p _ => ?_
        simp only [sum_sub_distrib, ← mul_sum, sum_ind_win w0 w0_le p, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        try (rw [← sum_mul, ← mul_sum, sum_ind_win i0 i0_le q])
        try ring

theorem psi_avg_nonneg (h : Helpers) :
    0 ≤ ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q := by
  have e : ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q =
      ∑ q, ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q :=
    calc ∑ s : Fin yy, ∑ t : Fin nn, ∑ q : Fin yy, psi h (win i0 s) (win w0 t) q
        = ∑ s : Fin yy, ∑ q : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ q : Fin yy, ∑ s : Fin yy, ∑ t : Fin nn, psi h (win i0 s) (win w0 t) q := sum_comm
  rw [e]
  refine sum_nonneg fun q _ => ?_
  rw [psi_avg_row]
  have h1 : (0 : ℤ) ≤ nn * (2 * i0 - yy) := by
    rw [nn_num, yy_num]; norm_num [i0]
  have h2 : (0 : ℤ) ≤ 4 * (i0 : ℤ) * w0 - yy * nn := by
    rw [nn_num, yy_num]; norm_num [i0, w0]
  have h3 : (0 : ℤ) ≤ ((h.hR q % 4 : ℕ) : ℤ) := Nat.cast_nonneg _
  exact add_nonneg (mul_nonneg h3 h1) (sum_nonneg fun p _ => h2)

theorem psi_avg (h : Helpers) :
    ∃ s : Fin yy, ∃ t : Fin nn, 0 ≤ ∑ q, psi h (win i0 s) (win w0 t) q := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ s : Fin yy, ∑ t : Fin nn, ∑ q, psi h (win i0 s) (win w0 t) q <
      ∑ s : Fin yy, ∑ t : Fin nn, (0 : ℤ) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro s _
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro t _
    exact hcon s t
  simp only [sum_const_zero] at hlt
  linarith [psi_avg_nonneg h]

/-- §4.2 -/
theorem sec42 (F : HFacts) (h : Helpers) (hX : (Xset h).card < 10 ^ 4 * yy)
    (hV : (Vset h).card < 10 ^ 4 * yy) (hZ : (Z0set h).card < 5 * yy) :
    ∃ A I B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  obtain ⟨s, t, hst⟩ := psi_avg h
  set W := win w0 t with hW
  set A := Xset h ∪ Vset h ∪ {pstar} ∪ W with hA
  set I := win i0 s with hI
  set B := Z0set h with hB
  have hWA : W ⊆ A := subset_union_right
  have hXA : Xset h ⊆ A := fun p hp => by rw [hA]; simp [hp]
  have hVA : Vset h ⊆ A := fun p hp => by rw [hA]; simp [hp]
  have hcardA : A.card ≤ (Xset h).card + (Vset h).card + 1 + w0 := by
    have h1 : A.card ≤ (Xset h ∪ Vset h ∪ {pstar}).card + W.card := by
      rw [hA]; exact card_union_le _ _
    have h2 := card_union_le (Xset h ∪ Vset h) {pstar}
    have h3 := card_union_le (Xset h) (Vset h)
    rw [card_singleton] at h2
    have h4 : W.card = w0 := card_win w0 w0_le t
    omega
  have hcardI : I.card = i0 := card_win i0 i0_le s
  have hvalid : ValidGate A I B := by
    have hy := yy_num
    have hn := nn_num
    have hr := rr_val
    have hi0 : i0 = 63900000000000000000 := by norm_num [i0]
    have hw0 : w0 = 49900000000000000000000000000 := by norm_num [w0]
    have hc' : cc' = 63999999999999999979 := by unfold cc' bb cc mm; rw [yy_num]; norm_num
    have hm : mm = 20 := rfl
    refine ⟨by rw [hA]; simp, ?_, Or.inr ⟨?_, Or.inl ?_⟩⟩
    · rw [hcardI]; omega
    · omega
    · rw [hcardI]; omega
  refine ⟨A, I, B, hvalid, ?_⟩
  have gP := Grp.sum univ (F.itemP h) (mP h) _ fun p _ => F.itemP_grp h hvalid p
  have gZ := Grp.sum univ (F.itemZ h) (mZ h) _ fun v _ => F.itemZ_grp h hvalid v
  have gR := Grp.sum univ (F.itemR h) (mR h) _ fun q _ => F.itemR42_grp h hvalid q
  refine (((gP.add gZ).add gR).congr (F.cfg_split h).symm (total_split h).symm rfl).mono_v ?_
  have bP := P_bound h A ∅ (empty_subset _)
  rw [sdiff_empty, sdiff_empty, sdiff_eq_empty_iff_subset.mpr hXA,
    sdiff_eq_empty_iff_subset.mpr hVA, card_empty] at bP
  have bZ := Z_bound h B Subset.rfl
  have bR : ∑ q, psi h I W q ≤ ∑ q, rowV42 h A I q := sum_le_sum fun q _ => psi_le h A W I hWA q
  simp only [Nat.cast_zero, sub_zero] at bP
  have hBZ : (B.card : ℤ) = (Z0set h).card := by rw [hB]
  have : (0 : ℤ) ≤ (Xset h ∩ A).card := Nat.cast_nonneg _
  have : (0 : ℤ) ≤ (Vset h ∩ A).card := Nat.cast_nonneg _
  have : (0 : ℤ) ≤ (B.card : ℤ) := Nat.cast_nonneg _
  linarith

end Sec4
end


/- Ported from GrahamPebbling.Sec4.Main -/
noncomputable section
/-!
# §4: main statement

Given the §3.2 reduction (the source `x` carries `2^D - M` stones, the `M < 2^(D-L)` other stones
sit on level 1 or on the low lines at levels `2 … L-1`) and the §5–6 result (`Sec56Result`,
i.e. `Pebbling.Sec56.Data.exists_good`), the target `s` is reachable.
-/

namespace Sec4

open Finset HFacts

/-- a gate whose savings cover all helpers: §4.2 or (via §5–6) §4.3 -/
theorem sec4_gate (F : HFacts) (h : Helpers) (h56 : Sec56Result) :
    ∃ A I B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  by_cases hcase : 10 ^ 4 * Pebbling.Sec56.y ≤ (toData h).Xs.card ∨
      10 ^ 4 * Pebbling.Sec56.y ≤ (toData h).Vs.card ∨ 5 * Pebbling.Sec56.y ≤ (toData h).Z0
  · obtain ⟨A, I, Don, DR, hG⟩ := h56 (toData h) hcase
    obtain ⟨B, hv, hg⟩ := sec43 F h hG
    exact ⟨A, I, B, hv, hg⟩
  · push Not at hcase
    obtain ⟨h1, h2, h3⟩ := hcase
    simp only [toData, y_eq] at h1 h2 h3
    exact sec42 F h h1 h2 h3

theorem sec4_main (F : HFacts) (h : Helpers) (C : F.V → ℕ)
    (hM : h.total < 2 ^ (DD - LL))
    (hC : Pi.single F.x (2 ^ DD - h.total) + F.cfg h ≤ C)
    (h56 : Sec56Result) :
    ∃ C', PebblingNumberConjecture.IsReachable F.G C C' ∧ 1 ≤ C' F.s := by
  obtain ⟨A, I, B, hv, hg⟩ := sec4_gate F h h56
  have hr := final_reach LL_le_DD (F.wl_x_g hv) (F.gate_s A I B hv) hM.le hg
  have hr2 : CanGet F.G C F.s 1 := hr.mono (by rw [add_comm]; exact hC) le_rfl
  obtain ⟨C', hR, h1⟩ := hr2
  exact ⟨C', hR.toFC, h1⟩

end Sec4
end


/- Ported from GrahamPebbling.Sec3.ToSec4 -/
noncomputable section
/-!
# From Sec4.sec4_main (Helpers form) to the hypothesis hS of Peb3.Concrete.pebblingNumber_H
-/



namespace Peb3.HF

open PebblingLean Sec4 Finset

@[simp] lemma hfacts_x : hfacts.x = Vtx.x := rfl
@[simp] lemma hfacts_s : hfacts.s = Vtx.s := rfl

lemma le6_1 (a b c d e f : ℕ) : a ≤ a + b + c + d + e + f := by omega
lemma le6_2 (a b c d e f : ℕ) : b ≤ a + b + c + d + e + f := by omega
lemma le6_3 (a b c d e f : ℕ) : c ≤ a + b + c + d + e + f := by omega
lemma le6_4 (a b c d e f : ℕ) : d ≤ a + b + c + d + e + f := by omega
lemma le6_5 (a b c d e f : ℕ) : e ≤ a + b + c + d + e + f := by omega
lemma le6_6 (a b c d e f : ℕ) : f ≤ a + b + c + d + e + f := by omega

/-- a sum of singles, injective where nonzero, is below B -/
lemma G1 {ι : Type*} (s : Finset ι) (f : ι → Vtx P0) (c : ι → ℕ) (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, c i ≠ 0 → c i' ≠ 0 → f i = f i' → i = i')
    (hle : ∀ i ∈ s, c i ≤ B (f i)) (u : Vtx P0) :
    (∑ i ∈ s, Pi.single (f i) (c i) : Vtx P0 → ℕ) u ≤ B u := by
  rw [Finset.sum_apply]
  by_cases h : ∃ i ∈ s, f i = u ∧ c i ≠ 0
  · obtain ⟨i0, hi0, hf, hc⟩ := h
    rw [Finset.sum_eq_single i0]
    · subst hf; simpa using hle i0 hi0
    · intro i hi hne
      rw [Pi.single_apply]
      split_ifs with hu
      · by_contra hci
        exact hne (hinj i hi i0 hi0 hci hc (hu.symm.trans hf.symm))
      · rfl
    · intro h; exact absurd hi0 h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      rw [Pi.single_apply]
      split_ifs with hu
      · exact h i hi hu.symm
      · rfl

lemma G1₂ {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Vtx P0) (c : ι → κ → ℕ)
    (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ t, ∀ i' ∈ s, ∀ j' ∈ t, c i j ≠ 0 → c i' j' ≠ 0 →
      f i j = f i' j' → i = i' ∧ j = j')
    (hle : ∀ i ∈ s, ∀ j ∈ t, c i j ≤ B (f i j)) (u : Vtx P0) :
    (∑ i ∈ s, ∑ j ∈ t, Pi.single (f i j) (c i j) : Vtx P0 → ℕ) u ≤ B u := by
  rw [← Finset.sum_product']
  exact G1 (s ×ˢ t) (fun x => f x.1 x.2) (fun x => c x.1 x.2) B
    (fun x hx x' hx' h1 h2 h3 => by
      rw [Finset.mem_product] at hx hx'
      obtain ⟨e1, e2⟩ := hinj _ hx.1 _ hx.2 _ hx'.1 _ hx'.2 h1 h2 h3
      exact Prod.ext e1 e2)
    (fun x hx => by rw [Finset.mem_product] at hx; exact hle _ hx.1 _ hx.2) u

lemma G1₃ {ι κ μ : Type*} (s : Finset ι) (t : Finset κ) (r : Finset μ)
    (f : ι → κ → μ → Vtx P0) (c : ι → κ → μ → ℕ) (B : Vtx P0 → ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ r, ∀ i' ∈ s, ∀ j' ∈ t, ∀ k' ∈ r, c i j k ≠ 0 → c i' j' k' ≠ 0 →
      f i j k = f i' j' k' → i = i' ∧ j = j' ∧ k = k')
    (hle : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ r, c i j k ≤ B (f i j k)) (u : Vtx P0) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ) u ≤ B u := by
  have e : (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ)
      = ∑ i ∈ s, ∑ x ∈ t ×ˢ r, Pi.single (f i x.1 x.2) (c i x.1 x.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_product' t r fun a b => (Pi.single (f i a b) (c i a b) : Vtx P0 → ℕ)).symm
  rw [e]
  exact G1₂ s (t ×ˢ r) (fun i x => f i x.1 x.2) (fun i x => c i x.1 x.2) B
    (fun i hi x hx i' hi' x' hx' h1 h2 h3 => by
      rw [Finset.mem_product] at hx hx'
      obtain ⟨e1, e2, e3⟩ := hinj _ hi _ hx.1 _ hx.2 _ hi' _ hx'.1 _ hx'.2 h1 h2 h3
      exact ⟨e1, Prod.ext e2 e3⟩)
    (fun i hi x hx => by rw [Finset.mem_product] at hx; exact hle _ hi _ hx.1 _ hx.2) u

lemma G2 {ι : Type*} (s : Finset ι) (f : ι → Vtx P0) (c : ι → ℕ) (i0 : ι) (hi0 : i0 ∈ s)
    (u : Vtx P0) (hu : f i0 = u) :
    c i0 ≤ (∑ i ∈ s, Pi.single (f i) (c i) : Vtx P0 → ℕ) u := by
  rw [Finset.sum_apply]
  have := Finset.single_le_sum (f := fun i => (Pi.single (f i) (c i) : Vtx P0 → ℕ) u)
    (fun _ _ => Nat.zero_le _) hi0
  subst hu
  simpa using this

lemma G2₂ {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → Vtx P0) (c : ι → κ → ℕ)
    (i0 : ι) (j0 : κ) (hi0 : i0 ∈ s) (hj0 : j0 ∈ t) (u : Vtx P0) (hu : f i0 j0 = u) :
    c i0 j0 ≤ (∑ i ∈ s, ∑ j ∈ t, Pi.single (f i j) (c i j) : Vtx P0 → ℕ) u := by
  rw [← Finset.sum_product']
  exact G2 (s ×ˢ t) (fun x => f x.1 x.2) (fun x => c x.1 x.2) (i0, j0)
    (Finset.mem_product.2 ⟨hi0, hj0⟩) u hu

lemma G2₃ {ι κ μ : Type*} (s : Finset ι) (t : Finset κ) (r : Finset μ)
    (f : ι → κ → μ → Vtx P0) (c : ι → κ → μ → ℕ) (i0 : ι) (j0 : κ) (k0 : μ)
    (hi0 : i0 ∈ s) (hj0 : j0 ∈ t) (hk0 : k0 ∈ r) (u : Vtx P0) (hu : f i0 j0 k0 = u) :
    c i0 j0 k0 ≤ (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ) u := by
  have e : (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ r, Pi.single (f i j k) (c i j k) : Vtx P0 → ℕ)
      = ∑ i ∈ s, ∑ x ∈ t ×ˢ r, Pi.single (f i x.1 x.2) (c i x.1 x.2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_product' t r fun a b => (Pi.single (f i a b) (c i a b) : Vtx P0 → ℕ)).symm
  rw [e]
  exact G2₂ s (t ×ˢ r) (fun i x => f i x.1 x.2) (fun i x => c i x.1 x.2) i0 (j0, k0) hi0
    (Finset.mem_product.2 ⟨hj0, hk0⟩) u hu

lemma mass_add (A B : Vtx P0 → ℕ) : ∑ v, (A + B) v = ∑ v, A v + ∑ v, B v := by
  simp [Finset.sum_add_distrib]

lemma mass_sum {ι : Type*} (s : Finset ι) (A : ι → Vtx P0 → ℕ) :
    ∑ v, (∑ i ∈ s, A i) v = ∑ i ∈ s, ∑ v, A i v := by
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

lemma mass_single (a : Vtx P0) (c : ℕ) : ∑ v, (Pi.single a c : Vtx P0 → ℕ) v = c := by
  simp

lemma mass_cfg (h : Helpers) : ∑ v : Vtx P0, hfacts.cfg h v = h.total := by
  simp only [HFacts.cfg, mass_add, mass_sum, mass_single, Helpers.total]

/-- The helpers of a distribution C. -/
def hv (C : Vtx P0 → ℕ) : Helpers where
  hP p := C (.one (.p (eN p)))
  hR q := C (.one (.q (eY q)))
  hZ v := C (.one (.z (eZ v)))
  huP p j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.up (eN p)) j) else 0
  huZ v j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.uz (eZ v)) j) else 0
  hk q p j := if 2 ≤ j ∧ j + 1 ≤ LL then C (lowV (.k (eY q) (eN p)) j) else 0
  supp_uP p j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  supp_uZ v j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  supp_kk q p j h := by by_contra hc; rw [if_neg hc] at h; exact h rfl

def kind : Vtx P0 → ℕ
  | .one (.p _) => 1
  | .one (.q _) => 2
  | .one (.z _) => 3
  | .low (.up _) _ => 4
  | .low (.uz _) _ => 5
  | .low (.k _ _) _ => 6
  | _ => 0

def part (C : Vtx P0 → ℕ) (k : ℕ) (u : Vtx P0) : ℕ := if kind u = k then C u else 0

lemma parts_le (C : Vtx P0 → ℕ) (u : Vtx P0) :
    part C 1 u + part C 2 u + part C 3 u + part C 4 u + part C 5 u + part C 6 u
      ≤ if u = .x then 0 else C u := by
  cases u with
  | x => simp [part, kind]
  | one b => cases b <;> simp [part, kind]
  | low l j => cases l <;> simp [part, kind]
  | high g j => simp [part, kind]
  | s => simp [part, kind]

lemma valid_of_ne {j a : ℕ} (h : (if 2 ≤ j ∧ j + 1 ≤ LL then a else 0) ≠ 0) :
    2 ≤ j ∧ j + 1 ≤ LL := by
  by_contra hc; rw [if_neg hc] at h; exact h rfl

lemma lowV_valid (l : Line P0) {j : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL) :
    lowV l j = .low l ⟨j - 2, by rw [hL] at hj; omega⟩ :=
  lowV_eq l j _

lemma lowV_inj {l l' : Line P0} {j j' : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL)
    (hj' : 2 ≤ j' ∧ j' + 1 ≤ LL) (h : lowV l j = lowV l' j') : l = l' ∧ j = j' := by
  rw [lowV_valid l hj, lowV_valid l' hj'] at h
  simp only [Vtx.low.injEq, Fin.mk.injEq] at h
  exact ⟨h.1, by omega⟩

lemma part_lowV (C : Vtx P0 → ℕ) (l : Line P0) (k : ℕ) (hk : kind (.low l ⟨0, by have := L3; omega⟩) = k)
    {j : ℕ} (hj : 2 ≤ j ∧ j + 1 ≤ LL) : part C k (lowV l j) = C (lowV l j) := by
  rw [lowV_valid l hj]
  unfold part
  rw [if_pos]
  rw [← hk]
  cases l <;> rfl

lemma cfg_le (C : Vtx P0 → ℕ) (u : Vtx P0) :
    hfacts.cfg (hv C) u ≤ if u = .x then 0 else C u := by
  refine le_trans ?_ (parts_le C u)
  simp only [HFacts.cfg, Pi.add_apply]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact G1 univ (fun p => Vtx.one (.p (eN p))) (fun p => C (.one (.p (eN p)))) (part C 1)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · exact G1 univ (fun q => Vtx.one (.q (eY q))) (fun q => C (.one (.q (eY q)))) (part C 2)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · exact G1 univ (fun v => Vtx.one (.z (eZ v))) (fun v => C (.one (.z (eZ v)))) (part C 3)
      (fun p _ p' _ _ _ h => by simpa using h) (fun p _ => by simp [part, kind]) u
  · refine G1₂ univ (range LL) (fun p j => lowV (.up (eN p)) j) (fun p j => (hv C).huP p j)
      (part C 4) ?_ ?_ u
    · intro p _ j _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      exact ⟨eN.injective (Line.up.inj e1), e2⟩
    · intro p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 4 rfl hj]
      · exact Nat.zero_le _
  · refine G1₂ univ (range LL) (fun v j => lowV (.uz (eZ v)) j) (fun v j => (hv C).huZ v j)
      (part C 5) ?_ ?_ u
    · intro p _ j _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      exact ⟨eZ.injective (Line.uz.inj e1), e2⟩
    · intro p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 5 rfl hj]
      · exact Nat.zero_le _
  · refine G1₃ univ univ (range LL) (fun q p j => lowV (.k (eY q) (eN p)) j)
      (fun q p j => (hv C).hk q p j) (part C 6) ?_ ?_ u
    · intro q _ p _ j _ q' _ p' _ j' _ h1 h2 h3
      obtain ⟨e1, e2⟩ := lowV_inj (valid_of_ne h1) (valid_of_ne h2) h3
      obtain ⟨e3, e4⟩ := Line.k.inj e1
      exact ⟨eY.injective e3, eN.injective e4, e2⟩
    · intro q _ p _ j _
      simp only [hv]
      split_ifs with hj
      · rw [part_lowV C _ 6 rfl hj]
      · exact Nat.zero_le _

lemma lower (C : Vtx P0 → ℕ) (hlev : ∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P0.L - 2)
    (u : Vtx P0) (hu : u ≠ .x) : C u ≤ hfacts.cfg (hv C) u := by
  have h3 := L3
  have hLD := LD
  simp only [HFacts.cfg, Pi.add_apply]
  cases u with
  | x => exact absurd rfl hu
  | one b =>
    cases b with
    | p i =>
      refine le_trans ?_ (le6_1 _ _ _ _ _ _)
      have := G2 univ (fun p => Vtx.one (.p (eN p))) (fun p => (hv C).hP p)
        (eN.symm i) (mem_univ _) (.one (.p i)) (by simp)
      simpa [hv] using this
    | q i =>
      refine le_trans ?_ (le6_2 _ _ _ _ _ _)
      have := G2 univ (fun q => Vtx.one (.q (eY q))) (fun q => (hv C).hR q)
        (eY.symm i) (mem_univ _) (.one (.q i)) (by simp)
      simpa [hv] using this
    | z i =>
      refine le_trans ?_ (le6_3 _ _ _ _ _ _)
      have := G2 univ (fun v => Vtx.one (.z (eZ v))) (fun v => (hv C).hZ v)
        (eZ.symm i) (mem_univ _) (.one (.z i)) (by simp)
      simpa [hv] using this
  | low l j =>
    have hj := j.isLt
    have hv' : 2 ≤ j.val + 2 ∧ j.val + 2 + 1 ≤ LL := by rw [hL]; omega
    have hmem : j.val + 2 ∈ range LL := by rw [Finset.mem_range, hL]; omega
    have hlow : ∀ l', lowV l' (j.val + 2) = Vtx.low l' j := by
      intro l'; rw [lowV_valid l' hv']; congr 1
    cases l with
    | up i =>
      refine le_trans ?_ (le6_4 _ _ _ _ _ _)
      have := G2₂ univ (range LL) (fun p j => lowV (.up (eN p)) j) (fun p j => (hv C).huP p j)
        (eN.symm i) (j.val + 2) (mem_univ _) hmem (.low (.up i) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
    | uz i =>
      refine le_trans ?_ (le6_5 _ _ _ _ _ _)
      have := G2₂ univ (range LL) (fun v j => lowV (.uz (eZ v)) j) (fun v j => (hv C).huZ v j)
        (eZ.symm i) (j.val + 2) (mem_univ _) hmem (.low (.uz i) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
    | k q p =>
      refine le_trans ?_ (le6_6 _ _ _ _ _ _)
      have := G2₃ univ univ (range LL) (fun q p j => lowV (.k (eY q) (eN p)) j)
        (fun q p j => (hv C).hk q p j) (eY.symm q) (eN.symm p) (j.val + 2) (mem_univ _)
        (mem_univ _) hmem (.low (.k q p) j) (by simp [hlow])
      simp only [hv, if_pos hv', Equiv.apply_symm_apply, hlow] at this
      exact this
  | high g j =>
    by_contra hlt
    have := hlev _ hu (by omega)
    simp only [Vtx.lev] at this
    omega
  | s =>
    by_contra hlt
    have := hlev _ hu (by omega)
    simp only [Vtx.lev] at this
    omega

end Peb3.HF

namespace Peb3.Concrete

open PebblingLean Sec4 Finset PebblingNumberConjecture Peb3.HF

/-- The hypothesis hS of pebblingNumber_H for P0, from Sec4.sec4_main. -/
theorem hS_P0 (h56 : Sec56Result) :
    ∀ C : Vtx P0 → ℕ, ∑ v, C v = 2 ^ P0.D →
      ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P0) ^ 2 →
      (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P0.L - 2) → ∃ B, IsReachable (H P0) C B ∧ 1 ≤ B Vtx.s := by
  intro C hC hM hlev
  have hmass := mass_cfg (hv C)
  have hup : (hv C).total ≤ ∑ v ∈ univ.erase Vtx.x, C v := by
    rw [← hmass]
    calc ∑ v, hfacts.cfg (hv C) v ≤ ∑ v, (if v = Vtx.x then 0 else C v) :=
          Finset.sum_le_sum fun v _ => cfg_le C v
      _ = ∑ v ∈ univ.erase Vtx.x, C v := by
          rw [← Finset.add_sum_erase _ _ (mem_univ Vtx.x)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [if_neg (Finset.ne_of_mem_erase hv)]
  have hlo : ∑ v ∈ univ.erase Vtx.x, C v ≤ (hv C).total := by
    rw [← hmass]
    calc ∑ v ∈ univ.erase Vtx.x, C v ≤ ∑ v ∈ univ.erase Vtx.x, hfacts.cfg (hv C) v :=
          Finset.sum_le_sum fun v hv => lower C hlev v (Finset.ne_of_mem_erase hv)
      _ ≤ ∑ v, hfacts.cfg (hv C) v := Finset.sum_le_sum_of_subset (subset_univ _)
  have hCx : C Vtx.x + ∑ v ∈ univ.erase Vtx.x, C v = 2 ^ P0.D := by
    rw [Finset.add_sum_erase _ _ (mem_univ _), hC]
  have hcard := card_bound P0
  have hpow : 2 ^ (P0.L - 1) ≤ 2 ^ (P0.D - P0.L) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [P0.hD]; omega)
  have hMb : (hv C).total < 2 ^ (DD - LL) := by
    rw [hD, hL]; omega
  have hCle : Pi.single hfacts.x (2 ^ DD - (hv C).total) + hfacts.cfg (hv C) ≤ C := by
    intro u
    simp only [Pi.add_apply]
    have hu := cfg_le C u
    by_cases hux : u = Vtx.x
    · subst hux
      simp only [↓reduceIte] at hu
      rw [Pi.single_eq_same, hD]
      omega
    · simp only [hux, ↓reduceIte] at hu
      rw [Pi.single_eq_of_ne hux]
      omega
  exact sec4_main hfacts (hv C) C hMb hCle h56

end Peb3.Concrete
end


/- Ported from GrahamPebbling.Sec56.Basic -/
noncomputable section
/-! 关于 Data 的基本量：选中行的标记数 T、所占空列 W0、引理 (6) 的左端。 -/

open Finset

namespace Pebbling.Sec56
namespace Data



variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 行在 I 中的标记 -/
def marksIn (I : Finset β) : Finset (β × α) := D.Mk.filter (fun x => x.1 ∈ I)

/-- T = Σ_{q∈I} k_q -/
def T (I : Finset β) : ℕ := (D.marksIn I).card

/-- I 中各行的标记所占的空列 -/
def W0 (I : Finset β) : Finset α := D.Us.filter (fun p => ∃ q ∈ I, (q, p) ∈ D.Mk)

def w0 (I : Finset β) : ℕ := (D.W0 I).card

/-- (6) 的左端：3.999T − 3i − w₀ − (i − |U| + w₀)₊ -/
def lhs6 (I : Finset β) : ℚ :=
  3999 / 1000 * (D.T I : ℚ) - 3 * I.card - D.w0 I - max 0 ((I.card : ℚ) - D.Us.card + D.w0 I)

lemma T_eq_sum (I : Finset β) : D.T I = ∑ q ∈ I, D.kq q := by
  unfold T marksIn kq
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := D.Mk.filter (fun x => x.1 ∈ I)) (t := I)
    (by intro x hx; simp only [mem_coe, coe_filter, mem_filter, Set.mem_ofPred_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun q hq => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hq⟩, h2⟩

lemma T_J : D.T D.J = D.Mk.card := by
  unfold T marksIn
  rw [filter_true_of_mem]
  intro x hx
  exact (mem_product.1 (D.Mk_sub hx)).1

lemma Mk_card_eq_sum : D.Mk.card = ∑ q ∈ D.J, D.kq q := by
  rw [← D.T_J, D.T_eq_sum]

lemma kq_two {q : β} (hq : q ∈ D.J) : 2 ≤ D.kq q := by
  obtain ⟨p1, p2, hne, h1, h2⟩ := D.J_two q hq
  unfold kq
  have hsub : ({(q, p1), (q, p2)} : Finset (β × α)) ⊆ D.Mk.filter (fun x => x.1 = q) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [*]
  have hc : ({(q, p1), (q, p2)} : Finset (β × α)).card = 2 := by
    rw [card_pair]
    intro h; exact hne (Prod.ext_iff.1 h).2
  exact hc ▸ card_le_card hsub

lemma card_J_le : D.J.card ≤ y := (card_le_card D.J_sub).trans_eq D.card_R

lemma W0_sub_image (I : Finset β) : D.W0 I ⊆ (D.marksIn I).image Prod.snd := by
  intro p hp
  obtain ⟨-, q, hq, hm⟩ := mem_filter.1 hp
  exact mem_image.2 ⟨(q, p), mem_filter.2 ⟨hm, hq⟩, rfl⟩

lemma w0_le_T (I : Finset β) : D.w0 I ≤ D.T I :=
  (card_le_card (D.W0_sub_image I)).trans card_image_le

lemma W0_sub_Us (I : Finset β) : D.W0 I ⊆ D.Us := filter_subset _ _

lemma w0_le_U (I : Finset β) : D.w0 I ≤ D.Us.card := card_le_card (D.W0_sub_Us I)

lemma W0_mono {I I' : Finset β} (h : I ⊆ I') : D.W0 I ⊆ D.W0 I' := by
  intro p hp
  obtain ⟨hpU, q, hq, hm⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨hpU, q, h hq, hm⟩

lemma w0_mono {I I' : Finset β} (h : I ⊆ I') : D.w0 I ≤ D.w0 I' := card_le_card (D.W0_mono h)

lemma w0_insert (q : β) (I : Finset β) : D.w0 (insert q I) ≤ D.w0 I + D.kq q := by
  have hsub : D.W0 (insert q I) ⊆ D.W0 I ∪ (D.Mk.filter (fun x => x.1 = q)).image Prod.snd := by
    intro p hp
    obtain ⟨hpU, q', hq', hm⟩ := mem_filter.1 hp
    rcases mem_insert.1 hq' with rfl | hq'
    · exact mem_union_right _ (mem_image.2 ⟨(q', p), mem_filter.2 ⟨hm, rfl⟩, rfl⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hpU, q', hq', hm⟩)
  calc D.w0 (insert q I) ≤ (D.W0 I ∪ (D.Mk.filter (fun x => x.1 = q)).image Prod.snd).card :=
        card_le_card hsub
    _ ≤ D.w0 I + ((D.Mk.filter (fun x => x.1 = q)).image Prod.snd).card := card_union_le _ _
    _ ≤ D.w0 I + D.kq q := by unfold kq; gcongr; exact card_image_le

lemma T_insert {q : β} {I : Finset β} (h : q ∉ I) : D.T (insert q I) = D.T I + D.kq q := by
  rw [D.T_eq_sum, D.T_eq_sum, sum_insert h, add_comm]

lemma lhs6_insert {q : β} {I : Finset β} (h : q ∉ I) :
    D.lhs6 I + 1999 / 1000 * (D.kq q : ℚ) - 4 ≤ D.lhs6 (insert q I) := by
  have h1 := D.w0_insert q I
  have h2 := D.w0_mono (subset_insert q I)
  have h1q : (D.w0 (insert q I) : ℚ) ≤ D.w0 I + D.kq q := by exact_mod_cast h1
  have h2q : (D.w0 I : ℚ) ≤ D.w0 (insert q I) := by exact_mod_cast h2
  unfold lhs6
  rw [D.T_insert h, card_insert_of_notMem h]
  push_cast
  have hk : (0 : ℚ) ≤ D.kq q := by positivity
  have hmax : max 0 ((I.card : ℚ) + 1 - D.Us.card + D.w0 (insert q I)) ≤
      max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) + 1 + D.kq q := by
    apply max_le
    · have := le_max_left (0 : ℚ) ((I.card : ℚ) - D.Us.card + D.w0 I); linarith
    · have := le_max_right (0 : ℚ) ((I.card : ℚ) - D.Us.card + D.w0 I); linarith
  linarith

lemma lhs6_union {I : Finset β} (B : Finset β) (hd : Disjoint I B) :
    D.lhs6 I + ∑ q ∈ B, (1999 / 1000 * (D.kq q : ℚ) - 4) ≤ D.lhs6 (I ∪ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert q B hqB ih =>
    have hd' : Disjoint I B := disjoint_of_subset_right (subset_insert _ _) hd
    have hqI : q ∉ I ∪ B := by
      rw [mem_union, not_or]
      exact ⟨fun h => (disjoint_left.1 hd) h (mem_insert_self _ _), hqB⟩
    have := D.lhs6_insert hqI
    rw [union_insert, sum_insert hqB]
    linarith [ih hd']

lemma lhs6_ge (I : Finset β) : 2999 / 1000 * (D.T I : ℚ) - 4 * I.card ≤ D.lhs6 I := by
  have h1 : (D.w0 I : ℚ) ≤ D.T I := by exact_mod_cast D.w0_le_T I
  have h2 : (D.w0 I : ℚ) ≤ D.Us.card := by exact_mod_cast D.w0_le_U I
  have h0 : (0 : ℚ) ≤ I.card := by positivity
  have hmax : max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) ≤ I.card :=
    max_le h0 (by linarith)
  unfold lhs6; linarith

lemma E_q : (D.E : ℚ) = (D.Mk.card : ℚ) - D.J.card := by
  unfold E; push_cast; ring

end Data
end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Select -/
noncomputable section
/-! 通用的选取引理：取权重最大（或最小）的 k 个元素，并给出平均数不等式。 -/

open Finset

namespace Pebbling.Sec56

variable {α : Type*} [DecidableEq α]

/-- 取权重最大的 k 个元素：u 中每个元素的权重不小于 s \ u 中每个元素的权重。 -/
theorem exists_top (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ ∀ a ∈ u, ∀ b ∈ s \ u, f b ≤ f a := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨u, hus, huc, hu⟩ := ih (by omega)
    have hne : (s \ u).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hus]; omega
    obtain ⟨b0, hb0, hmax⟩ := (s \ u).exists_max_image f hne
    have hb0' := mem_sdiff.1 hb0
    refine ⟨insert b0 u, insert_subset hb0'.1 hus, ?_, ?_⟩
    · rw [card_insert_of_notMem hb0'.2, huc]
    · intro a ha b hb
      have hb' := mem_sdiff.1 hb
      have hbu : b ∉ u := fun h => hb'.2 (mem_insert_of_mem h)
      have hbsu : b ∈ s \ u := mem_sdiff.2 ⟨hb'.1, hbu⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact hmax b hbsu
      · exact hu a ha b hbsu

/-- 阈值性质给出平均数不等式。 -/
theorem top_avg {s u : Finset α} (f : α → ℚ) (hus : u ⊆ s)
    (htop : ∀ a ∈ u, ∀ b ∈ s \ u, f b ≤ f a) :
    (u.card : ℚ) * ∑ x ∈ s, f x ≤ s.card * ∑ x ∈ u, f x := by
  have hs : ∑ x ∈ s, f x = ∑ x ∈ u, f x + ∑ x ∈ s \ u, f x := by
    rw [add_comm, sum_sdiff hus]
  have hc : (s.card : ℚ) = u.card + (s \ u).card := by
    rw [card_sdiff_of_subset hus, Nat.cast_sub (card_le_card hus)]; ring
  have key : (u.card : ℚ) * ∑ x ∈ s \ u, f x ≤ (s \ u).card * ∑ x ∈ u, f x := by
    calc (u.card : ℚ) * ∑ x ∈ s \ u, f x = ∑ a ∈ u, ∑ b ∈ s \ u, f b := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ u, ∑ b ∈ s \ u, f a :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => htop a ha b hb
      _ = ∑ a ∈ u, ((s \ u).card : ℚ) * f a := by
          simp [sum_const, nsmul_eq_mul]
      _ = (s \ u).card * ∑ x ∈ u, f x := by rw [mul_sum]
  rw [hs, hc]; nlinarith [key]

/-- 取 k 个，其总权重不小于平均。 -/
theorem exists_sub_avg_ge (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ (k : ℚ) * ∑ x ∈ s, f x ≤ s.card * ∑ x ∈ u, f x := by
  obtain ⟨u, hus, huc, htop⟩ := exists_top s f hk
  exact ⟨u, hus, huc, by simpa [huc] using top_avg f hus htop⟩

/-- 取 k 个，其总权重不大于平均。 -/
theorem exists_sub_avg_le (s : Finset α) (f : α → ℚ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u ⊆ s, u.card = k ∧ (s.card : ℚ) * ∑ x ∈ u, f x ≤ k * ∑ x ∈ s, f x := by
  obtain ⟨u, hus, huc, htop⟩ := exists_top s (fun x => -f x) hk
  have h := top_avg (fun x => -f x) hus htop
  refine ⟨u, hus, huc, ?_⟩
  simp only [sum_neg_distrib] at h
  rw [huc] at h; linarith

/-- 有限族中存在不超过平均值的成员。 -/
theorem exists_le_avg {ι : Type*} (F : Finset ι) (hF : F.Nonempty) (g : ι → ℚ) :
    ∃ I ∈ F, (F.card : ℚ) * g I ≤ ∑ J ∈ F, g J := by
  obtain ⟨I, hI, hmin⟩ := F.exists_min_image g hF
  refine ⟨I, hI, ?_⟩
  calc (F.card : ℚ) * g I = ∑ _J ∈ F, g I := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ F, g J := sum_le_sum fun J hJ => hmin J hJ

end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Strata -/
noncomputable section
/-!
# 分层等量选行的平均论证（第 5.1 节第三种情形所用）

把行集 S 按标签 g（即 k_q）分层。标签为 k 的层大小记为 nk k；层不小于阈值 τ 时在其中取
mk k = ⌊0.35·nk k⌋ 行，否则不取。所有这样的取法组成有限族 fam。
对每个列 p 给定行集 Dp p ⊆ S。证明族中存在一个成员 I，使被 I 碰到的列数 h 满足
2h ≤ |U| + 0.175 Σ_p |Dp p|。
-/

open Finset

namespace Pebbling.Sec56.Strata



variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (S : Finset β) (g : β → ℕ) (N τ : ℕ)

def nk (k : ℕ) : ℕ := (S.filter (fun q => g q = k)).card

def mk (k : ℕ) : ℕ := if τ ≤ nk S g k then 35 * nk S g k / 100 else 0

open Classical in
noncomputable def fam : Finset (Finset β) :=
  S.powerset.filter (fun I => ∀ k ∈ range (N + 1), (I.filter (fun q => g q = k)).card = mk S g τ k)

lemma mk_le (k : ℕ) : mk S g τ k ≤ nk S g k := by
  unfold mk; split_ifs <;> omega

lemma mk_le_q (k : ℕ) : (mk S g τ k : ℚ) ≤ 35 / 100 * nk S g k := by
  unfold mk; split_ifs
  · calc ((35 * nk S g k / 100 : ℕ) : ℚ) ≤ ((35 * nk S g k : ℕ) : ℚ) / (100 : ℕ) := Nat.cast_div_le
      _ = 35 / 100 * nk S g k := by push_cast; ring
  · simp

lemma mk_ge_q (k : ℕ) : 35 / 100 * (nk S g k : ℚ) - (35 / 100 * τ + 1) ≤ mk S g τ k := by
  unfold mk; split_ifs with h
  · have h1 := Nat.div_add_mod (35 * nk S g k) 100
    have h2 := Nat.mod_lt (35 * nk S g k) (show 100 > 0 by norm_num)
    have h3 : ((35 * nk S g k : ℕ) : ℚ) ≤ 100 * ((35 * nk S g k / 100 : ℕ) : ℚ) + 99 := by
      have : 35 * nk S g k ≤ 100 * (35 * nk S g k / 100) + 99 := by omega
      exact_mod_cast this
    push_cast at h3
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  · push Not at h
    have : (nk S g k : ℚ) ≤ τ := by exact_mod_cast h.le
    simp; linarith

variable {S g N τ}

lemma mem_fam {I : Finset β} :
    I ∈ fam S g N τ ↔ I ⊆ S ∧ ∀ k ∈ range (N + 1), (I.filter (fun q => g q = k)).card = mk S g τ k := by
  simp [fam]

lemma fam_nonempty : (fam S g N τ).Nonempty := by
  have : ∀ k, ∃ u ⊆ S.filter (fun q => g q = k), u.card = mk S g τ k :=
    fun k => exists_subset_card_eq (mk_le S g τ k)
  choose u hu hcard using this
  refine ⟨(range (N + 1)).biUnion u, ?_⟩
  rw [mem_fam]
  constructor
  · intro z hz
    obtain ⟨k, -, hzk⟩ := mem_biUnion.1 hz
    exact (mem_filter.1 (hu k hzk)).1
  · intro k hk
    have : ((range (N + 1)).biUnion u).filter (fun q => g q = k) = u k := by
      ext z
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨k', -, hz⟩, hgz⟩
        have h1 : g z = k' := (mem_filter.1 (hu k' hz)).2
        have hk' : k' = k := h1.symm.trans hgz
        subst hk'; exact hz
      · intro hz
        exact ⟨⟨k, hk, hz⟩, (mem_filter.1 (hu k hz)).2⟩
    rw [this, hcard]

/-- 族中成员上的按标签加权和是常数。 -/
lemma sum_fam (hN : ∀ q ∈ S, g q ≤ N) {I : Finset β} (hI : I ∈ fam S g N τ) (φ : ℕ → ℚ) :
    ∑ q ∈ I, φ (g q) = ∑ k ∈ range (N + 1), (mk S g τ k : ℚ) * φ k := by
  rw [mem_fam] at hI
  rw [← sum_fiberwise_of_maps_to (s := I) (t := range (N + 1)) (g := g)
    (fun q hq => mem_range.2 (Nat.lt_succ_of_le (hN q (hI.1 hq))))]
  refine sum_congr rfl fun k hk => ?_
  rw [← hI.2 k hk]
  rw [sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2]), sum_const, nsmul_eq_mul]

lemma sum_S (hN : ∀ q ∈ S, g q ≤ N) (φ : ℕ → ℚ) :
    ∑ q ∈ S, φ (g q) = ∑ k ∈ range (N + 1), (nk S g k : ℚ) * φ k := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range (N + 1)) (g := g)
    (fun q hq => mem_range.2 (Nat.lt_succ_of_le (hN q hq)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2]), sum_const, nsmul_eq_mul]
  rfl

/-! ## 对称性 -/

lemma g_swap {x a : β} (h : g a = g x) (w : β) : g (Equiv.swap x a w) = g w := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h, h1]
  · rw [← h, h2]
  · rfl

lemma image_swap_mem {x a : β} (hx : x ∈ S) (ha : a ∈ S) (h : g a = g x) {I : Finset β}
    (hI : I ∈ fam S g N τ) : I.image (Equiv.swap x a) ∈ fam S g N τ := by
  rw [mem_fam] at hI ⊢
  constructor
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ha
    · exact hx
    · exact hI.1 hw
  · intro k hk
    have : (I.image (Equiv.swap x a)).filter (fun q => g q = k) =
        (I.filter (fun q => g q = k)).image (Equiv.swap x a) := by
      ext z
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hg⟩
        exact ⟨w, ⟨hw, by rwa [g_swap h] at hg⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hg⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by rwa [g_swap h]⟩
    rw [this, card_image_of_injective _ (Equiv.injective _), hI.2 k hk]

lemma swap_count (Dset : Finset β) {x a : β} (hx : x ∈ S) (ha : a ∈ S) (h : g a = g x)
    (hxD : x ∉ Dset) (haD : a ∉ Dset) :
    ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card =
      ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ a ∈ I)).card := by
  set σ := Equiv.swap x a
  have hσσ : ∀ I : Finset β, (I.image σ).image σ = I := by
    intro I; rw [image_image]
    have : (σ ∘ σ) = id := by ext w; simp [σ]
    rw [this, image_id]
  have hdisj : ∀ I : Finset β, Disjoint I Dset → Disjoint (I.image σ) Dset := by
    intro I hI
    rw [disjoint_left] at hI ⊢
    intro z hz hzD
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    simp only [σ, Equiv.swap_apply_def] at hzD
    split_ifs at hzD
    · exact haD hzD
    · exact hxD hzD
    · exact hI hw hzD
  refine card_nbij' (fun I => I.image σ) (fun I => I.image σ) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [coe_filter, Set.mem_ofPred_eq] at hI ⊢
    refine ⟨image_swap_mem hx ha h hI.1, hdisj I hI.2.1, ?_⟩
    exact mem_image.2 ⟨x, hI.2.2, by simp [σ]⟩
  · intro I hI
    simp only [coe_filter, Set.mem_ofPred_eq] at hI ⊢
    refine ⟨image_swap_mem hx ha h hI.1, hdisj I hI.2.1, ?_⟩
    exact mem_image.2 ⟨a, hI.2.2, by simp [σ]⟩
  · intro I _; exact hσσ I
  · intro I _; exact hσσ I

lemma count_mem (hN : ∀ q ∈ S, g q ≤ N) (Dset : Finset β) {x : β} (hx : x ∈ S) (hxD : x ∉ Dset) :
    ((S.filter (fun q => g q = g x)) \ Dset).card *
        ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card =
      mk S g τ (g x) * ((fam S g N τ).filter (fun I => Disjoint I Dset)).card := by
  set A := (S.filter (fun q => g q = g x)) \ Dset
  set B := (fam S g N τ).filter (fun I => Disjoint I Dset)
  have hcount : ∀ a ∈ A, (B.filter (fun I => a ∈ I)).card =
      ((fam S g N τ).filter (fun I => Disjoint I Dset ∧ x ∈ I)).card := by
    intro a ha
    simp only [A, mem_sdiff, mem_filter] at ha
    rw [show B.filter (fun I => a ∈ I) = (fam S g N τ).filter (fun I => Disjoint I Dset ∧ a ∈ I) by
      simp [B, filter_filter]]
    exact (swap_count Dset hx ha.1.1 ha.1.2 hxD ha.2).symm
  have hsum := sum_card_inter hcount
  have hinter : ∀ I ∈ B, (A ∩ I).card = mk S g τ (g x) := by
    intro I hI
    simp only [B, mem_filter] at hI
    have hI' := (mem_fam.1 hI.1)
    have : A ∩ I = I.filter (fun q => g q = g x) := by
      ext z
      simp only [A, mem_inter, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨⟨⟨-, hg⟩, -⟩, hz⟩; exact ⟨hz, hg⟩
      · rintro ⟨hz, hg⟩
        exact ⟨⟨⟨hI'.1 hz, hg⟩, fun hzD => (disjoint_left.1 hI.2) hz hzD⟩, hz⟩
    rw [this]
    exact hI'.2 (g x) (mem_range.2 (Nat.lt_succ_of_le (hN x hx)))
  rw [sum_congr rfl hinter, sum_const, smul_eq_mul] at hsum
  rw [← hsum, mul_comm]

/-! ## 逐个去掉行时族的下界 -/

lemma disj_lower (hτ : 2000 ≤ τ) (hN : ∀ q ∈ S, g q ≤ N) :
    ∀ Dset : Finset β, Dset ⊆ S → Dset.card ≤ 5 →
      (649 / 1000 : ℚ) ^ Dset.card * (fam S g N τ).card ≤
        ((fam S g N τ).filter (fun I => Disjoint I Dset)).card := by
  intro Dset
  induction Dset using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert x D' hxD' ih =>
    intro hsub hcard
    rw [card_insert_of_notMem hxD'] at hcard ⊢
    have hxS : x ∈ S := hsub (mem_insert_self _ _)
    have ih' := ih ((subset_insert _ _).trans hsub) (by omega)
    set F' := (fam S g N τ).filter (fun I => Disjoint I D')
    have hsplit : (F'.filter (fun I => x ∈ I)).card + (F'.filter (fun I => x ∉ I)).card = F'.card :=
      card_filter_add_card_filter_not _
    have heq : (fam S g N τ).filter (fun I => Disjoint I (insert x D')) = F'.filter (fun I => x ∉ I) := by
      simp only [F', filter_filter, disjoint_insert_right]
      apply filter_congr; intro I _; tauto
    have hX : (F'.filter (fun I => x ∈ I)) = (fam S g N τ).filter (fun I => Disjoint I D' ∧ x ∈ I) := by
      simp [F', filter_filter]
    have hcm := count_mem (τ := τ) hN D' hxS hxD'
    rw [← hX] at hcm
    set Acard := ((S.filter (fun q => g q = g x)) \ D').card
    set X := (F'.filter (fun I => x ∈ I)).card
    -- |A| ≥ nk - 4 and |A| ≥ 1
    have hA1 : nk S g (g x) ≤ Acard + 4 := by
      have := card_sdiff_add_card_inter (S.filter (fun q => g q = g x)) D'
      have h2 : ((S.filter (fun q => g q = g x)) ∩ D').card ≤ D'.card := card_le_card inter_subset_right
      unfold nk; omega
    have hA2 : 1 ≤ Acard := by
      apply card_pos.2
      exact ⟨x, mem_sdiff.2 ⟨mem_filter.2 ⟨hxS, rfl⟩, hxD'⟩⟩
    have hXle : (X : ℚ) ≤ 351 / 1000 * F'.card := by
      have hcmq : (Acard : ℚ) * X = mk S g τ (g x) * F'.card := by exact_mod_cast hcm
      unfold mk at hcmq
      split_ifs at hcmq with hτk
      · have hmk := mk_le_q S g τ (g x)
        unfold mk at hmk; rw [if_pos hτk] at hmk
        have hA1q : (nk S g (g x) : ℚ) ≤ Acard + 4 := by exact_mod_cast hA1
        have hnk : (2000 : ℚ) ≤ nk S g (g x) := by exact_mod_cast hτ.trans hτk
        have hX0 : (0 : ℚ) ≤ X := by positivity
        have hF0 : (0 : ℚ) ≤ F'.card := by positivity
        nlinarith
      · simp at hcmq
        rcases hcmq with h | h
        · exfalso
          have h' : Acard = 0 := by exact_mod_cast h
          omega
        · have h' : (X : ℚ) = 0 := by exact_mod_cast h
          rw [h']; positivity
    rw [heq]
    have hsplitq : (X : ℚ) + (F'.filter (fun I => x ∉ I)).card = F'.card := by exact_mod_cast hsplit
    rw [pow_succ]
    have : (0 : ℚ) ≤ (649 / 1000 : ℚ) ^ D'.card * (fam S g N τ).card := by positivity
    nlinarith

/-! ## 主结论 -/

theorem exists_member (hτ : 2000 ≤ τ) (hN : ∀ q ∈ S, g q ≤ N) (U : Finset α) (Dp : α → Finset β)
    (hDp : ∀ p ∈ U, Dp p ⊆ S) :
    ∃ I ∈ fam S g N τ,
      2 * ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) ≤
        U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ) := by
  set F := fam S g N τ
  have hF : F.Nonempty := fam_nonempty
  have hFpos : (0 : ℚ) < F.card := by exact_mod_cast card_pos.2 hF
  -- 双重计数
  have hdc : ∑ I ∈ F, ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) =
      ∑ p ∈ U, ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ) := by
    simp only [card_filter]
    push_cast
    rw [sum_comm]
  -- 每列的界
  have hcol : ∀ p ∈ U, 2 * ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ) ≤
      (1 + 7 / 40 * (Dp p).card) * F.card := by
    intro p hp
    have hsplit : (F.filter (fun I => Disjoint I (Dp p))).card +
        (F.filter (fun I => ¬ Disjoint I (Dp p))).card = F.card :=
      card_filter_add_card_filter_not _
    have hsplitq : ((F.filter (fun I => Disjoint I (Dp p))).card : ℚ) +
        (F.filter (fun I => ¬ Disjoint I (Dp p))).card = F.card := by exact_mod_cast hsplit
    by_cases hd : (Dp p).card ≤ 5
    · have hl := disj_lower hτ hN (Dp p) (hDp p hp) hd
      have key : 2 * (1 - (649 / 1000 : ℚ) ^ (Dp p).card) ≤ 1 + 7 / 40 * (Dp p).card := by
        interval_cases (Dp p).card <;> norm_num
      have hF0 : (0 : ℚ) ≤ F.card := by positivity
      have := mul_le_mul_of_nonneg_right key hF0
      nlinarith
    · push Not at hd
      have hd' : (6 : ℚ) ≤ (Dp p).card := by exact_mod_cast hd
      have h0 : (0 : ℚ) ≤ (F.filter (fun I => Disjoint I (Dp p))).card := by positivity
      nlinarith
  have htot : 2 * ∑ I ∈ F, ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ) ≤
      (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) * F.card := by
    rw [hdc, mul_sum]
    calc ∑ p ∈ U, 2 * ((F.filter (fun I => ¬ Disjoint I (Dp p))).card : ℚ)
        ≤ ∑ p ∈ U, (1 + 7 / 40 * ((Dp p).card : ℚ)) * F.card := sum_le_sum hcol
      _ = (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) * F.card := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum]; simp
  obtain ⟨I, hI, hle⟩ := Pebbling.Sec56.exists_le_avg F hF
    (fun I => ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ))
  refine ⟨I, hI, ?_⟩
  have : (F.card : ℚ) * (2 * ((U.filter (fun p => ¬ Disjoint I (Dp p))).card : ℚ)) ≤
      F.card * (U.card + 7 / 40 * ∑ p ∈ U, ((Dp p).card : ℚ)) := by nlinarith
  exact le_of_mul_le_mul_left this hFpos

end Pebbling.Sec56.Strata
end


/- Ported from GrahamPebbling.Sec56.RowLemma -/
noncomputable section
/-!
# 第 5.1 节：选行引理 (6)

可以取 I ⊆ J、|I| ≤ c，使 3.999T − 3i − w₀ − (i − |U| + w₀)₊ ≥ E。

前两种情形（l ≤ c；l > c 且 E ≥ 10y）与原文相同。第三种情形（l > c 且 E < 10y）里，
原文从 R 中等可能取 0.35y 行并用逐行揭示的集中不等式；这里改为：把 k_q ≤ 10⁴ 的行按 k_q 分层，
在不小于 2000 行的每层里等量取 ⌊0.35·层大小⌋ 行，对所有这样的取法求平均（见 Strata.lean）。
这样 T 与 i 在族中是常数，只有 w₀ 随取法变化，平均数即可。k_q > 10⁴ 的行最后全部加回。
-/

open Finset

namespace Pebbling.Sec56

lemma c_q : (c : ℚ) = 36 * 10 ^ 18 := by norm_num [c]
lemma y_q : (y : ℚ) = 10 ^ 20 := by norm_num [y]

/-- 逐项不等式求和。 -/
lemma sum_bound (s : Finset ℕ) (A B C Dd : ℕ → ℚ) (a b cc dd e : ℚ)
    (h : ∀ k ∈ s, cc * C k - dd * Dd k - e ≤ a * A k - b * B k) :
    cc * ∑ k ∈ s, C k - dd * ∑ k ∈ s, Dd k - s.card * e ≤
      a * ∑ k ∈ s, A k - b * ∑ k ∈ s, B k := by
  have := sum_le_sum h
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
  linarith

namespace Data



variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 选行引理 (6)。 -/
theorem row_lemma : ∃ I ⊆ D.J, I.card ≤ c ∧ (D.E : ℚ) ≤ D.lhs6 I := by
  have hl : D.J.card ≤ y := D.card_J_le
  have hlq : (D.J.card : ℚ) ≤ 10 ^ 20 := by
    have : (D.J.card : ℚ) ≤ y := by exact_mod_cast hl
    rwa [y_q] at this
  have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
  have hK2 : 2 * (D.J.card : ℚ) ≤ D.Mk.card := by
    have := sum_le_sum (s := D.J) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two hq))
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hE := D.E_q
  by_cases hlc : D.J.card ≤ c
  · -- 情形一：l ≤ c，取全部 J
    refine ⟨D.J, subset_refl _, hlc, ?_⟩
    have h6 := D.lhs6_ge D.J
    rw [D.T_J] at h6
    rw [hE]; linarith
  push Not at hlc
  have hlcq : (36 * 10 ^ 18 : ℚ) < D.J.card := by rw [← c_q]; exact_mod_cast hlc
  by_cases hE10 : 10 * (10 ^ 20 : ℚ) ≤ D.E
  · -- 情形二：E ≥ 10y，取 k_q 最大的 c 行
    obtain ⟨I, hIJ, hIc, havg⟩ := exists_sub_avg_ge D.J (fun q => (D.kq q : ℚ)) hlc.le
    refine ⟨I, hIJ, hIc.le, ?_⟩
    have h6 := D.lhs6_ge I
    have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
    rw [hIc, c_q] at h6
    rw [c_q, ← hK, ← hT] at havg
    rw [hE] at hE10 ⊢
    set T := (D.T I : ℚ)
    set K := (D.Mk.card : ℚ)
    set l := (D.J.card : ℚ)
    have h1 : l * (T - 36 * 10 ^ 18) ≥ 36 * 10 ^ 18 * (K - l) := by nlinarith
    have hTc : 0 ≤ T - 36 * 10 ^ 18 := by
      by_contra hneg
      push Not at hneg
      have : l * (T - 36 * 10 ^ 18) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      nlinarith
    have h2 : 10 ^ 20 * (T - 36 * 10 ^ 18) ≥ l * (T - 36 * 10 ^ 18) :=
      mul_le_mul_of_nonneg_right hlq hTc
    have h3 : T - 36 * 10 ^ 18 ≥ 36 / 100 * (K - l) := by nlinarith
    linarith
  push Not at hE10
  -- 情形三：分层平均
  set S := D.J.filter (fun q => D.kq q ≤ 10 ^ 4) with hS
  set Bg := D.J.filter (fun q => ¬ D.kq q ≤ 10 ^ 4) with hBg
  have hSN : ∀ q ∈ S, D.kq q ≤ 10 ^ 4 := fun q hq => (mem_filter.1 hq).2
  have hSJ : S ⊆ D.J := filter_subset _ _
  have hBgJ : Bg ⊆ D.J := filter_subset _ _
  obtain ⟨Is, hIs, hw⟩ := Strata.exists_member (S := S) (g := D.kq) (N := 10 ^ 4) (τ := 2000) le_rfl hSN
    D.Us (fun p => S.filter (fun q => (q, p) ∈ D.Mk)) (fun p _ => filter_subset _ _)
  have hIsS : Is ⊆ S := (Strata.mem_fam.1 hIs).1
  have hw0 : D.w0 Is =
      (D.Us.filter (fun p => ¬ Disjoint Is (S.filter (fun q => (q, p) ∈ D.Mk)))).card := by
    unfold w0 W0; congr 1; apply filter_congr; intro p _
    rw [not_disjoint_iff]
    constructor
    · rintro ⟨q, hq, hm⟩; exact ⟨q, hq, mem_filter.2 ⟨hIsS hq, hm⟩⟩
    · rintro ⟨q, hq, hm⟩; exact ⟨q, hq, (mem_filter.1 hm).2⟩
  have hDsumN : ∑ p ∈ D.Us, (S.filter (fun q => (q, p) ∈ D.Mk)).card ≤ D.T S := by
    have e1 : ∑ p ∈ D.Us, (S.filter (fun q => (q, p) ∈ D.Mk)).card =
        ((S ×ˢ D.Us).filter (fun x => x ∈ D.Mk)).card := by
      simp only [card_filter]
      rw [sum_product]
      exact sum_comm
    rw [e1]
    apply card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hx2, (mem_product.1 hx1).1⟩
  have hDsum : ∑ p ∈ D.Us, ((S.filter (fun q => (q, p) ∈ D.Mk)).card : ℚ) ≤ D.T S := by
    exact_mod_cast hDsumN
  -- 族中 T 与 i 是常数
  have hTs : (D.T Is : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.mk S D.kq 2000 k : ℚ) * k := by
    rw [D.T_eq_sum]; push_cast
    exact Strata.sum_fam hSN hIs (fun k => (k : ℚ))
  have his : (Is.card : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.mk S D.kq 2000 k : ℚ) * 1 := by
    rw [card_eq_sum_ones]; push_cast
    exact Strata.sum_fam hSN hIs (fun _ => (1 : ℚ))
  have hKS : (D.T S : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.nk S D.kq k : ℚ) * k := by
    rw [D.T_eq_sum]; push_cast
    exact Strata.sum_S hSN (fun k => (k : ℚ))
  have hlS : (S.card : ℚ) = ∑ k ∈ range (10 ^ 4 + 1), (Strata.nk S D.kq k : ℚ) * 1 := by
    rw [card_eq_sum_ones]; push_cast
    exact Strata.sum_S hSN (fun _ => (1 : ℚ))
  have hnk01 : ∀ k, k < 2 → Strata.nk S D.kq k = 0 := by
    intro k hk
    unfold Strata.nk
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq h
    have := D.kq_two (hSJ hq)
    omega
  have hmk01 : ∀ k, k < 2 → Strata.mk S D.kq 2000 k = 0 := by
    intro k hk
    have := Strata.mk_le S D.kq 2000 k
    rw [hnk01 k hk] at this; omega
  -- 逐层的两条不等式
  have hG1 : 35 / 100 * (2999 / 1000) * (D.T S : ℚ) - 35 / 100 * 3 * S.card - 10001 * (701 * 30000) ≤
      2999 / 1000 * (D.T Is : ℚ) - 3 * Is.card := by
    rw [hTs, his, hKS, hlS]
    have := sum_bound (range (10 ^ 4 + 1))
      (fun k => (Strata.mk S D.kq 2000 k : ℚ) * k) (fun k => (Strata.mk S D.kq 2000 k : ℚ) * 1)
      (fun k => (Strata.nk S D.kq k : ℚ) * k) (fun k => (Strata.nk S D.kq k : ℚ) * 1)
      (2999 / 1000) 3 (35 / 100 * (2999 / 1000)) (35 / 100 * 3) (701 * 30000) ?_
    · simpa using this
    intro k hk
    have hk' : k ≤ 10 ^ 4 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    by_cases h2 : k < 2
    · rw [hnk01 k h2, hmk01 k h2]; norm_num
    push Not at h2
    have hmk := Strata.mk_ge_q S D.kq 2000 k
    have hkq : (2 : ℚ) ≤ k := by exact_mod_cast h2
    have hkq' : (k : ℚ) ≤ 10 ^ 4 := by exact_mod_cast hk'
    have hck0 : (0 : ℚ) ≤ 2999 / 1000 * k - 3 := by linarith
    have hck1 : 2999 / 1000 * (k : ℚ) - 3 ≤ 30000 := by linarith
    have := mul_le_mul_of_nonneg_right hmk hck0
    push_cast at this
    nlinarith
  have hG2 : 35 / 100 * (3999 / 1000) * (D.T S : ℚ) - 35 / 100 * 4 * S.card - 10001 * (701 * 40000) ≤
      3999 / 1000 * (D.T Is : ℚ) - 4 * Is.card := by
    rw [hTs, his, hKS, hlS]
    have := sum_bound (range (10 ^ 4 + 1))
      (fun k => (Strata.mk S D.kq 2000 k : ℚ) * k) (fun k => (Strata.mk S D.kq 2000 k : ℚ) * 1)
      (fun k => (Strata.nk S D.kq k : ℚ) * k) (fun k => (Strata.nk S D.kq k : ℚ) * 1)
      (3999 / 1000) 4 (35 / 100 * (3999 / 1000)) (35 / 100 * 4) (701 * 40000) ?_
    · simpa using this
    intro k hk
    have hk' : k ≤ 10 ^ 4 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    by_cases h2 : k < 2
    · rw [hnk01 k h2, hmk01 k h2]; norm_num
    push Not at h2
    have hmk := Strata.mk_ge_q S D.kq 2000 k
    have hkq : (2 : ℚ) ≤ k := by exact_mod_cast h2
    have hkq' : (k : ℚ) ≤ 10 ^ 4 := by exact_mod_cast hk'
    have hck0 : (0 : ℚ) ≤ 3999 / 1000 * k - 4 := by linarith
    have hck1 : 3999 / 1000 * (k : ℚ) - 4 ≤ 40000 := by linarith
    have := mul_le_mul_of_nonneg_right hmk hck0
    push_cast at this
    nlinarith
  have hisle : (Is.card : ℚ) ≤ 35 / 100 * S.card := by
    rw [his, hlS, mul_sum]
    apply sum_le_sum; intro k _
    have := Strata.mk_le_q S D.kq 2000 k
    linarith
  -- S 与 Bg 的计数
  have hSB : S.card + Bg.card = D.J.card := card_filter_add_card_filter_not _
  have hSBsum : ∑ q ∈ S, (D.kq q : ℚ) + ∑ q ∈ Bg, (D.kq q : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) :=
    sum_filter_add_sum_filter_not _ _ _
  have hTSq : (D.T S : ℚ) = ∑ q ∈ S, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum S
  have hBgk : (10001 : ℚ) * Bg.card ≤ ∑ q ∈ Bg, (D.kq q : ℚ) := by
    have := sum_le_sum (s := Bg) (fun q hq =>
      (show (10001 : ℚ) ≤ D.kq q by
        have := (mem_filter.1 hq).2; push Not at this; exact_mod_cast this))
    rw [sum_const, nsmul_eq_mul] at this; linarith
  have hKS2 : 2 * (S.card : ℚ) ≤ D.T S := by
    have := sum_le_sum (s := S) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two (hSJ hq)))
    rw [sum_const, nsmul_eq_mul] at this
    rw [hTSq]; linarith
  have hSBq : (S.card : ℚ) + Bg.card = D.J.card := by exact_mod_cast hSB
  have hBgsmall : (10001 : ℚ) * Bg.card ≤ 11 * 10 ^ 20 := by
    have hE10' : (D.Mk.card : ℚ) - D.J.card < 10 * 10 ^ 20 := by rw [← hE]; exact hE10
    have : (0 : ℚ) ≤ ∑ q ∈ S, (D.kq q : ℚ) := sum_nonneg (fun q _ => Nat.cast_nonneg _)
    linarith
  have hlS35 : (35 * 10 ^ 18 : ℚ) ≤ S.card := by
    linarith
  -- I_s 满足 (6)，右端换成 E_S
  have hESle : (D.T S : ℚ) - S.card ≤ D.lhs6 Is := by
    have hw0q : 2 * (D.w0 Is : ℚ) ≤ D.Us.card + 7 / 40 * D.T S := by
      rw [hw0]; linarith
    have hwT : (D.w0 Is : ℚ) ≤ D.T Is := by exact_mod_cast D.w0_le_T Is
    unfold lhs6
    have hmax : max 0 ((Is.card : ℚ) - D.Us.card + D.w0 Is) ≤
        3999 / 1000 * (D.T Is : ℚ) - 3 * Is.card - D.w0 Is - (D.T S - S.card) := by
      apply max_le
      · linarith
      · linarith
    linarith
  -- 加回 k_q > 10⁴ 的行
  have hdisj : Disjoint Is Bg :=
    disjoint_left.2 fun q hq hqB => (mem_filter.1 hqB).2 (mem_filter.1 (hIsS hq)).2
  refine ⟨Is ∪ Bg, union_subset (hIsS.trans hSJ) hBgJ, ?_, ?_⟩
  · have h1 : ((Is ∪ Bg).card : ℚ) ≤ Is.card + Bg.card := by exact_mod_cast card_union_le Is Bg
    have hSy : (S.card : ℚ) ≤ 10 ^ 20 := by linarith
    have : ((Is ∪ Bg).card : ℚ) ≤ 36 * 10 ^ 18 := by
      linarith
    rw [← c_q] at this
    exact_mod_cast this
  · have hu := D.lhs6_union Bg hdisj
    have hBgsum : ∑ q ∈ Bg, ((D.kq q : ℚ) - 1) ≤ ∑ q ∈ Bg, (1999 / 1000 * (D.kq q : ℚ) - 4) := by
      apply sum_le_sum; intro q hq
      have : (10001 : ℚ) ≤ D.kq q := by
        have := (mem_filter.1 hq).2; push Not at this; exact_mod_cast this
      linarith
    have hBgE : ∑ q ∈ Bg, ((D.kq q : ℚ) - 1) = ∑ q ∈ Bg, (D.kq q : ℚ) - Bg.card := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [hE, hK]
    linarith

end Data
end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Build -/
noncomputable section
/-!
# 门的通用构造

A = ((X ∪ V) \ Rem) ∪ Wb，其中 Wb = Extra ∪ (U ∩ {p*})，Extra ⊆ U 为并入的空列，
Rem ⊆ X ∪ V 为去掉的非空列（不含 p*）。把 Good 归结为关于基数的数值条件。
-/

open Finset

namespace Pebbling.Sec56

lemma le_r1 {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 29 + 10 ^ 20 - 21) : k ≤ r - 1 := by
  have hr : ((r - 1 : ℕ) : ℚ) = 10 ^ 29 + 10 ^ 20 - 21 := by norm_num [r, n, b, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_half {k : ℕ} (h : (k : ℚ) ≤ 5 * 10 ^ 28 - 11) : k ≤ (n - m - 1) / 2 := by
  have hr : (((n - m - 1) / 2 : ℕ) : ℚ) = 5 * 10 ^ 28 - 11 := by norm_num [n, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_c {k : ℕ} (h : (k : ℚ) ≤ 36 * 10 ^ 18) : k ≤ c := by
  rw [← c_q] at h; exact_mod_cast h

lemma le_c' {k : ℕ} (h : (k : ℚ) ≤ 64 * 10 ^ 18 - 21) : k ≤ c' := by
  have hr : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_n {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 29) : k ≤ n := by
  have hr : ((n : ℕ) : ℚ) = 10 ^ 29 := by norm_num [n, y]
  rw [← hr] at h; exact_mod_cast h

lemma le_bt {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 20 - 10) : k ≤ b + t := by
  have hr : ((b + t : ℕ) : ℚ) = 10 ^ 20 - 10 := by norm_num [b, t, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma ym_le {k : ℕ} (h : 10 ^ 20 + 20 ≤ (k : ℚ)) : y + m ≤ k := by
  have hr : ((y + m : ℕ) : ℚ) = 10 ^ 20 + 20 := by norm_num [y, m]
  rw [← hr] at h; exact_mod_cast h

lemma n_q : (n : ℚ) = 10 ^ 29 := by norm_num [n, y]
lemma m_q : (m : ℚ) = 20 := by norm_num [m]
lemma t_q : (t : ℚ) = 10 := by norm_num [t]

namespace Data



variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

lemma XV_sub_P : D.Xs ∪ D.Vs ⊆ D.P := union_subset D.Xs_sub D.Vs_sub

lemma Us_sub_P : D.Us ⊆ D.P := sdiff_subset

lemma disj_Us_XV : Disjoint D.Us (D.Xs ∪ D.Vs) := sdiff_disjoint

lemma card_XVU : D.Xs.card + D.Vs.card + D.Us.card = n := by
  have h1 : D.P = (D.Xs ∪ D.Vs) ∪ D.Us := by
    unfold Us; rw [union_sdiff_of_subset D.XV_sub_P]
  rw [← D.card_P, h1, card_union_of_disjoint D.disj_Us_XV.symm, card_union_of_disjoint D.XV_disj]

lemma card_XVU_q : (D.Xs.card : ℚ) + D.Vs.card + D.Us.card = 10 ^ 29 := by
  rw [← n_q]; exact_mod_cast D.card_XVU

lemma mem_P_cases {p : α} (hp : p ∈ D.P) : p ∈ D.Xs ∪ D.Vs ∨ p ∈ D.Us := by
  by_cases h : p ∈ D.Xs ∪ D.Vs
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.2 ⟨hp, h⟩)

lemma card_H2_J : D.H2.card + D.J.card ≤ y := by
  rw [← card_union_of_disjoint D.H2_J, ← D.card_R]
  exact card_le_card (union_subset D.H2_sub D.J_sub)

lemma card_H2_J_q : (D.H2.card : ℚ) + D.J.card ≤ 10 ^ 20 := by
  rw [← y_q]; exact_mod_cast D.card_H2_J

lemma card_le_y {I : Finset β} (h : I ⊆ D.R) : (I.card : ℚ) ≤ 10 ^ 20 := by
  rw [← y_q, ← D.card_R]; exact_mod_cast card_le_card h

lemma Mk_snd_mem {x : β × α} (hx : x ∈ D.Mk) : x.2 ∈ D.P := (mem_product.1 (D.Mk_sub hx)).2
lemma Mk_fst_mem {x : β × α} (hx : x ∈ D.Mk) : x.1 ∈ D.J := (mem_product.1 (D.Mk_sub hx)).1

def Wb (Extra : Finset α) : Finset α := Extra ∪ D.Us.filter (fun p => p = D.pstar)

def buildA (Extra Rem : Finset α) : Finset α := ((D.Xs ∪ D.Vs) \ Rem) ∪ D.Wb Extra

lemma card_Wb_le (Extra : Finset α) : (D.Wb Extra).card ≤ Extra.card + 1 := by
  unfold Wb
  have : (D.Us.filter (fun p => p = D.pstar)).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  exact (card_union_le _ _).trans (by omega)

variable {D}

lemma Wb_sub_Us {Extra : Finset α} (hEx : Extra ⊆ D.Us) : D.Wb Extra ⊆ D.Us :=
  union_subset hEx (filter_subset _ _)

lemma buildA_sub_P {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) : D.buildA Extra Rem ⊆ D.P :=
  union_subset (sdiff_subset.trans D.XV_sub_P) ((Wb_sub_Us hEx).trans D.Us_sub_P)

lemma mem_buildA {Extra Rem : Finset α} {p : α} (hp : p ∈ D.P) (hpR : p ∉ Rem)
    (hpE : p ∈ D.Us → p ∈ Extra) : p ∈ D.buildA Extra Rem := by
  rcases D.mem_P_cases hp with h | h
  · exact mem_union_left _ (mem_sdiff.2 ⟨h, hpR⟩)
  · exact mem_union_right _ (mem_union_left _ (hpE h))

lemma pstar_mem_buildA {Extra Rem : Finset α} (hps : D.pstar ∉ Rem) : D.pstar ∈ D.buildA Extra Rem := by
  rcases D.mem_P_cases D.pstar_mem with h | h
  · exact mem_union_left _ (mem_sdiff.2 ⟨h, hps⟩)
  · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h, rfl⟩))

lemma disj_XV_Wb {Extra : Finset α} (hEx : Extra ⊆ D.Us) {p : α} (hp : p ∈ D.Xs ∪ D.Vs) :
    p ∉ D.Wb Extra := fun h => (disjoint_left.1 D.disj_Us_XV) (Wb_sub_Us hEx h) hp

lemma Xs_sdiff_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.Xs \ D.buildA Extra Rem = Rem ∩ D.Xs := by
  ext p
  simp only [mem_sdiff, mem_inter, buildA, mem_union]
  constructor
  · rintro ⟨hX, hA⟩
    refine ⟨?_, hX⟩
    by_contra hR
    exact hA (Or.inl ⟨Or.inl hX, hR⟩)
  · rintro ⟨hR, hX⟩
    refine ⟨hX, ?_⟩
    rintro (⟨-, hR'⟩ | hW)
    · exact hR' hR
    · exact disj_XV_Wb hEx (mem_union_left _ hX) hW

lemma Vs_sdiff_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.Vs \ D.buildA Extra Rem = Rem ∩ D.Vs := by
  ext p
  simp only [mem_sdiff, mem_inter, buildA, mem_union]
  constructor
  · rintro ⟨hV, hA⟩
    refine ⟨?_, hV⟩
    by_contra hR
    exact hA (Or.inl ⟨Or.inr hV, hR⟩)
  · rintro ⟨hR, hV⟩
    refine ⟨hV, ?_⟩
    rintro (⟨-, hR'⟩ | hW)
    · exact hR' hR
    · exact disj_XV_Wb hEx (mem_union_right _ hV) hW

lemma buildA_inter_Us {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.buildA Extra Rem ∩ D.Us = D.Wb Extra := by
  ext p
  simp only [mem_inter, buildA, mem_union, mem_sdiff]
  constructor
  · rintro ⟨(⟨hXV, -⟩ | hW), hU⟩
    · exact absurd (mem_union.2 hXV) ((disjoint_left.1 D.disj_Us_XV) hU)
    · exact hW
  · intro hW
    exact ⟨Or.inr hW, Wb_sub_Us hEx hW⟩

lemma card_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) (hRem : Rem ⊆ D.Xs ∪ D.Vs) :
    (D.buildA Extra Rem).card + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
  unfold buildA
  have hd : Disjoint ((D.Xs ∪ D.Vs) \ Rem) (D.Wb Extra) :=
    disjoint_left.2 fun p hp => disj_XV_Wb hEx (mem_sdiff.1 hp).1
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hRem, card_union_of_disjoint D.XV_disj]
  have := card_le_card hRem
  rw [card_union_of_disjoint D.XV_disj] at this
  omega

variable (D)

/-- κ = #{(q,p) ∈ Mk : q ∈ I, p ∈ A} -/
def kap (A : Finset α) (I : Finset β) : ℕ := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ A)).card

/-- I 中的行在列 p 上的标记数 -/
def colcnt (I : Finset β) (p : α) : ℕ := ((D.marksIn I).filter (fun x => x.2 = p)).card

lemma sum_fiber_snd (s : Finset (β × α)) (C : Finset α) :
    ∑ p ∈ C, (s.filter (fun x => x.2 = p)).card = (s.filter (fun x => x.2 ∈ C)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := s.filter (fun x => x.2 ∈ C)) (t := C)
    (by intro x hx; simp only [mem_coe, coe_filter, Set.mem_ofPred_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun p hp => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_fiber_fst (s : Finset (β × α)) (C : Finset β) :
    ∑ q ∈ C, (s.filter (fun x => x.1 = q)).card = (s.filter (fun x => x.1 ∈ C)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := s.filter (fun x => x.1 ∈ C)) (t := C)
    (by intro x hx; simp only [mem_coe, coe_filter, Set.mem_ofPred_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun p hp => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_colcnt_le (I : Finset β) (C : Finset α) : ∑ p ∈ C, D.colcnt I p ≤ D.T I := by
  unfold colcnt T
  rw [sum_fiber_snd]
  exact card_filter_le _ _

lemma T_le_kap {I : Finset β} {Extra Rem : Finset α} (hEx : D.W0 I ⊆ Extra) :
    D.T I ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, D.colcnt I p := by
  unfold T kap colcnt
  rw [sum_fiber_snd]
  calc (D.marksIn I).card ≤ ((D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ D.buildA Extra Rem)) ∪
        (D.marksIn I).filter (fun x => x.2 ∈ Rem)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
        by_cases hR : x.2 ∈ Rem
        · exact mem_union_right _ (mem_filter.2 ⟨hx, hR⟩)
        · refine mem_union_left _ (mem_filter.2 ⟨hxM, hxI, ?_⟩)
          refine mem_buildA (D.Mk_snd_mem hxM) hR (fun hU => hEx ?_)
          exact mem_filter.2 ⟨hU, x.1, hxI, hxM⟩
    _ ≤ _ := card_union_le _ _

lemma kap_mono {A A' : Finset α} {I I' : Finset β} (hA : A ⊆ A') (hI : I ⊆ I') :
    D.kap A I ≤ D.kap A' I' := by
  apply card_le_card
  intro x hx
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h1, hI h2, hA h3⟩

/-- 把 Good 归结为数值条件（(5) 用 ℚ 写）。 -/
lemma good_of_build {I : Finset β} {Extra Rem Don : Finset α} {DR : Finset β}
    (hI : I ⊆ D.R) (hEx : Extra ⊆ D.Us) (hRem : Rem ⊆ D.Xs ∪ D.Vs) (hps : D.pstar ∉ Rem)
    (hDon : Don ⊆ Rem ∩ D.Xs) (hDR : DR ⊆ D.H2 \ I) (hDRc : DR.card = Don.card)
    (h1 : (D.buildA Extra Rem).card + 3 * I.card ≤ r - 1)
    (h2 : 5 * y ≤ D.Z0 ∨ y + m ≤ (D.buildA Extra Rem).card)
    (h3 : (I.card ≤ c ∧ (D.buildA Extra Rem).card + I.card + t ≤ n) ∨
      ((D.buildA Extra Rem).card ≤ (n - m - 1) / 2 ∧
        (I.card ≤ c' ∨ (D.buildA Extra Rem).card + I.card ≤ b + t)))
    (h5 : (D.H2.card : ℚ) + D.E ≤
      (m : ℚ) - 2 + 2 * D.Vs.card + Don.card - ((Rem ∩ D.Xs).card - Don.card)
        - 4 * (Rem ∩ D.Vs).card + 4 * (I ∩ D.H2).card + 4 * D.kap (D.buildA Extra Rem) I
        - 3 * I.card - (D.Wb Extra).card) :
    D.Good (D.buildA Extra Rem) I Don DR := by
  refine ⟨buildA_sub_P hEx, hI, pstar_mem_buildA hps, ?_, hDR, hDRc, h1, h2, h3, ?_⟩
  · rw [Xs_sdiff_buildA hEx]; exact hDon
  · rw [Xs_sdiff_buildA hEx, Vs_sdiff_buildA hEx, buildA_inter_Us hEx]
    have hsd : ((Rem ∩ D.Xs) \ Don).card + Don.card = (Rem ∩ D.Xs).card :=
      card_sdiff_add_card_eq_card hDon
    have h5' : ((D.H2.card : ℤ) : ℚ) + ((D.E : ℤ) : ℚ) ≤
        (((m : ℤ) - 2 + 2 * D.Vs.card + Don.card - ((Rem ∩ D.Xs) \ Don).card
          - 4 * (Rem ∩ D.Vs).card + 4 * (I ∩ D.H2).card
          + 4 * (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ D.buildA Extra Rem)).card
          - 3 * I.card - (D.Wb Extra).card : ℤ) : ℚ) := by
      have hsdq : (((Rem ∩ D.Xs) \ Don).card : ℚ) = (Rem ∩ D.Xs).card - Don.card := by
        rw [← hsd]; push_cast; ring
      push_cast
      rw [hsdq]
      unfold kap at h5
      linarith
    exact_mod_cast h5'

end Data
end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Sec5 -/
noncomputable section
/-!
# 第 5 节：普通位置或有标记位置很多（max(X, V) ≥ 10⁴ y），用第一类门。
-/

open Finset

namespace Pebbling.Sec56
namespace Data



variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

theorem sec5 (hXV : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card) :
    ∃ A I Don DR, D.Good A I Don DR := by
  obtain ⟨I, hIJ, hIc, h6⟩ := D.row_lemma
  have hIR : I ⊆ D.R := hIJ.trans D.J_sub
  set Extra := D.W0 I with hExtra
  have hExU : Extra ⊆ D.Us := D.W0_sub_Us I
  have hWb : (D.Wb Extra).card ≤ D.w0 I + 1 := D.card_Wb_le Extra
  have hWbU : (D.Wb Extra).card ≤ D.Us.card := card_le_card (Wb_sub_Us hExU)
  have hXVU := D.card_XVU
  have hXVUq := D.card_XVU_q
  set q0 : ℕ := D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t - n with hq0
  have hq0le : q0 ≤ I.card + t := by omega
  set M := max 0 ((I.card : ℚ) - D.Us.card + D.w0 I) with hMdef
  have hM0 : (0 : ℚ) ≤ M := le_max_left _ _
  have hMr : (I.card : ℚ) - D.Us.card + D.w0 I ≤ M := le_max_right _ _
  have hwU : (D.w0 I : ℚ) ≤ D.Us.card := by exact_mod_cast D.w0_le_U I
  have hwT : (D.w0 I : ℚ) ≤ D.T I := by exact_mod_cast D.w0_le_T I
  have hMi : M ≤ I.card := max_le (Nat.cast_nonneg _) (by linarith)
  have hWbq : ((D.Wb Extra).card : ℚ) ≤ D.w0 I + 1 := by exact_mod_cast hWb
  have hq0M : (q0 : ℚ) ≤ 10 + 1 + M := by
    rcases Nat.le_total (D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t) n with h | h
    · have : q0 = 0 := Nat.sub_eq_zero_of_le h
      rw [this]; push_cast; linarith
    · have : (q0 : ℚ) = D.Xs.card + D.Vs.card + (D.Wb Extra).card + I.card + t - n := by
        rw [hq0, Nat.cast_sub h]; push_cast; ring
      rw [this, n_q, t_q]; linarith
  have hIcq : (I.card : ℚ) ≤ 36 * 10 ^ 18 := by rw [← c_q]; exact_mod_cast hIc
  have hq0q : (q0 : ℚ) ≤ 36 * 10 ^ 18 + 10 := by
    have : (q0 : ℚ) ≤ I.card + t := by exact_mod_cast hq0le
    rw [t_q] at this; linarith
  have hH2q : (D.H2.card : ℚ) ≤ 10 ^ 20 := by
    have := D.card_H2_J_q
    have : (0 : ℚ) ≤ D.J.card := Nat.cast_nonneg _
    linarith
  have hE := h6
  unfold lhs6 at hE
  rw [← hMdef] at hE
  have hT0 : (0 : ℚ) ≤ D.T I := Nat.cast_nonneg _
  rcases hXV with hX | hV
  · -- 普通位置很多：去掉 max(h, q0) 个普通位置，其中 h 个捐给双石行
    have hXq : (10 ^ 24 : ℚ) ≤ D.Xs.card := by
      have : ((10 ^ 4 * y : ℕ) : ℚ) ≤ D.Xs.card := by exact_mod_cast hX
      rw [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this; exact this
    set cand := D.Xs.erase D.pstar with hcand
    have hcandq : (10 ^ 24 : ℚ) - 1 ≤ cand.card := by
      have h1 : D.Xs.card - 1 ≤ cand.card := pred_card_le_card_erase
      have h2 : D.Xs.card ≤ cand.card + 1 := by omega
      have : (D.Xs.card : ℚ) ≤ cand.card + 1 := by exact_mod_cast h2
      linarith
    set rem := max D.H2.card q0 with hrem
    have hremq : (rem : ℚ) ≤ 10 ^ 20 := by
      rw [hrem, Nat.cast_max]; exact max_le hH2q (by linarith)
    have hremh : (rem : ℚ) ≤ D.H2.card + q0 := by
      rw [hrem, Nat.cast_max]
      exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hrem_le : rem ≤ cand.card := by
      have : (rem : ℚ) ≤ cand.card := by linarith
      exact_mod_cast this
    obtain ⟨Rem, hRemc, hRemcard, hRemavg⟩ :=
      exists_sub_avg_le cand (fun p => (D.colcnt I p : ℚ)) hrem_le
    have hRemX : Rem ⊆ D.Xs := hRemc.trans (erase_subset _ _)
    have hRemXV : Rem ⊆ D.Xs ∪ D.Vs := hRemX.trans subset_union_left
    have hpsR : D.pstar ∉ Rem := fun h => notMem_erase D.pstar D.Xs (hRemc h)
    have hH2rem : D.H2.card ≤ Rem.card := hRemcard ▸ le_max_left _ _
    obtain ⟨Don, hDonR, hDoncard⟩ := exists_subset_card_eq hH2rem
    have hcardA := card_buildA (Rem := Rem) hExU hRemXV
    have hq0rem : q0 ≤ Rem.card := hRemcard ▸ le_max_right _ _
    refine ⟨D.buildA Extra Rem, I, Don, D.H2, ?_⟩
    apply D.good_of_build hIR hExU hRemXV hpsR
    · intro p hp; exact mem_inter.2 ⟨hDonR hp, hRemX (hDonR hp)⟩
    · intro q hq; exact mem_sdiff.2 ⟨hq, fun hqI => disjoint_left.1 D.H2_J hq (hIJ hqI)⟩
    · exact hDoncard.symm
    · apply le_r1
      have h1 : (D.buildA Extra Rem).card + I.card + t ≤ n := by omega
      have h1q : ((D.buildA Extra Rem).card : ℚ) + I.card + t ≤ n := by exact_mod_cast h1
      rw [n_q, t_q] at h1q
      push_cast; linarith
    · right; apply ym_le
      have : ((D.buildA Extra Rem).card : ℚ) + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
        exact_mod_cast hcardA
      rw [hRemcard] at this
      have : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      linarith
    · left; exact ⟨hIc, by omega⟩
    · -- (5)
      have hRX : (Rem ∩ D.Xs).card = rem := by rw [inter_eq_left.2 hRemX, hRemcard]
      have hRV : (Rem ∩ D.Vs).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hRemX D.XV_disj)
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := Rem) subset_rfl
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, (D.colcnt I p : ℚ) := by
        exact_mod_cast hkap
      have hcandsum : ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ D.T I := by
        exact_mod_cast D.sum_colcnt_le I cand
      have hR0 : (0 : ℚ) ≤ ∑ p ∈ Rem, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hC0 : (0 : ℚ) ≤ ∑ p ∈ cand, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hp1 := mul_le_mul_of_nonneg_right hcandq hR0
      have hp2 : (rem : ℚ) * ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ 10 ^ 20 * D.T I :=
        mul_le_mul hremq hcandsum hC0 (by norm_num)
      have hsmall : 4 * ∑ p ∈ Rem, (D.colcnt I p : ℚ) ≤ 1 / 1000 * D.T I := by linarith
      rw [hRX, hRV, hIH, hDoncard, m_q]
      push_cast
      have : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
      linarith
  · -- 有标记位置很多：去掉 q0 个有标记位置
    have hVq : (10 ^ 24 : ℚ) ≤ D.Vs.card := by
      have : ((10 ^ 4 * y : ℕ) : ℚ) ≤ D.Vs.card := by exact_mod_cast hV
      rw [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this; exact this
    set cand := D.Vs.erase D.pstar with hcand
    have hcandq : (10 ^ 24 : ℚ) - 1 ≤ cand.card := by
      have h1 : D.Vs.card - 1 ≤ cand.card := pred_card_le_card_erase
      have h2 : D.Vs.card ≤ cand.card + 1 := by omega
      have : (D.Vs.card : ℚ) ≤ cand.card + 1 := by exact_mod_cast h2
      linarith
    have hrem_le : q0 ≤ cand.card := by
      have : (q0 : ℚ) ≤ cand.card := by linarith
      exact_mod_cast this
    obtain ⟨Rem, hRemc, hRemcard, hRemavg⟩ :=
      exists_sub_avg_le cand (fun p => (D.colcnt I p : ℚ)) hrem_le
    have hRemV : Rem ⊆ D.Vs := hRemc.trans (erase_subset _ _)
    have hRemXV : Rem ⊆ D.Xs ∪ D.Vs := hRemV.trans subset_union_right
    have hpsR : D.pstar ∉ Rem := fun h => notMem_erase D.pstar D.Vs (hRemc h)
    have hcardA := card_buildA (Rem := Rem) hExU hRemXV
    refine ⟨D.buildA Extra Rem, I, ∅, ∅, ?_⟩
    apply D.good_of_build hIR hExU hRemXV hpsR
    · exact empty_subset _
    · exact empty_subset _
    · rfl
    · apply le_r1
      have h1 : (D.buildA Extra Rem).card + I.card + t ≤ n := by omega
      have h1q : ((D.buildA Extra Rem).card : ℚ) + I.card + t ≤ n := by exact_mod_cast h1
      rw [n_q, t_q] at h1q
      push_cast; linarith
    · right; apply ym_le
      have : ((D.buildA Extra Rem).card : ℚ) + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
        exact_mod_cast hcardA
      rw [hRemcard] at this
      have : (0 : ℚ) ≤ D.Xs.card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      linarith
    · left; exact ⟨hIc, by omega⟩
    · -- (5)
      have hRX : (Rem ∩ D.Xs).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hRemV D.XV_disj.symm)
      have hRV : (Rem ∩ D.Vs).card = q0 := by rw [inter_eq_left.2 hRemV, hRemcard]
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := Rem) subset_rfl
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, (D.colcnt I p : ℚ) := by
        exact_mod_cast hkap
      have hcandsum : ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ D.T I := by
        exact_mod_cast D.sum_colcnt_le I cand
      have hR0 : (0 : ℚ) ≤ ∑ p ∈ Rem, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hC0 : (0 : ℚ) ≤ ∑ p ∈ cand, (D.colcnt I p : ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hq0y : (q0 : ℚ) ≤ 10 ^ 20 := by linarith
      have hp1 := mul_le_mul_of_nonneg_right hcandq hR0
      have hp2 : (q0 : ℚ) * ∑ p ∈ cand, (D.colcnt I p : ℚ) ≤ 10 ^ 20 * D.T I :=
        mul_le_mul hq0y hcandsum hC0 (by norm_num)
      have hsmall : 4 * ∑ p ∈ Rem, (D.colcnt I p : ℚ) ≤ 1 / 1000 * D.T I := by linarith
      rw [hRX, hRV, hIH, m_q]
      push_cast
      linarith

end Data
end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Sec6 -/
noncomputable section
/-!
# 第 6 节：普通位置和有标记位置都少（X, V < 10⁴ y），且 Z₀ ≥ 5y，用第二类门。
-/

open Finset

namespace Pebbling.Sec56
namespace Data



variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 不去掉任何非空列、不捐、|I| ≤ c' 的第二类门。 -/
lemma good_simple {I : Finset β} {Extra : Finset α} (hI : I ⊆ D.R) (hEx : Extra ⊆ D.Us)
    (hZ : 5 * y ≤ D.Z0) (hi : (I.card : ℚ) ≤ 64 * 10 ^ 18 - 21)
    (ha : (D.Xs.card : ℚ) + D.Vs.card + (D.Wb Extra).card ≤ 5 * 10 ^ 28 - 11)
    (h5 : (D.H2.card : ℚ) + D.E ≤ 18 + 2 * D.Vs.card + 4 * (I ∩ D.H2).card
      + 4 * D.kap (D.buildA Extra ∅) I - 3 * I.card - (D.Wb Extra).card) :
    D.Good (D.buildA Extra ∅) I ∅ ∅ := by
  have hcardA := card_buildA (Rem := ∅) hEx (empty_subset _)
  rw [card_empty, add_zero] at hcardA
  have haq : ((D.buildA Extra ∅).card : ℚ) = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
    exact_mod_cast hcardA
  apply D.good_of_build hI hEx (empty_subset _) (notMem_empty _) (empty_subset _) (empty_subset _) rfl
  · apply le_r1; push_cast; linarith
  · left; exact hZ
  · right; exact ⟨le_half (by linarith), Or.inl (le_c' hi)⟩
  · simp only [empty_inter, card_empty, Nat.cast_zero, m_q]
    linarith

theorem sec6 (hX : D.Xs.card < 10 ^ 4 * y) (hV : D.Vs.card < 10 ^ 4 * y) (hZ : 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR := by
  have hXq : (D.Xs.card : ℚ) < 10 ^ 24 := by
    have : (D.Xs.card : ℚ) < ((10 ^ 4 * y : ℕ) : ℚ) := by exact_mod_cast hX
    rwa [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this
  have hVq : (D.Vs.card : ℚ) < 10 ^ 24 := by
    have : (D.Vs.card : ℚ) < ((10 ^ 4 * y : ℕ) : ℚ) := by exact_mod_cast hV
    rwa [show ((10 ^ 4 * y : ℕ) : ℚ) = 10 ^ 24 by norm_num [y]] at this
  have hX0 : (0 : ℚ) ≤ D.Xs.card := Nat.cast_nonneg _
  have hV0 : (0 : ℚ) ≤ D.Vs.card := Nat.cast_nonneg _
  have hHJ := D.card_H2_J_q
  have hH0 : (0 : ℚ) ≤ D.H2.card := Nat.cast_nonneg _
  have hl0 : (0 : ℚ) ≤ D.J.card := Nat.cast_nonneg _
  have hE := D.E_q
  have hK2 : 2 * (D.J.card : ℚ) ≤ D.Mk.card := by
    have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
    have := sum_le_sum (s := D.J) (fun q hq => (show (2 : ℚ) ≤ D.kq q by exact_mod_cast D.kq_two hq))
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hRc : D.R.card = y := D.card_R
  -- Σ_{q∈R} k_q = K
  have hsumR : ∑ q ∈ D.R, (D.kq q : ℚ) = D.Mk.card := by
    have : ∑ q ∈ D.R, D.kq q = D.Mk.card := by
      unfold kq; rw [sum_fiber_fst, filter_true_of_mem]
      intro x hx; exact D.J_sub (D.Mk_fst_mem hx)
    exact_mod_cast this
  by_cases hKbig : (10 ^ 28 : ℚ) ≤ D.Mk.card
  · ---------------- 6.1：K ≥ 0.1n ----------------
    have hiR : 639 * 10 ^ 17 ≤ D.R.card := by rw [hRc]; norm_num [y]
    have hiq : ((639 * 10 ^ 17 : ℕ) : ℚ) = 639 * 10 ^ 17 := by norm_num
    by_cases hKmid : (D.Mk.card : ℚ) ≤ 145 * 10 ^ 27
    · -- 先取标记最多的 0.639y 行，再取列
      obtain ⟨I, hIR, hIcard, havg⟩ := exists_sub_avg_ge D.R (fun q => (D.kq q : ℚ)) hiR
      have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
      rw [hsumR, ← hT, hRc, y_q, hiq] at havg
      have hTK : 639 / 1000 * (D.Mk.card : ℚ) ≤ D.T I := by linarith
      set Cset := (D.marksIn I).image Prod.snd with hCset
      -- 选出列集 Sel
      obtain ⟨Sel, hSelC, hSel⟩ : ∃ Sel ⊆ Cset, Sel.card ≤ 499 * 10 ^ 26 ∧
          (Sel = Cset ∨ Sel.card = 499 * 10 ^ 26) := by
        by_cases hC : Cset.card ≤ 499 * 10 ^ 26
        · exact ⟨Cset, subset_rfl, hC, Or.inl rfl⟩
        · obtain ⟨Sel, h1, h2⟩ := exists_subset_card_eq (s := Cset) (n := 499 * 10 ^ 26) (by omega)
          exact ⟨Sel, h1, h2.le, Or.inr h2⟩
      have hSelP : Sel ⊆ D.P := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (hSelC hp)
        exact D.Mk_snd_mem (mem_filter.1 hx).1
      set Extra := Sel.filter (fun p => p ∈ D.Us) with hExtra
      have hExU : Extra ⊆ D.Us := fun p hp => (mem_filter.1 hp).2
      have hSelA : Sel ⊆ D.buildA Extra ∅ := fun p hp =>
        mem_buildA (hSelP hp) (notMem_empty _) (fun hU => mem_filter.2 ⟨hp, hU⟩)
      set kS := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).card with hkS
      have hkap : kS ≤ D.kap (D.buildA Extra ∅) I := D.kap_mono hSelA subset_rfl
      have hSelk : Sel.card ≤ kS := by
        calc Sel.card ≤ ((D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).image Prod.snd).card := by
              apply card_le_card
              intro p hp
              obtain ⟨x, hx, hxp⟩ := mem_image.1 (hSelC hp)
              obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
              exact mem_image.2 ⟨x, mem_filter.2 ⟨hxM, hxI, hxp ▸ hp⟩, hxp⟩
          _ ≤ kS := card_image_le
      have hWb : ((D.Wb Extra).card : ℚ) ≤ Sel.card + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 : Extra.card ≤ Sel.card := card_filter_le _ _
        exact_mod_cast (show (D.Wb Extra).card ≤ Sel.card + 1 by omega)
      have hSelq : (Sel.card : ℚ) ≤ 499 * 10 ^ 26 := by exact_mod_cast hSel.1
      have hkSq : (Sel.card : ℚ) ≤ kS := by exact_mod_cast hSelk
      have hkapq : (kS : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hkSbound : 639 / 1000 * (D.Mk.card : ℚ) ≤ kS ∨ (499 * 10 ^ 26 : ℚ) ≤ kS := by
        rcases hSel.2 with h | h
        · left
          have : D.T I ≤ kS := by
            apply card_le_card
            intro x hx
            obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
            refine mem_filter.2 ⟨hxM, hxI, ?_⟩
            rw [h]; exact mem_image.2 ⟨x, hx, rfl⟩
          have : (D.T I : ℚ) ≤ kS := by exact_mod_cast this
          linarith
        · right
          have : 499 * 10 ^ 26 ≤ kS := h ▸ hSelk
          exact_mod_cast this
      have hIq : (I.card : ℚ) = 639 * 10 ^ 17 := by rw [hIcard]; norm_num
      refine ⟨_, I, ∅, ∅, D.good_simple hIR hExU hZ (by rw [hIq]; norm_num) (by linarith) ?_⟩
      have : (0 : ℚ) ≤ (I ∩ D.H2).card := Nat.cast_nonneg _
      rw [hE, hIq]
      rcases hkSbound with h | h <;> linarith
    · -- K > 1.45n：先取标记最多的 0.499n 列，再取行
      push Not at hKmid
      have hselP : 499 * 10 ^ 26 ≤ D.P.card := by rw [D.card_P]; norm_num [n, y]
      set cc : α → ℕ := fun p => (D.Mk.filter (fun x => x.2 = p)).card with hcc
      have hsumP : ∑ p ∈ D.P, (cc p : ℚ) = D.Mk.card := by
        have : ∑ p ∈ D.P, cc p = D.Mk.card := by
          simp only [hcc]; rw [sum_fiber_snd, filter_true_of_mem]
          intro x hx; exact D.Mk_snd_mem hx
        exact_mod_cast this
      obtain ⟨Sel, hSelP, hSelc, htop⟩ := exists_top D.P (fun p => (cc p : ℚ)) hselP
      have havgS := top_avg (fun p => (cc p : ℚ)) hSelP htop
      rw [hsumP, hSelc, D.card_P, n_q] at havgS
      push_cast at havgS
      have hPq : (D.P.card : ℚ) = 10 ^ 29 := by rw [D.card_P, n_q]
      -- Σ_Sel cc ≥ 0.949 n
      have hsplit : ∑ p ∈ Sel, (cc p : ℚ) + ∑ p ∈ D.P \ Sel, (cc p : ℚ) = D.Mk.card := by
        rw [← hsumP, add_comm, sum_sdiff hSelP]
      have hcardPS : ((D.P \ Sel).card : ℚ) = 10 ^ 29 - 499 * 10 ^ 26 := by
        rw [card_sdiff_of_subset hSelP, Nat.cast_sub (card_le_card hSelP), hSelc, hPq]; norm_num
      have h949 : (949 * 10 ^ 26 : ℚ) ≤ ∑ p ∈ Sel, (cc p : ℚ) := by
        by_cases hb : ∃ b ∈ D.P \ Sel, 2 ≤ cc b
        · obtain ⟨b0, hb0, h2⟩ := hb
          have : ∑ p ∈ Sel, (2 : ℚ) ≤ ∑ p ∈ Sel, (cc p : ℚ) := by
            apply sum_le_sum; intro p hp
            have := htop p hp b0 hb0
            have h2' : (2 : ℚ) ≤ cc b0 := by exact_mod_cast h2
            linarith
          rw [sum_const, nsmul_eq_mul, hSelc] at this
          push_cast at this; linarith
        · push Not at hb
          have : ∑ p ∈ D.P \ Sel, (cc p : ℚ) ≤ ∑ p ∈ D.P \ Sel, (1 : ℚ) := by
            apply sum_le_sum; intro p hp
            have := hb p hp
            exact_mod_cast (by omega : cc p ≤ 1)
          rw [sum_const, nsmul_eq_mul, hcardPS] at this
          linarith
      -- 行
      set rc : β → ℕ := fun q => ((D.Mk.filter (fun x => x.2 ∈ Sel)).filter (fun x => x.1 = q)).card with hrc
      have hsumrc : ∑ q ∈ D.R, (rc q : ℚ) = ∑ p ∈ Sel, (cc p : ℚ) := by
        have h1 : ∑ q ∈ D.R, rc q = (D.Mk.filter (fun x => x.2 ∈ Sel)).card := by
          simp only [hrc]; rw [sum_fiber_fst, filter_true_of_mem]
          intro x hx; exact D.J_sub (D.Mk_fst_mem (mem_filter.1 hx).1)
        have h2 : ∑ p ∈ Sel, cc p = (D.Mk.filter (fun x => x.2 ∈ Sel)).card := by
          simp only [hcc]; rw [sum_fiber_snd]
        have : ∑ q ∈ D.R, rc q = ∑ p ∈ Sel, cc p := by rw [h1, h2]
        exact_mod_cast this
      obtain ⟨I, hIR, hIcard, havg⟩ := exists_sub_avg_ge D.R (fun q => (rc q : ℚ)) hiR
      rw [hsumrc, hRc, y_q, hiq] at havg
      set kS := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ Sel)).card with hkS
      have hkSeq : ∑ q ∈ I, (rc q : ℚ) = kS := by
        have : ∑ q ∈ I, rc q = kS := by
          simp only [hrc, hkS]; rw [sum_fiber_fst, filter_filter]
          congr 1; apply filter_congr; intro x _; exact And.comm
        exact_mod_cast this
      rw [hkSeq] at havg
      set Extra := Sel.filter (fun p => p ∈ D.Us) with hExtra
      have hExU : Extra ⊆ D.Us := fun p hp => (mem_filter.1 hp).2
      have hSelA : Sel ⊆ D.buildA Extra ∅ := fun p hp =>
        mem_buildA (hSelP hp) (notMem_empty _) (fun hU => mem_filter.2 ⟨hp, hU⟩)
      have hkap : kS ≤ D.kap (D.buildA Extra ∅) I := D.kap_mono hSelA subset_rfl
      have hkapq : (kS : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hWb : ((D.Wb Extra).card : ℚ) ≤ 499 * 10 ^ 26 + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 : Extra.card ≤ Sel.card := card_filter_le _ _
        have : (D.Wb Extra).card ≤ 499 * 10 ^ 26 + 1 := by omega
        exact_mod_cast this
      have hIq : (I.card : ℚ) = 639 * 10 ^ 17 := by rw [hIcard]; norm_num
      refine ⟨_, I, ∅, ∅, D.good_simple hIR hExU hZ (by rw [hIq]; norm_num) (by linarith) ?_⟩
      have : (0 : ℚ) ≤ (I ∩ D.H2).card := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (D.Wb Extra).card := Nat.cast_nonneg _
      rw [hE, hIq]
      by_cases hK19 : (D.Mk.card : ℚ) ≤ 190 * 10 ^ 27
      · linarith
      · push Not at hK19; linarith
  · ---------------- 6.2：K < 0.1n ----------------
    push Not at hKbig
    have hTJ : ∀ I : Finset β, (D.T I : ℚ) ≤ D.Mk.card := fun I => by
      exact_mod_cast (card_filter_le _ _ : D.T I ≤ D.Mk.card)
    have hc'pos : (0 : ℚ) < 64 * 10 ^ 18 - 21 := by norm_num
    by_cases hlc : (64 * 10 ^ 18 - 21 : ℚ) ≤ D.J.card
    · -- l ≥ c'：取 k_q 最大的 c' 行
      have hc'J : c' ≤ D.J.card := by
        have : ((c' : ℕ) : ℚ) ≤ D.J.card := by
          rw [show ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 by norm_num [c', b, c, y, m]]; exact hlc
        exact_mod_cast this
      obtain ⟨I, hIJ, hIcard, havg⟩ := exists_sub_avg_ge D.J (fun q => (D.kq q : ℚ)) hc'J
      have hT : (D.T I : ℚ) = ∑ q ∈ I, (D.kq q : ℚ) := by exact_mod_cast D.T_eq_sum I
      have hK : (D.Mk.card : ℚ) = ∑ q ∈ D.J, (D.kq q : ℚ) := by exact_mod_cast D.Mk_card_eq_sum
      rw [← hK, ← hT] at havg
      have hc'q : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
      rw [hc'q] at havg
      have hIq : (I.card : ℚ) = 64 * 10 ^ 18 - 21 := by rw [hIcard, hc'q]
      set Extra := D.W0 I with hExtra
      have hExU : Extra ⊆ D.Us := D.W0_sub_Us I
      have hkap := D.T_le_kap (I := I) (Extra := Extra) (Rem := ∅) subset_rfl
      rw [sum_empty, add_zero] at hkap
      have hkapq : (D.T I : ℚ) ≤ D.kap (D.buildA Extra ∅) I := by exact_mod_cast hkap
      have hWb : ((D.Wb Extra).card : ℚ) ≤ D.T I + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 := D.w0_le_T I
        have h3 : Extra.card = D.w0 I := rfl
        exact_mod_cast (show (D.Wb Extra).card ≤ D.T I + 1 by omega)
      have hIH : (I ∩ D.H2).card = 0 := by
        rw [card_eq_zero]
        exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hIJ D.H2_J.symm)
      have hTK := hTJ I
      refine ⟨_, I, ∅, ∅, D.good_simple (hIJ.trans D.J_sub) hExU hZ (by rw [hIq]) (by linarith) ?_⟩
      rw [hIH, hE, hIq]
      push_cast
      -- 3(T − c') ≥ h + E
      set T := (D.T I : ℚ)
      set K := (D.Mk.card : ℚ)
      set l := (D.J.card : ℚ)
      set h := (D.H2.card : ℚ)
      set cp : ℚ := 64 * 10 ^ 18 - 21
      have hA : l * (T - cp) ≥ cp * (K - l) := by nlinarith
      have hB : 3 * (cp * (K - l)) ≥ l * (10 ^ 20 - l) + l * (K - l) := by
        have e1 : 0 ≤ (K - l - l) * (3 * cp - l) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ l * (3 * cp - 10 ^ 20) := mul_nonneg hl0 (by norm_num)
        nlinarith
      have hC : l * h ≤ l * (10 ^ 20 - l) := mul_le_mul_of_nonneg_left (by linarith) hl0
      have hD : l * (h + (K - l)) ≤ l * (3 * (T - cp)) := by nlinarith
      have hlpos : 0 < l := by linarith
      have := le_of_mul_le_mul_left hD hlpos
      linarith
    · push Not at hlc
      have hlc' : D.J.card < c' := by
        have : (D.J.card : ℚ) < ((c' : ℕ) : ℚ) := by
          rw [show ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 by norm_num [c', b, c, y, m]]; exact hlc
        exact_mod_cast this
      have hc'q : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
      set Extra := D.W0 D.J with hExtra
      have hExU : Extra ⊆ D.Us := D.W0_sub_Us D.J
      have hWbJ : ((D.Wb Extra).card : ℚ) ≤ D.Mk.card + 1 := by
        have h1 := D.card_Wb_le Extra
        have h2 := D.w0_le_T D.J
        rw [D.T_J] at h2
        have h3 : Extra.card = D.w0 D.J := rfl
        exact_mod_cast (show (D.Wb Extra).card ≤ D.Mk.card + 1 by omega)
      set i0 := min D.H2.card (c' - D.J.card) with hi0
      by_cases h8 : (D.H2.card : ℚ) ≤ 17 + 2 * D.Vs.card + 2 * D.E + i0
      · -- (8) 成立：取 J 与 i0 个双石行
        obtain ⟨H0, hH0, hH0c⟩ := exists_subset_card_eq (s := D.H2) (n := i0) (min_le_left _ _)
        have hdisj : Disjoint D.J H0 := disjoint_of_subset_right hH0 D.H2_J.symm
        have hIc : (D.J ∪ H0).card = D.J.card + i0 := by rw [card_union_of_disjoint hdisj, hH0c]
        have hIH : (D.J ∪ H0) ∩ D.H2 = H0 := by
          rw [union_inter_distrib_right, inter_eq_left.2 hH0,
            disjoint_iff_inter_eq_empty.1 D.H2_J.symm, empty_union]
        have hkap := D.T_le_kap (I := D.J) (Extra := Extra) (Rem := ∅) subset_rfl
        rw [sum_empty, add_zero, D.T_J] at hkap
        have hkap2 := D.kap_mono (A := D.buildA Extra ∅) (I := D.J) (I' := D.J ∪ H0) subset_rfl subset_union_left
        have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra ∅) (D.J ∪ H0) := by
          exact_mod_cast hkap.trans hkap2
        have hi0le : D.J.card + i0 ≤ c' := by omega
        have hIq : ((D.J ∪ H0).card : ℚ) = D.J.card + i0 := by rw [hIc]; push_cast; ring
        have hi0c : ((D.J.card + i0 : ℕ) : ℚ) ≤ 64 * 10 ^ 18 - 21 := by rw [← hc'q]; exact_mod_cast hi0le
        push_cast at hi0c
        refine ⟨_, D.J ∪ H0, ∅, ∅, D.good_simple (union_subset D.J_sub (hH0.trans D.H2_sub)) hExU hZ
          (by rw [hIq]; exact hi0c) (by linarith) ?_⟩
        rw [hIH, hH0c, hIq]
        rw [hE] at h8 ⊢
        linarith
      · -- (8) 不成立
        push Not at h8
        have hi0lt : i0 < D.H2.card := by
          by_contra hc
          push Not at hc
          have : (i0 : ℚ) = D.H2.card := by
            have : i0 = D.H2.card := le_antisymm (min_le_left _ _) hc
            rw [this]
          rw [this] at h8
          have : (0 : ℚ) ≤ D.E := by rw [hE]; linarith
          linarith
        have hi0eq : i0 = c' - D.J.card := by
          rcases min_choice D.H2.card (c' - D.J.card) with h | h
          · exfalso
            have : i0 = D.H2.card := by rw [hi0, h]
            omega
          · rw [hi0, h]
        have hi0q : (i0 : ℚ) = 64 * 10 ^ 18 - 21 - D.J.card := by
          rw [hi0eq, Nat.cast_sub hlc'.le, hc'q]
        have hVE : (D.Vs.card : ℚ) + D.E < 18 * 10 ^ 18 + 2 := by
          rw [hi0q] at h8; linarith
        -- 标记所在的列、可捐的普通位置
        set MC := D.Mk.image Prod.snd with hMC
        have hMCK : (MC.card : ℚ) ≤ D.Mk.card := by exact_mod_cast (card_image_le : MC.card ≤ D.Mk.card)
        set avail := (D.Xs \ MC).erase D.pstar with havail
        have havailX : avail ⊆ D.Xs := (erase_subset _ _).trans sdiff_subset
        set d := min D.H2.card avail.card with hd
        obtain ⟨Don, hDonA, hDonc⟩ := exists_subset_card_eq (s := avail) (n := d) (min_le_right _ _)
        obtain ⟨DR, hDRH, hDRc⟩ := exists_subset_card_eq (s := D.H2) (n := d) (min_le_left _ _)
        have hDonX : Don ⊆ D.Xs := hDonA.trans havailX
        have hDonXV : Don ⊆ D.Xs ∪ D.Vs := hDonX.trans subset_union_left
        have hpsDon : D.pstar ∉ Don := fun h => notMem_erase D.pstar _ (hDonA h)
        have hDonMC : ∀ p ∈ Don, p ∉ MC := fun p hp =>
          (mem_sdiff.1 (mem_of_mem_erase (hDonA hp))).2
        have hcol0 : ∑ p ∈ Don, D.colcnt D.J p = 0 := by
          apply sum_eq_zero; intro p hp
          unfold colcnt; rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx hxp
          exact hDonMC p hp (mem_image.2 ⟨x, (mem_filter.1 hx).1, hxp⟩)
        have hkapJ := D.T_le_kap (I := D.J) (Extra := Extra) (Rem := Don) subset_rfl
        rw [hcol0, add_zero, D.T_J] at hkapJ
        have hcardA := card_buildA (Rem := Don) hExU hDonXV
        have hRX : (Don ∩ D.Xs).card = d := by rw [inter_eq_left.2 hDonX, hDonc]
        have hRV : (Don ∩ D.Vs).card = 0 := by
          rw [card_eq_zero]
          exact disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hDonX D.XV_disj)
        have hDRJ : Disjoint DR D.J := disjoint_of_subset_left hDRH D.H2_J
        have haq : ((D.buildA Extra Don).card : ℚ) + d = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
          rw [← hDonc]; exact_mod_cast hcardA
        have hdq0 : (0 : ℚ) ≤ d := Nat.cast_nonneg _
        by_cases hdh : d = D.H2.card
        · -- 捐满：I = J
          refine ⟨D.buildA Extra Don, D.J, Don, DR, ?_⟩
          have hJH : (D.J ∩ D.H2).card = 0 := by
            rw [card_eq_zero]; exact disjoint_iff_inter_eq_empty.1 D.H2_J.symm
          have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra Don) D.J := by exact_mod_cast hkapJ
          apply D.good_of_build D.J_sub hExU hDonXV hpsDon
          · intro p hp; exact mem_inter.2 ⟨hp, hDonX hp⟩
          · intro q hq; exact mem_sdiff.2 ⟨hDRH hq, fun hqJ => disjoint_left.1 hDRJ hq hqJ⟩
          · rw [hDRc, hDonc]
          · apply le_r1; push_cast; linarith
          · left; exact hZ
          · right; refine ⟨le_half (by linarith), Or.inl hlc'.le⟩
          · rw [hRX, hRV, hJH, hDonc, hdh, hE, m_q]
            push_cast
            linarith
        · -- 没捐满：所有可捐的普通位置都已捐出
          have hdlt : d < D.H2.card := lt_of_le_of_ne (min_le_left _ _) hdh
          have hdav : d = avail.card := by
            rcases min_choice D.H2.card avail.card with h | h
            · rw [← hd] at h; omega
            · rw [← hd] at h; exact h
          have hDoneq : Don = avail := eq_of_subset_of_card_le hDonA (by rw [hDonc, hdav])
          -- a ≤ K + V + 1
          have hAsub : D.buildA Extra Don ⊆ MC ∪ D.Vs ∪ {D.pstar} := by
            intro p hp
            rcases mem_union.1 hp with h1 | h1
            · obtain ⟨hXV, hpD⟩ := mem_sdiff.1 h1
              rcases mem_union.1 hXV with hpX | hpV
              · by_cases hps : p = D.pstar
                · exact mem_union_right _ (mem_singleton.2 hps)
                · by_cases hpM : p ∈ MC
                  · exact mem_union_left _ (mem_union_left _ hpM)
                  · exfalso; apply hpD; rw [hDoneq]
                    exact mem_erase.2 ⟨hps, mem_sdiff.2 ⟨hpX, hpM⟩⟩
              · exact mem_union_left _ (mem_union_right _ hpV)
            · rcases mem_union.1 h1 with hW | hW
              · obtain ⟨-, q, -, hm⟩ := mem_filter.1 hW
                exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(q, p), hm, rfl⟩))
              · exact mem_union_right _ (mem_singleton.2 (mem_filter.1 hW).2)
          have haK : ((D.buildA Extra Don).card : ℚ) ≤ D.Mk.card + D.Vs.card + 1 := by
            have h1 := card_le_card hAsub
            have h2 := card_union_le (MC ∪ D.Vs) {D.pstar}
            have h3 := card_union_le MC D.Vs
            rw [card_singleton] at h2
            have : ((D.buildA Extra Don).card : ℚ) ≤ MC.card + D.Vs.card + 1 := by
              exact_mod_cast (show (D.buildA Extra Don).card ≤ MC.card + D.Vs.card + 1 by omega)
            linarith
          have halb : (D.buildA Extra Don).card + D.J.card ≤ b + t := by
            apply le_bt; push_cast; rw [hE] at hVE; linarith
          set s := b + t - (D.buildA Extra Don).card - D.J.card with hs
          set i1 := min (D.H2.card - d) s with hi1
          have hH2DR : (D.H2 \ DR).card = D.H2.card - d := by
            rw [card_sdiff_of_subset hDRH, hDRc]
          obtain ⟨H0, hH0, hH0c⟩ := exists_subset_card_eq (s := D.H2 \ DR) (n := i1)
            (by rw [hH2DR]; exact min_le_left _ _)
          have hH0H : H0 ⊆ D.H2 := hH0.trans sdiff_subset
          have hdisj : Disjoint D.J H0 := disjoint_of_subset_right hH0H D.H2_J.symm
          have hIc : (D.J ∪ H0).card = D.J.card + i1 := by rw [card_union_of_disjoint hdisj, hH0c]
          have hIH : (D.J ∪ H0) ∩ D.H2 = H0 := by
            rw [union_inter_distrib_right, inter_eq_left.2 hH0H,
              disjoint_iff_inter_eq_empty.1 D.H2_J.symm, empty_union]
          have hkap2 := D.kap_mono (A := D.buildA Extra Don) (I := D.J) (I' := D.J ∪ H0) subset_rfl subset_union_left
          have hkapq : (D.Mk.card : ℚ) ≤ D.kap (D.buildA Extra Don) (D.J ∪ H0) := by
            exact_mod_cast hkapJ.trans hkap2
          have hai : (D.buildA Extra Don).card + (D.J ∪ H0).card ≤ b + t := by
            rw [hIc]; have : i1 ≤ s := min_le_right _ _; omega
          refine ⟨D.buildA Extra Don, D.J ∪ H0, Don, DR, ?_⟩
          apply D.good_of_build (union_subset D.J_sub (hH0H.trans D.H2_sub)) hExU hDonXV hpsDon
          · intro p hp; exact mem_inter.2 ⟨hp, hDonX hp⟩
          · intro q hq
            refine mem_sdiff.2 ⟨hDRH hq, ?_⟩
            rw [mem_union, not_or]
            exact ⟨fun hqJ => disjoint_left.1 hDRJ hq hqJ,
              fun hq0 => (mem_sdiff.1 (hH0 hq0)).2 hq⟩
          · rw [hDRc, hDonc]
          · apply le_r1
            have : ((D.buildA Extra Don).card : ℚ) + (D.J ∪ H0).card ≤ 10 ^ 20 - 10 := by
              have h := (show ((b + t : ℕ) : ℚ) = 10 ^ 20 - 10 by norm_num [b, t, y, m])
              have : (((D.buildA Extra Don).card + (D.J ∪ H0).card : ℕ) : ℚ) ≤ ((b + t : ℕ) : ℚ) := by
                exact_mod_cast hai
              push_cast at h this; linarith
            have : (0 : ℚ) ≤ (D.J ∪ H0).card := Nat.cast_nonneg _
            push_cast; linarith
          · left; exact hZ
          · right; refine ⟨le_half (by linarith), Or.inr hai⟩
          · rw [hRX, hRV, hIH, hH0c, hDonc, hIc, m_q]
            push_cast
            -- 17 + 2V + d + 2E + i1 ≥ h
            have hi1 : (i1 : ℚ) = D.H2.card - d ∨
                (i1 : ℚ) = 10 ^ 20 - 10 - (D.buildA Extra Don).card - D.J.card := by
              rcases min_choice (D.H2.card - d) s with h | h
              · left; rw [← hi1] at h; rw [h, Nat.cast_sub hdlt.le]
              · right; rw [← hi1] at h; rw [h, hs]
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
                push_cast; norm_num [b, t, y, m]
            have hWbq : ((D.Wb Extra).card : ℚ) ≤ D.Mk.card + 1 := hWbJ
            rw [hE] at hVE ⊢
            rcases hi1 with h | h <;> rw [h] <;> linarith

theorem exists_good_of_sec56
    (hcase : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card ∨ 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR := by
  by_cases h : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card
  · exact D.sec5 h
  · push Not at h
    have hZ : 5 * y ≤ D.Z0 := by
      rcases hcase with h1 | h1 | h1
      · exact absurd h1 (not_le.2 h.1)
      · exact absurd h1 (not_le.2 h.2)
      · exact h1
    exact D.sec6 h.1 h.2 hZ

end Data
end Pebbling.Sec56
end


/- Ported from GrahamPebbling.Sec56.Main -/
noncomputable section
/-! # 第 5、6 节的总结论

第 4.2 节未处理的情形（max(X, V) ≥ 10⁴ y 或 Z₀ ≥ 5y）下，存在符合门的定义且满足 (5) 的选择。 -/

namespace Pebbling.Sec56.Data

theorem exists_good {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)
    (hcase : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card ∨ 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR :=
  D.exists_good_of_sec56 hcase

end Pebbling.Sec56.Data
end


/- Ported from GrahamPebbling.Final -/
noncomputable section
/-!
# Final assembly
-/

namespace PebblingLean
open PebblingNumberConjecture

/-- What Sections 4–6 provide for the root s (the hypothesis of
Peb3.Concrete.pebblingNumber_H). -/
def RootSStatement (P : Params) : Prop :=
  ∀ C : Vtx P → ℕ, ∑ v, C v = 2 ^ P.D →
    ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P) ^ 2 →
    (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P.L - 2) → ∃ B, IsReachable (H P) C B ∧ 1 ≤ B Vtx.s

theorem final_of_rootS (hS : RootSStatement P0) :
    ¬ PebblingNumberConjectureStatement ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) := by
  have hH : PebblingNumber (H P0) = 2 ^ P0.D := Peb3.Concrete.pebblingNumber_H P0 hS
  have hprod := prod_lower P0
  unfold Params.Q at hprod
  refine ⟨disproof_of_upper (by unfold Params.Q; exact hH.le), Vtx P0, inferInstance, inferInstance,
    H P0, P0.D, H_connected P0, pebblingNumber_K2, hH, ?_⟩
  rw [pow_succ]
  linarith

/-- **Main theorem.** Graham's pebbling conjecture fails, with G = K₂ and H = H P0:
π(K₂) = 2, π(H) = 2^D and π(K₂ □ H) > 2^(D+1). -/
theorem main_theorem :
    ¬ PebblingNumberConjectureStatement ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) :=
  final_of_rootS (Peb3.Concrete.hS_P0 (fun Dt h => Pebbling.Sec56.Data.exists_good Dt h))

end PebblingLean
end



/- Equivalence with the catalogue statement. Here we use the balance equation
   to recover the move as an equality of functions. -/
namespace PebbleTransfer

open PebblingNumberConjecture OMA.S_arxiv_1905_08683
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D E : V → ℕ}

lemma move_iff : Move G D E ↔ IsPebblingMove G D E := by
  constructor
  · rintro ⟨u,v,huv,hu,h⟩
    refine ⟨u,v,hu,huv,?_⟩
    funext w
    have eq := h w
    have hne := huv.ne
    by_cases h1 : w = v
    · subst w
      simp [hne.symm] at eq ⊢
      exact eq
    by_cases h2 : w = u
    · subst w
      simp [hne] at eq ⊢
      omega
    · simpa [h1,h2] using eq
  · rintro ⟨u,v,hu,huv,rfl⟩
    refine ⟨u,v,huv,hu,?_⟩
    intro w
    have hne := huv.ne
    by_cases h1 : w = v
    · subst w
      simp [hne.symm]
    by_cases h2 : w = u
    · subst w
      simp [hne]
      omega
    · simp [h1,h2]

lemma reach_iff : Relation.ReflTransGen (Move G) D E ↔ IsReachable G D E := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl _⟩
    | tail _ h ih =>
      obtain ⟨p⟩ := ih
      exact ⟨.step p (move_iff.mp h)⟩
  · rintro ⟨p⟩
    induction p with
    | refl => exact .refl
    | step _ h ih => exact .tail ih (move_iff.mpr h)

lemma number_eq [Fintype V] (G : SimpleGraph V) : pebblingNumber G = PebblingNumber G := by
  unfold pebblingNumber PebblingNumber
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Solvable, reach_iff, NumberOfPebbles, PebbleDistribution]

end PebbleTransfer

open PebbleTransfer
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_08683.main) := by
  intro h
  apply PebblingLean.main_theorem.1
  intro V W _ _ _ _ G H hG hH
  simpa only [number_eq] using h V W G H hG hH
