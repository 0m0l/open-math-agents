import OMAReductions.R_PebblingNumberConjecture_pebbling_number_conjecture_R2
import Mathlib

/-!
# Restricting the clique factor in Graham's pebbling conjecture

Let H have order n and pebbling number p. If some clique violates
the bound, the least such clique has t+1 vertices where
3t ≤ n and t * (p + 3 - n) ≤ p. In particular only finitely many
orders need to be tested for each H.

All t layers outside the target layer must fail odd two-pebbling
at the same vertex. A layer with at least as many disjoint pairs as
its excess over p can instead be sent to the target layer and deleted.
The residual problems split according to whether t = 1 or t ≥ 2.

For the odd two-pebbling property see Lemke graphs and Graham's
pebbling conjecture, https://www.sciencedirect.com/science/article/pii/S0012365X16302916 .
-/

-- Credit: @TexanJimBo
-- The elementary path composition follows the argument in the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c5aa1654a9214e4dd55800e52d8ca8e76a6e879/reductions/PebblingNumberConjecture.pebbling_number_conjecture.R2.lean (via LTS Wiki)

namespace OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R2_H1_R1
open SimpleGraph PebblingNumberConjecture Finset

variable {U V W : Type} [DecidableEq U] [DecidableEq V] [DecidableEq W]

lemma reach_chain {G : SimpleGraph U} {A B C : PebbleDistribution U}
    (p : IsReachable G A B) (q : IsReachable G B C) : IsReachable G A C := by
  obtain ⟨q⟩ := q
  induction q with
  | refl => exact p
  | step _ h ih =>
    obtain ⟨s⟩ := ih
    exact ⟨.step s h⟩

/-- Carry a play into a larger graph, leaving a specified reserve untouched. -/
lemma carry {G : SimpleGraph U} {H : SimpleGraph V} (f : U → V)
    (hf : Function.Injective f) (ha : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    {A B : PebbleDistribution U} (p : IsReachable G A B) (R : U → ℕ)
    {C : PebbleDistribution V} (h : ∀ u, A u + R u ≤ C (f u)) :
    ∃ D, IsReachable H C D ∧ ∀ u, B u + R u ≤ D (f u) := by
  obtain ⟨p⟩ := p
  induction p with
  | refl => exact ⟨C, .refl _ _, h⟩
  | step _ hs ih =>
    obtain ⟨D, hD, hsub⟩ := ih
    obtain ⟨x, y, hx, hxy, rfl⟩ := hs
    have hdx : 2 ≤ D (f x) := by have := hsub x; omega
    refine ⟨_, reach_chain hD ⟨.step (.refl _) (IsPebblingMove.refl H D hdx (ha x y hxy))⟩, ?_⟩
    intro u
    simp only [hf.eq_iff]
    have := hsub u
    by_cases hu : u = x
    · subst u; simp only [if_neg hxy.ne, if_true]; omega
    · simp only [if_neg hu]; split <;> omega

/-- Move n pairs across a single edge. -/
lemma across {G : SimpleGraph U} {x y : U} (hxy : G.Adj x y)
    (A : PebbleDistribution U) (n : ℕ) (h : 2*n ≤ A x) :
    ∃ B, IsReachable G A B ∧ A y + n ≤ B y := by
  induction n generalizing A with
  | zero => exact ⟨A, .refl _ _, by simp⟩
  | succ n ih =>
    let B : PebbleDistribution U := fun u =>
      if u = y then A u + 1 else if u = x then A u - 2 else A u
    have hp : IsReachable G A B :=
      ⟨.step (.refl _) (IsPebblingMove.refl G A (v := x) (by omega) hxy)⟩
    have hx : 2*n ≤ B x := by simp only [B, if_neg hxy.ne, if_true]; omega
    obtain ⟨C, q, hc⟩ := ih B hx
    refine ⟨C, reach_chain hp q, ?_⟩
    simp only [B, if_true] at hc
    omega

lemma walk_cost {G : SimpleGraph U} {x y : U} (w : G.Walk x y) :
    ∀ A : PebbleDistribution U, 2 ^ w.length ≤ A x →
      ∃ B, IsReachable G A B ∧ 1 ≤ B y := by
  induction w with
  | nil => intro A ha; exact ⟨A, .refl _ _, by simpa using ha⟩
  | cons h w ih =>
    intro A ha
    obtain ⟨B, p, hb⟩ := across h A (2 ^ w.length) (by
      simpa only [SimpleGraph.Walk.length_cons, pow_succ', Nat.mul_comm] using ha)
    obtain ⟨C, q, hc⟩ := ih B (by omega)
    exact ⟨C, reach_chain p q, hc⟩

variable [Fintype W]

/-- The defining infimum on a finite connected graph is attained. -/
lemma solve_exact {H : SimpleGraph W} (h : H.Connected) :
    ∀ A, NumberOfPebbles A = PebblingNumber H → ∀ z : W,
      ∃ B, IsReachable H A B ∧ 1 ≤ B z := by
  apply Nat.sInf_mem (s := {n | ∀ A, NumberOfPebbles A = n → ∀ z : W,
      ∃ B, IsReachable H A B ∧ 1 ≤ B z})
  let w : ∀ x y : W, H.Walk x y := fun x y => Classical.choice (h x y)
  let cost := fun x y => 2 ^ (w x y).length
  let cap := fun x => ∑ y, cost x y
  refine ⟨(∑ x, cap x) + 1, ?_⟩
  intro A ha z
  have hx : ∃ x, cap x < A x := by
    by_contra! hn
    have ht : (∑ x, A x) ≤ ∑ x, cap x := sum_le_sum fun x _ => hn x
    unfold NumberOfPebbles at ha
    omega
  obtain ⟨x, hx⟩ := hx
  have hle : cost x z ≤ cap x := single_le_sum (f := cost x) (fun _ _ => Nat.zero_le _) (mem_univ z)
  exact walk_cost (w x z) A (hle.trans hx.le)

lemma trim {A : PebbleDistribution W} {m : ℕ} (h : m ≤ NumberOfPebbles A) :
    ∃ B : PebbleDistribution W, NumberOfPebbles B = m ∧ ∀ w, B w ≤ A w := by
  generalize hn : NumberOfPebbles A = n at h
  induction n, h using Nat.le_induction generalizing A with
  | base => exact ⟨A, hn, fun _ => le_rfl⟩
  | succ n h ih =>
    have hx : ∃ x, 0 < A x := by
      by_contra! he
      have hz : ∀ x, A x = 0 := fun x => Nat.eq_zero_of_le_zero (he x)
      simp [NumberOfPebbles, hz] at hn
    obtain ⟨x,hx⟩ := hx
    let D : PebbleDistribution W := fun u => if u = x then A u - 1 else A u
    have hd : NumberOfPebbles D = n := by
      have hh : (∑ u, A u) = ∑ u, (D u + if u = x then 1 else 0) := by
        apply sum_congr rfl
        intro u _
        by_cases hu : u = x
        · subst u; simp [D]; omega
        · simp [D, hu]
      have one : (∑ u : W, if u = x then 1 else 0) = 1 := by simp
      rw [sum_add_distrib, one] at hh
      exact Nat.add_right_cancel (hh.symm.trans hn)
    obtain ⟨B, hb, hle⟩ := ih hd
    refine ⟨B, hb, fun w => (hle w).trans ?_⟩
    dsimp [D]
    split <;> omega

lemma solve_at_budget {H : SimpleGraph W} (h : H.Connected) (A : PebbleDistribution W)
    (hA : PebblingNumber H ≤ NumberOfPebbles A) (z : W) :
    ∃ B, IsReachable H A B ∧ 1 ≤ B z := by
  obtain ⟨A', hc, hle⟩ := trim hA
  obtain ⟨B, p, hb⟩ := solve_exact h A' hc z
  obtain ⟨C, q, ht⟩ := carry (H := H) id Function.injective_id (fun _ _ h => h)
    p (fun _ => 0) (C := A) (by simpa)
  exact ⟨C, q, hb.trans (ht z)⟩

lemma row_pairs (A : PebbleDistribution W) (z : W) (hz : A z = 0) :
    NumberOfPebbles A + 1 ≤ 2 * (∑ w, A w / 2) + Fintype.card W := by
  have he : (∑ w, (A w + if w = z then 1 else 0)) ≤ ∑ w, (2 * (A w / 2) + 1) := by
    apply sum_le_sum
    intro w _
    by_cases hw : w = z
    · subst w; simp [hz]
    · rw [if_neg hw]; omega
  erw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at he
  simpa [NumberOfPebbles] using he

/-- If a successful play uses only a subdistribution that leaves a
full budget behind, a second pebble can be placed at the same root. -/
lemma double_of_cheap {H : SimpleGraph W} (h : H.Connected)
    {A C : PebbleDistribution W} {z : W} (hc : ∀ w, C w ≤ A w)
    (hcost : NumberOfPebbles C + PebblingNumber H ≤ NumberOfPebbles A)
    {B : PebbleDistribution W} (p : IsReachable H C B) (hb : 1 ≤ B z) :
    ∃ D, IsReachable H A D ∧ 2 ≤ D z := by
  let R : PebbleDistribution W := fun w => A w - C w
  have he : NumberOfPebbles C + NumberOfPebbles R = NumberOfPebbles A := by
    unfold NumberOfPebbles
    erw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => Nat.add_sub_of_le (hc w)
  obtain ⟨T, pt, ht⟩ := solve_at_budget h R (by omega) z
  obtain ⟨E, q, qe⟩ := carry (H := H) id Function.injective_id (fun _ _ h => h)
    p R (C := A) (fun w => (Nat.add_sub_of_le (hc w)).le)
  obtain ⟨D, d, hd⟩ := carry (H := H) id Function.injective_id (fun _ _ h => h)
    pt B (C := E) (fun w => by rw [add_comm]; exact qe w)
  refine ⟨D, reach_chain q d, ?_⟩
  have hdz : T z + B z ≤ D z := hd z
  omega

lemma base_card {H : SimpleGraph W} (h : H.Connected) (z : W) :
    Fintype.card W ≤ PebblingNumber H := by
  let A : PebbleDistribution W := fun w => if w = z then 0 else 1
  have hs : NumberOfPebbles A + 1 = Fintype.card W := by
    have he : (∑ w, (A w + if w = z then 1 else 0)) = ∑ _w : W, 1 := by
      apply sum_congr rfl
      intro w _
      by_cases hw : w = z <;> simp [A, hw]
    erw [sum_add_distrib] at he
    simpa [NumberOfPebbles] using he
  by_contra! ha
  obtain ⟨B, ⟨p⟩, hb⟩ := solve_at_budget h A (by omega) z
  have stay : ∀ C, PebblePath (IsPebblingMove H) A C → C = A := by
    intro C path
    induction path with
    | refl => rfl
    | step _ he ih =>
      obtain ⟨u, _, hu, _, _⟩ := he
      rw [ih] at hu
      simp only [A] at hu
      split at hu <;> omega
  rw [stay B p] at hb
  simp [A] at hb

variable [Fintype V]

/-- Empty the disjoint pairs in layer i into layer r. Only the total
away from the discarded layer matters. -/
lemma sweep (H : SimpleGraph W) (i r : V) (hir : i ≠ r) (D : PebbleDistribution (V × W))
    (k : ℕ) (hk : k ≤ ∑ w, D (i,w) / 2) :
    ∃ E, IsReachable (completeGraph V □ H) D E ∧
    (∑ j ∈ univ.erase i, ∑ w, D (j,w)) + k ≤ ∑ j ∈ univ.erase i, ∑ w, E (j,w) := by
  induction k generalizing D with
  | zero => exact ⟨D, .refl _ _, by simp⟩
  | succ k ih =>
    have hx : ∃ w, 2 ≤ D (i,w) := by
      by_contra! hh
      have h0 : ∀ w, D (i,w) / 2 = 0 := fun w => Nat.div_eq_of_lt (hh w)
      simp [h0] at hk
    obtain ⟨x,hx⟩ := hx
    let C : PebbleDistribution (V × W) := fun u =>
      if u = (r,x) then D u + 1 else if u = (i,x) then D u - 2 else D u
    have adj : (completeGraph V □ H).Adj (i,x) (r,x) := Or.inl ⟨hir,rfl⟩
    have hp : IsReachable (completeGraph V □ H) D C :=
      ⟨.step (.refl _) (IsPebblingMove.refl _ D hx adj)⟩
    have hi : (∑ w, D (i,w) / 2) = ∑ w, (C (i,w) / 2 + if w = x then 1 else 0) := by
      apply sum_congr rfl
      intro w _
      by_cases hw : w = x
      · subst w; simp [C, hir]; omega
      · simp [C, hw]
    rw [sum_add_distrib] at hi
    simp only [sum_ite_eq', mem_univ, if_true] at hi
    have he : (∑ j ∈ univ.erase i, ∑ w, C (j,w)) =
        ∑ j ∈ univ.erase i, ((∑ w, D (j,w)) + if j = r then 1 else 0) := by
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := (mem_erase.mp hj).1
      by_cases hjr : j = r
      · subst j
        have eq : ∀ w, C (r,w) = D (r,w) + if w = x then 1 else 0 := by
          intro w
          by_cases hw : w = x <;> simp [C, hw, hir.symm]
        simp [eq, sum_add_distrib]
      · simp [C, hji, hjr]
    rw [sum_add_distrib] at he
    have hr : r ∈ (univ : Finset V).erase i := mem_erase.mpr ⟨hir.symm, mem_univ r⟩
    rw [sum_ite_eq', if_pos hr] at he
    obtain ⟨E, q, hE⟩ := ih C (by omega)
    exact ⟨E, reach_chain hp q, by omega⟩

omit [Fintype W] [Fintype V] in
lemma row_play {H : SimpleGraph W} {D : PebbleDistribution (V × W)} (i : V)
    {T : PebbleDistribution W} (p : IsReachable H (fun w => D (i,w)) T) :
    ∃ E, IsReachable (completeGraph V □ H) D E ∧ ∀ w, T w ≤ E (i,w) := by
  exact carry (H := completeGraph V □ H) (fun w => (i,w))
    (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ e => Or.inr ⟨e,rfl⟩)
    p (fun _ => 0) (C := D) (fun _ => le_rfl)

omit [DecidableEq W] in
lemma row_total (D : PebbleDistribution (V × W)) (i : V) :
    (∑ j ∈ univ.erase i, ∑ w, D (j,w)) + (∑ w, D (i,w)) = NumberOfPebbles D := by
  unfold NumberOfPebbles
  erw [Fintype.sum_prod_type]
  exact sum_erase_add _ _ (mem_univ i)

/-- A layer with at most its available pairs in excess of the base
budget can be discarded, by sending these pairs to the root layer.
Every solution on the smaller product lifts back to the original one. -/
lemma delete_layer {H : SimpleGraph W} (D : PebbleDistribution (V × W)) (i r : V) (z : W)
    (hir : i ≠ r) (htot : NumberOfPebbles D = Fintype.card V * PebblingNumber H)
    (hsafe : (∑ w, D (i,w)) ≤ PebblingNumber H + ∑ w, D (i,w) / 2)
    (ih : ∀ {X : Type} [Fintype X] [DecidableEq X], Fintype.card X < Fintype.card V →
      ∀ (A : PebbleDistribution (X × W)), Fintype.card X * PebblingNumber H ≤ NumberOfPebbles A →
      ∀ a : X, ∃ B, IsReachable (completeGraph X □ H) A B ∧ 1 ≤ B (a,z)) :
    ∃ E, IsReachable (completeGraph V □ H) D E ∧ 1 ≤ E (r,z) := by
  obtain ⟨C, p, hp⟩ := sweep H i r hir D _ le_rfl
  let s := (univ : Finset V).erase i
  let f : (↥s × W) → V × W := fun y => (y.1.val, y.2)
  let A : PebbleDistribution (↥s × W) := fun y => C (f y)
  have hcard : Fintype.card (↥s) + 1 = Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_erase_add_one (mem_univ i)
  have htotA : NumberOfPebbles A = ∑ j ∈ s, ∑ w, C (j,w) := by
    erw [NumberOfPebbles, Fintype.sum_prod_type]
    exact sum_attach s (fun v => ∑ w, C (v,w))
  have hmin : Fintype.card (↥s) * PebblingNumber H ≤ NumberOfPebbles A := by
    rw [← hcard, Nat.succ_mul] at htot
    have hd := row_total D i
    rw [htotA]
    dsimp only [s] at htot ⊢
    omega
  let r' : ↥s := ⟨r, mem_erase.mpr ⟨hir.symm, mem_univ _⟩⟩
  obtain ⟨B, q, hq⟩ := ih (X := ↥s) (by omega) A hmin r'
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext (Subtype.ext h₁) h₂
  have ha : ∀ x y, (completeGraph (↥s) □ H).Adj x y → (completeGraph V □ H).Adj (f x) (f y) := by
    intro x y adj
    rcases adj with ⟨hxy, e⟩ | ⟨hxy, e⟩
    · exact Or.inl ⟨fun h => hxy (Subtype.ext h), e⟩
    · exact Or.inr ⟨hxy, congrArg Subtype.val e⟩
  obtain ⟨E, t, ht⟩ := carry f hf ha q (fun _ => 0) (C := C) (fun _ => le_rfl)
  exact ⟨E, reach_chain p t, hq.trans (ht (r',z))⟩

/-- Each surviving donor costs at least three extra pebbles, and
another pebble for each unit by which the base budget exceeds the order. -/
lemma count_layers {H : SimpleGraph W} (h : H.Connected) (D : PebbleDistribution (V × W))
    (r : V) (z : W) (htot : NumberOfPebbles D = Fintype.card V * PebblingNumber H)
    (hn : 2 ≤ Fintype.card V) (hz : ∀ i, D (i,z) = 0)
    (hex : ∀ i, i ≠ r → PebblingNumber H + (∑ w, D (i,w) / 2) < ∑ w, D (i,w)) :
    (∑ w, D (r,w)) + (Fintype.card V - 1) * (PebblingNumber H + 3 - Fintype.card W)
      ≤ PebblingNumber H ∧
    (∑ w, D (r,w)) + (Fintype.card V - 1) * 3 ≤ Fintype.card W := by
  let s := (univ : Finset V).erase r
  let d := PebblingNumber H + 3 - Fintype.card W
  have hb := base_card h z
  have he : ∀ i ∈ s, PebblingNumber H + d ≤ ∑ w, D (i,w) := by
    intro i hi
    have hi' := hex i (mem_erase.mp hi).1
    have hp := row_pairs (fun w => D (i,w)) z (hz i)
    change (∑ w, D (i,w)) + 1 ≤ 2 * (∑ w, D (i,w) / 2) + Fintype.card W at hp
    dsimp only [d]
    omega
  have hs := sum_le_sum he
  rw [sum_const, smul_eq_mul, Nat.mul_add] at hs
  have hcard : s.card + 1 = Fintype.card V := (card_erase_add_one (mem_univ r)).trans card_univ
  have ht : (∑ j ∈ s, ∑ w, D (j,w)) + (∑ w, D (r,w)) = NumberOfPebbles D := row_total D r
  rw [← hcard, Nat.succ_mul] at htot
  have hsum : (∑ w, D (r,w)) + s.card*d ≤ PebblingNumber H := by omega
  rw [show Fintype.card V - 1 = s.card by omega]
  refine ⟨hsum, ?_⟩
  have hlin := Nat.mul_le_mul_right (PebblingNumber H - Fintype.card W)
    (show 1 ≤ s.card by omega)
  rw [one_mul] at hlin
  rw [show d = 3 + (PebblingNumber H - Fintype.card W) by dsimp [d]; omega,
    Nat.mul_add] at hsum
  omega

/-- It suffices to solve the configurations whose every off-root
layer is a failing odd-two-pebbling instance for z. The extra cost
condition says that even one pebble cannot be placed cheaply. -/
lemma localize {H : SimpleGraph W} (h : H.Connected) (z : W)
    (residual : ∀ {X : Type} [Fintype X] [DecidableEq X],
      2 ≤ Fintype.card X → ∀ (A : PebbleDistribution (X × W)) (a : X),
      NumberOfPebbles A = Fintype.card X * PebblingNumber H →
      (∀ i, A (i,z) = 0) →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * (PebblingNumber H + 3 - Fintype.card W)
        ≤ PebblingNumber H →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * 3 ≤ Fintype.card W →
      (∀ B, IsReachable H (fun w => A (a,w)) B → B z = 0) →
      (∀ i, i ≠ a →
        PebblingNumber H + (∑ w, A (i,w) / 2) < ∑ w, A (i,w)) →
      (∀ i, i ≠ a → ∀ B, IsReachable H (fun w => A (i,w)) B → B z ≤ 1) →
      (∀ i, i ≠ a → ∀ C : PebbleDistribution W, (∀ w, C w ≤ A (i,w)) →
        NumberOfPebbles C + PebblingNumber H ≤ ∑ w, A (i,w) →
        ∀ B, IsReachable H C B → B z = 0) →
      ∃ B, IsReachable (completeGraph X □ H) A B ∧ 1 ≤ B (a,z)) :
    ∀ (D : PebbleDistribution (V × W)), Fintype.card V * PebblingNumber H ≤ NumberOfPebbles D →
      ∀ r : V, ∃ E, IsReachable (completeGraph V □ H) D E ∧ 1 ≤ E (r,z) := by
  have go : ∀ n : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X], Fintype.card X < n →
      ∀ A : PebbleDistribution (X × W), Fintype.card X * PebblingNumber H ≤ NumberOfPebbles A →
      ∀ a : X, ∃ B, IsReachable (completeGraph X □ H) A B ∧ 1 ≤ B (a,z) := by
    intro n
    induction n with
    | zero => intro X _ _ hx; omega
    | succ n ih =>
      intro X _ _ hx A hA a
      obtain ⟨D, ht, hle⟩ := trim hA
      suffices sol : ∃ B, IsReachable (completeGraph X □ H) D B ∧ 1 ≤ B (a,z) by
        obtain ⟨B, q, hb⟩ := sol
        obtain ⟨E, p, he⟩ := carry (H := completeGraph X □ H) id Function.injective_id
          (fun _ _ e => e) q (fun _ => 0) (C := A) (fun x => hle x)
        exact ⟨E, p, hb.trans (he (a,z))⟩
      by_cases hh : ∃ i, i ≠ a ∧ (∑ w, D (i,w)) ≤ PebblingNumber H + ∑ w, D (i,w)/2
      · obtain ⟨i,hi,hq⟩ := hh
        apply delete_layer D i a z hi ht hq
        intro Y _ _ hy
        exact ih (X := Y) (by omega)
      push Not at hh
      by_contra fail
      have hr : ∀ B, IsReachable H (fun w => D (a,w)) B → B z = 0 := by
        intro B p
        obtain ⟨C,q,hc⟩ := row_play a (D := D) p
        by_contra! he
        exact fail ⟨C,q,(Nat.one_le_iff_ne_zero.mpr he).trans (hc z)⟩
      have hn : 2 ≤ Fintype.card X := by
        by_contra! small
        have hempty : (univ : Finset X).erase a = ∅ := by
          apply card_eq_zero.mp
          have hcard := card_erase_add_one (mem_univ a)
          rw [card_univ] at hcard
          omega
        have hcard := card_erase_add_one (mem_univ a)
        rw [hempty, card_empty, card_univ] at hcard
        have hsum := row_total D a
        rw [hempty, sum_empty, zero_add, ht, ← hcard, zero_add, one_mul] at hsum
        obtain ⟨B,p,hb⟩ := solve_exact h (fun w => D (a,w)) hsum z
        exact (hr B p).not_gt hb
      have hd : ∀ i, i ≠ a → ∀ B, IsReachable H (fun w => D (i,w)) B → B z ≤ 1 := by
        intro i hi B p
        obtain ⟨C,q,hc⟩ := row_play i (D := D) p
        by_contra! he
        have adj : (completeGraph X □ H).Adj (i,z) (a,z) := Or.inl ⟨hi,rfl⟩
        obtain ⟨E,s,hs⟩ := across adj C 1 (show 2 ≤ C (i,z) from le_trans he (hc z))
        exact fail ⟨E,reach_chain q s, by omega⟩
      have cheap : ∀ i, i ≠ a → ∀ C : PebbleDistribution W, (∀ w, C w ≤ D (i,w)) →
          NumberOfPebbles C + PebblingNumber H ≤ ∑ w, D (i,w) →
          ∀ B, IsReachable H C B → B z = 0 := by
        intro i hi C hc hn' B p
        by_contra! hb
        obtain ⟨E, q, he⟩ := double_of_cheap (A := fun w => D (i,w)) h hc hn' p
          (Nat.one_le_iff_ne_zero.mpr hb)
        exact (hd i hi E q).not_gt he
      have hz : ∀ i, D (i,z) = 0 := by
        intro i
        by_cases hi : i = a
        · subst i; exact hr _ (.refl _ _)
        have hi' := hh i hi
        by_contra! hne
        let C : PebbleDistribution W := fun w => if w = z then 1 else 0
        have hc : ∀ w, C w ≤ D (i,w) := by
          intro w
          by_cases hw : w = z
          · subst w; simp [C]; omega
          · simp [C,hw]
        have h1 : NumberOfPebbles C = 1 := by simp [NumberOfPebbles, C]
        have ha := cheap i hi C hc (by omega) C (.refl _ _)
        simp [C] at ha
      obtain ⟨hc, hc'⟩ := count_layers h D a z ht hn hz hh
      exact fail (residual hn D a ht hz hc hc' hr hh hd cheap)
  exact go (Fintype.card V + 1) (X := V) (Nat.lt_succ_self _)

/-- For a fixed connected base H it is enough to verify the conjecture
for finitely many clique orders. In particular, the number of donors
is at most one third of the order of H. -/
lemma bounded_verification {H : SimpleGraph W} (h : H.Connected)
    (test : ∀ {X : Type} [Fintype X] [DecidableEq X], 2 ≤ Fintype.card X →
      (Fintype.card X - 1) * (PebblingNumber H + 3 - Fintype.card W) ≤ PebblingNumber H →
      (Fintype.card X - 1) * 3 ≤ Fintype.card W →
      PebblingNumber (completeGraph X □ H) ≤ Fintype.card X * PebblingNumber H) :
    PebblingNumber (completeGraph V □ H) ≤ Fintype.card V * PebblingNumber H := by
  refine Nat.sInf_le ?_
  intro D ht target
  obtain ⟨r,z⟩ := target
  refine localize h z ?_ D ht.ge r
  intro X _ _ hn A a ha _ hb hc _ _ _ _
  have ht' := test (X := X) hn (Nat.le_of_add_left_le hb) (Nat.le_of_add_left_le hc)
  letI : Nonempty X := ⟨a⟩
  exact solve_at_budget (connected_top.boxProd h) A (ht'.trans ha.ge) (a,z)

/-- The odd two-pebbling case, without a restriction on the clique order.
The number of odd stacks is the total minus twice the number of pairs. -/
lemma clique_odd_two {H : SimpleGraph W} (h : H.Connected)
    (two : ∀ (A : PebbleDistribution W) (z : W),
      PebblingNumber H + (∑ w, A w / 2) < NumberOfPebbles A →
      ∃ B, IsReachable H A B ∧ 2 ≤ B z) :
    PebblingNumber (completeGraph V □ H) ≤ Fintype.card V * PebblingNumber H := by
  refine Nat.sInf_le ?_
  intro D ht target
  obtain ⟨r,z⟩ := target
  refine localize h z ?_ D ht.ge r
  intro X _ _ hn A a _ _ _ _ _ hex hd _
  have he : ∃ i : X, i ≠ a := by
    by_contra! no
    have eq : (univ : Finset X) = {a} := by ext x; simp [no x]
    rw [← card_univ, eq, card_singleton] at hn
    omega
  obtain ⟨i,hi⟩ := he
  obtain ⟨B,p,hb⟩ := two (fun w => A (i,w)) z (hex i hi)
  exact False.elim ((hd i hi B p).not_gt hb)

/-- A single exceptional donor opposite a deficient target layer. -/
def H1 : Prop :=
  ∀ {X W : Type} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]
    (H : SimpleGraph W), H.Connected → 3 ≤ Fintype.card W →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) →
    Fintype.card X = 2 → ∀ (z : W) (A : PebbleDistribution (X × W)) (a : X),
    NumberOfPebbles A = Fintype.card X * PebblingNumber H →
      (∀ i, A (i,z) = 0) →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * (PebblingNumber H + 3 - Fintype.card W)
        ≤ PebblingNumber H →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * 3 ≤ Fintype.card W →
      (∀ B, IsReachable H (fun w => A (a,w)) B → B z = 0) →
      (∀ i, i ≠ a →
        PebblingNumber H + (∑ w, A (i,w) / 2) < ∑ w, A (i,w)) →
      (∀ i, i ≠ a → ∀ B, IsReachable H (fun w => A (i,w)) B → B z ≤ 1) →
      (∀ i, i ≠ a → ∀ C : PebbleDistribution W, (∀ w, C w ≤ A (i,w)) →
        NumberOfPebbles C + PebblingNumber H ≤ ∑ w, A (i,w) →
        ∀ B, IsReachable H C B → B z = 0) →
      ∃ B, IsReachable (completeGraph X □ H) A B ∧ 1 ≤ B (a,z)

/-- Simultaneous exceptional donors at one root, with both order bounds. -/
def H2 : Prop :=
  ∀ {X W : Type} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]
    (H : SimpleGraph W), H.Connected → 3 ≤ Fintype.card W →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) →
    3 ≤ Fintype.card X → ∀ (z : W) (A : PebbleDistribution (X × W)) (a : X),
    NumberOfPebbles A = Fintype.card X * PebblingNumber H →
      (∀ i, A (i,z) = 0) →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * (PebblingNumber H + 3 - Fintype.card W)
        ≤ PebblingNumber H →
      (∑ w, A (a,w)) + (Fintype.card X - 1) * 3 ≤ Fintype.card W →
      (∀ B, IsReachable H (fun w => A (a,w)) B → B z = 0) →
      (∀ i, i ≠ a →
        PebblingNumber H + (∑ w, A (i,w) / 2) < ∑ w, A (i,w)) →
      (∀ i, i ≠ a → ∀ B, IsReachable H (fun w => A (i,w)) B → B z ≤ 1) →
      (∀ i, i ≠ a → ∀ C : PebbleDistribution W, (∀ w, C w ≤ A (i,w)) →
        NumberOfPebbles C + PebblingNumber H ≤ ∑ w, A (i,w) →
        ∀ B, IsReachable H C B → B z = 0) →
      ∃ B, IsReachable (completeGraph X □ H) A B ∧ 1 ≤ B (a,z)

theorem main : H1 → H2 → OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R2.H1 := by
  intro h1 h2 V W _ _ _ _ H h _ hw hn
  refine Nat.sInf_le ?_
  intro D ht target
  obtain ⟨r,z⟩ := target
  refine localize h z ?_ D ht.ge r
  intro X _ _ hx A a
  by_cases htwo : Fintype.card X = 2
  · exact h1 H h hw hn htwo z A a
  · exact h2 H h hw hn (by omega) z A a

end OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R2_H1_R1
